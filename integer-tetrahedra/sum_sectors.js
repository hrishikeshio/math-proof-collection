// Directed fixed-point arithmetic for the positive tensor sums.
"use strict";
const fs = require("node:fs");
const data = JSON.parse(fs.readFileSync(0, "utf8"));
const bits = 80n;
const unit = 1n << bits;

function sectorSum(sector, rules, upper) {
  // A lower bound for the denominator gives an upper bound for the quotient.
  const denomBias = upper ? 0n : unit-1n;
  const weightBias = upper ? unit-1n : 0n;
  const multDen = (a,b) => (a*b + denomBias) >> bits;
  const multWeight = (a,b) => (a*b + weightBias) >> bits;
  const quadrature = sector.exponents.map((a) => rules[a]);
  const powers = Array.from({length: 4}, () => [unit, 0n, 0n, 0n]);
  function visit(depth, lastRatio, scaleSum) {
    if (depth === 4) {
      let constant = 0n;
      let linear = 0n;
      for (const term of sector.monomials) {
        let product = unit;
        for (let i = 0; i < 4; i++) product = multDen(product, powers[i][term[i]]);
        if (term[4] === 0) constant += product;
        else if (term[4] === 1) linear += product;
        else throw Error("unexpected final degree");
      }
      let total = 0n;
      for (const [x, weight] of quadrature[4]) {
        const tree = constant + multDen(linear,x);
        const sum = scaleSum + multDen(lastRatio,x);
        let denominator = multDen(tree,tree);
        for (let i=0; i<3; i++) denominator = multDen(denominator,sum);
        if (denominator < unit) throw Error("denominator below one");
        const bias = upper ? denominator-1n : 0n;
        total += (weight*unit + bias)/denominator;
      }
      return total;
    }
    let total = 0n;
    for (const [x, weight] of quadrature[depth]) {
      powers[depth][1] = x;
      powers[depth][2] = multDen(x,x);
      powers[depth][3] = multDen(powers[depth][2],x);
      const ratio = multDen(lastRatio,x);
      total += multWeight(weight,visit(depth+1, ratio, scaleSum+ratio));
    }
    return total;
  }
  return visit(0, unit, unit);
}

const result = {};
for (const mode of ["lower", "upper"]) {
  const upper = mode === "upper";
  const rules = {};
  for (const [a, rows] of Object.entries(data.rules[mode])) {
    rules[a] = rows.map(row => row.map(v => {
      if (!Number.isSafeInteger(v) || v < 0) throw Error("invalid dyadic numerator");
      return BigInt(v) << (bits-48n);
    }));
  }
  let total = 0n;
  for (const sector of data.sectors) {
    total += BigInt(sector.multiplicity) * sectorSum(sector, rules, upper);
  }
  // The Python driver checks these rational pi bounds using Machin's identity.
  const numerator = 8n * total * 10n**36n;
  const denominator = (upper ? 3141592653589793238n : 3141592653589793239n) * unit;
  const scaled = (numerator + (upper ? denominator-1n : 0n)) / denominator;
  if (scaled >= 10n**18n) throw Error("unexpected probability");
  result[mode] = "0." + scaled.toString().padStart(18, "0");
}
console.log(JSON.stringify({order: data.order, sectors: data.sectors.length, ...result}));
