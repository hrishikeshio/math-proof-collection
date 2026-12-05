"""Construct a rational, exactly equal-area four-curve drawing. Pillow renders the PNG.

From the workspace root on Windows, run the research CPU limiter before Python.
No optimization or search is used. All area and geometry checks use Fraction.
"""

from fractions import Fraction as Q
from pathlib import Path


START, END = Q(1, 2), Q(9, 2)
FLOOR, CEILING = Q(1, 6), Q(23, 6)
STATIONS = (START, Q(5, 2), END)
WIDTH = Q(1, 48)
RADIUS = Q(1, 4)
BASE_DENSITY = Q(1, 40)
MASS = 1 - 4 * BASE_DENSITY / 3


def raw(t, j):
    u = (t + 2*j) % 8
    return min(u, 8-u)


def height(u):
    if u < Q(1, 2):
        return Q(1, 3) + 4*u**3/3
    if u > Q(7, 2):
        return 4-height(4-u)
    return u


def kernel(t, s):
    v = (t-s)/WIDTH
    if abs(v) >= 1:
        return 0
    half_mass = 2*WIDTH/3
    normalizer = half_mass if s in (START, END) else 2*half_mass
    return (1-v*v)/normalizer


def density(t):
    return BASE_DENSITY + MASS*sum(kernel(t, s) for s in STATIONS)


def bump(t, s):
    v = (t-s)/RADIUS
    return (1-v*v)**2 if abs(v) < 1 else 0


def station_labels(t):
    return sorted(range(4), key=lambda j: raw(t, j))


def diamond(t, rank):
    return rank, (t-rank)//2


def faces(t):
    return ['floor'] + [diamond(t, rank) for rank in (1, 2, 3)] + ['ceiling']


# These boundaries include crossings, folded turns, height joins, and all
# changes in the time-density and graph-perturbation polynomials.
KNOTS = sorted({Q(k, 2) for k in range(1, 10)} |
               {s+d for s in STATIONS for d in (-RADIUS, -WIDTH, WIDTH, RADIUS)
                if START < s+d < END})
WEIGHTS = (41, 216, 27, 272, 27, 216, 41)


def nodes(a, b):
    # The 7-point closed Newton-Cotes rule is exact through degree seven.
    for i, w in enumerate(WEIGHTS):
        yield a+(b-a)*Q(i, 6), (b-a)*Q(w, 840)


def integral(fn):
    return sum(w*fn(t) for a, b in zip(KNOTS, KNOTS[1:]) for t, w in nodes(a, b))


def corrected(t, j, changes):
    return height(raw(t, j)) + sum(changes.get((s, j), 0)*bump(t, s) for s in STATIONS)


def compute_areas(changes):
    areas = {}
    for a, b in zip(KNOTS, KNOTS[1:]):
        midpoint = (a+b)/2
        labels, regions = station_labels(midpoint), faces(midpoint)
        for t, w in nodes(a, b):
            ys = [FLOOR] + [corrected(t, j, changes) for j in labels] + [CEILING]
            for region, lo, hi in zip(regions, ys, ys[1:]):
                areas[region] = areas.get(region, 0) + w*density(t)*(hi-lo)
    return areas


def solve():
    assert integral(density) == 3
    original = compute_areas({})
    assert len(original) == 11 and sum(original.values()) == 11
    changes = {}
    # The first station connects all five vertical gaps. Each remaining station
    # adds its three ordinary faces to the same bottom cell (a spanning tree).
    for i, s in enumerate(STATIONS):
        coefficient = integral(lambda t: density(t)*bump(t, s))
        shifts = [Q(0)]*4
        shifts[3] = original['ceiling']-1 if i == 0 else 0
        for r in (3, 2, 1):
            shifts[r-1] = shifts[r] + original[diamond(s, r)]-1
        for j, delta in zip(station_labels(s), shifts):
            changes[s, j] = delta/coefficient
    final = compute_areas(changes)
    assert all(area == 1 for area in final.values())
    # On each bump support the raw heights stay at least 1/2 apart. Any gap
    # reaching below 1/2 has its other endpoint >=1 and its transformed lower
    # endpoint <=1/2. Reflection handles the ceiling. Wall clearance is >=1/6.
    # For v=|t-s|/R in [0,1], old slope magnitude is >=(1-v/2)^2 and
    # |bump'|=16v(1-v^2). Now v(1-v^2)<=2v(1-v)<=(1-v/2)^2,
    # since the difference in the latter inequality equals (1-3v/2)^2.
    largest = max(map(abs, changes.values()))
    assert 2*largest < Q(1, 2) and largest < Q(1, 6)
    assert 16*largest < 1
    print('Each of the eleven rational integrals is exactly', list(final.values()))
    print('Maximum graph displacement:', largest, 'approximately', float(largest))
    return changes


def coordinate(t):
    def antiderivative(u):
        u = max(-1., min(1., u))
        return u - u**3/3
    x = float(BASE_DENSITY)*(t-float(START))
    for s in STATIONS:
        z, w = float(s), float(WIDTH)
        normalizer = 2/3 if s in (START, END) else 4/3
        x += float(MASS)*(antiderivative((t-z)/w)-antiderivative((float(START)-z)/w))/normalizer
    return x


def render(changes):
    from PIL import Image, ImageDraw, ImageFont

    scale, width, height_px = 2, 1050, 630
    left, right, top, bottom = 46, 1004, 111, 552
    image = Image.new('RGB', (width*scale, height_px*scale), '#faf9f6')
    draw = ImageDraw.Draw(image)
    def font(size, bold=False):
        for name in (('segoeuib.ttf', 'DejaVuSans-Bold.ttf') if bold else
                     ('segoeui.ttf', 'DejaVuSans.ttf')):
            try:
                return ImageFont.truetype(name, size*scale)
            except OSError:
                pass
        return ImageFont.load_default(size=size*scale)
    def text(x, y, value, size, bold=False, color='#21383c', anchor='lt'):
        draw.text((x*scale, y*scale), value, font=font(size, bold), fill=color, anchor=anchor)
    def pt(x, y):
        return (round((left+(right-left)*x/3)*scale),
                round((bottom-(bottom-top)*(y-float(FLOOR))/float(CEILING-FLOOR))*scale))

    text(left, 19, 'Four curves, eleven equal pieces', 35, True)
    text(left, 69, 'Each labeled region covers exactly one eleventh of the rectangle.', 21)
    # Sample each formula interval separately so both narrow and broad pieces
    # of time are rendered smoothly; integration uses exact fractions above.
    palettes = ['#d6eae7','#f6dfc8','#eeE3f5','#e5e8cb','#dae6f6','#f7e8ba']
    ordinary = [diamond(s, r) for s in STATIONS for r in (1, 2, 3)]
    colors = {f:palettes[i%len(palettes)] for i, f in enumerate(ordinary)}
    colors.update(floor='#e1e8ec', ceiling='#e1e8ec')
    curve_colors = ['#9b4930','#285c82','#23705d','#694e85']
    paths = [[] for _ in range(4)]
    for a, b in zip(KNOTS, KNOTS[1:]):
        labels, regions = station_labels((a+b)/2), faces((a+b)/2)
        samples = [float(a)+(float(b)-float(a))*i/60 for i in range(61)]
        columns = [[] for _ in range(6)]
        for t in samples:
            x = coordinate(t)
            ys = [float(corrected(t,j,changes)) for j in range(4)]
            for j, y in enumerate(ys):
                paths[j].append(pt(x,y))
            for c,y in zip(columns, [float(FLOOR)]+[ys[j] for j in labels]+[float(CEILING)]):
                c.append(pt(x,y))
        for i,f in enumerate(regions):
            draw.polygon(columns[i]+list(reversed(columns[i+1])), fill=colors[f])
    for path, color in zip(paths, curve_colors):
        draw.line(path, fill=color, width=3*scale, joint='curve')
    draw.rectangle((left*scale, top*scale, right*scale, bottom*scale),
                   outline='#455f62', width=2*scale)
    # Label near the area-bearing slices. In the two outer station bands a
    # point half-way across the band lies within 1/48 of the station.
    for i, s in enumerate(STATIONS):
        x = (0.48, 1.5, 2.52)[i]
        ys = sorted(float(corrected(float(s),j,changes)) for j in range(4))
        for low, high in zip(ys, ys[1:]):
            px, py = pt(x, (low+high)/2)
            text(px/scale, py/scale, '1/11', 21, True, anchor='mm')
    for y in ((float(FLOOR)+.5)/2,(float(CEILING)+3.5)/2):
        px,py = pt(1.5,y)
        text(px/scale,py/scale,'1/11',17,True,anchor='mm')
    text(left, 580, 'Follow any curve from left to right. It crosses each of the other three once.', 19)
    output = Path(__file__).with_name('four-equal.png')
    image.resize((width,height_px), Image.Resampling.LANCZOS).save(output)
    with Image.open(output) as result:
        assert result.size == (width,height_px)
        result.verify()
    print(output)


if __name__ == '__main__':
    render(solve())
