"""Run inside 'lake env' for mathlib commit 0df444a using Lean 4.33.1."""
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
source = Path(sys.argv[1]).read_text(encoding="utf-8")
expected = "b7c0a04299e5e357ab449492ab7305c9c0db311b6665e3af6405960c7bc248b1"
if hashlib.sha256(source.encode()).hexdigest() != expected:
    sys.exit("The supplied Triangle.lean differs from Jandhyala's pinned original.")
if "version 4.33.1" not in subprocess.check_output(["lean", "--version"], text=True):
    sys.exit("This reproducibility check uses Lean 4.33.1.")
# Upstream uses Lean 4.34.0. Its final needle-limit arithmetic leaves two
# goals on 4.33.1. Exact source hash above ensures this edit changes only that tactic.
old = "  convert h using 2\n  norm_num\n"
if source.count(old) != 1:
    sys.exit("Expected exactly one compatible needle-limit proof.")
with tempfile.TemporaryDirectory() as directory:
    build = Path(directory)
    upstream = build / "EnclosingCopy/Enclosing/Triangle.lean"
    upstream.parent.mkdir(parents=True)
    upstream.write_text(source.replace(old, "  convert h using 2 <;> norm_num\n"), encoding="utf-8")
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join([directory, env.get("LEAN_PATH", "")])
    for src, srcroot, module in [(upstream, build, upstream.with_suffix(".olean")),
                                 (root/"SortedTriangleAdapter.lean", root, build/"SortedTriangleAdapter.olean"),
                                 (root/"TriangleRange.lean", root, build/"TriangleRange.olean"),
                                 (root/"ContainmentResult.lean", root, build/"ContainmentResult.olean")]:
        subprocess.run(["lean", "-j", "2", "--root=" + str(srcroot), "-o", str(module), str(src)],
                       env=env, check=True)
