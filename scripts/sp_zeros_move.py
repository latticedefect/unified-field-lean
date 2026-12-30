#!/usr/bin/env python3
"""Move the four dimension-24 magic-function files the first move left out (they are outside the closure of
`SpherePacking.Dim24.MainTheorem`): the double zeros of `a` and `b` at the Leech radii and the special values of `f`.

Tom, 2026-12-30: "Port and prove it / Port the 4 unported files, prove Euler–Poisson, derive f′(2) and the τ(2) relation".
Same source and transform as `scripts/sp_dim24_move.py` (which this drives, seed by seed); a file that exists is never
overwritten. Usage: python3 scripts/sp_zeros_move.py [--write]
"""
import importlib.util, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
spec = importlib.util.spec_from_file_location("d24", os.path.join(ROOT, "scripts/sp_dim24_move.py"))
d24 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(d24)

SEEDS = ["SpherePacking.Dim24.MagicFunction.A.Zeros.ContourIdentities",
         "SpherePacking.Dim24.MagicFunction.A.Zeros.DoubleZeros",
         "SpherePacking.Dim24.MagicFunction.B.Zeros",
         "SpherePacking.Dim24.MagicFunction.F.SpecialValues"]
OLD = 'Tom, 2026-12-24: "Move the dimension 24 proof in too".'
NEW = 'Tom, 2026-12-30: "Port the 4 unported files".'

if __name__ == "__main__":
    for s in SEEDS:
        d24.SEED = s
        d24.main()
    if "--write" in sys.argv:
        for s in SEEDS:
            p = os.path.join(d24.DST, d24.dst_rel(s))
            t = open(p).read()
            if OLD in t[:600]:
                open(p, "w").write(t.replace(OLD, NEW, 1))
