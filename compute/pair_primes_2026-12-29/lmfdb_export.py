"""All level-one Maass forms of the LMFDB's rigorous table, from one export through the LMFDB connector, split by parity.
Usage: python3 -I lmfdb_export.py <export.jsonl> <out_dir>   -> out_dir/maass_odd.json, out_dir/maass_even.json

The export (2026-12-29, the LMFDB connector's export_query, format jsonl, one call, 2202 rows, 45.9 MB, downloaded once) was
  SELECT r.maass_label, r.symmetry, r.spectral_parameter::float8 AS r,
         (SELECT max(e) FROM unnest(c.coefficient_errors) e)::float8 AS err, c.coefficients::float8[] AS coefficients
  FROM maass_rigor r JOIN maass_rigor_coefficients c ON c.maass_label = r.maass_label
  WHERE r.level = 1 AND r.weight = 0 ORDER BY r.symmetry, r.spectral_parameter
symmetry 1 is odd (1092 forms, r 9.5337 to 177.9845), 0 is even (1110 forms, r 13.7798 to 184.9240); every form has a(n) for
n <= 1000, a(1) = 1, |a(p)| <= 2, largest rigorous error 1.5e-66. The odd forms are the table's waves (RH.GLnWaves.isEigenform);
the first 60 are those of mirror_maass.py, identical. Writes lists of {"label", "r", "err", "a"} sorted by r, the format of
tablewaves.py, clockturn.py and paritybias.py."""
import json, os, sys

rows = [json.loads(line) for line in open(sys.argv[1])]
for sym, name in ((1, "odd"), (0, "even")):
    fs = sorted(({"label": x["maass_label"], "r": x["r"], "err": x["err"] or 0.0, "a": x["coefficients"]}
                 for x in rows if x["symmetry"] == sym), key=lambda f: f["r"])
    N = min(len(f["a"]) for f in fs)
    for f in fs:
        f["a"] = f["a"][:N]
    primes = [p for p in range(2, N + 1) if all(p % q for q in range(2, int(p ** .5) + 1))]
    assert all(f["a"][0] == 1 for f in fs) and len({f["label"] for f in fs}) == len(fs)
    print(f"{name}: {len(fs)} forms, r {fs[0]['r']:.4f} to {fs[-1]['r']:.4f}, N = {N}, largest error {max(f['err'] for f in fs):.1e}, "
          f"max |a(p)| {max(abs(f['a'][p - 1]) for f in fs for p in primes):.4f}")
    json.dump(fs, open(os.path.join(sys.argv[2], f"maass_{name}.json"), "w"))
