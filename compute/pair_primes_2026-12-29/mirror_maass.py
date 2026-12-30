"""The table's waves from the LMFDB's public read-only database copy (devmirror.lmfdb.xyz, user and password lmfdb), the channel
the LMFDB documents for programmatic access. Run: uv run --with psycopg2-binary python -I mirror_maass.py <out.json> [max_forms]
One connection and one query. This is how the 60 forms of results_tablewaves.txt were got; further LMFDB data comes through the
LMFDB connector, never a per-form loop (Tom 2026-12-29: "you're hitting it too freuqnecy"). Writes the first max_forms odd level-one forms of maass_rigor in order of r, with a(1..N) as floats and the largest rigorous error."""
import json, sys
import psycopg2
out, k = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 6
con = psycopg2.connect(host="devmirror.lmfdb.xyz", port=5432, dbname="lmfdb", user="lmfdb", password="lmfdb", connect_timeout=20)
cur = con.cursor()
# One query, one round trip: the forms and their coefficients together (Tom 2026-12-29: "you're hitting it too freuqnecy").
cur.execute("""SELECT r.maass_label, r.spectral_parameter, c.coefficients, c.coefficient_errors
               FROM maass_rigor r JOIN maass_rigor_coefficients c ON c.maass_label = r.maass_label
               WHERE r.level = 1 AND r.weight = 0 AND r.symmetry = 1 ORDER BY r.spectral_parameter LIMIT %s""", (k,))
res = [{"label": lab, "r": float(r), "err": max(float(x) for x in e), "a": [float(x) for x in c]} for lab, r, c, e in cur.fetchall()]
con.close()
json.dump(res, open(out, "w"))
print(len(res), "forms with coefficients; n up to", min(len(f["a"]) for f in res), "-", max(len(f["a"]) for f in res), "; largest error", max(f["err"] for f in res))
