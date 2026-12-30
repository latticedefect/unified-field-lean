"""Fetch the LMFDB's rigorously computed odd level-one Maass forms (the billiard table's waves) and their coefficients.
DO NOT RUN. On 2026-12-29 the LMFDB website answered automated clients with a reCAPTCHA, so this stopped at once (as written).
Kept as the record of what was tried. LMFDB data now comes through the LMFDB connector (Tom 2026-12-29: "we have the mcp on the machine").
Usage: python3 -I fetch_maass.py <cache_dir> list            -> cache_dir/labels.json (all forms, sorted by r)
       python3 -I fetch_maass.py <cache_dir> fetch <k0> <k1>  -> cache_dir/<label>.json for the forms k0..k1-1 in r order
Public API through curl, one request a second, a plain client name; it stops at the first answer that is not JSON
(a challenge page is never answered or worked round). Coefficients a(1..1000), a(1) = 1, with their rigorous errors."""
import json, os, subprocess, sys, time
API = "https://www.lmfdb.org/api/"
def get(url):
    out = subprocess.run(["curl", "-s", "-m", "90", "-A", "math-research-client/1.0", API + url], capture_output=True, check=True).stdout
    try:
        return json.loads(out)
    except json.JSONDecodeError:
        sys.exit("the API did not answer with JSON (a challenge page?): stopping, nothing more is fetched")
def num(x):
    return float(x["data"]) if isinstance(x, dict) else float(x)
cache, cmd = sys.argv[1], sys.argv[2]
os.makedirs(cache, exist_ok=True)
if cmd == "list":
    rows, off = [], 0
    while True:
        d = get(f"maass_rigor/?level=1&weight=0&symmetry=1&_format=json&_fields=maass_label,spectral_parameter&_max_count=100&_offset={off}")
        rows += d["data"]
        if not d.get("next") or not d["data"]: break
        off += 100; time.sleep(1)
    out = sorted(({"label": r["maass_label"], "r": num(r["spectral_parameter"])} for r in rows), key=lambda r: r["r"])
    json.dump(out, open(os.path.join(cache, "labels.json"), "w"))
    print(len(out), "forms, r from", out[0]["r"], "to", out[-1]["r"])
else:
    labels = json.load(open(os.path.join(cache, "labels.json")))
    for f in labels[int(sys.argv[3]):int(sys.argv[4])]:
        path = os.path.join(cache, f["label"] + ".json")
        if os.path.exists(path): continue
        d = get(f"maass_rigor_coefficients/?maass_label={f['label']}&_format=json")["data"][0]
        a = [num(x) for x in d["coefficients"]]; e = max(num(x) for x in d["coefficient_errors"])
        json.dump({"label": f["label"], "r": f["r"], "a": a, "err": e}, open(path, "w"))
        print(f["label"], round(f["r"], 4), len(a), e, flush=True)
        time.sleep(1)
