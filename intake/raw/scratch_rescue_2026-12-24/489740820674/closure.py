import subprocess, re, sys, os
R = "MichaelStollBayreuth/EllipticCurves"
MATHLIB = sys.argv[1]
def raw(path):
    return subprocess.run(["gh","api",f"repos/{R}/contents/{path}","-H","Accept: application/vnd.github.raw"],capture_output=True,text=True).stdout
seen, order, mathlib = {}, [], set()
todo = ["EllipticCurves.MordellWeil"]
while todo:
    m = todo.pop()
    if m in seen: continue
    src = raw(m.replace(".","/")+".lean")
    imps = re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)', src, re.M)
    seen[m] = (len(src.encode()), src.count("\n"), src.count("sorry"))
    for i in imps:
        if i.startswith("EllipticCurves"): todo.append(i)
        else: mathlib.add(i)
tot=0
for m in sorted(seen):
    b,l,s = seen[m]; tot+=b
    print(f"{b:7d} {l:5d} sorry={s} {m}")
print("files",len(seen),"bytes",tot)
missing=[i for i in sorted(mathlib) if not os.path.exists(os.path.join(MATHLIB, i.replace(".","/")+".lean"))]
print("mathlib imports:",len(mathlib),"missing at our pin:",len(missing))
for i in missing: print("  MISSING",i)
