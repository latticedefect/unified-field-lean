import os,re,collections,subprocess,sys
D="/private/tmp/claude-501/s/353932064416/scratchpad"
roots={lib:[l.split()[1] for l in open(lib+".lean",encoding="utf-8") if l.startswith("import ")] for lib in ["Solutions","Theorems","Vendor"]}
allm=[m for lib in ["Solutions","Theorems","Vendor"] for m in roots[lib]]
IMP=re.compile(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)')
def src(m): return m.replace(".","/")+".lean"
rev=collections.defaultdict(set); seen=set(); stack=list(allm)
while stack:
    m=stack.pop()
    if m in seen: continue
    seen.add(m)
    if not os.path.exists(src(m)): continue
    for l in open(src(m),encoding="utf-8"):
        mm=IMP.match(l)
        if mm:
            d=mm.group(1); rev[d].add(m)
            if d not in seen: stack.append(d)
def dependents(seed):
    out=set(); q=[seed]
    while q:
        m=q.pop()
        if m in out: continue
        out.add(m); q.extend(rev[m])
    return out
def mapcost(s): return sum(1 for m in s if m.startswith("Theorems.") or m.startswith("Vendor.Whole."))
excluded=set(dependents("Vendor.Dec13.TieOut")); log=[]
for it in range(25):
    imps=[m for m in allm if m not in excluded and os.path.exists(".lake/build/lib/lean/"+src(m)[:-5]+".olean")]
    open(f"{D}/imports_only.lean","w").write("".join(f"import {m}\n" for m in imps))
    r=subprocess.run(["lake","env","lean",f"{D}/imports_only.lean"],capture_output=True,text=True)
    msg=(r.stdout+r.stderr)
    mm=re.search(r"import (\S+) failed, environment already contains '([^']+)' from (\S+)",msg)
    if r.returncode==0: print("imports ok after",it,"clashes"); break
    if not mm: print("other error:",msg[:400]); break
    a,name,b=mm.group(1),mm.group(2),mm.group(3)
    da,db=dependents(a),dependents(b)
    pick,cost=(a,da) if mapcost(da)<=mapcost(db) else (b,db)
    log.append(f"{name}: {a} (map cost {mapcost(da)}) vs {b} (map cost {mapcost(db)}); left out {pick} and {len(cost)} dependents")
    print(log[-1],flush=True)
    excluded|=cost
open(f"{D}/clash_log.txt","w").write("\n".join(log)+"\n")
open(f"{D}/excluded.txt","w").write("\n".join(sorted(m for m in excluded if m in set(allm)))+"\n")
imps=[m for m in allm if m not in excluded and os.path.exists(".lake/build/lib/lean/"+src(m)[:-5]+".olean")]
imports="".join(f"import {m}\n" for m in imps)
for s in ["routes","graph"]:
    out=[];done=False
    for l in open(f"scripts/{s}.lean",encoding="utf-8").read().split("\n"):
        if l.startswith(("import Solutions","import Theorems","import Vendor")):
            if not done: out.append(imports.rstrip("\n")); done=True
            continue
        out.append(l)
    open(f"{D}/{s}_built.lean","w",encoding="utf-8").write("\n".join(out))
print("imports",len(imps),"excluded in roots",len([m for m in excluded if m in set(allm)]))
