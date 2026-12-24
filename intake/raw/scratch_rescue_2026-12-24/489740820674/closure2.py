import subprocess, re, sys, json
R="AndrewVSutherland/alpoge-anon-claude"; REF="91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14"
root=sys.argv[1]; start=sys.argv[2]; cap=int(sys.argv[3])
def raw(path):
    p=subprocess.run(["gh","api",f"repos/{R}/contents/{path}?ref={REF}","-H","Accept: application/vnd.github.raw"],capture_output=True,text=True)
    return p.stdout if p.returncode==0 else None
seen={}; ext=set(); todo=[start]; missing=[]
while todo and len(seen)<cap:
    m=todo.pop()
    if m in seen: continue
    src=raw(f"{root}/{m.replace('.','/')}.lean")
    if src is None: missing.append(m); seen[m]=None; continue
    imps=re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)',src,re.M)
    decl=re.findall(r'^(?:private |protected |noncomputable )*(?:theorem|def|abbrev|structure|lemma|instance)\s+([\w.]+)',src,re.M)
    seen[m]=(len(src.encode()),src.count("\n"),src.count("sorry"),len(decl))
    for i in imps:
        if i.startswith("Mathlib") or i in("Lean","Std","Batteries","Aesop","Qq") or i.split(".")[0] in("Lean","Std","Batteries","Aesop","Qq","Init","Plausible","ProofWidgets"): ext.add(i)
        else: todo.append(i)
ok={k:v for k,v in seen.items() if v}
json.dump({"seen":seen,"ext":sorted(ext),"todo_left":len(todo),"missing":missing},open(sys.argv[4],"w"))
print("files",len(ok),"bytes",sum(v[0] for v in ok.values()),"lines",sum(v[1] for v in ok.values()),"sorry",sum(v[2] for v in ok.values()),"unvisited",len(set(todo)-set(seen)),"missing",missing[:5])
from collections import Counter
c=Counter(".".join(k.split(".")[:3]) for k in ok)
for k,v in c.most_common(25): print(f"{v:5d} {k}")
