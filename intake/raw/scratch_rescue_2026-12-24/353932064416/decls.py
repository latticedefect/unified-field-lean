import re,glob,sys,collections
DECL=re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|unsafe|partial)\s+)*(theorem|lemma|def|abbrev|instance|structure|class|inductive)\s+([^\s:({\[]+)')
def decls(path):
    out={}; stack=[]
    for i,l in enumerate(open(path,encoding="utf-8"),1):
        m=re.match(r'^namespace (\S+)',l)
        if m: stack.append(("ns",m.group(1))); continue
        m=re.match(r'^(?:noncomputable )?section\b\s*(\S*)',l)
        if m: stack.append(("sec",m.group(1))); continue
        if re.match(r'^end\b',l) and stack: stack.pop(); continue
        if re.match(r'^\s*private\s',l): continue
        m=DECL.match(l)
        if m and m.group(1)!="instance":
            ns=".".join(n for k,n in stack if k=="ns"); nm=m.group(2)
            full=nm[len("_root_."):] if nm.startswith("_root_.") else (ns+"."+nm if ns else nm)
            out[full]=i
    return out
stoll={}
for f in glob.glob("Vendor/Whole/Dec19/MordellWeil/**/*.lean",recursive=True):
    for n,i in decls(f).items(): stoll[n]=(f,i)
others=collections.defaultdict(list)
for f in glob.glob("Vendor/**/*.lean",recursive=True)+glob.glob("Definitions/*.lean")+glob.glob("Ports/**/*.lean",recursive=True):
    if "/Dec19/MordellWeil/" in f: continue
    for n,i in decls(f).items():
        if n in stoll: others[n].append((f,i))
for n in sorted(others):
    print(n, "|", stoll[n][0].split("MordellWeil/")[1], stoll[n][1], "|", "; ".join(f"{a}:{b}" for a,b in others[n][:3]))
print(len(others),"shared names")
