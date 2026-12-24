import sys, os, re, subprocess
root = '/Users/tomblackburn/Developer/rh-lean'
tracked = set(subprocess.run(['git','ls-files'],cwd=root,capture_output=True,text=True).stdout.split('\n'))
seen=set(); unt=[]
def walk(mod):
    if mod in seen: return
    seen.add(mod)
    rel = os.path.join(*mod.split('.'))+'.lean'
    p = os.path.join(root, rel)
    if not os.path.exists(p): return
    if rel not in tracked: unt.append(rel)
    for line in open(p):
        m = re.match(r'^import\s+(\S+)', line)
        if m: walk(m.group(1))
for m in sys.argv[1:]: walk(m)
for u in unt: print(u)
