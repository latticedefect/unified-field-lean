import re, os, subprocess, sys, time
os.chdir('/Users/tomblackburn/Developer/rh-lean')
def path(m): return m.replace('.','/')+'.lean'
def built(m): return os.path.exists('.lake/build/lib/lean/'+m.replace('.','/')+'.olean')
deps={}
stack=['Vendor.P2M.Theorems.Thm_FiniteFields_dwork_rationality_explicit']
while stack:
    m=stack.pop()
    if m in deps or not os.path.exists(path(m)): continue
    ds=[]
    for line in open(path(m)):
        mm=re.match(r'import\s+(\S+)',line)
        if mm and os.path.exists(path(mm.group(1))): ds.append(mm.group(1))
    deps[m]=ds; stack.extend(ds)
todo=[m for m in deps if not built(m)]
log=open('/private/tmp/claude-501/s/419967833900/scratchpad/build_dwork.log','a')
while todo:
    ready=[m for m in todo if all(built(d) for d in deps[m])]
    if not ready:
        log.write('stuck: '+str(todo)+'\n'); log.flush(); sys.exit(1)
    m=ready[0]
    t=time.time()
    r=subprocess.run(['lake','build',m],capture_output=True,text=True)
    log.write(f'{m} rc={r.returncode} {time.time()-t:.0f}s\n'); log.flush()
    if r.returncode!=0:
        log.write(r.stdout[-3000:]+r.stderr[-2000:]+'\n'); log.flush(); sys.exit(1)
    todo.remove(m)
log.write('done\n')
