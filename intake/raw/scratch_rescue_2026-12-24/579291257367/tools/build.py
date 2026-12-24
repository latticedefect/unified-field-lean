import os,re,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
src,out,lean,lp=sys.argv[1:5]
mods={}
for d,_,fs in os.walk(src):
    for f in fs:
        if f.endswith('.lean'):
            p=os.path.join(d,f); m=os.path.relpath(p,src)[:-5].replace('/','.')
            mods[m]=re.findall(r'^import\s+(\S+)',open(p).read(),flags=re.M)
deps={m:[i for i in v if i in mods] for m,v in mods.items()}
env=dict(os.environ,LEAN_PATH=out+':'+lp); env.pop('GH_TOKEN',None)
def run(m):
    r=m.replace('.','/'); o=f'{out}/{r}.olean'; os.makedirs(os.path.dirname(o),exist_ok=True); t=time.time()
    p=subprocess.run([lean,'-M','9000','-j','4','-DwarningAsError=true','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DmaxSynthPendingDepth=3','-DmaxHeartbeats=4000000','--tstack=400000','-R',src,'-o',o,f'{src}/{r}.lean'],env=env,capture_output=True,text=True)
    return m,p.returncode,time.time()-t,(p.stdout+p.stderr).strip()
done=set(); bad=set(); run_=set(); 
with ThreadPoolExecutor(3) as ex:
    fut={}
    while len(done)+len(bad)<len(mods):
        for m in mods:
            if m in done|bad|run_: continue
            if any(d in bad for d in deps[m]): bad.add(m); print('SKIP',m,flush=True); continue
            if all(d in done for d in deps[m]): run_.add(m); fut[ex.submit(run,m)]=m
        if not fut: continue
        f,_=wait(fut,return_when=FIRST_COMPLETED)
        for x in f:
            m,rc,t,log=x.result(); del fut[x]; run_.discard(m); (done if rc==0 else bad).add(m)
            print(('OK  ' if rc==0 else 'FAIL'),f'{t:6.1f}s',m,flush=True)
            if log: print(log[:3000],flush=True)
print('ok',len(done),'bad',len(bad))
