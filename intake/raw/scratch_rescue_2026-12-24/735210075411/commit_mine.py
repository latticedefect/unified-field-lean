# commit_mine.py MSGFILE OWNPATH... : edits() below go to the working copies and to HEAD's versions; the commit is built in a private index
import subprocess,sys,os
def sh(*a,inp=None,env=None): return subprocess.run(a,input=inp,capture_output=True,check=True,env=env).stdout.decode().strip()
def raw(rev,p): return subprocess.run(['git','show',f'{rev}:{p}'],capture_output=True,check=True).stdout.decode()
exec(open(sys.argv[1]).read())           # defines EDITS = {path: function}
msg=sys.argv[2]; own=sys.argv[3:]
new={p:f(open(p).read()) for p,f in EDITS.items()}
for p,t in new.items(): open(p,'w').write(t)
old=sh('git','rev-parse','HEAD'); blobs={p:sh('git','hash-object','-w','--stdin',inp=f(raw(old,p)).encode()) for p,f in EDITS.items()}
for p in own: blobs[p]=sh('git','hash-object','-w',p)
env=dict(os.environ,GIT_INDEX_FILE='/private/tmp/claude-501/s/735210075411/scratchpad/tmpindex')
if os.path.exists(env['GIT_INDEX_FILE']): os.remove(env['GIT_INDEX_FILE'])
sh('git','read-tree',old,env=env)
for p,b in blobs.items(): sh('git','update-index','--add','--cacheinfo',f'100644,{b},{p}',env=env)
tree=sh('git','write-tree',env=env); print(sh('git','diff','--stat',old,tree))
assert set(sh('git','diff','--name-only',old,tree).split())<=set(blobs)
c=sh('git','commit-tree',tree,'-p',old,'-F',msg); staged={l.split('\t')[1]:l.split()[1] for l in sh('git','ls-files','-s','--',*blobs).split('\n') if l}
sh('git','update-ref','-m','commit','refs/heads/main',c,old); print('main ->',c[:9])
for p,b in blobs.items():                # shared index: follow HEAD where it held HEAD's old version, else keep the other session's staged edit with mine added
    try: was=sh('git','rev-parse',f'{old}:{p}')
    except subprocess.CalledProcessError: was=None
    s=staged.get(p)
    if s==was or s is None: sh('git','update-index','--add','--cacheinfo',f'100644,{b},{p}')
    elif p in EDITS:
        t=EDITS[p](subprocess.run(['git','cat-file','blob',s],capture_output=True,check=True).stdout.decode()); sh('git','update-index','--cacheinfo',f"100644,{sh('git','hash-object','-w','--stdin',inp=t.encode())},{p}"); print('kept staged edit of another session in',p)
