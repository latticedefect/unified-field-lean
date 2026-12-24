import subprocess, sys, os
def git(*a, inp=None, env=None):
    return subprocess.run(['git',*a], input=inp, capture_output=True, check=True, env=env).stdout
def rep1(s, a, b):
    assert s.count(a)==1, (s.count(a), a[:70]); return s.replace(a,b)
REVIEWED='e71e67233b7a901d133a27df5306f7098703461a'
def e_vendor(s):
    return rep1(s,"import Vendor.Whole.Dec23.DeuringBridge.CMReduction\n",
      "import Vendor.Whole.Dec23.DeuringBridge.CMReduction\nimport Vendor.Whole.Dec23.DeuringBridge.CMReductionSeven\n")
SHARED={'Vendor.lean':e_vendor}
WORK=['Vendor/Whole/Dec23/DeuringBridge/CMReduction.lean','dag/STATE.md','dag/backlog.tsv','dag/plans/2026-12-23_priorities.md',
      'LIVE_PROOF.md','intake/raw/plans_2026-12-22/hartnoll_adelic/BKL_ARITHMETIC.md','intake/raw/plans_2026-12-22/hartnoll_adelic/NOTES.md',
      'intake/raw/plans_2026-11-21/closed_polynomial/NOTES.md','intake/raw/plans_2026-12-23/deuring_bridge/NOTES.md',
      'intake/raw/plans_2026-12-23/deuring_bridge/Axioms.lean','intake/raw/plans_2026-12-23/deuring_bridge/axioms.out']
NEW=['Vendor/Whole/Dec23/DeuringBridge/CMReductionSeven.lean','intake/raw/plans_2026-12-23/deuring_bridge/scratch/cm28_kernel.sage','intake/raw/plans_2026-12-23/deuring_bridge/scratch/cm28_kernel.out','intake/raw/plans_2026-12-23/deuring_bridge/scratch/cm7_certs.sage','intake/raw/plans_2026-12-23/deuring_bridge/scratch/cm7_certs.out','intake/raw/plans_2026-12-23/deuring_bridge/scratch/cm7_subst_certs.sage','intake/raw/plans_2026-12-23/deuring_bridge/scratch/cm7_subst_certs.out']
msg=sys.argv[1]; idx=sys.argv[2]
old=git('rev-parse','HEAD').decode().strip()
for p in WORK:  # the working copy is HEAD plus my edits only as reviewed against REVIEWED
    assert git('rev-parse',f'{old}:{p}')==git('rev-parse',f'{REVIEWED}:{p}'), ('changed since review', p)
env=dict(os.environ, GIT_INDEX_FILE=idx)
if os.path.exists(idx): os.remove(idx)
git('read-tree', old, env=env)
blobs={}
for p,f in SHARED.items():
    h=git('show', f'{old}:{p}').decode(); nh=f(h)
    b=git('hash-object','-w','--stdin', inp=nh.encode()).decode().strip(); blobs[p]=b
    git('update-index','--cacheinfo',f'100644,{b},{p}', env=env)
for p in WORK+NEW:
    b=git('hash-object','-w',p).decode().strip(); blobs[p]=b
    git('update-index','--add','--cacheinfo',f'100644,{b},{p}', env=env)
names=sorted(git('diff','--cached','--name-only',old, env=env).decode().split())
assert names==sorted(list(SHARED)+WORK+NEW), names
tree=git('write-tree', env=env).decode().strip()
new=git('commit-tree',tree,'-p',old,'-F',msg).decode().strip()
git('update-ref','refs/heads/main',new,old)
print('committed',new,'on',old)
for p in WORK+NEW:
    git('update-index','--add','--cacheinfo',f'100644,{blobs[p]},{p}')
for p,f in SHARED.items():
    cur=git('ls-files','-s','--',p).decode().split()
    ci=git('cat-file','-p',cur[1]).decode()
    nb=blobs[p] if ci==git('show',f'{old}:{p}').decode() else git('hash-object','-w','--stdin',inp=f(ci).encode()).decode().strip()
    git('update-index','--cacheinfo',f'100644,{nb},{p}')
    print('index', p, 'clean' if nb==blobs[p] else 'their-staged')
