import subprocess, os, re
R='/Users/tomblackburn/Developer/rh-lean/'; S='/private/tmp/claude-501/s/957847087435/scratchpad/'
src=open(S+'file.py').read()
# reuse the edit functions, not the file writes or the notes edits
a=src.index("head=lambda"); b=src.index("import os\nfor f,e in")
exec(src[a:b])
def git(*x, env=None, inp=None):
    r=subprocess.run(['git',*x],cwd=R,capture_output=True,text=True,input=inp,env=env)
    assert r.returncode==0,(x,r.stderr); return r.stdout.strip()
base=git('rev-parse','HEAD'); env=dict(os.environ,GIT_INDEX_FILE=S+'idx')
if os.path.exists(S+'idx'): os.remove(S+'idx')
git('read-tree',base,env=env)
new=[ 'Vendor/Whole/Dec23/ChemicalPotential','intake/raw/plans_2026-12-23/chemical_potential']
git('add',*new,env=env)
sh=[('dag/STATE.md',state_e),('dag/backlog.tsv',back_e),('scripts/intake_modules.tsv',mods_e),('scripts/viewer.py',view_e),('Vendor.lean',vend_e)]
for f,e in sh:
    t=subprocess.run(['git','show',base+':'+f],cwd=R,capture_output=True,text=True,check=True).stdout
    assert 'RH.ChemicalPotential' not in t
    h=git('hash-object','-w','--stdin',inp=e(t)); git('update-index','--cacheinfo','100644,'+h+','+f,env=env)
print(git('diff','--cached','--stat',base,env=env))
assert git('rev-parse','HEAD')==base,'HEAD moved'
r=subprocess.run(['git','commit','-q','-F',S+'msg'],cwd=R,env=env,capture_output=True,text=True); print(r.returncode,r.stdout,r.stderr)
assert git('rev-parse','HEAD~1')==base,'parent is not base'
git('reset','-q','--',*new,*[f for f,_ in sh])
print(git('log','-1','--format=%h parent %p')); print(git('show','--stat','--format=','HEAD'))
print('left on my paths:',git('status','--short','--',*new,*[f for f,_ in sh]))
