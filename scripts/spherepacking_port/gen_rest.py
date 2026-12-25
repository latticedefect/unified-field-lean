# gen_rest.py: write Vendor/Whole/Dec24/MetricCodes/SpherePackingRest.lean, OpenAI's SpherePacking.lean minus the
# declarations already in Vendor/P2M/Definitions/Def_SpherePacking.lean (compared as text; none differed). Run on
# 2026-12-24 on the file fetched from github.com/openai/ten-proofs at 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6
# (Apache-2.0, blob e6117934a80142a8249356fdafa797eba030e920). The paths below are those of that run; pass the
# upstream file's path where the script reads it. No proof line is changed by the script.
import sys,re
S=sys.argv[1]; sys.path.insert(0,S+'/tools')
from split_decls import parse
UL,UI=parse(S+'/dl_ten_proofs/SpherePacking.lean'); UI=list(UI)
DL,DI=parse('Vendor/P2M/Definitions/Def_SpherePacking.lean'); DI=list(DI)
def key(info): return info['q'] or ('#'+re.sub(r'\bprivate\s+','',info['hdr']))
def norm(L,a,b):
    t=' '.join(re.sub(r'--.*$','',l) for l in L[a:b]); t=re.sub(r'/--.*?-/','',t); t=re.sub(r'\bprivate\s+','',t); return ' '.join(t.split())
D={key(i):norm(DL,a,b) for k,a,b,i in DI if k=='decl'}
uo=[' '.join(re.sub(r'--.*$','',i['text']).split()) for k,a,b,i in UI if k=='other' and i]
do=[' '.join(i['text'].split()) for k,a,b,i in DI if k=='other' and i and i['text']!='set_option autoImplicit true']
print('skeleton lines: upstream',len(uo),'tree',len(do),'equal',uo==do)
hdr='''import Vendor.P2M.Definitions.Def_SpherePacking
-- PORT: this file is SpherePacking.lean of github.com/openai/ten-proofs at commit 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6
-- (Apache-2.0; 55,616 lines; git blob e6117934a80142a8249356fdafa797eba030e920), less the %d declarations that the tree already
-- holds with the same text in Vendor.P2M.Definitions.Def_SpherePacking: every definition, structure and instance of the source and
-- %d of its theorems. What is here is the source's other %d theorems and lemmas, in the source's order, inside the source's
-- namespaces, sections, `open` and `variable` lines. The source's two `attribute [instance]` lines are in Def_SpherePacking and are
-- left out. Lines changed for this pin carry a `-- PORT:` comment.
-- PORT: the source's project compiles with autoImplicit on; the Vendor library has it off.
set_option autoImplicit true
'''
body=[]; kept=dropped=diff=0
for k,a,b,info in UI:
    if k=='comment': body.append(('c','\n'.join(UL[a:b])))
    elif k=='blank': body.append(('b',''))
    elif k=='other':
        t=info['text'] if info else ''
        if t.startswith('import '): body.append(('h',None)); continue
        if t.startswith('attribute [instance]'): continue
        body.append(('o','\n'.join(UL[a:b])))
    else:
        kk=key(info)
        if kk in D:
            dropped+=1
            if norm(UL,a,b)!=D[kk]: diff+=1
        else:
            kept+=1; body.append(('d','\n'.join(UL[a:b])))
nth=sum(1 for k,a,b,i in DI if k=='decl' and i['kind'] in('theorem','lemma'))
text=[]
for kind,t in body:
    if kind=='h': text.append((hdr%(dropped,nth,kept)).rstrip('\n'))
    elif kind=='b':
        if text and text[-1]!='': text.append('')
    else: text.append(t)
res='\n'.join(text).rstrip('\n')+'\n'
open('Vendor/Whole/Dec24/MetricCodes/SpherePackingRest.lean','w').write(res)
print('kept',kept,'| dropped',dropped,'(text differs:',diff,')| lines written',res.count('\n'))
