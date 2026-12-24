import json,re
C=json.load(open('/Users/tomblackburn/Developer/unified-field-lean/scripts/pipeline/units/unit30.json'))
out=[]
for n in C['nodes']:
    nid=n['rh'].replace('.','_')
    t=open(f'/Users/tomblackburn/Developer/unified-field-lean/Theorems/Thm_{nid}.lean',encoding='utf-8').read()
    i=t.index('namespace '); b=t[i:]
    b=re.sub(r'\n\n+','\n',b)
    out.append('#### '+n['rh']+'\n'+b)
open('stmts_dump.txt','w').write('\n'.join(out))
