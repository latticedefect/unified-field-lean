import re,glob,os,sys
root=sys.argv[1]
idp=re.compile(r'(?:arXiv[:\s/a-z.()\[\]]{0,30}?|gr-qc/|hep-th/|hexagon:)(\d{4}\.\d{4,5}|\d{7})',re.I)
kw=re.compile(r'black|hole|kerr|entrop|gravit|horizon|bekenstein|hawking|cosmolog|BKL|AdS|spin foam|spacetime|myers|ergo|wheeler|attractor|throat',re.I)
out={}
for d,_,fs in os.walk(root):
    if '/sage' in d or 'Refs/notes' in d: continue
    for f in fs:
        if not f.endswith(('.md','.txt')): continue
        t=open(os.path.join(d,f),errors='ignore').read()
        for m in idp.finditer(t):
            c=t[max(0,m.start()-170):m.end()+60].replace('\n',' ')
            if kw.search(c): out.setdefault(m.group(1),[]).append((os.path.relpath(os.path.join(d,f),root),c))
for k,v in sorted(out.items(),key=lambda x:-len(x[1])):
    v.sort(key=lambda x:len(x[1])); print(k,len(v),v[0][0],'|',v[len(v)//2][1][:300]); 
