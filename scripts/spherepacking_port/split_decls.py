# split_decls.py: split a Lean file into its top-level declarations, each with the namespaces, sections, opens and
# variables in force where it stands. Used on 2026-12-24 by gen_rest.py to compare OpenAI's SpherePacking.lean
# (github.com/openai/ten-proofs at 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6, Apache-2.0, blob
# e6117934a80142a8249356fdafa797eba030e920) with Vendor/P2M/Definitions/Def_SpherePacking.lean.
import re,sys,collections
MODS=r'(?:(?:private|protected|noncomputable|nonrec|unsafe|partial)\s+)*'
KW=r'(theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|example|irreducible_def)'
DECL=re.compile(r'^'+MODS+KW+r'\b\s*(.*)$')
STARTERS=re.compile(r'^(namespace|section|noncomputable section|end|open|variable|universe|set_option|attribute|notation|scoped|local|infix|infixl|infixr|prefix|postfix|macro|syntax|omit|include|export|mutual|import|#|@\[|/-|--)')
ATTR_END={}
def parse(path):
    ATTR_END.clear()
    L=open(path).read().split('\n')
    items=[]; i=0; n=len(L)
    stack=[]  # (kind,name)
    def ns():
        return '.'.join(x[1] for x in stack if x[0]=='ns')
    while i<n:
        line=L[i]
        if line.strip()=='' : items.append(('blank',i,i+1,None)); i+=1; continue
        if line.startswith('/-') and not line.startswith('/--'):
            j=i
            while '-/' not in L[j]: j+=1
            items.append(('comment',i,j+1,None)); i=j+1; continue
        # gather prefix lines (docstring, attributes, `... in`)
        j=i; pre=i
        if L[j].startswith('/--'):
            while '-/' not in L[j]: j+=1
            j+=1
        while j<n and (L[j].startswith('@[') or L[j].startswith('/--') or re.match(r'^(open|omit|include|set_option|variable)\b.*\bin\s*$',L[j])):
            if L[j].startswith('/--'):
                while '-/' not in L[j]: j+=1
                j+=1
                continue
            # attribute may span lines
            if L[j].startswith('@['):
                k=j; depth=0; pos=None
                while True:
                    for ci,ch in enumerate(L[k]):
                        if ch=='[': depth+=1
                        elif ch==']':
                            depth-=1
                            if depth==0: pos=ci; break
                    if pos is not None or k+1>=n: break
                    k+=1
                rest=L[k][pos+1:].strip() if pos is not None else ''
                if rest and DECL.match(rest):
                    ATTR_END[j]=(k,pos); break
                j=k+1
            else:
                j+=1
                while j<n and L[j].strip()=='': j+=1
        head=L[j] if j<n else ''
        hs=head
        if hs.startswith('@[') and j in ATTR_END and ATTR_END[j][0]==j:
            hs=hs[ATTR_END[j][1]+1:].strip()
        m=DECL.match(hs)
        if m:
            k=j+1
            while k<n and not (L[k].strip()!='' and not L[k][0].isspace() and STARTERS.match(L[k]) ) and not (L[k].strip()!='' and not L[k][0].isspace() and DECL.match(L[k])):
                k+=1
            # trim trailing blanks
            e=k
            while e>j+1 and L[e-1].strip()=='': e-=1
            kind=m.group(1); rest=m.group(2)
            private='private' in hs.split(kind)[0]
            name=None
            if kind=='instance':
                mm=re.match(r'^(?:\(priority[^)]*\)\s*)?([A-Za-z_][\w.\']*)\s*(?=[:\[({]|$)',rest)
                if mm and not rest.startswith(':'): name=mm.group(1)
            elif kind!='example':
                mm=re.match(r'^([^\s:({\[]+)',rest)
                name=mm.group(1) if mm else None
            q=None
            if name:
                q=name[7:] if name.startswith('_root_.') else ((ns()+'.' if ns() else '')+name)
            hdr=' '.join(' '.join(L[j:e]).split())
            hdr=re.split(r':=|\bwhere\b',hdr)[0]
            items.append(('decl',pre,e,dict(kind=kind,name=name,q=q,private=private,hdr=hdr)))
            i=e; continue
        if pre!=j:  # docstring/attrs not followed by a decl we know: keep as other
            items.append(('other',pre,j+1,None)); i=j+1; continue
        m=re.match(r'^namespace\s+(\S+)',line)
        if m: stack.append(('ns',m.group(1)))
        elif re.match(r'^(noncomputable\s+)?section\b',line): stack.append(('sec',line.split('section',1)[1].strip()))
        elif re.match(r'^end\b',line):
            if stack: stack.pop()
        # multi-line non-decl statement (e.g. notation, variable spanning lines)
        k=i+1
        while k<n and L[k].strip()!='' and L[k][0].isspace(): k+=1
        items.append(('other',i,k,dict(depth=len(stack),text=' '.join(' '.join(L[i:k]).split()))))
        i=k
    return L,items
if __name__=='__main__':
    L,items=parse(sys.argv[1])
    c=collections.Counter(x[0] for x in items)
    d=[x[3] for x in items if x[0]=='decl']
    print(sys.argv[1].split('/')[-1],'lines',len(L),dict(c))
    print(' kinds',dict(collections.Counter(x['kind'] for x in d)),'| private',sum(x['private'] for x in d),'| unnamed',sum(1 for x in d if not x['name']))
    covered=sum(x[2]-x[1] for x in items)
    print(' lines covered',covered)
    oth=collections.Counter(x[3]['text'].split()[0] for x in items if x[0]=='other' and x[3])
    print(' other starters',dict(oth))
