# prints the Lean tables of the Christoffel symbols and of their tau and theta derivatives
load('gowdy_ricci.sage')
def lean(f):
    f=K(f)
    if f==0: return '0'
    n,d=f.numerator(),f.denominator()
    c=d.monomials()[0]; dc=d.monomial_coefficient(c); de=c.exponents()[0]
    out=[]
    for m in n.monomials():
        co=QQ(n.monomial_coefficient(m)/dc); ex=[a-b for a,b in zip(m.exponents()[0],de)]
        fs=[]
        if co not in (1,-1): fs.append('(%s)'%abs(co) if abs(co).denominator()==1 else '(%s / %s)'%(abs(co).numerator(),abs(co).denominator()))
        for v,e in zip(names,ex):
            if e==0: continue
            b='j.'+v if e>0 else 'j.'+v+'⁻¹'
            fs.append(b if abs(e)==1 else b+' ^ %d'%abs(e))
        out.append(('-' if co<0 else '+',' * '.join(fs) if fs else '1'))
    s=' '.join(a+' '+b for a,b in out)
    if s[0]=='+': return s[2:]
    return '-('+out[0][1]+') '+' '.join(a+' '+b for a,b in out[1:]) if len(out)>1 else '-('+out[0][1]+')'
def table(T,name,doc):
    print('/-- %s -/'%doc); print('def %s (j : Jet) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ'%name)
    for k in range(4):
        rows=[', '.join(lean(T(k,i,jj)) for jj in range(4)) for i in range(4)]
        print('  | %d => !![%s]'%(k,';\n      '.join(rows)))
    print()
table(lambda k,i,j:G[k][i][j],'gam','The Christoffel symbols `gam j k i i\' = Γ^k_{i i\'}` in the jet.')
table(lambda k,i,j:D(0,G[k][i][j]),'gamT','The `τ`-derivatives of the symbols.')
table(lambda k,i,j:D(1,G[k][i][j]),'gamX','The `θ`-derivatives of the symbols.')
