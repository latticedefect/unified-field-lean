def go(p,qs):
    M=ModularSymbols(Gamma0(p),4,sign=1).cuspidal_submodule(); w=M.atkin_lehner_operator(p).matrix(); d=M.dimension(); I=identity_matrix(QQ,d); c=sqrt((w^2)[0,0]); w=w/c
    assert w^2==I
    out=[p,'dim',d]
    for e in (1,-1):
        K=(w-e*I).left_kernel(); out.append((e,K.dimension(),{q:M.T(q).matrix().restrict(K).trace() for q in qs}))
    print(*out,'h(-p)=',QuadraticField(-p).class_number())
go(167,[2,3,5,7])
for p in (23,47,263): go(p,[])
