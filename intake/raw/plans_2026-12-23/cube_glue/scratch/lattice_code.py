# Quick test: the code of the rule at the links of (Z/L)^4 modulo 2 and 3 (faceCode of RH.CubeGlue): dimension, the span of the cubes, what is left over (NumPy, seconds).
import itertools, numpy as np
def rank(M,p):
    M=M.copy()%p; r=0
    for c in range(M.shape[1]):
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        k=r+nz[0]; M[[r,k]]=M[[k,r]]; M[r]=M[r]*pow(int(M[r,c]),-1,p)%p
        o=np.nonzero(M[:,c])[0]; o=o[o!=r]; M[o]=(M[o]-np.outer(M[o,c],M[r]))%p; r+=1
        if r==M.shape[0]: break
    return r
def build(L):
    S=list(itertools.product(range(L),repeat=4)); ix={s:i for i,s in enumerate(S)}
    pr=[(a,b) for a in range(4) for b in range(a+1,4)]; F={(s,q):i for i,(s,q) in enumerate(itertools.product(S,pr))}
    sh=lambda s,m:tuple((v+(j==m))%L for j,v in enumerate(s)); ln=lambda s,m:4*ix[s]+m
    H=np.zeros((4*len(S),len(F)),dtype=np.int64)          # rule at each link (turn)
    for (s,(m,n)),j in F.items():
        for l,e in ((ln(s,m),1),(ln(sh(s,m),n),1),(ln(sh(s,n),m),-1),(ln(s,n),-1)): H[l,j]+=e
    C=[]                                                   # cubes, read outwards
    for s in S:
        for a,b,c in itertools.combinations(range(4),3):
            v=np.zeros(len(F),dtype=np.int64)
            for k,e in (((sh(s,c),(a,b)),1),((s,(a,b)),-1),((s,(a,c)),1),((sh(s,b),(a,c)),-1),((s,(b,c)),-1),((sh(s,a),(b,c)),1)): v[F[k]]+=e
            C.append(v)
    return H,np.array(C),len(F),len(S)
for L in (2,3):
    H,C,n,s=build(L)
    for p in (2,3):
        k=n-rank(H,p); c=rank(C,p); ok=not ((H@C.T)%p).any()
        print(f"L={L} mod {p}: faces {n}, words 3L^4+3 = {k}, cubes obey the rule {ok}, spanned by cubes {c}, left over {k-c}, cube weight {set(np.count_nonzero(C%p,axis=1).tolist())}, plane weight {L*L}")
