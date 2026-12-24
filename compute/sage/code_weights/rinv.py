import re,sys
lines=open(sys.argv[1]).read().splitlines()
for L in lines:
    name=L.split()[1]; g=[int(x) for x in re.findall(r'\d+', L.split(':=')[1])][:16]
    # chunk counts of weight-8 words
    def word(k):
        w=0
        for j in range(16):
            if (k>>j)&1: w^=g[j]
        return w
    chunks=[sum(1 for i in range(4096) if bin(word(4096*c+i)).count('1')==8) for c in range(16)]
    print(name, "chunks", chunks, sum(chunks))
    # right inverse R (32x16) with G R = I over F2: G[j][x] = bit x of g[j]
    G=[[ (g[j]>>x)&1 for x in range(32)] for j in range(16)]
    # find 16 pivot columns with invertible submatrix
    import itertools
    cols=[]; M=[]
    # gaussian on columns: pick columns greedily
    def rank(vecs):
        rows=[int(''.join(map(str,v)),2) for v in vecs]; r=0; basis=[]
        for v in rows:
            for b in basis: v=min(v, v^b)
            if v: basis.append(v); r+=1
        return r
    for x in range(32):
        cand=cols+[x]
        if rank([[G[j][c] for j in range(16)] for c in cand])==len(cand): cols=cand
        if len(cols)==16: break
    S=[[G[j][c] for c in cols] for j in range(16)]  # 16x16, invertible
    # invert S over F2
    n=16; A=[S[i][:]+[1 if i==k else 0 for k in range(n)] for i in range(n)]
    for c in range(n):
        p=next(r for r in range(c,n) if A[r][c]); A[c],A[p]=A[p],A[c]
        for r in range(n):
            if r!=c and A[r][c]: A[r]=[a^b for a,b in zip(A[r],A[c])]
    Sinv=[row[n:] for row in A]
    # R = P * Sinv, P: 32x16 selection with P[cols[t]][t]=1
    R=[[0]*16 for _ in range(32)]
    for t,c in enumerate(cols):
        for k in range(16): R[c][k]=Sinv[t][k]
    # check G R = I
    for j in range(16):
        for k in range(16):
            assert sum(G[j][x]*R[x][k] for x in range(32))%2==(1 if j==k else 0)
    print(name, "R ok, cols", cols)
    print("!![" + ";\n    ".join(", ".join(str(v) for v in row) for row in R) + "]")
