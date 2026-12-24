import re,sys
from math import comb
lines=open(sys.argv[1]).read().splitlines()
for L in lines:
    name=L.split()[1]; nums=[int(x) for x in re.findall(r'\d+', L.split(':=')[1])]
    gens=nums[:16]
    words=[0]
    for g in gens: words=words+[w^g for w in words]
    ws=set(words); A={}
    for w in ws: A[bin(w).count('1')]=A.get(bin(w).count('1'),0)+1
    a8=A.get(8,0)
    print(name, len(ws), dict(sorted(A.items())), "norm4 count:", 4*comb(32,2)+128*a8+len(ws))
