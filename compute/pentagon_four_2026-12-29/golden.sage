import sys
lo,hi=int(sys.argv[1]),int(sys.argv[2])
R.<x>=QQ[]
for p in prime_range(lo,hi):
    if p<11: continue
    f=SupersingularModule(p).hecke_matrix(2).charpoly('x'); f=R(f)
    a=f.valuation(x^2+x-1); b=f.valuation(x^2-x-1)
    if a or b: print(p,p%4,p%3,p%5,a,b,flush=True)
