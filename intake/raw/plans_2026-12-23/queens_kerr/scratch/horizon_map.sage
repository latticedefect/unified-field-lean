# The horizon equation of the hole with n equal spins (2n + 2 dimensions) as a map of the sphere:
# (r^2 + a^2)^n = mu r, z = r^2/a^2  =>  f(z) = (1 + z)^(2n)/z = mu^2/a^(4n - 2).
R.<z> = QQ[]; 
print("1. branch points: degree, orders over 0, over infinity, over the extremal value; Riemann-Hurwitz")
for n in [1,2,3,4,5]:
    N=2*n; num=(1+z)^N; tc=QQ(N)^N/QQ(N-1)^(N-1); g=num-tc*z
    F=g.factor(); mult=sorted([e*p.degree() if e>1 else 1 for p,e in F if e>1])
    crit=(num.derivative()*z-num).factor()
    assert g.derivative()(1/(N-1))==0 and g(1/(N-1))==0
    simple=(g//((N-1)*z-1)^2).is_squarefree()
    RH=(N-1)+(N-2)+1
    print(" d =",2*n+2," degree",N," orders [%d], [1,%d], [2,1^%d]"%(N,N-1,N-2)," extremal at z = 1/%d"%(N-1)," value",tc.factor() if tc!=0 else 0," rest squarefree",simple," RH",RH==2*N-2)
print("2. monodromy group (Galois group of (1+z)^N - t z over QQ(t), by a transposition and two long cycles):")
for N in [2,4,6,8]:
    G=SymmetricGroup(N); c=G([tuple(range(1,N+1))]); s=G([(1,2)]); print("  N =",N," <N-cycle, transposition> of order",PermutationGroup([c,s]).order()," product cycle type",(c*s).cycle_type())
print("3. the triangle (2, 2n-1, 2n): kappa = 4cos^2(pi/(2n-1)) + 4cos^2(pi/2n) - 4 and its conjugates (Takeuchi: arithmetic iff all the others < 0)")
for n in range(2,9):
    p,q=2*n-1,2*n
    ks=sorted(set(round(float(4*cos(pi*i/p)^2+4*cos(pi*j/q)^2-4),6) for i in range(1,p) if gcd(i,p)==1 for j in range(1,q) if gcd(j,q)==1),reverse=True)
    idv=ks[0]; print("  d =",2*n+2,(2,p,q)," kappa",idv," others",ks[1:5],"..." if len(ks)>5 else ""," ->", "spherical" if idv<0 else ("ARITHMETIC" if all(k<0 for k in ks[1:]) else "not arithmetic"))
print("4. the cell's quaternion algebra over QQ(sqrt5): (b^2(b^2-4), b^2 c^2 kappa), b = 2cos(pi/5), c = 2cos(pi/6)")
K.<phi>=NumberField(x^2-x-1); b2=phi^2; c2=K(3); kap=b2+c2-4; print("   kappa == phi:",kap==phi)
A=b2*(b2-4); B=b2*c2*kap
for P in [K.prime_above(2),K.prime_above(3),K.prime_above(5),K.prime_above(11)]: print("   at",P.gens_reduced()[0],"norm",P.norm()," symbol",K.hilbert_symbol(A,B,P))
for e in K.embeddings(RR): print("   at the real place phi ->",round(float(e(phi)),4)," symbol",-1 if (e(A)<0 and e(B)<0) else 1)
print("   discriminant",K.hilbert_conductor(A,B)," icosian algebra (-1,-1): discriminant",K.hilbert_conductor(K(-1),K(-1)))
zK2=2*pi^4/(75*sqrt(5)); area=8*pi*5*sqrt(5)*zK2*(9-1)/(4*pi^2)^2
print("   area of the norm-one group of a maximal order:",area.simplify_full()," area of (2,5,6):",2*pi*(1-1/2-1/5-1/6)," of (3,5,5):",2*pi*(1-1/3-2/5))
print("5. A5 on the ten points of P^1(F_9) (the tree at 3): orbits and stabiliser")
H=PSL(2,9); subs=[S for S in H.conjugacy_classes_subgroups() if S.order()==60]
for S in subs: print("   A5 in PSL(2,9): orbits",[len(o) for o in S.orbits()]," stabiliser",S.stabilizer(1).structure_description())
