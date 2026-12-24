# tr(R_ij R_pq) for Kerr, h = 2 M r, and the Kretschmann scalar -sum g^{ip} g^{jq} tr(R_ij R_pq).
QUIET=True; load('tables.sage')
Q1=PolynomialRing(QQ,names=('r','a','c','M')); rr,aa,cc,MM=Q1.gens(); F1=Q1.fraction_field()
sub=lambda x:F1(F(x).numerator()(rr,aa,cc,2*MM*rr,2*MM,0))/F1(F(x).denominator()(rr,aa,cc,2*MM*rr,2*MM,0))
MR={(i,j):matrix(F1,4,4,lambda l,k:sub(Rm[l,k,i,j])) for i in R4 for j in R4}
G1=matrix(F1,4,4,lambda i,j:sub(gi[i,j]))
for p in [(0,1,0,1),(0,1,1,3),(1,3,1,3),(0,2,0,2),(0,2,2,3),(2,3,2,3),(0,3,0,3),(1,2,1,2)]:
    print(p,(MR[p[0],p[1]]*MR[p[2],p[3]]).trace().factor())
K=-sum(G1[i,p]*G1[j,q]*(MR[i,j]*MR[p,q]).trace() for i in R4 for j in R4 for p in R4 for q in R4)
print(K.factor()); print(K==48*MM^2*(rr^6-15*rr^4*aa^2*cc^2+15*rr^2*aa^4*cc^4-aa^6*cc^6)/(rr^2+aa^2*cc^2)^6)
