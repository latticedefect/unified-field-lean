# The triangle group (2,5,6) of the 8D cell in B = (phi - 3, 3 phi) over QQ(sqrt5): explicit rotations.
K.<phi>=NumberField(x^2-x-1); A,C=phi-3,3*phi; B.<i,j,k>=QuaternionAlgebra(K,A,C)
g=(phi+i)/2; h=K(3)/2+(9*phi+3)/10*i+(phi+2)/5*k; t=g*h
print("g: trace",g.reduced_trace(),"norm",g.reduced_norm()," h: trace",h.reduced_trace(),"norm",h.reduced_norm()," gh: trace",t.reduced_trace(),"norm",t.reduced_norm())
print("g^5 =",g^5," h^6 =",h^6," (gh)^2 =",t^2," hg == phi h + 3 g - 3 phi - gh:",h*g==phi*h+3*g-3*phi-g*h)
c=h-1; gp=h*g*h^-1; print("norm one: c = h - 1, c^3 =",c^3," c == h^2/3:",c==h^2/3," g' = h g h^-1: trace",gp.reduced_trace()," g g' c =",g*gp*c)
e=[B(1),g,h,g*h]; M=matrix(K,4,4,lambda r,s:(e[r]*e[s]).reduced_trace()); print("trace form of 1, g, h, gh:",M.rows()," det",M.det()," = -(3 phi)^2:",M.det()==-(3*phi)^2)
V=matrix(K,[list(x.coefficient_tuple()) for x in e]); print("g' in the basis:",vector(K,gp.coefficient_tuple())*V^-1)
def coords(x): return vector(K,x.coefficient_tuple())*V^-1
print("structure constants integral:",all(z.is_integral() for x in e for y in e for z in coords(x*y)))
# faithful? count elements of word length <= 7 in the projective group against the (2,5,6) Coxeter-rotation growth is not needed: angle check at the real place
RF=RealField(60); p=RF((1+sqrt(5))/2); AA,CC=p-3,3*p; I=matrix(RF,[[0,AA],[1,0]]); J=matrix(RF,[[sqrt(CC),0],[0,-sqrt(CC)]]); one=matrix.identity(RF,2)
def real(x): w=x.coefficient_tuple(); f=lambda q: RF(q.polynomial()(p)); return f(w[0])*one+f(w[1])*I+f(w[2])*J+f(w[3])*I*J
def fix(m): a,b,c_,d=m.list(); r=((d-a)^2+4*b*c_); z=((a-d)+CC.parent()(1)*0+ComplexField(60)(r).sqrt())/(2*c_); return z if z.imag()>0 else z.conjugate()
zs=[fix(real(x)) for x in (g,h,t)]
dist=lambda z,w: arccosh(1+abs(z-w)^2/(2*z.imag()*w.imag()))
d5,d6,d2=zs; a_,b_,c2=dist(d6,d2),dist(d5,d2),dist(d5,d6)
ang=lambda x,y,z: arccos((cosh(y)*cosh(z)-cosh(x))/(sinh(y)*sinh(z)))   # angle opposite x
print("fixed points",[z.n(20) for z in zs]); print("angles of their triangle over pi: at g",(ang(a_,b_,c2)/pi).n(30)," at h",(ang(b_,a_,c2)/pi).n(30)," at gh",(ang(c2,a_,b_)/pi).n(30))
