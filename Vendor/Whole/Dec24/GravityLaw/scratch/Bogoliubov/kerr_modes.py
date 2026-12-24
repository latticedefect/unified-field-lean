# Exact check: the wave operator of Kerr on e^{-i w t} R(r) S(th), and the Regge-Wheeler form in the tortoise coordinate.
from sympy import *
t,r,th,ph=symbols('t r theta phi'); M,a,w,lam=symbols('M a omega lambda')
x=[t,r,th,ph]
Sig=r**2+a**2*cos(th)**2; D=r**2-2*M*r+a**2; s2=sin(th)**2
g=Matrix([[-(1-2*M*r/Sig),0,0,-2*M*a*r*s2/Sig],[0,Sig/D,0,0],[0,0,Sig,0],[-2*M*a*r*s2/Sig,0,0,(r**2+a**2+2*M*a**2*r*s2/Sig)*s2]])
print('det block + D sin^2 =',simplify(g[0,0]*g[3,3]-g[0,3]**2+D*s2))
gi=g.inv().applyfunc(simplify)
sq=Sig*sin(th)
R=Function('R')(r); S=Function('S')(th)
Phi=exp(-I*w*t)*R*S
box=sum(diff(sq*gi[i,j]*diff(Phi,x[j]),x[i]) for i in range(4) for j in range(4))/sq
rhs=diff(D*diff(R,r),r)*S+R*(diff(S,th,2)+cos(th)/sin(th)*diff(S,th))+w**2*((r**2+a**2)**2/D-a**2*s2)*R*S
print('Sigma*box - rhs =',simplify(expand_trig(simplify(Sig*box*exp(I*w*t)-rhs))))
# radial part: R = u(r*)/sqrt(r^2+a^2)
u0,u1,u2=symbols('u0 u1 u2')
rho=r**2+a**2; W=1/sqrt(rho); T1=rho/D
Rr=u0*W; R1=u1*T1*W+u0*diff(W,r)
R2=u2*T1**2*W+u1*(diff(T1,r)*W+2*T1*diff(W,r))+u0*diff(W,r,2)
V=D/rho**2*(lam+(D+r*diff(D,r))/rho-3*r**2*D/rho**2)
lhs=D*R2+diff(D,r)*R1+(w**2*rho**2/D-lam)*Rr
print('radial =',simplify(lhs-rho**Rational(3,2)/D*(u2+(w**2-V)*u0)))
