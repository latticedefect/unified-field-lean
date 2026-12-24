# 1. reduction identity, on a test function; 2. KG signs; radial equation; DeWitt metric factor
var('t x y u'); assume(y>0)
hyp=lambda f: -y^2*(diff(f,x,2)+diff(f,y,2))
f=u^3*sin(x)*y^2+cos(u)*x*y^3+log(u)*exp(x*y)
wdw=u^2*diff(f,u,2)+2*u*diff(f,u)+hyp(f)
Phi=exp(t/2)*f.subs(u=exp(t))
sch=diff(Phi,t,2)+hyp(Phi)-Phi/4
d=sch-exp(t/2)*wdw.subs(u=exp(t))
print("reduction residual",[N(d.subs(t=a,x=b,y=c)) for a,b,c in [(0.3,0.2,1.1),(-0.7,0.4,2.0),(1.2,0.1,1.5)]])
g=9.5336952613
CC=ComplexField(100)
def kg(om,s):   # int |psi|^2 = 1
    a=CC(1/2,om); s=CC(s); R=s^(-a); dR=-a*s^(-a-1)
    return CC(I)*s^2*(R.conjugate()*dR-dR.conjugate()*R)
print("KG +,-:",[(CDF(kg(g,s)),CDF(kg(-g,s))) for s in (0.3,1,5.)],"2 gamma",2*g)
def rad(om,s):
    a=CC(1/2,om); s=CC(s); return s^2*a*(a+1)*s^(-a-2)+2*s*(-a)*s^(-a-1)+(om^2+1/4)*s^(-a)
print("radial",[abs(CDF(rad(o,s))) for o in(g,-g) for s in(0.3,2.)])
print("gap",N(sqrt(4*pi^2-1/4)),"first odd level-one frequency",g)
# 3. DeWitt metric
v=var('v0 v1 v2'); G=v0^3*v1+sin(v1*v2)+v2^2*v0
Gi=lambda i,j:(1 if i==j else 0)-1/2
box=sum(Gi(i,j)*diff(G,v[i],v[j]) for i in range(3) for j in range(3))
b={v0:u*x/y,v1:u*(1-x)/y,v2:u*(x*(x-1)+y^2)/y}
h=G.subs(b); e=box.subs(b)+(u^2*diff(h,u,2)+2*u*diff(h,u)+hyp(h))/(2*u^2)
print("DeWitt residual",[N(e.subs(u=a,x=p,y=c)) for a,p,c in [(0.8,0.2,1.1),(1.7,0.4,1.4)]])
