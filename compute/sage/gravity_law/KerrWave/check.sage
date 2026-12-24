# exact checks: wave operator of Kerr on modes, CMS fields, brackets, Casimirs, near-region split
var('t r th ph M a w m D')
f=function('f')(t,r,ph)
rp=M+D; rm=M-D
A2=M^2-D^2              # a^2
def red(e):             # reduce with a^2 = M^2-D^2
    return e.expand().simplify_full().subs({a:sqrt(M^2-D^2)}).simplify_full()
Del=r^2-2*M*r+a^2
s=sqrt(Del)
c=[t,r,ph]
TR=D/a; TL=M/a   # 2 pi T_R, 2 pi T_L
E=exp(TR*ph); F=exp(TL*ph-t/(2*M))
V={'1':[2*M/D*(M*r-a^2)/s/E, s/E, a/D*(r-M)/s/E],
   '0':[2*M^2/D,0,a/D],
   '-1':[2*M/D*(M*r-a^2)/s*E, -s*E, a/D*(r-M)/s*E],
   'b1':[-2*M*r/s/F, s/F, -a/s/F],
   'b0':[-2*M,0,0],
   'b-1':[-2*M*r/s*F, -s*F, -a/s*F]}
def br(X,Y): return [sum(X[i]*diff(Y[k],c[i])-Y[i]*diff(X[k],c[i]) for i in range(3)) for k in range(3)]
def z(e): return red(e)
for (x,y,k,co) in [('0','1','1',-1),('0','-1','-1',1),('-1','1','0',-2),('b0','b1','b1',-1),('b0','b-1','b-1',1),('b-1','b1','b0',-2)]+[(p,q,'0',0) for p in ['1','0','-1'] for q in ['b1','b0','b-1']]:
    B=br(V[x],V[y]); print(x,y,[z(B[i]-co*V[k][i]) for i in range(3)])
def act(X,g): return sum(X[i]*diff(g,c[i]) for i in range(3))
def cas(p):
    return act(V[p+'0'],act(V[p+'0'],f))-(act(V[p+'1'],act(V[p+'-1'],f))+act(V[p+'-1'],act(V[p+'1'],f)))/2
def sq(k,g): return (2*M*k)^2*diff(g,t,2)+2*(2*M*k)*a*diff(g,t,ph)+a^2*diff(g,ph,2)
near=diff(Del*diff(f,r),r)-sq(rp,f)/((r-rp)*(rp-rm))+sq(rm,f)/((r-rm)*(rp-rm))
print('cas',z(cas('')-near),z(cas('b')-near))
full=((r^2+a^2)*w-a*m)^2/Del
nr=(2*M*rp*w-a*m)^2/((r-rp)*(rp-rm))-(2*M*rm*w-a*m)^2/((r-rm)*(rp-rm))
print('split',z(full+2*a*m*w-a^2*w^2-nr-(r^2+2*M*r+4*M^2)*w^2))
