from mpmath import mp,mpf,sqrt,sin,cos,pi,quad,diff,matrix,inverse,log
mp.dps=40
def fns(M,a):
    D=sqrt(M*M-a*a);rp=M+D;rm=M-D
    return rp,rm,(rp-rm)/(2*(rp**2+a*a)),a/(rp**2+a*a),None
def BL(M,a,r,t):
    r=mpf(r)
    S=r*r+a*a*cos(t)**2;Dl=r*r-2*M*r+a*a;s2=sin(t)**2
    return matrix([[-(1-2*M*r/S),0,0,-2*M*r*a*s2/S],[0,(S/Dl if Dl else 0),0,0],[0,0,S,0],[-2*M*r*a*s2/S,0,0,s2*(r*r+a*a+2*M*r*a*a*s2/S)]])
def IN(M,a,r,t):
    g=BL(M,a,r,t);s2=sin(t)**2
    g[1,1]=0;g[0,1]=g[1,0]=1;g[1,3]=g[3,1]=-a*s2;return g
def q(g,v): return (v.T*g*v)[0]
for M,a,t in[(mpf(1),mpf("-.6"),mpf(".4")),(mpf(1),mpf('.7'),mpf('.9')),(mpf(2),mpf('1.9'),mpf('2.1')),(mpf(1),mpf(0),mpf(1))]:
    rp,rm,k,Om,km=fns(M,a);chi=matrix([1,0,0,Om])
    N=lambda r:-q(BL(M,a,r,t),chi)
    r=rp+mpf(10)**-12
    print('limit',inverse(BL(M,a,r,t))[1,1]*diff(N,r)**2/(4*N(r)) , k*k, 'N>0',N(rp+mpf('1e-6'))>0)
    A=2*pi*quad(lambda x:sqrt(BL(M,a,rp+0,x)[2,2]*BL(M,a,rp+mpf(10)**-35,x)[3,3]),[0,pi]);print('area',A,4*pi*(rp**2+a*a))
    ch=IN(M,a,rp,t)*chi
    print('grad',diff(lambda r:q(IN(M,a,r,t),chi),rp),-2*k*ch[1],[mp.nstr(x,5) for x in ch], 'dth',mp.nstr(diff(lambda x:q(IN(M,a,rp,x),chi),t),5))
    r=rp+1;Dl=r*r-2*M*r+a*a
    J=matrix([[1,(r*r+a*a)/Dl,0,0],[0,1,0,0],[0,0,1,0],[0,a/Dl,0,1]])
    print('pull',mp.nstr(mp.mnorm(J.T*IN(M,a,r,t)*J-BL(M,a,r,t)),5))
    Af=lambda m,j:4*pi*(fns(m,j/m)[0]**2+(j/m)**2);j=M*a
    print('law',diff(lambda m:Af(m,j),M)-8*pi/k, diff(lambda x:Af(M,x),j)+8*pi*Om/k,'smarr',k*Af(M,j)/(4*pi)+2*Om*j-M)
