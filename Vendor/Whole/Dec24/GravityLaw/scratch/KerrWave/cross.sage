# the cross brackets reduced: L' = a'.x , L = a.x'
var('r M D'); a2=M^2-D^2; Del=r^2-2*M*r+a2
# unbarred, multiplied out with a = sqrt
var('a')
def z(e): return e.expand().subs({a:sqrt(M^2-D^2)}).simplify_full()
al,be,u0,u2,v0,v2=0,D/a,2*M*M/D,a/D,-2*a^2*M/D,-M*a/D
Al,Be,U0,U2,V0,V2=-1/(2*M),M/a,-2*M,0,0,-a
x0,x2,y0,y2=u0*r+v0,u2*r+v2,U0*r+V0,U2*r+V2
print('L  (own exp on other field)', z(al*y0+be*y2), ' L2 ', z(Al*x0+Be*x2))
print(z(Al*u0+Be*u2), z(al*U0+be*U2))
