import numpy as np
rng=np.random.default_rng(1)
sx=np.array([[0,1],[1,0]],complex);sy=np.array([[0,-1j],[1j,0]]);sz=np.diag([1,-1]).astype(complex);I=np.eye(2)
def mat(s): return s[0]*I+1j*(s[1]*sx+s[2]*sy+s[3]*sz)
# 1. D = 4: tube on the complex sphere  <=>  g + g^* > 0 in SL(2,C)
bad=0;n=0;ins=0
for _ in range(200000):
    s=rng.normal(size=4)+1j*rng.normal(size=4)*rng.choice([.2,.5,1]); s=s/np.sqrt(np.sum(s*s))
    if s[0].real<0: s=-s
    tube=s[0].real>np.linalg.norm(s[1:].imag)
    pos=np.linalg.eigvalsh(mat(s)+mat(s).conj().T).min()>0
    n+=1;ins+=tube;bad+=tube!=pos
print("tube vs positive hermitian part: samples",n,"inside",ins,"mismatch",bad)
# 2. pair: s.s' = tr(g g'^-1)/2 ; Lie norm = operator norm of q.sigma
q=rng.normal(size=(2000,3))+1j*rng.normal(size=(2000,3))
def L(q): a=np.sum(abs(q)**2);Q=abs(np.sum(q*q));return np.sqrt(a+np.sqrt(max(a*a-Q*Q,0)))
print("max |Lie norm - operator norm|",max(abs(L(v)-np.linalg.norm(v[0]*sx+v[1]*sy+v[2]*sz,2)) for v in q))
# 3. plaquette: g = diag(w,1/w), w = e^{i pi/4 - t}: in the tube, but 1 + eps*tr(g^4)/2 = 1 - eps*cosh(4t)
for eps in (.5,.1,.01):
    t=np.arccosh(1/eps)/4; w=np.exp(1j*np.pi/4-t); g=np.diag([w,1/w])
    print("eps",eps,"min eig(g+g*)",np.linalg.eigvalsh(g+g.conj().T).min(),"1+eps tr(gggg)/2 =",abs(1+eps*np.trace(g@g@g@g)/2))
