"""Exact check of the final inequality of the certificate, from cert.json (make_certificate.py). Fractions only."""
from fractions import Fraction as Fr
import json, math, os
D = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cert.json')))
SC = 10**6; N = 2**500
x, y, u, v, f, w, z = (Fr(D[k], SC) for k in ('x0','y0','u0','v0','f0','w0','z0'))
dl = Fr(D['e0'], D['w0'])                                          # delta = -dw0
UN = 10**15                                                        # overall unit
PLO, PHI = Fr(314159265358979323846,10**20), Fr(314159265358979323847,10**20)
C0 = Fr(int(945/PHI**6*10**12), 10**12); assert C0 <= 945/PHI**6 and 945/PLO**6 <= C0*(1+Fr(1,10**9))
gam = UN*16*C0*Fr((2*SC)**11, N)
M = [[gam*int(a) for a in r] for r in D['M']]
a0 = 4*f/(x*y); l0 = 8/(u*v*f*z); De = l0/a0 - 1
K1 = UN*a0*a0/4; K6 = UN*l0*l0/4
cw = UN*2/(3*z*(x*u)**2); c1 = UN*(Fr(2,3)/(x*v*w*z))**2/4; c2 = UN*(Fr(2,3)/(y*u*w*z))**2/4; c3 = UN*(79966/(x*y*f*z))**2/4
S = sum(M[i][j] for i in range(5) for j in range(5))
mu = [sum(M[i][:5]) for i in range(5)]; H1 = sum(M[5][:5]); HF = M[5][2]
E = [[Fr(int(i==j)) for j in range(8)] for i in range(8)]
X,Y,U,V,F_,W_,Z,H = E
add = lambda *p: [sum(t) for t in zip(*p)]
mul = lambda k,p: [Fr(k)*t for t in p]
sig = add(X,Y,U,V,F_,W_,Z); beta = mul(-1,add(U,V,F_,Z))
ell = [Fr(t,100) for t in (-100,-100,-367,-233,-432,-167,-400,0)]
base = add(mul(-1,sig),mul(-1,ell))
Gw = add(mul(-1,Z),mul(-2,X),mul(-2,U),base); G_1 = add(mul(-2,add(X,V,W_,Z)),base); G_2 = add(mul(-2,add(Y,U,W_,Z)),base); G_3 = add(mul(-2,add(X,Y,F_,Z)),base)
G1 = add(mul(2,beta),base); G6 = add(mul(2,beta),mul(2,F_),mul(-2,W_),base); s = add(mul(2,F_),U,V,Z,mul(-1,X),mul(-1,Y))
a = [add(mul(-11,b),base) for b in (U,V,F_,W_,Z)]
v0hat = K1*De**2 + K6*dl**2 + cw+c1+c2+c3 - S
print('S', float(S), 'v0/S', float(v0hat/S), 'Delta', float(De))
jet = Fr(1,50)
Q = [[Fr(0)]*8 for _ in range(8)]; L = [Fr(0)]*8
def q(k,g,h):
    for i in range(8):
        for j in range(8): Q[i][j] += k*g[i]*h[j]
def l(k,g):
    for i in range(8): L[i] += k*g[i]
q(K1*Fr(19,20),s,s); q(-2*K1*De,s,G1); l(-2*K1*De,s); l(K1*De**2,G1)
q(K6*Fr(19,20),H,H); q(-2*K6*dl,H,G6); l(-2*K6*dl,H); l(K6*dl**2,G6)
for c,g in ((cw,Gw),(c1,G_1),(c2,G_2),(c3,G_3)): q(c*Fr(49,100),g,g); l(c,g)
n = a + [mul(-11,H)]
for i in range(6):
    for j in range(6): q(-Fr(13,22)*M[i][j],n[i],n[j])
for i in range(5): q((Fr(1,11)-jet)*mu[i],a[i],a[i]); l(-mu[i],a[i])
l(11*H1,H); q(-2*H1,H,a[2]); l(v0hat,ell); q(-v0hat*Fr(13,25),ell,ell)
Qs = [[(Q[i][j]+Q[j][i])/2/S for j in range(8)] for i in range(8)]
# upper-triangular whitening: S^T (2 Q) S = 1, from the inverse of the Cholesky factor, rounded
A = [[float(2*t) for t in r] for r in Qs]; Lc = [[0.]*8 for _ in range(8)]
for i in range(8):
    for j in range(i+1):
        t = A[i][j]-sum(Lc[i][k]*Lc[j][k] for k in range(j)); Lc[i][j] = math.sqrt(t) if i==j else t/Lc[j][j]
Li = [[0.]*8 for _ in range(8)]
for j in range(8):
    for i in range(j,8): Li[i][j] = ((i==j)-sum(Lc[i][k]*Li[k][j] for k in range(j,i)))/Lc[i][i]
W = [[Fr(round(Li[j][i]*10**6),10**6) for j in range(8)] for i in range(8)]      # z = W y, W upper triangular
QW = [[sum(W[k][i]*Q[k][m]*W[m][j] for k in range(8) for m in range(8)) for j in range(8)] for i in range(8)]
sym = [[(QW[i][j]+QW[j][i])/2 for j in range(8)] for i in range(8)]
dom = min(sym[i][i]-sum(abs(sym[i][j]) for j in range(8) if j!=i) for i in range(8))
tilde = lambda g: [sum(W[k][i]*g[k] for k in range(8)) for i in range(8)]
nrm = lambda g: math.sqrt(sum(t*t for t in tilde(g)))
print('dominance/S', float(dom/S), 'lin/S', nrm([t/S for t in L]))
print('norms: a', [round(nrm(p),3) for p in a], 'G', [round(nrm(p),3) for p in (Gw,G_1,G_2,G_3,G1,G6)], 's', nrm(s), 'eta', nrm(H), 'ell', nrm(ell), 'z', [round(nrm(p),3) for p in E[:7]])
T = UN*C0*(1+Fr(1,10**9))*16*Fr(17,10)/(u*v*f*w*z)/200**6
sup = lambda g, d=1000: Fr(math.ceil(nrm(g)*d)+1, d)               # rational norm bounds used in Lean
na, nl, neta = max(sup(p) for p in a), sup(ell), sup(H, 10**5)
eps = Fr(math.ceil(nrm(L)*10**7)+1, 10**7); mu_ = Fr(math.floor(dom*1000), 1000)
c1x = Fr(12,11)*na + 12*neta
lin = eps + T*(c1x+nl) + Fr(2,10**7)*S*nl
con = Fr(23,10**8)*S + Fr(52,10**8)*(c1+c2)
r = Fr(1,500)
print('na', na, 'nl', nl, 'neta', neta, 'eps', eps, 'mu', mu_, 'T', float(T), 'S', float(S), 'v0hat', float(v0hat), 'T/v0', float(T/v0hat))
print('boundary value', float(mu_*r*r - lin*r - con), ' gain', float(mu_*r*r), 'lin', float(lin*r), 'con', float(con), 'worst drop', float(lin**2/(4*mu_)+con))
print('A at r', float(na*r), 'ell at r', float(nl*r), 'eta at r', float(neta*r), '1/20000 =', 1/20000, 'K6/30*1e-6', float(K6/30*Fr(1,10**6)), 'Kb/2*1e-2', float(UN*32/(z*(x*y)**2)/2/100))
val = lambda g: float(g/UN/(x*y*u*v*f*w*z))*4/math.pi
print('potential: at V0hat', val(v0hat), 'lowest', val(v0hat-T-Fr(2,10**7)*S-Fr(11,10)*(lin**2/(4*mu_)+con)))
json.dump(dict(W=[[int(t*10**6) for t in r_] for r_ in W], C0=str(C0)), open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'white.json'),'w'))
print('W ='); [print([str(int(t*10**6)) for t in r_]) for r_ in W]
