"""Exact data for the Lean certificate (Vendor/Whole/Dec21/FrontierDeSitter/ReferenceMoments, ReferenceCertificate).
Integers and Fractions only, mirroring the kernel computation. Lengths over 2 pi, times 10^6."""
from fractions import Fraction as Fr
import json, os, time
SC = 10**6
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'cert.json')
c = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'centre.json')))
x0, y0 = round(c[0]*SC), round(c[1]*SC)
u0, v0, w0, z0 = (round(c[i]*SC) for i in (2, 3, 5, 6))
f6 = round(c[4]*SC/6); f0 = 6*f6
e0 = round(-c[7]*w0)                                               # dw0 = -e0/w0
R4 = (2*200*SC)**2; N = 2**500
def root(q):
    s = 2**((q.bit_length()-1)//2 + 2)
    for _ in range(6): s = (s + q//s)//2 + 1
    return s
Nu, Nv, Nz, Ns, Nk = 7, 11, 7, 14, 4
M = [[0]*6 for _ in range(6)]; cnt = 0; worst = 0
t0 = time.time()
for u in range(Nu):
  for v in range(Nv):
    for z in range(Nz):
      B = (u0*(2*u+1))**2 + (v0*(2*v+1))**2 + (z0*(2*z+1))**2
      if B > R4: continue
      for s in range(Ns):
        Sg = w0*(2*s+1)
        for k in range(Nk):
          T = f6*(2*s+1-12*k) - e0*(2*s+1)
          q = B + T*T + Sg*Sg
          if q > R4: continue
          r = root(q); assert q <= r*r; worst = max(worst, Fr(r*r-q, q))
          F = N*r//q**8 + 1; cnt += 1
          P = ((u0*(2*u+1))**2, (v0*(2*v+1))**2, T*T, Sg*Sg, (z0*(2*z+1))**2, T*Sg)
          for i in range(6):
            for j in range(6): M[i][j] += F*P[i]*P[j]
print('terms', cnt, 'seconds', round(time.time()-t0, 2), 'root excess', float(worst))
assert M[5][5] == M[2][3]
# box is large enough
assert u0*(2*Nu+1) > 2*200*SC and v0*(2*Nv+1) > 2*200*SC and z0*(2*Nz+1) > 2*200*SC and w0*(2*Ns+1) > 2*200*SC
json.dump(dict(x0=x0, y0=y0, u0=u0, v0=v0, f0=f0, w0=w0, z0=z0, e0=e0, M=[[str(a) for a in r] for r in M]), open(OUT, 'w'))
print(dict(x0=x0, y0=y0, u0=u0, v0=v0, f0=f0, w0=w0, z0=z0, e0=e0))
