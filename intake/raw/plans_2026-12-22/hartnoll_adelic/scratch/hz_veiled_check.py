"""Quick test: Hartnoll-Zhiboedov arXiv:2611.41791, its own numbers recomputed.
Not a receipt.  Run with a Python that has sympy, mpmath, numpy."""
import cmath, math
import numpy as np, mpmath as mp, sympy as sp

print("Table 1, eq. 3.27, and the same position written in the Khalatnikov-Lifshitz u:")
print("  log z_v - log z_m = k L - log sinh L + i pi (u-1)^2/(4u) (2n+1),  L = log((u+1)/(u-1)), k = (u+1/u)/2")
T1 = [("M2", 0, 14.51915, 26.81432, 15.37771+0.1216996j), ("M3", 0, 1047.503, 1.480897, 1050.137+6.532773j),
      ("M4", 0, 2471.560, 1.630756, 2473.978+4.980675j), ("M5", 0, 3902.259, 1.913094, 3904.403+3.440602j),
      ("M6", 0, 5354.728, 2.628063, 5356.494+1.929651j), ("M7", 0, 6898.584, 6.966583, 6899.757+0.5265313j),
      ("M7", 1, 6898.584, 6.966583, 6899.757+1.579594j)]
for nm, n, lm, r, num in T1:
    p27 = lm + math.log(2*math.sqrt(r)/(r-1)) + (r+1)/(2*(r-1))*math.log(r) + 1j*math.pi*(2*n+1)/(r-1)
    u = (math.sqrt(r)+1)/(math.sqrt(r)-1); k = (u+1/u)/2; L = math.log((u+1)/(u-1))
    mine = lm + k*L - math.log(math.sinh(L)) + 1j*math.pi*(u-1)**2/(4*u)*(2*n+1)
    print(f"  {nm} n={n}: u = {u:.4f}  eq.3.27 {p27:.6f}  in u {mine:.6f}  paper's numerics {num}")

s, u, m0 = sp.symbols('sigma u mu_0', positive=True)
def curv(bt, bx, by, lapse):
    """orthonormal curvatures of -dtau^2 + sum e^{2b}dx^2, dtau = lapse dsigma"""
    d = lambda f: sp.diff(f, s)/lapse
    H = [d(b) for b in (bt, bx, by)]
    E = [d(h)+h**2 for h in H]                       # R_{0i0i} up to sign
    B = [H[0]*H[1], H[0]*H[2], H[1]*H[2]]            # R_{ijij}
    K = 4*(sum(e**2 for e in E)+sum(b**2 for b in B))
    R00 = -sum(E); Rii = [E[i]+H[i]*(sum(H)-H[i]) for i in range(3)]
    R = -R00+sum(Rii)
    return K, R00**2+sum(r**2 for r in Rii), R
c, w = sp.cosh(s), u+1/u
K, Ric2, R = curv(-sp.log(c), -u*s+sp.log(c), -s/u+sp.log(c), sp.exp(-w*s)*c/m0)
W2 = K-2*Ric2+R**2/3
claim = 16*m0**4*sp.exp(4*w*s)*sp.tanh(s)**2/c**4*(w**2-1-3*w*sp.tanh(s)+3*sp.tanh(s)**2)
f = lambda e: [sp.N(e.subs({u: a, m0: b, s: x}), 20) for a, b, x in ((2.19, 1.3, .4), (1.48, .7, -.9), (3.1, 1, 1.7))]
print("\neq. 5.34: R = 0 for the bounce metric (|R| against |Ric|):", [bool(abs(a) < 1e-9*abs(b)) for a, b in zip(f(R), f(sp.sqrt(Ric2)))], " W^2 / claimed W^2:", [float(a/b) for a, b in zip(f(W2), f(claim))])

T = sp.symbols('T', positive=True); p = sp.symbols('p1:4')
H = [pi/T for pi in p]; E = [pi*(pi-1)/T**2 for pi in p]; B = [p[0]*p[1]/T**2, p[0]*p[2]/T**2, p[1]*p[2]/T**2]
K = 4*(sum(e**2 for e in E)+sum(b**2 for b in B)); R00 = -sum(E); Rii = [E[i]+H[i]*(sum(H)-H[i]) for i in range(3)]
W = K-2*(R00**2+sum(r**2 for r in Rii))+(-R00+sum(Rii))**2/3
k = sp.Rational(4, 3)*(1-sum(q**2 for q in p))**2-16*p[0]*p[1]*p[2]
print("eq. 5.28: k, on sum p = 1:", sp.simplify((W*T**4-k).subs(p[2], 1-p[0]-p[1])) == 0)

print("\neq. 5.16 exact Schwarzschild, mu = 3: ", end="")
mp.mp.dps = 20
mu = mp.mpf(3); g = mp.gamma
G = lambda z: g(.5-1j*mu/3)**2/g(-2j*mu/3)*z**(1.5-1j*mu)*mp.hyp2f1(.5-1j*mu/3, .5-1j*mu/3, 1, 1-z**3)
print("integral", mp.nstr(-mp.quad(lambda x: 12*mp.exp(3*x)*G(mp.exp(x)), mp.linspace(-9, 0, 10)), 10),
      " formula", mp.nstr(8j*mp.pi*mu/27*(mu**2+2.25)*g(.5-1j*mu/3)**2/(g(1-2j*mu/3)*mp.cosh(mp.pi*mu/3)), 10))

wx, wy, s0 = 0.9306048591020996, 1.8612097182041991, 1.0118289139129633
Tm = (3-wx**2*wy**2/16)/s0/(4*math.pi); Z = 0.50956894+1.11948844j
print("\nApp. C: T from horizon data", Tm, "  Im Z_QNM", Z.imag, "against 1/(4T) =", 1/(4*Tm))
print("  overdamped spacing pi/(T Z_I) =", math.pi/(Tm*(1/(2*Tm)-2*Z.imag)))
for n, num in ((20, 99.48355-208.7151j), (40, 194.9458-417.2907j), (80, 384.8294-836.3932j)):
    w0 = cmath.pi/Z*(n-.25+1j*math.log(3)/(4*math.pi))/Tm
    print(f"  n = {n}: leading WKB omega/T {w0:.3f}  paper's numerics {num}  relative gap {abs(num-w0)/abs(w0):.4f}")

print("\nSection 5.3, zeros of the one-point function of one ideal bounce (incident wave only, eq. 5.38 inverted):")
def F0(mus, u):
    """all mu at once: sigma(T) followed by Newton along T = c + i y from the real axis"""
    k2 = u+1/u
    Tf = lambda x: .5*(np.exp(-(k2-1)*x)/(k2-1)+np.exp(-(k2+1)*x)/(k2+1))
    c0 = 2.0/mus; ys = np.sinh(np.linspace(0, 11, 5001))*.05
    lo, hi = np.full(len(mus), -60.), np.full(len(mus), 60.)
    for _ in range(100):
        md = (lo+hi)/2; big = Tf(md) > c0
        lo = np.where(big, md, lo); hi = np.where(big, hi, md)
    x = ((lo+hi)/2).astype(complex); root = None; tot = 0; prev = None
    for i, yy in enumerate(ys):
        T0 = c0*(1+1j*yy)
        for _ in range(30):
            dx = (Tf(x)-T0)/(np.exp(-k2*x)*np.cosh(x)); x = x+dx
            if np.max(abs(dx)) < 1e-12: break
        th = np.tanh(x); rt = np.sqrt(np.exp(-k2*x)*np.cosh(x))
        if root is not None: rt = np.where(abs(rt+root) < abs(rt-root), -rt, rt)
        root = rt
        h = (rt*16*np.exp(4*k2*x)*th**2/np.cosh(x)**4*(k2**2-1-3*k2*th+3*th**2)*np.exp(mus*T0)).real/math.pi
        if prev is not None: tot = tot+(h+prev)/2*(yy-ys[i-1])*c0
        prev = h
    return tot/mus**2.5
for uu in (2.19, 1.48):
    mus = np.exp(np.linspace(math.log(.02), math.log(400), 700)); F = F0(mus, uu)
    z = [round(float(math.sqrt(mus[i]*mus[i+1])), 3) for i in range(len(F)-1) if F[i]*F[i+1] < 0]
    P = lambda t, a, b: -16*t*a*b
    d1, d2 = uu*uu+uu+1, uu*uu-uu+1
    km, kp = P(-uu/d1, uu*(uu+1)/d1, (uu+1)/d1), P(uu/d2, uu*(uu-1)/d2, (1-uu)/d2)
    # sqrt(v) coefficient: v = T * d(v)/dT in each epoch, v ~ (k2 +- 1) T
    ratio = kp*math.sqrt(uu+1/uu-1)/(km*math.sqrt(uu+1/uu+1))
    print(f"  u = {uu}: sign changes at mu/mu_0 = {z}; F(400)/F(.02) = {F[-1]/F[0]:.4f}, Kasner limits O_+/O_- = {ratio:.4f}")

print("\nThe bounces against the continued-fraction step (u -> u-1, and 1/(u-1) once u-1 < 1):")
uof = lambda r: (math.sqrt(r)+1)/(math.sqrt(r)-1)
step = lambda x: x-1 if x-1 > 1 else 1/(x-1)
rs = {"M2": 26.81432, "M3": 1.480897, "M4": 1.630756, "M5": 1.913094, "M6": 2.628063, "M7": 6.966583}
x = uof(rs["M2"]); seq = [x]
for _ in range(12): x = step(x); seq.append(x)
print("  from M2 alone:", [round(y, 4) for y in seq])
print("  Table 1      :", {k: round(uof(v), 4) for k, v in rs.items()})
print("  Fig. 14, read by eye: E_y 1.59 ->", round(step(1.59), 2), "(E_x 1.67);  E_x 1.67 ->", round(step(1.67), 2), "(M2 1.48)")
