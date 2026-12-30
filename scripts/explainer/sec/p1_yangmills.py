"""Yang–Mills: a grid of twists. Carry an arrow round a small square; the turn it comes back with is the field inside, and only that
loop twist is real. In Yang–Mills theory the arrow turns in space, where order matters, so the field makes more field. Tile four
dimensions with such squares, make them finer, and one measured thing (the pull between two charges) lands on one curve. The viewer
should leave knowing what the field is, why a limit is the question, and what the limit does up close and far away.

Claims:
- the twist of a closed loop does not change when the frame at each corner is turned; every link rule does -> classical (gauge invariance);
  in the tree `plaq` is conjugated by a gauge change and the weight is a class function (Dec25/HurwitzGauge `PlaqWeight.conj`). Drawn:
  the frames g_i, the rules theta_ij + g_j - g_i and the leftover angle are computed, not painted
- with one rule per direction (the same on opposite sides) light's routes agree and the square is empty; for Yang–Mills order matters and
  the square still holds field -> classical (F = dA + A ^ A). Drawn: the same two quarter turns in the two orders, computed as rotation matrices
- a big square's twist is the small ones multiplied together (each carried to a common corner) -> classical (the shared sides cancel)
- the flickering field -> computed here: SU(2) Wilson lattice theory in four dimensions, grid 32 x 32 x 12 x 12, beta = 2.5, one plane;
  heat bath, one sweep between frames; the coarser squares are loops of the same configuration, colour = class angle in [0, pi]
- the points of the pull -> computed here: r^2 F(r) from smeared Wilson loops W(r, t), t = 2 to 3, at beta = 2.3, 2.4, 2.5 on 12^4, 14^4,
  16^4, distances corrected at tree level; per grid one number (the size of its square) is matched, the rest is not adjusted
  (reading at t = 2 leaves a bias of a few per cent at the largest distances)
- light's pull times distance squared is constant -> classical (Coulomb); the height of its line is a choice, so where the lines cross means
  nothing. The yellow line is a smooth fit; left of the first point it is a guide for the eye
- a limit exists ("a": along a subsequence of boxes, not shown to be the only one), with a coupling that fades up close (a statement about the coupling, not about the force points drawn) -> OpenAI's submission: `YangMills.jointExistence`, `WilsonRegularity.running`
  (intake/raw/yangmills_ym; dag/YM_MAP.md 3.1), all compact simple groups; its docs/checks.md: no mass gap, no confinement asserted
- up close the pull itself grows; only its ratio to light's law falls, and that ratio is what is drawn and spoken -> the same simulation
- pure SU(2), no quarks (with quarks the tube can snap), said on screen -> the program below
- on a coarse enough grid (Wilson's lattice theory at strong coupling, small beta) both are proved, for every SU(N): the mass, as a gap that does not depend on the
  size of the box -> Vendor/Whole/Dec25/SpectralWeight/SlabRatio.lean:461 `uniformGap_fourteenth` (beta <= 1/14, every N), Dec25/PatchGap/SlabSU2.lean:391
  `uniformGap_two_fifths` (SU(2), beta <= 2/5); that the pull never lets go, which is the area law of Wilson's loops (the energy of two charges grows at
  least in proportion to their distance; that the lines bunch into a tube is not what is proved) -> Dec25/ToricCode/CentreArea.lean:78 `wilson_area_strong_su` (every
  N >= 2, 576 (1 - e^(-2 beta)) <= 1/2), from `wilson_area_strong_centre` in the same file. Each has its own coarseness; the area law's is the coarser, and there both hold
- in the limit the pull that never lets go, its tube and the mass are open -> open (README "What is open", 1); the grid drawn behind the tube, and the tube's outline, are a schematic drawing
Changed from the last cut: the painted field and the invented "one measured quantity" (0.98, 0.84, 0.795, 0.783) are gone; the field and
the curve are now simulated. "Weaker at short distances" is shown on the simulated theory next to light, not as a textbook curve alone.
Changed 27 December (script edit): beat 8 says up close and far away in turn; "strength" for the coupling.
Brought up to date 26 December: what is proved on a coarse grid, and that only the limit is open.
Refined 26 December: timed on the words; labels that only repeated the voice are gone; what is proved is shown on a grid that keeps being cut
finer, apart from the simulated points, and what is open is written on the tube it is about.
"""
import subprocess
from kit import *
from engine import cue as word_at
from matplotlib.colors import LinearSegmentedColormap

SU2_C = r"""
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#include <stdint.h>
typedef struct { double a[4]; } Q;
static int L[4], V; static Q *U; static int *nb[4][2]; static double beta;
static uint64_t s[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline double rnd(void){uint64_t r=rotl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rotl(s[3],45);return ((r>>11)+0.5)*(1.0/9007199254740992.0);}
static void seed(uint64_t x){for(int i=0;i<4;i++){x+=0x9e3779b97f4a7c15ULL;uint64_t z=x;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;s[i]=z^(z>>31);}}
static inline Q mul(Q x,Q y){Q r;double*a=x.a,*b=y.a;
 r.a[0]=a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3]; r.a[1]=a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2];
 r.a[2]=a[0]*b[2]+a[2]*b[0]+a[3]*b[1]-a[1]*b[3]; r.a[3]=a[0]*b[3]+a[3]*b[0]+a[1]*b[2]-a[2]*b[1]; return r;}
static inline Q dag(Q x){x.a[1]=-x.a[1];x.a[2]=-x.a[2];x.a[3]=-x.a[3];return x;}
static inline Q add(Q x,Q y){for(int i=0;i<4;i++)x.a[i]+=y.a[i];return x;}
static inline double nrm(Q x){return sqrt(x.a[0]*x.a[0]+x.a[1]*x.a[1]+x.a[2]*x.a[2]+x.a[3]*x.a[3]);}
static inline Q scl(Q x,double c){for(int i=0;i<4;i++)x.a[i]*=c;return x;}
#define G(x,m) U[4*(size_t)(x)+(m)]
static Q staple(Q*W,int x,int m,int dmax){ /* sum of the staples closing U_m(x): plaquette = U * staple */
 Q A={{0,0,0,0}};int xm=nb[m][0][x];
 for(int n=0;n<dmax;n++)if(n!=m){int xn=nb[n][0][x],xb=nb[n][1][x],xmb=nb[n][1][xm];
  A=add(A,mul(mul(W[4*xm+n],dag(W[4*xn+m])),dag(W[4*x+n])));
  A=add(A,mul(mul(dag(W[4*xmb+n]),dag(W[4*xb+m])),W[4*xb+n]));}
 return A;}
static int *par[2],np2;
static void sweep(int over){for(int m=0;m<4;m++)for(int p=0;p<2;p++)for(int k=0;k<np2;k++){int x=par[p][k];Q A=staple(U,x,m,4);double k0=nrm(A);Q Ai=scl(dag(A),1/k0);
  if(over){G(x,m)=mul(mul(Ai,dag(G(x,m))),Ai);continue;}
  double al=beta*k0,a0;for(;;){double r1=rnd(),r2=rnd(),r3=rnd(),c=cos(2*M_PI*r2),d=-(log(r1)+c*c*log(r3))/al,r=rnd();if(r*r<=1-0.5*d){a0=1-d;break;}}
  double z=2*rnd()-1,ph=2*M_PI*rnd(),t=sqrt(fmax(0,1-a0*a0)),q=sqrt(1-z*z);Q X={{a0,t*q*cos(ph),t*q*sin(ph),t*z}};G(x,m)=mul(X,Ai);}
 }
static void renorm(void){for(size_t i=0;i<4*(size_t)V;i++)U[i]=scl(U[i],1/nrm(U[i]));}
static double plaq(void){double S=0;for(int x=0;x<V;x++)for(int m=0;m<4;m++)for(int n=m+1;n<4;n++)S+=mul(mul(G(x,m),G(nb[m][0][x],n)),dag(mul(G(x,n),G(nb[n][0][x],m)))).a[0];return S/(6.0*V);}
int main(int c,char**v){char*mode=v[1];for(int i=0;i<4;i++)L[i]=atoi(v[2+i]);beta=atof(v[6]);int th=atoi(v[7]),nm=atoi(v[8]),ev=atoi(v[9]);seed(atoll(v[10]));FILE*f=fopen(v[11],"wb");
 V=L[0]*L[1]*L[2]*L[3];U=malloc(sizeof(Q)*4*(size_t)V);
 int st[4]={1,L[0],L[0]*L[1],L[0]*L[1]*L[2]};par[0]=malloc(4*V);par[1]=malloc(4*V);int cnt[2]={0,0};
 for(int m=0;m<4;m++)for(int d=0;d<2;d++)nb[m][d]=malloc(4*(size_t)V);
 for(int x=0;x<V;x++){int y=x,co[4],q=0;for(int m=0;m<4;m++){co[m]=y%L[m];y/=L[m];q+=co[m];}par[q&1][cnt[q&1]++]=x;
  for(int m=0;m<4;m++){nb[m][0][x]=x+(co[m]==L[m]-1?-(L[m]-1)*st[m]:st[m]);nb[m][1][x]=x+(co[m]==0?(L[m]-1)*st[m]:-st[m]);}}
 np2=V/2;for(size_t i=0;i<4*(size_t)V;i++){Q X={{1,0,0,0}};U[i]=X;}
 for(int i=0;i<th;i++){sweep(0);sweep(1);}renorm();
 if(!strcmp(mode,"slice")){for(int k=0;k<nm;k++){for(int i=0;i<ev;i++){sweep(0);}renorm();
   for(int j=0;j<L[1];j++)for(int i=0;i<L[0];i++)for(int m=0;m<2;m++)fwrite(G(i+L[0]*j,m).a,8,4,f);}
  printf("%.6f\n",plaq());fclose(f);return 0;}
 int R=atoi(v[12]),T=atoi(v[13]),ns=atoi(v[14]);Q*S=malloc(sizeof(Q)*4*(size_t)V),*S2=malloc(sizeof(Q)*4*(size_t)V),*A=malloc(sizeof(Q)*V),*Bt=malloc(sizeof(Q)*V);double*W=malloc(8*(R+1)*(T+1));
 for(int k=0;k<nm;k++){for(int i=0;i<ev;i++){sweep(0);sweep(1);sweep(1);}renorm();memcpy(S,U,sizeof(Q)*4*(size_t)V);
  for(int q=0;q<ns;q++){memcpy(S2,S,sizeof(Q)*4*(size_t)V);for(int x=0;x<V;x++)for(int m=0;m<3;m++){Q B=add(S[4*x+m],scl(dag(staple(S,x,m,3)),0.5));S2[4*x+m]=scl(B,1/nrm(B));}Q*t=S;S=S2;S2=t;}
  memset(W,0,8*(R+1)*(T+1));
  for(int m=0;m<3;m++){for(int x=0;x<V;x++){Q X={{1,0,0,0}};A[x]=X;}
   for(int r=1;r<=R;r++){for(int x=0;x<V;x++){int y=x;for(int i=1;i<r;i++)y=nb[m][0][y];A[x]=mul(A[x],S[4*y+m]);}
    for(int x=0;x<V;x++){int y=x;for(int i=0;i<r;i++)y=nb[m][0][y];Q a=A[x],l={{1,0,0,0}},rr=l;int xt=x,yt=y;
     for(int t=1;t<=T;t++){l=mul(l,G(xt,3));rr=mul(rr,G(yt,3));xt=nb[3][0][xt];yt=nb[3][0][yt];W[r*(T+1)+t]+=mul(mul(a,rr),dag(mul(l,A[xt]))).a[0]/(3.0*V);}}}}
  fwrite(W,8,(R+1)*(T+1),f);}
 printf("%.6f\n",plaq());fclose(f);return 0;}
"""

TITLE = 'Yang–Mills: a grid of twists'

BEATS = [
    ("Physics reads the world one small place at a time too. Take a square, and carry an arrow around its edge.", 0.3),
    ("Each side has a rule for how far to turn it. Come home, and the arrow may not match the one you left with. That leftover twist is "
     "the field inside the square.", 0.3),
    ("Nobody can say which way is up at a corner. So turn the corners however you like. Every rule changes, and the leftover twist "
     "doesn't. Only the loop is real.", 0.6),
    ("Now give opposite sides the same rule. For light, the arrow turns in a flat circle, turns simply add, and two routes to the same "
     "corner agree. In Yang–Mills theory it turns in three dimensions, in a space of its own, where order matters. There the routes "
     "disagree, so the field stirs up more field.", 0.3,
     "Now give opposite sides the same rule. For light, the arrow turns in a flat circle, turns simply add, and two routes to the same "
     "corner agree. In Yang Mills theory it turns in three dimensions, in a space of its own, where order matters. There the routes "
     "disagree, so the field stirs up more field."),
    ("Now tile space and time with such squares. This is a computer simulation: one slice of a jittering field in four dimensions.", 0.3),
    ("Cut the squares finer and each one is calmer, because every big twist is the small ones multiplied together. The question is "
     "whether the physics settles as the grid gets finer.", 0.6),
    ("So measure something: how hard two charges pull on each other. Coarse grid, finer, finer still. The points land on one curve.", 0.6),
    ("Measured against light's, the pull goes slack up close. Far apart it never lets go, because the lines of the field bunch into a tube, where light's lines "
     "spread out and fade.", 0.4),
    ("For fifty years that rested on physicists' calculations and on simulation. The new proof builds a limit, whose strength fades up close. And far away, "
     "on a coarse enough grid, it's proved that the pull never lets go, and that the field's ripples have a mass. In the limit, both are open.", 0.6),
    ("And a twist measured around a loop is also how you'd catch a whirlpool.", 0.6),
]


def cue(B, i, frag):
    """The moment (seconds) the voice says `frag` in beat i."""
    return word_at(B, BEATS, i, frag)


def at(t, t0, d=0.6):
    return ease((t - t0) / d)


RAMP = LinearSegmentedColormap.from_list('twist', ['#0f1a2c', '#1d4673', '#58809f', '#b9a07a', '#f0b44c', '#ffe9a8'])
LEVELS = (4, 8, 16, 32)                                    # tiles along a side of the slice


# ------------------------------------------------------------------------------------------------------------ the simulation

def qmul(p, q):
    a, b = p[..., 0], q[..., 0]
    u, v = p[..., 1:], q[..., 1:]
    return np.concatenate([(a * b - (u * v).sum(-1))[..., None], a[..., None] * v + b[..., None] * u + np.cross(u, v)], axis=-1)


def qdag(p):
    return p * np.array([1.0, -1, -1, -1])


def tile_twists(U, s):
    """Class angle (0 to pi) of the loops round the s x s tiles of a slice U[j, i, mu], links as unit quaternions."""
    n = U.shape[0]
    X, Y = U[:, :, 0], U[:, :, 1]
    lx, ly = X, Y
    for k in range(1, s):
        lx = qmul(lx, np.roll(X, -k, axis=1))
        ly = qmul(ly, np.roll(Y, -k, axis=0))
    P = qmul(qmul(lx, np.roll(ly, -s, axis=1)), qdag(qmul(ly, np.roll(lx, -s, axis=0))))
    return np.arccos(np.clip(P[::s, ::s, 0], -1, 1)) if n % s == 0 else None


def run_su2(work, jobs):
    """Compile the simulation once and run the jobs (argument lists), three at a time."""
    d = f'{work}/data'
    os.makedirs(d, exist_ok=True)
    with open(f'{d}/su2.c', 'w') as fh:
        fh.write(SU2_C)
    subprocess.run(['cc', '-O3', '-ffast-math', '-o', f'{d}/su2', f'{d}/su2.c', '-lm'], check=True)
    ps = [subprocess.Popen([f'{d}/su2'] + [str(x) for x in j], stdout=subprocess.DEVNULL) for j in jobs]
    for p in ps:
        if p.wait():
            raise RuntimeError('su2 failed')


def coulomb_distance(R, n=96):
    """r_I with 1/r_I^2 = 4 pi (G(r) - G(r+1)), G the lattice Coulomb potential: the distance at which the grid's own 1/r^2 law reads."""
    k = 2 * np.pi * np.arange(n) / n
    s = 4 * np.sin(k / 2) ** 2
    D = s[:, None, None] + s[None, :, None] + s[None, None, :]
    D[0, 0, 0] = np.inf
    G = np.array([(np.cos(k * r)[:, None, None] / D).sum() / n ** 3 for r in range(1, R + 1)])
    return 1 / np.sqrt(4 * np.pi * (G[:-1] - G[1:]))


GRIDS = ((2.3, 12, 5, 5, 12, 600, 1), (2.4, 14, 6, 6, 16, 450, 2), (2.5, 16, 7, 6, 24, 350, 3))   # beta, side, R, T, smearing, measurements, seed


def prepare(work):
    """About a minute: the slice at 32 successive sweeps, and the pull at three spacings."""
    path = data_path(work, 'p1_yangmills.npz')
    if os.path.exists(path):
        return
    d = f'{work}/data'
    jobs = [['slice', 32, 32, 12, 12, 2.5, 120, 32, 1, 11, f'{d}/slice.bin']]
    jobs += [['loops', L, L, L, L, b, 200, n, 2, sd, f'{d}/loops{k}.bin', R, T, ns] for k, (b, L, R, T, ns, n, sd) in enumerate(GRIDS)]
    run_su2(work, jobs)
    U = np.fromfile(f'{d}/slice.bin').reshape(-1, 32, 32, 2, 4)
    out = {f'th{m}': np.array([tile_twists(u, 32 // m) for u in U]).astype(np.float32) for m in LEVELS}
    out['links'] = U.astype(np.float32)
    for k, (b, L, R, T, ns, n, sd) in enumerate(GRIDS):
        w = np.fromfile(f'{d}/loops{k}.bin').reshape(-1, R + 1, T + 1)
        w = w[:len(w) // 20 * 20].reshape(20, -1, R + 1, T + 1).mean(1)
        rI = coulomb_distance(R)
        jk = (w.sum(0) - w) / 19
        F = np.array([np.diff(np.log(m[1:, 2] / m[1:, 3])) for m in jk]) * rI ** 2
        y, e = F.mean(0), F.std(0) * 19 ** 0.5
        r1 = np.exp(np.interp(0.0, np.log(y), np.log(rI)))        # the distance where r^2 F = 1, in squares of this grid
        out[f'r{k}'], out[f'y{k}'], out[f'e{k}'], out[f's{k}'] = rI / r1, y, e, 1 / r1
    np.savez(path, **out)


@lru_cache(maxsize=1)
def data():
    return dict(np.load(data_path(workdir(), 'p1_yangmills.npz')))


@lru_cache(maxsize=1)
def pull_fit():
    """A smooth line through all the points: r^2 F = c r^p + s r^2."""
    from scipy.optimize import curve_fit
    D = data()
    x, y = np.concatenate([D[f'r{k}'] for k in range(3)]), np.concatenate([D[f'y{k}'] for k in range(3)])
    f = lambda r, c, p, s: c * r ** p + s * r ** 2
    P, _ = curve_fit(f, x, y, p0=(0.5, 0.5, 0.5), sigma=0.02 + 0.02 * y)
    return P


def twists(m, t, rate=0.4):
    """The twists of the m x m tiles at time t: the simulation's sweeps, one every `rate` seconds, eased from one to the next."""
    A = data()[f'th{m}']
    k = max(0.0, t / rate)
    i, f = int(k), k - int(k)
    n = len(A)
    return A[i % n] + (A[(i + 1) % n] - A[i % n]) * ease(f)


def tiles(ax, th, x0, y0, size, a=1.0, gap=0.05, wedges=True, zorder=1, cmap=RAMP):
    """Square tiles coloured by their twist; for few tiles a wedge opened by the twist in each."""
    m = th.shape[0]
    s = size / m
    g = gap * s
    i, j = np.meshgrid(np.arange(m), np.arange(m))
    X, Y = x0 + i.ravel() * s + g / 2, y0 + j.ravel() * s + g / 2
    w = s - g
    V = np.stack([np.stack([X, Y], 1), np.stack([X + w, Y], 1), np.stack([X + w, Y + w], 1), np.stack([X, Y + w], 1)], axis=1)
    c = cmap(th.ravel() / math.pi)
    c[:, 3] = a
    ax.add_collection(PolyCollection(V, facecolors=c, edgecolors='none', zorder=zorder))
    if wedges and m <= 16:
        r = 0.32 * s
        u = np.linspace(0, 1, 14)
        cx, cy = X + w / 2, Y + w / 2
        base = 2.399 * np.arange(m * m)                           # which way "up" points in a tile means nothing: spread it about
        ang = base[:, None] + th.ravel()[:, None] * u[None, :]
        P = np.stack([cx[:, None] + r * np.cos(ang), cy[:, None] + r * np.sin(ang)], axis=-1)
        C = np.stack([cx, cy], 1)[:, None, :]
        W_ = np.concatenate([C, P, C], axis=1)
        dark = th.ravel() > 0.55 * math.pi
        col = np.where(dark[:, None], np.array([[0.05, 0.06, 0.10, 0.85 * a]]), np.array([[1, 1, 1, 0.75 * a]]))
        ax.add_collection(PolyCollection(W_, facecolors=np.column_stack([col[:, :3], 0.28 * col[:, 3]]), edgecolors=col,
                                         linewidths=1.6 if m <= 8 else 0.9, zorder=zorder + 0.1))


# --------------------------------------------------------------------------------------------------------------- one square

S0, YB, XL = 4.4, 2.0, 5.8
CORN = np.array([(XL, YB), (XL + S0, YB), (XL + S0, YB + S0), (XL, YB + S0)])
RULE = np.array([0.95, -0.55, 0.85, 0.60])                        # how far each side turns the arrow (radians)
TOTAL = RULE.sum()
UP0 = 1.25


def pie(ax, x, y, r, a0, a1, color, a=1.0, fill=0.35, lw=2.5, zorder=4, tip=True):
    """A wedge from angle a0 to a1 with an arrow on its rim."""
    if a <= 0 or abs(a1 - a0) < 1e-3:
        return
    u = np.linspace(a0, a1, 40)
    ax.add_patch(mp.Polygon(np.column_stack([np.append(x, x + r * np.cos(u)), np.append(y, y + r * np.sin(u))]), closed=True, fc=color,
                            ec='none', alpha=fill * a, zorder=zorder))
    glow(ax, x + r * np.cos(u), y + r * np.sin(u), color, a, lw=lw, r=2, zorder=zorder)
    if tip:
        d = 1 if a1 > a0 else -1
        e, w = np.array([math.cos(a1), math.sin(a1)]), d * np.array([-math.sin(a1), math.cos(a1)])
        q, h = np.array([x, y]) + r * e, 0.20 * r ** 0.5
        ax.add_patch(mp.Polygon([q + h * w, q - 0.25 * h * w + 0.6 * h * e, q - 0.25 * h * w - 0.6 * h * e], color=color, alpha=a,
                                zorder=zorder + 0.2))


def dial(ax, x, y, g, a, r=0.62):
    """A corner's own idea of up: a disc with a tick that turns with the choice g."""
    ax.add_patch(mp.Circle((x, y), r, fc='#161b26', ec=GREY, lw=1.6, alpha=a, zorder=3))
    for k in range(12):
        c, s = math.cos(g + k * math.pi / 6 + math.pi / 2), math.sin(g + k * math.pi / 6 + math.pi / 2)
        ax.plot([x + 0.88 * r * c, x + r * c], [y + 0.88 * r * s, y + r * s], color=GREY, lw=1, alpha=0.6 * a, zorder=3.1)
    c, s = math.cos(g + math.pi / 2), math.sin(g + math.pi / 2)
    ax.plot([x + 0.74 * r * c, x + 1.16 * r * c], [y + 0.74 * r * s, y + 1.16 * r * s], color=BLUE, lw=4, alpha=a, zorder=3.2,
            solid_capstyle='round')


def hand(ax, x, y, ang, color, a=1.0, r=0.56, lw=3.4, zorder=5):
    arrow(ax, x - 0.0 * r * math.cos(ang), y, x + r * math.cos(ang), y + r * math.sin(ang), a, color, lw=lw, head=17, zorder=zorder)
    if a > 0:
        ax.plot([x], [y], 'o', ms=6, color=color, alpha=a, mec='none', zorder=zorder)


def frames_at(t, B):
    """The four corners' choices of up at time t (zero until beat 2)."""
    if not B.on(2):
        return np.zeros(4)
    u = t - cue(B, 2, 'which way') + 0.1
    s = ease(u / 1.0)
    A, w, f = np.array([1.5, 2.1, 1.3, 1.9]), np.array([0.9, 0.67, 1.13, 0.8]), np.array([0.0, 1.1, 2.0, 0.5])
    return s * A * (np.sin(w * max(0, u) + f) - np.sin(f)) + s * 0.0


def one_square(ax, t, B, a):
    g = frames_at(t, B)
    draw_sq = at(t, cue(B, 0, 'Take a square') - 0.2, 1.3)
    x, y = partial(np.append(CORN[:, 0], CORN[0, 0]), np.append(CORN[:, 1], CORN[0, 1]), draw_sq)
    if t < B.s(1):                                                 # many small places; we take one
        ag = a * (1 - B.q(0, 4.6, 1.8))
        for k in range(-6, 7):
            ax.plot([XL + k * S0] * 2, [YB - 30, YB + 30], color=GREY, lw=1.6, alpha=0.55 * ag, zorder=1)
            ax.plot([XL - 40, XL + 40], [YB + k * S0] * 2, color=GREY, lw=1.6, alpha=0.55 * ag, zorder=1)
    glow(ax, x, y, WHITE, a, lw=3.5, r=2)
    t0, t1 = cue(B, 0, 'around its') - 0.1, cue(B, 1, 'Come home') + 0.55      # the first trip round
    left = cue(B, 1, 'That leftover') - 0.1
    lap = 4 * ease((t - t0) / (t1 - t0)) if t < t1 else 4.0
    home = ease((t - t1) / 0.8)
    if B.on(2):
        lap = 4 * (((B.u(2) - 0.1) / 3.4) % 1.0)
    first = t < t1
    da = at(t, cue(B, 0, 'carry') - 0.5, 0.7)
    acc = np.concatenate([[0], np.cumsum(RULE)])
    for k in range(4):
        dial(ax, *CORN[k], g[k], a * da)
    # the side rules, as wedges
    mid, out = (CORN + np.roll(CORN, -1, 0)) / 2, np.array([(0, -0.85), (0.95, 0), (0, 0.85), (-0.95, 0)])
    rule = RULE + np.roll(g, -1) - g
    hot = math.exp(-((t - cue(B, 2, 'Every rule') - 0.4) / 0.45) ** 2) if B.on(2) else 0
    for k in range(4):
        ak = a * (ease((lap - k) / 0.5) if first else 1.0)
        if hot > 0.02:
            ax.add_patch(mp.Circle(mid[k] + out[k], 0.46 + 0.22 * hot, fill=False, ec=BLUE, lw=5 * hot, alpha=hot * a, zorder=3))
        px, py = mid[k] + out[k]
        ax.add_patch(mp.Circle((px, py), 0.46, fc='#121722', ec=DIM, lw=1.2, alpha=0.9 * ak, zorder=3))
        pie(ax, px, py, 0.40, math.pi / 2, math.pi / 2 + rule[k], BLUE, ak, fill=0.45, lw=2.4)
    # the arrow you left with, the ones along the way, the one that came home
    hand(ax, *CORN[0], UP0 + g[0], WHITE, a * da)
    for k in (1, 2, 3):
        hand(ax, *CORN[k], UP0 + acc[k] + g[k], '#d9c48a', 0.55 * a * (1.0 if not first else ease((lap - k) / 0.2)), lw=2.6)
    k = min(3, int(lap))
    f = lap - k
    if 0 < lap < 4:
        p = CORN[k] + (CORN[(k + 1) % 4] - CORN[k]) * f
        ax.add_patch(mp.Circle(p, 0.60, fc=BG, ec=YELLOW, lw=1.5, alpha=0.75 * a, zorder=5.5))
        hand(ax, p[0], p[1], UP0 + acc[k] + g[k] + f * rule[k], YELLOW, a, lw=4, zorder=6)
    if home > 0:
        hand(ax, *CORN[0], UP0 + TOTAL + g[0], YELLOW, a * home, lw=3.8)
        pie(ax, *CORN[0], 0.50, UP0 + g[0], UP0 + g[0] + TOTAL * home, GOLD, a, fill=0.5, lw=3, zorder=4.5)
        # its copy moves inside: the field in the square
        m = at(t, left, 1.5)
        gap = math.exp(-((t - cue(B, 1, 'may not match') - 0.5) / 0.5) ** 2) if t < left else 0
        if gap > 0.02:
            ax.add_patch(mp.Circle(CORN[0], 0.62 + 0.5 * gap, fill=False, ec=GOLD, lw=5 * gap, alpha=gap * a, zorder=6))
        c = CORN[0] + (CORN.mean(0) - CORN[0]) * m
        if m > 0:
            ax.add_patch(mp.Rectangle(CORN[0], S0, S0, fc=GOLD, alpha=0.13 * m * a, zorder=1))
            stay = sum(math.exp(-((t - cue(B, 2, w) - 0.35) / 0.4) ** 2) for w in ('the leftover', 'Only the')) if B.on(2) else 0
            pie(ax, c[0], c[1], 0.5 + 0.75 * m + 0.35 * stay, UP0, UP0 + TOTAL, GOLD, a, fill=0.45 + 0.3 * min(1, stay), lw=4.5 + 2 * stay)
            txt(ax, c[0], CORN[0][1] + 0.75, 'the field inside', a * at(t, cue(B, 1, 'the field inside') - 0.1), size=28, color=GOLD, ha='center')
            real = at(t, cue(B, 2, 'Only the') - 0.1, 1.2) if B.on(2) else 0
            if real > 0:                                           # only the loop is real
                glow(ax, *partial(np.append(CORN[:, 0], CORN[0, 0]), np.append(CORN[:, 1], CORN[0, 1]), real), GOLD, a, lw=5, r=3, zorder=3.4)


# --------------------------------------------------------------------------------------------------------- light and Yang–Mills

def turn(axis, ang):
    c, s = math.cos(ang), math.sin(ang)
    return np.array([[1, 0, 0], [0, c, -s], [0, s, c]]) if axis == 0 else np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]])


def book(ax, x, y, R, a, scale=1.0, zorder=6):
    """A small box with six different faces, turned by R, seen a little from the side."""
    V = rot3(-0.45, 0.42)
    h = np.array([0.50, 0.66, 0.17]) * scale
    F = []
    for d in range(3):
        for s in (-1, 1):
            u, v = np.eye(3)[(d + 1) % 3], np.eye(3)[(d + 2) % 3]
            q = [s * np.eye(3)[d] * h[d] + (p * u + r * v) * h for p, r in ((-1, -1), (1, -1), (1, 1), (-1, 1))]
            col = {(2, 1): BLUE, (2, -1): PURPLE, (0, 1): '#e8e4da', (0, -1): '#b98a3a', (1, 1): '#e8e4da', (1, -1): '#e8e4da'}[(d, s)]
            Q = np.array(q) @ (V @ R).T
            n = (V @ R) @ (s * np.eye(3)[d])
            if n[2] > 0:
                F.append((Q[:, 2].mean(), Q[:, :2], rgb(col) * (0.35 + 0.65 * abs(n @ LIGHT))))
                if d == 2 and s == 1:                              # a mark on the cover, so that its top is known
                    m = np.array([(-0.28, 0.12, h[2]), (0.28, 0.12, h[2]), (0.0, 0.48, h[2])]) * np.array([scale, scale, 1])
                    F.append((Q[:, 2].mean() + 1e-3, (m @ (V @ R).T)[:, :2], np.array([1, 1, 1.0])))
    for _, q, c in sorted(F, key=lambda e: e[0]):
        ax.add_patch(mp.Polygon(q + [x, y], closed=True, fc=np.clip(c, 0, 1), ec='#0b0e16', lw=1.2, alpha=a, zorder=zorder))


def cue3(B):
    """Beat 3: light sets off, it arrives, the turn into space, the books arrive, the routes disagree."""
    c = lambda f: cue(B, 3, f) - B.s(3)
    return c('For light') - 0.1, c('agree') + 0.1, c('it turns in three') - 0.5, c('There the routes') - 0.2, c('disagree') - 0.1


def trail(ax, u, a):
    for via, col in ((CORN[1], GOLD), (CORN[3], BLUE)):
        x, y = partial([CORN[0][0], via[0], CORN[2][0]], [CORN[0][1], via[1], CORN[2][1]], u)
        glow(ax, x, y, col, 0.9 * a, lw=4, r=2, zorder=3.5)


def two_routes(ax, t, B, a):
    """The same rule on both horizontal sides and the same on both vertical sides; two ways to the far corner."""
    c0, c1, c2, c3 = CORN
    C3 = cue3(B)
    glow(ax, np.append(CORN[:, 0], c0[0]), np.append(CORN[:, 1], c0[1]), WHITE, 0.55 * a, lw=2.6, r=1)
    sw = B.q(3, C3[2], 0.8)                                          # from the flat arrow to the turn in space
    flat, space = a * (1 - sw), a * ease((sw - 0.5) / 0.5)

    def along(u, p, q, r):
        return p + (q - p) * min(1, 2 * u) if u < 0.5 else q + (r - q) * (2 * u - 1)

    al, be = 1.15, 0.75                                            # the turn on both level sides, and on both upright sides
    for (x, y), v in zip((CORN + np.roll(CORN, -1, 0)) / 2 + np.array([(0, -0.85), (0.95, 0), (0, 0.85), (-0.95, 0)]), (al, be, al, be)):
        q = flat * B.q(3, 0.0, 0.6)
        if q > 0 and 0.4 < B.u(3) < 2.6:                            # the two pairs, one after the other
            w = math.exp(-((B.u(3) - (0.9 if v == al else 1.7)) / 0.35) ** 2)
            ax.add_patch(mp.Circle((x, y), 0.46 + 0.25 * w, fill=False, ec=WHITE if v == al else '#7f95cc', lw=5 * w, alpha=w * a, zorder=3))
        if q > 0:
            ax.add_patch(mp.Circle((x, y), 0.46, fc='#121722', ec=DIM, lw=1.2, alpha=0.9 * q, zorder=3))
            pie(ax, x, y, 0.40, math.pi / 2, math.pi / 2 + v, WHITE if v == al else '#7f95cc', q, fill=0.45, lw=2.4)
    if flat > 0:
        u = min(1.0, max(0.0, (B.u(3) - C3[0]) / (C3[1] - C3[0])))
        trail(ax, u, flat)
        for via, col, lab in ((c1, GOLD, 0), (c3, BLUE, 1)):
            g1, g2 = (al, be) if via is c1 else (be, al)
            ang = 0.3 + g1 * min(1, 2 * u) + g2 * max(0, 2 * u - 1)
            p = along(u, c0, via, c2)
            ax.add_patch(mp.Circle(p, 0.66, fc=BG, ec=col, lw=1.6, alpha=0.8 * flat, zorder=5))
            hand(ax, p[0], p[1], ang, col, flat, r=0.62 if lab == 0 else 0.44, lw=5.5 if lab == 0 else 3.2, zorder=6 + 0.2 * lab)
        txt(ax, 13.6, 4.9, 'light', flat * B.q(3, C3[0], 0.6), size=32, color=WHITE, ha='center')
        txt(ax, 13.6, 4.15, 'the routes agree', flat * B.q(3, C3[1] - 0.4, 0.5), size=26, color=GREY, ha='center')
    if space > 0:
        u = min(1.0, max(0.0, (B.u(3) - C3[2] - 0.7) / (C3[3] - C3[2] - 0.5)))
        q = math.pi / 2
        e = ease((B.u(3) - C3[4]) / 0.7)
        trail(ax, u, space)
        # gold: horizontal rule first, then vertical; blue: the other way
        RA = turn(1, q * max(0, 2 * u - 1)) @ turn(0, q * min(1, 2 * u))
        RB = turn(0, q * max(0, 2 * u - 1)) @ turn(1, q * min(1, 2 * u))
        pa, pb = along(u, c0, c1, c2), along(u, c0, c3, c2)
        off = ease((u - 0.72) / 0.28)
        for p, R, col, o in ((pa, RA, GOLD, np.array([0.95, 0.0])), (pb, RB, BLUE, np.array([-0.75, 0.55]))):
            p = p + o * off
            ax.add_patch(mp.Circle(p, 0.95, fc=BG, ec=col, lw=2.6, alpha=0.9 * space, zorder=5))
            book(ax, p[0], p[1], R, space, 0.98)
        if u < 0.02:
            book(ax, c0[0], c0[1], np.eye(3), space, 0.98)
        txt(ax, 13.6, 4.9, 'Yang–Mills', space, size=32, color=WHITE, ha='center')
        txt(ax, 13.6, 4.15, 'they disagree', a * e, size=26, color=GOLD, ha='center')
        if e > 0:
            ax.add_patch(mp.Rectangle(c0, S0, S0, fc=GOLD, alpha=0.13 * e * a, zorder=1))
            m = CORN.mean(0) + np.array([0, 0.25])
            grow = at(t, cue(B, 3, 'stirs up') - 0.2, 1.6)                 # field that makes more field: one whirl, then more round it
            for n, r in enumerate((0.55, 1.0, 1.45)):
                q = a * e * (1.0 if n == 0 else ease(2 * grow - 0.6 * (n - 1)))
                if q <= 0:
                    continue
                tt = np.linspace(0, 1.6 * math.pi, 60) + (2.6 - 0.5 * n) * t + 2.0 * n
                glow(ax, m[0] + r * np.cos(tt), m[1] + r * np.sin(tt), GOLD, q, lw=4.5, r=2)
                k = tt[-1]
                arrow(ax, m[0] + r * math.cos(k - 0.06 / r), m[1] + r * math.sin(k - 0.06 / r), m[0] + r * math.cos(k + 0.14 / r),
                      m[1] + r * math.sin(k + 0.14 / r), q, GOLD, lw=4, head=24)
            txt(ax, m[0], CORN[0][1] + 0.38, 'more field', a * grow, size=26, color=GOLD, ha='center')


# -------------------------------------------------------------------------------------------------------------- the pull

def dipole_lines(d, n=9):
    """Field lines of a plus and a minus charge a distance d apart, as curves from one to the other."""
    out = []
    for k in range(n):
        al = math.pi * (k + 0.5) / n * 0.93 + 0.03
        P = np.array([-d / 2 + 0.05 * math.cos(al), 0.05 * math.sin(al)])
        pts = [P]
        for _ in range(500):
            def f(Q):
                a, b = Q - [-d / 2, 0], Q - [d / 2, 0]
                e = a / np.linalg.norm(a) ** 3 - b / np.linalg.norm(b) ** 3
                return e / np.linalg.norm(e)
            h = 0.03 + 0.05 * min(np.linalg.norm(P - [-d / 2, 0]), np.linalg.norm(P - [d / 2, 0]))
            P = P + h * f(P + 0.5 * h * f(P))
            pts.append(P)
            if np.linalg.norm(P - [d / 2, 0]) < 0.07 or np.linalg.norm(P) > 9:
                break
        out.append(np.array(pts))
    return out


@lru_cache(maxsize=None)
def dipole_unit():
    return dipole_lines(1.0 * 4)                                    # d = 4; the picture for another d is a rescaling


def draw_pair(ax, cx, cy, d, a, kind, t):
    if a <= 0:
        return
    if kind == 'light':
        L = []
        for P in dipole_unit():
            Q = P * d / 4
            keep = (np.abs(Q[:, 1]) < 1.55) & (np.abs(Q[:, 0]) < 3.5)
            Q = np.where(keep[:, None], Q, np.nan)
            L += [Q + [cx, cy], Q * [1, -1] + [cx, cy]]
        for Q in L:
            ax.plot(Q[:, 0], Q[:, 1], color='#e8e4c8', lw=1.8, alpha=0.75 * a, zorder=2)
    else:
        x = np.linspace(-1, 1, 160)
        w = 0.42 * (1 - np.exp(-(1 - np.abs(x)) * d / 0.5))
        for k in np.linspace(-1, 1, 9):
            wob = 0.05 * np.sin(2.2 * x * d + 3 * t + 2 * k) * (1 - np.abs(x))
            ax.plot(cx + x * d / 2, cy + k * w + wob, color=YELLOW, lw=1.8, alpha=0.75 * a, zorder=2)
    for s, c in ((-1, RED), (1, BLUE)):
        glowdot(ax, cx + s * d / 2, cy, c, a, ms=17, r=2)


PX, PY, PW, PH = 9.1, 1.6, 6.0, 5.9                                # the plot, in world units
RMAX, YMAX = 1.75, 2.45


def plot_xy(r, y):
    return PX + PW * np.asarray(r) / RMAX, PY + PH * np.asarray(y) / YMAX


SHADE = ('#8c7ac8', '#58a6dd', '#a8efe0')


def pull_plot(ax, t, B, a):
    D = data()
    arrow(ax, PX, PY, PX + PW + 0.35, PY, a, GREY, lw=1.8, head=13)
    arrow(ax, PX, PY, PX, PY + PH + 0.35, a, GREY, lw=1.8, head=13)
    txt(ax, PX + PW / 2, PY - 0.48, 'distance between the charges', a, size=24, color=GREY, ha='center')
    ax.text(PX - 0.35, PY + PH / 2, "pull, against light's law", color=GREY, fontsize=24, rotation=90, ha='center', va='center', alpha=a)
    txt(ax, 15.4, 8.45, 'simulated: SU(2), no quarks', a, size=20, color=GREY, ha='right')
    txt(ax, 15.4, 8.08, "each grid's scale matched at one point", a, size=20, color=GREY, ha='right')
    c, p, s = pull_fit()
    r = np.linspace(0.02, RMAX * 0.985, 200)
    y = c * r ** p + s * r ** 2
    keep = y < YMAX * 1.02
    gridc = [cue(B, 6, 'Coarse') - 0.2, cue(B, 6, 'finer,') - 0.2, cue(B, 6, 'finer still') - 0.2]
    fr = at(t, cue(B, 6, 'land on') - 0.3, 1.8)
    X, Y = partial(*plot_xy(r[keep], y[keep]), fr)
    if fr > 0:
        glow(ax, X, Y, YELLOW, 0.8 * a, lw=2.6, r=2, zorder=2)
    for k, lab in enumerate(('coarse', 'finer', 'finer still')):
        x, yy, e, sz = D[f'r{k}'], D[f'y{k}'], D[f'e{k}'], float(D[f's{k}'])
        st = gridc[k] - B.s(6)
        for i in range(len(x)):
            q = B.q(6, st + 0.09 * i, 0.5)
            if q <= 0 or yy[i] > YMAX or x[i] > RMAX:
                continue
            X, Y = plot_xy(x[i], yy[i])
            Y = Y + 1.2 * (1 - q)
            h = 0.5 * PW * sz / RMAX * 0.55
            eb = PH * e[i] / YMAX
            ax.plot([X, X], [Y - eb, Y + eb], color=SHADE[k], lw=1.6, alpha=a * q, zorder=4)
            ax.add_patch(mp.Rectangle((X - h, Y - h), 2 * h, 2 * h, fc=SHADE[k], ec=BG, lw=1, alpha=0.92 * a * q, zorder=5 + 0.1 * k))
        la = a * B.q(6, st, 0.5) * (1 - B.q(7, 0.0, 0.8))
        if la > 0:
            h = 0.5 * PW * sz / RMAX * 0.55
            ax.add_patch(mp.Rectangle((9.85 - h, 7.0 - 0.80 * k - h), 2 * h, 2 * h, fc=SHADE[k], alpha=la))
            txt(ax, 10.45, 7.0 - 0.80 * k, lab, la, size=26, color=SHADE[k])


def separation(t, B):
    """How far apart the charges are on the plot's axis in beats 6 to 8."""
    if not B.on(7):
        return 0.75 + 0.35 * math.sin(1.1 * (t - B.s(6)))
    u = B.u(7)
    s0 = 0.75 + 0.35 * math.sin(1.1 * (B.s(7) - B.s(6)))
    near, far, tube = cue(B, 7, 'the pull goes') - B.s(7), cue(B, 7, 'Far apart') - B.s(7), cue(B, 7, 'spread out') - B.s(7)
    r = keyed(u, [(0.0, s0), (0.2, s0), (near + 0.9, 0.22), (far - 0.1, 0.22), (tube, 1.45), (60, 1.45)])
    return r - (0.16 * (1 - math.cos(1.1 * (u - tube))) if u > tube else 0)


def draw(fig, t, B):
    fig.patch.set_facecolor(BG)
    b4 = B.s(4)
    # one square, then the two routes, then the grid it belongs to
    F0 = np.array([XL - S0, YB - S0])                              # the field's lower left corner: our square is its tile (1, 1)
    FS = 4 * S0
    view = keyed(t, [(0, (8.0, 4.2, 24.0)), (0.8, (8.0, 4.2, 24.0)), (B.s(0) + 4.6, (8.0, 4.2, 7.9)), (B.s(3) - 0.1, (8.0, 4.2, 7.6)), (B.s(3) + 1.6, (9.0, 4.3, 8.6)), (b4 - 0.2, (9.0, 4.3, 8.6)),
                     (b4 + 3.2, (F0[0] + FS / 2 + 6.4, F0[1] + FS / 2 - 0.25, 20.0)), (B.s(6), (F0[0] + FS / 2 + 6.4, F0[1] + FS / 2 - 0.25, 20.0)),
                     (B.s(6) + 1.2, (F0[0] + FS / 2 + 10.4, F0[1] + FS / 2 - 0.2, 24.0))])
    ax = cam(fig, *view)
    top = cam(fig, zorder=5)
    heading(top, 'Yang–Mills', B.a(0, 0.8) * (1 - B.q(4, 0.0, 0.8)))
    if not B.on(3) or B.u(3) < 0.7:
        one_square(ax, t, B, 1 - B.q(3, 0.0, 0.7))
    if B.on(3) and B.u(4) < 1.6:
        two_routes(ax, t, B, B.q(3, 0.2, 0.7) * (1 - B.q(4, 0.0, 1.5)))
    if B.on(4) and not (B.on(7) and B.u(7) > 1.0):
        af = B.q(4, 0.3, 1.4) * (1 - B.q(7, 0.0, 0.9)) * (1 - 0.72 * B.q(6, 0.0, 1.0))
        L5 = B.e(5) - B.s(5)
        marks = [(B.s(5) + 0.35, 1), (cue(B, 5, 'each one') - 0.1, 2), (cue(B, 5, 'as the grid') - 0.2, 3)]
        lev = 0
        for tm, k in marks:
            if t >= tm:
                lev = k
        if B.on(6):
            lev = 1 + (t > cue(B, 6, 'finer,') - 0.2) + (t > cue(B, 6, 'finer still') - 0.2)
        tw = t - b4
        last = [tm for tm, k in marks if k == lev]
        cross = ease((t - last[0]) / 0.7) if last and not B.on(6) else 1.0
        if cross < 1:
            tiles(ax, twists(LEVELS[lev - 1], tw), F0[0], F0[1], FS, af, zorder=1)
        tiles(ax, twists(LEVELS[lev], tw), F0[0], F0[1], FS, af * cross, zorder=1.5)
        big, small_ = cue(B, 5, 'every big') - 0.1, cue(B, 5, 'small ones') - 0.1
        q = at(t, big, 0.5) * (1 - at(t, cue(B, 5, 'The question') + 0.3, 0.6))
        if q > 0:                                                  # one big square, and the small ones it is made of
            o, S = F0 + FS / 4 * np.array([1, 2]), FS / 4
            n = LEVELS[lev] // 4
            for i in range(n):
                for j in range(n):
                    w = at(t, small_ + 0.9 * (i + j * n) / (n * n), 0.25)
                    if w > 0:
                        ax.add_patch(mp.Rectangle(o + S / n * np.array([i, j]), S / n, S / n, fill=False, ec=WHITE, lw=3, alpha=q * w, zorder=2.5))
            ax.add_patch(mp.Rectangle(o, S, S, fill=False, ec=YELLOW, lw=6, alpha=q, zorder=2.6))
        # what the colours mean, and how many squares have which twist
        ah = B.q(4, 3.4, 1.0) * (1 - B.q(6, 0.0, 0.7))
        if ah > 0:
            histogram(top, lev, cross, ah, B)
    if B.on(6):
        ap = B.q(6, 0.4, 0.9) * (1 - B.q(9, 0.0, 0.9))
        dim8 = 1 - 0.62 * at(t, cue(B, 8, 'The new proof') - 0.2, 0.8)              # the plot steps back when the proof is spoken of
        pull_plot(top, t, B, ap * dim8)
        r = separation(t, B)
        d = 0.5 + 3.5 * r
        a6 = B.q(6, 0.5, 0.8) * (1 - B.q(7, 0.0, 0.8))
        if a6 > 0:
            for s, c in ((-1, RED), (1, BLUE)):
                glowdot(top, 4.05 + s * d / 2, 4.5, c, a6, ms=26)
            arrow(top, 4.05 - d / 2 + 0.35, 4.5, 4.05 - d / 2 + 0.95, 4.5, a6, WHITE, lw=4, head=20)
            arrow(top, 4.05 + d / 2 - 0.35, 4.5, 4.05 + d / 2 - 0.95, 4.5, a6, WHITE, lw=4, head=20)
        c, p, s = pull_fit()
        if B.on(7):
            a7 = B.q(7, 0.3, 0.9) * (1 - B.q(9, 0.0, 0.9))
            X, Y = plot_xy(r, c * r ** p + s * r ** 2)
            glowdot(top, X, Y, WHITE, a7 * dim8, ms=13)
            # light on the same axes: a flat line
            fl = B.q(7, 0.2, 1.4)
            if fl > 0:
                x, y = partial(*plot_xy([0, RMAX * 0.97], [0.62, 0.62]), fl)
                top.plot(x, y, color='#e8e4c8', lw=2.6, ls=(0, (5, 3)), alpha=0.9 * a7 * dim8, zorder=2)
                Xl, Yl = plot_xy(r, 0.62)
                top.plot([Xl], [Yl], 'o', ms=9, color='#e8e4c8', alpha=a7 * fl * dim8)
                txt(top, PX + PW - 0.05, Yl - 0.35, 'light', a7 * fl * dim8, size=24, color='#e8e4c8', ha='right')
            low = 1 - B.q(8, 0.0, 0.8)
            draw_pair(top, 4.3, 5.35 - 0.3 * low, d * 1.05, a7, 'tube', t)
            draw_pair(top, 4.3, 1.95, d * 1.05, a7 * low, 'light', t)
            txt(top, 4.3, 6.75, 'Yang–Mills', a7, size=28, color=YELLOW, ha='center')
            txt(top, 4.3, 3.75, 'light', a7 * low, size=28, color='#e8e4c8', ha='center')
            txt(top, 0.6, 8.3, 'field lines: schematic', a7 * B.q(7, 1.0, 1.0), size=20, color=GREY)
        if B.on(8):
            a8 = 1 - B.q(9, 0.0, 0.9)
            new, fade_, open_ = cue(B, 8, 'The new proof') - 0.2, cue(B, 8, 'whose strength') - 0.1, cue(B, 8, 'In the limit') - 0.1
            crs, tube_, mass_ = cue(B, 8, 'on a coarse') - 0.3, cue(B, 8, 'the pull') - 0.1, cue(B, 8, "and that the field's") - 0.1
            q = at(t, new, 0.7) * a8
            if q > 0:                                              # what is proved: a grid that can be cut finer without end
                n = max(0.0, (t - new - 0.5) / 0.8)
                for k in range(0, 7):
                    f = ease(n - k) if k else 1.0
                    if f <= 0:
                        continue
                    m = 2 ** (k + 1)
                    for i in range(m + 1):
                        if k and i % 2 == 0:
                            continue
                        v = 2.5 * i / m
                        top.plot([1.0 + v] * 2, [1.15, 1.15 + 2.5 * f], color=GREEN, lw=max(0.5, 2.6 - 0.5 * k), alpha=0.85 * q, zorder=3)
                        top.plot([1.0, 1.0 + 2.5 * f], [1.15 + v] * 2, color=GREEN, lw=max(0.5, 2.6 - 0.5 * k), alpha=0.85 * q, zorder=3)
            txt(top, 3.95, 3.05, 'a limit exists', at(t, cue(B, 8, 'a limit') - 0.1) * a8, size=30, color=GREEN)
            txt(top, 3.95, 2.20, 'its strength fades', at(t, fade_) * a8, size=26, color=GREEN)
            txt(top, 3.95, 1.70, 'up close', at(t, fade_) * a8, size=26, color=GREEN)
            q = at(t, crs, 0.6) * a8                               # the pull on a coarse grid, where it is proved; then the grid is cut finer and it is not
            op = at(t, open_, 0.5)
            if q > 0:
                n = max(0.0, (t - open_ - 0.1) / 0.45)
                gx, gy, gw, gh = 0.80, 4.70, 7.0, 1.40
                for k in range(0, 5):
                    f = ease(n - k + 1) if k else 1.0
                    if f <= 0:
                        continue
                    c, s = mix(GREEN, RED, op), 0.70 / 2 ** k
                    for i in range(int(round(gw / s)) + 1):
                        if not k or i % 2:
                            top.plot([gx + i * s] * 2, [gy, gy + gh * f], color=c, lw=max(0.5, 2.0 - 0.45 * k), alpha=0.62 * q * (1 - 0.45 * op), zorder=1)
                    for i in range(int(round(gh / s)) + 1):
                        if not k or i % 2:
                            top.plot([gx, gx + gw * f], [gy + i * s] * 2, color=c, lw=max(0.5, 2.0 - 0.45 * k), alpha=0.62 * q * (1 - 0.45 * op), zorder=1)
                hit = math.exp(-((t - tube_ - 0.4) / 0.4) ** 2) + math.exp(-((t - mass_ - 0.7) / 0.4) ** 2)
                top.add_patch(mp.Rectangle((gx, gy), gw, gh, fill=False, ec=mix(GREEN, RED, op), lw=3 + 3 * hit, ls='-' if op < 0.5 else (0, (5, 4)),
                                           alpha=q * (1 if op < 0.5 else 0.75 + 0.25 * math.sin(5 * t)), zorder=6))
            txt(top, 4.3, 4.24, 'on a coarse grid: proved', at(t, tube_ + 0.2) * (1 - at(t, open_ - 0.3, 0.3)) * a8, size=28, color=GREEN, ha='center')
            txt(top, 4.3, 4.24, 'pull and mass, in the limit: open', op * a8, size=28, color=RED, ha='center')
    if B.on(9):
        whirl(top, t, B)


def histogram(ax, lev, cross, a, B):
    """How the twists of the squares are spread, from the 32 sweeps, for the grid on screen."""
    D = data()

    def h(k):
        c, e = np.histogram(D[f'th{LEVELS[k]}'], bins=24, range=(0, math.pi))
        return c / c.max()
    H = h(lev) if cross >= 1 or lev == 0 else h(lev - 1) + (h(lev) - h(lev - 1)) * cross
    x0, y0, w, hh = 9.9, 2.5, 5.2, 3.2
    for k, v in enumerate(H):
        ax.add_patch(mp.Rectangle((x0 + k * w / 24, y0), w / 24 * 0.88, hh * v, fc=RAMP((k + 0.5) / 24), alpha=a, zorder=2))
    ax.plot([x0, x0 + w], [y0 - 0.03] * 2, color=GREY, lw=1.6, alpha=a)
    for f in (0.12, 0.5, 0.88):
        pie(ax, x0 + f * w, y0 - 0.72, 0.44, 0.0, f * math.pi, WHITE, a, fill=0.35, lw=2.2, tip=False)
    txt(ax, x0, y0 - 1.45, 'calm', a, size=26, color=GREY)
    txt(ax, x0 + w, y0 - 1.45, 'wild', a, size=26, color=GREY, ha='right')
    txt(ax, x0 + w / 2, y0 + hh + 1.25, 'twist of each square', a, size=28, color=WHITE, ha='center')
    txt(ax, x0 + w / 2, y0 + hh + 0.68, 'simulated, one slice of a 4D grid', a, size=22, color=GREY, ha='center')


def whirl(ax, t, B):
    """A square loop of arrows rounds off into a whirlpool."""
    a = B.q(9, 0.2, 0.8)
    m = at(t, cue(B, 9, 'is also') - 0.3, 2.0)
    u = np.linspace(0, 1, 401)
    s = 4 * u
    k = np.minimum(3, s.astype(int))
    f = s - k
    C = np.array([(-1, -1), (1, -1), (1, 1), (-1, 1.0)])
    sq = C[k] + (np.roll(C, -1, 0)[k] - C[k]) * f[:, None]
    ang = 2 * math.pi * u - 0.75 * math.pi
    ci = math.sqrt(2) * 0.95 * np.column_stack([np.cos(ang), np.sin(ang)])
    P = sq + (ci - sq) * m
    for r, w in ((2.4, 1.0), (1.75, m), (1.2, m), (0.75, m), (0.4, m)):
        if w <= 0:
            continue
        col = GOLD if r == 2.4 else BLUE
        glow(ax, 8 + r * P[:, 0], 4.4 + r * P[:, 1], col, a * (0.85 if r == 2.4 else 0.55 * w), lw=3.4 if r == 2.4 else 2.0, r=2)
        for j in range(4):
            q = (0.25 * j + 0.16 * (B.u(9)) * (2.4 / r) ** (1.0 * m) / 1.5) % 1.0
            i = int(q * 400)
            p, v = P[i], P[(i + 6) % 400] - P[i]
            v = v / np.linalg.norm(v) * 0.12
            arrow(ax, 8 + r * p[0] - v[0], 4.4 + r * p[1] - v[1], 8 + r * p[0] + v[0], 4.4 + r * p[1] + v[1], a * (1.0 if r == 2.4 else w), col,
                  lw=3, head=24 if r == 2.4 else 16)
