# apply the same edits to the working file and to HEAD's version; the latter goes to the index alone, so other sessions' lines stay out
import subprocess
def sh(*a,inp=None): return subprocess.run(a,input=inp,capture_output=True,check=True).stdout
def rep(s,pairs):
    for a,b in pairs:
        assert s.count(a)==1,(a[:90],s.count(a)); s=s.replace(a,b)
    return s
def after(s,key,new):
    L=s.split('\n'); i=[k for k,l in enumerate(L) if l.endswith(key)]; assert len(i)==1,(key,i)
    L[i[0]+1:i[0]+1]=new; return '\n'.join(L)
D='Vendor/Whole/Dec23/RotorLeeYang/'; F='intake/raw/plans_2026-12-23/rotor_lee_yang/'
def state(s): return rep(s,[
 ('SU2Haar, SU2Rotor}`, `RH.RotorLeeYang`, 368 theorems, standard axioms,','SU2Haar, SU2Rotor, SU2Wilson}`, `RH.RotorLeeYang`, 388 theorems, standard axioms, quick test in `scratch/`,'),
 ('"Prove RotorDecay", "Build the SU(2) join"). `leeYangRotors`','"Prove RotorDecay", "Build the SU(2) join", "Build step 1"). `leeYangRotors`'),
 ('The spatial plaquettes couple four links and are not covered; without them the links are independent chains in time. No door (joins).',
  'With the links of one direction free and the other three set to one, the whole 4D action `StatementsV3.wilsonAction 2 L β`, spatial plaquettes included, is such a ferromagnet, in three dimensions (`wilson_oneDir`): so Lee–Yang for every `β ≥ 0` and `L` (`wilson_dir_leeYang`), and decay in the torus distance at one rate for all `L` in a nonzero field (`wilson_dir_decay`); links with different coordinate in the free direction are uncorrelated (`wilson_dir_layers`). A plaquette in two free directions has four free links and is not covered. In this field (`Re tr U`) the theorem stops at `SU(2)`: one `SU(3)` spin has zeros off the axis, the first at `1.106 + 2.502i` (quick test; the reason is its third cumulant `1/4 ≠ 0`, NOTES). No door (joins).')])
def backlog(s): return after(s,'\t'+D+'SU2Rotor.lean',['UNFILED(no door: the 4D Wilson action StatementsV3.wilsonAction 2 L beta with the links of one direction free and the others equal to one is a ferromagnet of SU(2) spins (wilson_oneDir; Tom: "Build step 1"); Lee-Yang for every beta >= 0 and L (wilson_dir_leeYang), decay in the torus distance at one rate for all L in a nonzero field (wilson_dir_decay), independent layers (wilson_dir_layers); two free directions give four-link plaquettes and are not covered; joins, not a route)\t20\t0\t'+D+'SU2Wilson.lean'])
def mods(s): return after(s,'\t'+D+'SU2Rotor.lean\t\t.\t\t\t',['Vendor.Whole.Dec23.RotorLeeYang.SU2Wilson\t'+D+'SU2Wilson.lean\t\t.\t\t\t'])
def vend(s): return after(s,'import Vendor.Whole.Dec23.RotorLeeYang.SU2Rotor',['import Vendor.Whole.Dec23.RotorLeeYang.SU2Wilson'])
def notes(s): return rep(s,[
 ('"Prove RotorDecay", "Build the SU(2) join".\n','"Prove RotorDecay", "Build the SU(2) join", "Build step 1" (the 4D action with one direction of links free).\n'),
 ('axioms of its 368 theorems into `axioms.out`: all\n`[propext, Classical.choice, Quot.sound]`.','axioms of its 388 theorems into `axioms.out`: all\n`[propext, Classical.choice, Quot.sound]` or fewer.'),
 ('''The field on the links is not gauge invariant, and the decay needs it to be nonzero.
''','''The field on the links is not gauge invariant, and the decay needs it to be nonzero.

### The whole 4D action with one direction of links free (`SU2Wilson`)

On the torus `(ℤ/L)⁴` set the links of three directions equal to one and leave the links `V x` of the direction `ρ` free. No plaquette of
`StatementsV3.wilsonAction 2 L β` is dropped: one in the plane of `ρ` and `ν` is `V x · V(x + e_ν)⁻¹`, one in two other directions is `1`.

| Theorem | Statement |
|---|---|
| **`wilson_oneDir`** | `−wilsonAction 2 L β` of that configuration is the pair energy of `SU(2)` spins on the sites, coupled between neighbours in the three directions other than `ρ`, up to a constant; every `L`, `L = 1, 2` included |
| **`wilson_dir_leeYang`** | for every `β ≥ 0`, `L`, `ρ`: every zero in a field `z c_x · ½ Re tr (V x E⁻¹)`, `c ≥ 0`, has `Re z = 0` |
| **`wilson_dir_decay`** | in the uniform field `z`, in a compact set of `Re z > 0`, the truncated correlations are at most `A₀ e^{−μ d}`, `d` the distance on the torus in the three directions, with `A₀, μ` that do not depend on `L` |
| `wilson_dir_layers` | links with different `ρ`-coordinates are uncorrelated: the model is `L` copies of a three-dimensional one |

What it does not say. Three directions are held at one, not integrated: it is a statement on part of the configurations. The decay needs a
nonzero field; without it this three-dimensional rotor model is expected to order at large `β`, so its decay is not the gap of the gauge
theory. With two directions free the plaquettes in their plane have four free links, and there the method fails ("Its method on a plaquette" below).

### Why not `SU(3)` in the same field

Quick test, `scratch/su_n_one_site.py`, output `su_n_one_site.out`: the one-spin integral `F(z) = ∫ exp(z Re tr U) dU`, by Toeplitz
determinants of Bessel functions. For `SU(2)` the zeros are imaginary, `1.916i, 3.508i, …`. For `SU(3)` the first is `1.106 + 2.502i`, for
`SU(4)` `±2.158 + 2.925i`, for `SU(5)` `−1.025 + 3.980i`, for `U(2)` `±1.280 + 2.980i`: off the axis, with no coupling at all. The reason,
not in Lean: `F` is entire of order one, real on the real line, with `F(0) = 1`; were all its zeros imaginary it would be
`e^{az} ∏ (1 + z²/t_j²)`, so the third cumulant of `Re tr U` would be zero and the fourth negative. For `SU(3)` the third is `1/4`; for
`SU(4)` the fourth is `1/8`; for `SU(5)` and `U(2)` it is `0`. So the one-plaquette integral of `SU(3)` has zeros in complex coupling off the
imaginary axis too. What passes to `SU(N)` is the field on one matrix element: a column of `U ∈ SU(N)` is uniform on the sphere of `ℝ^{2N}`,
a rotor with `D = 2N`.
'''),
 ('| `SU2Rotor` | the two theorems for `SU(2)` spins, on the classes of a genus, on one plaquette and on the time plaquettes |\n',
  '| `SU2Rotor` | the two theorems for `SU(2)` spins, on the classes of a genus, on one plaquette and on the time plaquettes |\n| `SU2Wilson` | the two theorems for the whole 4D action with one direction of links free |\n')])
for p,f in [('dag/STATE.md',state),('dag/backlog.tsv',backlog),('scripts/intake_modules.tsv',mods),('Vendor.lean',vend),(F+'NOTES.md',notes)]:
    w=f(open(p).read()); h=f(sh('git','show','HEAD:'+p).decode())
    open(p,'w').write(w)
    b=sh('git','hash-object','-w','--stdin',inp=h.encode()).decode().strip()
    sh('git','update-index','--cacheinfo',f'100644,{b},{p}')
