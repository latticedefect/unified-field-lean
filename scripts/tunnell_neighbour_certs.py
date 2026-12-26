#!/usr/bin/env python3
"""Certificates for the p-neighbours of Tunnell's genus (x^2+2y^2+8z^2; x^2+2y^2+32z^2, 2u^2+(2v-w)^2+8w^2).

For each odd prime p given, finds for every line of each conic mod p an integer isometry onto the neighbour's class,
checks it, and prints the Lean section of Vendor/Whole/Dec25/TwoClassGenus/TunnellPrimes.lean for that prime
(certificates, TunnellNeighbours p S, the eigenvalue, GenusHeckeEigen at p).  Usage: python3 scripts/tunnell_neighbour_certs.py 5 7 13
Add the prime's word to WORD for a new prime.
"""
import itertools, sys
def Qd(c,x): return c[0]*x[0]**2+c[1]*x[1]**2+c[2]*x[2]**2
def Bd(c,x,y): return c[0]*x[0]*y[0]+c[1]*x[1]*y[1]+c[2]*x[2]*y[2]
def det3(a): return (a[0][0]*(a[1][1]*a[2][2]-a[1][2]*a[2][1])-a[0][1]*(a[1][0]*a[2][2]-a[1][2]*a[2][0])+a[0][2]*(a[1][0]*a[2][1]-a[1][1]*a[2][0]))
T={'L0':[[1,0,0],[0,2,0],[0,0,8]],'L':[[1,0,0],[0,2,0],[0,0,32]],"Lp":[[2,0,0],[0,4,-2],[0,-2,9]]}
def lines(c,p):
    out=[]
    for v in itertools.product(range(p),repeat=3):
        if v==(0,0,0) or Qd(c,v)%p: continue
        # normalize: first nonzero coordinate 1
        k=next(x for x in v if x); inv=pow(k,-1,p)
        w=tuple(x*inv%p for x in v)
        if w not in out: out.append(w)
    return out
def lift(c,p,v):
    # v' = v + p*e with Q(v') = 0 mod p^2
    for e in itertools.product(range(p),repeat=3):
        w=tuple(v[i]+p*e[i] for i in range(3))
        if Qd(c,w)%(p*p)==0: return w
def inW(c,p,vl,x):
    # x in Z v' + p K, K = {y : B(v',y)=0 mod p}
    r=[t%p for t in x]
    for t in range(p):
        if all((r[i]-t*vl[i])%p==0 for i in range(3)):
            y=[(x[i]-t*vl[i])//p for i in range(3)]
            return Bd(c,vl,y)%p==0
    return False
def classify(c,p,v,cands):
    vl=lift(c,p,v)
    R=int((p*p*40)**0.5)+2
    pts={}
    Rs=[int((p*p*40/c[i])**0.5)+1 for i in range(3)]
    for x in itertools.product(range(-Rs[0],Rs[0]+1),range(-Rs[1],Rs[1]+1),range(-Rs[2],Rs[2]+1)):
        q=Qd(c,x)
        if q<=p*p*40 and inW(c,p,vl,x): pts.setdefault(q,[]).append(x)
    for tn in cands:
        G=T[tn]
        A=pts.get(p*p*G[0][0],[]); B=pts.get(p*p*G[1][1],[]); C=pts.get(p*p*G[2][2],[])
        for m1 in A:
            for m2 in B:
                if Bd(c,m1,m2)!=p*p*G[0][1]: continue
                for m3 in C:
                    if Bd(c,m1,m3)!=p*p*G[0][2] or Bd(c,m2,m3)!=p*p*G[1][2]: continue
                    M=[[m1[i],m2[i],m3[i]] for i in range(3)]
                    if abs(det3(M))==p**3: return tn,vl,M
    return None,vl,None
def ap(p): return p+1-(1+sum(1 for x in range(p) for y in range(p) if (y*y-x**3+x)%p==0))

P=[int(a) for a in sys.argv[1:]]
WORD={5:'five',7:'seven',11:'eleven',13:'thirteen',17:'seventeen'}
def adj(M):
    A=[[0]*3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            m=[[M[r][s] for s in range(3) if s!=i] for r in range(3) if r!=j]
            A[i][j]=(-1)**(i+j)*(m[0][0]*m[1][1]-m[0][1]*m[1][0])
    return A
def mv(M,x): return [sum(M[i][j]*x[j] for j in range(3)) for i in range(3)]
def mat(M): return '!![' + '; '.join(', '.join(str(e) for e in r) for r in M) + ']'
def tri(x): return '((%d : ℤ), (%d : ℤ), (%d : ℤ))'%tuple(x)
QT={'L0':('repCount 2 8','fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((8 : ℕ) : ℤ) * w.2.2 ^ 2','fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h'),
    'L':('repCount 2 32','fun w : ℤ × ℤ × ℤ => w.1 ^ 2 + ((2 : ℕ) : ℤ) * w.2.1 ^ 2 + ((32 : ℕ) : ℤ) * w.2.2 ^ 2','fun w m h => mem_tripleBox_of (by norm_num) (by norm_num) h'),
    'Lp':("repCount' 2",'fun w : ℤ × ℤ × ℤ => ((2 : ℕ) : ℤ) * w.1 ^ 2 + (2 * w.2.1 - w.2.2) ^ 2 + 8 * w.2.2 ^ 2',"fun w m h => mem_tripleBox_of' (by norm_num) h")}
def npts(p): return 1+sum(1 for x in range(p) for y in range(p) if (y*y-x**3+x)%p==0)
for p in P:
    W=WORD[p]
    def zv(v): return '((%d : ZMod %d), (%d : ZMod %d), (%d : ZMod %d))'%(v[0],p,v[1],p,v[2],p)
    def nm(tag,v): return 'cnt%d_%s_%d_%d_%d'%(p,tag,*v)
    certs=[]; cls={}
    for c,cands,tag in [((1,2,8),['L0'],'L0'),((1,2,32),['L','Lp'],'L')]:
        for v in lines(c,p):
            tn,u,M=classify(c,p,v,cands); assert tn is not None
            cls[(tag,v)]=tn
            G=T[tn]; cols=[[M[i][k] for i in range(3)] for k in range(3)]
            Tv=[];Yc=[];beta=[]
            for m in cols:
                r=[x%p for x in m]
                ts=[t for t in range(p) if all((r[i]-t*v[i])%p==0 for i in range(3))]; assert len(ts)==1; t=ts[0]
                y=[(m[i]-t*u[i]) for i in range(3)]; assert all(e%p==0 for e in y); y=[e//p for e in y]
                bb=Bd(c,u,y); assert bb%p==0
                Tv.append(t); Yc.append(y); beta.append(bb//p)
            Y=[[Yc[k][i] for k in range(3)] for i in range(3)]
            d=det3(M); A=adj(M)
            N=[[p*p*A[i][j] for j in range(3)] for i in range(3)]; assert all(e%d==0 for r in N for e in r); N=[[e//d for e in r] for r in N]
            Nu=mv(N,u); assert all(e%(p*p)==0 for e in Nu); gam=[e//(p*p) for e in Nu]
            f=[c[i]*u[i] for i in range(3)]; j=next(j for j in range(3) if f[j]%p); inv=pow(f[j]%p,-1,p)
            C=[(N[i][j]*inv)%p for i in range(3)]
            Dm=[[N[i][k]-C[i]*f[k] for k in range(3)] for i in range(3)]; assert all(e%p==0 for r in Dm for e in r); Dm=[[e//p for e in r] for r in Dm]
            for i in range(3):
                for k in range(3): assert Bd(c,cols[i],cols[k])==p*p*G[i][k]
            rc,qt,hb=QT[tn]
            certs.append(f'''theorem {nm(tag,v)} (n : ℕ) : nbrCount {p} 1 2 {c[2]} {zv(v)} n = {rc} n := by
  rw [nbrCount_eq_card (by norm_num) (by norm_num) (by norm_num)]
  exact count_of_certP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) ({qt}) ({hb})
    {tri(u)} (by decide) (by decide) {mat(M)} {mat(N)} {mat(Y)} {mat(Dm)} {tri(Tv)} {tri(C)} {tri(beta)} {tri(gam)}
    (fun w => by simp only [Qf, lin]; simp; ring) (fun w => by ext <;> simp [lin, smulp] <;> ring)
    (fun x => by ext <;> simp [lin, smulp] <;> ring) (fun w => by ext <;> simp [lin, comb] <;> ring)
    (fun w => by simp only [Bint, lin]; simp; ring) (by decide) (fun y => by ext <;> simp [lin, Bint] <;> ring) n
''')
    L0=[v for (t,v) in cls if t=='L0']; LL=[v for (t,v) in cls if t=='L']
    SL=[v for v in LL if cls[('L',v)]=='L']; SP=[v for v in LL if cls[('L',v)]=='Lp']
    def fs(vs): return '{' + ', '.join(zv(v) for v in vs) + '}'
    nS=len(SL)*(p-1); nSP=len(SP)*(p-1); iso=p*p-1
    ev=len(SL)-len(SP); ap=p+1-npts(p); assert ev==ap, (p,ev,ap)
    if p%4==3:
        trace_block=f'''  haveI : Fact (ringChar (ZMod {p}) ≠ 2) := ⟨by rw [ZMod.ringChar_zmod_n]; norm_num⟩
  have ht := RH.GaussianFrobenius.trace_eq_zero_of_mod_four (F := ZMod {p}) (by rw [ZMod.card])
  have hc : curveMod {p} 1 = shortCurve (-1 : ZMod {p}) 0 := by simp [curveMod]
  have he : ((({p} : ℤ) + 1 - Nat.card (curveMod {p} 1).toAffine.Point) = {ev}) := by
    rw [hc]; unfold trace at ht; rw [ZMod.card] at ht; push_cast at ht; linarith'''
        trace_doc=f'`{p} ≡ 3 mod 4`, so the trace of `y² = x³ − x` is `0` (`trace_eq_zero_of_mod_four`)'
    else:
        AB=[(a,b) for a in range(-p,p+1) for b in range(0,p+1) if a*a+b*b==p and a%2 and (p+1-2*a)%8==0]
        a,b=AB[0]; assert 2*a==ev
        trace_block=f'''  have ht := RH.GaussianFrobenius.trace_zmod (p := {p}) (A := {a}) (B := {b}) (by norm_num) (by norm_num) (by decide) (by norm_num)
  have hc : curveMod {p} 1 = shortCurve (-1 : ZMod {p}) 0 := by simp [curveMod]
  have he : ((({p} : ℤ) + 1 - Nat.card (curveMod {p} 1).toAffine.Point) = {ev}) := by
    rw [hc]; unfold trace at ht; rw [ZMod.card] at ht; push_cast at ht; linarith'''
        trace_doc=f'the trace of `y² = x³ − x` is `2A` for `{p} = ({a})² + {b}²`, the sign fixed by `8 ∣ #E` (`trace_zmod`)'
    def rf(k): return ' | '.join(['rfl']*k)
    sec=f'''
/-! ## The prime `{p}` -/

section P{p}

instance fact_{W} : Fact (Nat.Prime {p}) := ⟨by norm_num⟩

/-! ### The {len(certs)} certificates, one per line of each conic (found by search, each checked here) -/

{''.join(c+chr(10) for c in certs)}
/-! ### The neighbour classes at `{p}` -/

/-- The {p+1} lines of the conic of `Λ₀` mod `{p}`, by normalized representatives. -/
def R0_{p} : Finset (ZMod {p} × ZMod {p} × ZMod {p}) := {fs(L0)}

/-- The {len(SL)} lines of the conic of `Λ` mod `{p}` whose neighbour is `Λ`. -/
def RS_{p} : Finset (ZMod {p} × ZMod {p} × ZMod {p}) := {fs(SL)}

/-- The {len(SP)} lines of the conic of `Λ` mod `{p}` whose neighbour is `Λ'`. -/
def RP_{p} : Finset (ZMod {p} × ZMod {p} × ZMod {p}) := {fs(SP)}

/-- The vectors on the lines `RS_{p}`. -/
def S{p} : Finset (ZMod {p} × ZMod {p} × ZMod {p}) := RS_{p}.biUnion lineOf

theorem iso8_{W} (v : ZMod {p} × ZMod {p} × ZMod {p}) (hv : v ∈ isoStar {p} 1 2 8) : ∃ t : ZMod {p}, t ≠ 0 ∧ ∃ r ∈ R0_{p}, v = t • r :=
  iso_rep R0_{p} (by decide) (by unfold R0_{p}; decide +kernel) (by unfold R0_{p}; decide +kernel) v ((iso_mem_iffP v).1 hv)

theorem iso32_{W} (v : ZMod {p} × ZMod {p} × ZMod {p}) (hv : v ∈ isoStar {p} 1 2 32) :
    ∃ t : ZMod {p}, t ≠ 0 ∧ ∃ r ∈ RS_{p} ∪ RP_{p}, v = t • r :=
  iso_rep (RS_{p} ∪ RP_{p}) (by decide) (by unfold RS_{p} RP_{p}; decide +kernel) (by unfold RS_{p} RP_{p}; decide +kernel) v
    ((iso_mem_iffP v).1 hv)

theorem RS{p}_ok : ∀ r ∈ RS_{p}, (r ≠ 0 ∧ qbar {p} 1 2 32 r = 0) ∧ Normed r := by
  intro r hr
  simp only [RS_{p}, mem_insert, mem_singleton] at hr
  rcases hr with {rf(len(SL))} <;> exact ⟨⟨by decide, by decide⟩, by unfold Normed; decide⟩

theorem RS{p}_iso : ∀ r ∈ RS_{p}, r ≠ 0 ∧ qbar {p} 1 2 32 r = 0 := fun r hr => (RS{p}_ok r hr).1

/-- **The neighbour classes of Tunnell's genus at `{p}`**, with nothing assumed: every neighbour of `Λ₀` is `Λ₀`; of the {p+1}
lines of `Λ`, {len(SL)} give `Λ` and {len(SP)} give `Λ'`. -/
theorem tunnellNeighbours_{W} : TunnellNeighbours {p} S{p} := by
  refine ⟨fun v hv n _ => ?_, fun v hv => ?_, fun v hv n _ => ?_, fun v hv n _ => ?_⟩
  · obtain ⟨t, ht, r, hr, rfl⟩ := iso8_{W} v hv
    rw [nbrCount_smul ht]
    simp only [R0_{p}, mem_insert, mem_singleton] at hr
    rcases hr with {rf(len(L0))}
{chr(10).join(f'    · exact {nm("L0",v)} n' for v in L0)}
  · simp only [S{p}, lineOf, mem_biUnion, mem_image, mem_erase] at hv
    obtain ⟨r, hr, t, ⟨ht, -⟩, rfl⟩ := hv
    exact (iso_mem_iffP _).2 (smul_iso ht (RS{p}_iso r hr))
  · simp only [S{p}, lineOf, mem_biUnion, mem_image, mem_erase] at hv
    obtain ⟨r, hr, t, ⟨ht, -⟩, rfl⟩ := hv
    rw [nbrCount_smul ht]
    simp only [RS_{p}, mem_insert, mem_singleton] at hr
    rcases hr with {rf(len(SL))}
{chr(10).join(f'    · exact {nm("L",v)} n' for v in SL)}
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hv
    obtain ⟨t, ht, r, hr, rfl⟩ := iso32_{W} v h1
    rcases mem_union.1 hr with hr | hr
    · exact absurd (mem_biUnion.2 ⟨r, hr, mem_lineOf ht⟩) h2
    · rw [nbrCount_smul ht]
      simp only [RP_{p}, mem_insert, mem_singleton] at hr
      rcases hr with {rf(len(SP))}
{chr(10).join(f'      · exact {nm("L",v)} n' for v in SP)}

theorem card_S{p} : S{p}.card = {nS} := by
  rw [S{p}, card_lines RS_{p} (fun r hr => (RS{p}_iso r hr).1) (disj_of_normed RS_{p} (fun r hr => (RS{p}_ok r hr).2))]
  rfl

theorem card_iso_sdiff{p} : (isoStar {p} 1 2 32 \\ S{p}).card = {nSP} := by
  have h1 := card_sdiff_add_card_eq_card tunnellNeighbours_{W}.2.1
  have h2 := card_isoStar (p := {p}) (a := 1) (b := 2) (c := 32) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  rw [card_S{p}] at h1
  have h1' : (((isoStar {p} 1 2 32 \\ S{p}).card : ℕ) : ℤ) + {nS} = ((isoStar {p} 1 2 32).card : ℤ) := by exact_mod_cast h1
  have h2' : ((isoStar {p} 1 2 32).card : ℤ) = {iso} := by rw [h2]; norm_num
  omega

/-- **`T({p*p})` has eigenvalue `{ev}` on Tunnell's class difference**, with nothing assumed:
`({nS} − {nSP})/({p} − 1) = {ev}`. -/
theorem tunnell_eigen_{W} {{n : ℕ}} (hn : n % 2 = 1) :
    (((repCount 2 32 ({p} ^ 2 * n) : ℤ) - repCount' 2 ({p} ^ 2 * n)) +
        quadraticChar (ZMod {p}) (-(n : ZMod {p})) * ((repCount 2 32 n : ℤ) - repCount' 2 n) +
        if {p} ^ 2 ∣ n then ({p} : ℤ) * ((repCount 2 32 (n / {p} ^ 2) : ℤ) - repCount' 2 (n / {p} ^ 2)) else 0) =
      ({ev} : ℤ) * ((repCount 2 32 n : ℤ) - repCount' 2 n) := by
  have h := tunnell_difference_at (p := {p}) (by norm_num) tunnellNeighbours_{W} hn
  rw [card_S{p}, card_iso_sdiff{p}] at h
  push_cast at h ⊢
  linarith

/-- **`GenusHeckeEigen` at `p = {p}`**: the eigenvalue read off the neighbours is `{p} + 1 − #E(𝔽_{p})`; {trace_doc}. -/
theorem genusHeckeEigen_{W} : ∀ n : ℕ, n % 2 = 1 →
    let C : ℕ → ℤ := fun k => (repCount 2 32 k : ℤ) - repCount' 2 k
    C ({p} ^ 2 * n) + jacobiSym (-(n : ℤ)) {p} * C n + (if {p} ^ 2 ∣ n then ({p} : ℤ) * C (n / {p} ^ 2) else 0) =
      (({p} : ℤ) + 1 - Nat.card (curveMod {p} 1).toAffine.Point) * C n := by
  intro n hn
  simp only
{trace_block}
  have hj : jacobiSym (-(n : ℤ)) {p} = quadraticChar (ZMod {p}) (-(n : ZMod {p})) := by
    rw [← jacobiSym.legendreSym.to_jacobiSym]; unfold legendreSym; push_cast; rfl
  rw [he, hj]
  exact tunnell_eigen_{W} hn

end P{p}
'''
    print(sec)
    print(f'-- p={p}: S lines {SL}, Lp lines {SP}, eigen {ev}, a_p {ap}', file=sys.stderr)
