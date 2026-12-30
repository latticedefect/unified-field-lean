import Vendor.Whole.Dec29.HeckeUnfolded.Operator

/-!
# The Hecke operators commute with the evolution of the unfolded lattice

* `FSys` level: `IsSol.map`, **`V_commutes`**: for a form that depends on the time (`FormFlow/Basic.lean`), a bounded operator `T` on the states that lifts
  to a symmetric bounded operator `S` of the form domain commuting with the coupling commutes with the evolution. `S` carries solutions in the energy class
  to solutions, and they are unique (`FormFlow/Unique.lean`).
* `coupB_heckeQ`: the lift of `T_p` commutes with the coupling `∑_i d(z_i, z_{i+1})²` as an operator of the form domain.
* **`exists_hecke_flow`**: the unfolded lattice has a unitary evolution (`IsUnfoldedFlow`) with which every `T_p` commutes at all times, for couplings and
  rates that depend on the time. **`exists_hecke_gowdyFlow`**: in particular for the quantised Gowdy wave map with any renormalisation `Z > 0`.
* `hecke_conserved`: so `⟪T_p⟫` is a constant of the motion of that evolution, in every state.
* `hecke_cover_flow`: that evolution read `log d` later is one of the theory `(d L, d ħ)` of the `d`-fold cover, for every degree `d`, so every `T_q` commutes with
  the evolution on every cover. Degree and prime are not tied to each other in this statement.
* **`heckeDiag_covers`**, **`heckeDiag_sampled`**: what ties them. `T_p G` at the shapes of a Gowdy space-time at the lattice points at the time `τ + log p` is the
  sum of `G` over the shapes of its `p + 1` covers of degree `p` at the lattice points of the circle `p L` at the time `τ`, at any number of points at once.
* **`heckeU_one`**: for one point it is the tree's `T_p` on the states of the table; `heckeU_wave`: with the eigenvalue `λ_p` on a Hecke wave.
  **`heckeU_not_scalar`**: it is not a multiple of the identity, for any number of points.

`HoleCover.lean` names as missing an operator between the lattice theories of `RH.GravityLaw.Root` (the table lattice) that acts on the wave of each point as the
sum over the covers. This is its analogue on the unfolded lattice, with the same cover at every point; it is not that operator.

What is not here: that every family with `IsUnfoldedFlow` commutes with `T_p` (the tree has uniqueness in the energy class, not among all unitary families;
the evolution here is the one the tree constructs, `FormFlow/Flow.lean`); that `T_p` and `T_q` commute with each other on several points; a joint spectral
decomposition of `hamU` and the `T_p`; the limit `n → ∞`.

On the proof path: the diagonal Hecke operators are symmetries of the interacting lattice at every coupling when only the whole configuration is folded.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- As in `UnfoldedLattice.lean`.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.HeckeUnfolded

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root
  RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate

/-! ## 1. Symmetries of a form that depends on the time -/

section form

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {Y : FSys Q H}

/-- A symmetry of the form carries solutions in the energy class to solutions. -/
theorem IsSol.map {q : ℝ → Q} (hq : Y.IsSol q) {S : Q →L[ℂ] Q} {T : H →L[ℂ] H} (hS : ∀ u, Y.j.emb (S u) = T (Y.j.emb u))
    (symS : ∀ u v, ⟪S u, v⟫_ℂ = ⟪u, S v⟫_ℂ) (symT : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) (hB : ∀ u, Y.B (S u) = S (Y.B u)) :
    Y.IsSol fun t => S (q t) where
  bdd R := by
    obtain ⟨C, hC⟩ := hq.bdd R
    exact ⟨‖S‖ * C, fun t ht => (S.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC t ht) (norm_nonneg _))⟩
  cont := by simp only [hS]; exact T.continuous.comp hq.cont
  weak φ t := by
    have h1 : ∀ τ, ⟪Y.j.emb φ, Y.j.emb (S (q τ))⟫_ℂ = ⟪Y.j.emb (S φ), Y.j.emb (q τ)⟫_ℂ := fun τ => by rw [hS, hS, symT]
    have h2 : ⟪φ, Y.M t (S (q t))⟫_ℂ = ⟪S φ, Y.M t (q t)⟫_ℂ := by
      rw [symS, FSys.M_apply, FSys.M_apply, map_add, map_smul, hB]
    simp only [h1, h2]
    exact hq.weak (S φ) t

/-- **A symmetry of the form commutes with the evolution.** -/
theorem V_commutes (hU : Y.Unique) (hE : Y.Exists) {S : Q →L[ℂ] Q} {T : H →L[ℂ] H} (hS : ∀ u, Y.j.emb (S u) = T (Y.j.emb u))
    (symS : ∀ u v, ⟪S u, v⟫_ℂ = ⟪u, S v⟫_ℂ) (symT : ∀ x y, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ) (hB : ∀ u, Y.B (S u) = S (Y.B u)) (t s : ℝ) (x : H) :
    T (Join.V hU hE t s x) = Join.V hU hE t s (T x) := by
  have h1 : T (Join.U hU hE t s x) = Join.U hU hE t s (T x) := by
    refine Join.ext_emb (Y := Y) (T.continuous.comp (Join.U hU hE t s).continuous) ((Join.U hU hE t s).continuous.comp T.continuous) (fun q => ?_) x
    have h2 := Join.sol_unique hU hE (IsSol.map (Join.sol_isSol hE s q) hS symS symT hB) s t
    simp only [Join.sol_start] at h2
    simp only [Function.comp_apply]
    rw [Join.U_emb, ← hS, ← hS, Join.U_emb, h2]
  rw [Join.V_apply, Join.V_apply, map_smul, h1]

end form

/-! ## 2. The coupling -/

variable (p : ℕ) [hp : Fact p.Prime] {N : ℕ}

/-- **The Hecke operator commutes with the coupling** as an operator of the form domain. -/
theorem coupB_heckeQ (u : QU N 1) : coupB N (heckeQ p N 1 u) = heckeQ p N 1 (coupB N u) := by
  refine (dense_toQU (N := N) 1).induction (P := fun u => coupB N (heckeQ p N 1 u) = heckeQ p N 1 (coupB N u)) ?_
    (isClosed_eq ((coupB N).continuous.comp (heckeQ p N 1).continuous) ((heckeQ p N 1).continuous.comp (coupB N).continuous)) u
  rintro _ ⟨F, rfl⟩
  refine ext_inner_left ℂ fun v => ?_
  rw [heckeQ_toQU, inner_coupB_toQU, ← heckeQ_symm p zero_le_one, inner_coupB_toQU, embU_heckeQ, heckeU_symm, map_sub, heckeU_hvU, heckeU_hvU]

/-! ## 3. The evolution -/

section flow

variable {L : ℝ} {g c : ℕ → ℝ → ℝ} {n : ℕ}

/-- The evolution that the tree constructs (`FormFlow/Flow.lean`) for the data of the unfolded lattice is an evolution of the lattice: the computation of
`RH.GravityLaw.UnfoldedFlow.flow_of_hasFlow`, for the evolution itself in the place of its existence. -/
theorem isUnfoldedFlow_V {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε') (hp : ∀ τ, 0 < eps g n τ)
    (hr : Continuous (rate L g c n)) :
    IsUnfoldedFlow L g c n (Join.V (unfoldedSys L g c n ε' hd hc hp hr).unique (unfoldedSys L g c n ε' hd hc hp hr).exists_sol) := by
  set Y := unfoldedSys L g c n ε' hd hc hp hr with hY
  refine ⟨fun τ => LinearIsometryEquiv.ext fun x => Join.V_self Y.unique Y.exists_sol τ x,
    fun ρ σ τ => LinearIsometryEquiv.ext fun x => Join.V_comp Y.unique Y.exists_sol τ σ ρ x, Join.V_continuous Y.unique Y.exists_sol, fun σ x F τ => ?_⟩
  obtain ⟨hdom, e⟩ := hamU_core (eps_nonneg g n τ) F
  refine ⟨hdom, ?_⟩
  have h5 := Join.V_weak Y.unique Y.exists_sol (φ := toQU 1 F) (g₀ := stU F + hvU 1 F) (g₁ := hvU 1 F - hvU 0 F)
    (fun v => inner_toQU zero_le_one v F) (fun v => inner_coupB_toQU v F) σ x τ
  have e2 : Y.gv (stU F) (stU F + hvU 1 F) (hvU 1 F - hvU 0 F) τ = hvU (eps g n τ) F - ((botU n (eps g n τ) : ℝ) : ℂ) • stU F := by
    rw [hvU_affine (eps g n τ) F]
    show stU F + hvU 1 F + ((eps g n τ - 1 : ℝ) : ℂ) • (hvU 1 F - hvU 0 F) - ((1 + botU n (eps g n τ) : ℝ) : ℂ) • stU F = _
    push_cast
    module
  have h6 : HasDerivAt (fun t => ⟪stU F, Join.V Y.unique Y.exists_sol t σ x⟫_ℂ) (-Complex.I * ((rate L g c n τ : ℝ) : ℂ) *
      ⟪Y.gv (stU F) (stU F + hvU 1 F) (hvU 1 F - hvU 0 F) τ, Join.V Y.unique Y.exists_sol τ σ x⟫_ℂ) τ := h5
  refine h6.congr_deriv ?_
  rw [e2, e, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
  ring

/-- **The unfolded lattice has a unitary evolution with which every Hecke operator commutes**, for couplings and rates that depend on the time: the evolution
of `exists_unfoldedFlow`. -/
theorem exists_hecke_flow (L : ℝ) (g c : ℕ → ℝ → ℝ) (n : ℕ) {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε')
    (hp : ∀ τ, 0 < eps g n τ) (hr : Continuous (rate L g c n)) : ∃ V, IsUnfoldedFlow L g c n V ∧
      ∀ (p : ℕ) [Fact p.Prime] (τ σ : ℝ) (x : HU n), heckeU p n (V τ σ x) = V τ σ (heckeU p n x) :=
  ⟨_, isUnfoldedFlow_V hd hc hp hr, fun p _ τ σ x => V_commutes (Y := unfoldedSys L g c n ε' hd hc hp hr) _ _ (S := heckeQ p n 1) (T := heckeU p n)
    (embU_heckeQ p 1) (heckeQ_symm p zero_le_one) (heckeU_symm p) (coupB_heckeQ p) τ σ x⟩

/-- **The quantised Gowdy wave map on the unfolded lattice has a unitary evolution with which every Hecke operator commutes**, on any number of points and
for every renormalisation `Z > 0`. -/
theorem exists_hecke_gowdyFlow {Z : ℝ → ℕ → ℝ} {ħ L : ℝ} (n : ℕ) (hn : 0 < ħ * Z ħ n) (hL : 0 < L) :
    ∃ V, IsUnfoldedFlow L (gRen Z ħ) (cCl ħ) n V ∧
      ∀ (p : ℕ) [Fact p.Prime] (τ σ : ℝ) (x : HU n), heckeU p n (V τ σ x) = V τ σ (heckeU p n x) := by
  have e : eps (gRen Z ħ) n = fun τ => Real.exp (-2 * τ) / (ħ * Z ħ n) ^ 2 := funext fun τ => gRen_eps n hn.le τ
  refine exists_hecke_flow L (gRen Z ħ) (cCl ħ) n (ε' := fun τ => -2 * Real.exp (-2 * τ) / (ħ * Z ħ n) ^ 2) (fun τ => ?_) (by fun_prop)
    (fun τ => ?_) ?_
  · rw [e]
    exact ((((hasDerivAt_id τ).const_mul (-2)).exp).div_const _).congr_deriv (by simp; ring)
  · rw [gRen_eps n hn.le τ]
    positivity
  · rw [funext (gRen_rate n hn hL)]
    exact continuous_const

/-- **The mean of a Hecke operator is a constant of the motion** in every state. -/
theorem hecke_conserved {V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n} (h : ∀ (τ σ : ℝ) (x : HU n), heckeU p n (V τ σ x) = V τ σ (heckeU p n x)) (τ σ : ℝ) (x : HU n) :
    ⟪V τ σ x, heckeU p n (V τ σ x)⟫_ℂ = ⟪x, heckeU p n x⟫_ℂ := by rw [h, LinearIsometryEquiv.inner_map_map]

/-- **The covers.** For the couplings of the Gowdy wave map there is an evolution `V` of the theory `(L, ħ)` that commutes with every `T_q`, and for every
degree `d` the same family read `log d` later is an evolution of the theory `(d L, d ħ)` of the `d`-fold cover (`unfolded_degree`): so every `T_q` commutes
with the evolution on every cover too. The degree and the prime are not tied to each other here; what ties `T_p` to the covers of degree `p` is
`heckeDiag_covers`. -/
theorem hecke_cover_flow {ħ L : ℝ} (n : ℕ) (hħ : 0 < ħ) (hL : 0 < L) : ∃ V : ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n, IsUnfoldedFlow L (gCl ħ) (cCl ħ) n V ∧
    (∀ d : ℕ, 0 < d → IsUnfoldedFlow (d * L) (gCl (d * ħ)) (cCl (d * ħ)) n fun τ σ => V (τ + Real.log d) (σ + Real.log d)) ∧
      ∀ (q : ℕ) [Fact q.Prime] (τ σ : ℝ) (x : HU n), heckeU q n (V τ σ x) = V τ σ (heckeU q n x) := by
  have e : gCl ħ = gRen (fun _ _ => 1) ħ := by
    funext m τ
    simp [gCl, gRen]
  obtain ⟨V, h1, h2⟩ := exists_hecke_gowdyFlow (Z := fun _ _ => 1) (ħ := ħ) n (by simpa using hħ) hL
  rw [← e] at h1
  exact ⟨V, h1, fun d hd => unfolded_degree hħ hL hd h1, h2⟩

end flow

/-! ## 4. `T_p` is the sum over the covers of degree `p` -/

open RH.GravityLaw.HoleLattice RH.GravityLaw.Gowdy in
/-- **`T_p` on the shapes of a space-time is the sum over its `p + 1` covers of degree `p`**, at any number of points at once: for any function `G` of the
configurations, any Gowdy fields `P`, `Q` and any points `r_i`, the sum of `G` over the shapes of the covers `(p, 0, 1)` and `(1, j, p)`, `j < p`, at the `r_i`
is `T_p G` at the shapes of the space-time at the points moved by `log p` in area time. For one point and a Hecke wave it is
`RH.GravityLaw.HoleLattice.cover_hecke`. -/
theorem heckeDiag_covers {M : ℕ} (G : (Fin M → ℍ) → ℂ) (P Q : Coord 2 → ℝ) (r : Fin M → Coord 2) :
    G (fun i => gowdyPt (degP P p 1) (degQ Q p 1 0) (r i)) + ∑ j ∈ Finset.range p, G (fun i => gowdyPt (degP P 1 p) (degQ Q 1 p (j : ℝ)) (r i)) =
      heckeDiag p G fun i => gowdyPt P Q (zoom (Real.log p) (r i)) := by
  rw [heckeDiag]
  congr 1
  · refine congrArg G (funext fun i => UpperHalfPlane.ext ?_)
    rw [gowdyPt_deg P Q hp.out.pos one_pos, RH.HeckeTau.coe_up]
    simp
  · refine Finset.sum_congr rfl fun j _ => congrArg G (funext fun i => UpperHalfPlane.ext ?_)
    rw [gowdyPt_deg P Q one_pos hp.out.pos, RH.HeckeTau.coe_down]
    simp

open RH.GravityLaw.HoleLattice RH.GravityLaw.Gowdy in
/-- **On the lattice points**: the `n + 1` equally spaced points of the circle `p L` of the cover at the time `τ` are, in the space-time, those of the circle
`L` at the time `τ + log p`. So `T_p G` at the sampled shapes of the space-time at `τ + log p` is the sum of `G` over the sampled shapes of its covers of
degree `p` at `τ`. -/
theorem heckeDiag_sampled (G : (Fin (N + 1) → ℍ) → ℂ) (P Q : Coord 2 → ℝ) (L τ : ℝ) :
    heckeDiag p G (fun i => gowdyPt P Q (pt (τ + Real.log p) ((i : ℕ) * (L / (N + 1))))) =
      G (fun i => gowdyPt (degP P p 1) (degQ Q p 1 0) (pt τ ((i : ℕ) * (p * L / (N + 1))))) +
        ∑ j ∈ Finset.range p, G (fun i => gowdyPt (degP P 1 p) (degQ Q 1 p (j : ℝ)) (pt τ ((i : ℕ) * (p * L / (N + 1))))) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  rw [heckeDiag_covers]
  refine congrArg _ (funext fun i => congrArg _ ?_)
  rw [zoom_pt, Real.exp_neg, Real.exp_log hp0]
  congr 1
  field_simp

/-! ## 5. One point -/

/-- An eigenfunction of `heckeDiag p` with the sign rule gives an eigenvector. -/
theorem heckeU_eigen {x : HU N} {F : (Fin (N + 1) → ℍ) → ℂ} (hF : IsSt N F) (hx : (x : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] F) {lam : ℂ}
    (h : ∀ z, heckeDiag p F z = lam * F z) : heckeU p N x = lam • x := by
  refine Lp.ext ((heckeU_ae p hF hx).trans ?_)
  filter_upwards [Lp.coeFn_smul lam x, hx] with z a b
  rw [a, Pi.smul_apply, b, h, smul_eq_mul]

theorem measurable_extN {M : ℕ} {F : (Fin M → ℍ) → ℂ} (h : Measurable F) : Measurable (extN F) :=
  (Finset.measurable_fun_prod _ fun k _ => measurable_sgT.comp (measurable_pi_apply k)).mul
    (h.comp (measurable_pi_lambda _ fun k => measurable_foldT.comp (measurable_pi_apply k)))

/-- **For one point it is the tree's `T_p`** on the states of the table, `heckeOne p 0`, in the identification `extZ 0` of the two state spaces (which is onto,
`extZ_surjective`). -/
theorem heckeU_one (F : HN 1) : heckeU p 0 (extZ 0 F) = extZ 0 (heckeOne p 0 F) := by
  have hF : Measurable (F : (Fin 1 → ℍ) → ℂ) := (Lp.stronglyMeasurable F).measurable
  have hall : ∀ z ∈ gset (0 : Fin 1), z ∈ allTile 1 := fun z hz i => by rw [Subsingleton.elim i 0]; exact hz
  have hx : (extZ 0 F : (Fin 1 → ℍ) → ℂ) =ᵐ[muU 0] extN F := by
    filter_upwards [extZ_ae 0 F, ae_restrict_mem (isOpen_gset (0 : Fin 1)).measurableSet] with z a b
    rw [a, indicator_of_mem (hall z b), extN_tile F (hall z b)]
  have hS : IsSt 0 (extN F) := ⟨measurable_extN hF, fun g z => by rw [extN_diag, pow_one], (memLp_congr_ae hx).1 (Lp.memLp _)⟩
  have h1 : heckeAll (N := 1) p = heckeOne p 0 := by
    rw [heckeAll, heckeOne]
    refine Finset.sum_congr rfl fun k _ => congrArg pull (funext fun j => ?_)
    rw [Subsingleton.elim j 0, Function.update_self]
  have h2 := heckeAll_ae p F (EventuallyEq.refl _ _)
  rw [h1] at h2
  replace h2 := (Measure.absolutelyContinuous_of_eq muN_one.symm).ae_le h2
  refine Lp.ext ((heckeU_ae p hS hx).trans ?_)
  filter_upwards [extZ_ae 0 (heckeOne p 0 F), h2, ae_restrict_mem (isOpen_gset (0 : Fin 1)).measurableSet] with z a b c
  rw [a, indicator_of_mem (hall z c), b]

/-- For one point a Hecke wave `ψ` of the table is an eigenvector with its eigenvalue `λ_p`. -/
theorem heckeU_wave {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {x : HU 0}
    (hx : (x : (Fin 1 → ℍ) → ℂ) =ᵐ[muU 0] fun z => ψ (z 0)) : heckeU p 0 x = lam p • x := by
  refine heckeU_eigen p (F := fun z => ψ (z 0)) ⟨(h.continuous_upper.comp (continuous_apply 0)).measurable, fun g z => h.oddW g (z 0), ?_⟩ hx
    fun z => h.heckeOp_eq p (z 0)
  rw [← muN_one]
  exact (memLp_wave h).comp_measurePreserving (measurePreserving_funUnique muT (Fin 1))

/-! ## 6. It is not a number -/

/-- **`T_p` is not a multiple of the identity**, for any number of points: a state supported at the height `4p` is carried to one that does not vanish at the
height `4`. -/
theorem heckeU_not_scalar (N : ℕ) : ¬ ∃ a : ℂ, ∀ x : HU N, heckeU p N x = a • x := by
  rintro ⟨a, ha⟩
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have h4 : (0 : ℝ) < 4 := by norm_num
  let w : Fin (N + 1) → ℍ := fun _ => ptH (1 / (4 * p)) h4
  have hwre : ∀ i, (w i).re = 1 / (4 * p) := fun i => ptH_re _ _
  have hwim : ∀ i, (w i).im = 4 := fun i => ptH_im _ _
  have hw : ∀ i, w i ∈ tile := fun i => mem_tile_of (by rw [hwre i]; positivity)
    (by rw [hwre i, div_lt_div_iff₀ (by positivity) two_pos]; linarith) (by rw [hwim i]; norm_num)
  let z : Fin (N + 1) → ℍ := mapN p p w
  have hzre : ∀ i, (z i).re = 1 / 4 := fun i => by
    show (rgen p p (w i)).re = _
    rw [rgen_re_up, hwre i]; field_simp
  have hzim : ∀ i, (z i).im = p * 4 := fun i => by
    show (rgen p p (w i)).im = _
    rw [rgen_im_up, hwim i]
  have hz : ∀ i, z i ∈ tile := fun i => mem_tile_of (by rw [hzre i]; norm_num) (by rw [hzre i]; norm_num) (by rw [hzim i]; linarith)
  -- a function of the core supported near `z`
  let O : Set (Fin (N + 1) → ℂ) := {ζ | 3 * (p : ℝ) < (ζ 0).im}
  have hO : O ∈ 𝓝 (cz z) := (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply 0))).mem_nhds (by
    show 3 * (p : ℝ) < (z 0).im
    rw [hzim 0]; linarith)
  obtain ⟨f, h1, h2, h3, -, h5⟩ := exists_bump hz hO
  let U : (Fin (N + 1) → ℍ) → ℂ := fun z => ((f (cz z) : ℝ) : ℂ)
  let K : Set (Fin (N + 1) → ℍ) := cz ⁻¹' tsupport f
  have hK : IsCompact K := ((isOpenEmbedding_cz (M := N + 1)).isInducing.isCompact_preimage_iff
    ((h1.trans inter_subset_right).trans fun ζ hζ => ⟨fun i => ⟨ζ i, (hζ i).2.2.2⟩, rfl⟩)).2 h2
  have hKt : ∀ v ∈ K, v 0 ∈ tile ∧ 3 * (p : ℝ) < (v 0).im := fun v hv => ⟨cz_mem_tc.1 (h1 hv).2 0, (h1 hv).1⟩
  have hU0 : ∀ v, v ∉ K → U v = 0 := fun v hv => by
    show ((f (cz v) : ℝ) : ℂ) = 0
    rw [image_eq_zero_of_notMem_tsupport hv, Complex.ofReal_zero]
  have hUC : C2N U := C2N_cz (F := fun ζ => ((f ζ : ℝ) : ℂ)) (Complex.ofRealCLM.contDiff.comp h3).contDiffOn
  obtain ⟨hG, hGU⟩ := core_of_inside (j := 0) hUC hK (fun v hv => (hKt v hv).1) hU0
  let F : CoreU (N + 1) := ⟨_, hG⟩
  have hoff : ∀ v : Fin (N + 1) → ℍ, (∀ g : W, (g • v 0).im ≤ 3 * p) → F.1 v = 0 := fun v hv =>
    glue_of_not fun ⟨g, hg⟩ => absurd (hKt _ hg).2 (not_lt.2 (hv g))
  -- the value of `F` and of `T_p F` at `w`
  have e1 : F.1 w = 0 := by
    refine hoff w fun g => (im_smul_le g (w 0)).trans ?_
    rw [hwim 0, max_le_iff]
    constructor <;> [linarith; (norm_num; linarith)]
  have e2 : heckeDiag p F.1 w = 1 := by
    rw [heckeDiag_mapN, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => ?_, zero_add]
    · have : F.1 z = U z := hGU z (hz 0)
      show F.1 z = 1
      rw [this]
      show ((f (cz z) : ℝ) : ℂ) = 1
      rw [h5, Complex.ofReal_one]
    · refine hoff _ fun g => (im_smul_le g _).trans ?_
      have h6 : (mapN p k w 0).im = 4 / p := by
        show (rgen p k (w 0)).im = _
        rw [rgen_im_down p (Finset.mem_range.1 hk), hwim 0]
      rw [h6, max_le_iff, one_div_div]
      constructor
      · rw [div_le_iff₀ hp0]; nlinarith
      · linarith
  -- the two sides are continuous and agree almost everywhere in the gauge
  have h7 := ha (stU F)
  rw [heckeU_stU] at h7
  have h8 : heckeDiag p F.1 =ᵐ[muU N] fun v => a * F.1 v := by
    have h9 := (stU_ae (heckeC p (N + 1) F)).symm.trans (h7 ▸ Lp.coeFn_smul a (stU F))
    filter_upwards [h9, stU_ae F] with v b d
    rw [heckeC_coe] at b
    rw [b, Pi.smul_apply, d, smul_eq_mul]
  have hc1 : Continuous (heckeDiag p F.1) := (c2_hecke p (IsCoreU.smooth F.2)).c1.continuous
  have hc2 : Continuous fun v => a * F.1 v := continuous_const.mul (IsCoreU.smooth F.2).c1.continuous
  have h9 := Measure.eqOn_open_of_ae_eq h8 (isOpen_gset 0) hc1.continuousOn hc2.continuousOn (hw 0)
  rw [e2] at h9
  simp only [e1, mul_zero] at h9
  exact one_ne_zero h9

end RH.HeckeUnfolded

#print axioms RH.HeckeUnfolded.exists_hecke_gowdyFlow
#print axioms RH.HeckeUnfolded.hecke_cover_flow
#print axioms RH.HeckeUnfolded.heckeDiag_sampled
#print axioms RH.HeckeUnfolded.heckeU_one
#print axioms RH.HeckeUnfolded.heckeU_not_scalar
#print axioms RH.HeckeUnfolded.heckeU_wave
