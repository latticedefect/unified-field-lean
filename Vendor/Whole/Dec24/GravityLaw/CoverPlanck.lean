import Vendor.Whole.Dec24.GravityLaw.CoverCompose
import Vendor.Whole.Dec24.GravityLaw.Root.LatticeFlow
import Vendor.Whole.Dec24.GravityLaw.Root.Theory

/-!
# The covers of the symmetry torus multiply Planck's constant and the circle by the degree

A cover of the symmetry torus of a Gowdy space-time is the same solution read at the area time `τ + c` on a circle `e^c` times as long
(`HoleCover.lean`); the cover of degree `N` has `c = log N`. The lattice theories of the quantised wave map (`Root/Lattice.lean`) have
the coupling `g² = ħ e^τ` and the lapse `e^(−τ)`. Here the two are put side by side.

**The couplings.**
* `eps_cover`: `eps` at `(e^c ħ, τ)` is `eps` at `(ħ, τ + c)`. `rate_cover`: `rate` at `(e^c L, e^c ħ)` is `rate` at `(L, ħ)`, at any two
  times (it does not depend on the time). `couplings_cover_iff`: `ħ' = e^c ħ`, `L' = e^c L` are the only values with both.
* `eps_ren_iff`, `rate_ren_iff`: with renormalisations `Z` at `ħ` and `Z'` at `e^c ħ` each of the two equations holds exactly when
  `Z' (e^c ħ) n = Z ħ n`. `ren_same_fails`: with `Z' = Z` it can fail, for `Z ħ n = 1 + ħ`. `renormalised_cover`: `Z' = Z(e^(−c) ·)`
  meets the condition and is again `Renormalised`.

**The evolutions.**
* `flow_cover`, `flow_cover_ren`, `flow_cover_ren'`: if `V τ σ` is an evolution (`IsLatticeFlow`) of the theory `(L, ħ)`, then
  `V (τ + c) (σ + c)` is one of the theory `(e^c L, e^c ħ)`, on the same number of points.
* `couplings_degree`, `flow_degree`, `flow_degree_ren`: for `c = log N` this is `(N L, N ħ)`.
* `latField_cover`: the Heisenberg field of the cover, conjugated by the evolution from `0` to `c`.

**Hecke on the observables.**
* `heckeObs n f`: `Σ_{a d = n} Σ_{b < d} f((a z + b)/d)` is again an `Obs`, invariant under the whole group `W`, for every `n`
  (`coverAll_SL`, `coverAll_J`). `heckeObs_coe`: it is `coverAll n` of `f`. `norm_heckeObs_le`: its bound is at most `σ₁(n)` times that of `f`.
* `heckeObs_mul`: `heckeObs m (heckeObs n f) = Σ_{d ∣ gcd(m, n)} d · heckeObs (m n/d²) f`, for all `m`, `n`; `heckeObs_comm`.
* `heckeObs_gowdyPt`: `heckeObs n f` at the shape of the space-time is the sum of `f` over the shapes of its covers of degree `n`.

**The classical hypotheses.**
* `density_cover`, `flux_cover`, `lambdaEquations_cover`: the equations for `λ` pass to the cover with `λ` read at the stretched point.
* `classicalHyp_cover`: smoothness, periods and Einstein's vacuum equations pass from `(L, T0)` to `(e^c L, T0 − c)`.
* `inTable_cover`: with `α = 0` and `β` an integer the cover stays in one copy of the table if the solution does.
* `table_cover_iff`: these are the only covers for which it always does. `exists_leaves_table`: for every other `(α, β)` there is a
  constant solution in the table whose cover lies on a wall, so in no copy of the table at any time. `table_degree_iff`: among the covers
  `(a, b, d)`, `b < d`, only `a = d`, `b = 0` keep the table.

**The integral of the limit.**
* `integral_cover`: `∫_0^{e^c L} h(e^(−c) θ) F(shape of the cover at (τ, θ)) dθ = e^c ∫_0^L h(θ) F(e^α z(τ + c, θ) + β) dθ`.
  `smear_cover`: the smeared lattice field has the same factor `e^c`.
* `integral_hecke`: summed over the covers of degree `n` this is `n ∫_0^L h (heckeObs n f)(z(τ + log n, θ)) dθ`.
* `classicalLimit_cover`: `ClassicalLimit` on the circle `e^c L` gives states that follow the solutions of the circle `L`.

What is not here. The reference time of `latField` and `latState` is `0`; the shift moves it to `c`, and the reference state of the cover
is the lowest state of the original theory at the time `c`, not at `0`, so no equality of the correlations of the two theories is
stated. `eps_ren_iff` and `rate_ren_iff` are about the couplings; that an evolution of one theory cannot be one of the other when the
condition on `Z` fails is not stated. For the covers with `α ≠ 0` the solution may or may not stay in the table; no classical limit is
stated for those that leave it.

On the proof path: the covers act on the family of quantised Gowdy theories, moving `(ħ, L, τ)` together, and by the Hecke operators
on the observables whose classical limit `RH.GravityLaw.Root.ClassicalLimit` speaks of.
-/

set_option autoImplicit false

-- `Ports/GrhCompact/Lib/General/LinearAlgebra/Base.lean` makes these two global instances.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.CoverPlanck

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw RH.GravityLaw.Calculus
open RH.GravityLaw.Gowdy RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.HoleLattice

open scoped Topology InnerProductSpace MatrixGroups ComplexConjugate

/-! ## 1. The couplings -/

theorem exp_shift (c τ : ℝ) : Real.exp (-2 * (τ + c)) * Real.exp c ^ 2 = Real.exp (-2 * τ) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- **The coupling of neighbouring points**: `ħ` multiplied by `e^c` is the time moved by `c`. -/
theorem eps_cover {ħ : ℝ} (h : 0 < ħ) (c : ℝ) (n : ℕ) (τ : ℝ) :
    eps (gCl (Real.exp c * ħ)) n τ = eps (gCl ħ) n (τ + c) := by
  have hc := Real.exp_pos c
  rw [gowdy_eps (mul_pos hc h), gowdy_eps h, ← exp_shift c τ]
  field_simp

/-- **The rate**: with `ħ` and `L` both multiplied by `e^c` it is the same number, at any two times. -/
theorem rate_cover {ħ L : ℝ} (h : 0 < ħ) (hL : 0 < L) (c : ℝ) (n : ℕ) (τ τ' : ℝ) :
    rate (Real.exp c * L) (gCl (Real.exp c * ħ)) (cCl (Real.exp c * ħ)) n τ = rate L (gCl ħ) (cCl ħ) n τ' := by
  have hc := Real.exp_pos c
  rw [gowdy_rate (mul_pos hc h) (mul_pos hc hL), gowdy_rate h hL]
  field_simp

/-- **Only these `ħ'` and `L'` will do**: the theory `(L', ħ')` at every time `τ` has the coupling and the rate of `(L, ħ)` at `τ + c`
exactly when `ħ' = e^c ħ` and `L' = e^c L`. -/
theorem couplings_cover_iff {ħ ħ' L L' : ℝ} (h : 0 < ħ) (h' : 0 < ħ') (hL : 0 < L) (hL' : 0 < L') (c : ℝ) (n : ℕ) :
    (∀ τ, eps (gCl ħ') n τ = eps (gCl ħ) n (τ + c) ∧
      rate L' (gCl ħ') (cCl ħ') n τ = rate L (gCl ħ) (cCl ħ) n (τ + c)) ↔
      ħ' = Real.exp c * ħ ∧ L' = Real.exp c * L := by
  constructor
  · intro H
    obtain ⟨e1, e2⟩ := H 0
    have hc := Real.exp_pos c
    rw [← eps_cover h, gowdy_eps h', gowdy_eps (mul_pos hc h)] at e1
    have e3 : ħ' ^ 2 = (Real.exp c * ħ) ^ 2 := by
      have := Real.exp_pos (-2 * 0)
      field_simp at e1
      linarith
    have e4 : ħ' = Real.exp c * ħ := (sq_eq_sq₀ h'.le (mul_pos hc h).le).1 e3
    refine ⟨e4, ?_⟩
    rw [gowdy_rate h' hL', gowdy_rate h hL, e4] at e2
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp at e2
    linarith
  · rintro ⟨rfl, rfl⟩ τ
    exact ⟨eps_cover h c n τ, rate_cover h hL c n τ _⟩

section ren

variable {Z Z' : ℝ → ℕ → ℝ} {ħ L : ℝ} {c : ℝ} {n : ℕ}

/-- **With a renormalisation**: the couplings of `Z'` at `e^c ħ` are those of `Z` at `ħ`, a time `c` later, exactly when
`Z' (e^c ħ) n = Z ħ n`. -/
theorem eps_ren_iff (h : 0 < ħ) (hZ : 0 < Z ħ n) (hZ' : 0 < Z' (Real.exp c * ħ) n) (τ : ℝ) :
    eps (gRen Z' (Real.exp c * ħ)) n τ = eps (gRen Z ħ) n (τ + c) ↔ Z' (Real.exp c * ħ) n = Z ħ n := by
  have hc := Real.exp_pos c
  have hE := Real.exp_pos (-2 * (τ + c))
  rw [gRen_eps n (mul_pos (mul_pos hc h) hZ').le, gRen_eps n (mul_pos h hZ).le, ← exp_shift c τ]
  constructor
  · intro e
    have e3 : Z' (Real.exp c * ħ) n ^ 2 = Z ħ n ^ 2 := by
      field_simp at e
      linarith
    exact (sq_eq_sq₀ hZ'.le hZ.le).1 e3
  · intro e
    rw [e]
    field_simp

/-- The rate under the same condition. -/
theorem rate_ren_iff (h : 0 < ħ) (hL : 0 < L) (hZ : 0 < Z ħ n) (hZ' : 0 < Z' (Real.exp c * ħ) n) (τ τ' : ℝ) :
    rate (Real.exp c * L) (gRen Z' (Real.exp c * ħ)) (cCl (Real.exp c * ħ)) n τ = rate L (gRen Z ħ) (cCl ħ) n τ' ↔
      Z' (Real.exp c * ħ) n = Z ħ n := by
  have hc := Real.exp_pos c
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [gRen_rate n (mul_pos (mul_pos hc h) hZ') (mul_pos hc hL), gRen_rate n (mul_pos h hZ) hL]
  constructor
  · intro e
    field_simp at e
    linarith
  · intro e
    rw [e]
    field_simp

end ren

/-- **The renormalisation of the cover**, `Z'(ħ) = Z(e^(−c) ħ)`, `A'(ħ) = A(e^(−c) ħ)`, is again one without effect in the classical
limit. -/
theorem renormalised_cover {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs} {f : ℕ → Obs} (h : Renormalised Z A f) (c : ℝ) :
    Renormalised (fun ħ => Z (Real.exp (-c) * ħ)) (fun ħ => A (Real.exp (-c) * ħ)) f := by
  have hc := Real.exp_pos (-c)
  have hlt : ∀ {δ ħ : ℝ}, ħ < δ / Real.exp (-c) → Real.exp (-c) * ħ < δ := fun h => by
    rw [lt_div_iff₀ hc] at h
    linarith
  refine ⟨fun ħ hħ n => h.Z_pos _ (mul_pos hc hħ) n, fun ε hε => ?_, fun ε hε => ?_⟩
  · obtain ⟨δ, hδ, H⟩ := h.Z_classical ε hε
    exact ⟨δ / Real.exp (-c), div_pos hδ hc, fun ħ h0 h1 n => H _ (mul_pos hc h0) (hlt h1) n⟩
  · obtain ⟨δ, hδ, H⟩ := h.A_classical ε hε
    exact ⟨δ / Real.exp (-c), div_pos hδ hc, fun ħ h0 h1 n v z => H _ (mul_pos hc h0) (hlt h1) n v z⟩

/-- **The same `Z` for both will not do in general**: `Z ħ n = 1 + ħ` satisfies `Renormalised`, and for `c ≠ 0` the coupling at
`(e^c ħ, τ)` is never that at `(ħ, τ + c)`. -/
theorem ren_same_fails (f : ℕ → Obs) {c : ℝ} (hc : c ≠ 0) :
    Renormalised (fun ħ _ => 1 + |ħ|) (fun _ _ => f) f ∧ ∀ ħ : ℝ, 0 < ħ → ∀ (n : ℕ) (τ : ℝ),
      eps (gRen (fun ħ _ => 1 + |ħ|) (Real.exp c * ħ)) n τ ≠ eps (gRen (fun ħ _ => 1 + |ħ|) ħ) n (τ + c) := by
  refine ⟨⟨fun ħ _ _ => by positivity, fun ε hε => ⟨ε, hε, fun ħ h0 h1 _ => ?_⟩,
    fun ε hε => ⟨1, one_pos, fun _ _ _ _ _ _ => by simpa using hε⟩⟩, fun ħ h n τ e => hc ?_⟩
  · rwa [add_sub_cancel_left, abs_abs, abs_of_pos h0]
  · have h1 := (eps_ren_iff (Z := fun ħ _ => 1 + |ħ|) (Z' := fun ħ _ => 1 + |ħ|) (n := n) h (by positivity) (by positivity) τ).1 e
    have h2 : |Real.exp c * ħ| = |ħ| := by linarith
    rw [abs_of_pos h, abs_of_pos (mul_pos (Real.exp_pos c) h)] at h2
    exact (Real.exp_eq_one_iff c).1 (mul_right_cancel₀ h.ne' (by rw [h2, one_mul]))

/-! ## 2. The evolutions -/

section flow

variable {κ : Type*} {T : WaveSystem κ}

/-- An evolution read `s` later is an evolution for any couplings with the same `eps` and `rate`, `s` later. -/
theorem flow_shift {L L' : ℝ} {g c g' c' : ℕ → ℝ → ℝ} {n : ℕ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (h : IsLatticeFlow T L g c n V) (s : ℝ) (he : ∀ τ, eps g' n τ = eps g n (τ + s))
    (hr : ∀ τ, rate L' g' c' n τ = rate L g c n (τ + s)) :
    IsLatticeFlow T L' g' c' n fun τ σ => V (τ + s) (σ + s) where
  refl τ := h.refl _
  comp ρ σ τ := h.comp _ _ _
  continuous σ x := (h.continuous (σ + s) x).comp (continuous_id.add continuous_const)
  schrodinger σ x f τ := by
    obtain ⟨hd, D⟩ := h.schrodinger (σ + s) x f (τ + s)
    have key : ∀ (ε : ℝ) (hε : 0 ≤ ε), ε = eps g n (τ + s) →
        ∃ h : (f : HN (n + 1)) ∈ (ham T (n + 1) hε).domain,
          HasDerivAt (fun t => ⟪(f : HN (n + 1)), V (t + s) (σ + s) x⟫_ℂ) (-Complex.I * ((rate L g c n (τ + s) : ℝ) *
            (⟪ham T (n + 1) hε ⟨f, h⟩, V (τ + s) (σ + s) x⟫_ℂ -
              (lamN T (n + 1) 0 ε : ℝ) * ⟪(f : HN (n + 1)), V (τ + s) (σ + s) x⟫_ℂ))) τ := by
      rintro ε hε rfl
      exact ⟨hd, D.comp_add_const τ s⟩
    rw [hr]
    exact key _ _ (he τ)

/-- **The evolution of the theory `(e^c L, e^c ħ)` is that of the theory `(L, ħ)`, read `c` later.** -/
theorem flow_cover {ħ L : ℝ} (h : 0 < ħ) (hL : 0 < L) (c : ℝ) {n : ℕ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : IsLatticeFlow T L (gCl ħ) (cCl ħ) n V) :
    IsLatticeFlow T (Real.exp c * L) (gCl (Real.exp c * ħ)) (cCl (Real.exp c * ħ)) n fun τ σ => V (τ + c) (σ + c) :=
  flow_shift hV c (eps_cover h c n) fun τ => rate_cover h hL c n τ _

/-- **With a renormalisation**, under the condition `Z' (e^c ħ) n = Z ħ n` of `eps_ren_iff`, `rate_ren_iff`. -/
theorem flow_cover_ren {Z Z' : ℝ → ℕ → ℝ} {ħ L : ℝ} (hL : 0 < L) (c : ℝ) {n : ℕ} (h : 0 < ħ) (hZ : 0 < Z ħ n)
    (hZZ : Z' (Real.exp c * ħ) n = Z ħ n) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) :
    IsLatticeFlow T (Real.exp c * L) (gRen Z' (Real.exp c * ħ)) (cCl (Real.exp c * ħ)) n
      fun τ σ => V (τ + c) (σ + c) := by
  have hZ' : 0 < Z' (Real.exp c * ħ) n := hZZ ▸ hZ
  exact flow_shift hV c (fun τ => (eps_ren_iff h hZ hZ' τ).2 hZZ) fun τ => (rate_ren_iff h hL hZ hZ' τ _).2 hZZ

/-- The renormalisation `Z (e^(−c) ·)` meets the condition. -/
theorem flow_cover_ren' {Z : ℝ → ℕ → ℝ} {ħ L : ℝ} (hL : 0 < L) (c : ℝ) {n : ℕ} (h : 0 < ħ) (hZ : 0 < Z ħ n)
    {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) :
    IsLatticeFlow T (Real.exp c * L) (gRen (fun k => Z (Real.exp (-c) * k)) (Real.exp c * ħ)) (cCl (Real.exp c * ħ)) n
      fun τ σ => V (τ + c) (σ + c) := by
  refine flow_cover_ren hL c h hZ ?_ hV
  show Z (Real.exp (-c) * (Real.exp c * ħ)) n = Z ħ n
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-! ## 3. The cover of degree `N` -/

/-- **The cover of degree `N` multiplies `ħ` and `L` by `N`**: coupling and rate of `(N L, N ħ)` at `τ` are those of `(L, ħ)` at
`τ + log N`. -/
theorem couplings_degree {ħ L : ℝ} (h : 0 < ħ) (hL : 0 < L) {N : ℕ} (hN : 0 < N) (n : ℕ) (τ : ℝ) :
    eps (gCl (N * ħ)) n τ = eps (gCl ħ) n (τ + Real.log N) ∧
      rate (N * L) (gCl (N * ħ)) (cCl (N * ħ)) n τ = rate L (gCl ħ) (cCl ħ) n (τ + Real.log N) := by
  have e := Real.exp_log (Nat.cast_pos (α := ℝ).2 hN)
  have h1 := eps_cover h (Real.log N) n τ
  have h2 := rate_cover h hL (Real.log N) n τ (τ + Real.log N)
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-- **The evolution of the theory `(N L, N ħ)` is that of `(L, ħ)`, read `log N` later.** -/
theorem flow_degree {ħ L : ℝ} (h : 0 < ħ) (hL : 0 < L) {N : ℕ} (hN : 0 < N) {n : ℕ}
    {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L (gCl ħ) (cCl ħ) n V) :
    IsLatticeFlow T (N * L) (gCl (N * ħ)) (cCl (N * ħ)) n fun τ σ => V (τ + Real.log N) (σ + Real.log N) := by
  have h1 := flow_cover h hL (Real.log N) hV
  rwa [Real.exp_log (Nat.cast_pos.2 hN)] at h1

/-- The same with a renormalisation, `Z' (N ħ) n = Z ħ n`. -/
theorem flow_degree_ren {Z Z' : ℝ → ℕ → ℝ} {ħ L : ℝ} (h : 0 < ħ) (hL : 0 < L) {N : ℕ} (hN : 0 < N) {n : ℕ}
    (hZ : 0 < Z ħ n) (hZZ : Z' (N * ħ) n = Z ħ n) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V) :
    IsLatticeFlow T (N * L) (gRen Z' (N * ħ)) (cCl (N * ħ)) n
      fun τ σ => V (τ + Real.log N) (σ + Real.log N) := by
  have e := Real.exp_log (Nat.cast_pos (α := ℝ).2 hN)
  have h1 := flow_cover_ren (Z' := Z') hL (Real.log N) h hZ (by rw [e]; exact hZZ) hV
  rwa [e] at h1

end flow

/-! ## 4. Hecke on the observables -/

/-- An observable as a function on `ℂ`: its value on the upper half-plane. -/
def lift (f : Obs) (w : ℂ) : ℂ := ((f.1 (UpperHalfPlane.ofComplex w) : ℝ) : ℂ)

theorem lift_coe (f : Obs) (z : ℍ) : lift f z = ((f.1 z : ℝ) : ℂ) := by
  rw [lift, UpperHalfPlane.ofComplex_apply]

theorem obs_SL (f : Obs) (γ : SL(2, ℤ)) (z : ℍ) : f.1 (γ • z) = f.1 z := by
  obtain ⟨g, -, hg⟩ := exists_W_SL γ
  rw [← hg, f.2]

theorem obs_J (f : Obs) (z : ℍ) : f.1 (J • z) = f.1 z := by
  obtain ⟨g, -, hg⟩ := exists_W_J
  rw [← hg, f.2]

theorem lift_per (f : Obs) (w : ℂ) (hw : 0 < w.im) : lift f (w + 1) = lift f w := by
  have e : w + 1 = (((1 : ℝ) +ᵥ (⟨w, hw⟩ : ℍ) : ℍ) : ℂ) := by
    rw [UpperHalfPlane.coe_vadd]
    push_cast
    exact add_comm _ _
  have e' : lift f w = ((f.1 ⟨w, hw⟩ : ℝ) : ℂ) := lift_coe f ⟨w, hw⟩
  rw [e, lift_coe, e', ← UpperHalfPlane.modular_T_smul, obs_SL]

/-- **The covers of every degree keep invariance under `SL₂(ℤ)`**, by Hecke's recursion from the prime step `heckeOp_S`. -/
theorem coverAll_SL {F : ℂ → ℂ} (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w)
    (hSL : ∀ (γ : SL(2, ℤ)) (z : ℍ), F ((γ • z : ℍ) : ℂ) = F z) :
    ∀ n : ℕ, 0 < n → ∀ (γ : SL(2, ℤ)) (z : ℍ), coverAll n F ((γ • z : ℍ) : ℂ) = coverAll n F z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn γ z
    obtain rfl | h1 : n = 1 ∨ 1 < n := by omega
    · rw [coverAll_one, coverAll_one, hSL]
    · obtain ⟨p, hp, k, rfl⟩ : ∃ p : ℕ, p.Prime ∧ ∃ k : ℕ, n = p * k :=
        ⟨n.minFac, Nat.minFac_prime h1.ne', Nat.minFac_dvd n⟩
      have : Fact p.Prime := ⟨hp⟩
      have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have hkm : k < p * k := lt_mul_of_one_lt_left hk0 hp.one_lt
      have r1 := coverOp_coverAll hper hp hk0 (γ • z).im_pos
      have r2 := coverOp_coverAll hper hp hk0 z.im_pos
      have hop : coverOp p (coverAll k F) ((γ • z : ℍ) : ℂ) = coverOp p (coverAll k F) z := by
        rw [coverOp_eq_heckeOp, coverOp_eq_heckeOp]
        refine invariant_of_ST (heckeOp_S fun γ z => ih k hkm hk0 γ z) (fun z => ?_) γ z
        rw [UpperHalfPlane.modular_T_smul]
        exact heckeOp_add_one (per_of_period_one (coverAll_per hper k)) z
      have hsec : (if p ∣ k then (p : ℂ) * coverAll (k / p) F ((γ • z : ℍ) : ℂ) else 0) =
          if p ∣ k then (p : ℂ) * coverAll (k / p) F z else 0 := by
        by_cases hpk : p ∣ k
        · rw [if_pos hpk, if_pos hpk, ih (k / p) (lt_of_le_of_lt (Nat.div_le_self k p) hkm)
            (Nat.div_pos (Nat.le_of_dvd hk0 hpk) hp.pos)]
        · rw [if_neg hpk, if_neg hpk]
      linear_combination -r1 + r2 + hop - hsec

theorem gen_J (a d : ℕ+) (b : ℤ) (z : ℍ) : gen a d b (J • z) = J • gen a d (-b) z := by
  apply UpperHalfPlane.ext
  rw [coe_gen, coe_J_smul, coe_J_smul, coe_gen, map_div₀, map_add, map_mul, map_natCast, map_natCast, map_intCast]
  push_cast
  ring

/-- **The covers of every degree keep invariance under `z ↦ −z̄`.** -/
theorem coverAll_J {F : ℂ → ℂ} (hper : ∀ w : ℂ, 0 < w.im → F (w + 1) = F w) (hJ : ∀ z : ℍ, F ((J • z : ℍ) : ℂ) = F z)
    (n : ℕ) (z : ℍ) : coverAll n F ((J • z : ℍ) : ℂ) = coverAll n F z := by
  unfold coverAll
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨ha, hd⟩ := dA_pos hx
  obtain ⟨a, ea⟩ : ∃ a : ℕ+, (a : ℕ) = x.1 := ⟨x.1.toPNat ha, rfl⟩
  obtain ⟨d, ed⟩ : ∃ d : ℕ+, (d : ℕ) = x.2 := ⟨x.2.toPNat hd, rfl⟩
  rw [← ea, ← ed]
  have h1 := blk_eq_gen a d F (J • z)
  have h2 := blk_eq_gen a d F z
  have h3 := sum_gen_mul (per_of_period_one hper) a d (m := -1) (isCoprime_one_left.neg_left) z
  refine h1.trans (Eq.trans (Finset.sum_congr rfl fun b _ => ?_) (h3.trans h2.symm))
  rw [gen_J, hJ, neg_one_mul]

/-- The sum of an observable over the covers of degree `n`, a bounded continuous function: `Σ_{a d = n} Σ_{b < d} f((a z + b)/d)`,
in the maps `gen a d b` of `RH.BilliardBound`. -/
def heckeFun (n : ℕ) (f : Obs) : BoundedContinuousFunction ℍ ℝ :=
  ∑ x ∈ n.divisorsAntidiagonal, ∑ b ∈ Finset.range x.2,
    f.1.compContinuous ⟨gen x.1.toPNat' x.2.toPNat' (b : ℤ), continuous_gen _ _ _⟩

theorem heckeFun_apply (n : ℕ) (f : Obs) (z : ℍ) :
    heckeFun n f z = ∑ x ∈ n.divisorsAntidiagonal, ∑ b ∈ Finset.range x.2, f.1 (gen x.1.toPNat' x.2.toPNat' (b : ℤ) z) := by
  simp [heckeFun, BoundedContinuousFunction.coe_sum]

theorem heckeFun_coe (n : ℕ) (f : Obs) (z : ℍ) : ((heckeFun n f z : ℝ) : ℂ) = coverAll n (lift f) z := by
  rw [heckeFun_apply]
  unfold coverAll blk
  push_cast
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨ha, hd⟩ := dA_pos hx
  rw [← lift_coe, coe_gen, PNat.toPNat'_coe ha, PNat.toPNat'_coe hd, Int.cast_natCast]

theorem heckeFun_inv (n : ℕ) (f : Obs) (g : W) (z : ℍ) : heckeFun n f (g • z) = heckeFun n f z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [heckeFun_apply]
  · have hS := coverAll_SL (lift_per f) (fun γ z => by rw [lift_coe, lift_coe, obs_SL]) n hn
    have hJ := coverAll_J (lift_per f) (fun z => by rw [lift_coe, lift_coe, obs_J]) n
    apply Complex.ofReal_injective
    rw [heckeFun_coe, heckeFun_coe]
    obtain ⟨s, h | h⟩ := W_cases g
    · rw [h.2, hS]
    · rw [h.2, hJ, hS]

/-- **The Hecke operator of degree `n` on the observables.** The sum of an observable over the covers of degree `n` is an observable:
bounded, continuous and invariant under the whole reflection group `W`, for every `n`. -/
def heckeObs (n : ℕ) (f : Obs) : Obs := ⟨heckeFun n f, heckeFun_inv n f⟩

theorem heckeObs_apply (n : ℕ) (f : Obs) (z : ℍ) : (heckeObs n f).1 z =
    ∑ x ∈ n.divisorsAntidiagonal, ∑ b ∈ Finset.range x.2, f.1 (gen x.1.toPNat' x.2.toPNat' (b : ℤ) z) :=
  heckeFun_apply n f z

/-- **Its value is `coverAll n`** of the observable read on `ℂ`. -/
theorem heckeObs_coe (n : ℕ) (f : Obs) (z : ℍ) : (((heckeObs n f).1 z : ℝ) : ℂ) = coverAll n (lift f) z :=
  heckeFun_coe n f z

theorem lift_heckeObs (n : ℕ) (f : Obs) (w : ℂ) (hw : 0 < w.im) : lift (heckeObs n f) w = coverAll n (lift f) w :=
  (lift_coe (heckeObs n f) ⟨w, hw⟩).trans (heckeObs_coe n f ⟨w, hw⟩)

/-- It is bounded by the number `σ₁(n)` of covers times the bound of the observable. -/
theorem norm_heckeObs_le (n : ℕ) (f : Obs) : ‖(heckeObs n f).1‖ ≤ ArithmeticFunction.sigma 1 n * ‖f.1‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z => ?_
  rw [heckeObs_apply, ← cover_all_count, Nat.cast_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans ?_)
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun b _ => f.1.norm_coe_le_norm _

theorem heckeObs_one (f : Obs) (z : ℍ) : (heckeObs 1 f).1 z = f.1 z := by
  apply Complex.ofReal_injective
  rw [heckeObs_coe, coverAll_one, lift_coe]

theorem heckeObs_zero (f : Obs) (z : ℍ) : (heckeObs 0 f).1 z = 0 := by
  rw [heckeObs_apply]
  simp

/-- **Hecke's multiplication law on the observables**, for all `m`, `n`. -/
theorem heckeObs_mul (m n : ℕ) (f : Obs) (z : ℍ) : (heckeObs m (heckeObs n f)).1 z =
    ∑ d ∈ (Nat.gcd m n).divisors, (d : ℝ) * (heckeObs (m * n / d ^ 2) f).1 z := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [heckeObs_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [heckeObs_apply]
    simp [heckeObs_zero]
  apply Complex.ofReal_injective
  have h1 : coverAll m (lift (heckeObs n f)) z = 1 * coverAll m (coverAll n (lift f)) z :=
    coverAll_congr_mul (fun w hw => by rw [one_mul, lift_heckeObs n f w hw]) m z.im_pos
  rw [heckeObs_coe, h1, one_mul, coverAll_mul (lift_per f) hn m hm z z.im_pos]
  push_cast
  exact Finset.sum_congr rfl fun d _ => by rw [heckeObs_coe]

/-- The same law between bounded continuous functions. -/
theorem heckeObs_mul_fun (m n : ℕ) (f : Obs) : (heckeObs m (heckeObs n f)).1 =
    ∑ d ∈ (Nat.gcd m n).divisors, (d : ℝ) • (heckeObs (m * n / d ^ 2) f).1 := by
  ext z
  rw [heckeObs_mul, BoundedContinuousFunction.coe_sum, Finset.sum_apply]
  rfl

/-- **The Hecke operators on the observables commute.** -/
theorem heckeObs_comm (m n : ℕ) (f : Obs) : heckeObs m (heckeObs n f) = heckeObs n (heckeObs m f) := by
  refine Subtype.ext (BoundedContinuousFunction.ext fun z => ?_)
  rw [heckeObs_mul, heckeObs_mul, Nat.gcd_comm m n, Nat.mul_comm m n]

/-- **The Hecke operator is the sum over the covers of the space-time**: the sum of an observable over the shapes at `r` of the covers of
degree `n` is `heckeObs n f` at the shape of the space-time, `log n` later. -/
theorem heckeObs_gowdyPt (f : Obs) (n : ℕ) (P Q : Coord 2 → ℝ) (r : Coord 2) :
    ∑ x ∈ n.divisorsAntidiagonal, ∑ b ∈ Finset.range x.2, f.1 (gowdyPt (degP P x.1 x.2) (degQ Q x.1 x.2 (b : ℝ)) r) =
      (heckeObs n f).1 (gowdyPt P Q (zoom (Real.log n) r)) := by
  rw [heckeObs_apply]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨ha, hd⟩ := dA_pos hx
  have e : (x.1 : ℝ) * (x.2 : ℝ) = (n : ℝ) := by exact_mod_cast (Nat.mem_divisorsAntidiagonal.1 hx).1
  congr 1
  symm
  apply gen_ext
  rw [gowdyPt_deg P Q ha hd, e, PNat.toPNat'_coe ha, PNat.toPNat'_coe hd, Complex.ofReal_natCast, Int.cast_natCast]

/-! ## 5. The classical hypotheses under a cover -/

/-- **The hypotheses of `ClassicalLimit` on the solution**, except the one about the table. -/
structure ClassicalHyp (L : ℝ) (P P' lam : Coord 2 → ℝ) (T0 : ℝ) : Prop where
  smP : ∀ r ∈ late T0, ContDiffAt ℝ 3 P r
  smP' : ∀ r ∈ late T0, ContDiffAt ℝ 3 P' r
  smL : ∀ r ∈ late T0, ContDiffAt ℝ 2 lam r
  perP : ∀ t x, T0 < t → P (pt t (x + L)) = P (pt t x)
  perP' : ∀ t x, T0 < t → P' (pt t (x + L)) = P' (pt t x)
  perL : ∀ t x, T0 < t → lam (pt t (x + L)) = lam (pt t x)
  vac : IsVacuum (gowdy P P' lam) (base ⁻¹' late T0)

/-- **The hypothesis about the table**: between `τ₀` and `τ₁` all the points lie in one copy of the table. -/
def InTable (P P' : Coord 2 → ℝ) (τ₀ τ₁ : ℝ) : Prop :=
  ∃ g : W, ∀ τ ∈ Icc τ₀ τ₁, ∀ θ, g • gowdyPt P P' (pt τ θ) ∈ tile

section cover

variable {P Q lam : Coord 2 → ℝ} {c : ℝ} {r : Coord 2}

/-- The density of the cover is that of the space-time at the stretched point. -/
theorem density_cover (a b : ℝ) (hP : DifferentiableAt ℝ P (zoom c r)) (hQ : DifferentiableAt ℝ Q (zoom c r)) :
    density (coverP P a c) (coverQ Q a b c) r = density P Q (zoom c r) := by
  have hED := exp_stretch c r
  have hA : Real.exp (2 * (P (zoom c r) - a)) * Real.exp a ^ 2 = Real.exp (2 * P (zoom c r)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  unfold density
  rw [coordPartial1_coverP a hP 0, coordPartial1_coverP a hP 1, coordPartial1_coverQ a b hQ 0, coordPartial1_coverQ a b hQ 1]
  simp only [dil_zero, dil_one, coverP]
  rw [← hED, ← hA]
  ring

/-- The flux of the cover is `e^(−c)` times that of the space-time at the stretched point. -/
theorem flux_cover (a b : ℝ) (hP : DifferentiableAt ℝ P (zoom c r)) (hQ : DifferentiableAt ℝ Q (zoom c r)) :
    Gowdy.flux (coverP P a c) (coverQ Q a b c) r = Real.exp (-c) * Gowdy.flux P Q (zoom c r) := by
  have hA : Real.exp (2 * (P (zoom c r) - a)) * Real.exp a ^ 2 = Real.exp (2 * P (zoom c r)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  unfold Gowdy.flux
  rw [coordPartial1_coverP a hP 0, coordPartial1_coverP a hP 1, coordPartial1_coverQ a b hQ 0, coordPartial1_coverQ a b hQ 1]
  simp only [dil_zero, dil_one, coverP]
  rw [← hA]
  ring

/-- **The two equations for `λ` pass to the cover**, with `λ` read at the stretched point. -/
theorem lambdaEquations_cover {T0 : ℝ} (a b c : ℝ) (hP : ∀ r ∈ late T0, DifferentiableAt ℝ P r)
    (hQ : ∀ r ∈ late T0, DifferentiableAt ℝ Q r) (hl : ∀ r ∈ late T0, DifferentiableAt ℝ lam r)
    (h : LambdaEquations P Q lam (late T0)) :
    LambdaEquations (coverP P a c) (coverQ Q a b c) (fun r => lam (zoom c r)) (late (T0 - c)) := by
  intro r hr
  have hz := mem_late_zoom hr
  rw [density_cover a b (hP _ hz) (hQ _ hz), flux_cover a b (hP _ hz) (hQ _ hz), coordPartial_zoom (hl _ hz),
    coordPartial_zoom (hl _ hz), (h _ hz).1, (h _ hz).2, dil_zero, dil_one, one_mul]
  exact ⟨rfl, rfl⟩

/-- **The hypotheses of the classical limit pass to every cover**, from `(L, T0)` to `(e^c L, T0 − c)`. -/
theorem classicalHyp_cover {L T0 : ℝ} (hL : 0 < L) (h : ClassicalHyp L P Q lam T0) (a b c : ℝ) :
    ClassicalHyp (Real.exp c * L) (coverP P a c) (coverQ Q a b c) (fun r => lam (zoom c r)) (T0 - c) := by
  have l23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
  have l13 : (3 : WithTop ℕ∞) ≠ 0 := by norm_num
  have l12 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  obtain ⟨hF, hLam⟩ := (gowdy_isVacuum_iff (isOpen_late T0) (fun r hr => (h.smP r hr).of_le l23)
    (fun r hr => (h.smP' r hr).of_le l23) h.smL).1 h.vac
  have hc := cover_isGowdySolution ⟨hL, h.smP, h.smP', h.perP, h.perP', hF⟩ a b c
  have smL : ∀ r ∈ late (T0 - c), ContDiffAt ℝ 2 (fun r => lam (zoom c r)) r := fun r hr =>
    (h.smL _ (mem_late_zoom hr)).comp r (contDiff_zoom c).contDiffAt
  refine ⟨hc.smP, hc.smQ, smL, hc.perP, hc.perQ, fun t x ht => ?_, ?_⟩
  · have e1 : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
    have e : Real.exp (-c) * (x + Real.exp c * L) = Real.exp (-c) * x + L := by linear_combination L * e1
    show lam (zoom c (pt t (x + Real.exp c * L))) = lam (zoom c (pt t x))
    rw [zoom_pt, zoom_pt, e, h.perL (t + c) (Real.exp (-c) * x) (by linarith)]
  · exact (gowdy_isVacuum_iff (isOpen_late (T0 - c)) (fun r hr => (hc.smP r hr).of_le l23)
      (fun r hr => (hc.smQ r hr).of_le l23) smL).2 ⟨hc.eqs, lambdaEquations_cover a b c
        (fun r hr => (h.smP r hr).differentiableAt l13) (fun r hr => (h.smP' r hr).differentiableAt l13)
        (fun r hr => (h.smL r hr).differentiableAt l12) hLam⟩

end cover

/-- The map `z ↦ e^α z + β` of the half-plane. -/
def aff (α β : ℝ) (z : ℍ) : ℍ := ⟨((Real.exp α : ℝ) : ℂ) * z + (β : ℂ), by
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
  exact mul_pos (Real.exp_pos α) z.im_pos⟩

theorem coe_aff (α β : ℝ) (z : ℍ) : (aff α β z : ℂ) = ((Real.exp α : ℝ) : ℂ) * z + (β : ℂ) := rfl

/-- The shape of the cover, as a point of the half-plane. -/
theorem gowdyPt_cover_aff (P Q : Coord 2 → ℝ) (α β c : ℝ) (r : Coord 2) :
    gowdyPt (coverP P α c) (coverQ Q α β c) r = aff α β (gowdyPt P Q (zoom c r)) :=
  UpperHalfPlane.ext (gowdyPt_cover P Q α β c r)

/-- Every integer translation is an element of `W`. -/
theorem exists_W_translate (m : ℤ) : ∃ t : W, ∀ z : ℍ, t • z = aff 0 m z := by
  obtain ⟨t, -, ht⟩ := exists_W_SL (ModularGroup.T ^ m)
  refine ⟨t, fun z => ?_⟩
  rw [ht, UpperHalfPlane.modular_T_zpow_smul]
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_vadd, coe_aff, Real.exp_zero, Complex.ofReal_one, one_mul, add_comm]

/-- **The hypothesis about the table passes to the covers with `α = 0` and `β` an integer.** -/
theorem inTable_cover {P Q : Coord 2 → ℝ} {τ₀ τ₁ : ℝ} (h : InTable P Q τ₀ τ₁) (m : ℤ) (c : ℝ) :
    InTable (coverP P 0 c) (coverQ Q 0 m c) (τ₀ - c) (τ₁ - c) := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨t, ht⟩ := exists_W_translate m
  refine ⟨g * t⁻¹, fun τ hτ θ => ?_⟩
  rw [gowdyPt_cover_aff, ← ht, mul_smul, inv_smul_smul, zoom_pt]
  exact hg (τ + c) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ _

/-! ### No other cover keeps the table -/

/-- A point fixed by an element of `W` other than the identity is in no copy of the table. -/
theorem notMem_of_fixed {h : W} (hne : h ≠ 1) {w : ℍ} (hw : h • w = w) (g : W) : g • w ∉ tile := by
  intro hg
  have h1 : (g * h * g⁻¹) • (g • w) = g • w := by
    rw [mul_smul, mul_smul, inv_smul_smul, hw]
  have h2 := eq_one_of_mem_tile hg (by rw [h1]; exact hg)
  exact hne (by simpa using h2)

/-- The lines `x = k/2` are in no copy of the table. -/
theorem notMem_line (k : ℤ) {w : ℍ} (hw : (w : ℂ).re = k / 2) (g : W) : g • w ∉ tile := by
  obtain ⟨t, c1, ht⟩ := exists_W_SL (ModularGroup.T ^ k)
  obtain ⟨j, c2, hj⟩ := exists_W_J
  refine notMem_of_fixed (h := t * j) (fun e => ?_) ?_ g
  · have := congrArg chi e
    rw [chi_mul, c1, c2, chi_one] at this
    norm_num at this
  · rw [mul_smul, hj, ht, UpperHalfPlane.modular_T_zpow_smul]
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_vadd, coe_J_smul]
    apply Complex.ext
    · rw [UpperHalfPlane.coe_re] at hw
      simp
      linarith
    · simp

/-- The circles of radius `1` about the integers are in no copy of the table. -/
theorem notMem_circle (m : ℤ) {w : ℍ} (hw : ((w : ℂ).re - m) ^ 2 + (w : ℂ).im ^ 2 = 1) (g : W) : g • w ∉ tile := by
  obtain ⟨t, c1, ht⟩ := exists_W_SL (ModularGroup.T ^ m)
  obtain ⟨t', c1', ht'⟩ := exists_W_SL (ModularGroup.T ^ (-m))
  obtain ⟨s, c3, hs⟩ := exists_W_SL ModularGroup.S
  obtain ⟨j, c2, hj⟩ := exists_W_J
  refine notMem_of_fixed (h := t * (s * (j * t'))) (fun e => ?_) ?_ g
  · have := congrArg chi e
    rw [chi_mul, chi_mul, chi_mul, c1, c2, c3, c1', chi_one] at this
    norm_num at this
  · rw [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at hw
    rw [mul_smul, mul_smul, mul_smul, ht', hj, hs, ht, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.modular_T_zpow_smul,
      UpperHalfPlane.modular_S_smul]
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_vadd]
    show (((m : ℤ) : ℝ) : ℂ) + (-((J • (((-m : ℤ) : ℝ) +ᵥ w) : ℍ) : ℂ))⁻¹ = w
    rw [coe_J_smul, UpperHalfPlane.coe_vadd, neg_neg]
    have hu : (conj ((((-m : ℤ) : ℝ) : ℂ) + (w : ℂ))) * ((w : ℂ) - m) = 1 := by
      apply Complex.ext
      · simp
        linear_combination hw
      · simp
        ring
    rw [inv_eq_of_mul_eq_one_right hu]
    push_cast
    ring

/-- The point of the table that a cover puts on a wall. -/
theorem exists_wall_point {α β : ℝ} (h : ¬(α = 0 ∧ ∃ m : ℤ, β = m)) : ∃ z ∈ tile, ∀ g : W, g • aff α β z ∉ tile := by
  have he := Real.exp_pos α
  rcases lt_or_ge 0 α with hα | hα
  · -- the image of the table is wider than `1/2`: it meets a line `x = k/2`
    have h1 : 1 < Real.exp α := Real.one_lt_exp_iff.2 hα
    have k1 := Int.lt_floor_add_one (2 * β)
    have k2 := Int.floor_le (2 * β)
    set x : ℝ := (((⌊2 * β⌋ + 1 : ℤ) : ℝ) / 2 - β) / Real.exp α with hx
    have ex : Real.exp α * x = ((⌊2 * β⌋ + 1 : ℤ) : ℝ) / 2 - β := by rw [hx]; field_simp
    have x0 : 0 < x := div_pos (by push_cast; linarith) he
    have x1 : x < 1 / 2 := by
      rw [hx, div_lt_iff₀ he]
      push_cast
      linarith
    refine ⟨⟨⟨x, 1⟩, one_pos⟩, ⟨x0, x1, ?_⟩, fun g => notMem_line (⌊2 * β⌋ + 1) ?_ g⟩
    · show 1 < Complex.normSq ⟨x, 1⟩
      rw [Complex.normSq_mk]
      nlinarith
    · rw [coe_aff]
      simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
      linarith
  · -- the image of the table reaches below the circle of radius `1` about `⌈β⌉`
    have h1 : Real.exp α ≤ 1 := Real.exp_le_one_iff.2 hα
    have k1 := Int.le_ceil β
    have k2 := Int.ceil_lt_add_one β
    set e := Real.exp α with hedef
    set s : ℝ := (⌈β⌉ : ℝ) - β with hs
    have s0 : 0 ≤ s := by linarith
    have s1 : s < 1 := by linarith
    have hK : 0 < s * (1 - s) + (1 - e) * (1 + e - s) := by
      rcases s0.lt_or_eq with s2 | s2
      · have a1 : 0 < s * (1 - s) := mul_pos s2 (by linarith)
        have a2 : 0 ≤ (1 - e) * (1 + e - s) := mul_nonneg (by linarith) (by linarith)
        linarith
      · have a0 : e ≠ 1 := fun e1 => h ⟨(Real.exp_eq_one_iff α).1 e1, ⌈β⌉, by linarith⟩
        have a1 : 0 < 1 - e := by
          have := lt_of_le_of_ne h1 a0
          linarith
        have a2 : 0 < (1 - e) * (1 + e - s) := mul_pos a1 (by linarith)
        rw [← s2] at a2 ⊢
        linarith
    set K := s * (1 - s) + (1 - e) * (1 + e - s) with hKdef
    set δ := min (1 / 4) (K / 4) with hδ
    have d0 : 0 < δ := by positivity
    have d1 : δ ≤ 1 / 4 := min_le_left _ _
    have d2 : δ ≤ K / 4 := min_le_right _ _
    set x : ℝ := 1 / 2 - δ with hx
    have x0 : 0 < x := by linarith
    have x1 : x < 1 / 2 := by linarith
    have b1 : 0 < e * x := mul_pos he x0
    have b2 : e * x < 1 / 2 := by nlinarith
    have hη : 0 < 1 - (e * x - s) ^ 2 := by nlinarith
    set y : ℝ := √(1 - (e * x - s) ^ 2) / e with hy
    have y0 : 0 < y := div_pos (Real.sqrt_pos.2 hη) he
    have ey : (e * y) ^ 2 = 1 - (e * x - s) ^ 2 := by
      rw [hy, mul_div_cancel₀ _ he.ne', Real.sq_sqrt hη.le]
    refine ⟨⟨⟨x, y⟩, y0⟩, ⟨x0, x1, ?_⟩, fun g => notMem_circle ⌈β⌉ ?_ g⟩
    · show 1 < Complex.normSq ⟨x, y⟩
      rw [Complex.normSq_mk]
      have es : e * s ≤ 1 := by nlinarith
      have es0 : 0 ≤ e * s := mul_nonneg he.le s0
      have a1 : e ^ 2 * 1 < e ^ 2 * (x * x + y * y) := by
        have a2 : e ^ 2 * (x * x + y * y) - e ^ 2 = K - 2 * δ * (e * s) := by
          rw [hKdef]
          have : e ^ 2 * (y * y) = 1 - (e * x - s) ^ 2 := by rw [← ey]; ring
          rw [mul_add, this, hx]
          ring
        nlinarith
      exact lt_of_mul_lt_mul_left a1 (by positivity)
    · rw [coe_aff]
      simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im,
        add_zero]
      show (e * x + β - ⌈β⌉) ^ 2 + (e * y) ^ 2 = 1
      rw [ey, hs]
      ring

/-- **For every other `(α, β)` there is a solution that stays in the table and whose cover never does.** It is a constant one, and it
satisfies every hypothesis of `ClassicalLimit`, for every `L`, `T0` and every interval of times. -/
theorem exists_leaves_table {α β : ℝ} (h : ¬(α = 0 ∧ ∃ m : ℤ, β = m)) :
    ∃ P Q lam : Coord 2 → ℝ, (∀ L T0, ClassicalHyp L P Q lam T0) ∧ (∀ τ₀ τ₁, InTable P Q τ₀ τ₁) ∧
      ∀ (c τ₀ τ₁ : ℝ), τ₀ ≤ τ₁ → ¬InTable (coverP P α c) (coverQ Q α β c) τ₀ τ₁ := by
  obtain ⟨z, hz, hw⟩ := exists_wall_point h
  have hpt : ∀ r : Coord 2, gowdyPt (fun _ => -Real.log (z : ℂ).im) (fun _ => (z : ℂ).re) r = z := fun r => by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · rfl
    · show Real.exp (- -Real.log (z : ℂ).im) = (z : ℂ).im
      exact (congrArg Real.exp (neg_neg _)).trans (Real.exp_log z.im_pos)
  refine ⟨fun _ => -Real.log (z : ℂ).im, fun _ => (z : ℂ).re, fun _ => 0, fun L T0 => ?_, fun τ₀ τ₁ => ⟨1, fun τ _ θ => ?_⟩,
    fun c τ₀ τ₁ hτ => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := const_vacuum (-Real.log (z : ℂ).im) (z : ℂ).re 0 T0 L
    exact ⟨a1, fun _ _ => contDiffAt_const, a2, a3, fun _ _ _ => rfl, fun _ _ _ => rfl, a4⟩
  · rw [one_smul, hpt]
    exact hz
  · rintro ⟨g, hg⟩
    have := hg τ₀ ⟨le_rfl, hτ⟩ 0
    rw [gowdyPt_cover_aff, hpt] at this
    exact hw g this

/-- **The covers that keep the hypothesis about the table are exactly those with `α = 0` and `β` an integer.** -/
theorem table_cover_iff (α β c L T0 : ℝ) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) :
    (∀ P Q lam : Coord 2 → ℝ, ClassicalHyp L P Q lam T0 → InTable P Q τ₀ τ₁ →
      InTable (coverP P α c) (coverQ Q α β c) (τ₀ - c) (τ₁ - c)) ↔ α = 0 ∧ ∃ m : ℤ, β = m := by
  constructor
  · intro H
    by_contra h
    obtain ⟨P, Q, lam, h1, h2, h3⟩ := exists_leaves_table h
    exact h3 c (τ₀ - c) (τ₁ - c) (by linarith) (H P Q lam (h1 L T0) (h2 τ₀ τ₁))
  · rintro ⟨rfl, m, rfl⟩ P Q lam _ h
    exact inTable_cover h m c

/-- **Among the listed covers `(a, b, d)`, `b < d`, only the scalings `a = d`, `b = 0` keep the table.** -/
theorem table_degree_iff {a d b : ℕ} (ha : 0 < a) (hd : 0 < d) (hb : b < d) (L T0 : ℝ) {τ₀ τ₁ : ℝ} (hτ : τ₀ ≤ τ₁) :
    (∀ P Q lam : Coord 2 → ℝ, ClassicalHyp L P Q lam T0 → InTable P Q τ₀ τ₁ →
      InTable (degP P a d) (degQ Q a d b) (τ₀ - Real.log ((a : ℝ) * d)) (τ₁ - Real.log ((a : ℝ) * d))) ↔ a = d ∧ b = 0 := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.2 ha
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 hd
  refine (table_cover_iff (Real.log ((a : ℝ) / d)) ((b : ℝ) / d) (Real.log ((a : ℝ) * d)) L T0 hτ).trans ⟨?_, ?_⟩
  · rintro ⟨h1, m, h2⟩
    constructor
    · have h3 := congrArg Real.exp h1
      rw [Real.exp_log (div_pos ha0 hd0), Real.exp_zero, div_eq_one_iff_eq hd0.ne'] at h3
      exact_mod_cast h3
    · have h3 : (b : ℝ) / d < 1 := (div_lt_one hd0).2 (by exact_mod_cast hb)
      have h4 : (0 : ℝ) ≤ (b : ℝ) / d := by positivity
      rw [h2] at h3 h4
      have h5 : m < 1 := by exact_mod_cast h3
      have h6 : 0 ≤ m := by exact_mod_cast h4
      have h7 : m = 0 := by omega
      rw [h7, Int.cast_zero, div_eq_zero_iff] at h2
      exact_mod_cast h2.resolve_right hd0.ne'
  · rintro ⟨rfl, rfl⟩
    exact ⟨by rw [div_self ha0.ne', Real.log_one], 0, by simp⟩

/-! ## 6. The integral of the limit -/

/-- The test function `θ ↦ h(e^(−c) θ)` on the circle `e^c` times as long. -/
def dilTest {L : ℝ} (c : ℝ) (h : Test L) : Test (Real.exp c * L) :=
  ⟨fun θ => h.1 (Real.exp (-c) * θ), h.2.1.comp (contDiff_const.mul contDiff_id), fun θ => by
    have e1 : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
    show h.1 (Real.exp (-c) * (θ + Real.exp c * L)) = h.1 (Real.exp (-c) * θ)
    rw [show Real.exp (-c) * (θ + Real.exp c * L) = Real.exp (-c) * θ + L by linear_combination L * e1, h.2.2]⟩

theorem dilTest_apply {L : ℝ} (c : ℝ) (h : Test L) (θ : ℝ) : (dilTest c h).1 θ = h.1 (Real.exp (-c) * θ) := rfl

/-- **The classical side of the limit for the cover**, in terms of the original solution, for any function `F` of the shape. -/
theorem integral_cover {L : ℝ} (h : Test L) (F : ℍ → ℝ) (P Q : Coord 2 → ℝ) (α β c τ : ℝ) :
    ∫ θ in (0 : ℝ)..Real.exp c * L, (dilTest c h).1 θ * F (gowdyPt (coverP P α c) (coverQ Q α β c) (pt τ θ)) =
      Real.exp c * ∫ θ in (0 : ℝ)..L, h.1 θ * F (aff α β (gowdyPt P Q (pt (τ + c) θ))) := by
  have e1 : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
  have key := intervalIntegral.integral_comp_mul_left (a := 0) (b := Real.exp c * L)
    (fun θ => h.1 θ * F (aff α β (gowdyPt P Q (pt (τ + c) θ)))) (Real.exp_pos (-c)).ne'
  rw [mul_zero, ← mul_assoc, e1, one_mul, ← Real.exp_neg, neg_neg, smul_eq_mul] at key
  rw [← key]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  show h.1 (Real.exp (-c) * θ) * F (gowdyPt (coverP P α c) (coverQ Q α β c) (pt τ θ)) = _
  rw [gowdyPt_cover_aff, zoom_pt]

/-- An observable does not see an integer translation. -/
theorem obs_translate (f : Obs) (m : ℤ) (z : ℍ) : f.1 (aff 0 m z) = f.1 z := by
  obtain ⟨t, ht⟩ := exists_W_translate m
  rw [← ht, f.2]

/-- **The lattice field smeared on the cover is `e^c` times that of the original circle**: the same factor on the lattice side. -/
theorem smear_cover {L : ℝ} (A : ℕ → ℕ → Obs) (n v : ℕ) (c : ℝ) (h : Test L) :
    smear (Real.exp c * L) A n v (dilTest c h) = smear L A n v (Real.exp c • h) := by
  have e1 : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
  ext z
  rw [smear_apply, smear_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dilTest_apply, show (Real.exp c • h).1 ((i : ℝ) * (L / (n + 1))) = Real.exp c * h.1 ((i : ℝ) * (L / (n + 1))) from rfl,
    show Real.exp (-c) * ((i : ℝ) * (Real.exp c * L / (n + 1))) = (i : ℝ) * (L / (n + 1)) by
      linear_combination ((i : ℝ) * (L / (n + 1))) * e1]
  ring

/-- **The Heisenberg field of the cover.** With the evolution `V (τ + c) (σ + c)` and the insertions `A (τ + c)` the field at the time `τ`
smeared with `h(e^(−c) ·)` on the circle `e^c L` is the field of the original theory at the time `τ + c` smeared with `e^c h`,
conjugated by the evolution between the two reference times `0` and `c`. -/
theorem latField_cover {κ : Type*} {T : WaveSystem κ} {L : ℝ} {g k : ℕ → ℝ → ℝ} {n : ℕ}
    {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L g k n V) (A : ℝ → ℕ → ℕ → Obs) (c τ : ℝ) (v : ℕ)
    (h : Test L) (x : HN (n + 1)) :
    latField (Real.exp c * L) n (fun t => A (t + c)) (fun t s => V (t + c) (s + c)) (τ, v, dilTest c h) x =
      V c 0 (latField L n A V (τ + c, v, Real.exp c • h) (V 0 c x)) := by
  have e1 : ∀ y, V c 0 (V 0 (τ + c) y) = V c (τ + c) y := fun y =>
    congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) (hV.comp (τ + c) 0 c)
  have e2 : V (τ + c) 0 (V 0 c x) = V (τ + c) c x :=
    congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S x) (hV.comp c 0 (τ + c))
  simp only [latField, smear_cover, zero_add, e1, e2]

theorem continuous_gowdyPt_theta {P Q : Coord 2 → ℝ} {T0 τ : ℝ} (hP : ∀ r ∈ late T0, ContinuousAt P r)
    (hQ : ∀ r ∈ late T0, ContinuousAt Q r) (hτ : T0 < τ) : Continuous fun θ => gowdyPt P Q (pt τ θ) := by
  have hpt : Continuous fun θ : ℝ => pt τ θ := by
    refine continuous_pi fun i => ?_
    revert i
    rw [Fin.forall_fin_two]
    exact ⟨continuous_const, continuous_id⟩
  have cP : Continuous fun θ => P (pt τ θ) := continuous_iff_continuousAt.2 fun θ =>
    ContinuousAt.comp (f := fun θ => pt τ θ) (hP (pt τ θ) hτ) hpt.continuousAt
  have cQ : Continuous fun θ => Q (pt τ θ) := continuous_iff_continuousAt.2 fun θ =>
    ContinuousAt.comp (f := fun θ => pt τ θ) (hQ (pt τ θ) hτ) hpt.continuousAt
  rw [UpperHalfPlane.isEmbedding_coe.continuous_iff]
  exact Complex.equivRealProdCLM.symm.continuous.comp (cQ.prodMk (Real.continuous_exp.comp cP.neg))

/-- **The Hecke operator on the classical side.** The sum over the covers of degree `n` of the integrals of an observable `f` along the
cover is `n` times the integral of `heckeObs n f` along the original solution, `log n` later. -/
theorem integral_hecke {L T0 : ℝ} {P Q lam : Coord 2 → ℝ} (hyp : ClassicalHyp L P Q lam T0) (h : Test L) (f : Obs) {n : ℕ}
    (hn : 0 < n) {τ : ℝ} (hτ : T0 - Real.log n < τ) :
    ∑ x ∈ n.divisorsAntidiagonal, ∑ b ∈ Finset.range x.2, ∫ θ in (0 : ℝ)..Real.exp (Real.log n) * L,
        (dilTest (Real.log n) h).1 θ * f.1 (gowdyPt (degP P x.1 x.2) (degQ Q x.1 x.2 (b : ℝ)) (pt τ θ)) =
      n * ∫ θ in (0 : ℝ)..L, h.1 θ * (heckeObs n f).1 (gowdyPt P Q (pt (τ + Real.log n) θ)) := by
  have hz := continuous_gowdyPt_theta (fun r hr => (hyp.smP r hr).continuousAt) (fun r hr => (hyp.smP' r hr).continuousAt)
    (show T0 < τ + Real.log n by linarith)
  have e0 : ∀ x ∈ n.divisorsAntidiagonal, (x.1 : ℝ) * (x.2 : ℝ) = (n : ℝ) := fun x hx => by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.1 hx).1
  have e1 : ∀ x ∈ n.divisorsAntidiagonal, ∀ b ∈ Finset.range x.2, ∫ θ in (0 : ℝ)..Real.exp (Real.log n) * L,
      (dilTest (Real.log n) h).1 θ * f.1 (gowdyPt (degP P x.1 x.2) (degQ Q x.1 x.2 (b : ℝ)) (pt τ θ)) =
        n * ∫ θ in (0 : ℝ)..L, h.1 θ * f.1 (gen x.1.toPNat' x.2.toPNat' (b : ℤ) (gowdyPt P Q (pt (τ + Real.log n) θ))) := by
    intro x hx b _
    obtain ⟨ha, hd⟩ := dA_pos hx
    have hdc : (x.2 : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    unfold degP degQ
    rw [e0 x hx, integral_cover h (fun z => f.1 z), Real.exp_log (Nat.cast_pos.2 hn)]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    show h.1 θ * f.1 _ = h.1 θ * f.1 _
    congr 2
    symm
    apply gen_ext
    rw [coe_aff, Real.exp_log (div_pos (Nat.cast_pos.2 ha) (Nat.cast_pos.2 hd)), PNat.toPNat'_coe ha, PNat.toPNat'_coe hd]
    push_cast
    field_simp
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl (e1 x hx)]
  simp_rw [← Finset.mul_sum]
  congr 1
  have hi : ∀ (x : ℕ × ℕ) (b : ℕ), IntervalIntegrable (fun θ => h.1 θ * f.1 (gen x.1.toPNat' x.2.toPNat' (b : ℤ)
      (gowdyPt P Q (pt (τ + Real.log n) θ)))) volume 0 L := fun x b =>
    (h.2.1.continuous.mul (f.1.continuous.comp ((continuous_gen _ _ _).comp hz))).intervalIntegrable _ _
  rw [Finset.sum_congr rfl fun x _ => (intervalIntegral.integral_finsetSum fun b _ => hi x b).symm,
    ← intervalIntegral.integral_finsetSum fun x _ => ?_]
  · refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [heckeObs_apply, Finset.mul_sum]
  · refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_finsetSum _ fun b _ => h.2.1.continuous.mul (f.1.continuous.comp ((continuous_gen _ _ _).comp hz))

/-- **The classical limit on the circle `e^c L` follows the solutions of the circle `L`.** If `ClassicalLimit` holds on the circle of length
`e^c L`, then for every solution on the circle of length `L` that stays in one copy of the table between `τ₀` and `τ₁` there are states
of the fields on the longer circle whose exponentials at the time `τ − c`, smeared with `h(e^(−c) ·)`, tend to
`e^{i e^c ∫ h(θ) f_v(z(τ, θ)) dθ}`. -/
theorem classicalLimit_cover {L c : ℝ} (hL : 0 < L) {f : ℕ → Obs} {G : ℝ → GowdyField (Real.exp c * L)}
    (H : ClassicalLimit (Real.exp c * L) f G) {P Q lam : Coord 2 → ℝ} {T0 τ₀ τ₁ : ℝ} (hyp : ClassicalHyp L P Q lam T0)
    (h0 : T0 < τ₀) (hW : InTable P Q τ₀ τ₁) :
    ∃ x : ∀ ħ, (G ħ).H 0, (∀ ħ, 0 < ħ → ‖x ħ‖ = 1) ∧ ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L),
      Tendsto (fun ħ => ⟪x ħ, (G ħ).W (τ - c) v (dilTest c h) (x ħ)⟫_ℂ) (𝓝[>] 0)
        (𝓝 (Complex.exp (((Real.exp c * ∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P Q (pt τ θ)) : ℝ) : ℂ) * Complex.I))) := by
  have hc := classicalHyp_cover hL hyp 0 ((0 : ℤ) : ℝ) c
  obtain ⟨x, hx, hlim⟩ := H _ _ _ (T0 - c) (τ₀ - c) (τ₁ - c) hc.smP hc.smP' hc.smL hc.perP hc.perP' hc.perL hc.vac (by linarith)
    (inTable_cover hW 0 c)
  refine ⟨x, hx, fun τ hτ v h => ?_⟩
  have h1 := hlim (τ - c) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ v (dilTest c h)
  rw [integral_cover h (fun z => (f v).1 z), sub_add_cancel] at h1
  simpa only [obs_translate] using h1

end RH.GravityLaw.CoverPlanck
