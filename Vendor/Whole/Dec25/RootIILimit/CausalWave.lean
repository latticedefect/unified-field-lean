import Vendor.Whole.Dec25.RootIILimit.CausalLocal
import Vendor.Whole.Dec24.GravityLaw.Root.Wave
import Vendor.Whole.Dec24.GravityLaw.Root.SkewOde
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The linear Gowdy lattice has no signal outside the light cone of the Gowdy metric, uniformly in the number of points

The linear analogue of the wave map is `φ'' = e^{−2τ} φ_θθ`: the equation of the polarised Gowdy metrics (`Q = 0`), the table replaced by a line. On `n + 1` points at the spacing `L/(n+1)` it is
`φ_j'' = e^{−2τ} ((n+1)/L)² (φ_{j+1} − 2 φ_j + φ_{j−1})`. In the usual quantisation of the linear lattice (not built here: the theorems below are about the solutions) the commutator of the field at `(τ, h)` with the field at `(σ, k)` is a number, `i` times
`∑_j a h(x_j) φ_j(τ)`, with `φ` the solution that starts at the time `σ` from `φ = 0`, `φ' = k`.

* `energy_le`: for weights `q_j ≥ 0` that change little from a point to the next, the weighted energy `∑ (q_j φ_j')² + e^{−2t} ∑ q_j q_{j+1} δ_j²` grows from `σ` to `t` by at most the factor
  `exp (2 ((n+1)/L) S (e^{−σ} − e^{−t}))`. The integral of the lapse, the cone of the metric, comes out by itself.
* `velocity_le`: with `q_j = e^{λ·dist(x_j, supp k)}`: the smeared velocity squared is at most `(L M M')² exp (−2 λ d + 2 s_n(λ) (e^{−σ} − e^{−t}))`, where `s_n(λ) = (2(n+1)/L) sinh (λL/2(n+1)) → λ`.
* **`linear_causal`**: so for `Apart h k (GowdyField.cone τ σ)` the commutator function tends to `0` as `n → ∞`: at finite `n` it is not `0`, and in the limit there is no signal outside the Gowdy cone (one-sided: that no smaller cone works is not proved here; found by an independent check, 2026-12-25), for all
  times `σ ≤ τ`, uniformly in the lattices. `exists_linear`: the solutions exist, so the statement is about something.

This is the bound in terms of gradients: it uses the energy of the solution, not the size of the coupling, and the speed is that of the metric. What is linear in it is the equation: for a coupling
`d(z_j, z_{j+1})²` the equation of the commutator has the second derivatives of `d²` along the evolved configuration as coefficients, which are operators.

Used by name: `step_circle` (`CausalLocal.lean`), `Apart`, `circDist` (`ManyPoints/Clauses.lean`), `GowdyField.cone` (`Root/Wave.lean`), `ret`, `ret_lipschitz`, `norm_ret_le`, `ret_of_le` (`Root/SkewOde.lean`).
New: the statements above. The free field of `ManyPoints/FreeSpeed.lean` is the continuum, with a time-independent Hamiltonian; no lattice enters there.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set Filter RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology

/-! ## 1. The energy with weights -/

/-- **The linear Gowdy wave equation on `n + 1` points of a circle of length `L`**, on the times `[σ, τ]`: `p = φ'`. -/
def IsLinearWave (L : ℝ) (n : ℕ) (σ τ : ℝ) (φ p : ℝ → Fin (n + 1) → ℝ) : Prop := ∀ t ∈ Icc σ τ, ∀ j,
  HasDerivWithinAt (fun t => φ t j) (p t j) (Icc σ τ) t ∧
  HasDerivWithinAt (fun t => p t j) (Real.exp (-t) ^ 2 * (((n : ℝ) + 1) / L) ^ 2 * (φ t (finRotate (n + 1) j) - 2 * φ t j + φ t ((finRotate (n + 1)).symm j))) (Icc σ τ) t

section energy

variable {L : ℝ} {n : ℕ} {σ τ : ℝ} {φ p : ℝ → Fin (n + 1) → ℝ}

/-- The slope from the point `j` to the next. -/
def slopeAt (L : ℝ) (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℝ := ((n : ℝ) + 1) / L * (x (finRotate (n + 1) j) - x j)

/-- The energy with the weights `q`. -/
def wEnergy (L : ℝ) (q : Fin (n + 1) → ℝ) (φ p : ℝ → Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ j, ((q j * p t j) ^ 2 + Real.exp (-t) ^ 2 * (q j * q (finRotate (n + 1) j) * slopeAt L (φ t) j ^ 2))

/-- One term: the flux through a bond is paid by the energy at the bond. -/
theorem flux_le {N S u q q' δ P P' : ℝ} (hN : 0 ≤ N) (hS : 0 ≤ S) (hu : 0 ≤ u) (hq : 0 ≤ q) (hq' : 0 ≤ q') (h : (q - q') ^ 2 ≤ S ^ 2 * (q * q')) :
    2 * u ^ 2 * N * δ * (q - q') * (P + P') ≤ N * S * u * (2 * (u ^ 2 * (q * q' * δ ^ 2)) + P ^ 2 + P' ^ 2) := by
  set W := u ^ 2 * (q * q' * δ ^ 2) with hW
  have hW0 : 0 ≤ W := by positivity
  set Y := u * δ * (q - q') with hY
  have h1 : Y ^ 2 ≤ S ^ 2 * W := by
    have : Y ^ 2 = (u * δ) ^ 2 * (q - q') ^ 2 := by rw [hY]; ring
    rw [this]
    calc _ ≤ (u * δ) ^ 2 * (S ^ 2 * (q * q')) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by rw [hW]; ring
  have h2 : ∀ R : ℝ, 2 * Y * R ≤ S * (W + R ^ 2) := fun R => by
    refine le_trans (le_abs_self _) (abs_le_of_sq_le_sq ?_ (by positivity))
    have h3 : (2 * Y * R) ^ 2 ≤ 4 * (S ^ 2 * W) * R ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg R)
      nlinarith
    have h4 : 0 ≤ S ^ 2 * (W - R ^ 2) ^ 2 := by positivity
    nlinarith
  have h5 := h2 P
  have h6 := h2 P'
  have h7 : 0 ≤ u * N := by positivity
  have h8 := mul_le_mul_of_nonneg_left (add_le_add h5 h6) h7
  calc _ = u * N * (2 * Y * P + 2 * Y * P') := by rw [hY]; ring
    _ ≤ _ := h8
    _ = _ := by ring

/-- **The weighted energy grows no faster than the light cone of the metric.** -/
theorem energy_le (hL : 0 < L) (hw : IsLinearWave L n σ τ φ p) {q : Fin (n + 1) → ℝ} {S : ℝ} (hS : 0 ≤ S) (hq : ∀ j, 0 ≤ q j)
    (h : ∀ j, (q j - q (finRotate (n + 1) j)) ^ 2 ≤ S ^ 2 * (q j * q (finRotate (n + 1) j))) {t : ℝ} (ht : t ∈ Icc σ τ) :
    wEnergy L q φ p t ≤ wEnergy L q φ p σ * Real.exp (2 * ((n + 1) / L * S) * (Real.exp (-σ) - Real.exp (-t))) := by
  set N : ℝ := ((n : ℝ) + 1) / L with hN
  have hN0 : 0 < N := by positivity
  set ρ := finRotate (n + 1) with hρ
  set E' : ℝ → ℝ := fun t => ∑ j, (2 * (q j * p t j) * (q j * (Real.exp (-t) ^ 2 * N ^ 2 * (φ t (ρ j) - 2 * φ t j + φ t (ρ.symm j)))) +
    (2 * Real.exp (-t) * -Real.exp (-t) * (q j * q (ρ j) * slopeAt L (φ t) j ^ 2) + Real.exp (-t) ^ 2 * (q j * q (ρ j) * (2 * slopeAt L (φ t) j * (N * (p t (ρ j) - p t j)))))) with hE'
  have he : ∀ t, HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := fun t => ((hasDerivAt_id t).neg.exp).congr_deriv (by simp)
  have hd : ∀ t ∈ Icc σ τ, HasDerivWithinAt (wEnergy L q φ p) (E' t) (Icc σ τ) t := fun t ht => by
    refine HasDerivWithinAt.fun_sum fun j _ => ?_
    have a := (((hw t ht j).2.const_mul (q j)).pow 2)
    have b := (((hw t ht (ρ j)).1.sub (hw t ht j).1).const_mul N).pow 2
    have c := ((he t).hasDerivWithinAt (s := Icc σ τ)).pow 2
    refine (a.add (c.mul (b.const_mul (q j * q (ρ j))))).congr_deriv ?_
    simp only [slopeAt, Pi.sub_apply, Pi.pow_apply]
    push_cast
    ring
  have hle : ∀ t, E' t ≤ 2 * (N * S) * Real.exp (-t) * wEnergy L q φ p t := fun t => by
    set u := Real.exp (-t) with hu
    have hu0 : 0 < u := Real.exp_pos _
    -- summation by parts
    have e1 : ∑ j, 2 * u ^ 2 * N * (q j ^ 2 * p t j) * slopeAt L (φ t) (ρ.symm j) = ∑ j, 2 * u ^ 2 * N * (q (ρ j) ^ 2 * p t (ρ j)) * slopeAt L (φ t) j := by
      rw [← Equiv.sum_comp ρ]
      simp only [Equiv.symm_apply_apply]
    have e2 : ∀ j, N ^ 2 * (φ t (ρ j) - 2 * φ t j + φ t (ρ.symm j)) = N * (slopeAt L (φ t) j - slopeAt L (φ t) (ρ.symm j)) := fun j => by
      simp only [slopeAt]
      rw [show finRotate (n + 1) (ρ.symm j) = j from ρ.apply_symm_apply j, ← hN]
      ring
    have e3 : E' t = ∑ j, (2 * u ^ 2 * N * slopeAt L (φ t) j * (q j - q (ρ j)) * (q j * p t j + q (ρ j) * p t (ρ j)) -
        2 * u ^ 2 * (q j * q (ρ j) * slopeAt L (φ t) j ^ 2)) := by
      have e4 : E' t = ∑ j, (2 * u ^ 2 * N * (q j ^ 2 * p t j) * slopeAt L (φ t) j + u ^ 2 * (q j * q (ρ j) * (2 * slopeAt L (φ t) j * (N * (p t (ρ j) - p t j)))) -
          2 * u ^ 2 * (q j * q (ρ j) * slopeAt L (φ t) j ^ 2)) - ∑ j, 2 * u ^ 2 * N * (q j ^ 2 * p t j) * slopeAt L (φ t) (ρ.symm j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        linear_combination (2 * (q j * p t j) * q j * u ^ 2) * e2 j
      rw [e4, e1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have e5 : ∑ j, (q (ρ j) * p t (ρ j)) ^ 2 = ∑ j, (q j * p t j) ^ 2 := Equiv.sum_comp ρ fun j => (q j * p t j) ^ 2
    calc E' t ≤ ∑ j, N * S * u * (2 * (u ^ 2 * (q j * q (ρ j) * slopeAt L (φ t) j ^ 2)) + (q j * p t j) ^ 2 + (q (ρ j) * p t (ρ j)) ^ 2) := by
          rw [e3]
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 := flux_le (δ := slopeAt L (φ t) j) (P := q j * p t j) (P' := q (ρ j) * p t (ρ j)) hN0.le hS hu0.le (hq j) (hq (ρ j)) (h j)
          have h2 : 0 ≤ 2 * u ^ 2 * (q j * q (ρ j) * slopeAt L (φ t) j ^ 2) := by have := hq j; have := hq (ρ j); positivity
          linarith
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, e5, wEnergy, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
  -- the energy times the opposite exponential decreases
  set c := 2 * (N * S) with hc
  have hg : ∀ t ∈ Icc σ τ, HasDerivWithinAt (fun t => wEnergy L q φ p t * Real.exp (c * Real.exp (-t)))
      ((E' t - c * Real.exp (-t) * wEnergy L q φ p t) * Real.exp (c * Real.exp (-t))) (Icc σ τ) t := fun t ht => by
    refine ((hd t ht).mul ((((he t).const_mul c).exp).hasDerivWithinAt)).congr_deriv ?_
    ring
  have hanti : AntitoneOn (fun t => wEnergy L q φ p t * Real.exp (c * Real.exp (-t))) (Icc σ τ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc σ τ) (fun t ht => (hg t ht).continuousWithinAt)
      (fun t ht => (hg t (interior_subset ht)).mono interior_subset) fun t _ => ?_
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hle t)) (Real.exp_pos _).le
  have h1 := hanti (left_mem_Icc.2 (ht.1.trans ht.2)) ht ht.1
  beta_reduce at h1
  rw [← le_div_iff₀ (Real.exp_pos _), mul_div_assoc, ← Real.exp_sub, ← mul_sub] at h1
  exact h1

end energy

/-! ## 2. Weights that grow with the distance from a support -/

section weights

variable {L : ℝ}

/-- `exp` of close numbers. -/
theorem exp_sub_sq_le {x y a : ℝ} (h : |x - y| ≤ a) :
    (Real.exp x - Real.exp y) ^ 2 ≤ (2 * Real.sinh (a / 2)) ^ 2 * (Real.exp x * Real.exp y) := by
  have e1 : Real.exp x - Real.exp y = Real.exp ((x + y) / 2) * (2 * Real.sinh ((x - y) / 2)) := by
    rw [Real.sinh_eq, show Real.exp x = Real.exp ((x + y) / 2) * Real.exp ((x - y) / 2) by rw [← Real.exp_add]; congr 1; ring,
      show Real.exp y = Real.exp ((x + y) / 2) * Real.exp (-((x - y) / 2)) by rw [← Real.exp_add]; congr 1; ring]
    ring
  have e2 : Real.exp x * Real.exp y = Real.exp ((x + y) / 2) ^ 2 := by rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h1 : Real.sinh ((x - y) / 2) ^ 2 ≤ Real.sinh (a / 2) ^ 2 := by
    refine sq_le_sq' ?_ ?_
    · rw [← Real.sinh_neg]; exact Real.sinh_le_sinh.2 (by linarith [neg_abs_le (x - y)])
    · exact Real.sinh_le_sinh.2 (by linarith [le_abs_self (x - y)])
  rw [e1, e2, mul_pow, mul_pow, mul_pow]
  nlinarith [sq_nonneg (Real.exp ((x + y) / 2))]

/-- The support of a test function on the circle. -/
def suppC (k : Test L) : Set (AddCircle L) := {x | ∃ y : ℝ, (y : AddCircle L) = x ∧ k.1 y ≠ 0}

/-- The distance of the point number `j` from the support. -/
def farD (L : ℝ) (n : ℕ) (k : Test L) (j : Fin (n + 1)) : ℝ := Metric.infDist ((j * (L / (n + 1)) : ℝ) : AddCircle L) (suppC k)

theorem farD_step (hL : 0 < L) (n : ℕ) (k : Test L) (j : Fin (n + 1)) : |farD L n k j - farD L n k (finRotate (n + 1) j)| ≤ L / (n + 1) := by
  have h0 : 0 < L / ((n : ℝ) + 1) := by positivity
  have h1 : dist ((j * (L / (n + 1)) : ℝ) : AddCircle L) (((finRotate (n + 1) j : ℕ) * (L / (n + 1)) : ℝ) : AddCircle L) ≤ L / (n + 1) := by
    rw [step_circle, dist_eq_norm, sub_add_cancel_left, norm_neg]
    have := QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L) (m := L / ((n : ℝ) + 1))
    rwa [Real.norm_eq_abs, abs_of_pos h0] at this
  rw [abs_le]
  have h2 := Metric.infDist_le_infDist_add_dist (s := suppC k) (x := ((j * (L / (n + 1)) : ℝ) : AddCircle L)) (y := (((finRotate (n + 1) j : ℕ) * (L / (n + 1)) : ℝ) : AddCircle L))
  have h3 := Metric.infDist_le_infDist_add_dist (s := suppC k) (y := ((j * (L / (n + 1)) : ℝ) : AddCircle L)) (x := (((finRotate (n + 1) j : ℕ) * (L / (n + 1)) : ℝ) : AddCircle L))
  rw [dist_comm] at h3
  unfold farD
  constructor <;> linarith

theorem farD_zero (n : ℕ) (k : Test L) {j : Fin (n + 1)} (h : k.1 (j * (L / (n + 1))) ≠ 0) : farD L n k j = 0 :=
  Metric.infDist_zero_of_mem ⟨_, rfl, h⟩

theorem farD_ge (n : ℕ) {h k : Test L} {d : ℝ} (hA : Apart h k d) (hk : ∃ y, k.1 y ≠ 0) {j : Fin (n + 1)} (hj : h.1 (j * (L / (n + 1))) ≠ 0) : d ≤ farD L n k j := by
  obtain ⟨y, hy⟩ := hk
  have hne : (suppC k).Nonempty := ⟨(y : AddCircle L), y, rfl, hy⟩
  refine (Metric.le_infDist hne).2 ?_
  rintro _ ⟨z, rfl, hz⟩
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact (hA _ _ hj hz).le

end weights

/-! ## 3. The smeared velocity and the limit -/

section causal

variable {L : ℝ} {n : ℕ} {σ τ : ℝ} {φ p : ℝ → Fin (n + 1) → ℝ}

/-- The smeared value `∑_j a h(x_j) x_j`, `a = L/(n+1)`. -/
def smearR (L : ℝ) (h : Test L) (x : Fin (n + 1) → ℝ) : ℝ := ∑ j : Fin (n + 1), L / (n + 1) * h.1 (j * (L / (n + 1))) * x j

/-- The growth `s_n(λ) = 2 ((n+1)/L) sinh (λ L / 2(n+1))`. -/
def growth (L lam : ℝ) (n : ℕ) : ℝ := (n + 1) / L * (2 * Real.sinh (lam * (L / (n + 1)) / 2))

/-- **The smeared velocity outside the cone is small**, for every `lam ≥ 0`. -/
theorem velocity_le (hL : 0 < L) (hw : IsLinearWave L n σ τ φ p) {h k : Test L} {d M M' lam : ℝ} (hlam : 0 ≤ lam) (hA : Apart h k d) (hM : ∀ x, |h.1 x| ≤ M) (hM' : ∀ x, |k.1 x| ≤ M')
    (h0 : ∀ j, φ σ j = 0) (h1 : ∀ j, p σ j = k.1 (j * (L / (n + 1)))) {t : ℝ} (ht : t ∈ Icc σ τ) :
    smearR L h (p t) ^ 2 ≤ (L * M * M') ^ 2 * Real.exp (-2 * lam * d + 2 * growth L lam n * (Real.exp (-σ) - Real.exp (-t))) := by
  set a : ℝ := L / (n + 1) with ha
  have ha0 : 0 < a := by positivity
  have hna : ((n : ℝ) + 1) * a = L := by rw [ha]; field_simp
  set q : Fin (n + 1) → ℝ := fun j => Real.exp (lam * farD L n k j) with hq
  have key := energy_le hL hw (q := q) (S := 2 * Real.sinh (lam * a / 2)) (mul_nonneg two_pos.le (Real.sinh_nonneg_iff.2 (by positivity))) (fun j => (Real.exp_pos _).le)
    (fun j => exp_sub_sq_le (by rw [← mul_sub, abs_mul, abs_of_nonneg hlam]; exact mul_le_mul_of_nonneg_left (farD_step hL n k j) hlam)) ht
  -- the energy at the start
  have e0 : a * wEnergy L q φ p σ ≤ L * M' ^ 2 := by
    have e1 : ∀ j, (q j * p σ j) ^ 2 + Real.exp (-σ) ^ 2 * (q j * q (finRotate (n + 1) j) * slopeAt L (φ σ) j ^ 2) ≤ M' ^ 2 := fun j => by
      rw [slopeAt, h0, h0, h1]
      by_cases hj : k.1 (j * (L / (n + 1))) = 0
      · rw [hj]
        have := sq_nonneg M'
        simpa using this
      · rw [hq]
        beta_reduce
        rw [farD_zero n k hj, mul_zero, Real.exp_zero, one_mul, sub_self, mul_zero, ← sq_abs]
        have := hM' (j * (L / (n + 1)))
        have h2 := pow_le_pow_left₀ (abs_nonneg _) this 2
        simpa using h2
    calc a * wEnergy L q φ p σ ≤ a * ∑ _j : Fin (n + 1), M' ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => e1 j) ha0.le
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; linear_combination M' ^ 2 * hna
  -- on the support of `h` the weight is large
  set G := Real.exp (2 * growth L lam n * (Real.exp (-σ) - Real.exp (-t))) with hG
  have e2 : ∑ j : Fin (n + 1), a * (if h.1 (j * a) = 0 then 0 else p t j) ^ 2 ≤ Real.exp (-2 * lam * d) * (L * M' ^ 2 * G) := by
    by_cases hk : ∃ y, k.1 y ≠ 0
    · have e3 : ∀ j : Fin (n + 1), (if h.1 (j * a) = 0 then 0 else p t j) ^ 2 ≤ Real.exp (-2 * lam * d) * (q j * p t j) ^ 2 := fun j => by
        split_ifs with hj
        · rw [zero_pow two_ne_zero]
          exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
        · have h2 := farD_ge n hA hk hj
          rw [mul_pow, ← mul_assoc]
          refine le_mul_of_one_le_left (sq_nonneg _) ?_
          rw [hq]
          beta_reduce
          rw [← Real.exp_nat_mul, ← Real.exp_add, Real.one_le_exp_iff]
          push_cast
          nlinarith
      have e4 : ∑ j, (q j * p t j) ^ 2 ≤ wEnergy L q φ p t := Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (by positivity)
      calc _ ≤ ∑ j : Fin (n + 1), a * (Real.exp (-2 * lam * d) * (q j * p t j) ^ 2) := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (e3 j) ha0.le
        _ = Real.exp (-2 * lam * d) * (a * ∑ j, (q j * p t j) ^ 2) := by rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
        _ ≤ Real.exp (-2 * lam * d) * (a * (wEnergy L q φ p σ * G)) := by gcongr; exact e4.trans key
        _ = Real.exp (-2 * lam * d) * (a * wEnergy L q φ p σ * G) := by ring
        _ ≤ _ := by gcongr
    · -- nothing starts, nothing arrives
      push Not at hk
      have e3 : wEnergy L q φ p σ = 0 := Finset.sum_eq_zero fun j _ => by rw [slopeAt, h0, h0, h1, hk]; simp
      rw [e3, zero_mul] at key
      have e4 : ∑ j, (q j * p t j) ^ 2 ≤ 0 := (Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (by positivity)).trans key
      have e5 : ∀ j, p t j = 0 := fun j => by
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (q j * p t j)).1 (le_antisymm e4 (Finset.sum_nonneg fun j _ => sq_nonneg _)) j (Finset.mem_univ j)
        exact (mul_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)).resolve_left (Real.exp_pos _).ne'
      simp only [e5, ite_self]
      have : 0 ≤ Real.exp (-2 * lam * d) * (L * M' ^ 2 * G) := by positivity
      simpa using this
  have e6 : smearR L h (p t) = ∑ j : Fin (n + 1), (√a * h.1 (j * a)) * (√a * if h.1 (j * a) = 0 then 0 else p t j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [show h.1 (j * (L / (n + 1))) = 0 from hj]; ring
    · calc _ = a * h.1 (j * a) * p t j := rfl
        _ = (√a * √a) * h.1 (j * a) * p t j := by rw [Real.mul_self_sqrt ha0.le]
        _ = _ := by ring
  have e7 : ∑ j : Fin (n + 1), (√a * h.1 (j * a)) ^ 2 ≤ L * M ^ 2 := by
    calc _ ≤ ∑ _j : Fin (n + 1), a * M ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [mul_pow, Real.sq_sqrt ha0.le, ← sq_abs (h.1 _)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hM _) 2) ha0.le
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; linear_combination M ^ 2 * hna
  have e8 : ∑ j : Fin (n + 1), (√a * if h.1 (j * a) = 0 then 0 else p t j) ^ 2 ≤ Real.exp (-2 * lam * d) * (L * M' ^ 2 * G) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) e2
    rw [mul_pow, Real.sq_sqrt ha0.le]
  rw [e6]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ((mul_le_mul e7 e8 (Finset.sum_nonneg fun j _ => sq_nonneg _) (by positivity)).trans (le_of_eq ?_))
  rw [Real.exp_add, hG]
  ring

theorem tendsto_growth (hL : 0 < L) (lam : ℝ) : Tendsto (growth L lam) atTop (𝓝 lam) := by
  have h1 : HasDerivAt (fun x : ℝ => 2 * Real.sinh (lam * x / 2)) lam 0 := by
    have := (((((hasDerivAt_id (0 : ℝ)).const_mul lam).div_const 2)).sinh).const_mul 2
    refine this.congr_deriv ?_
    simp
    ring
  have h2 := hasDerivAt_iff_tendsto_slope.1 h1
  have h3 : Tendsto (fun n : ℕ => L / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (by positivity : (0 : ℝ) < L / ((n : ℝ) + 1)).ne'⟩
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine (h2.comp h3).congr fun n => ?_
  rw [Function.comp_apply, slope_def_field, growth, mul_zero, zero_div, Real.sinh_zero, mul_zero, sub_zero, sub_zero]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **The linear Gowdy lattice has no signal outside the light cone of the Gowdy metric in the limit** (an upper bound on the cone; that signals reach its edge is not proved). For every family of solutions that start at the time `σ` from `φ = 0`, `φ' = k` on the lattices, the
commutator function `∑_j a h(x_j) φ_j(τ)` tends to `0` when the supports of `h` and `k` are farther apart than `|e^{−τ} − e^{−σ}|`. -/
theorem linear_causal (hL : 0 < L) {σ τ : ℝ} (hτ : σ ≤ τ) {h k : Test L} (hA : Apart h k (GowdyField.cone τ σ)) {φ p : ∀ n : ℕ, ℝ → Fin (n + 1) → ℝ}
    (hw : ∀ n, IsLinearWave L n σ τ (φ n) (p n)) (h0 : ∀ n j, φ n σ j = 0) (h1 : ∀ n (j : Fin (n + 1)), p n σ j = k.1 (j * (L / (n + 1)))) :
    Tendsto (fun n => smearR L h (φ n τ)) atTop (𝓝 0) := by
  have bd : ∀ f : Test L, ∃ M, ∀ x, |f.1 x| ≤ M := fun f => by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn f.2.1.continuous.continuousOn
    refine ⟨M, fun x => ?_⟩
    obtain ⟨y, hy, e⟩ := f.2.2.exists_mem_Ico₀ hL x
    rw [e]
    exact hM y ⟨hy.1, hy.2.le⟩
  obtain ⟨M, hM⟩ := bd h
  obtain ⟨M', hM'⟩ := bd k
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hM0' : 0 ≤ M' := (abs_nonneg _).trans (hM' 0)
  set C := L * M * M' with hC
  have hC0 : 0 ≤ C := by positivity
  have hcone : GowdyField.cone τ σ = Real.exp (-σ) - Real.exp (-τ) := by
    rw [GowdyField.cone, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))]
  -- the value is the integral of the velocity
  have hd : ∀ n, ∀ t ∈ Icc σ τ, HasDerivWithinAt (fun t => smearR L h (φ n t)) (smearR L h (p n t)) (Icc σ τ) t := fun n t ht =>
    HasDerivWithinAt.fun_sum fun j _ => (hw n t ht j).1.const_mul _
  have hc : ∀ n, ContinuousOn (fun t => smearR L h (p n t)) (Icc σ τ) := fun n => continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul fun t ht => (hw n t ht j).2.continuousWithinAt
  have hint : ∀ n, ∫ t in σ..τ, smearR L h (p n t) = smearR L h (φ n τ) := fun n => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ (fun t ht => (hd n t ht).continuousWithinAt)
      (fun t ht => (hd n t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)) ((hc n).intervalIntegrable_of_Icc hτ)]
    have : smearR L h (φ n σ) = 0 := Finset.sum_eq_zero fun j _ => by rw [h0, mul_zero]
    rw [this, sub_zero]
  simp only [← hint]
  have hlim : Tendsto (fun n => ∫ t in σ..τ, smearR L h (p n t)) atTop (𝓝 (∫ _t in σ..τ, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ae_of_all _ fun t ht => ?_)
      intervalIntegrable_const ?_
    · rw [uIoc_of_le hτ]
      exact ((hc n).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · rw [uIoc_of_le hτ] at ht
      have h2 := velocity_le hL (hw n) le_rfl hA hM hM' (h0 n) (h1 n) (Ioc_subset_Icc_self ht)
      have h3 : growth L 0 n = 0 := by simp [growth]
      rw [h3] at h2
      simp only [mul_zero, zero_mul, add_zero, Real.exp_zero, mul_one] at h2
      exact abs_le_of_sq_le_sq h2 hC0
    · -- at every time before `τ`
      have hne : ∀ᵐ t : ℝ, t ≠ τ := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with t htτ ht
      rw [uIoc_of_le hτ] at ht
      have ht2 : t < τ := lt_of_le_of_ne ht.2 htτ
      set g := Real.exp (-t) - Real.exp (-τ) with hg
      have hg0 : 0 < g := sub_pos.2 (Real.exp_lt_exp.2 (by linarith))
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      -- a large enough `lam`
      have h2 : Tendsto (fun lam : ℝ => C ^ 2 * Real.exp (-2 * lam * GowdyField.cone τ σ + 2 * lam * (Real.exp (-σ) - Real.exp (-t)))) atTop (𝓝 0) := by
        have h3 : (fun lam : ℝ => C ^ 2 * Real.exp (-2 * lam * GowdyField.cone τ σ + 2 * lam * (Real.exp (-σ) - Real.exp (-t)))) = fun lam => C ^ 2 * Real.exp (-2 * g * lam) := by
          funext lam; rw [hcone, hg]; congr 2; ring
        rw [h3]
        have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * g < 0))).const_mul (C ^ 2)
        rwa [mul_zero] at this
      obtain ⟨lam, h4, h5⟩ := ((h2.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2))).and (eventually_ge_atTop 0)).exists
      have h6 : Tendsto (fun n => C ^ 2 * Real.exp (-2 * lam * GowdyField.cone τ σ + 2 * growth L lam n * (Real.exp (-σ) - Real.exp (-t)))) atTop
          (𝓝 (C ^ 2 * Real.exp (-2 * lam * GowdyField.cone τ σ + 2 * lam * (Real.exp (-σ) - Real.exp (-t))))) :=
        ((Real.continuous_exp.tendsto _).comp ((((tendsto_growth hL lam).const_mul 2).mul_const _).const_add _)).const_mul _
      filter_upwards [h6.eventually (gt_mem_nhds h4)] with n hn
      have h7 := (velocity_le hL (hw n) h5 hA hM hM' (h0 n) (h1 n) (Ioc_subset_Icc_self ht)).trans_lt hn
      rw [Real.dist_eq, sub_zero]
      exact abs_lt_of_sq_lt_sq h7 hε.le
  simpa using hlim

end causal

/-! ## 4. The solutions exist -/

/-- A linear equation with continuous bounded coefficients has a solution on every interval, forward from its start. -/
theorem exists_linear_ode {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : ℝ → E →L[ℂ] E} (hc : Continuous A) {σ τ : ℝ} (hτ : σ ≤ τ) (x : E) :
    ∃ u : ℝ → E, u σ = x ∧ ∀ t ∈ Icc σ τ, HasDerivWithinAt u (A t (u t)) (Icc σ τ) t := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := σ) (b := τ)).exists_bound_of_continuousOn hc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM σ (left_mem_Icc.2 hτ))
  set R := ‖x‖ * Real.exp (M * (τ - σ)) + 1 with hR
  have hR0 : 0 < R := by positivity
  have hPL : IsPicardLindelof (fun t y => A t (ret R y)) (⟨σ, left_mem_Icc.2 hτ⟩ : Icc σ τ) x ⟨M * R * (τ - σ), by have := sub_nonneg.2 hτ; positivity⟩ 0
      ⟨M * R, by positivity⟩ ⟨M * 2, by positivity⟩ := by
    refine ⟨fun t ht => ?_, fun y _ => ?_, fun t ht y _ => ?_, ?_⟩
    · refine (LipschitzWith.of_dist_le_mul fun y z => ?_).lipschitzOnWith
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      show _ ≤ M * 2 * ‖y - z‖
      calc _ ≤ ‖A t‖ * ‖ret R y - ret R z‖ := (A t).le_opNorm _
        _ ≤ M * (2 * ‖y - z‖) := mul_le_mul (hM t ht) (ret_lipschitz hR0 y z) (norm_nonneg _) hM0
        _ = _ := by ring
    · exact (hc.clm_apply continuous_const).continuousOn
    · show _ ≤ M * R
      exact ((A t).le_opNorm _).trans (mul_le_mul (hM t ht) (norm_ret_le hR0 y) (norm_nonneg _) hM0)
    · show M * R * max (τ - σ) (σ - σ) ≤ M * R * (τ - σ) - 0
      rw [sub_self, max_eq_left (sub_nonneg.2 hτ), sub_zero]
  obtain ⟨u, h0, hu⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have h0 : u σ = x := h0
  have hret : ∀ y : E, ‖ret R y‖ ≤ ‖y‖ := fun y => by
    have hm : 0 < max R ‖y‖ := lt_max_of_lt_left hR0
    rw [ret, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hm).2 (le_max_left _ _))
  have hn : ∀ t ∈ Icc σ τ, ‖u t‖ ≤ ‖x‖ * Real.exp (M * (t - σ)) := fun t ht => by
    have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := u) (δ := ‖x‖) (K := M) (ε := 0) (a := σ) (b := τ) (fun t ht => (hu t ht).continuousWithinAt)
      (fun t ht => (hu t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)) (by rw [h0]) (fun t ht => by
        rw [add_zero]
        exact ((A t).le_opNorm _).trans (mul_le_mul (hM t (Ico_subset_Icc_self ht)) (hret _) (norm_nonneg _) hM0)) t ht
    rwa [gronwallBound_ε0] at h1
  refine ⟨u, h0, fun t ht => ?_⟩
  have h2 := hu t ht
  rwa [ret_of_le hR0 ((hn t ht).trans ?_)] at h2
  have : Real.exp (M * (t - σ)) ≤ Real.exp (M * (τ - σ)) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hM0)
  have := mul_le_mul_of_nonneg_left this (norm_nonneg x)
  linarith

/-- **The solutions of `linear_causal` exist.** -/
theorem exists_linear (L : ℝ) (n : ℕ) {σ τ : ℝ} (hτ : σ ≤ τ) (k : Test L) :
    ∃ φ p : ℝ → Fin (n + 1) → ℝ, IsLinearWave L n σ τ φ p ∧ (∀ j, φ σ j = 0) ∧ ∀ j : Fin (n + 1), p σ j = k.1 (j * (L / (n + 1))) := by
  let A0 : EuclideanSpace ℂ (Fin (n + 1) ⊕ Fin (n + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 1) ⊕ Fin (n + 1)) :=
    { toFun := fun y => WithLp.toLp 2 (Sum.elim (fun j => y (Sum.inr j)) fun _ => 0)
      map_add' := fun y z => by ext (j | j) <;> simp
      map_smul' := fun c y => by ext (j | j) <;> simp }
  let A1 : EuclideanSpace ℂ (Fin (n + 1) ⊕ Fin (n + 1)) →ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 1) ⊕ Fin (n + 1)) :=
    { toFun := fun y => WithLp.toLp 2 (Sum.elim (fun _ => 0) fun j => ((((n : ℝ) + 1) / L) ^ 2 : ℝ) *
        (y (Sum.inl (finRotate (n + 1) j)) - 2 * y (Sum.inl j) + y (Sum.inl ((finRotate (n + 1)).symm j))))
      map_add' := fun y z => by ext (j | j) <;> simp; ring
      map_smul' := fun c y => by ext (j | j) <;> simp; ring }
  let A : ℝ → EuclideanSpace ℂ (Fin (n + 1) ⊕ Fin (n + 1)) →L[ℂ] EuclideanSpace ℂ (Fin (n + 1) ⊕ Fin (n + 1)) := fun t => LinearMap.toContinuousLinearMap A0 + ((Real.exp (-t) ^ 2 : ℝ) : ℂ) • LinearMap.toContinuousLinearMap A1
  have hc : Continuous A := by
    have h1 : Continuous fun t : ℝ => ((Real.exp (-t) ^ 2 : ℝ) : ℂ) := Complex.continuous_ofReal.comp (by fun_prop)
    exact continuous_const.add (h1.smul (continuous_const (y := LinearMap.toContinuousLinearMap A1)))
  obtain ⟨u, h0, hu⟩ := exists_linear_ode hc hτ (WithLp.toLp 2 (Sum.elim (fun _ => 0) fun j : Fin (n + 1) => ((k.1 (j * (L / (n + 1))) : ℝ) : ℂ)) : EuclideanSpace ℂ (Fin (n + 1) ⊕ Fin (n + 1)))
  have hcomp : ∀ i, ∀ t ∈ Icc σ τ, HasDerivWithinAt (fun t => (u t i).re) (A t (u t) i).re (Icc σ τ) t := fun i t ht =>
    (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (((EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t (hu t ht)))
  refine ⟨fun t j => (u t (Sum.inl j)).re, fun t j => (u t (Sum.inr j)).re, fun t ht j => ⟨?_, ?_⟩, fun j => ?_, fun j => ?_⟩
  · refine (hcomp (Sum.inl j) t ht).congr_deriv ?_
    simp [A, A0, A1]
  · refine (hcomp (Sum.inr j) t ht).congr_deriv ?_
    have : A t (u t) (Sum.inr j) = ((Real.exp (-t) ^ 2 : ℝ) : ℂ) * (((((n : ℝ) + 1) / L) ^ 2 : ℝ) *
        (u t (Sum.inl (finRotate (n + 1) j)) - 2 * u t (Sum.inl j) + u t (Sum.inl ((finRotate (n + 1)).symm j)))) := by
      simp [A, A0, A1]
    rw [this, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.sub_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    ring
  · show (u σ (Sum.inl j)).re = 0
    rw [h0]; simp
  · show (u σ (Sum.inr j)).re = _
    rw [h0]; simp

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.energy_le
#print axioms RH.GravityLaw.RootIILimit.velocity_le
#print axioms RH.GravityLaw.RootIILimit.linear_causal
#print axioms RH.GravityLaw.RootIILimit.exists_linear
