import Vendor.Whole.Dec23.TransferOperator.KernelGap
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# How fast the lowest mass can fall: one state against the vacuum

Tom, 2026-12-29: "Spectral form. Write the difference over the excited states of the box and see what must be bounded".

`A s` is a family of symmetric operators on a real Hilbert space, with derivative `A' s` in the operator norm. At each `s` the top eigenvalue `Λ` is simple with the unit vector `Ω`, and the rest of the space has a largest eigenvalue `σ < Λ` (`Low`). The mass is `log (Λ/σ)`.

* `top_eq`, `two_eq`: `Λ` and `Λ + σ` are suprema of quadratic forms, so they are continuous in `s` with no perturbation theory.
* **`slope_lt`**: going down in `s`, the ratio `σ/Λ` falls at most at the rate read off one vector `v` with `A v = σ v`: `⟪v, A' v⟫/σ − ⟪Ω, A' Ω⟫/Λ`. This is Hellmann and Feynman's rule, as an inequality, with no derivative of an eigenvalue.
* **`lowest`**: if at each `s` some lowest excited state has that rate at most `R s · log (Λ/σ)`, then a ratio at most `e^{−δ}` at `β₁` gives one at most `exp (−δ e^{−(ρ β − ρ β₁)})` at `β`, with `ρ' = R`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.StateAction

open Filter Topology Real Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- `A` is symmetric. -/
def Sym (A : H →L[ℝ] H) : Prop := ∀ x y, inner ℝ (A x) y = inner ℝ x (A y)

/-! ## The two highest levels as suprema -/

/-- The supremum of the quadratic form on unit vectors. -/
def top (A : H →L[ℝ] H) : ℝ := sSup {t | ∃ u : H, ‖u‖ = 1 ∧ inner ℝ u (A u) = t}

/-- The supremum of the form on a unit vector and a second one of length at most `1`, orthogonal to it. -/
def two (A : H →L[ℝ] H) : ℝ := sSup {t | ∃ u w : H, ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ inner ℝ u w = 0 ∧ inner ℝ u (A u) + inner ℝ w (A w) = t}

theorem form_le_norm (A : H →L[ℝ] H) {u : H} (hu : ‖u‖ ≤ 1) : inner ℝ u (A u) ≤ ‖A‖ := by
  refine (real_inner_le_norm u (A u)).trans ?_
  have h1 := A.le_opNorm u
  have h2 : ‖A‖ * ‖u‖ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg A)
  calc ‖u‖ * ‖A u‖ ≤ 1 * ‖A u‖ := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    _ ≤ ‖A‖ := by linarith

theorem form_sub (A B : H →L[ℝ] H) {u : H} (hu : ‖u‖ ≤ 1) : inner ℝ u (A u) ≤ inner ℝ u (B u) + ‖A - B‖ := by
  have h := form_le_norm (A - B) hu
  rw [ContinuousLinearMap.sub_apply, inner_sub_right] at h
  linarith

theorem le_top (A : H →L[ℝ] H) {u : H} (hu : ‖u‖ = 1) : inner ℝ u (A u) ≤ top A :=
  le_csSup ⟨‖A‖, by rintro _ ⟨u, hu, rfl⟩; exact form_le_norm A hu.le⟩ ⟨u, hu, rfl⟩

theorem le_two (A : H →L[ℝ] H) {u w : H} (hu : ‖u‖ = 1) (hw : ‖w‖ ≤ 1) (h : inner ℝ u w = 0) : inner ℝ u (A u) + inner ℝ w (A w) ≤ two A :=
  le_csSup ⟨‖A‖ + ‖A‖, by rintro _ ⟨u, w, hu, hw, -, rfl⟩; exact add_le_add (form_le_norm A hu.le) (form_le_norm A hw)⟩ ⟨u, w, hu, hw, h, rfl⟩

theorem top_le (A : H →L[ℝ] H) (hne : ∃ u : H, ‖u‖ = 1) {c : ℝ} (h : ∀ u : H, ‖u‖ = 1 → inner ℝ u (A u) ≤ c) : top A ≤ c := by
  obtain ⟨u, hu⟩ := hne
  exact csSup_le ⟨_, u, hu, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)

theorem two_le (A : H →L[ℝ] H) (hne : ∃ u : H, ‖u‖ = 1) {c : ℝ} (h : ∀ u w : H, ‖u‖ = 1 → ‖w‖ ≤ 1 → inner ℝ u w = 0 → inner ℝ u (A u) + inner ℝ w (A w) ≤ c) : two A ≤ c := by
  obtain ⟨u, hu⟩ := hne
  exact csSup_le ⟨_, u, 0, hu, by simp, by simp, rfl⟩ (by rintro _ ⟨u, w, hu, hw, h0, rfl⟩; exact h u w hu hw h0)

theorem continuous_top (hne : ∃ u : H, ‖u‖ = 1) : Continuous (top (H := H)) :=
  (LipschitzWith.of_le_add_mul 1 fun A B => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    exact top_le A hne fun u hu => (form_sub A B hu.le).trans (by linarith [le_top B hu])).continuous

theorem continuous_two (hne : ∃ u : H, ‖u‖ = 1) : Continuous (two (H := H)) :=
  (LipschitzWith.of_le_add_mul 2 fun A B => by
    rw [NNReal.coe_ofNat, dist_eq_norm]
    exact two_le A hne fun u w hu hw h0 => by linarith [form_sub A B hu.le, form_sub A B hw, le_two B hu hw h0]).continuous

/-! ## The vacuum and the lowest excited level -/

/-- `Λ` is an eigenvalue with the unit vector `Ω`, and `A` is at most `σ ≤ Λ` on the rest. -/
structure Upper (A : H →L[ℝ] H) (Λ σ : ℝ) (Ω : H) : Prop where
  pos : 0 < Λ
  nn : 0 ≤ σ
  le : σ ≤ Λ
  unit : ‖Ω‖ = 1
  eig : A Ω = Λ • Ω
  bd : ∀ f, inner ℝ Ω f = 0 → ‖A f‖ ≤ σ * ‖f‖

/-- **The vacuum `Ω` and the lowest excited level `σ`**, which is reached by a vector, or is `0`. -/
structure Low (A : H →L[ℝ] H) (Λ σ : ℝ) (Ω : H) : Prop extends Upper A Λ σ Ω where
  lt : σ < Λ
  att : σ = 0 ∨ ∃ v : H, ‖v‖ = 1 ∧ inner ℝ Ω v = 0 ∧ A v = σ • v

variable {A : H →L[ℝ] H} {Λ σ : ℝ} {Ω : H}

theorem split {Ω : H} (hΩ : ‖Ω‖ = 1) (u : H) : ∃ w : H, u = inner ℝ Ω u • Ω + w ∧ inner ℝ Ω w = 0 ∧ ‖u‖ ^ 2 = inner ℝ Ω u ^ 2 + ‖w‖ ^ 2 := by
  have hOO : inner ℝ Ω Ω = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hΩ, one_pow]
  have h0 : inner ℝ Ω (u - inner ℝ Ω u • Ω) = (0 : ℝ) := by rw [inner_sub_right, inner_smul_right, hOO, mul_one, sub_self]
  refine ⟨u - inner ℝ Ω u • Ω, (add_sub_cancel _ _).symm, h0, ?_⟩
  have h1 : ‖inner ℝ Ω u • Ω + (u - inner ℝ Ω u • Ω)‖ ^ 2 = ‖inner ℝ Ω u • Ω‖ ^ 2 + ‖u - inner ℝ Ω u • Ω‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left, h0]; ring
  rw [add_sub_cancel] at h1
  rw [h1, norm_smul, hΩ, mul_one, Real.norm_eq_abs, sq_abs]

/-- The form in terms of the component along the vacuum. -/
theorem Upper.form (h : Upper A Λ σ Ω) (hs : Sym A) (u : H) : inner ℝ u (A u) ≤ σ * ‖u‖ ^ 2 + (Λ - σ) * inner ℝ Ω u ^ 2 := by
  obtain ⟨w, hu, h0, hn⟩ := split h.unit u
  set c := inner ℝ Ω u
  have hOO : inner ℝ Ω Ω = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, h.unit, one_pow]
  have h1 : inner ℝ Ω (A w) = (0 : ℝ) := by rw [← hs, h.eig, real_inner_smul_left, h0, mul_zero]
  have h2 : inner ℝ w (A w) ≤ σ * ‖w‖ ^ 2 := by
    have := (real_inner_le_norm w (A w)).trans (mul_le_mul_of_nonneg_left (h.bd w h0) (norm_nonneg w))
    linarith [show ‖w‖ * (σ * ‖w‖) = σ * ‖w‖ ^ 2 by ring]
  have h3 : inner ℝ u (A u) = c ^ 2 * Λ + inner ℝ w (A w) := by
    conv_lhs => rw [hu]
    rw [map_add, map_smul, h.eig, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, hOO, h1, real_inner_comm Ω w, h0]
    ring
  rw [h3, hn]
  linarith

theorem Upper.top_eq (h : Upper A Λ σ Ω) (hs : Sym A) : top A = Λ := by
  refine le_antisymm (top_le A ⟨Ω, h.unit⟩ fun u hu => ?_) ?_
  · have h1 := h.form hs u
    have h2 : inner ℝ Ω u ^ 2 ≤ 1 := by
      have := abs_real_inner_le_norm Ω u
      rw [h.unit, hu, mul_one] at this
      exact (sq_le_one_iff_abs_le_one _).2 this
    rw [hu] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h.le)]
  · have h1 := le_top A h.unit
    rwa [h.eig, inner_smul_right, real_inner_self_eq_norm_sq, h.unit, one_pow, mul_one] at h1

theorem Upper.two_le (h : Upper A Λ σ Ω) (hs : Sym A) : two A ≤ Λ + σ := by
  refine RH.StateAction.two_le A ⟨Ω, h.unit⟩ fun u w hu hw h0 => ?_
  have h1 := h.form hs u
  have h2 := h.form hs w
  set c := inner ℝ Ω u
  set d := inner ℝ Ω w
  have h3 : c ^ 2 + d ^ 2 ≤ 1 := by
    have e1 : inner ℝ Ω (c • u + d • w) = c ^ 2 + d ^ 2 := by rw [inner_add_right, inner_smul_right, inner_smul_right]; ring
    have e2 : ‖c • u + d • w‖ ^ 2 ≤ c ^ 2 + d ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_left, inner_smul_right, h0, norm_smul, norm_smul, hu, Real.norm_eq_abs, Real.norm_eq_abs]
      have : (|d| * ‖w‖) ^ 2 ≤ d ^ 2 := by
        rw [mul_pow, sq_abs]
        exact mul_le_of_le_one_right (sq_nonneg d) (pow_le_one₀ (norm_nonneg w) hw)
      have e : (|c| * 1) ^ 2 = c ^ 2 := by rw [mul_one, sq_abs]
      linarith
    have e3 := real_inner_le_norm Ω (c • u + d • w)
    rw [e1, h.unit, one_mul] at e3
    have e4 : 0 ≤ c ^ 2 + d ^ 2 := by positivity
    have e5 : (c ^ 2 + d ^ 2) ^ 2 ≤ c ^ 2 + d ^ 2 := (pow_le_pow_left₀ e4 e3 2).trans e2
    nlinarith
  have h4 : ‖w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg w) hw
  rw [hu] at h1
  nlinarith [mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h.le), mul_le_mul_of_nonneg_left h4 h.nn]

theorem Low.two_eq (h : Low A Λ σ Ω) (hs : Sym A) : two A = Λ + σ := by
  refine le_antisymm (h.toUpper.two_le hs) ?_
  have e1 : inner ℝ Ω (A Ω) = Λ := by rw [h.eig, inner_smul_right, real_inner_self_eq_norm_sq, h.unit, one_pow, mul_one]
  rcases h.att with h0 | ⟨v, hv, h0, he⟩
  · have := le_two A h.unit (w := 0) (by simp) (by simp)
    rw [e1] at this
    simpa [h0] using this
  · have := le_two A h.unit hv.le h0
    rwa [e1, he, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at this

/-- The ratio of the two levels, by the suprema. -/
def ratio (A : H →L[ℝ] H) : ℝ := two A / top A - 1

theorem Low.ratio_eq (h : Low A Λ σ Ω) (hs : Sym A) : ratio A = σ / Λ := by
  have := h.pos.ne'
  unfold ratio
  rw [h.two_eq hs, h.toUpper.top_eq hs]
  field_simp
  ring

/-! ## One step down in the parameter -/

theorem form_deriv {B : ℝ → H →L[ℝ] H} {B' : H →L[ℝ] H} {t : ℝ} (hB : HasDerivAt B B' t) (u : H) : HasDerivAt (fun z => inner ℝ u (B z u)) (inner ℝ u (B' u)) t :=
  ((innerSL ℝ u).comp (ContinuousLinearMap.apply ℝ H u)).hasFDerivAt.comp_hasDerivAt t hB

/-- The top level near a point: it is the form on the old vacuum, up to the square of the change. -/
theorem top_near {B : H →L[ℝ] H} (h : Low A Λ σ Ω) (hB : Sym B) {ε : ℝ} (hε : ‖B - A‖ ≤ ε) (h1 : 2 * ε ≤ (Λ - σ) / 2) : top B ≤ inner ℝ Ω (B Ω) + 2 * ε ^ 2 / (Λ - σ) := by
  have hD : 0 < Λ - σ := sub_pos.2 h.lt
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  refine top_le B ⟨Ω, h.unit⟩ fun u hu => ?_
  obtain ⟨w, hw, h0, hn⟩ := split h.unit u
  set c := inner ℝ Ω u
  set y := ‖w‖
  have hy : 0 ≤ y := norm_nonneg w
  rw [hu, one_pow] at hn
  have hop : ∀ f : H, ‖B f - A f‖ ≤ ε * ‖f‖ := fun f => ((B - A).le_opNorm f).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg f))
  have b1 : |inner ℝ w (B Ω)| ≤ ε * y := by
    have e : inner ℝ w (B Ω) = inner ℝ w (B Ω - A Ω) := by rw [inner_sub_right, h.eig, inner_smul_right, show inner ℝ w Ω = (0 : ℝ) by rw [real_inner_comm]; exact h0, mul_zero, sub_zero]
    rw [e]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := hop Ω
    rw [h.unit, mul_one] at this
    calc y * ‖B Ω - A Ω‖ ≤ y * ε := mul_le_mul_of_nonneg_left this hy
      _ = _ := mul_comm _ _
  have b2 : inner ℝ w (B w) ≤ (σ + ε) * y ^ 2 := by
    have e : inner ℝ w (B w) = inner ℝ w (A w) + inner ℝ w (B w - A w) := by rw [inner_sub_right]; ring
    have e1 := (real_inner_le_norm w (A w)).trans (mul_le_mul_of_nonneg_left (h.bd w h0) hy)
    have e2 := (real_inner_le_norm w (B w - A w)).trans (mul_le_mul_of_nonneg_left (hop w) hy)
    rw [e]
    calc _ ≤ y * (σ * ‖w‖) + y * (ε * ‖w‖) := add_le_add e1 e2
      _ = _ := by simp only [y]; ring
  have b3 : Λ - ε ≤ inner ℝ Ω (B Ω) := by
    have e : inner ℝ Ω (B Ω) = Λ + inner ℝ Ω (B Ω - A Ω) := by rw [inner_sub_right, h.eig, inner_smul_right, real_inner_self_eq_norm_sq, h.unit]; ring
    have e1 := neg_le_of_abs_le (abs_real_inner_le_norm Ω (B Ω - A Ω))
    have e2 := hop Ω
    rw [h.unit, mul_one] at e2
    rw [h.unit, one_mul] at e1
    linarith
  have e3 : inner ℝ u (B u) = c ^ 2 * inner ℝ Ω (B Ω) + 2 * (c * inner ℝ w (B Ω)) + inner ℝ w (B w) := by
    have e4 : inner ℝ Ω (B w) = inner ℝ w (B Ω) := by rw [← hB, real_inner_comm]
    conv_lhs => rw [hw]
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left, inner_smul_right, inner_smul_right, e4]
    ring
  have b4 : c * inner ℝ w (B Ω) ≤ ε * y := by
    have hc : |c| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg y]
    calc c * inner ℝ w (B Ω) ≤ |c| * |inner ℝ w (B Ω)| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ 1 * (ε * y) := mul_le_mul hc b1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  set b := inner ℝ Ω (B Ω)
  have e5 : c ^ 2 = 1 - y ^ 2 := by linarith
  rw [e3, e5]
  have b5 : (Λ - σ) / 2 * y ^ 2 ≤ (b - (σ + ε)) * y ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg y)
  have b6 : 2 * (ε * y) ≤ (Λ - σ) / 2 * y ^ 2 + 2 * ε ^ 2 / (Λ - σ) := by
    have : 0 ≤ ((Λ - σ) * y - 2 * ε) ^ 2 / (2 * (Λ - σ)) := by positivity
    have e : ((Λ - σ) * y - 2 * ε) ^ 2 / (2 * (Λ - σ)) = (Λ - σ) / 2 * y ^ 2 + 2 * ε ^ 2 / (Λ - σ) - 2 * (ε * y) := by field_simp; ring
    linarith
  linarith

/-- **Going down in the parameter the ratio falls at most at the rate of one state**, in the reversed variable `t = −s`. -/
theorem slope_lt {A : ℝ → H →L[ℝ] H} {A' : H →L[ℝ] H} {x : ℝ} {v : H} (hd : HasDerivAt A A' x) (hs : ∀ s, Sym (A s)) (h : Low (A x) Λ σ Ω) (hv : ‖v‖ = 1) (h0 : inner ℝ Ω v = 0) (he : A x v = σ • v) {r : ℝ}
    (hr : (Λ * inner ℝ v (A' v) - σ * inner ℝ Ω (A' Ω)) / Λ ^ 2 < r) : ∀ᶠ z in 𝓝[>] (-x), slope (fun t => -ratio (A (-t))) (-x) z < r := by
  have hΛ := h.pos
  have hD : 0 < Λ - σ := sub_pos.2 h.lt
  have hB : HasDerivAt (fun t => A (-t)) (-A') (-x) := by
    have h1 : HasDerivAt A A' (-(-x)) := by rwa [neg_neg]
    exact (h1.scomp (-x) (hasDerivAt_neg (-x))).congr_deriv (by simp)
  have hB0 : A (-(-x)) = A x := by rw [neg_neg]
  have eO : inner ℝ Ω (A x Ω) = Λ := by rw [h.eig, inner_smul_right, real_inner_self_eq_norm_sq, h.unit, one_pow, mul_one]
  have ev : inner ℝ v (A x v) = σ := by rw [he, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]
  have dO := form_deriv hB Ω
  have dv := form_deriv hB v
  obtain ⟨c, hc⟩ := hB.differentiableAt.isBigO_sub.bound
  set k := max c 0 with hk
  have hk0 : 0 ≤ k := le_max_right _ _
  -- the two bounds, as functions of the parameter
  set P : ℝ → ℝ := fun z => inner ℝ Ω (A (-z) Ω) + inner ℝ v (A (-z) v) with hP
  set Q : ℝ → ℝ := fun z => inner ℝ Ω (A (-z) Ω) + 2 * (k * (z - -x)) ^ 2 / (Λ - σ) with hQ
  have P0 : P (-x) = Λ + σ := by simp only [hP, hB0, eO, ev]
  have Q0 : Q (-x) = Λ := by simp only [hQ, hB0, eO]; simp
  have dP : HasDerivAt P (inner ℝ Ω ((-A') Ω) + inner ℝ v ((-A') v)) (-x) := dO.add dv
  have dQ : HasDerivAt Q (inner ℝ Ω ((-A') Ω)) (-x) := by
    have h1 : HasDerivAt (fun z : ℝ => 2 * (k * (z - -x)) ^ 2 / (Λ - σ)) 0 (-x) := by
      have h2 := ((((hasDerivAt_id (-x)).sub_const (-x)).const_mul k).pow 2).const_mul 2 |>.div_const (Λ - σ)
      simpa using h2
    exact (dO.add h1).congr_deriv (add_zero _)
  have dG : HasDerivAt (fun z => -(P z / Q z - 1)) ((Λ * inner ℝ v (A' v) - σ * inner ℝ Ω (A' Ω)) / Λ ^ 2) (-x) := by
    have h1 := ((dP.div dQ (by rw [Q0]; exact hΛ.ne')).sub_const 1).neg
    refine h1.congr_deriv ?_
    rw [P0, Q0]
    simp only [ContinuousLinearMap.neg_apply, inner_neg_right]
    ring
  have h1 := (hasDerivAt_iff_tendsto_slope.1 dG).mono_left (nhdsWithin_mono (-x) (fun z (hz : -x < z) => ne_of_gt hz : Ioi (-x) ⊆ {-x}ᶜ))
  have cP : ∀ᶠ z in 𝓝 (-x), 0 < P z := dP.continuousAt.eventually (lt_mem_nhds (by rw [P0]; linarith [h.nn]))
  have cO : ∀ᶠ z in 𝓝 (-x), 0 < inner ℝ Ω (A (-z) Ω) := dO.continuousAt.eventually (lt_mem_nhds (by show 0 < inner ℝ Ω (A (-(-x)) Ω); rw [hB0, eO]; exact hΛ))
  have cε : ∀ᶠ z in 𝓝 (-x), 2 * (k * (z - -x)) < (Λ - σ) / 2 := by
    have : ContinuousAt (fun z : ℝ => 2 * (k * (z - -x))) (-x) := by fun_prop
    exact this.eventually (gt_mem_nhds (by simp only [sub_self, mul_zero]; linarith))
  filter_upwards [h1.eventually (gt_mem_nhds hr), nhdsWithin_le_nhds hc, nhdsWithin_le_nhds cP, nhdsWithin_le_nhds cO, nhdsWithin_le_nhds cε, self_mem_nhdsWithin] with z z1 z2 z3 z4 z5 z6
  have z6 : 0 < z - -x := sub_pos.2 z6
  rw [hB0, Real.norm_of_nonneg z6.le] at z2
  have n1 : ‖A (-z) - A x‖ ≤ k * (z - -x) := z2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) z6.le)
  have t1 : top (A (-z)) ≤ Q z := top_near h (hs _) n1 z5.le
  have t2 : 0 < top (A (-z)) := z4.trans_le (le_top _ h.unit)
  have t3 : P z ≤ two (A (-z)) := le_two _ h.unit hv.le h0
  have t4 : P z / Q z - 1 ≤ ratio (A (-z)) := by
    unfold ratio
    have : P z / Q z ≤ two (A (-z)) / top (A (-z)) := div_le_div₀ (z3.le.trans t3) t3 t2 t1
    linarith
  refine lt_of_le_of_lt ?_ z1
  rw [slope_def_field, slope_def_field]
  refine div_le_div_of_nonneg_right ?_ z6.le
  have t5 : ratio (A (-(-x))) = P (-x) / Q (-x) - 1 := by rw [hB0, h.ratio_eq (hs x), P0, Q0]; field_simp; ring
  rw [t5]
  linarith

/-! ## Along the parameter -/

/-- **The lowest mass falls at most as fast as one bound on one state allows.** At each `s` some lowest excited state `v` has `⟪v, A' v⟫/σ − ⟪Ω, A' Ω⟫/Λ ≤ R s · log (Λ/σ)`; then the mass `δ` at `β₁` leaves at least `δ e^{−(ρ β − ρ β₁)}` at `β`, with `ρ' = R`. -/
theorem lowest {A A' : ℝ → H →L[ℝ] H} {β₁ β δ : ℝ} {R ρ : ℝ → ℝ} (h1 : β₁ ≤ β) (hd : ∀ s ∈ Icc β₁ β, HasDerivAt A (A' s) s) (hs : ∀ s, Sym (A s)) (hL : ∀ s ∈ Icc β₁ β, ∃ Λ σ Ω, Low (A s) Λ σ Ω)
    (hρ : ∀ s ∈ Icc β₁ β, HasDerivAt ρ (R s) s)
    (hb : ∀ s ∈ Icc β₁ β, ∀ Λ σ Ω, Low (A s) Λ σ Ω → 0 < σ → ∃ v, ‖v‖ = 1 ∧ inner ℝ Ω v = 0 ∧ A s v = σ • v ∧ inner ℝ v (A' s v) / σ - inner ℝ Ω (A' s Ω) / Λ ≤ R s * log (Λ / σ))
    (hδ : ratio (A β₁) ≤ exp (-δ)) : ratio (A β) ≤ exp (-(δ * exp (-(ρ β - ρ β₁)))) := by
  have hne : ∃ u : H, ‖u‖ = 1 := by obtain ⟨Λ, σ, Ω, h⟩ := hL β ⟨h1, le_rfl⟩; exact ⟨Ω, h.unit⟩
  obtain ⟨Λb, σb, Ωb, hβ⟩ := hL β ⟨h1, le_rfl⟩
  have eβ := hβ.ratio_eq (hs β)
  rcases hβ.nn.eq_or_lt with h0 | hσb
  · rw [eβ, ← h0, zero_div]; exact (exp_pos _).le
  have hq0 : 0 < ratio (A β) := by rw [eβ]; exact div_pos hσb hβ.pos
  have hq1 : ratio (A β) < 1 := by rw [eβ, div_lt_one hβ.pos]; exact hβ.lt
  set m := -log (ratio (A β)) with hm
  have hm0 : 0 < m := neg_pos.2 (log_neg hq0 hq1)
  have hem : exp (-m) = ratio (A β) := by rw [hm, neg_neg, exp_log hq0]
  -- the comparison, for each `η > 0`
  have key : ∀ η : ℝ, 0 < η → δ ≤ m * exp (ρ β - ρ β₁ + η * (β - β₁)) := fun η hη => by
    set E : ℝ → ℝ := fun t => exp (ρ β - ρ (-t) + η * (β + t)) with hE
    have dE : ∀ t ∈ Icc (-β) (-β₁), HasDerivAt E (E t * (R (-t) + η)) t := fun t ht => by
      have h2 : HasDerivAt (fun t => ρ (-t)) (-R (-t)) t := ((hρ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)
      have h3 : HasDerivAt (fun t => ρ β - ρ (-t) + η * (β + t)) (R (-t) + η) t := by
        have h4 := (h2.const_sub (ρ β)).add (((hasDerivAt_id t).const_add β).const_mul η)
        refine h4.congr_deriv (by ring)
      exact h3.exp
    have dB : ∀ t ∈ Icc (-β) (-β₁), HasDerivAt (fun t => -exp (-(m * E t))) (exp (-(m * E t)) * (m * (E t * (R (-t) + η)))) t := fun t ht =>
      (((dE t ht).const_mul m).neg.exp.neg).congr_deriv (by simp only [Pi.neg_apply]; ring)
    have hcA : ContinuousOn (fun t => A (-t)) (Icc (-β) (-β₁)) := fun t ht => by
      have h2 : ContinuousAt A (-t) := (hd (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).continuousAt
      exact (ContinuousAt.comp (f := fun t : ℝ => -t) h2 continuous_neg.continuousAt).continuousWithinAt
    have hc : ContinuousOn (fun t => -ratio (A (-t))) (Icc (-β) (-β₁)) := by
      refine (((continuous_two hne).comp_continuousOn hcA).div ((continuous_top hne).comp_continuousOn hcA) fun t ht => ?_).sub continuousOn_const |>.neg
      obtain ⟨Λ, σ, Ω, h⟩ := hL (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      show top (A (-t)) ≠ 0
      rw [h.toUpper.top_eq (hs _)]; exact h.pos.ne'
    have hE0 : E (-β) = 1 := by simp [hE]
    have step : ∀ t ∈ Ico (-β) (-β₁), ∃ c : ℝ, (∀ r, c < r → ∃ᶠ z in 𝓝[>] t, slope (fun t => -ratio (A (-t))) t z < r) ∧
        (-ratio (A (-t)) = -exp (-(m * E t)) → c < exp (-(m * E t)) * (m * (E t * (R (-t) + η)))) := fun t ht => by
      have hs' : -t ∈ Icc β₁ β := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      obtain ⟨Λ, σ, Ω, h⟩ := hL (-t) hs'
      have er := h.ratio_eq (hs _)
      have hE1 : 0 < E t := exp_pos _
      rcases h.nn.eq_or_lt with h0 | hσ
      · refine ⟨0, fun r hr => Eventually.frequently ?_, fun he => ?_⟩
        · filter_upwards [Ioo_mem_nhdsGT ht.2] with z hz
          obtain ⟨Λ', σ', Ω', h'⟩ := hL (-z) ⟨by linarith [hz.2], by linarith [hz.1, ht.1]⟩
          refine lt_of_le_of_lt ?_ hr
          rw [slope_def_field, er, ← h0, h'.ratio_eq (hs _)]
          have : 0 ≤ σ' / Λ' := div_nonneg h'.nn h'.pos.le
          exact div_nonpos_of_nonpos_of_nonneg (by simp; linarith) (by linarith [hz.1])
        · rw [er, ← h0, zero_div, neg_zero] at he
          linarith [exp_pos (-(m * E t))]
      · obtain ⟨v, hv, hv0, hve, hvb⟩ := hb (-t) hs' Λ σ Ω h hσ
        refine ⟨(Λ * inner ℝ v (A' (-t) v) - σ * inner ℝ Ω (A' (-t) Ω)) / Λ ^ 2, fun r hr => ?_, fun he => ?_⟩
        · have h2 := slope_lt (hd (-t) hs') hs h hv hv0 hve hr
          rw [neg_neg] at h2
          exact h2.frequently
        · have e1 : σ / Λ = exp (-(m * E t)) := by rw [er] at he; exact neg_injective he
          have e2 : log (Λ / σ) = m * E t := by rw [← inv_div, log_inv, e1, log_exp, neg_neg]
          rw [e2] at hvb
          have hΛ := h.pos
          have e3 : (Λ * inner ℝ v (A' (-t) v) - σ * inner ℝ Ω (A' (-t) Ω)) / Λ ^ 2 = σ / Λ * (inner ℝ v (A' (-t) v) / σ - inner ℝ Ω (A' (-t) Ω) / Λ) := by field_simp
          rw [e3, e1]
          refine mul_lt_mul_of_pos_left (hvb.trans_lt ?_) (exp_pos _)
          have : 0 < m * E t * η := by positivity
          linarith [show m * (E t * (R (-t) + η)) = R (-t) * (m * E t) + m * E t * η by ring]
    choose! c hc1 hc2 using step
    have h3 := image_le_of_liminf_slope_right_lt_deriv_boundary' (f := fun t => -ratio (A (-t))) (f' := c) hc (fun t ht r hr => hc1 t ht r hr) (B := fun t => -exp (-(m * E t)))
      (B' := fun t => exp (-(m * E t)) * (m * (E t * (R (-t) + η)))) (by simp only [hE0, neg_neg, mul_one, hem]; exact le_rfl)
      (fun t ht => (dB t ht).continuousAt.continuousWithinAt) (fun t ht => (dB t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) (fun t ht he => hc2 t ht he) (right_mem_Icc.2 (by linarith : -β ≤ -β₁))
    simp only [neg_neg] at h3
    have h4 : exp (-(m * E (-β₁))) ≤ exp (-δ) := (neg_le_neg_iff.1 h3).trans hδ
    have h5 := exp_le_exp.1 h4
    have h6 : E (-β₁) = exp (ρ β - ρ β₁ + η * (β - β₁)) := by simp only [hE, neg_neg]; rw [← sub_eq_add_neg]
    rw [← h6]; linarith
  have h2 : Tendsto (fun η : ℝ => m * exp (ρ β - ρ β₁ + η * (β - β₁))) (𝓝[>] 0) (𝓝 (m * exp (ρ β - ρ β₁ + 0 * (β - β₁)))) :=
    ((by fun_prop : Continuous fun η : ℝ => m * exp (ρ β - ρ β₁ + η * (β - β₁))).tendsto 0).mono_left nhdsWithin_le_nhds
  have h3 := ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun η hη => key η hη)
  rw [zero_mul, add_zero] at h3
  rw [← hem]
  refine exp_le_exp.2 (neg_le_neg ?_)
  calc δ * exp (-(ρ β - ρ β₁)) ≤ m * exp (ρ β - ρ β₁) * exp (-(ρ β - ρ β₁)) := mul_le_mul_of_nonneg_right h3 (exp_pos _).le
    _ = m := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

end RH.StateAction

end

#print axioms RH.StateAction.slope_lt
#print axioms RH.StateAction.lowest
