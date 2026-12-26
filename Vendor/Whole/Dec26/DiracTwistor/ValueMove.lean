import Vendor.Whole.Dec26.DiracTwistor.AngularExist

/-!
# How a value moves when the disturbance changes

Tom, 2026-12-26: "work on how the values change with the spin".

`T` is symmetric with a value `ν` of one direction `φ`, its other values at least `1` away, and it is disturbed by a bounded symmetric `B`, `‖B x‖ ≤ b ‖x‖`, `2b < 1`. `S` is a vector of length one with `T S = ℓ S + B S`,
`|ℓ − ν| ≤ b` (in the weak sense, `Sol`).

* **`OneValue.tilt`**: `S` leans away from `φ` by less than half a right angle: with `y = 1 − |⟨φ, S⟩|²`, `y (1 − y) ≤ b²` and `y < ½`.
* **`OneValue.overlap`**: so two such vectors, for two disturbances, are never at right angles: `|⟨S, S'⟩| ≥ √(1 − 4b²)`.
* **`OneValue.move`**: the value moves by at most `η/√(1 − 4b²)` when the disturbance moves by `η`.
* **`OneValue.slope`**: and by `−⟨S, (B' − B) S⟩` up to a number times `η²`.

Nothing here is about the hole.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open scoped InnerProductSpace
open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The setting: a symmetric map on a dense union of finite-dimensional pieces, with one direction `φ` of the value `ν`, and the other values at least `1` away. -/
structure OneValue (ι : E →ₗ[ℂ] H) (T : E →ₗ[ℂ] E) (F : ℕ → Submodule ℂ E) (φ : E) (ν : ℝ) : Prop where
  inj : Function.Injective ι
  symm : ∀ x y, ⟪ι (T x), ι y⟫_ℂ = ⟪ι x, ι (T y)⟫_ℂ
  fin : ∀ n, FiniteDimensional ℂ (F n)
  keep : ∀ n, ∀ x ∈ F n, T x ∈ F n
  cover : ∀ x, ∃ n, x ∈ F n
  dense : Dense (Set.range ι)
  unit : ‖ι φ‖ = 1
  value : T φ = (ν : ℂ) • φ
  gap : ∀ ν' : ℝ, ∀ v : E, v ≠ 0 → T v = (ν' : ℂ) • v → ⟪ι φ, ι v⟫_ℂ = 0 → 1 ≤ |ν' - ν|

/-- `T S = ℓ S + B S`, weakly. -/
def Sol (ι : E →ₗ[ℂ] H) (T : E →ₗ[ℂ] E) (B : H →L[ℂ] H) (l : ℝ) (S : H) : Prop := ∀ x, ⟪ι (T x), S⟫_ℂ = ⟪ι x, (l : ℂ) • S + B S⟫_ℂ

variable {ι : E →ₗ[ℂ] H} {T : E →ₗ[ℂ] E} {F : ℕ → Submodule ℂ E} {φ : E} {ν : ℝ}

/-- A vector at right angles to `φ` is no longer than `1/g` times what `T − l` makes of it, if the values other than `ν` are at least `g` from `l`. -/
theorem OneValue.lower (h : OneValue ι T F φ ν) {l g : ℝ} (hg : 0 < g) (hgap : ∀ ν' : ℝ, 1 ≤ |ν' - ν| → g ≤ |ν' - l|) {S R : H} (hS : ⟪ι φ, S⟫_ℂ = 0)
    (heq : ∀ x, ⟪ι (T x - (l : ℂ) • x), S⟫_ℂ = ⟪ι x, R⟫_ℂ) : g * ‖S‖ ≤ ‖R‖ := by
  have hφφ : ⟪ι φ, ι φ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h.unit]; norm_num
  have weak : ∀ z : H, g * ‖⟪z, S⟫_ℂ‖ ≤ ‖z‖ * ‖R‖ := by
    refine fun z => isClosed_property h.dense (p := fun z => g * ‖⟪z, S⟫_ℂ‖ ≤ ‖z‖ * ‖R‖) (isClosed_le (by fun_prop) (by fun_prop)) (fun y => ?_) z
    set c := ⟪ι φ, ι y⟫_ℂ with hc
    have hp : ⟪ι φ, ι (y - c • φ)⟫_ℂ = 0 := by rw [map_sub, map_smul, inner_sub_right, inner_smul_right, hφφ, mul_one, sub_self]
    have hy1 : ⟪ι y, S⟫_ℂ = ⟪ι (y - c • φ), S⟫_ℂ := by rw [map_sub, map_smul, inner_sub_left, inner_smul_left, hS, mul_zero, sub_zero]
    have hy2 : ‖ι (y - c • φ)‖ ≤ ‖ι y‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have h1 : ι y = ι (y - c • φ) + c • ι φ := by rw [map_sub, map_smul, sub_add_cancel]
      have h2 : ⟪ι (y - c • φ), c • ι φ⟫_ℂ = 0 := by rw [inner_smul_right, ← inner_conj_symm, hp, map_zero, mul_zero]
      conv_rhs => rw [h1, @norm_add_sq ℂ, h2, map_zero, mul_zero, add_zero]
      linarith [sq_nonneg ‖c • ι φ‖]
    obtain ⟨n₁, h1⟩ := h.cover (y - c • φ)
    have := h.fin n₁
    let X : Submodule ℂ E :=
      { carrier := {z | z ∈ F n₁ ∧ ⟪ι φ, ι z⟫_ℂ = 0}
        add_mem' := fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨(F n₁).add_mem h1 h3, by rw [map_add, inner_add_right, h2, h4, add_zero]⟩
        zero_mem' := ⟨(F n₁).zero_mem, by rw [map_zero, inner_zero_right]⟩
        smul_mem' := fun c z ⟨h1, h2⟩ => ⟨(F n₁).smul_mem c h1, by rw [map_smul, inner_smul_right, h2, mul_zero]⟩ }
    have : FiniteDimensional ℂ X := Submodule.finiteDimensional_of_le (show X ≤ F n₁ from fun z hz => hz.1)
    have hX : ∀ z ∈ X, T z ∈ X := fun z hz => ⟨h.keep n₁ z hz.1, by rw [← h.symm, h.value, map_smul, inner_smul_left, hz.2, mul_zero]⟩
    have low : ∀ x ∈ X, g * ‖ι x‖ ≤ ‖ι (T x - (l : ℂ) • x)‖ := fun x hx =>
      stable_lower h.inj h.symm X hX (l := l) (δ := g) hg.le (fun ν' ⟨v, hv, h0, h1⟩ => hgap ν' (h.gap ν' v h0 h1 hv.2)) hx
    let T' : X →ₗ[ℂ] X := T.restrict hX - (l : ℂ) • LinearMap.id
    have hT' : ∀ x : X, ((T' x : X) : E) = T x - (l : ℂ) • (x : E) := fun x => rfl
    have inj : Function.Injective T' := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have h1 := low x x.2
      rw [← hT', hx, ZeroMemClass.coe_zero, map_zero, norm_zero] at h1
      have h2 : ι (x : E) = 0 := norm_le_zero_iff.1 (by nlinarith [norm_nonneg (ι (x : E))])
      exact Subtype.ext (h.inj (by rw [h2, ZeroMemClass.coe_zero, map_zero]))
    obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 inj ⟨y - c • φ, h1, hp⟩
    have hx' : T x - (l : ℂ) • (x : E) = y - c • φ := by rw [← hT', hx]
    rw [hy1, ← hx', heq]
    have h3 := low x x.2
    rw [hx'] at h3
    calc g * ‖⟪ι (x : E), R⟫_ℂ‖ ≤ g * (‖ι (x : E)‖ * ‖R‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hg.le
      _ = (g * ‖ι (x : E)‖) * ‖R‖ := by ring
      _ ≤ ‖ι y‖ * ‖R‖ := mul_le_mul_of_nonneg_right (h3.trans hy2) (norm_nonneg _)
  have h1 := weak S
  rw [inner_self_eq_norm_sq_to_K, norm_pow] at h1
  simp only [Complex.coe_algebraMap, Complex.norm_real, norm_norm] at h1
  rcases (norm_nonneg S).eq_or_lt with h2 | h2
  · rw [← h2, mul_zero]; exact norm_nonneg _
  · nlinarith

/-- The split of a vector along `φ`. -/
theorem OneValue.split (h : OneValue ι T F φ ν) (S : H) : ⟪ι φ, S - ⟪ι φ, S⟫_ℂ • ι φ⟫_ℂ = 0 ∧ ‖S‖ ^ 2 = ‖⟪ι φ, S⟫_ℂ‖ ^ 2 + ‖S - ⟪ι φ, S⟫_ℂ • ι φ‖ ^ 2 := by
  have hφφ : ⟪ι φ, ι φ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h.unit]; norm_num
  have h0 : ⟪ι φ, S - ⟪ι φ, S⟫_ℂ • ι φ⟫_ℂ = 0 := by rw [inner_sub_right, inner_smul_right, hφφ, mul_one, sub_self]
  refine ⟨h0, ?_⟩
  have h1 : S = ⟪ι φ, S⟫_ℂ • ι φ + (S - ⟪ι φ, S⟫_ℂ • ι φ) := by rw [add_sub_cancel]
  conv_lhs => rw [h1, @norm_add_sq ℂ, inner_smul_left, h0, mul_zero, map_zero, mul_zero, add_zero, norm_smul, h.unit, mul_one]

theorem tilt_num {b β y : ℝ} (hb : 2 * b < 1) (hβ : |β| ≤ b) (h : (1 - |β|) ^ 2 * y ≤ b ^ 2 - β ^ 2 * (1 - y)) : y * (1 - y) ≤ b ^ 2 ∧ y < 1 / 2 := by
  have h0 := abs_nonneg β
  rw [← sq_abs β] at h
  set β' := |β|
  constructor
  · nlinarith [sq_nonneg (β' - y)]
  · have h1 : y * (1 - 2 * β') ≤ b ^ 2 - β' ^ 2 := by nlinarith
    have h2 : 0 < 1 - 2 * β' := by linarith
    by_contra hy
    push Not at hy
    nlinarith [sq_nonneg (1 - 2 * β'), mul_le_mul_of_nonneg_right hy h2.le]

/-- **The lean**: less than half a right angle. -/
theorem OneValue.tilt (h : OneValue ι T F φ ν) {B : H →L[ℂ] H} {b l : ℝ} (hb : 2 * b < 1) (hB : ∀ x, ‖B x‖ ≤ b * ‖x‖) {S : H} (hS : Sol ι T B l S) (h1 : ‖S‖ = 1) (hl : |l - ν| ≤ b) :
    (1 - ‖⟪ι φ, S⟫_ℂ‖ ^ 2) * ‖⟪ι φ, S⟫_ℂ‖ ^ 2 ≤ b ^ 2 ∧ 1 - ‖⟪ι φ, S⟫_ℂ‖ ^ 2 < 1 / 2 := by
  have hφφ : ⟪ι φ, ι φ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h.unit]; norm_num
  obtain ⟨hp, hn⟩ := h.split S
  set s := ⟪ι φ, S⟫_ℂ with hs
  rw [h1, one_pow] at hn
  have hBφ : ⟪ι φ, B S⟫_ℂ = ((ν - l : ℝ) : ℂ) * s := by
    have h2 := hS φ
    rw [h.value, map_smul, inner_smul_left, inner_add_right, inner_smul_right, Complex.conj_ofReal, ← hs] at h2
    push_cast
    linear_combination -h2
  set R := B S + (((l - ν : ℝ) : ℂ) * s) • ι φ with hR
  have hlow := h.lower (l := l) (g := 1 - |l - ν|) (by linarith) (fun ν' h3 => by
      have := abs_sub_abs_le_abs_sub (ν' - ν) (l - ν)
      rw [show ν' - ν - (l - ν) = ν' - l by ring] at this
      linarith) (S := S - s • ι φ) (R := R) hp fun x => by
    have h3 := hS x
    have h4 : ⟪ι (T x), ι φ⟫_ℂ = (ν : ℂ) * ⟪ι x, ι φ⟫_ℂ := by rw [h.symm, h.value, map_smul, inner_smul_right]
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_add_right, Complex.conj_ofReal, h3, h4, hR]
    push_cast; ring
  have hRφ : ⟪ι φ, R⟫_ℂ = 0 := by
    rw [hR, inner_add_right, inner_smul_right, hφφ, hBφ]; push_cast; ring
  have hBn : ‖B S‖ ^ 2 = ‖R‖ ^ 2 + (l - ν) ^ 2 * ‖s‖ ^ 2 := by
    have e : B S = R - (((l - ν : ℝ) : ℂ) * s) • ι φ := by rw [hR, add_sub_cancel_right]
    have h5 : ⟪R, (((l - ν : ℝ) : ℂ) * s) • ι φ⟫_ℂ = 0 := by rw [inner_smul_right, ← inner_conj_symm, hRφ, map_zero, mul_zero]
    rw [e, @norm_sub_sq ℂ, h5, map_zero, mul_zero, sub_zero, norm_smul, h.unit, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hB1 : ‖B S‖ ^ 2 ≤ b ^ 2 := by
    have := hB S
    rw [h1, mul_one] at this
    gcongr
  have hg0 : 0 ≤ 1 - |l - ν| := by linarith
  have hsq : (1 - |l - ν|) ^ 2 * ‖S - s • ι φ‖ ^ 2 ≤ ‖R‖ ^ 2 := by rw [← mul_pow]; gcongr
  have hy : ‖S - s • ι φ‖ ^ 2 = 1 - ‖s‖ ^ 2 := by linarith
  rw [hy] at hsq
  have key := tilt_num hb hl (y := 1 - ‖s‖ ^ 2) (by rw [sub_sub_cancel]; linarith)
  rw [sub_sub_cancel] at key
  exact key

theorem overlap_num {b y y' : ℝ} (hb0 : 0 ≤ b) (hb : 2 * b < 1) (h : y * (1 - y) ≤ b ^ 2) (hy : y < 1 / 2) : y ≤ (1 - √(1 - 4 * b ^ 2)) / 2 := by
  have h0 : 0 ≤ 1 - 4 * b ^ 2 := by nlinarith
  have h1 := Real.sq_sqrt h0
  have h2 : √(1 - 4 * b ^ 2) ≤ 1 - 2 * y := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

/-- **Two solutions for two disturbances are never at right angles.** -/
theorem OneValue.overlap (h : OneValue ι T F φ ν) {B B' : H →L[ℂ] H} {b l l' : ℝ} (hb0 : 0 ≤ b) (hb : 2 * b < 1) (hB : ∀ x, ‖B x‖ ≤ b * ‖x‖) (hB' : ∀ x, ‖B' x‖ ≤ b * ‖x‖) {S S' : H} (hS : Sol ι T B l S) (hS' : Sol ι T B' l' S')
    (h1 : ‖S‖ = 1) (h1' : ‖S'‖ = 1) (hl : |l - ν| ≤ b) (hl' : |l' - ν| ≤ b) : √(1 - 4 * b ^ 2) ≤ ‖⟪S, S'⟫_ℂ‖ := by
  have hφφ : ⟪ι φ, ι φ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h.unit]; norm_num
  obtain ⟨p, n⟩ := h.split S
  obtain ⟨p', n'⟩ := h.split S'
  obtain ⟨t1, t2⟩ := h.tilt hb hB hS h1 hl
  obtain ⟨t1', t2'⟩ := h.tilt hb hB' hS' h1' hl'
  set s := ⟪ι φ, S⟫_ℂ with hs
  set s' := ⟪ι φ, S'⟫_ℂ with hs'
  set Y := (1 - √(1 - 4 * b ^ 2)) / 2 with hY
  have y1 : 1 - ‖s‖ ^ 2 ≤ Y := overlap_num (y' := 0) hb0 hb (by rw [sub_sub_cancel]; exact t1) t2
  have y2 : 1 - ‖s'‖ ^ 2 ≤ Y := overlap_num (y' := 0) hb0 hb (by rw [sub_sub_cancel]; exact t1') t2'
  rw [h1, one_pow] at n
  rw [h1', one_pow] at n'
  have e : ⟪S, S'⟫_ℂ = (starRingEnd ℂ) s * s' + ⟪S - s • ι φ, S' - s' • ι φ⟫_ℂ := by
    have q : ⟪S, ι φ⟫_ℂ = (starRingEnd ℂ) s := by rw [hs, inner_conj_symm]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hφφ, q, ← hs']
    ring
  have hY0 : 0 ≤ Y := by linarith [sq_nonneg ‖S - s • ι φ‖]
  have a1 : ‖S - s • ι φ‖ ^ 2 ≤ Y := by linarith
  have a2 : ‖S' - s' • ι φ‖ ^ 2 ≤ Y := by linarith
  have m1 : ‖S - s • ι φ‖ * ‖S' - s' • ι φ‖ ≤ Y := by nlinarith [sq_nonneg (‖S - s • ι φ‖ - ‖S' - s' • ι φ‖)]
  have hY1 : 0 ≤ 1 - Y := by rw [hY]; linarith [Real.sqrt_nonneg (1 - 4 * b ^ 2)]
  have m2 : 1 - Y ≤ ‖s‖ * ‖s'‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq (1 - Y)]
    exact mul_le_mul (by linarith) (by linarith) hY1 (by positivity)
  have m3 : ‖s‖ * ‖s'‖ ≤ ‖⟪S, S'⟫_ℂ‖ + ‖S - s • ι φ‖ * ‖S' - s' • ι φ‖ := by
    have q1 : (starRingEnd ℂ) s * s' = ⟪S, S'⟫_ℂ - ⟪S - s • ι φ, S' - s' • ι φ⟫_ℂ := by rw [e]; ring
    calc ‖s‖ * ‖s'‖ = ‖(starRingEnd ℂ) s * s'‖ := by rw [norm_mul, RCLike.norm_conj]
      _ ≤ _ := by rw [q1]; exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_inner_le_norm _ _))
  have : √(1 - 4 * b ^ 2) = 1 - Y - Y := by rw [hY]; ring
  linarith

/-- The difference of the two values, times the overlap, is the change of the disturbance between the two. -/
theorem move_eq {B B' : H →L[ℂ] H} (hBs : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ) {l l' : ℝ} {S S' : H} (hg : ⟪(l : ℂ) • S + B S, S'⟫_ℂ = ⟪S, (l' : ℂ) • S' + B' S'⟫_ℂ) :
    ((l - l' : ℝ) : ℂ) * ⟪S, S'⟫_ℂ = ⟪S, (B' - B) S'⟫_ℂ := by
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hBs] at hg
  rw [ContinuousLinearMap.sub_apply, inner_sub_right]
  push_cast
  linear_combination hg

/-- **The value moves by at most a fixed number times the change of the disturbance.** -/
theorem OneValue.move (h : OneValue ι T F φ ν) {B B' : H →L[ℂ] H} (hBs : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ) {b l l' η : ℝ} (hb0 : 0 ≤ b) (hb : 2 * b < 1) (hB : ∀ x, ‖B x‖ ≤ b * ‖x‖) (hB' : ∀ x, ‖B' x‖ ≤ b * ‖x‖)
    (hη : ∀ x, ‖(B' - B) x‖ ≤ η * ‖x‖) {S S' : H} (hS : Sol ι T B l S) (hS' : Sol ι T B' l' S') (h1 : ‖S‖ = 1) (h1' : ‖S'‖ = 1) (hl : |l - ν| ≤ b) (hl' : |l' - ν| ≤ b)
    (hg : ⟪(l : ℂ) • S + B S, S'⟫_ℂ = ⟪S, (l' : ℂ) • S' + B' S'⟫_ℂ) : |l' - l| * √(1 - 4 * b ^ 2) ≤ η := by
  have h2 := congrArg norm (move_eq hBs hg)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at h2
  have h3 : ‖⟪S, (B' - B) S'⟫_ℂ‖ ≤ η := by
    refine (norm_inner_le_norm _ _).trans ?_
    have := hη S'
    rwa [h1, one_mul, ← mul_one η, ← h1']
  calc _ ≤ |l' - l| * ‖⟪S, S'⟫_ℂ‖ := mul_le_mul_of_nonneg_left (h.overlap hb0 hb hB hB' hS hS' h1 h1' hl hl') (abs_nonneg _)
    _ ≤ η := by rw [h2]; exact h3

/-- **The new solution is close to the old one**, up to a factor. -/
theorem OneValue.drift (h : OneValue ι T F φ ν) {B B' : H →L[ℂ] H} {b l l' η : ℝ} (hb : 2 * b < 1) (hB : ∀ x, ‖B x‖ ≤ b * ‖x‖) (hη : ∀ x, ‖(B' - B) x‖ ≤ η * ‖x‖) {S S' : H}
    (hS : Sol ι T B l S) (hS' : Sol ι T B' l' S') (h1 : ‖S‖ = 1) (h1' : ‖S'‖ = 1) (hl : |l - ν| ≤ b) : (1 - 2 * b) * ‖S' - ⟪S, S'⟫_ℂ • S‖ ≤ |l' - l| + η := by
  have hSS : ⟪S, S⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h1]; norm_num
  set c := ⟪S, S'⟫_ℂ with hc
  set R := S' - c • S with hR
  have hRS : ⟪S, R⟫_ℂ = 0 := by rw [hR, inner_sub_right, inner_smul_right, hSS, mul_one, sub_self]
  set e := ((l' - l : ℝ) : ℂ) • S' + (B' - B) S' with he
  have hen : ‖e‖ ≤ |l' - l| + η := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, h1', mul_one, Complex.norm_real, Real.norm_eq_abs]
    · have := hη S'; rwa [h1', mul_one] at this
  have hRe : ∀ x, ⟪ι (T x), R⟫_ℂ = ⟪ι x, (l : ℂ) • R + B R + e⟫_ℂ := fun x => by
    rw [hR, inner_sub_right, inner_smul_right, hS x, hS' x, he]
    simp only [inner_add_right, inner_sub_right, inner_smul_right, map_sub, map_smul, ContinuousLinearMap.sub_apply]
    push_cast; ring
  obtain ⟨_, t2⟩ := h.tilt hb hB hS h1 hl
  set s := ⟪ι φ, S⟫_ℂ with hs
  have hs0 : 0 < ‖s‖ := by
    rcases (norm_nonneg s).eq_or_lt with h2 | h2
    · rw [← h2] at t2; norm_num at t2
    · exact h2
  -- a combination at right angles to `φ`
  set d := ⟪ι φ, R⟫_ℂ with hd
  set x₀ := d • S - s • R with hx
  have hperp : ⟪ι φ, x₀⟫_ℂ = 0 := by rw [hx, inner_sub_right, inner_smul_right, inner_smul_right, ← hs, ← hd]; ring
  have hlow := h.lower (l := ν) (g := 1) one_pos (fun _ h => h) (S := x₀) (R := ((l - ν : ℝ) : ℂ) • x₀ + B x₀ - s • e) hperp fun x => by
    simp only [hx, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hS x, hRe x]
    push_cast; ring
  rw [one_mul] at hlow
  have hbound : ‖((l - ν : ℝ) : ℂ) • x₀ + B x₀ - s • e‖ ≤ 2 * b * ‖x₀‖ + ‖s‖ * (|l' - l| + η) := by
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) (by rw [norm_smul]; exact mul_le_mul_of_nonneg_left hen (norm_nonneg _)))
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    linarith [hB x₀, mul_le_mul_of_nonneg_right hl (norm_nonneg x₀)]
  have hxn : ‖s‖ * ‖R‖ ≤ ‖x₀‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    have h5 : ⟪d • S, s • R⟫_ℂ = 0 := by rw [inner_smul_left, inner_smul_right, hRS, mul_zero, mul_zero]
    rw [hx, @norm_sub_sq ℂ, h5, map_zero, mul_zero, sub_zero, norm_smul s, mul_pow]
    linarith [sq_nonneg ‖d • S‖]
  have h6 : (1 - 2 * b) * (‖s‖ * ‖R‖) ≤ ‖s‖ * (|l' - l| + η) := (mul_le_mul_of_nonneg_left hxn (by linarith)).trans (by linarith)
  exact le_of_mul_le_mul_left (by linarith [h6] : ‖s‖ * ((1 - 2 * b) * ‖R‖) ≤ ‖s‖ * (|l' - l| + η)) hs0

/-- **The slope of the value**, with an error of second order. -/
theorem OneValue.slope (h : OneValue ι T F φ ν) {B B' : H →L[ℂ] H} (hBs : ∀ x y, ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ) {b l l' η : ℝ} (hb0 : 0 ≤ b) (hb : 2 * b < 1) (hB : ∀ x, ‖B x‖ ≤ b * ‖x‖) (hB' : ∀ x, ‖B' x‖ ≤ b * ‖x‖)
    (hη0 : 0 ≤ η) (hη : ∀ x, ‖(B' - B) x‖ ≤ η * ‖x‖) {S S' : H} (hS : Sol ι T B l S) (hS' : Sol ι T B' l' S') (h1 : ‖S‖ = 1) (h1' : ‖S'‖ = 1) (hl : |l - ν| ≤ b) (hl' : |l' - ν| ≤ b)
    (hg : ⟪(l : ℂ) • S + B S, S'⟫_ℂ = ⟪S, (l' : ℂ) • S' + B' S'⟫_ℂ) :
    |l' - l + (⟪S, (B' - B) S⟫_ℂ).re| ≤ 2 / ((1 - 2 * b) * (1 - 4 * b ^ 2)) * η ^ 2 := by
  set κ := √(1 - 4 * b ^ 2) with hκ
  have hk2 : κ ^ 2 = 1 - 4 * b ^ 2 := Real.sq_sqrt (by nlinarith)
  have hk0 : 0 < κ := Real.sqrt_pos.2 (by nlinarith)
  have hk1 : κ ≤ 1 := by nlinarith [sq_nonneg b]
  have ov := h.overlap hb0 hb hB hB' hS hS' h1 h1' hl hl'
  have mv := h.move hBs hb0 hb hB hB' hη hS hS' h1 h1' hl hl' hg
  have dr := h.drift hb hB hη hS hS' h1 h1' hl
  have me := move_eq hBs hg
  set c := ⟪S, S'⟫_ℂ with hc
  set R := S' - c • S with hR
  have hS'e : S' = c • S + R := by rw [hR, add_sub_cancel]
  have e1 : ⟪S, (B' - B) S'⟫_ℂ = c * ⟪S, (B' - B) S⟫_ℂ + ⟪S, (B' - B) R⟫_ℂ := by
    conv_lhs => rw [hS'e, map_add, map_smul, inner_add_right, inner_smul_right]
  rw [e1] at me
  have e2 : c * (((l' - l : ℝ) : ℂ) + ⟪S, (B' - B) S⟫_ℂ) = -⟪S, (B' - B) R⟫_ℂ := by push_cast at me ⊢; linear_combination -me
  have b1 : ‖⟪S, (B' - B) R⟫_ℂ‖ ≤ η * ‖R‖ := (norm_inner_le_norm _ _).trans (by rw [h1, one_mul]; exact hη R)
  have b2 : κ * ‖((l' - l : ℝ) : ℂ) + ⟪S, (B' - B) S⟫_ℂ‖ ≤ η * ‖R‖ := by
    refine (mul_le_mul_of_nonneg_right ov (norm_nonneg _)).trans ?_
    rw [← norm_mul, e2, norm_neg]; exact b1
  have b3 : |l' - l + (⟪S, (B' - B) S⟫_ℂ).re| ≤ ‖((l' - l : ℝ) : ℂ) + ⟪S, (B' - B) S⟫_ℂ‖ := by
    refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
    rw [Complex.add_re, Complex.ofReal_re]
  have hb' : 0 < 1 - 2 * b := by linarith
  -- put the three bounds together
  have b4 : κ * ((1 - 2 * b) * ‖R‖) ≤ 2 * η := by
    calc κ * ((1 - 2 * b) * ‖R‖) ≤ κ * (|l' - l| + η) := mul_le_mul_of_nonneg_left dr hk0.le
      _ = |l' - l| * κ + κ * η := by ring
      _ ≤ η + 1 * η := add_le_add mv (mul_le_mul_of_nonneg_right hk1 hη0)
      _ = 2 * η := by ring
  rw [← hk2, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖((l' - l : ℝ) : ℂ) + ⟪S, (B' - B) S⟫_ℂ‖ * ((1 - 2 * b) * κ ^ 2) := mul_le_mul_of_nonneg_right b3 (by positivity)
    _ = κ * (1 - 2 * b) * (κ * ‖((l' - l : ℝ) : ℂ) + ⟪S, (B' - B) S⟫_ℂ‖) := by ring
    _ ≤ κ * (1 - 2 * b) * (η * ‖R‖) := mul_le_mul_of_nonneg_left b2 (by positivity)
    _ = η * (κ * ((1 - 2 * b) * ‖R‖)) := by ring
    _ ≤ η * (2 * η) := mul_le_mul_of_nonneg_left b4 hη0
    _ = 2 * η ^ 2 := by ring

end RH.DiracTwistor
