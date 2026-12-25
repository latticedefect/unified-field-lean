import Vendor.Whole.Dec23.OneBox.OneBox
import Vendor.Whole.Dec23.TransferOperator.KernelChain
import Vendor.Whole.Dec25.PictureJoins.WalkRatio
import Vendor.Whole.Nov17.YmGapNewer.HorizonFlip

/-!
# One negative square: the Brandt walk and the Yang–Mills transfer operator

For a symmetric operator `T` on a real Hilbert space and `w ≥ 0` let `pencil T w u = w²‖u‖² - ‖T u‖²`. On the Brandt tower this
is `RH.BrandtTower.pen`, `4ℓ⟨u, u⟩ - ⟨T_ℓ u, T_ℓ u⟩` (`Definitions/Def_RH_BrandtTower_Pencil.lean:36`); on ym_gap's chamber it is
`YangMills.pencil`, `w²‖u‖² - ‖e^{-ℓH}u‖²` (`.lake/ym_gap/YMGap/KreinPencil.lean`), whose `contractsAt_iff_no_negPlane` is the model
of the first theorem here.

* **`hasRatio_iff_no_negPlane`**: for `T` symmetric with some ratio below one and `0 ≤ r < 1`: `HasRatio T r` exactly when
  `pencil T (r‖T‖)` has no negative-definite plane.
* `brandt_no_negPlane`: at the Brandt half-step the statement is a theorem, `w = 2√q/(q + 1)` (`halfStep_hasRatio`);
  `brandt_pencil`: there `(q + 1)² pencil = 4q‖u‖² - ‖(q + 1)T u‖²`, the shape of `pen`.
* **`uniformGap_iff_no_negPlane`**: at the Yang–Mills transfer operator the same statement, with one `r = e^{-δ}` for every large
  side, is `UniformGap`.
* `gapAbove_iff_foldHorizon`: ym_gap's theorem of that name (`.lake/ym_gap/YMGap/HorizonFlip.lean:666`), cut from the build copy
  because it was stated on the chamber; its proof uses only a map and its square, so it is stated for one here.
* **`hasRatio_iff_foldHorizon`**: for the transfer operator and `q > 1`, `HasRatio (transfer N L β) q^{-1/2}` exactly when the
  horizon function of the hole of `q` is nonnegative on the step `T/‖T‖`.

Used by name: `HasRatio`, `transfer`, `norm_le_of_ratio`, `transfer_hasRatio`, `UniformGap`, `halfStep_hasRatio`, `foldASq`,
`foldMass`. New: the statement for an abstract operator, the converse from no negative plane to the ratio, and the two joins.
-/

set_option autoImplicit false

noncomputable section

namespace RH.YmChainJoins

open StatementsV3 RH.TransferOperator YangMills.HorizonFlip

section abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **The pencil of a step**: `w²‖u‖² - ‖T u‖²`. -/
def pencil (T : H →L[ℝ] H) (w : ℝ) (u : H) : ℝ := w ^ 2 * ‖u‖ ^ 2 - ‖T u‖ ^ 2

/-- A negative-definite plane of the pencil, spanned by `u` and `v`. -/
def NegPlane (T : H →L[ℝ] H) (w : ℝ) (u v : H) : Prop :=
  LinearIndependent ℝ ![u, v] ∧ ∀ a b : ℝ, (a, b) ≠ 0 → pencil T w (a • u + b • v) < 0

/-- A contraction off one vector leaves no negative-definite plane. -/
theorem no_negPlane_of_contracts {T : H →L[ℝ] H} {w : ℝ} {Ω : H} (h : ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ w * ‖f‖) (u v : H) :
    ¬ NegPlane T w u v := by
  rintro ⟨-, hneg⟩
  obtain ⟨a, b, hab, hz⟩ : ∃ a b : ℝ, (a, b) ≠ 0 ∧ a * inner ℝ Ω u + b * inner ℝ Ω v = 0 := by
    by_cases h0 : inner ℝ Ω u = 0
    · exact ⟨1, 0, by simp, by rw [h0]; ring⟩
    · exact ⟨inner ℝ Ω v, -inner ℝ Ω u, fun h1 => h0 (neg_eq_zero.1 (congrArg Prod.snd h1)), by ring⟩
  have h1 := h (a • u + b • v) (by rw [inner_add_right, inner_smul_right, inner_smul_right]; exact hz)
  have h2 := hneg a b hab
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow] at h3
  unfold pencil at h2
  linarith

/-- With a top vector of eigenvalue `λ > w`, no negative-definite plane gives the contraction off it. -/
theorem contracts_of_no_negPlane {T : H →L[ℝ] H} (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {lam w : ℝ} {Ω : H} (hw : 0 ≤ w)
    (hwl : w < lam) (hΩ : ‖Ω‖ = 1) (hT : T Ω = lam • Ω) (h : ∀ u v, ¬ NegPlane T w u v) (f : H) (hf : inner ℝ Ω f = 0) :
    ‖T f‖ ≤ w * ‖f‖ := by
  by_contra hcon
  rw [not_le] at hcon
  have hneg : pencil T w f < 0 := by
    have := pow_lt_pow_left₀ hcon (mul_nonneg hw (norm_nonneg f)) two_ne_zero
    rw [mul_pow] at this
    unfold pencil
    linarith
  have hf0 : f ≠ 0 := by rintro rfl; simp [pencil] at hneg
  have hTf : inner ℝ Ω (T f) = 0 := by
    have h1 : inner ℝ (T Ω) f = inner ℝ Ω (T f) := hs Ω f
    rw [← h1, hT, real_inner_smul_left, hf, mul_zero]
  have hsplit : ∀ a b : ℝ, pencil T w (a • Ω + b • f) = a ^ 2 * (w ^ 2 - lam ^ 2) + b ^ 2 * pencil T w f := fun a b => by
    unfold pencil
    rw [map_add, map_smul, map_smul, hT, @norm_add_sq_real, @norm_add_sq_real]
    simp only [real_inner_smul_left, inner_smul_right, hf, hTf, norm_smul, hΩ, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  refine h Ω f ⟨?_, fun a b hab => ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 : inner ℝ Ω (s • Ω + t • f) = 0 := by rw [hst, inner_zero_right]
    rw [inner_add_right, inner_smul_right, inner_smul_right, hf, real_inner_self_eq_norm_sq, hΩ] at h1
    have hs0 : s = 0 := by linarith
    subst hs0
    rw [zero_smul, zero_add] at hst
    exact ⟨rfl, (smul_eq_zero.1 hst).resolve_right hf0⟩
  · rw [hsplit]
    have h1 : w ^ 2 - lam ^ 2 < 0 := by nlinarith
    rcases eq_or_ne a 0 with rfl | ha
    · have hb : b ≠ 0 := by rintro rfl; exact hab rfl
      have := mul_neg_of_pos_of_neg (show 0 < b ^ 2 by positivity) hneg
      linarith
    · have h2 := mul_neg_of_pos_of_neg (show 0 < a ^ 2 by positivity) h1
      have h3 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) hneg.le
      linarith

/-- The top eigenvalue of a ratio at most one is the norm. -/
theorem norm_eq_top [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {T : H →L[ℝ] H}
    (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {lam r : ℝ} {Ω : H} (hl : 0 < lam) (hr : r ≤ 1) (hΩ : ‖Ω‖ = 1) (hT : T Ω = lam • Ω)
    (hf : ∀ f, inner ℝ Ω f = 0 → ‖T f‖ ≤ r * lam * ‖f‖) : ‖T‖ = lam := by
  refine le_antisymm (T.opNorm_le_bound hl.le (norm_le_of_ratio hs hl hr hΩ hT hf)) ?_
  have := T.le_opNorm Ω
  rwa [hT, norm_smul, hΩ, mul_one, mul_one, Real.norm_eq_abs, abs_of_pos hl] at this

/-- **The ratio is "at most one negative square"**: for a symmetric operator with a gap of any size and `0 ≤ r < 1`,
`HasRatio T r` holds exactly when `(r‖T‖)²‖u‖² - ‖T u‖²` has no negative-definite plane. -/
theorem hasRatio_iff_no_negPlane [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {T : H →L[ℝ] H}
    (hs : (T : H →ₗ[ℝ] H).IsSymmetric) {r₀ : ℝ} (hr₀ : r₀ < 1) (h₀ : HasRatio T r₀) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasRatio T r ↔ ∀ u v, ¬ NegPlane T (r * ‖T‖) u v := by
  constructor
  · rintro ⟨lam, Ω, hl, hΩ, hT, hf⟩
    rw [norm_eq_top hs hl hr1.le hΩ hT hf]
    exact no_negPlane_of_contracts hf
  · intro h
    obtain ⟨lam, Ω, hl, hΩ, hT, hf⟩ := h₀
    rw [norm_eq_top hs hl hr₀.le hΩ hT hf] at h
    exact ⟨lam, Ω, hl, hΩ, hT, contracts_of_no_negPlane hs (mul_nonneg hr0 hl.le) (mul_lt_of_lt_one_left hl hr1) hΩ hT h⟩

/-! ## The horizon function of the step -/

/-- ym_gap's `GapAbove` (`.lake/ym_gap/YMGap/SecondDifference.lean:73`) for one step `E` in place of `e^{-ℓH}`:
`κ‖u‖² - (1 + κ)‖E u‖² + ‖E E u‖² ≥ 0` for every `u`. -/
def GapAbove (E : H →L[ℝ] H) (κ : ℝ) : Prop :=
  ∀ u, 0 ≤ κ * ‖u‖ ^ 2 - (1 + κ) * ‖E u‖ ^ 2 + ‖E (E u)‖ ^ 2

/-- **ym_gap's `gapAbove_iff_foldHorizon`**: the gap inequality at `κ = 1/q` is that the horizon function of the hole of `q` is
nonnegative on the step. -/
theorem gapAbove_iff_foldHorizon {E : H →L[ℝ] H} {q : ℝ} (hq : 0 < q) :
    GapAbove E q⁻¹ ↔ ∀ u, 0 ≤ foldASq (q + 1) * ‖u‖ ^ 2 - 2 * foldMass (q + 1) * (q / 2) * ‖E u‖ ^ 2 +
      (q / 2) ^ 2 * ‖E (E u)‖ ^ 2 := by
  have key : ∀ x y z : ℝ, foldASq (q + 1) * x - 2 * foldMass (q + 1) * (q / 2) * y + (q / 2) ^ 2 * z =
      q ^ 2 / 4 * (q⁻¹ * x - (1 + q⁻¹) * y + z) := by
    intro x y z
    unfold foldASq foldMass
    field_simp
    ring
  have hpos : 0 < q ^ 2 / 4 := by positivity
  unfold GapAbove
  constructor
  · intro h u
    rw [key]
    exact mul_nonneg hpos.le (h u)
  · intro h u
    have h1 := h u
    rw [key] at h1
    exact (mul_nonneg_iff_of_pos_left hpos).mp h1

/-- A ratio `r ≤ 1` gives the gap inequality at `κ = r²` for the step normalised to fix the top vector. -/
theorem gapAbove_of_contracts {E : H →L[ℝ] H} (hs : (E : H →ₗ[ℝ] H).IsSymmetric) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {Ω : H}
    (hΩ : ‖Ω‖ = 1) (hE : E Ω = Ω) (hf : ∀ f, inner ℝ Ω f = 0 → ‖E f‖ ≤ r * ‖f‖) : GapAbove E (r ^ 2) := by
  intro u
  set a := inner ℝ Ω u with ha
  set f := u - a • Ω with hfd
  have hsym : ∀ x y, inner ℝ (E x) y = inner ℝ x (E y) := fun x y => hs x y
  have hfo : inner ℝ Ω f = 0 := by
    rw [hfd, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hΩ, ← ha]; ring
  have ho : ∀ g, inner ℝ Ω g = 0 → inner ℝ Ω (E g) = 0 := fun g hg => by rw [← hsym, hE, hg]
  have hn : ∀ g, inner ℝ Ω g = 0 → ‖a • Ω + g‖ ^ 2 = a ^ 2 + ‖g‖ ^ 2 := fun g hg => by
    rw [@norm_add_sq_real, real_inner_smul_left, hg, norm_smul, hΩ, Real.norm_eq_abs, mul_one, sq_abs]; ring
  have hu : u = a • Ω + f := by rw [hfd]; abel
  have e1 : E u = a • Ω + E f := by rw [hu, map_add, map_smul, hE]
  have e2 : E (E u) = a • Ω + E (E f) := by rw [e1, map_add, map_smul, hE]
  rw [e2, e1, hn _ (ho _ (ho _ hfo)), hn _ (ho _ hfo)]
  conv_rhs => rw [hu, hn _ hfo]
  have h1 := hf f hfo
  have h2 : ‖E f‖ ^ 2 ≤ ‖f‖ * ‖E (E f)‖ := by
    rw [← real_inner_self_eq_norm_sq, hsym]; exact real_inner_le_norm _ _
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow] at h3
  have hr2 : r ^ 2 ≤ 1 := pow_le_one₀ hr0 hr1
  have key : 0 ≤ r ^ 2 * ‖f‖ ^ 2 - (1 + r ^ 2) * ‖E f‖ ^ 2 + ‖E (E f)‖ ^ 2 := by
    rcases (norm_nonneg f).eq_or_lt with h0 | h0
    · have : f = 0 := norm_eq_zero.1 h0.symm
      rw [this]; simp
    · have h4 : (‖E f‖ ^ 2) ^ 2 ≤ ‖f‖ ^ 2 * ‖E (E f)‖ ^ 2 := by
        have := pow_le_pow_left₀ (sq_nonneg _) h2 2
        rwa [mul_pow] at this
      have h5 : ‖E f‖ ^ 2 ≤ ‖f‖ ^ 2 := h3.trans (mul_le_of_le_one_left (sq_nonneg _) hr2)
      have h6 := mul_nonneg (sub_nonneg.2 h5) (sub_nonneg.2 h3)
      have h7 : 0 ≤ ‖f‖ ^ 2 * (r ^ 2 * ‖f‖ ^ 2 - (1 + r ^ 2) * ‖E f‖ ^ 2 + ‖E (E f)‖ ^ 2) := by nlinarith
      exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h7
  nlinarith

end abstract

/-! ## The Brandt walk: proved -/

section brandt

open YangMills (HalfStepFamily)
open RH.PictureJoins

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **At the Brandt half-step the pencil has at most one negative square**, under the bound of Ramanujan of the family. -/
theorem brandt_no_negPlane (F : HalfStepFamily ι) (hR : F.Ramanujan) (u v : EuclideanSpace ℝ ι) :
    ¬ NegPlane (halfStepCLM F) F.r u v :=
  no_negPlane_of_contracts (Ω := vacuum F) (norm_halfStepCLM_le F hR) u v

omit [Nonempty ι] in
/-- With the step multiplied back by `q + 1` the pencil is `4q‖u‖² - ‖T_q u‖²`, the tower's `pen q u u`. -/
theorem brandt_pencil (F : HalfStepFamily ι) (u : EuclideanSpace ℝ ι) :
    ((F.q : ℝ) + 1) ^ 2 * pencil (halfStepCLM F) F.r u =
      4 * F.q * ‖u‖ ^ 2 - ‖((F.q : ℝ) + 1) • halfStepCLM F u‖ ^ 2 := by
  have hQ : (F.q : ℝ) + 1 ≠ 0 := by positivity
  unfold pencil
  rw [F.r_sq_vendored, HalfStepFamily.kappa, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

end brandt

/-! ## Yang–Mills: the open statement -/

section transfer

variable (N L : ℕ) [NeZero L]

/-- **The transfer operator has the ratio `r` exactly when its pencil has at most one negative square.** -/
theorem transfer_hasRatio_iff_no_negPlane {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasRatio (transfer N L β) r ↔ ∀ u v, ¬ NegPlane (transfer N L β) (r * ‖transfer N L β‖) u v := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨r₀, -, hr₀, h₀⟩ := transfer_hasRatio N L hβ
  exact hasRatio_iff_no_negPlane (transfer_symm N L β) hr₀ h₀ hr0 hr1

/-- **`UniformGap` is one pencil with at most one negative square at every large side.** -/
theorem uniformGap_iff_no_negPlane {β : ℝ} (hβ : 0 ≤ β) :
    UniformGap N β ↔ ∃ δ : ℝ, 0 < δ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ u v, ¬ NegPlane (transfer N L β) (Real.exp (-δ) * ‖transfer N L β‖) u v := by
  unfold UniformGap
  refine exists_congr fun δ => and_congr_right fun hδ => exists_congr fun L₀ => ?_
  refine forall_congr' fun L => forall_congr' fun _ => forall_congr' fun _ => ?_
  exact transfer_hasRatio_iff_no_negPlane N L hβ (Real.exp_pos _).le (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith))

/-- The transfer step normalised to fix its top vector. -/
def unitStep (β : ℝ) : L2 (sliceHaar N L) →L[ℝ] L2 (sliceHaar N L) := ‖transfer N L β‖⁻¹ • transfer N L β

/-- **The ratio of the transfer operator is the gap inequality of its unit step**, `κ = r²`. -/
theorem hasRatio_iff_gapAbove {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasRatio (transfer N L β) r ↔ GapAbove (unitStep N L β) (r ^ 2) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hsy := transfer_symm N L β
  constructor
  · rintro ⟨lam, Ω, hl, hΩ, hT, hf⟩
    have hn := norm_eq_top hsy hl hr1.le hΩ hT hf
    refine gapAbove_of_contracts (Ω := Ω) (fun x y => ?_) hr0 hr1.le hΩ ?_ fun f h0 => ?_
    · have h := hsy x y
      show inner ℝ (‖transfer N L β‖⁻¹ • transfer N L β x) y = inner ℝ x (‖transfer N L β‖⁻¹ • transfer N L β y)
      rw [real_inner_smul_left, inner_smul_right]
      exact congrArg _ h
    · show ‖transfer N L β‖⁻¹ • transfer N L β Ω = Ω
      rw [hn, hT, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    · show ‖‖transfer N L β‖⁻¹ • transfer N L β f‖ ≤ r * ‖f‖
      rw [hn, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl), inv_mul_le_iff₀ hl]
      have := hf f h0
      linarith
  · intro h
    obtain ⟨r₀, hr₀0, hr₀, lam, Ω, hl, hΩ, hT, hf⟩ := transfer_hasRatio N L hβ
    have hn := norm_eq_top hsy hl hr₀.le hΩ hT hf
    refine hasRatio_of_eigen (kerOp_compact (sliceHaar N L) (transferKernel N L β)) hsy (transfer_nonneg N L hβ) hl hr₀ hr0 hΩ hT
      hf fun κ η hκ hη hek ho => ?_
    have he : transfer N L β η = κ • η := hek
    have h1 := h η
    have e1 : unitStep N L β η = (κ / lam) • η := by
      show ‖transfer N L β‖⁻¹ • transfer N L β η = _
      rw [hn, he, smul_smul, div_eq_inv_mul]
    have hs0 : 0 < κ / lam := div_pos hκ hl
    rw [e1, map_smul, e1, smul_smul, norm_smul, norm_smul, hη, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs,
      sq_abs] at h1
    have h2 : κ / lam ≤ r₀ := by
      have := hf η ho
      rw [he, norm_smul, hη, mul_one, mul_one, Real.norm_eq_abs, abs_of_pos hκ] at this
      exact (div_le_iff₀ hl).2 this
    have h3 : 0 < 1 - (κ / lam) ^ 2 := by nlinarith
    have h4 : 0 ≤ (1 - (κ / lam) ^ 2) * (r ^ 2 - (κ / lam) ^ 2) := by nlinarith
    have h5 := (mul_nonneg_iff_of_pos_left h3).1 h4
    exact (div_le_iff₀ hl).1 (le_of_sq_le_sq (by linarith) hr0)

/-- **The lattice gap is the horizon function of a hole**: for `q > 1` the transfer operator has the ratio `1/√q` exactly when
the horizon function of the hole of `q` is nonnegative on its unit step. -/
theorem hasRatio_iff_foldHorizon {β : ℝ} (hβ : 0 ≤ β) {q : ℝ} (hq : 1 < q) :
    HasRatio (transfer N L β) (√q)⁻¹ ↔ ∀ u, 0 ≤ foldASq (q + 1) * ‖u‖ ^ 2 -
      2 * foldMass (q + 1) * (q / 2) * ‖unitStep N L β u‖ ^ 2 + (q / 2) ^ 2 * ‖unitStep N L β (unitStep N L β u)‖ ^ 2 := by
  have h1 : 1 < √q := by rw [Real.lt_sqrt zero_le_one]; simpa using hq
  rw [hasRatio_iff_gapAbove N L hβ (by positivity) (inv_lt_one_of_one_lt₀ h1), inv_pow, Real.sq_sqrt (by linarith)]
  exact gapAbove_iff_foldHorizon (by linarith)

end transfer

end RH.YmChainJoins

#print axioms RH.YmChainJoins.hasRatio_iff_no_negPlane
#print axioms RH.YmChainJoins.brandt_no_negPlane
#print axioms RH.YmChainJoins.brandt_pencil
#print axioms RH.YmChainJoins.uniformGap_iff_no_negPlane
#print axioms RH.YmChainJoins.gapAbove_iff_foldHorizon
#print axioms RH.YmChainJoins.hasRatio_iff_foldHorizon
