import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Concavity.Envelope

set_option autoImplicit false

namespace R35

open WithLp

/-- Pointwise sum of the three squares remaining outside the leading corner. -/
theorem off_action_le (b c d u v : ℝ) :
    (b * v) ^ 2 + (c * u + d * v) ^ 2 ≤ (b ^ 2 + c ^ 2 + d ^ 2) * (u ^ 2 + v ^ 2) := by
  nlinarith only [sq_nonneg (b * u), sq_nonneg (c * v - d * u)]

section
variable {𝕜 E F U V : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup U] [NormedAddCommGroup V]
  [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 U] [NormedSpace 𝕜 V]

private theorem row_le (A : E →L[𝕜] U) (B : F →L[𝕜] U) {a b : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) (x : E) (y : F) :
    ‖A x + B y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
  (norm_add_le _ _).trans (add_le_add
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))
    ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))))

private theorem main_action_le (A : E →L[𝕜] U) (B : F →L[𝕜] U)
    (C : E →L[𝕜] V) (D : F →L[𝕜] V) {a b c d : ℝ}
    (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) (hc : ‖C‖ ≤ c) (hd : ‖D‖ ≤ d)
    (z : WithLp 2 (E × F)) :
    ‖toLp 2 (A z.fst + B z.snd, C z.fst + D z.snd)‖ ≤ block a b c d * ‖z‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (block_nonneg _ _ _ _) (norm_nonneg _))
  rw [prod_norm_sq_eq_of_L2, mul_pow, prod_norm_sq_eq_of_L2 z]
  exact (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (row_le A B ha hb z.fst z.snd) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (row_le C D hc hd z.fst z.snd) 2)).trans
    (block_action_le _ _ _ _ _ _)

private theorem residual_action_le (X : F →L[𝕜] U) (Y : E →L[𝕜] V)
    (Z : F →L[𝕜] V) {r : ℝ} (hr : 0 ≤ r) (h : ‖X‖ ^ 2 + ‖Y‖ ^ 2 + ‖Z‖ ^ 2 ≤ r ^ 2)
    (z : WithLp 2 (E × F)) :
    ‖toLp 2 (X z.snd, Y z.fst + Z z.snd)‖ ≤ r * ‖z‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hr (norm_nonneg _))
  rw [prod_norm_sq_eq_of_L2, mul_pow, prod_norm_sq_eq_of_L2 z]
  exact (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm z.snd) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (row_le Y Z le_rfl le_rfl z.fst z.snd) 2)).trans
    ((off_action_le _ _ _ _ _).trans (mul_le_mul_of_nonneg_right h (by positivity)))

/-- A decomposition of the actual operator on two ℓ² direct sums. The
remainder has three blocks. Their squared operator norms can in particular
be bounded by squared Hilbert–Schmidt norms. -/
def OperatorSplit (T : WithLp 2 (E × F) →L[𝕜] WithLp 2 (U × V)) (a b c d r : ℝ) : Prop :=
  ∃ (A : E →L[𝕜] U) (B : F →L[𝕜] U) (C : E →L[𝕜] V) (D : F →L[𝕜] V)
      (X : F →L[𝕜] U) (Y : E →L[𝕜] V) (Z : F →L[𝕜] V),
    ‖A‖ ≤ a ∧ ‖B‖ ≤ b ∧ ‖C‖ ≤ c ∧ ‖D‖ ≤ d ∧
      ‖X‖ ^ 2 + ‖Y‖ ^ 2 + ‖Z‖ ^ 2 ≤ r ^ 2 ∧
      ∀ z, T z = toLp 2 (A z.fst + B z.snd, C z.fst + D z.snd) +
        toLp 2 (X z.snd, Y z.fst + Z z.snd)

theorem OperatorSplit.opNorm_le {T : WithLp 2 (E × F) →L[𝕜] WithLp 2 (U × V)}
    {a b c d r : ℝ} (h : OperatorSplit T a b c d r) (hr : 0 ≤ r) :
    ‖T‖ ≤ block a b c d + r := by
  obtain ⟨A, B, C, D, X, Y, Z, ha, hb, hc, hd, hxyz, he⟩ := h
  refine T.opNorm_le_bound (add_nonneg (block_nonneg _ _ _ _) hr) (fun z => ?_)
  rw [he z, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (main_action_le A B C D ha hb hc hd z)
    (residual_action_le X Y Z hr hxyz z))

end

end R35
