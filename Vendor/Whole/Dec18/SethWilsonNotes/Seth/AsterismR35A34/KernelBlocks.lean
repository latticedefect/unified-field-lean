import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35A34.KernelAction

set_option autoImplicit false

open MeasureTheory StatementsV3 WithLp

noncomputable section
namespace R35.HaarKernel

/-- The four continuous kernels after orthogonal splitting in both variables. -/
def ka (k : K) := eraseI (eraseO k)
def kb (k : K) := eraseI k - ka k
def kc (k : K) := eraseO k - ka k
def kd (k : K) := k - eraseO k - kb k

def A (k : K) := (mean.comp (action k)).comp lift
def B (k : K) := (mean.comp (action k)).comp inc
def C (k : K) := (center.comp (action k)).comp lift
def D (k : K) := (center.comp (action k)).comp inc

def transfer (k : K) : SumL →L[ℝ] SumL := (pack.comp (action k)).comp unpack

theorem intertwine (k : K) (f : L) : unpack (transfer k (pack f)) = action k f := by
  change unpack (pack (action k (unpack (pack f)))) = _
  rw [unpack_pack, unpack_pack]

theorem transfer_eq (k : K) (z : SumL) :
    transfer k z = toLp 2 (A k z.fst + B k z.snd, C k z.fst + D k z.snd) := by
  change pack (action k (lift z.fst + inc z.snd)) = _
  rw [map_add, map_add]
  rfl

theorem ka_apply (k : K) (I O : G) :
    ka k (I,O) = ∫ x, ∫ y, k (x,y) ∂H ∂H := by
  simp only [ka, eraseI_apply, eraseO_apply]

theorem hsSq_ka (k : K) : hsSq (ka k) = (∫ x, ∫ y, k (x,y) ∂H ∂H) ^ 2 := by
  simp only [hsSq, ka_apply, integral_const, probReal_univ, one_smul]

theorem center_lift (r : ℝ) : center (lift r) = 0 := by
  apply Subtype.ext
  change inc (center (lift r)) = 0
  rw [inc_center, mean_lift, sub_self]

theorem ka_action (k : K) (f : L) :
    action (ka k) f = lift (mean (action k (lift (mean f)))) := by
  rw [ka, action_eraseI, action_eraseO]

theorem kb_action (k : K) (z : Z) : action (kb k) (inc z) = lift (B k z) := by
  rw [kb, action_sub, action_eraseI, ka_action, mean_inc]
  simp only [map_zero, sub_zero]
  rfl

theorem kc_action (k : K) (r : ℝ) : action (kc k) (lift r) = inc (C k r) := by
  change action (kc k) (lift r) = inc (center (action k (lift r)))
  rw [kc, action_sub, action_eraseO, ka_action, mean_lift, inc_center]

theorem kd_action (k : K) (z : Z) : action (kd k) (inc z) = inc (D k z) := by
  change action (kd k) (inc z) = inc (center (action k (inc z)))
  rw [kd, action_sub, action_sub, action_eraseO, kb_action, inc_center, mean_inc]
  simp only [map_zero, sub_zero]
  rfl

theorem A_le (k : K) : ‖A k‖ ≤ Real.sqrt (hsSq (ka k)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro r
  have he : action (ka k) (lift r) = lift (A k r) := by
    rw [ka_action, mean_lift]
    rfl
  have h := action_bound (ka k) (lift r)
  rwa [he, norm_lift, norm_lift] at h

theorem B_le (k : K) : ‖B k‖ ≤ Real.sqrt (hsSq (kb k)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  have h := action_bound (kb k) (inc z)
  rw [kb_action, norm_lift] at h
  exact h

theorem C_le (k : K) : ‖C k‖ ≤ Real.sqrt (hsSq (kc k)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro r
  have h := action_bound (kc k) (lift r)
  rw [kc_action, norm_lift] at h
  exact h

theorem D_le (k : K) : ‖D k‖ ≤ Real.sqrt (hsSq (kd k)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro z
  have h := action_bound (kd k) (inc z)
  rw [kd_action] at h
  exact h

end R35.HaarKernel
