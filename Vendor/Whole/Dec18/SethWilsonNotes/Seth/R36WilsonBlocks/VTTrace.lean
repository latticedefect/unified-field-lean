import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VTLayer

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L


/-- Charge is zero for a bin of zero mass. -/
def responseCharge (β : ℝ) (S R : Finset (Link L)) (x : Ω) (X : C(Ω,ℝ)) : ℝ :=
  let Z := rowResponse β S R x X
  total β S x (Z*Z) / total β S x X

def responseSum (β : ℝ) (S R : Finset (Link L)) (x : Ω) (z : LatticeSite L) (N : ℕ) : ℝ :=
  ∑ i, responseCharge β S R x (phaseProbes z N i)

omit [NeZero L] in
theorem probe_nonneg (z : LatticeSite L) (N : ℕ) (i : Fin (N+1)) (u : Ω) :
    0 ≤ phaseProbes z N i u := hat_nonneg N i (faceMap z u)

omit [NeZero L] in
theorem probe_sum (z : LatticeSite L) (N : ℕ) :
    ∑ i, phaseProbes z N i = 1 := by
  ext u
  rw [ContinuousMap.sum_apply]
  exact hat_sum N (faceMap z u)

def layerLoss (β : ℝ) (S R D : Finset (Link L)) (x : Ω) (z : LatticeSite L) (N : ℕ) : ℝ :=
  ∑ i, let X := phaseProbes z N i
       let Z := rowResponse β S D x X - rowResponse β S R x X
       total β S x (Z*Z) / total β S x X

theorem sum_drop (β : ℝ) (S R D : Finset (Link L)) (x : Ω) (hr : R ⊆ S) (hd : D ⊆ R)
    (z : LatticeSite L) (N : ℕ) :
    responseSum β S R x z N + layerLoss β S R D x z N = responseSum β S D x z N := by
  unfold responseSum layerLoss responseCharge
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  rw [← add_div, response_drop β S R D x hr hd]

theorem sum_mono (β : ℝ) (S R D : Finset (Link L)) (x : Ω) (hr : R ⊆ S) (hd : D ⊆ R)
    (z : LatticeSite L) (N : ℕ) :
    responseSum β S R x z N ≤ responseSum β S D x z N := by
  rw [← sum_drop β S R D x hr hd]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => div_nonneg
    (total_nonneg β S x _ (fun _ => mul_self_nonneg _))
    (total_nonneg β S x _ (probe_nonneg z N i)))

private theorem qt_bound (b m n : ℝ) (hm : 0 ≤ m)
    (h : ∀ r : ℝ, 0 ≤ r^2*m + n - 2*r*b) : b^2 ≤ m*n := by
  rcases hm.eq_or_lt with he | hp
  · subst m
    by_cases hb : b = 0
    · simp [hb]
    have hu := h ((n+1)/(2*b))
    have hv : 2*((n+1)/(2*b))*b = n+1 := by field_simp
    linarith only [hu,hv]
  have hu := h (b/m)
  field_simp at hu
  linarith only [hu]

/-- A weighted single-bin residual controls the signed interaction, including
the case in which the bin has no mass. -/
theorem charge_square (β : ℝ) (S R : Finset (Link L)) (x : Ω) (hr : R ⊆ S)
    (X : C(Ω,ℝ)) (hx : ∀ u, 0 ≤ X u) (Y : C(Ω,ℝ)) (hy : Supports Rᶜ Y)
    (hz : conditionalMean β S Y x = 0) (a : ℝ) :
    total β S x (X*(Y*Y)) - responseCharge β S R x X * total β S x (Y*Y) ≤
    total β S x (X*((ContinuousMap.const Ω a - Y)*(ContinuousMap.const Ω a - Y))) := by
  let T := total β S x
  let Z := rowResponse β S R x X
  have he (r : ℝ) : T (X*((ContinuousMap.const Ω r-Y)*(ContinuousMap.const Ω r-Y))) =
      r^2*T X + T (X*(Y*Y)) - 2*r*T (X*Y) := by
    have hh : X*((ContinuousMap.const Ω r-Y)*(ContinuousMap.const Ω r-Y)) =
        (r^2) • X + X*(Y*Y) - (2*r) • (X*Y) := by
      ext u
      change X u * ((r-Y u)*(r-Y u)) = r^2*X u + X u*(Y u*Y u) - 2*r*(X u*Y u)
      ring
    rw [hh,map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  rw [he a]
  change T (X*(Y*Y)) - (T (Z*Z)/T X)*T (Y*Y) ≤ _
  have hm : 0 ≤ T X := total_nonneg β S x X hx
  rcases hm.eq_or_lt with h0 | hp
  · have hd := qt_bound (T (X*Y)) (T X) (T (X*(Y*Y))) hm (fun r => by
      rw [← he]
      exact total_nonneg β S x _ (fun u => mul_nonneg (hx u) (mul_self_nonneg _)))
    rw [← h0, zero_mul] at hd
    have hb : T (X*Y) = 0 := by nlinarith only [hd]
    simp only [← h0,hb,div_zero,mul_zero,zero_mul,sub_zero,zero_add,le_refl]
  have hd := qt_bound (T (Z*Y)) (T (Z*Z)) (T (Y*Y))
    (total_nonneg β S x _ (fun _ => mul_self_nonneg _)) (fun r => by
      dsimp only [T]
      rw [← square_total]
      exact total_nonneg β S x _ (fun _ => mul_self_nonneg _))
  have hc : T (X*Y) = T (Z*Y) := response_cross β S R x hr X Y hy hz
  rw [hc]
  field_simp
  linarith only [hd, sq_nonneg (a*T X - T (Z*Y))]

end R35.Twist
