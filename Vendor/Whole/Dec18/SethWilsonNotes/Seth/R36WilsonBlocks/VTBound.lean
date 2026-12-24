import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VTTrace
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VTEnvelope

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

local notation "ν" => sunHaar 2

/-- The arithmetic-geometric remainder is paid only once after conditioning. -/
theorem charge_range (β : ℝ) (S R : Finset (Link L)) (x : Ω) (hr : R ⊆ S)
    (X : C(Ω,ℝ)) (hx : ∀ u, 0 ≤ X u) (lo hi w : ℝ)
    (hh : w^2 ≤ lo*hi) (h0 : 0 ≤ hi+lo-2*w)
    (hq : ∀ u, lo ≤ conditionalMean β R X u ∧ conditionalMean β R X u ≤ hi) :
    responseCharge β S R x X ≤ hi+lo-2*w := by
  let q := conditionalMean β R X
  let T := total β S x
  have hm : 0 ≤ T X := total_nonneg β S x X hx
  change T (rowResponse β S R x X * rowResponse β S R x X) / T X ≤ _
  rcases hm.eq_or_lt with hz | hp
  · rw [← hz, div_zero]
    exact h0
  have hb : T (q*q) ≤ T ((hi+lo) • q - ContinuousMap.const Ω (w^2)) := by
    apply total_mono
    intro u
    change q u * q u ≤ (hi+lo)*q u - w^2
    have hu : lo ≤ q u ∧ q u ≤ hi := hq u
    linarith only [hh, mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hu.2)]
  have he : T q = T X := (sub_total β S R x hr X).symm
  rw [map_sub,map_smul,smul_eq_mul,he] at hb
  have hw : T (ContinuousMap.const Ω (w^2)) = w^2 * refresh S (mass β) x :=
    total_const β S x _
  rw [hw] at hb
  have ha : T (rowResponse β S R x X * rowResponse β S R x X) =
      T (q*q) - conditionalMean β S X x * T X := response_energy β S R x hr X
  rw [div_le_iff₀ hp,ha]
  have hu : T X = conditionalMean β S X x * refresh S (mass β) x := total_eq β S x X
  rw [hu] at hb ⊢
  linarith only [hb, mul_nonneg (sq_nonneg (conditionalMean β S X x-w))
    (pinned_mass_pos β S x).le]

theorem sum_from_patch (β : ℝ) (S R D : Finset (Link L)) (x : Ω) (hr : R ⊆ S)
    (hd : D ⊆ R) (z : LatticeSite L) (N : ℕ) (lo hi : Fin (N+1) → ℝ)
    (hl : ∀ i, 0 ≤ lo i)
    (hq : ∀ i u, lo i ≤ conditionalMean β D (phaseProbes z N i) u ∧
      conditionalMean β D (phaseProbes z N i) u ≤ hi i) :
    responseSum β S R x z N ≤ ∑ i, (Real.sqrt (hi i) - Real.sqrt (lo i))^2 := by
  refine (sum_mono β S R D x hr hd z N).trans (Finset.sum_le_sum fun i _ => ?_)
  have hu := (hl i).trans ((hq i x).1.trans (hq i x).2)
  have hp : (Real.sqrt (hi i)*Real.sqrt (lo i))^2 = lo i*hi i := by
    rw [mul_pow, Real.sq_sqrt hu, Real.sq_sqrt (hl i), mul_comm]
  have ha : (Real.sqrt (hi i) - Real.sqrt (lo i))^2 =
      hi i + lo i - 2*(Real.sqrt (hi i)*Real.sqrt (lo i)) := by
    rw [sub_sq, Real.sq_sqrt hu, Real.sq_sqrt (hl i)]
    ring
  rw [ha]
  apply charge_range β S D x (hd.trans hr) _ (probe_nonneg z N i) _ _ _ hp.le _ (hq i)
  linarith only [sq_nonneg (Real.sqrt (hi i)-Real.sqrt (lo i)), Real.sq_sqrt hu,
    Real.sq_sqrt (hl i)]

/-- A bound independent of bin count for every pinned exterior and volume. -/
theorem wilson_sum (β : ℝ) (S R : Finset (Link L)) (x : Ω)
    (hL : 2 ≤ L) (hr : R ⊆ S) (z : LatticeSite L) (hs : (z,(1:Fin 4)) ∈ R)
    (N : ℕ) :
    responseSum β S R x z N ≤
    Real.exp (16*|β| * Real.pi) + Real.exp (-(16*|β| * Real.pi)) - 2 := by
  let t := 16*|β| * Real.pi
  let w := fun i => ∫ p, hat N i p ∂ν
  have hw : ∑ i, w i = 1 := by
    have hi (i : Fin (N+1)) : Integrable (fun p => hat N i p) ν :=
      (hat N i).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold w
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [hat_sum]
    rw [integral_const, probReal_univ, one_smul]
  let K := Real.exp t + Real.exp (-t) - 2
  have hk : 0 ≤ K := by
    unfold K
    linarith only [Real.add_one_le_exp t,Real.add_one_le_exp (-t)]
  have hb (i : Fin (N+1)) : responseCharge β S R x (phaseProbes z N i) ≤ K * w i := by
    have hp : 0 ≤ w i := integral_nonneg (hat_nonneg N i)
    have he : K * w i = Real.exp t*w i + Real.exp (-t)*w i - 2*w i := by
      unfold K
      ring
    rw [he]
    refine charge_range β S R x hr _ (probe_nonneg z N i)
      (Real.exp (-t)*w i) (Real.exp t*w i) (w i) ?_ ?_ (fun u => hat_total β R u hL z hs N i)
    · apply le_of_eq
      rw [mul_mul_mul_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul,sq]
    · rw [← he]
      exact mul_nonneg hk hp
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i).trans_eq ?_
  rw [← Finset.mul_sum,hw,mul_one]

theorem exp_pair_small {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/4) :
    Real.exp t + Real.exp (-t) - 2 ≤ 9/64 := by
  have hl : 0 < 1-t := by linarith only [hu]
  have hp : 0 < 1+t := by linarith only [ht]
  have he := Real.exp_bound_div_one_sub_of_interval ht (by linarith only [hu])
  have hf : Real.exp (-t) ≤ 1/(1+t) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hp (by linarith only [Real.add_one_le_exp t])
  refine (sub_le_sub (add_le_add he hf) (le_refl (2:ℝ))).trans ?_
  field_simp
  linarith only [sq_le_sq' (by linarith only [ht] : -(1/4) ≤ t) hu]

end R35.Twist
