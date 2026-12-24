import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VTBound
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VTDiagonal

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


/-- Sum before estimating the charge. No absolute value bound on an individual
signed interaction and no diagonal approximation of the Gram matrix is used. -/
theorem bins_residual (β : ℝ) (S R : Finset (Link L)) (x : Ω) (hr : R ⊆ S)
    (z : LatticeSite L) (N : ℕ) (a : Fin (N+1) → ℝ)
    (Y : C(Ω,ℝ)) (hy : Supports Rᶜ Y) (hz : conditionalMean β S Y x = 0) :
    let D := fun i => ContinuousMap.const Ω (a i) - Y
    (1 - responseSum β S R x z N) * total β S x (Y*Y) ≤
      ∑ i, total β S x (phaseProbes z N i * (D i * D i)) := by
  intro D
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    charge_square β S R x hr _ (probe_nonneg z N i) Y hy hz (a i))
  rw [Finset.sum_sub_distrib, ← map_sum, ← Finset.sum_mul, probe_sum, one_mul,
    ← Finset.sum_mul] at hh
  rw [sub_mul,one_mul]
  exact hh

theorem class_from_sum (β : ℝ) (S R : Finset (Link L)) (x : Ω)
    (hL : 2 ≤ L) (hr : R ⊆ S) (z : LatticeSite L) (hs : (z,(1:Fin 4)) ∈ R)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (hb : responseSum β S R x z N ≤ 9/64)
    (Y : C(Ω,ℝ)) (hy : Supports Rᶜ Y) (hz : conditionalMean β S Y x = 0)
    (g : C(SUN 2,ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q) :
    signedPair β S (2/5) (g.comp (faceMap z)) Y x ≤ 0 := by
  have hav : Avoids {(z,1)} Y := by
    intro u v huv
    exact hy u v fun e he => huv e (fun hw => Finset.mem_compl.mp he
      ((Finset.singleton_subset_iff.mpr hs) hw))
  have hd := diagonal_square β S x hL z (hr hs) N hN hn g hg Y hav (2/5)
  dsimp only at hd
  have ht := bins_residual β S R x hr z N (fun i => 2/5 * binMean (hat N i) g) Y hy hz
  dsimp only at ht
  have hnY := total_nonneg β S x (Y*Y) (fun _ => mul_self_nonneg _)
  have hp := mul_le_mul_of_nonneg_right hb hnY
  rw [square_total] at hd
  rw [signed_total]
  linarith only [hd,ht,hp,hnY]

/-- No moment restrictions on the class function at small coupling. -/
theorem class_small (β : ℝ) (S R : Finset (Link L)) (x : Ω)
    (hL : 2 ≤ L) (hr : R ⊆ S) (z : LatticeSite L) (hs : (z,(1:Fin 4)) ∈ R)
    (hb : |β| ≤ 1/(64*Real.pi))
    (Y : C(Ω,ℝ)) (hy : Supports Rᶜ Y) (hz : conditionalMean β S Y x = 0)
    (g : C(SUN 2,ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q) :
    signedPair β S (2/5) (g.comp (faceMap z)) Y x ≤ 0 := by
  have hn : 1600 * Real.pi * |β| ≤ (phaseCount β:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  rw [le_div_iff₀ (by positivity)] at hb
  exact class_from_sum β S R x hL hr z hs (phaseCount β) (Nat.succ_pos _) hn
    ((wilson_sum β S R x hL hr z hs _).trans
      (exp_pair_small (by positivity) (by linarith only [hb]))) Y hy hz g hg

end R35.Twist
