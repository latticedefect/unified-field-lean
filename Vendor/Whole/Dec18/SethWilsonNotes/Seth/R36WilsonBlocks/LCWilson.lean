import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.LCMass
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.LCLink
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.LCOrbit
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.LCBin
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.LCFan

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

local notation "G" => SUN 2
local notation "ν" => sunHaar 2

theorem class_squares (β : ℝ) (N : ℕ) (hN : 0 < N)
    (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (W g : C(G, ℝ)) (hw : ∀ p, 0 ≤ W p)
    (hlog : ∀ p q : G, Real.exp (-(16 * |β| * phase (p*q⁻¹))) * W p ≤ W q)
    (hg : ∀ b p, g (b*p*b⁻¹) = g p) (c y : ℝ) :
    let a := fun i => binMean (hat N i) g
    (99/100:ℝ)^2 * (∫ p, (c * fan N a p - y)^2 * W p ∂ν) ≤
      ∫ p, (c * g p - y)^2 * W p ∂ν := by
  intro a
  let M := orbitLaw W
  have hm (p : G) : 0 ≤ M p := integral_nonneg fun b => hw _
  have hclass (f : C(G, ℝ)) (hf : ∀ b p, f (b*p*b⁻¹) = f p) :
      (∫ p, (c * f p - y)^2 * W p ∂ν) = ∫ p, (c * f p - y)^2 * M p ∂ν := by
    let H : C(G, ℝ) := ⟨fun p => (c * f p - y)^2,
      ((continuous_const.mul f.continuous).sub continuous_const).pow 2⟩
    exact orbit_integral W H (by intro b p; simp only [H, ContinuousMap.coe_mk, hf])
  rw [hclass _ (fan_conj N a), hclass g hg]
  have hbin (i : Fin (N+1)) :
      (99/100:ℝ)^2 * (∫ p, hat N i p * (c * a i - y)^2 * M p ∂ν) ≤
      ∫ p, hat N i p * (c*g p - y)^2 * M p ∂ν := by
    let r := diagU (gridPoint N i)
    have hr : phase r = gridPoint N i := by
      change Real.arccos (YMCentre.Compactified.halfReTr (diagU (gridPoint N i))) = _
      rw [diagU_cos, Real.arccos_cos (gridPoint_bounds hN i).1 (gridPoint_bounds hN i).2]
    have hd (p : G) (hp : hat N i p ≠ 0) : 16*|β| * |phase p - phase r| ≤ 1/100 := by
      rw [hr]
      have hv := tent_close hN i (phase p) hp
      refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 16*|β|)).trans ?_
      rw [← mul_div_assoc, div_le_iff₀ (by exact_mod_cast hN : 0 < (N:ℝ))]
      linarith only [hn]
    exact bin_square (hat N i) g M (hat_nonneg N i) hm (M r) (hm r)
      (fun p hp => orbit_near W hw _ hlog r p (by rw [abs_sub_comm]; exact hd p hp))
      (fun p hp => orbit_near W hw _ hlog p r (hd p hp)) c y
  let B := fun (i : Fin (N+1)) (p : G) => hat N i p * (c * a i - y)^2 * M p
  let D := fun (i : Fin (N+1)) (p : G) => hat N i p * (c * g p - y)^2 * M p
  have int {f : G → ℝ} (h : Continuous f) : Integrable f ν :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi (i : Fin (N+1)) : Integrable (B i) ν :=
    int (((hat N i).continuous.mul continuous_const).mul M.continuous)
  have hj (i : Fin (N+1)) : Integrable (D i) ν :=
    int (((hat N i).continuous.mul
      (((continuous_const.mul g.continuous).sub continuous_const).pow 2)).mul M.continuous)
  have hs : (99/100:ℝ)^2 * (∫ p, ∑ i, B i p ∂ν) ≤ ∫ p, ∑ i, D i p ∂ν := by
    rw [integral_finsetSum _ (fun i _ => hi i), integral_finsetSum _ (fun i _ => hj i),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hbin i
  have hD (p : G) : ∑ i, D i p = (c * g p - y)^2 * M p := by
    simp only [D, ← Finset.sum_mul, hat_sum, one_mul]
  simp_rw [hD] at hs
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hs
  have hc : Continuous (fun p => (c * fan N a p - y)^2 * M p) :=
    (((continuous_const.mul (fan N a).continuous).sub continuous_const).pow 2).mul M.continuous
  refine integral_mono (int hc) (integrable_finsetSum _ (fun i _ => hi i)) ?_
  intro p
  simp only [B, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (fan_sq N a p c y) (hm p)

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

/-- Pin every link except the first plaquette edge. -/
theorem link_squares (β : ℝ) (hL : 2 ≤ L) (z : LatticeSite L)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (g : C(G,ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q)
    (Y : C(Ω,ℝ)) (hy : Avoids {(z,1)} Y) (c : ℝ) (u : Ω) :
    let X := g.comp (faceMap z)
    let A := (fan N (fun i => binMean (hat N i) g)).comp (faceMap z)
    (99/100:ℝ)^2 * refresh {(z,1)} (((c • A - Y)*(c • A - Y)) * mass β) u ≤
      refresh {(z,1)} (((c • X - Y)*(c • X - Y)) * mass β) u := by
  intro X A
  let W := (mass β).comp (fill z u)
  have hw (p : G) : 0 ≤ W p := (Real.exp_pos _).le
  have hlog (p q : G) : Real.exp (-(16 * |β| * phase (p*q⁻¹))) * W p ≤ W q := by
    have hu := edge_log β hL (z,1) (fill z u p) (fill z u q)
      (fun j hj => (fill_off z u p j hj).trans (fill_off z u q j hj).symm)
    simp only [fill_ratio] at hu
    exact hu
  have he (p : G) : Y (fill z u p) = Y u :=
    hy _ _ fun e he => fill_off z u p e (fun h => he (Finset.mem_singleton.mpr h))
  have ht (f : C(G,ℝ)) :
      let B := f.comp (faceMap z)
      refresh {(z,1)} (((c • B - Y)*(c • B - Y)) * mass β) u =
      ∫ p, (c*f p - Y u)^2 * W p ∂ν := by
    intro B
    rw [refresh_fill]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [B, W, ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.comp_apply, face_fill hL, he, smul_eq_mul, sq]
  exact (congrArg (fun v : ℝ => (99/100:ℝ)^2 * v)
    (ht (fan N (fun i => binMean (hat N i) g)))).le.trans
    ((class_squares β N hN hn W g hw hlog hg c (Y u)).trans_eq (ht g).symm)

/-- Actual Wilson comparison on an arbitrary fiber containing the edge. -/
theorem coarse_square (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (hL : 2 ≤ L) (z : LatticeSite L) (hs : (z,(1:Fin 4)) ∈ S)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (g : C(G,ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q) (Y : C(Ω,ℝ))
    (hy : Avoids {(z,1)} Y) (c : ℝ) :
    let X := g.comp (faceMap z)
    let A := (fan N (fun i => binMean (hat N i) g)).comp (faceMap z)
    (99/100:ℝ)^2 * total β S x ((c • A - Y)*(c • A - Y)) ≤
      total β S x ((c • X - Y)*(c • X - Y)) := by
  intro X A
  let J := fun F : C(Ω, ℝ) => ((c • F - Y)*(c • F - Y))*mass β
  let e : Finset (Link L) := {(z,1)}
  have he : S ∪ e = S := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hs)
  have hr (F : C(Ω,ℝ)) : refresh S (J F) x = refresh S (refresh e (J F)) x := by
    rw [haar_union, he]
  change (99/100:ℝ)^2 * refresh S (J A) x ≤ refresh S (J X) x
  rw [hr A,hr X]
  have hi (F : C(Ω,ℝ)) : Integrable (fun u => refresh e (J F) (splice S x u)) H :=
    (pin S x (refresh e (J F))).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (99/100:ℝ)^2 * (∫ u, refresh e (J A) (splice S x u) ∂H) ≤
      ∫ u, refresh e (J X) (splice S x u) ∂H
  rw [← integral_const_mul]
  exact integral_mono ((hi A).const_mul _) (hi X)
    (fun u => link_squares β hL z N hN hn g hg Y hy c (splice S x u))

end R35.Twist
