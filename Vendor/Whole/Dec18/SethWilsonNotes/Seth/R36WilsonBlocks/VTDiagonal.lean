import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.LCScale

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

/-- Keep a separate square on each bin, before averaging over the grid index. -/
private theorem diagonal_bin (β : ℝ) (N : ℕ) (hN : 0 < N)
    (hn : 1600 * Real.pi * |β| ≤ (N:ℝ)) (i : Fin (N+1))
    (W g : C(G, ℝ)) (hw : ∀ p, 0 ≤ W p)
    (hlog : ∀ p q : G, Real.exp (-(16 * |β| * phase (p*q⁻¹))) * W p ≤ W q)
    (hg : ∀ b p, g (b*p*b⁻¹) = g p) (c y : ℝ) :
    let a := binMean (hat N i) g
    (99/100:ℝ)^2 * (∫ p, hat N i p * (c*a-y)^2 * W p ∂ν) ≤
      ∫ p, hat N i p * (c*g p-y)^2 * W p ∂ν := by
  intro a
  let M := orbitLaw W
  have hm (p : G) : 0 ≤ M p := integral_nonneg fun b => hw _
  have hclass (f : C(G, ℝ)) (hf : ∀ b p, f (b*p*b⁻¹) = f p) :
      (∫ p, hat N i p * (c*f p-y)^2 * W p ∂ν) =
        ∫ p, hat N i p * (c*f p-y)^2 * M p ∂ν := by
    let B : C(G, ℝ) := ⟨fun p => hat N i p * (c*f p-y)^2,
      (hat N i).continuous.mul (((continuous_const.mul f.continuous).sub continuous_const).pow 2)⟩
    exact orbit_integral W B (by intro b p; simp only [B, ContinuousMap.coe_mk, hat_conj, hf])
  have ha := hclass (ContinuousMap.const G a) (fun _ _ => rfl)
  simp only [ContinuousMap.const_apply] at ha
  rw [ha, hclass g hg]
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

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

private theorem diagonal_link (β : ℝ) (hL : 2 ≤ L) (z : LatticeSite L)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (g : C(G, ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q)
    (Y : C(Ω, ℝ)) (hy : Avoids {(z,1)} Y) (c : ℝ) (u : Ω) (i : Fin (N+1)) :
    let X := g.comp (faceMap z)
    let D := ContinuousMap.const Ω (c * binMean (hat N i) g) - Y
    (99/100:ℝ)^2 * refresh {(z,1)} ((phaseProbes z N i * (D * D)) * mass β) u ≤
      refresh {(z,1)} ((phaseProbes z N i * ((c • X - Y)*(c • X - Y))) * mass β) u := by
  intro X D
  let W := (mass β).comp (fill z u)
  have hw (p : G) : 0 ≤ W p := (Real.exp_pos _).le
  have hlog (p q : G) : Real.exp (-(16 * |β| * phase (p*q⁻¹))) * W p ≤ W q := by
    have hu := edge_log β hL (z,1) (fill z u p) (fill z u q)
      (fun j hj => (fill_off z u p j hj).trans (fill_off z u q j hj).symm)
    simp only [fill_ratio] at hu
    exact hu
  have he (p : G) : Y (fill z u p) = Y u :=
    hy _ _ fun e he => fill_off z u p e (fun h => he (Finset.mem_singleton.mpr h))
  rw [refresh_fill, refresh_fill]
  simp only [X, D, phaseProbes, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
    ContinuousMap.const_apply, ContinuousMap.smul_apply, ContinuousMap.comp_apply,
    face_fill hL, he, smul_eq_mul]
  simpa only [W, ContinuousMap.comp_apply, sq] using
    diagonal_bin β N hN hn i W g hw hlog hg c (Y u)

/-- The individual bin residuals survive the full Wilson integration. -/
theorem diagonal_square (β : ℝ) (S : Finset (Link L)) (x : Ω)
    (hL : 2 ≤ L) (z : LatticeSite L) (hs : (z,(1:Fin 4)) ∈ S)
    (N : ℕ) (hN : 0 < N) (hn : 1600 * Real.pi * |β| ≤ (N:ℝ))
    (g : C(SUN 2,ℝ)) (hg : ∀ b q, g (b*q*b⁻¹) = g q)
    (Y : C(Ω,ℝ)) (hy : Avoids {(z,1)} Y) (c : ℝ) :
    let X := g.comp (faceMap z)
    let a := fun i => binMean (hat N i) g
    let D := fun i => ContinuousMap.const Ω (c * a i) - Y
    (99/100:ℝ)^2 * (∑ i, total β S x (phaseProbes z N i * (D i * D i))) ≤
      total β S x ((c • X - Y)*(c • X - Y)) := by
  intro X a D
  let F := (c • X - Y)*(c • X - Y)
  let B := fun i => phaseProbes z N i * (D i * D i)
  let e : Finset (Link L) := {(z,1)}
  have he : S ∪ e = S := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hs)
  have hr (J : C(Ω,ℝ)) : total β S x J =
      ∫ u, refresh e (J * mass β) (splice S x u) ∂H := by
    change refresh S (J * mass β) x = refresh S (refresh e (J * mass β)) x
    rw [haar_union, he]
  have hi (J : C(Ω,ℝ)) : Integrable (fun u => refresh e (J * mass β) (splice S x u)) H :=
    (pin S x (refresh e (J * mass β))).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbin (i : Fin (N+1)) : (99/100:ℝ)^2 * total β S x (B i) ≤
      total β S x (phaseProbes z N i * F) := by
    rw [hr, hr, ← integral_const_mul]
    exact integral_mono ((hi (B i)).const_mul _) (hi (phaseProbes z N i * F))
      (fun u => diagonal_link β hL z N hN hn g hg Y hy c (splice S x u) i)
  have hsum : (∑ i, phaseProbes z N i) = 1 := by
    ext u
    rw [ContinuousMap.sum_apply]
    exact hat_sum N (faceMap z u)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hbin i)).trans_eq ?_
  rw [← map_sum, ← Finset.sum_mul, hsum, one_mul]

end R35.Twist
