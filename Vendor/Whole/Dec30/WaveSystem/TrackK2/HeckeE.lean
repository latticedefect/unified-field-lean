import Vendor.Whole.Dec30.WaveSystem.TrackK2.Laplace
import Vendor.Whole.Dec21.BilliardBound.HeckeOperator
import Vendor.Whole.Dec25.ColeyProblems.RamanujanBianchi

/-!
# Wave system, Track K2, module 3: the even Hecke operators

`HopE p f` is `T_p` of the even extension of `f`, on the tile: `(T_p F)(z) = F(pz) + ∑_{j<p} F((z + j)/p)`. The odd sector's
`RH.BilliardBound.Hop` with the odd extension `E` replaced by the even one `EE`. Its laws are those of the odd operator, and
the proofs are the odd proofs once the parity-free lemmas are used by name: a point-pair kernel commutes with `T_p`
(`kernel_hecke`), `T_p` of a `W`-invariant function is `W`-invariant (ColeyProblems' `heckeOp_even`), and `T_p T_q = T_q T_p`
on functions of period one (`heckeOp_comm`).

**Hits used by name.**
* `BilliardBound/Hecke.lean`: **`heckeOp`**, `heckeOp_eq`, `Per`, **`heckeOp_comm`**, `pp`, `coe_pp`.
* `BilliardBound/HeckeOperator.lean` (parity-free): `heckeOp_ae`, **`op_hecke`**, **`op2_hecke`**; templates mirrored:
  `sq_gen_le`, `eLpNorm_gen_le`, `memLp_gen`, `memLp_hecke`, `eLpNorm_hecke_le`, `Hop`, `Hop_ae`, `E_Hop`, `Kop_Hop`, `Lop_Hop`,
  `Hop_comm`.
* `BilliardBound/HeckeCount.lean`: **`lintegral_comp_le`** (`∫_tile G∘α ≤ n⁴ ∫_tile G` for `W`-invariant `G`), `gen`, `agl`,
  `amat`, `amat_det`, `agl_val`, `continuous_gen`. `ReflectionGroup.lean`: `exists_W_SL`.
* `ColeyProblems/RamanujanBianchi.lean`: **`heckeOp_even`** (`T_p` keeps `W`-invariant functions `W`-invariant).
* `TrackC2/EvenExt.lean`: `EE`, `even_EE`, `EvenF.enorm`, `measurable_EE`, `locInt_EE`, `sq_EE`, `EE_ae`, `EE_add`,
  `EE_smul`, `psiE`, `KopE`, `KopE_ae`, `EE_KopE`. Module 2: `LopE`, `LopE_ae`, `EE_LopE`.

## Here

* `per_of_even`: an even function has period one.
* `sq_gen_leE`, `eLpNorm_gen_leE`, `memLp_genE`, `memLp_heckeE`, `eLpNorm_hecke_leE`: `‖T_p EE f‖ ≤ (p + 1)p²‖f‖` on the tile.
* **`HopE p : H →L[ℂ] H`**, `HopE_ae`, **`EE_HopE`** (`EE (HopE p f) = T_p (EE f)` a.e. on `ℍ`).
* **`KopE_HopE`**, **`LopE_HopE`**, **`HopE_comm`**: `T_p` commutes with the smoothing, with the Laplacian, and with `T_q`.

## What it teaches

Nothing in the Hecke algebra sees the parity: the same `p + 1` covers of the tile act on even and odd functions, and the
commutation laws are identities of the covers. Only the extension changes, and with it the sector.

## What is not here

`HopE` keeping the cusp forms (modules 4 and 7); the symmetry of `HopE` (the odd `heckeOp_symm` is stated for odd functions; its even
form would make the Hecke eigenvalues real).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK2

open MeasureTheory Set Filter
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile gen agl amat amat_det agl_val continuous_gen pp coe_pp heckeOp heckeOp_eq heckeOp_ae
  heckeOp_add heckeOp_smul Per op_hecke op2_hecke heckeOp_comm op_congr op2_congr op2 exists_W_SL lintegral_comp_le)
open RH.WaveSystem.TrackC2 (EvenF EE even_EE measurable_EE locInt_EE psiE KopE KopE_ae EE_KopE EE_ae)
open scoped ENNReal MatrixGroups

/-- An even function has period one. -/
theorem per_of_even {F : ℍ → ℂ} (hF : EvenF F) : Per F := fun n z => by
  obtain ⟨g, -, hg⟩ := exists_W_SL (ModularGroup.T ^ n)
  rw [← modular_T_zpow_smul, ← hg, hF]

/-! ## 1. One map -/

theorem sq_gen_leE (a d : ℕ+) (b : ℤ) (f : H) :
    ∫⁻ z in tile, ‖EE f (gen a d b z)‖ₑ ^ 2 ≤ ((((a * d : ℕ+) : ℕ) ^ 4 : ℕ) : ℝ≥0∞) * ‖f‖ₑ ^ 2 := by
  rw [← RH.WaveSystem.TrackC2.sq_EE f]
  exact lintegral_comp_le (amat a d b) (a * d).pos (amat_det a d b) (agl a d b) (agl_val a d b)
    (G := fun z => ‖EE f z‖ₑ ^ 2) ((measurable_EE f).enorm.pow_const 2) fun g z => by rw [(even_EE f).enorm]

theorem eLpNorm_gen_leE (a d : ℕ+) (b : ℤ) (f : H) :
    eLpNorm (fun z => EE f (gen a d b z)) 2 (volume.restrict tile) ≤ ((((a * d : ℕ+) : ℕ) ^ 2 : ℕ) : ℝ≥0∞) * ‖f‖ₑ := by
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [RH.BilliardBound.eLpNorm_sq, mul_pow]
  refine (sq_gen_leE a d b f).trans (le_of_eq ?_)
  push_cast
  ring

theorem memLp_genE (a d : ℕ+) (b : ℤ) (f : H) :
    MemLp (fun z => EE f (gen a d b z)) 2 ((volume : Measure ℍ).restrict tile) :=
  ⟨((measurable_EE f).comp (continuous_gen a d b).measurable).aestronglyMeasurable,
    (eLpNorm_gen_leE a d b f).trans_lt (by finiteness)⟩

/-! ## 2. The operator -/

variable (p : ℕ) [Fact p.Prime]

theorem heckeOp_EE (f : H) : heckeOp p (EE f) =
    fun z => EE f (gen (pp p) 1 0 z) + ∑ j ∈ Finset.range p, EE f (gen 1 (pp p) j z) := funext (heckeOp_eq p (EE f))

theorem memLp_heckeE (f : H) : MemLp (heckeOp p (EE f)) 2 ((volume : Measure ℍ).restrict tile) := by
  rw [heckeOp_EE]
  exact (memLp_genE _ _ _ f).add (memLp_finsetSum _ fun j _ => memLp_genE _ _ _ f)

theorem eLpNorm_hecke_leE (f : H) :
    eLpNorm (heckeOp p (EE f)) 2 ((volume : Measure ℍ).restrict tile) ≤ (((p + 1) * p ^ 2 : ℕ) : ℝ≥0∞) * ‖f‖ₑ := by
  rw [heckeOp_EE]
  have hsum : (fun z => ∑ j ∈ Finset.range p, EE f (gen 1 (pp p) j z)) =
      ∑ j ∈ Finset.range p, fun z => EE f (gen 1 (pp p) (j : ℤ) z) := (Finset.sum_fn _ _).symm
  have h1 := eLpNorm_gen_leE (pp p) 1 0 f
  have h2 : eLpNorm (fun z => ∑ j ∈ Finset.range p, EE f (gen 1 (pp p) j z)) 2 ((volume : Measure ℍ).restrict tile) ≤
      ∑ j ∈ Finset.range p, ((p ^ 2 : ℕ) : ℝ≥0∞) * ‖f‖ₑ := by
    rw [hsum]
    refine (eLpNorm_sum_le (fun j _ => (memLp_genE _ _ _ f).1) one_le_two).trans (Finset.sum_le_sum fun j _ => ?_)
    have := eLpNorm_gen_leE 1 (pp p) j f
    rwa [one_mul, coe_pp] at this
  rw [mul_one, coe_pp] at h1
  refine (eLpNorm_add_le (memLp_genE _ _ _ f).1
    (memLp_finsetSum _ fun j _ => memLp_genE _ _ _ f).1 one_le_two).trans ?_
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- **The even Hecke operator** `T_p` on the table. -/
noncomputable def HopE : H →L[ℂ] H :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => (memLp_heckeE p f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_of_ae (heckeOp_ae p (RH.WaveSystem.TrackC2.EE_add f g))] with z hz
        rw [hz, heckeOp_add]
        rfl
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [ae_restrict_of_ae (heckeOp_ae p (RH.WaveSystem.TrackC2.EE_smul c f))] with z hz
        rw [hz, heckeOp_smul]
        rfl } (by
    refine ⟨(((p + 1) * p ^ 2 : ℕ) : ℝ), fun f => ?_⟩
    show ‖(memLp_heckeE p f).toLp _‖ ≤ _
    have h1 : ‖(memLp_heckeE p f).toLp _‖ₑ ≤ (((p + 1) * p ^ 2 : ℕ) : ℝ≥0∞) * ‖f‖ₑ := by
      rw [Lp.enorm_toLp]; exact eLpNorm_hecke_leE p f
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    rwa [toReal_enorm, ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_natCast] at h2)

theorem HopE_ae (f : H) : (HopE p f : ℍ → ℂ) =ᵐ[volume.restrict tile] heckeOp p (EE f) :=
  (memLp_heckeE p f).coeFn_toLp

/-- `T_p` of an even function is even (`heckeOp_even`), so the even extension of `HopE p f` is `T_p (EE f)`. -/
theorem EE_HopE (f : H) : EE (HopE p f) =ᵐ[volume] heckeOp p (EE f) :=
  EE_ae (RH.ColeyProblems.heckeOp_even p (even_EE f)) (HopE_ae p f)

/-! ## 3. The commutation laws -/

/-- **`T_p` commutes with the even smoothing operator.** -/
theorem KopE_HopE (f : H) : KopE (HopE p f) = HopE p (KopE f) := by
  refine Lp.ext ?_
  have h1 : ∀ z : ℍ, psiE (HopE p f) z = heckeOp p (fun w : ℍ => psiE f w) z := by
    intro z
    rw [psiE, op_congr (EE_HopE p f), op_hecke p (locInt_EE f)]
    rfl
  filter_upwards [KopE_ae (HopE p f), HopE_ae p (KopE f), ae_restrict_of_ae (heckeOp_ae p (EE_KopE f))] with z a b c
  rw [a, b, c, h1]

/-- **`T_p` commutes with the even Laplacian.** -/
theorem LopE_HopE (f : H) : LopE (HopE p f) = HopE p (LopE f) := by
  refine Lp.ext ?_
  have h1 : ∀ z : ℍ, op2 (EE (HopE p f)) z = heckeOp p (op2 (EE f)) z := by
    intro z
    rw [op2_congr (EE_HopE p f), op2_hecke p (locInt_EE f)]
  filter_upwards [LopE_ae (HopE p f), HopE_ae p (LopE f), ae_restrict_of_ae (heckeOp_ae p (EE_LopE f))] with z a b c
  rw [a, b, c, h1]

/-- **`T_p` and `T_q` commute** on the even sector. -/
theorem HopE_comm (q : ℕ) [Fact q.Prime] (f : H) : HopE p (HopE q f) = HopE q (HopE p f) := by
  refine Lp.ext ?_
  filter_upwards [HopE_ae p (HopE q f), HopE_ae q (HopE p f), ae_restrict_of_ae (heckeOp_ae p (EE_HopE q f)),
    ae_restrict_of_ae (heckeOp_ae q (EE_HopE p f))] with z a b c d
  rw [a, b, c, d, heckeOp_comm (per_of_even (even_EE f))]

end RH.WaveSystem.TrackK2
