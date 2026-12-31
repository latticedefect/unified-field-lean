import Vendor.Whole.Dec30.WaveSystem.Bump.Compact
import Vendor.Whole.Dec30.WaveSystem.Bump.EvenCoeff
import Vendor.Whole.Dec30.WaveSystem.Bump.Laplace

/-!
# Bumps, module 6: an even Hecke–Maaß wave from any bump that does not kill a cusp form

Track K2 (`Joint.lean`, `Exists.lean`) for `hb`, copied for any bump `b`. Inside an eigenspace of `KopB b²` on the cusp forms
with eigenvalue `μ ≠ 0` (finite-dimensional, `finiteDimensional_eigenspace_PopCB`) the Laplacian `μ⁻¹ LopB b ∘ KopB b` and every
`HopE p` act and commute, so they have a common eigenvector (`exists_common_eigenvector`); `u = μ⁻¹ psiB b (KopB b x)` is then an
`EvenWave` with `EvenCoeffL2` and no escape of mass.

**The statement.** `exists_evenWaveB`: for every bump `b`, if `KopB b f ≠ 0` for some `f ∈ cusp`, an even Hecke–Maaß wave
exists, with square-integrable coefficients and the cusp bound of `even_cusp_le`. With `KopB_hb` it is K2's `exists_evenWave` on
`hb`; for the shrunk bumps `bε ε` it needs only that one of them does not kill one cusp form.

| tree | names | what it is |
|---|---|---|
| `BilliardBound/HeckeWave.lean` | `exists_common_eigenvector`, `restrict_comm` | commuting operators on a finite-dimensional space have a common eigenvector |
| `BilliardBound/` | `Lh`, `Lh_continuous`, `eq_of_ae`, `heckeOp`, `heckeOp_ae`, `continuous_heckeOp`; `RH.HeckeTau.coe_up`, `coe_down` | the Laplacian and `T_p` on functions |
| `TrackK2/HeckeE.lean`, `Exists.lean` | `HopE`, `HopE_ae`, `HopE_comm`, `HopEP`; templates `KopE_inv_eigen`, `rep_of_eigen`, `lap_of_eigen`, `hecke_of_eigen`, `evenWave_of_joint`, `noEscape_of_joint`, `exists_joint_in_eigenspace`, `exists_evenWave` | the even Hecke operators; the joint eigenvector argument |
| `ColeyProblems/RamanujanBianchi.lean` | `heckeOp_even` | `T_p` keeps `W`-invariant functions invariant |
| `GravityLaw/WaveBasis/Joint.lean` | `hypLap_eq_Lh` | `hypLap ψ = −Lh ψ` |
| `LimitsAreArea/Weyl.lean`, `NoEscape/LevelEven.lean` | `EvenWave`, `EvenCoeffL2`, `even_cusp_le` | the even wave, its named field, the cusp bound |
| `TrackC2/EvenExt.lean` | `EvenF`, `EvenF.ae_eq`, `EE`, `EE_ae` | the even extension |
| modules 1–5 | `psiB`, `psiB_smooth`, `psiB_even`, `psiB_continuous`, `KopB`, `KopB_ae`, `KopB_mem_cusp`, `PopCB`, `finiteDimensional_eigenspace_PopCB`, `exists_cusp_eigenB`, `eigen_fun_eqB`, `smul_KopB_mem_cusp`, `evenCoeffL2_eigenB`, `psiB_inv`, `psiB_negconj`, `psiB_ct_full`, `op2B_even`, `op2BE_eq`, `psiB_smooth2`, `LopB`, `LopB_ae`, `KopB_LopB`, `LopB_mem_cusp`, `KopB_HopE`, `LopB_HopE`, `HopE_mem_cusp_of_eigenB` | the operators of a bump |

## Here

* `KopB_inv_eigen`, `rep_of_eigenB`, `even_const_mulB`, **`lap_of_eigenB`**, **`hecke_of_eigenB`**.
* **`evenWave_of_jointB`**, **`noEscape_of_jointB`**: a joint eigenvector in `cusp` is an `EvenWave` with `EvenCoeffL2` and no
  escape of mass.
* **`exists_joint_in_eigenspaceB`**, **`exists_evenWaveB`**.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.Bump

open MeasureTheory Set Filter
open UpperHalfPlane hiding I
open RH.BilliardBound (H tile Lh Lh_continuous eq_of_ae heckeOp heckeOp_ae continuous_heckeOp)
open RH.WaveSystem.TrackC2 (EvenF EE even_EE EE_ae)
open RH.WaveSystem.TrackK2 (HopE HopE_ae HopE_comm HopEP)
open RH.GravityLaw.LimitsAreAreaProof (EvenWave)
open RH.GravityLaw.NoEscapeProof (EvenCoeffL2)
open scoped ENNReal MatrixGroups

variable {b : ℝ → ℝ}

theorem even_const_mulB (c : ℂ) (f : H) : EvenF fun z : ℍ => c * psiB b f z := fun a z => by
  show c * psiB b f ↑(a • z) = c * psiB b f ↑z
  rw [show psiB b f ↑(a • z) = psiB b f ↑z from psiB_even f a z]

variable [hB : Bump b] {μ : ℂ} {x : H}

/-! ## 1. A joint eigenvector is an even wave -/

theorem KopB_inv_eigen (hμ : μ ≠ 0) (hK : KopB b (KopB b x) = μ • x) : KopB b (μ⁻¹ • KopB b x) = x := by
  rw [map_smul, hK, smul_smul, inv_mul_cancel₀ hμ, one_smul]

theorem rep_of_eigenB (hμ : μ ≠ 0) (hK : KopB b (KopB b x) = μ • x) :
    (x : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => psiB b (μ⁻¹ • KopB b x) z := by
  have h := KopB_ae (b := b) (μ⁻¹ • KopB b x)
  rwa [KopB_inv_eigen hμ hK] at h

/-- **The Laplace equation**: if `μ⁻¹ LopB b (KopB b x) = ν x`, then `Lh u = ν u` at every point, `u = psiB b (μ⁻¹ KopB b x)`. -/
theorem lap_of_eigenB {ν : ℂ} (hμ : μ ≠ 0) (hK : KopB b (KopB b x) = μ • x) (hL : μ⁻¹ • LopB b (KopB b x) = ν • x)
    (z : ℍ) : Lh (psiB b (μ⁻¹ • KopB b x)) z = ν * psiB b (μ⁻¹ • KopB b x) z := by
  set g : H := μ⁻¹ • KopB b x with hg
  have hrep := rep_of_eigenB hμ hK
  have hLg : LopB b g = ν • x := by rw [hg, map_smul]; exact hL
  have h1 : op2B b (EE g) =ᵐ[volume] fun z : ℍ => ν * psiB b g z := by
    refine (op2B_even (even_EE g)).ae_eq (even_const_mulB ν g) ?_
    have h2 := LopB_ae (b := b) g
    rw [hLg] at h2
    filter_upwards [h2, Lp.coeFn_smul ν x, hrep] with z h4 h5 h6
    rw [← h4, h5, Pi.smul_apply, h6, smul_eq_mul]
  rw [op2BE_eq] at h1
  exact congrFun (eq_of_ae (Lh_continuous (psiB_smooth2 g)) (continuous_const.mul (psiB_continuous g)) h1) z

/-- **The Hecke equation**: if `HopE p x = c x`, then `T_p u = c u` at every point. -/
theorem hecke_of_eigenB (p : ℕ) [Fact p.Prime] {c : ℂ} (hμ : μ ≠ 0) (hK : KopB b (KopB b x) = μ • x)
    (hH : HopE p x = c • x) (z : ℍ) :
    heckeOp p (fun w : ℍ => psiB b (μ⁻¹ • KopB b x) w) z = c * psiB b (μ⁻¹ • KopB b x) z := by
  set g : H := μ⁻¹ • KopB b x with hg
  have hrep := rep_of_eigenB hμ hK
  have hEx : EE x =ᵐ[volume] fun z : ℍ => psiB b g z := EE_ae (psiB_even g) hrep
  have h1 : heckeOp p (fun w : ℍ => psiB b g w) =ᵐ[volume.restrict tile] fun z : ℍ => c * psiB b g z := by
    filter_upwards [ae_restrict_of_ae (heckeOp_ae p hEx), HopE_ae p x, Lp.coeFn_smul c x, hrep] with z h2 h3 h4 h5
    rw [← h2, ← h3, hH, h4, Pi.smul_apply, h5, smul_eq_mul]
  have h2 := RH.WaveSystem.TrackC2.EvenF.ae_eq
    (RH.ColeyProblems.heckeOp_even p (G := fun w : ℍ => psiB b g w) (psiB_even g)) (even_const_mulB c g) h1
  exact congrFun (eq_of_ae (continuous_heckeOp p (psiB_continuous g)) (continuous_const.mul (psiB_continuous g)) h2) z

/-- **A joint eigenvector in `cusp` is an even Hecke–Maaß wave**, for any bump. -/
theorem evenWave_of_jointB {ν : ℂ} {mu : ℕ → ℂ} (hμ : μ ≠ 0) (hx : x ∈ RH.WaveSystem.cusp) (hx0 : x ≠ 0)
    (hK : KopB b (KopB b x) = μ • x) (hL : μ⁻¹ • LopB b (KopB b x) = ν • x)
    (hH : ∀ (p : ℕ) [Fact p.Prime], HopE p x = mu p • x) :
    ∃ r : ℂ, EvenWave (fun z => μ⁻¹ * psiB b (KopB b x) z) r mu := by
  rw [eigen_fun_eqB]
  set g : H := μ⁻¹ • KopB b x with hg
  have hgc : g ∈ RH.WaveSystem.cusp := smul_KopB_mem_cusp μ hx
  have hrep := rep_of_eigenB hμ hK
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (1 / 4 + ν : ℂ) two_pos
  have hlap : RH.SelbergHalf.lap 2 (1 / 2 + r) = -ν := by
    unfold RH.SelbergHalf.lap
    push_cast
    linear_combination -hr
  refine ⟨1 / 2 + r, ⟨psiB_smooth g, ?_, psiB_inv g, psiB_negconj g, fun z => ?_, fun p hp z => ?_,
    psiB_ct_full hgc⟩⟩
  · by_contra hc
    push Not at hc
    refine hx0 (Lp.ext ?_)
    filter_upwards [hrep, Lp.coeFn_zero ℂ 2 (volume.restrict tile)] with z h1 h3
    rw [h1, hc z, h3]
    rfl
  · rw [RH.GravityLaw.WaveBasis.hypLap_eq_Lh, lap_of_eigenB hμ hK hL z, hlap]
    ring
  · have : Fact p.Prime := ⟨hp⟩
    have h1 := hecke_of_eigenB p hμ hK (hH p) z
    simp only [heckeOp, RH.HeckeTau.coe_up, RH.HeckeTau.coe_down, Int.cast_natCast] at h1
    exact h1

/-- **No escape of mass for every even cusp joint eigenform of any bump.** -/
theorem noEscape_of_jointB {ν : ℂ} {mu : ℕ → ℂ} (hμ : μ ≠ 0) (hx : x ∈ RH.WaveSystem.cusp) (hx0 : x ≠ 0)
    (hK : KopB b (KopB b x) = μ • x) (hL : μ⁻¹ • LopB b (KopB b x) = ν • x)
    (hH : ∀ (p : ℕ) [Fact p.Prime], HopE p x = mu p • x) :
    ∃ r : ℂ, EvenWave (fun z => μ⁻¹ * psiB b (KopB b x) z) r mu ∧
      EvenCoeffL2 (fun z => μ⁻¹ * psiB b (KopB b x) z) ∧
      ∀ Y : ℝ, 1 ≤ Y → ∫⁻ z in tile ∩ {z : ℍ | Y < z.im}, ‖μ⁻¹ * psiB b (KopB b x) z‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ))) * ∫⁻ z in tile, ‖μ⁻¹ * psiB b (KopB b x) z‖ₑ ^ 2 := by
  obtain ⟨r, hw⟩ := evenWave_of_jointB hμ hx hx0 hK hL hH
  have hc := evenCoeffL2_eigenB (b := b) μ hx
  exact ⟨r, hw, hc, fun Y hY => RH.GravityLaw.NoEscapeProof.even_cusp_le hw hc hY⟩

/-! ## 2. A joint eigenvector in every nonzero eigenspace -/

/-- **A joint eigenvector in every nonzero eigenspace of `KopB b²` on `cusp`.** -/
theorem exists_joint_in_eigenspaceB (hμ : μ ≠ 0) {x₀ : H} (hx₀ : x₀ ∈ RH.WaveSystem.cusp) (hx₀0 : x₀ ≠ 0)
    (he : KopB b (KopB b x₀) = μ • x₀) :
    ∃ (x : H) (ν : ℂ) (mu : ℕ → ℂ), x ∈ RH.WaveSystem.cusp ∧ x ≠ 0 ∧ KopB b (KopB b x) = μ • x ∧
      μ⁻¹ • LopB b (KopB b x) = ν • x ∧ ∀ (p : ℕ) [Fact p.Prime], HopE p x = mu p • x := by
  let V0 : Submodule ℂ H := Module.End.eigenspace (((KopB b).comp (KopB b) : H →L[ℂ] H) : Module.End ℂ H) μ
  let V : Submodule ℂ H := RH.WaveSystem.cusp ⊓ V0
  have hV : ∀ v : H, v ∈ V ↔ v ∈ RH.WaveSystem.cusp ∧ KopB b (KopB b v) = μ • v := fun v =>
    Submodule.mem_inf.trans (and_congr_right fun _ => Module.End.mem_eigenspace_iff)
  have hfd : FiniteDimensional ℂ V := by
    let E := Module.End.eigenspace (PopCB b).toLinearMap μ
    have : FiniteDimensional ℂ E := finiteDimensional_eigenspace_PopCB hμ
    have hle : V ≤ E.map RH.WaveSystem.cusp.subtype := by
      intro v hv
      rw [hV] at hv
      refine Submodule.mem_map.2 ⟨⟨v, hv.1⟩, ?_, rfl⟩
      rw [Module.End.mem_eigenspace_iff]
      exact Subtype.ext hv.2
    exact Submodule.finiteDimensional_of_le hle
  have hnt : Nontrivial V := by
    refine Submodule.nontrivial_iff_ne_bot.2 fun hbot => hx₀0 ?_
    have : x₀ ∈ V := (hV _).2 ⟨hx₀, he⟩
    rw [hbot, Submodule.mem_bot] at this
    exact this
  -- the Laplacian and the Hecke operators on the eigenspace
  let T : H →ₗ[ℂ] H := μ⁻¹ • ((LopB b : H →ₗ[ℂ] H) ∘ₗ (KopB b : H →ₗ[ℂ] H))
  have hT : ∀ v ∈ V, T v ∈ V := by
    intro v hv
    rw [hV] at hv ⊢
    show μ⁻¹ • LopB b (KopB b v) ∈ RH.WaveSystem.cusp ∧
      KopB b (KopB b (μ⁻¹ • LopB b (KopB b v))) = μ • (μ⁻¹ • LopB b (KopB b v))
    refine ⟨RH.WaveSystem.cusp.smul_mem _ (LopB_mem_cusp (KopB_mem_cusp hv.1)), ?_⟩
    rw [map_smul, map_smul, KopB_LopB, KopB_LopB, hv.2, map_smul, map_smul, smul_comm]
  have hH : ∀ (p : {p : ℕ // p.Prime}), ∀ v ∈ V, (HopEP p : H →ₗ[ℂ] H) v ∈ V := by
    intro p v hv
    have : Fact p.1.Prime := ⟨p.2⟩
    rw [hV] at hv ⊢
    show HopE p.1 v ∈ RH.WaveSystem.cusp ∧ KopB b (KopB b (HopE p.1 v)) = μ • HopE p.1 v
    exact ⟨HopE_mem_cusp_of_eigenB p.1 hμ hv.1 hv.2, by rw [KopB_HopE, KopB_HopE, hv.2, map_smul]⟩
  have cTH : ∀ (p : {p : ℕ // p.Prime}) (v : H),
      T ((HopEP p : H →ₗ[ℂ] H) v) = (HopEP p : H →ₗ[ℂ] H) (T v) := by
    intro p v
    have : Fact p.1.Prime := ⟨p.2⟩
    show μ⁻¹ • LopB b (KopB b (HopE p.1 v)) = HopE p.1 (μ⁻¹ • LopB b (KopB b v))
    rw [KopB_HopE, LopB_HopE, map_smul]
  have cHH : ∀ (p q : {p : ℕ // p.Prime}) (v : H),
      (HopEP p : H →ₗ[ℂ] H) ((HopEP q : H →ₗ[ℂ] H) v) = (HopEP q : H →ₗ[ℂ] H) ((HopEP p : H →ₗ[ℂ] H) v) := by
    intro p q v
    have : Fact p.1.Prime := ⟨p.2⟩
    have : Fact q.1.Prime := ⟨q.2⟩
    exact HopE_comm p.1 q.1 v
  let B : Option {p : ℕ // p.Prime} → Module.End ℂ V
    | none => T.restrict hT
    | some p => (HopEP p : H →ₗ[ℂ] H).restrict (hH p)
  have hc : ∀ i j, B i ∘ₗ B j = B j ∘ₗ B i := by
    rintro (_ | p) (_ | q)
    · rfl
    · exact RH.BilliardBound.restrict_comm _ _ fun v => cTH q v
    · exact RH.BilliardBound.restrict_comm _ _ fun v => (cTH p v).symm
    · exact RH.BilliardBound.restrict_comm _ _ fun v => cHH p q v
  obtain ⟨v, hv0, hcv⟩ := RH.BilliardBound.exists_common_eigenvector B hc
  have hv0' : (v : H) ≠ 0 := fun h => hv0 (Subtype.ext h)
  obtain ⟨ν, hν⟩ := hcv none
  have hLv : μ⁻¹ • LopB b (KopB b (v : H)) = ν • (v : H) := by
    have h := congrArg Subtype.val hν
    simp only [B, LinearMap.coe_restrict_apply, Submodule.coe_smul] at h
    exact h
  have hvV := (hV v).1 v.2
  let mu : ℕ → ℂ := fun p => if hp : p.Prime then Classical.choose (hcv (some ⟨p, hp⟩)) else 0
  have hmu : ∀ (p : ℕ) [Fact p.Prime], HopE p (v : H) = mu p • (v : H) := by
    intro p _
    have hp : p.Prime := Fact.out
    have h := Classical.choose_spec (hcv (some ⟨p, hp⟩))
    have h2 := congrArg Subtype.val h
    simp only [B, LinearMap.coe_restrict_apply, Submodule.coe_smul] at h2
    simp only [mu, dif_pos hp]
    exact h2
  exact ⟨v, ν, mu, hvV.1, hv0', hvV.2, hLv, hmu⟩

/-- **An even Hecke–Maaß wave exists as soon as the smoothing operator of some bump is not zero on `cusp`**, with
`EvenCoeffL2` and no escape of mass. For `b = hb` this is K2's `exists_evenWave` (`KopB_hb`). -/
theorem exists_evenWaveB {f : H} (hf : f ∈ RH.WaveSystem.cusp) (hKf : KopB b f ≠ 0) :
    ∃ (u : ℂ → ℂ) (r : ℂ) (mu : ℕ → ℂ), EvenWave u r mu ∧ EvenCoeffL2 u ∧
      ∀ Y : ℝ, 1 ≤ Y → ∫⁻ z in tile ∩ {z : ℍ | Y < z.im}, ‖u z‖ₑ ^ 2 ≤
        ENNReal.ofReal (2 ^ 32 * Y ^ (-(1 / 4 : ℝ))) * ∫⁻ z in tile, ‖u z‖ₑ ^ 2 := by
  obtain ⟨μ, x₀, hμ, hx₀, hx₀0, he⟩ := exists_cusp_eigenB hf hKf
  obtain ⟨x, ν, mu, hx, hx0, hK, hL, hH⟩ := exists_joint_in_eigenspaceB hμ hx₀ hx₀0 he
  obtain ⟨r, hw, hc, hbd⟩ := noEscape_of_jointB hμ hx hx0 hK hL hH
  exact ⟨_, r, mu, hw, hc, hbd⟩

end RH.WaveSystem.Bump
