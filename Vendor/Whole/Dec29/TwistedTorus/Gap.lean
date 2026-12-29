import Vendor.Whole.Dec29.TwistedTorus.Slice
import Vendor.Whole.Dec27.DefectClimb.WeakExcess

/-!
# The SU(2) gap at weak coupling on a fixed twisted torus

Tom, 2026-12-29: "Prove the weak-coupling SU(2) gap on a fixed twisted torus; no continuum claim".

Wilson's `SU(2)` theory in four dimensions on `(ℤ/l)² × ℤ/a × time`, with one unit of 't Hooft flux through the small torus `(ℤ/l)²`. `twT a l β` is its transfer operator on the slice `a × l × l`, `flipT` the flip across the long
direction, whose sectors are the electric flux `0` and `1` along it.

**`twisted_torus_gap`**: for every `l ≥ 1` there are `L₀` and `β₀` such that for every `β ≥ β₀` and every long side `a ≥ 2L₀`:
* in each flux sector the transfer operator has the ratio `e^{−(log 2)/L₀}`: a gap that depends neither on `a` nor on `β`;
* on all states it has the ratio `max (e^{−(log 2)/L₀}) (tanh (β l²))`.

**`twisted_torus_uniform`**: so at every `β ≥ β₀` there is one `δ > 0` for every long side `a ≥ 2L₀`.

**How.** With the flux the flat field has no gauge symmetry but `±1` and no flat direction, so the box tends, as `β → ∞`, to one over a determinant (`box_limit`), the same in both flux sectors (`sector_limit`), and the purity of that
determinant tends to one with the time (`lap_purity`). So one box passes the doubling criterion at every large `β` (`box_passes`), and the criterion gives every larger side (`Box2.purity`).

**What it is not.** `l` is a number of lattice sites, fixed while `β → ∞`, so the small torus shrinks in physical units: this is not a gap on `ℝ⁴` and says nothing on the continuum. `L₀` and `β₀` depend on `l` and `β₀` is not computed.
The full ratio tends to one as `β → ∞`, because the two fluxes become degenerate; the ratio inside each sector does not.

**Prior art.** T. Misumi, arXiv:2612.00849 (1 December 2026), claims this gap in infinite volume, with the glueball below the two-torelon threshold, on paper. The proof here, by the box criterion of `RH.OneBox`, does not use that paper.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open MeasureTheory StatementsV3 Filter Topology Real RH.TransferOperator RH.OneBox RH.ToricCode

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

variable {t a l : ℕ}

/-! ## The slice -/

/-- One unit of flux through the small torus: `−1` on the faces at the corner of its two walls. -/
def s3W (y : Fin a × Fin l × Fin l) (i j : Fin 3) : SUN 2 := if ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) ∧ lastPt y.2.1 ∧ lastPt y.2.2 then negOne else 1

/-- The flip across the wall of the long direction. -/
def cF (y : Fin a × Fin l × Fin l) (i : Fin 3) : SUN 2 := if i = 0 ∧ lastPt y.1 then negOne else 1

theorem centre_cF : CentreTwist (sliceSh a l l) cF where
  central q k g := by unfold cF; split_ifs <;> simp [negOne_central]
  sq q k := by unfold cF; split_ifs <;> simp [negOne_sq]
  shift p i j hji := by
    unfold cF
    by_cases hi : i = 0
    · subst hi; rw [sliceSh_fst a l l hji]
    · simp [hi]

/-- **The transfer kernel of the twisted slice** `a × l × l`. -/
def twK (a l : ℕ) (β : ℝ) : C(Links 2 (Fin a × Fin l × Fin l) × Links 2 (Fin a × Fin l × Fin l), ℝ) := aKernel (sliceSh a l l) β (sAct3 (sliceSh a l l) s3W) (continuous_sAct3 s3W)

/-- **The transfer operator of the twisted slice.** -/
def twT (a l : ℕ) (β : ℝ) : L2 (linkHaar 2 (Fin a × Fin l × Fin l)) →L[ℝ] L2 (linkHaar 2 (Fin a × Fin l × Fin l)) := kerOp (linkHaar 2 (Fin a × Fin l × Fin l)) (twK a l β)

/-- With no flux through the small torus it is the transfer operator of Wilson's theory on the box: the twist is in the signs `s3W` alone. -/
theorem untwisted (a l : ℕ) (β : ℝ) : aKernel (sliceSh a l l) β (sAct3 (sliceSh a l l) fun _ _ _ => (1 : SUN 2)) (continuous_sAct3 _) = siteKernel 2 (sliceSh a l l) β := by
  have h : ∀ U : Links 2 (Fin a × Fin l × Fin l), sAct3 (sliceSh a l l) (fun _ _ _ => (1 : SUN 2)) U = sAct (sliceSh a l l) U := fun U => by unfold sAct3 sAct; simp only [one_mul]
  ext p
  rw [show p = (p.1, p.2) from rfl, aKernel_apply, siteKernel_apply, h, h]

/-- The flip across the long direction, as a symmetry of the kernel. -/
def flipT (a l : ℕ) (β : ℝ) : Twist (linkHaar 2 (Fin a × Fin l × Fin l)) (twK a l β) := aTwist (continuous_sAct3 s3W) centre_cF (sAct3_twist centre_cF)

/-- **The transfer operator in the sector of flux `s = 1` (none) or `s = −1` (one unit)** along the long direction. -/
def secT (a l : ℕ) (β s : ℝ) : L2 (linkHaar 2 (Fin a × Fin l × Fin l)) →L[ℝ] L2 (linkHaar 2 (Fin a × Fin l × Fin l)) := kerOp (linkHaar 2 (Fin a × Fin l × Fin l)) ((flipT a l β).ker s)

theorem twK_symm (β : ℝ) (x y : Links 2 (Fin a × Fin l × Fin l)) : twK a l β (x, y) = twK a l β (y, x) := aKernel_symm _ _ _ _

theorem twK_nonneg {β : ℝ} (hβ : 0 ≤ β) (f : L2 (linkHaar 2 (Fin a × Fin l × Fin l))) : 0 ≤ inner ℝ f (kerOp (linkHaar 2 (Fin a × Fin l × Fin l)) (twK a l β) f) :=
  aKernel_nonneg _ _ hβ (sAct3_nonneg s3W) f

/-! ## The boxes -/

/-- The partition function of the twisted box. -/
def Z0 (l : ℕ) (β : ℝ) (t a : ℕ) : ℝ := sigZ (fun μ => shf t a l μ) (sW (t := t) (a := a) (l := l)) β

/-- Both units of twist. -/
def sB (x : BX t a l) (μ ν : Fin 4) : SUN 2 := sW x μ ν * s01 x μ ν

/-- The partition function with a second unit of twist in the plane of the two long directions. -/
def Z1 (l : ℕ) (β : ℝ) (t a : ℕ) : ℝ := sigZ (fun μ => shf t a l μ) (sB (t := t) (a := a) (l := l)) β

theorem s01_central (x : BX t a l) (μ ν : Fin 4) (g : SUN 2) : s01 x μ ν * g = g * s01 x μ ν := by unfold s01; split_ifs <;> simp [negOne_central]

theorem faceSign_sB : FaceSign (sB (t := t) (a := a) (l := l)) where
  symm x μ ν := by
    unfold sB
    rw [faceSign_sW.symm x μ ν]
    congr 1
    unfold s01
    exact if_congr (and_congr_left' ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩) rfl rfl
  central x μ ν g := by unfold sB; rw [mul_assoc, s01_central, ← mul_assoc, faceSign_sW.central, mul_assoc]
  sq x μ ν := by
    unfold sB
    have h : s01 x μ ν * s01 x μ ν = 1 := by unfold s01; split_ifs <;> simp [negOne_sq]
    calc sW x μ ν * s01 x μ ν * (sW x μ ν * s01 x μ ν) = sW x μ ν * (s01 x μ ν * sW x μ ν) * s01 x μ ν := by group
      _ = sW x μ ν * (sW x μ ν * s01 x μ ν) * s01 x μ ν := by rw [s01_central x μ ν (sW x μ ν)]
      _ = (sW x μ ν * sW x μ ν) * (s01 x μ ν * s01 x μ ν) := by group
      _ = 1 := by rw [h, faceSign_sW.sq, one_mul]

theorem last_iff {m : ℕ} (i : Fin (m + 1)) : i + 1 = 0 ↔ lastPt i := by
  rw [← finRotate_apply]
  constructor
  · intro h
    by_contra hn
    have h1 := rot_val hn
    rw [h] at h1
    simp at h1
  · intro h; exact Fin.ext (by rw [rot_last h]; rfl)

theorem time_shift (m : ℕ) (μ : Fin 4) (x : BX (m + 1) a l) : (Equiv.refl (BX (m + 1) a l)) (timeSh (m + 1) (sliceSh a l l) μ x) = shf (m + 1) a l (Equiv.refl (Fin 4) μ) (Equiv.refl _ x) := by
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact Prod.ext (finRotate_apply (n := m + 1) x.1).symm rfl
  · fin_cases i <;> rfl

theorem faceSign_bs' {m : ℕ} {S : Type} (s₃ : S → Fin 3 → Fin 3 → SUN 2) (c : S → Fin 3 → SUN 2) (x : ZMod (m + 1) × S) (i : Fin 3) : bothSign (m + 1) s₃ c x i.succ 0 = if x.1 + 1 = 0 then c x.2 i else 1 := rfl
theorem faceSign_bs {m : ℕ} {S : Type} (s₃ : S → Fin 3 → Fin 3 → SUN 2) (x : ZMod (m + 1) × S) (i : Fin 3) : bothSign (m + 1) s₃ (fun _ _ => 1) x i.succ 0 = if x.1 + 1 = 0 then 1 else 1 := rfl

theorem s3W_eq (x : BX t a l) (i j : Fin 3) : s3W x.2 i j = sW x i.succ j.succ := by
  unfold s3W sW
  refine if_congr (and_congr ?_ Iff.rfl) rfl rfl
  revert i j; decide

theorem trZ_box (β : ℝ) {t : ℕ} (ht : 1 ≤ t) (a : ℕ) : trZ (linkHaar 2 (Fin a × Fin l × Fin l)) (twK a l β) t = Z0 l β t a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  refine (trZ_steps β m).trans ?_
  refine sigZ_congr _ _ faceSign_sW (Equiv.refl (BX (m + 1) a l)) (Equiv.refl _) (time_shift m) (fun x μ ν => ?_) β
  show bothSign (m + 1) s3W (fun _ _ => 1) x μ ν = sW (t := m + 1) x μ ν
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · exact (if_neg (by rintro ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩ <;> exact absurd h (by decide))).symm
  · refine (bothSign_time (n := m + 1) s3W (fun _ _ => 1) x j).trans ((ite_self _).trans ?_)
    exact (if_neg (by rintro ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩ <;> exact absurd h (by decide))).symm
  · refine ((faceSign_bs s3W x i).trans (ite_self _)).trans ?_
    exact (if_neg (by rintro ⟨⟨-, h⟩ | ⟨-, h⟩, -⟩ <;> exact absurd h (by decide))).symm
  · refine (bothSign_space (n := m + 1) s3W (fun _ _ => 1) x i j).trans ?_
    exact s3W_eq x i j

theorem tw_box (β : ℝ) {t : ℕ} (ht : 1 ≤ t) (a : ℕ) : (flipT a l β).tw t = Z1 l β t a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  refine (tw_steps centre_cF β m).trans ?_
  refine sigZ_congr _ _ faceSign_sB (Equiv.refl (BX (m + 1) a l)) (Equiv.refl _) (time_shift m) (fun x μ ν => ?_) β
  show bothSign (m + 1) s3W cF x μ ν = sB (t := m + 1) x μ ν
  have hw0 : ∀ i : Fin 3, (if (x.1 : ZMod (m + 1)) + 1 = 0 then cF x.2 i else 1) = if i = 0 ∧ wall 0 (x : BX (m + 1) a l) ∧ wall 1 (x : BX (m + 1) a l) then negOne else 1 := fun i => by
    have e : ((x.1 : ZMod (m + 1)) + 1 = 0) ↔ wall 0 (x : BX (m + 1) a l) := last_iff (m := m) x.1
    have e1 : lastPt x.2.1 ↔ wall 1 (x : BX (m + 1) a l) := Iff.rfl
    unfold cF
    rw [if_congr e rfl rfl]
    by_cases h0 : wall 0 (x : BX (m + 1) a l) <;> by_cases h1 : wall 1 (x : BX (m + 1) a l) <;> by_cases h2 : i = 0 <;> simp [e1, h0, h1, h2]
  refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
  · have h1 : sW (x : BX (m + 1) a l) 0 0 = 1 := if_neg (by rintro ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩ <;> exact absurd h (by decide))
    have h2 : s01 (x : BX (m + 1) a l) 0 0 = 1 := if_neg (by rintro ⟨⟨-, h⟩ | ⟨h, -⟩, -⟩ <;> exact absurd h (by decide))
    show (1 : SUN 2) = sW _ _ _ * s01 _ _ _
    rw [h1, h2, one_mul]
  · refine ((bothSign_time (n := m + 1) s3W cF x j).trans (hw0 j)).trans ?_
    have h1 : sW (x : BX (m + 1) a l) 0 j.succ = 1 := if_neg (by rintro ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩ <;> exact absurd h (by decide))
    show _ = sW _ _ _ * s01 _ _ _
    rw [h1, one_mul]
    unfold s01
    refine if_congr ?_ rfl rfl
    fin_cases j <;> simp
  · refine ((faceSign_bs' s3W cF x i).trans (hw0 i)).trans ?_
    have h1 : sW (x : BX (m + 1) a l) i.succ 0 = 1 := if_neg (by rintro ⟨⟨-, h⟩ | ⟨-, h⟩, -⟩ <;> exact absurd h (by decide))
    show _ = sW _ _ _ * s01 _ _ _
    rw [h1, one_mul]
    unfold s01
    refine if_congr ?_ rfl rfl
    fin_cases i <;> simp
  · refine (bothSign_space (n := m + 1) s3W cF x i j).trans ?_
    have h01 : s01 (x : BX (m + 1) a l) i.succ j.succ = 1 := if_neg (by rintro ⟨⟨h, -⟩ | ⟨-, h⟩, -⟩ <;> exact absurd h (Fin.succ_ne_zero _))
    show _ = sW _ _ _ * s01 _ _ _
    rw [h01, mul_one]
    exact s3W_eq x i j

/-- The exchange of the two long directions. -/
def swp (t a l : ℕ) : BX t a l ≃ BX a t l := ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩

theorem swp_shift (μ : Fin 4) (x : BX t a l) : swp t a l (shf t a l μ x) = shf a t l (Equiv.swap 0 1 μ) (swp t a l x) := by fin_cases μ <;> rfl

theorem swp_sW (x : BX t a l) (μ ν : Fin 4) : sW x μ ν = sW (swp t a l x) (Equiv.swap 0 1 μ) (Equiv.swap 0 1 ν) := by
  have e : (((μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2))) ↔ ((Equiv.swap (0 : Fin 4) 1 μ = 2 ∧ Equiv.swap (0 : Fin 4) 1 ν = 3) ∨ (Equiv.swap (0 : Fin 4) 1 μ = 3 ∧ Equiv.swap (0 : Fin 4) 1 ν = 2)) := by
    revert μ ν; decide
  unfold sW
  exact if_congr (and_congr e Iff.rfl) rfl rfl

theorem swp_s01 (x : BX t a l) (μ ν : Fin 4) : s01 x μ ν = s01 (swp t a l x) (Equiv.swap 0 1 μ) (Equiv.swap 0 1 ν) := by
  have e : (((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0))) ↔ ((Equiv.swap (0 : Fin 4) 1 μ = 0 ∧ Equiv.swap (0 : Fin 4) 1 ν = 1) ∨ (Equiv.swap (0 : Fin 4) 1 μ = 1 ∧ Equiv.swap (0 : Fin 4) 1 ν = 0)) := by
    revert μ ν; decide
  unfold s01
  exact if_congr (and_congr e and_comm) rfl rfl

theorem Z0_swap (β : ℝ) (t a : ℕ) : Z0 l β t a = Z0 l β a t := sigZ_congr _ _ faceSign_sW (swp t a l) (Equiv.swap 0 1) swp_shift swp_sW β
theorem Z1_swap (β : ℝ) (t a : ℕ) : Z1 l β t a = Z1 l β a t :=
  sigZ_congr _ _ faceSign_sB (swp t a l) (Equiv.swap 0 1) swp_shift (fun x μ ν => by unfold sB; rw [swp_sW, swp_s01]) β

/-- The weight of one flux sector on the box `t × a × l × l`. -/
def Zs (l : ℕ) (β s : ℝ) (t a : ℕ) : ℝ := (flipT a l β).sec s t

theorem Zs_eq (β : ℝ) {s : ℝ} (hs : s * s = 1) {t : ℕ} (ht : 1 ≤ t) (a : ℕ) : Zs l β s t a = (Z0 l β t a + s * Z1 l β t a) / 2 := by
  unfold Zs
  rw [Twist.sec_eq _ hs, trZ_box β ht, tw_box β ht]

theorem Zs_spec {β : ℝ} (hβ : 0 ≤ β) {s : ℝ} (hs : s * s = 1) (a : ℕ) : Spectral fun t => Zs l β s t a := (flipT a l β).spectral_sec (twK_symm β) (twK_nonneg hβ) hs

theorem Zs_swap (β : ℝ) {s : ℝ} (hs : s * s = 1) {t a : ℕ} (ht : 1 ≤ t) (ha : 1 ≤ a) : Zs l β s t a = Zs l β s a t := by
  rw [Zs_eq β hs ht, Zs_eq β hs ha, Z0_swap, Z1_swap]

/-! ## Weak coupling -/

/-- The factor of one site. -/
def wS (β : ℝ) : ℝ := (√β) ^ 12 * gam β ^ 3

variable [NeZero t] [NeZero a] [NeZero l]

theorem Z0_limit : Tendsto (fun β => wS β ^ Fintype.card (BX t a l) * Z0 l β t a) atTop (𝓝 (2 * (√(2 * π) ^ 12) ^ Fintype.card (BX t a l) / detB t a l)) := by
  have h := box_limit (t := t) (a := a) (l := l)
  refine h.congr fun β => ?_
  show _ = wS β ^ _ * sigZ (fun μ => (bg t a l).τ μ) (bg t a l).s β
  rw [Bg.sigZ_eq]; rfl

/-- **The second unit of twist costs a fixed action**, so its box is exponentially small. -/
theorem Z1_small : ∃ δ : ℝ, 0 < δ ∧ ∀ β, 0 ≤ β → 0 ≤ Z1 l β t a ∧ Z1 l β t a ≤ exp (-(β * δ)) := by
  set f : Lk (BX t a l) → ℝ := sigAct (fun μ => shf t a l μ) sB with hf
  have hc : Continuous f := by
    unfold f sigAct plaq4
    refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
    exact (continuous_plaq 2).comp (by fun_prop)
  have h0 : ∀ U, 0 ≤ f U := fun U => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => plaq_nonneg 2 _
  obtain ⟨δ, hδ, hle⟩ := Bg.pos_below (isCompact_univ (X := Lk (BX t a l))) hc fun U _ => by
    refine lt_of_le_of_ne (h0 U) fun h => ?_
    -- in the variable `u` every face would be flat
    set u : Lk (BX t a l) := fun x μ => U x μ * (bW μ x)⁻¹ with hu
    have hU : (bg t a l).field u = U := by funext x μ; show U x μ * (bW μ x)⁻¹ * bW μ x = U x μ; group
    refine no_flat u fun x μ ν hμν => ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => plaq_nonneg 2 _).1 h.symm x (Finset.mem_univ x)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => plaq_nonneg 2 _).1 h1 μ (Finset.mem_univ μ)
    have h3 := plaq_zero ((Finset.sum_eq_zero_iff_of_nonneg fun ν _ => plaq_nonneg 2 _).1 h2 ν (by simp [hμν]))
    have h4 := (bg t a l).sign_face u x μ ν
    rw [hU] at h4
    rw [← h4, ← mul_assoc, s01_central]
    exact h3
  refine ⟨δ, hδ, fun β hβ => ⟨integral_nonneg fun _ => (exp_pos _).le, ?_⟩⟩
  have hi : Integrable (fun U => exp (-(β * f U))) (lkHaar (BX t a l)) := compact_integrable (by fun_prop)
  have h := integral_mono hi (integrable_const (exp (-(β * δ)))) fun U => exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hle U (Set.mem_univ U)) hβ))
  simpa [Z1, sigZ] using h

/-- **Both flux sectors have the same limit**, one over the determinant. -/
theorem sector_limit {s : ℝ} (hs : s * s = 1) : Tendsto (fun β => wS β ^ Fintype.card (BX t a l) * Zs l β s t a) atTop (𝓝 ((√(2 * π) ^ 12) ^ Fintype.card (BX t a l) / detB t a l)) := by
  obtain ⟨δ, hδ, h1⟩ := Z1_small (t := t) (a := a) (l := l)
  set N := Fintype.card (BX t a l)
  have hw : ∀ β, 0 < β → 0 < wS β := fun β hβ => mul_pos (pow_pos (sqrt_pos.2 hβ) _) (pow_pos (gam_pos hβ) _)
  have hz : Tendsto (fun β => wS β ^ N * Z1 l β t a) atTop (𝓝 0) := by
    refine squeeze_zero' ((eventually_gt_atTop 0).mono fun β hβ => mul_nonneg (pow_pos (hw β hβ) N).le (h1 β hβ.le).1) ((eventually_gt_atTop 0).mono fun β hβ => ?_) (decay (12 * N) (3 * N) hδ)
    rw [show wS β ^ N = (√β) ^ (12 * N) * gam β ^ (3 * N) by rw [wS, mul_pow, ← pow_mul, ← pow_mul]]
    exact mul_le_mul_of_nonneg_left (h1 β hβ.le).2 (mul_pos (pow_pos (sqrt_pos.2 hβ) _) (pow_pos (gam_pos hβ) _)).le
  have h2 := (Z0_limit (t := t) (a := a) (l := l)).add (hz.const_mul s)
  have h3 := h2.div_const 2
  rw [mul_zero, add_zero] at h3
  have e : 2 * (√(2 * π) ^ 12) ^ N / detB t a l / 2 = (√(2 * π) ^ 12) ^ N / detB t a l := by ring
  rw [e] at h3
  refine h3.congr fun β => ?_
  rw [Zs_eq β hs (NeZero.one_le)]
  ring

/-- The purity of the determinants. -/
theorem det_purity : 1 - 12 * Fintype.card (Fin a × Fin l × Fin l) * ((1 + √(4 / (l : ℝ) ^ 2)) ^ t)⁻¹ ≤ detB t a l ^ 2 / detB (2 * t) a l := by
  have hl : (0 : ℝ) < (l : ℝ) := by exact_mod_cast NeZero.pos l
  set q := 4 * Fintype.card (Fin a × Fin l × Fin l) * ((1 + √(4 / (l : ℝ) ^ 2)) ^ t)⁻¹ with hq
  have h1 : ∀ c : Fin 3, 1 - q ≤ (lap t (Am a l c)).det ^ 2 / (lap (2 * t) (Am a l c)).det := fun c => lap_purity (NeZero.pos t) (Am_pos c) (by positivity) (Am_eig c)
  have hp : ∀ c : Fin 3, 0 < (lap t (Am a l c)).det ^ 2 / (lap (2 * t) (Am a l c)).det := fun c => div_pos (pow_pos (det_lap_pos (NeZero.pos t) (Am_pos c)) 2) (det_lap_pos (by have := NeZero.pos t; omega) (Am_pos c))
  have hq0 : 0 ≤ q := by positivity
  have e : detB t a l ^ 2 / detB (2 * t) a l = ∏ c : Fin 3, (lap t (Am a l c)).det ^ 2 / (lap (2 * t) (Am a l c)).det := by
    unfold detB; rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  rw [e, Fin.prod_univ_three]
  have h0 := h1 0; have h1' := h1 1; have h2 := h1 2
  have p0 := hp 0; have p1 := hp 1; have p2 := hp 2
  have goal1 : 1 - 12 * Fintype.card (Fin a × Fin l × Fin l) * ((1 + √(4 / (l : ℝ) ^ 2)) ^ t)⁻¹ = 1 - 3 * q := by rw [hq]; ring
  rw [goal1]
  rcases le_or_gt q 1 with hq1 | hq1
  · have a1 := mul_le_mul (mul_le_mul h0 h1' (by linarith) p0.le) h2 (by linarith) (mul_pos p0 p1).le
    refine le_trans ?_ a1
    nlinarith [mul_nonneg hq0 (sq_nonneg q), sq_nonneg q, mul_nonneg (sq_nonneg q) (sub_nonneg.2 hq1)]
  · exact le_trans (by linarith) (mul_pos (mul_pos p0 p1) p2).le

omit [NeZero t] [NeZero a] in
/-- **One box passes the test at every large `β`**, in both flux sectors. -/
theorem box_passes : ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ s : ℝ, (s = 1 ∨ s = -1) →
    0 < Zs l β s L₀ (2 * L₀) ∧ 1 - 1 / 160 ≤ Zs l β s (2 * L₀) (2 * L₀) / Zs l β s L₀ (2 * L₀) ^ 2 := by
  have hl : (0 : ℝ) < (l : ℝ) := by exact_mod_cast NeZero.pos l
  set y := 1 + √(4 / (l : ℝ) ^ 2) with hy
  have hy1 : 1 < y := by have := sqrt_pos.2 (show (0 : ℝ) < 4 / (l : ℝ) ^ 2 by positivity); linarith
  -- a long enough box
  obtain ⟨L₀, hL₀, hq⟩ : ∃ L₀ : ℕ, 2 ≤ L₀ ∧ 24 * (l : ℝ) ^ 2 * (L₀ * (y⁻¹) ^ L₀) < 1 / 160 := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * (y⁻¹) ^ n) atTop (𝓝 0) := tendsto_self_mul_const_pow_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hy1)
    have h2 := h1.const_mul (24 * (l : ℝ) ^ 2)
    rw [mul_zero] at h2
    obtain ⟨n, h3, h4⟩ := ((h2.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 160 by norm_num))).and (eventually_ge_atTop 2)).exists
    exact ⟨n, h4, h3⟩
  have i1 : NeZero L₀ := ⟨by omega⟩
  have i2 : NeZero (2 * L₀) := ⟨by omega⟩
  set N := Fintype.card (BX L₀ (2 * L₀) l) with hN
  have hN2 : Fintype.card (BX (2 * L₀) (2 * L₀) l) = N * 2 := by simp only [hN, Fintype.card_prod, Fintype.card_fin]; ring
  set κ := √(2 * π) ^ 12 with hκ
  have hκ0 : 0 < κ := pow_pos (sqrt_pos.2 (by positivity)) _
  have hw : ∀ β, 0 < β → 0 < wS β := fun β hβ => mul_pos (pow_pos (sqrt_pos.2 hβ) _) (pow_pos (gam_pos hβ) _)
  have D1 := detB_pos (t := L₀) (a := 2 * L₀) (l := l)
  have D2 := detB_pos (t := 2 * L₀) (a := 2 * L₀) (l := l)
  have hdet : 1 - 1 / 160 < detB L₀ (2 * L₀) l ^ 2 / detB (2 * L₀) (2 * L₀) l := by
    refine lt_of_lt_of_le ?_ (det_purity (t := L₀) (a := 2 * L₀) (l := l))
    have e : 12 * (Fintype.card (Fin (2 * L₀) × Fin l × Fin l) : ℝ) * (y ^ L₀)⁻¹ = 24 * (l : ℝ) ^ 2 * (L₀ * (y⁻¹) ^ L₀) := by
      simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [inv_pow]; ring
    rw [e]; linarith
  have one : ∀ s : ℝ, s * s = 1 → ∀ᶠ β in atTop, 0 < Zs l β s L₀ (2 * L₀) ∧ 1 - 1 / 160 ≤ Zs l β s (2 * L₀) (2 * L₀) / Zs l β s L₀ (2 * L₀) ^ 2 := fun s hs => by
    have l1 := sector_limit (t := L₀) (a := 2 * L₀) (l := l) hs
    have l2 := sector_limit (t := 2 * L₀) (a := 2 * L₀) (l := l) hs
    rw [← hN] at l1
    rw [hN2] at l2
    have hpos : 0 < κ ^ N / detB L₀ (2 * L₀) l := div_pos (pow_pos hκ0 N) D1
    have l3 := l2.div (l1.pow 2) (pow_pos hpos 2).ne'
    have e : κ ^ (N * 2) / detB (2 * L₀) (2 * L₀) l / (κ ^ N / detB L₀ (2 * L₀) l) ^ 2 = detB L₀ (2 * L₀) l ^ 2 / detB (2 * L₀) (2 * L₀) l := by
      rw [pow_mul, div_pow]
      have := (pow_pos hκ0 N).ne'
      field_simp
    rw [e] at l3
    filter_upwards [l1.eventually (lt_mem_nhds hpos), l3.eventually (lt_mem_nhds hdet), eventually_gt_atTop 0] with β h1 h2 h3
    have hwN := pow_pos (hw β h3) N
    refine ⟨(mul_pos_iff_of_pos_left hwN).1 h1, le_of_lt ?_⟩
    have e2 : wS β ^ (N * 2) * Zs l β s (2 * L₀) (2 * L₀) / (wS β ^ N * Zs l β s L₀ (2 * L₀)) ^ 2 = Zs l β s (2 * L₀) (2 * L₀) / Zs l β s L₀ (2 * L₀) ^ 2 := by
      rw [pow_mul, mul_pow, mul_div_mul_left _ _ (pow_pos hwN 2).ne']
    rw [← e2]; exact h2
  obtain ⟨β₀, h0⟩ := ((one 1 (by norm_num)).and ((one (-1) (by norm_num)).and (eventually_gt_atTop 0))).exists_forall_of_atTop
  refine ⟨L₀, hL₀, β₀, (h0 β₀ le_rfl).2.2, fun β hβ s hs => ?_⟩
  rcases hs with rfl | rfl
  · exact (h0 β hβ).1
  · exact (h0 β hβ).2.1

/-! ## The gap in each sector -/

omit [NeZero t] [NeZero a] in
/-- The eigenvalues of one sector on every long slice. -/
theorem sector_top {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {β : ℝ} (hβ : 0 ≤ β) {s : ℝ} (hs : s * s = 1) (hp : 0 < Zs l β s L₀ (2 * L₀)) (hbox : 1 - 1 / 160 ≤ Zs l β s (2 * L₀) (2 * L₀) / Zs l β s L₀ (2 * L₀) ^ 2)
    {a : ℕ} (ha : 2 * L₀ ≤ a) : ∃ (ι : Type) (e : HilbertBasis ι ℝ (L2 (linkHaar 2 (Fin a × Fin l × Fin l)))) (lam : ι → ℝ) (i₀ : ι), (∀ i, 0 ≤ lam i) ∧ (∀ i, secT a l β s (e i) = lam i • e i) ∧
      (∀ n, 2 ≤ n → HasSum (fun i => lam i ^ n) (Zs l β s n a)) ∧ 0 < lam i₀ ∧ ∀ i, i ≠ i₀ → lam i ≤ exp (-(log 2 / L₀)) * lam i₀ := by
  have hB : Box2 (Zs l β s) :=
    { pos := fun t a ht ha => pos_everywhere (fun a _ => Zs_spec hβ hs a) (fun t a ht ha => Zs_swap β hs (by omega) (by omega)) hL₀ (by omega : 2 ≤ 2 * L₀) hp ht ha
      spec := fun a _ => Zs_spec hβ hs a
      swap := fun t a ht ha => Zs_swap β hs (by omega) (by omega) }
  obtain ⟨k, hk⟩ := hB.purity hL₀ (u := 1 / 160) (by norm_num) (by norm_num) hbox ha
  obtain ⟨ι, e, lam, h0, he, hsum⟩ := sector_eig (flipT a l β) (twK_symm β) (twK_nonneg hβ) hs
  set n := 2 ^ (k + 1) * L₀ with hn
  have hL₀' : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have hn2 : 2 ≤ n := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  set r := exp (-(log 2 / L₀)) with hr
  have hx : r ^ n = (80 * (1 / 160) : ℝ) ^ 2 ^ (k + 1) := by
    rw [hr, ← exp_nat_mul, hn]
    push_cast
    rw [show (2 : ℝ) ^ (k + 1) * L₀ * -(log 2 / L₀) = ((2 ^ (k + 1) : ℕ) : ℝ) * log (80 * (1 / 160)) by
      rw [show (80 * (1 / 160) : ℝ) = 2⁻¹ by norm_num, log_inv]; push_cast; field_simp, exp_nat_mul, exp_log (by norm_num)]
  rw [← hx] at hk
  have hx0 : 0 < r ^ n := pow_pos (exp_pos _) n
  have hx1 : r ^ n ≤ 1 := by rw [hx]; exact pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨i₀, hi, htop⟩ := exists_top h0 (by omega) (hsum n hn2) (hsum (2 * n) (by omega)) (hB.pos n a hn2 (by omega)) (u := 1 / 80 * r ^ n) (by linarith) hk
  refine ⟨ι, e, lam, i₀, h0, he, hsum, hi, fun i hne => ?_⟩
  refine le_of_pow_le_pow_left₀ (n := n) (by omega) (mul_nonneg (exp_pos _).le hi.le) ?_
  rw [mul_pow]
  refine (htop i hne).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hi.le n))
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem secT_symm (a l : ℕ) (β s : ℝ) : ((secT a l β s : L2 (linkHaar 2 (Fin a × Fin l × Fin l)) →L[ℝ] _) : L2 (linkHaar 2 (Fin a × Fin l × Fin l)) →ₗ[ℝ] _).IsSymmetric :=
  kerOp_symm _ ((flipT a l β).ker_symm (twK_symm β) s)

/-! ## The two fluxes -/

omit [NeZero t] [NeZero a] [NeZero l] in
/-- The flip changes the action of a step by at most `2` for each of the `l²` links of the wall. -/
theorem tAct_cF (U V : Links 2 (Fin a × Fin l × Fin l)) (W : Rungs 2 (Fin a × Fin l × Fin l)) : tAct (sliceSh a l l) U W (twistLinks cF V) ≤ tAct (sliceSh a l l) U W V + 2 * (l * l) := by
  have h1 : ∀ (x : Fin a × Fin l × Fin l) (i : Fin 3), plaq 2 (tPlaq (sliceSh a l l) U W (twistLinks cF V) x i) ≤ plaq 2 (tPlaq (sliceSh a l l) U W V x i) + if i = 0 then (if lastPt x.1 then 2 else 0) else 0 := fun x i => by
    by_cases h : i = 0 ∧ lastPt x.1
    · rw [if_pos h.1, if_pos h.2]
      linarith [RH.OneBox.plaq_le_two 2 (tPlaq (sliceSh a l l) U W (twistLinks cF V) x i), plaq_nonneg 2 (tPlaq (sliceSh a l l) U W V x i)]
    · have e : twistLinks cF V x i = V x i := by show cF x i * V x i = V x i; rw [cF, if_neg h, one_mul]
      have e2 : tPlaq (sliceSh a l l) U W (twistLinks cF V) x i = tPlaq (sliceSh a l l) U W V x i := by unfold tPlaq; rw [e]
      rw [e2]
      have : (0 : ℝ) ≤ if i = 0 then (if lastPt x.1 then 2 else 0) else 0 := by split_ifs <;> norm_num
      linarith
  have h2 : ∑ p : Fin a, (if lastPt p then (2 : ℝ) else 0) ≤ 2 := by
    cases a with
    | zero => rw [Finset.univ_eq_empty, Finset.sum_empty]; norm_num
    | succ a =>
      rw [Finset.sum_eq_single (Fin.last a)]
      · split_ifs <;> norm_num
      · intro p _ hp
        exact if_neg fun h => hp (Fin.ext (by unfold lastPt at h; rw [Fin.val_last]; omega))
      · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : ∑ x : Fin a × Fin l × Fin l, (if lastPt x.1 then (2 : ℝ) else 0) ≤ 2 * (l * l) := by
    refine (le_of_eq (Fintype.sum_prod_type' (f := fun (p : Fin a) (_ : Fin l × Fin l) => if lastPt p then (2 : ℝ) else 0))).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    rw [← Finset.mul_sum]
    have : (0 : ℝ) ≤ l * l := by positivity
    nlinarith
  have h4 : ∑ x : Fin a × Fin l × Fin l, ∑ i : Fin 3, (if i = 0 then (if lastPt x.1 then (2 : ℝ) else 0) else 0) = ∑ x : Fin a × Fin l × Fin l, (if lastPt x.1 then (2 : ℝ) else 0) :=
    Finset.sum_congr rfl fun x _ => by rw [Finset.sum_ite_eq' Finset.univ (0 : Fin 3) fun _ => if lastPt x.1 then (2 : ℝ) else 0, if_pos (Finset.mem_univ _)]
  have h5 := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset (Fin a × Fin l × Fin l))) => Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => h1 x i
  simp only [Finset.sum_add_distrib] at h5
  unfold tAct
  linarith

omit [NeZero t] [NeZero a] [NeZero l] in
/-- **The kernel keeps at least `e^{−2βl²}` of itself under the flip.** -/
theorem twK_flip {β : ℝ} (hβ : 0 ≤ β) (U V : Links 2 (Fin a × Fin l × Fin l)) : exp (-(2 * (β * (l * l)))) * twK a l β (U, V) ≤ twK a l β (U, (flipT a l β).κ V) := by
  show _ ≤ twK a l β (U, twistLinks cF V)
  have hs : exp (-(2 * (β * (l * l)))) * stepKernel (sliceSh a l l) β U V ≤ stepKernel (sliceSh a l l) β U (twistLinks cF V) := by
    have hc : ∀ V' : Links 2 (Fin a × Fin l × Fin l), Integrable (fun W => exp (-(β * tAct (sliceSh a l l) U W V'))) (rungHaar 2 (Fin a × Fin l × Fin l)) := fun V' =>
      ((continuous_stepIntegrand (sliceSh a l l) β).comp (Continuous.prodMk_right (U, V'))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    unfold stepKernel
    rw [← integral_const_mul]
    refine integral_mono ((hc V).const_mul _) (hc _) fun W => ?_
    show exp _ * exp _ ≤ exp _
    rw [← exp_add, exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left (tAct_cF U V W) hβ]
  unfold twK
  rw [aKernel_apply, aKernel_apply, sAct3_twist centre_cF]
  have h1 := exp_pos (-(β / 2 * sAct3 (sliceSh a l l) s3W U))
  have h2 := exp_pos (-(β / 2 * sAct3 (sliceSh a l l) s3W V))
  calc _ = exp (-(β / 2 * sAct3 (sliceSh a l l) s3W U)) * (exp (-(2 * (β * (l * l)))) * stepKernel (sliceSh a l l) β U V) * exp (-(β / 2 * sAct3 (sliceSh a l l) s3W V)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs h1.le) h2.le

omit [NeZero t] [NeZero a] [NeZero l] in
/-- One unit of flux against none, after `t` steps. -/
theorem flux_ratio {β : ℝ} (hβ : 0 ≤ β) {t : ℕ} (ht : 1 ≤ t) (a : ℕ) : Zs l β (-1) t a ≤ tanh (β * (l * l)) ^ t * Zs l β 1 t a := by
  have h := RH.DefectClimb.sec_contract (flipT a l β) (exp_pos (-(2 * (β * (l * l))))) (exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) (twK_flip hβ) ht
  rwa [RH.DefectClimb.tanh_ratio] at h

/-- Powers that are bounded by powers. -/
theorem le_of_pow_bound {x y C : ℝ} (hy : 0 < y) (h : ∀ n : ℕ, 2 ≤ n → x ^ n ≤ C * y ^ n) : x ≤ y := by
  by_contra hcon
  push Not at hcon
  have h1 : 1 < x / y := (one_lt_div hy).2 hcon
  obtain ⟨n, hn, hn2⟩ := (((tendsto_pow_atTop_atTop_of_one_lt h1).eventually (eventually_gt_atTop C)).and (eventually_ge_atTop 2)).exists
  have h2 := h n hn2
  rw [div_pow, lt_div_iff₀ (pow_pos hy n)] at hn
  linarith

/-! ## The theorem -/

/-- **The `SU(2)` gap at weak coupling on a fixed twisted torus.** One unit of 't Hooft flux through `(ℤ/l)²`: for `β ≥ β₀(l)` and every long side `a ≥ 2L₀(l)`, the transfer operator has in each electric flux sector the ratio
`e^{−(log 2)/L₀}`, whatever `a` and `β`, and on all states the ratio `max (e^{−(log 2)/L₀}) (tanh (β l²))`. -/
theorem twisted_torus_gap (l : ℕ) (hl : 1 ≤ l) : ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, β₀ ≤ β → ∀ a, 2 * L₀ ≤ a →
    HasRatio (secT a l β 1) (exp (-(log 2 / L₀))) ∧ HasRatio (secT a l β (-1)) (exp (-(log 2 / L₀))) ∧ HasRatio (twT a l β) (max (exp (-(log 2 / L₀))) (tanh (β * (l * l)))) := by
  have : NeZero l := ⟨by omega⟩
  obtain ⟨L₀, hL₀, β₀, hβ₀, h⟩ := box_passes (l := l)
  refine ⟨L₀, hL₀, β₀, hβ₀, fun β hβ a ha => ?_⟩
  have hb : 0 < β := hβ₀.trans_le hβ
  have hL₀' : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  set r := exp (-(log 2 / L₀)) with hr
  have hr0 : 0 < r := exp_pos _
  have hr1 : r ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (log_nonneg (by norm_num)) hL₀'.le))
  obtain ⟨ι, e, lam, i₀, h0, he, hsum, hi, htop⟩ := sector_top hL₀ hb.le (s := 1) (by norm_num) (h β hβ 1 (Or.inl rfl)).1 (h β hβ 1 (Or.inl rfl)).2 ha
  obtain ⟨ι', e', lam', i₀', h0', he', hsum', hi', htop'⟩ := sector_top hL₀ hb.le (s := -1) (by norm_num) (h β hβ (-1) (Or.inr rfl)).1 (h β hβ (-1) (Or.inr rfl)).2 ha
  refine ⟨hasRatio_of_eigenbasis e (secT_symm a l β 1) he h0 hi hr0.le htop, hasRatio_of_eigenbasis e' (secT_symm a l β (-1)) he' h0' hi' hr0.le htop', ?_⟩
  -- every eigenvalue with flux is below `θ` times the top one without
  set θ := tanh (β * (l * l)) with hθ
  have hl0 : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hθ0 : 0 < θ := by
    rw [hθ, tanh_eq_sinh_div_cosh]
    exact div_pos (sinh_pos_iff.2 (by positivity)) (cosh_pos _)
  have hle : ∀ i, lam i ≤ lam i₀ := fun i => by
    by_cases h1 : i = i₀
    · rw [h1]
    · exact (htop i h1).trans (mul_le_of_le_one_left hi.le hr1)
  have hodd : ∀ j, lam' j ≤ θ * lam i₀ := fun j => by
    refine le_of_pow_bound (C := Zs l β 1 2 a / lam i₀ ^ 2) (mul_pos hθ0 hi) fun n hn => ?_
    have a1 : lam' j ^ n ≤ Zs l β (-1) n a := le_hasSum (hsum' n hn) j fun k _ => pow_nonneg (h0' k) n
    have a2 := flux_ratio (l := l) hb.le (show 1 ≤ n by omega) a
    have a3 : Zs l β 1 n a ≤ Zs l β 1 2 a * lam i₀ ^ (n - 2) := by
      refine hasSum_le (fun i => ?_) (hsum n hn) ((hsum 2 le_rfl).mul_right (lam i₀ ^ (n - 2)))
      show lam i ^ n ≤ lam i ^ 2 * lam i₀ ^ (n - 2)
      calc lam i ^ n = lam i ^ 2 * lam i ^ (n - 2) := by rw [← pow_add]; congr 1; omega
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 i) (hle i) _) (sq_nonneg _)
    have a4 : lam i₀ ^ n = lam i₀ ^ 2 * lam i₀ ^ (n - 2) := by rw [← pow_add]; congr 1; omega
    calc lam' j ^ n ≤ θ ^ n * Zs l β 1 n a := a1.trans a2
      _ ≤ θ ^ n * (Zs l β 1 2 a * lam i₀ ^ (n - 2)) := mul_le_mul_of_nonneg_left a3 (pow_pos hθ0 n).le
      _ = Zs l β 1 2 a / lam i₀ ^ 2 * (θ * lam i₀) ^ n := by rw [mul_pow, a4]; field_simp
  obtain ⟨-, hoff⟩ : True ∧ ∀ f, inner ℝ (e i₀) f = 0 → ‖secT a l β 1 f‖ ≤ r * lam i₀ * ‖f‖ := by
    refine ⟨trivial, fun f hf => ?_⟩
    -- off the top state every coefficient is shrunk by `r`
    have hsymm := secT_symm a l β 1
    have hei : ∀ i (g : L2 (linkHaar 2 (Fin a × Fin l × Fin l))), inner ℝ (e i) (secT a l β 1 g) = lam i * inner ℝ (e i) g := fun i g => by
      have h1 : inner ℝ (secT a l β 1 (e i)) g = inner ℝ (e i) (secT a l β 1 g) := hsymm (e i) g
      rw [← h1, he, real_inner_smul_left]
    have hnorm : ∀ g : L2 (linkHaar 2 (Fin a × Fin l × Fin l)), HasSum (fun i => inner ℝ (e i) g ^ 2) (‖g‖ ^ 2) := fun g => by
      have h1 := e.hasSum_inner_mul_inner g g
      rw [real_inner_self_eq_norm_sq] at h1
      refine h1.congr_fun fun i => ?_
      rw [real_inner_comm (e i) g]; ring
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    refine hasSum_le (fun i => ?_) (hnorm _) ((hnorm f).mul_left _)
    rw [hei, mul_pow]
    by_cases h1 : i = i₀
    · rw [h1, hf]; simp
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (htop i h1) 2) (sq_nonneg _)
  exact twist_hasRatio (flipT a l β) hr0.le hi (e.orthonormal.1 i₀) (he i₀) hoff fun f => norm_le_of_eig e' (secT_symm a l β (-1)) he' h0' (by positivity) hodd f

/-- **At every weak coupling one gap serves every long side.** -/
theorem twisted_torus_uniform (l : ℕ) (hl : 1 ≤ l) : ∃ (L₀ : ℕ) (β₀ : ℝ), ∀ β, β₀ ≤ β → ∃ δ : ℝ, 0 < δ ∧ ∀ a, 2 * L₀ ≤ a → HasRatio (twT a l β) (exp (-δ)) := by
  obtain ⟨L₀, hL₀, β₀, hβ₀, h⟩ := twisted_torus_gap l hl
  refine ⟨L₀, β₀, fun β hβ => ?_⟩
  have hL₀' : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  set m := max (exp (-(log 2 / L₀))) (tanh (β * (l * l))) with hm
  have h0 : 0 < m := lt_max_of_lt_left (exp_pos _)
  have h1 : m < 1 := max_lt (exp_lt_one_iff.2 (neg_lt_zero.2 (div_pos (log_pos (by norm_num)) hL₀'))) (tanh_lt_one _)
  refine ⟨-log m, neg_pos.2 (log_neg h0 h1), fun a ha => ?_⟩
  rw [neg_neg, exp_log h0]
  exact (h β hβ a ha).2.2

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.twisted_torus_gap
#print axioms RH.TwistedTorus.twisted_torus_uniform
