import Vendor.Whole.Dec27.WallDrop.WallFlux

/-!
# One twist, and a drop at every doubling that light does not have

Tom, 2026-12-27: "Start the wall twist. Prove its drop at the fourth doubling; the full 4β count stays open".

`NextSpacing` has a current of its own at every spacing. Here is one for all of them: along one line of the wall that starts at `x`, the flux at the distances `2, 4, 8, …, 2ⁿ`, each with its colour carried through the middle of its block and not along the wall (`wallSlip`), all added.

* `cond_turn`: a turn of the frames that keeps what is seen passes through the mean.
* **`cross_zero`**: two currents that a turn of the frame at one site tells apart, one changing its sign and the other not, do not interfere in any drop.
* **`one_twist`**: so at every doubling `k < n` the drop of the sum is at least `M²/(9/2 + 6/β)`, `M` the mean of `½tr` over the big plaquette of side `2ᵏ⁺¹`.
* `light_loses_nothing`: where the loop round the block commutes with the flux, the current is zero; so it is for light, at every doubling.

**What it is not.** It is not the derivative of Wilson's action along a uniform turn of the wall; that current is in `WallFlux.lean`, and light shares its drops.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WallDrop

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit RH.SharedLink Filter Topology Finset
open RH.WeakCoupling (lineHol continuous_lineHol along along_shift)

section Lattice

variable {L : ℕ} [NeZero L] {β : ℝ} {ρ σ ω : Fin 4}

/-! ### A turn of the frames, and what is seen -/

lemma gauge_gauge (g h : LatticeSite L → SUN 2) (U : LatticeConfig 2 L) : gaugeTransform g (gaugeTransform h U) = gaugeTransform (fun y => g y * h y) U := by
  funext x μ; simp only [gaugeTransform]; group

/-- A turn of the frames, as an equivalence. -/
def gaugeE (g : LatticeSite L → SUN 2) : LatticeConfig 2 L ≃ᵐ LatticeConfig 2 L where
  toFun := gaugeTransform g
  invFun := gaugeTransform fun y => (g y)⁻¹
  left_inv U := by rw [gauge_gauge]; funext x μ; simp [gaugeTransform]
  right_inv U := by rw [gauge_gauge]; funext x μ; simp [gaugeTransform]
  measurable_toFun := (measurePreserving_gaugeTransform 2 L g).measurable
  measurable_invFun := (measurePreserving_gaugeTransform 2 L _).measurable

lemma gauge_mp (g : LatticeSite L → SUN 2) : MeasurePreserving (gaugeTransform g : LatticeConfig 2 L → LatticeConfig 2 L) (wilsonLaw L β) (wilsonLaw L β) :=
  tilted_preserving (measurePreserving_gaugeTransform 2 L g) (wilsonAction_continuous 2 L β).neg.measurable fun U => by simp only [wilsonAction_gaugeTransform]

/-- The coarse lattice stays itself under a turn of the frames. -/
lemma grid_gauge (r : ℕ) (g : LatticeSite L → SUN 2) : Measurable[grid L r, grid L r] (gaugeTransform g : LatticeConfig 2 L → LatticeConfig 2 L) := by
  have hφ : Measurable fun (V : {y : LatticeSite L // Coarse r y} × Fin 4 → SUN 2) (l : {y : LatticeSite L // Coarse r y} × Fin 4) => g l.1.1 * V l * (g (along l.1.1 l.2 r))⁻¹ :=
    measurable_pi_lambda _ fun l => ((continuous_const.mul continuous_id).mul continuous_const).measurable.comp (measurable_pi_apply l)
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨_, hφ ht, ?_⟩
  ext U
  simp only [Set.mem_preimage, lineHol_gauge]

/-- **A turn of the frames passes through the mean of what is seen.** -/
theorem cond_turn (r : ℕ) (g : LatticeSite L → SUN 2) {G : LatticeConfig 2 L → ℝ} (hG : Integrable G (wilsonLaw L β)) :
    (wilsonLaw L β)[fun U => G (gaugeTransform g U) | grid L r] =ᵐ[wilsonLaw L β] fun U => ((wilsonLaw L β)[G | grid L r]) (gaugeTransform g U) := by
  have := wilsonLaw_prob (L := L) β
  have hT := gauge_mp (β := β) g
  have hGT : Integrable (fun U => G (gaugeTransform g U)) (wilsonLaw L β) := hT.integrable_comp_of_integrable hG
  have hcT : Integrable (fun U => ((wilsonLaw L β)[G | grid L r]) (gaugeTransform g U)) (wilsonLaw L β) := hT.integrable_comp_of_integrable integrable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq (grid_le r) hGT (fun _ _ _ => hcT.integrableOn) (fun s hs _ => ?_)
    (stronglyMeasurable_condExp.comp_measurable (grid_gauge r g)).aestronglyMeasurable).symm
  set s' : Set (LatticeConfig 2 L) := (gaugeTransform fun y => (g y)⁻¹) ⁻¹' s with hs'
  have m' : MeasurableSet[grid L r] s' := grid_gauge r _ hs
  have e : s = gaugeTransform g ⁻¹' s' := by
    ext U; simp only [hs', Set.mem_preimage]
    rw [show gaugeTransform (fun y => (g y)⁻¹) (gaugeTransform g U) = U from (gaugeE g).left_inv U]
  rw [e, hT.setIntegral_preimage_emb (gaugeE g).measurableEmbedding, hT.setIntegral_preimage_emb (gaugeE g).measurableEmbedding, setIntegral_condExp (grid_le r) hG m']

/-- What a doubling removes from a current. -/
def gone (L : ℕ) [NeZero L] (β : ℝ) (k : ℕ) (G : LatticeConfig 2 L → ℝ) (U : LatticeConfig 2 L) : ℝ := ((wilsonLaw L β)[G | grid L (2 ^ k)]) U - ((wilsonLaw L β)[G | grid L (2 ^ (k + 1))]) U

lemma memLp_gone {k : ℕ} {G : LatticeConfig 2 L → ℝ} (hG : Continuous G) : MemLp (gone L β k G) 2 (wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  exact ((memLp_cfg hG).condExp one_le_two).sub ((memLp_cfg hG).condExp one_le_two)

lemma drop_gone {k : ℕ} (hk : 2 ^ k ∣ L) {G : LatticeConfig 2 L → ℝ} (hG : Continuous G) : drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) G k = ∫ U, gone L β k G U ^ 2 ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  have h : grid L (2 ^ (k + 1)) ≤ grid L (2 ^ k) := by rw [pow_succ, mul_comm]; exact grid_double hk
  exact integral_condVar_condExp h (grid_le _)

/-- **Currents that a turn of one frame tells apart do not interfere.** -/
theorem cross_zero {k : ℕ} (g : LatticeSite L → SUN 2) {X R : LatticeConfig 2 L → ℝ} (cX : Continuous X) (cR : Continuous R) (hX : ∀ U, X (gaugeTransform g U) = -X U) (hR : ∀ U, R (gaugeTransform g U) = R U) :
    ∫ U, gone L β k X U * gone L β k R U ∂(wilsonLaw L β) = 0 := by
  have := wilsonLaw_prob (L := L) β
  have t : ∀ {G : LatticeConfig 2 L → ℝ}, Continuous G → (gone L β k fun U => G (gaugeTransform g U)) =ᵐ[wilsonLaw L β] fun U => gone L β k G (gaugeTransform g U) := fun {G} cG => by
    filter_upwards [cond_turn (β := β) (2 ^ k) g (ic cG), cond_turn (β := β) (2 ^ (k + 1)) g (ic cG)] with U h1 h2
    simp only [gone, h1, h2]
  have eX : (gone L β k fun U => X (gaugeTransform g U)) =ᵐ[wilsonLaw L β] fun U => -gone L β k X U := by
    have e : (fun U => X (gaugeTransform g U)) = -X := funext hX
    rw [e]
    filter_upwards [condExp_neg (μ := wilsonLaw L β) X (grid L (2 ^ k)), condExp_neg (μ := wilsonLaw L β) X (grid L (2 ^ (k + 1)))] with U h1 h2
    simp only [gone, h1, h2, Pi.neg_apply]; ring
  have eR : (gone L β k fun U => R (gaugeTransform g U)) = gone L β k R := by rw [show (fun U => R (gaugeTransform g U)) = R from funext hR]
  have h1 : ∫ U, gone L β k X U * gone L β k R U ∂(wilsonLaw L β) = ∫ U, gone L β k X (gaugeTransform g U) * gone L β k R (gaugeTransform g U) ∂(wilsonLaw L β) :=
    ((gauge_mp (β := β) g).integral_comp (gaugeE g).measurableEmbedding fun U => gone L β k X U * gone L β k R U).symm
  have h2 : ∫ U, gone L β k X (gaugeTransform g U) * gone L β k R (gaugeTransform g U) ∂(wilsonLaw L β) = ∫ U, -(gone L β k X U * gone L β k R U) ∂(wilsonLaw L β) := by
    refine integral_congr_ae ?_
    filter_upwards [t cX, eX, t cR] with U a1 a2 a3
    rw [← a1, a2, ← a3, eR]; ring
  rw [h2, integral_neg] at h1
  linarith

/-- A drop is at least that of the part that the turn changes. -/
theorem drop_ge_part {k : ℕ} (hk : 2 ^ k ∣ L) (g : LatticeSite L → SUN 2) {X R : LatticeConfig 2 L → ℝ} (cX : Continuous X) (cR : Continuous R) (hX : ∀ U, X (gaugeTransform g U) = -X U) (hR : ∀ U, R (gaugeTransform g U) = R U) :
    drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) X k ≤ drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) (fun U => X U + R U) k := by
  have := wilsonLaw_prob (L := L) β
  have cXR : Continuous fun U => X U + R U := cX.add cR
  rw [drop_gone hk cX, drop_gone hk cXR]
  have e : gone L β k (fun U => X U + R U) =ᵐ[wilsonLaw L β] fun U => gone L β k X U + gone L β k R U := by
    filter_upwards [condExp_add (ic cX) (ic cR) (grid L (2 ^ k)) (μ := wilsonLaw L β), condExp_add (ic cX) (ic cR) (grid L (2 ^ (k + 1))) (μ := wilsonLaw L β)] with U h1 h2
    have h1' : ((wilsonLaw L β)[fun U => X U + R U | grid L (2 ^ k)]) U = _ := h1
    have h2' : ((wilsonLaw L β)[fun U => X U + R U | grid L (2 ^ (k + 1))]) U = _ := h2
    simp only [gone, h1', h2', Pi.add_apply]; ring
  have mX := memLp_gone (β := β) (k := k) cX
  have mR := memLp_gone (β := β) (k := k) cR
  have i1 : Integrable (fun U => gone L β k X U ^ 2) (wilsonLaw L β) := mX.integrable_sq
  have i2 : Integrable (fun U => gone L β k R U ^ 2) (wilsonLaw L β) := mR.integrable_sq
  have i3 : Integrable (fun U => 2 * (gone L β k X U * gone L β k R U)) (wilsonLaw L β) := (mX.integrable_mul mR).const_mul 2
  have i12 : Integrable (fun U => gone L β k X U ^ 2 + gone L β k R U ^ 2) (wilsonLaw L β) := i1.add i2
  have h : ∫ U, gone L β k (fun U => X U + R U) U ^ 2 ∂(wilsonLaw L β) = ∫ U, (gone L β k X U ^ 2 + gone L β k R U ^ 2 + 2 * (gone L β k X U * gone L β k R U)) ∂(wilsonLaw L β) := by
    refine integral_congr_ae ?_
    filter_upwards [e] with U hU
    rw [hU]; ring
  rw [h, integral_add i12 i3, integral_add i1 i2, integral_const_mul, cross_zero g cX cR hX hR]
  have : 0 ≤ ∫ U, gone L β k R U ^ 2 ∂(wilsonLaw L β) := integral_nonneg fun U => sq_nonneg _
  linarith

/-! ### The slips along one line of the wall -/

lemma way_gauge (g : LatticeSite L → SUN 2) (x : LatticeSite L) (R r : ℕ) (U : LatticeConfig 2 L) : way x ρ σ R r (gaugeTransform g U) = g (along x ρ R) * way x ρ σ R r U * (g (along x ρ R))⁻¹ := by
  simp only [way, lineHol_gauge, along_comm x ρ σ R r]; group

lemma slip_gauge {k : ℕ} (hk : 2 ^ (k + 1) ≤ L) (a : Fin 3) (g : LatticeSite L → SUN 2) (x : LatticeSite L) (U : LatticeConfig 2 L) :
    wallSlip a x ρ σ ω k (gaugeTransform g U) = cv a (g (along x ρ (2 ^ (k + 1))) * bigB x ρ ω (2 ^ (k + 1)) U * (g (along x ρ (2 ^ (k + 1))))⁻¹) -
      cv a (g (along x ρ (2 ^ (k + 1))) * (way x ρ σ (2 ^ (k + 1)) (2 ^ k) U * bigB x ρ ω (2 ^ (k + 1)) U * (way x ρ σ (2 ^ (k + 1)) (2 ^ k) U)⁻¹) * (g (along x ρ (2 ^ (k + 1))))⁻¹) := by
  rw [wallSlip, slip, way_gauge, bigB_gauge hk]
  congr 2; group

lemma slip_spot_self {k : ℕ} (hk : 2 ^ (k + 1) ≤ L) (a : Fin 3) (x : LatticeSite L) (U : LatticeConfig 2 L) :
    wallSlip a x ρ σ ω k (gaugeTransform (spot (fl a) (along x ρ (2 ^ (k + 1)))) U) = -wallSlip a x ρ σ ω k U := by
  rw [slip_gauge hk, show spot (fl a) (along x ρ (2 ^ (k + 1))) (along x ρ (2 ^ (k + 1))) = fl a from if_pos rfl, fl_cv, fl_cv, wallSlip, slip]; ring

lemma slip_spot_ne {k : ℕ} (hk : 2 ^ (k + 1) ≤ L) (a : Fin 3) (g : SUN 2) {x z : LatticeSite L} (h : along x ρ (2 ^ (k + 1)) ≠ z) (U : LatticeConfig 2 L) :
    wallSlip a x ρ σ ω k (gaugeTransform (spot g z) U) = wallSlip a x ρ σ ω k U := by
  rw [slip_gauge hk, show spot g z (along x ρ (2 ^ (k + 1))) = 1 from if_neg h, wallSlip, slip]
  simp only [one_mul, inv_one, mul_one]

/-- **One twist for all the doublings below `n`**: the slips along the line of the wall that starts at `x`, at the distances `2, 4, …, 2ⁿ`. -/
def lineSlip (β : ℝ) (a : Fin 3) (x : LatticeSite L) (ρ σ ω : Fin 4) (n : ℕ) (U : LatticeConfig 2 L) : ℝ := ∑ j ∈ range n, β * wallSlip a x ρ σ ω j U

/-- **One twist, a drop at every doubling**: at each `k < n` at least `M²/(9/2 + 6/β)`, `M` the mean of `½tr` over the big plaquette of side `2ᵏ⁺¹`. For every coupling and every `L`. -/
theorem one_twist (hβ : 0 < β) {n : ℕ} (hL : 2 ^ n ∣ L) (hlt : 2 ^ n < L) (hσ : σ ≠ ρ) (hω : ω ≠ ρ) {x : LatticeSite L} (hx : Coarse (2 ^ n) x) (a : Fin 3) {k : ℕ} (hk : k < n) :
    bigMean L β (2 ^ (k + 1)) ^ 2 / (9 / 2 + 6 / β) ≤ drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) (lineSlip β a x ρ σ ω n) k := by
  have le : ∀ j ∈ range n, 2 ^ (j + 1) < L := fun j hj => lt_of_le_of_lt (Nat.pow_le_pow_right two_pos (mem_range.1 hj)) hlt
  have hkn := mem_range.2 hk
  have hd : 2 ^ (k + 1) ∣ 2 ^ n := pow_dvd_pow 2 hk
  have h1 := slip_drop (β := β) hβ (hd.trans hL) (le k hkn) hσ hω (fun i => hd.trans (hx i)) a
  rw [mean_bigB (le k hkn).le x hω] at h1
  refine h1.trans ?_
  have e : lineSlip β a x ρ σ ω n = fun U => β * wallSlip a x ρ σ ω k U + ∑ j ∈ (range n).erase k, β * wallSlip a x ρ σ ω j U := by
    funext U; exact (Finset.add_sum_erase _ _ hkn).symm
  rw [e]
  refine drop_ge_part ((pow_dvd_pow 2 hk.le).trans hL) (spot (fl a) (along x ρ (2 ^ (k + 1)))) (continuous_const.mul (continuous_wallSlip a x k))
    (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_wallSlip a x j)) (fun U => by rw [slip_spot_self (le k hkn).le]; ring) fun U => ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hne, hjn⟩ := Finset.mem_erase.1 hj
  rw [slip_spot_ne (le j hjn).le]
  intro hc
  have h2 := congrFun hc ρ
  rw [along_self, along_self, add_right_inj] at h2
  have h3 := cast_inj' (le j hjn) (le k hkn) h2
  exact hne (by have := Nat.pow_right_injective le_rfl h3; omega)

/-- **Light loses nothing**: where every loop round the block commutes with the flux the twist has no current, so no drop. -/
theorem light_loses_nothing {n : ℕ} (a : Fin 3) (x : LatticeSite L) (U : LatticeConfig 2 L)
    (h : ∀ j < n, way x ρ σ (2 ^ (j + 1)) (2 ^ j) U * bigB x ρ ω (2 ^ (j + 1)) U = bigB x ρ ω (2 ^ (j + 1)) U * way x ρ σ (2 ^ (j + 1)) (2 ^ j) U) : lineSlip β a x ρ σ ω n U = 0 :=
  Finset.sum_eq_zero fun j hj => by rw [wallSlip, slip_commute a (h j (mem_range.1 hj)), mul_zero]

end Lattice

end RH.WallDrop

end
