import Vendor.Whole.Jan01.ShrinkingPair.StaticLight
import Vendor.Whole.Jan01.ShrinkingPair.TwoHoles

/-!
# Charged black holes at rest: charge is a boost of the field, and the force is the pull less the push

Tom, 2027-01-01: "Add charge next". Take a field at rest without charge, `ψ` and `γ` of `Weyl.lean`, and two numbers `C`, `K` with `C² − K² = 1`, a boost: `C = cosh α`, `K = sinh α`. Put `H = cosh ψ − C sinh ψ`.

* **`charged_empty`**: then `1/H²` for the clock, the same `γ`, and the potential `K sinh ψ / H` for a charge, solve Einstein's and Maxwell's equations together, exactly.
* **`charged_holes`**: so any number of charged black holes at rest on a line is an exact solution, all with the same charge for each unit of mass. A hole that was `σ` without charge has now the mass `m = C σ` and the charge `q = K σ`: `m² − q² = σ²`.
* **`one_charged`**: for one hole the clock runs as `1 − 2m/r + q²/r²` and the potential is Coulomb's `−q/r`: Reissner and Nordström's hole.
* **`charged_angle`**: the angle round the axis is the one of `TwoHoles.lean` for the `σ`'s: the boost does not touch it.
* **`charged_force`**: in the masses and the charges the force between two of them is **`(m₀m₁ − q₀q₁)/(d² − (σ₀ + σ₁)²)`**, the pull less the push. `less_with_charge`: it is less than without charge, and **`force_vanishes`**: at fixed masses it goes to zero as the charges go to the masses. There `Balanced.lean` takes over, and nothing is needed between them.

**What it teaches.** Mass and charge turn into each other as time and space do. What a boost keeps, `m² − q²` for one hole and `m₀m₁ − q₀q₁` for two, is what sets the horizon and the force.

**Triviality check.** Weyl, 1917; the boost is Harrison's, and the force for equal ratios is known. The proof: the slopes of `log H` and of the potential are those of `ψ` times two numbers whose squares differ by one (`boost_square`).

**Put in, and not here.** That the angle is a force, as in `TwoHoles.lean`. Two holes with different charge for each unit of mass (Alekseev and Belinski, 2007): their balance needs no equal ratio, and is not of this form.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.ChargedHoles

open Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.ShrinkingPair.Weyl RH.ShrinkingPair.Rods RH.ShrinkingPair.TwoHoles RH.ShrinkingPair.StaticLight
open scoped Real

local notation "pd" => coordPartial

/-! ## 1. The boost, in one variable -/

/-- `cosh x − C sinh x`. -/
def hub (C x : ℝ) : ℝ := Real.cosh x - C * Real.sinh x

/-- The rate of `−log hub`. -/
def gain (C x : ℝ) : ℝ := (C * Real.cosh x - Real.sinh x) / hub C x

theorem hub_deriv (C x : ℝ) : HasDerivAt (hub C) (Real.sinh x - C * Real.cosh x) x := (Real.hasDerivAt_cosh x).sub ((Real.hasDerivAt_sinh x).const_mul C)

/-- **The square that the boost keeps.** -/
theorem boost_square {C K x : ℝ} (hCK : C ^ 2 - K ^ 2 = 1) (h : hub C x ≠ 0) : gain C x ^ 2 - 1 = (K / hub C x) ^ 2 := by
  have h1 := Real.cosh_sq x
  rw [gain, div_pow, div_pow, sub_eq_iff_eq_add, div_eq_iff (pow_ne_zero 2 h), add_mul, one_mul, div_mul_cancel₀ _ (pow_ne_zero 2 h)]
  unfold hub
  linear_combination (C ^ 2 - 1) * h1 + hCK

theorem log_hub_deriv {C x : ℝ} (h : hub C x ≠ 0) : HasDerivAt (fun x => -Real.log (hub C x)) (gain C x) x := by
  refine ((hub_deriv C x).log h).neg.congr_deriv ?_
  rw [gain]; ring

theorem gain_deriv {C x : ℝ} (h : hub C x ≠ 0) : HasDerivAt (gain C) (gain C x ^ 2 - 1) x := by
  have h1 : HasDerivAt (fun x => C * Real.cosh x - Real.sinh x) (C * Real.sinh x - Real.cosh x) x := ((Real.hasDerivAt_cosh x).const_mul C).sub (Real.hasDerivAt_sinh x)
  refine (h1.div (hub_deriv C x) h).congr_deriv ?_
  rw [gain]
  field_simp
  unfold hub
  ring

theorem volt_deriv {C K x : ℝ} (h : hub C x ≠ 0) : HasDerivAt (fun x => K * Real.sinh x / hub C x) (K / hub C x ^ 2) x := by
  refine (((Real.hasDerivAt_sinh x).const_mul K).div (hub_deriv C x) h).congr_deriv ?_
  have h1 := Real.cosh_sq x
  congr 1
  unfold hub
  linear_combination K * h1

/-! ## 2. Every field at rest, boosted -/

section boost
variable {ψ γ : ℝ × ℝ → ℝ} {w : ℝ × ℝ} (C K : ℝ)

/-- Half the logarithm of the clock's rate, after the boost. -/
def dress (ψ : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : ℝ := -Real.log (hub C (ψ w))

/-- The potential of the charges. -/
def volt (ψ : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : ℝ := K * Real.sinh (ψ w) / hub C (ψ w)

variable {C K}

theorem smooth_hub (hψ : ContDiffAt ℝ 2 ψ w) : ContDiffAt ℝ 2 (fun w => hub C (ψ w)) w := (Real.contDiff_cosh.contDiffAt.comp w hψ).sub (contDiffAt_const.mul (Real.contDiff_sinh.contDiffAt.comp w hψ))

theorem smooth_dress (hψ : ContDiffAt ℝ 2 ψ w) (hH : 0 < hub C (ψ w)) : ContDiffAt ℝ 2 (dress C ψ) w := ((smooth_hub hψ).log hH.ne').neg

theorem dress_slope (hψ : DifferentiableAt ℝ ψ w) (hH : 0 < hub C (ψ w)) (d : ℝ × ℝ) : fderiv ℝ (dress C ψ) w d = gain C (ψ w) * fderiv ℝ ψ w d := by
  have h1 : HasFDerivAt (dress C ψ) (gain C (ψ w) • fderiv ℝ ψ w) w := (log_hub_deriv hH.ne').comp_hasFDerivAt w hψ.hasFDerivAt
  rw [h1.fderiv]; rfl

theorem volt_slope (hψ : DifferentiableAt ℝ ψ w) (hH : 0 < hub C (ψ w)) (d : ℝ × ℝ) : fderiv ℝ (volt C K ψ) w d = K / hub C (ψ w) ^ 2 * fderiv ℝ ψ w d := by
  have h1 : HasFDerivAt (volt C K ψ) ((K / hub C (ψ w) ^ 2) • fderiv ℝ ψ w) w := (volt_deriv (K := K) hH.ne').comp_hasFDerivAt w hψ.hasFDerivAt
  rw [h1.fderiv]; rfl

theorem dress_two (hψ : ContDiffAt ℝ 2 ψ w) (hH : 0 < hub C (ψ w)) (d : ℝ × ℝ) :
    fderiv ℝ (fun w => fderiv ℝ (dress C ψ) w d) w d = (gain C (ψ w) ^ 2 - 1) * fderiv ℝ ψ w d ^ 2 + gain C (ψ w) * fderiv ℝ (fun w => fderiv ℝ ψ w d) w d := by
  have e : (fun w => fderiv ℝ (dress C ψ) w d) =ᶠ[𝓝 w] fun w => gain C (ψ w) * fderiv ℝ ψ w d := by
    filter_upwards [near_diff hψ, (smooth_hub hψ).continuousAt.eventually (lt_mem_nhds hH)] with y h1 h2 using dress_slope h1 h2 d
  have h1 : HasFDerivAt (fun w => gain C (ψ w)) ((gain C (ψ w) ^ 2 - 1) • fderiv ℝ ψ w) w := (gain_deriv hH.ne').comp_hasFDerivAt w (hψ.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fun w => gain C (ψ w) * fderiv ℝ ψ w d) _ w := h1.mul (diff_dir hψ d).hasFDerivAt
  rw [e.fderiv_eq, h2.fderiv]
  simp; ring

/-- Laplace's operator on the boosted field. -/
theorem lap_dress (hψ : ContDiffAt ℝ 2 ψ w) (hH : 0 < hub C (ψ w)) (hl : lap ψ w = 0) : lap (dress C ψ) w = (gain C (ψ w) ^ 2 - 1) * (pr ψ w ^ 2 + pz ψ w ^ 2) := by
  have h1 : pr (pr (dress C ψ)) w = (gain C (ψ w) ^ 2 - 1) * pr ψ w ^ 2 + gain C (ψ w) * pr (pr ψ) w := dress_two hψ hH (1, 0)
  have h2 : pz (pz (dress C ψ)) w = (gain C (ψ w) ^ 2 - 1) * pz ψ w ^ 2 + gain C (ψ w) * pz (pz ψ) w := dress_two hψ hH (0, 1)
  have h3 : pr (dress C ψ) w = gain C (ψ w) * pr ψ w := dress_slope (hψ.differentiableAt (by norm_num)) hH (1, 0)
  unfold lap at hl ⊢
  rw [h1, h2, h3]
  linear_combination gain C (ψ w) * hl

theorem static_mer (F : ℝ × ℝ → ℝ) : Static fun q => F (mer q) := fun q t => by
  have h0 := mer_0
  simp only [map_add, map_smul, h0, smul_zero, add_zero]

/-- **Every exact field at rest without charge gives, by a boost, one with charge.** -/
theorem charged_empty {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hr : ∀ w ∈ U, 0 < w.1) (hψ : ∀ w ∈ U, ContDiffAt ℝ 2 ψ w) (hγ : ∀ w ∈ U, ContDiffAt ℝ 2 γ w) (hv : IsVacuum (weyl ψ γ) (mer ⁻¹' U)) (hCK : C ^ 2 - K ^ 2 = 1)
    (hH : ∀ w ∈ U, 0 < hub C (ψ w)) : IsElectric (weyl (dress C ψ) γ) (fun q => volt C K ψ (mer q)) (mer ⁻¹' U) := by
  have W := (weyl_vacuum_iff hU hr hψ hγ).1 hv
  rw [weyl, electric_iff (fun i => static_mer _) (static_mer _)]
  intro p hp
  have hw : mer p ∈ U := hp
  have hr0 := hr _ hw
  have hρ := hr0.ne'
  have ψ2 := hψ _ hw
  have γ2 := hγ _ hw
  have hH0 := hH _ hw
  have hHn := hH0.ne'
  have χ2 := smooth_dress ψ2 hH0
  obtain ⟨hl, h1, h2⟩ := W _ hw
  have hs := second_of_gamma hU ψ2 hw hr0 (fun w hw => (W w hw).2.1) (fun w hw => (W w hw).2.2) (mixed ψ2) hl
  have T := table hr0 χ2 γ2
  have hf := smooth_lift hr0 χ2 γ2
  have bs := boost_square hCK hHn
  have L := lap_dress ψ2 hH0 hl
  have dψ := ψ2.differentiableAt (by norm_num)
  have a1 : pr (dress C ψ) (mer p) = gain C (ψ (mer p)) * pr ψ (mer p) := dress_slope dψ hH0 (1, 0)
  have b1 : pz (dress C ψ) (mer p) = gain C (ψ (mer p)) * pz ψ (mer p) := dress_slope dψ hH0 (0, 1)
  have vd : DifferentiableAt ℝ (volt C K ψ) (mer p) := ((volt_deriv (K := K) hHn).comp_hasFDerivAt (mer p) dψ.hasFDerivAt).differentiableAt
  have v0 : pd 0 (fun q => volt C K ψ (mer q)) p = 0 := (static_mer _).pd_zero p
  have v1 : pd 1 (fun q => volt C K ψ (mer q)) p = K / hub C (ψ (mer p)) ^ 2 * pr ψ (mer p) := by rw [pd_mer vd, mer_1]; exact volt_slope dψ hH0 (1, 0)
  have v2 : pd 2 (fun q => volt C K ψ (mer q)) p = K / hub C (ψ (mer p)) ^ 2 * pz ψ (mer p) := by rw [pd_mer vd, mer_2]; exact volt_slope dψ hH0 (0, 1)
  have v3 : pd 3 (fun q => volt C K ψ (mer q)) p = 0 := by rw [pd_mer vd, mer_3, map_zero]
  set f : Fin 4 → Coord 4 → ℝ := fun i q => shape (dress C ψ) γ i (mer q) with hfdef
  set a := pr ψ (mer p)
  set b := pz ψ (mer p)
  set g := gain C (ψ (mer p))
  set H := hub C (ψ (mer p))
  have E0 : Real.exp (2 * f 0 p) = (H ^ 2)⁻¹ := by
    show Real.exp (2 * -Real.log H) = _
    rw [show 2 * -Real.log H = -(Real.log (H ^ 2)) by rw [Real.log_pow]; push_cast; ring, Real.exp_neg, Real.exp_log (pow_pos hH0 2)]
  have u0 : up f p 0 = -H ^ 2 := by rw [up, Real.exp_neg, E0, inv_inv]; simp [sgn]
  have e1 : Real.exp (2 * f 1 p) ≠ 0 := Real.exp_ne_zero _
  have u1 : up f p 1 = (Real.exp (2 * f 1 p))⁻¹ := by rw [up, Real.exp_neg]; simp [sgn]
  have u2 : up f p 2 = (Real.exp (2 * f 1 p))⁻¹ := by rw [up, Real.exp_neg]; simp [sgn]; rfl
  have st : steep f (fun q => volt C K ψ (mer q)) p = (Real.exp (2 * f 1 p))⁻¹ * ((K / H ^ 2) ^ 2 * (a ^ 2 + b ^ 2)) := by
    simp only [steep, Fin.sum_univ_four, v0, v1, v2, v3, u1, u2]; ring
  have hL : pr (pr (dress C ψ)) (mer p) + pr (dress C ψ) (mer p) / (mer p).1 + pz (pz (dress C ψ)) (mer p) = (K / H) ^ 2 * (a ^ 2 + b ^ 2) := by rw [← bs]; exact L
  have q1 : pr γ (mer p) / (mer p).1 = a ^ 2 - b ^ 2 := by rw [h1]; field_simp
  have q2 : pz γ (mer p) / (mer p).1 = 2 * (a * b) := by rw [h2]; field_simp
  have gg : g ^ 2 = 1 + (K / H) ^ 2 := by linarith
  constructor
  · have c00 : ricci (diagExp sgn f) 0 0 p = 2 * load f (fun q => volt C K ψ (mer q)) p 0 0 := by
      rw [comp_tt T hf rfl, hL, load, st, u0, v0, diagExp_apply, if_pos rfl, Real.exp_sub, E0]
      simp [sgn]
      field_simp
      ring
    have c33 : ricci (diagExp sgn f) 3 3 p = 2 * load f (fun q => volt C K ψ (mer q)) p 3 3 := by
      rw [comp_ff T hf rfl, hL, load, st, u0, v3, diagExp_apply, if_pos rfl, Real.exp_sub]
      simp [sgn]
      field_simp
    have c11 : ricci (diagExp sgn f) 1 1 p = 2 * load f (fun q => volt C K ψ (mer q)) p 1 1 := by
      rw [comp_rr T hf rfl, hL, hs, q1, a1, load, st, u0, v1, diagExp_apply, if_pos rfl, mul_pow, gg]
      simp [sgn]
      field_simp
      ring
    have c22 : ricci (diagExp sgn f) 2 2 p = 2 * load f (fun q => volt C K ψ (mer q)) p 2 2 := by
      have e2 : Real.exp (2 * f 2 p) = Real.exp (2 * f 1 p) := rfl
      rw [comp_zz T hf rfl, hL, hs, q1, b1, load, st, u0, v2, diagExp_apply, if_pos rfl, mul_pow, gg, e2]
      simp [sgn]
      field_simp
      ring
    have mixed12 : pz γ (mer p) / (mer p).1 - 2 * (pr (dress C ψ) (mer p) * pz (dress C ψ) (mer p)) = -(2 * (K / H) ^ 2 * (a * b)) := by
      rw [q2, a1, b1]; linear_combination (-(2 * (a * b))) * gg
    have c12 : ricci (diagExp sgn f) 1 2 p = 2 * load f (fun q => volt C K ψ (mer q)) p 1 2 := by
      rw [(comp_rz T hf).1, mixed12, load, st, u0, v1, v2, diagExp_apply, if_neg (by decide)]
      simp
      field_simp
    have c21 : ricci (diagExp sgn f) 2 1 p = 2 * load f (fun q => volt C K ψ (mer q)) p 2 1 := by
      rw [(comp_rz T hf).2, mixed12, load, st, u0, v1, v2, diagExp_apply, if_neg (by decide)]
      simp
      field_simp
    have off : ∀ k j : Fin 4, k ≠ j → (k = 0 ∨ k = 3 ∨ j = 0 ∨ j = 3) → ricci (diagExp sgn f) k j p = 2 * load f (fun q => volt C K ψ (mer q)) p k j := fun k j hkj h => by
      rw [comp_else T hf hkj h, load, diagExp_apply, if_neg hkj, if_neg (fun h' => hkj (h'.1.trans h'.2.symm))]
      have hz : pd k (fun q => volt C K ψ (mer q)) p * pd j (fun q => volt C K ψ (mer q)) p = 0 := by rcases h with rfl | rfl | rfl | rfl <;> simp [v0, v3]
      linear_combination (-(2 * up f p 0)) * hz
    intro k j
    by_cases hkj : k = j
    · subst hkj; fin_cases k
      · exact c00
      · exact c11
      · exact c22
      · exact c33
    · by_cases h : k = 0 ∨ k = 3 ∨ j = 0 ∨ j = 3
      · exact off k j hkj h
      · push Not at h
        have : (k = 1 ∧ j = 2) ∨ (k = 2 ∧ j = 1) := by
          obtain ⟨n1, n2, n3, n4⟩ := h
          fin_cases k <;> fin_cases j <;> simp_all
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact c12
        · exact c21
  · have hsum : ∀ q, mer q ∈ U → ∀ l : Fin 3, flow f (fun q => volt C K ψ (mer q)) l q = Real.exp (∑ m, f m q - 2 * f l.succ q - 2 * f 0 q) * pd l.succ (fun q => volt C K ψ (mer q)) q := fun q _ l => rfl
    have rate : ∀ q, mer q ∈ U → Real.exp (∑ m, f m q - 2 * f 1 q - 2 * f 0 q) = (mer q).1 * hub C (ψ (mer q)) ^ 2 := fun q hq => by
      have h3 : ∑ m, f m q - 2 * f 1 q - 2 * f 0 q = Real.log (mer q).1 + Real.log (hub C (ψ (mer q)) ^ 2) := by
        rw [Real.log_pow, Fin.sum_univ_four]
        show dress C ψ (mer q) + (γ (mer q) - dress C ψ (mer q)) + (γ (mer q) - dress C ψ (mer q)) + (lg (mer q) - dress C ψ (mer q)) - 2 * (γ (mer q) - dress C ψ (mer q)) - 2 * dress C ψ (mer q) = _
        rw [dress, lg]; push_cast; ring
      rw [h3, Real.exp_add, Real.exp_log (hr _ hq), Real.exp_log (pow_pos (hH _ hq) 2)]
    have slope1 : ∀ q, mer q ∈ U → ∀ i, pd i (fun q => volt C K ψ (mer q)) q = K / hub C (ψ (mer q)) ^ 2 * fderiv ℝ ψ (mer q) (mer (Pi.single i 1)) := fun q hq i => by
      have d1 := (hψ _ hq).differentiableAt (by norm_num)
      have d2 : DifferentiableAt ℝ (volt C K ψ) (mer q) := ((volt_deriv (K := K) (hH _ hq).ne').comp_hasFDerivAt (mer q) d1.hasFDerivAt).differentiableAt
      rw [pd_mer d2]; exact volt_slope d1 (hH _ hq) _
    have hV : IsOpen (mer ⁻¹' U) := hU.preimage mer.continuous
    have f0 : ∀ q ∈ mer ⁻¹' U, flow f (fun q => volt C K ψ (mer q)) 0 q = (fun w : ℝ × ℝ => K * (w.1 * pr ψ w)) (mer q) := fun q hq => by
      have hn := (hH _ hq).ne'
      rw [hsum q hq]
      show Real.exp (∑ m, f m q - 2 * f 1 q - 2 * f 0 q) * pd 1 (fun q => volt C K ψ (mer q)) q = _
      rw [rate q hq, slope1 q hq, mer_1]
      show (mer q).1 * hub C (ψ (mer q)) ^ 2 * (K / hub C (ψ (mer q)) ^ 2 * pr ψ (mer q)) = K * ((mer q).1 * pr ψ (mer q))
      field_simp
    have f1 : ∀ q ∈ mer ⁻¹' U, flow f (fun q => volt C K ψ (mer q)) 1 q = (fun w : ℝ × ℝ => K * (w.1 * pz ψ w)) (mer q) := fun q hq => by
      have hn := (hH _ hq).ne'
      rw [hsum q hq]
      show Real.exp (∑ m, f m q - 2 * f 1 q - 2 * f 0 q) * pd 2 (fun q => volt C K ψ (mer q)) q = _
      rw [rate q hq, slope1 q hq, mer_2]
      show (mer q).1 * hub C (ψ (mer q)) ^ 2 * (K / hub C (ψ (mer q)) ^ 2 * pz ψ (mer q)) = K * ((mer q).1 * pz ψ (mer q))
      field_simp
    have f2 : ∀ q ∈ mer ⁻¹' U, flow f (fun q => volt C K ψ (mer q)) 2 q = 0 := fun q hq => by
      rw [hsum q hq]
      show _ * pd 3 (fun q => volt C K ψ (mer q)) q = 0
      rw [slope1 q hq, mer_3, map_zero, mul_zero, mul_zero]
    have hA : HasFDerivAt (pr ψ) (fderiv ℝ (pr ψ) (mer p)) (mer p) := (diff_dir ψ2 (1, 0)).hasFDerivAt
    have hB : HasFDerivAt (pz ψ) (fderiv ℝ (pz ψ) (mer p)) (mer p) := (diff_dir ψ2 (0, 1)).hasFDerivAt
    have hρ' : HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (mer p) := hasFDerivAt_fst
    have g1 : HasFDerivAt (fun w : ℝ × ℝ => K * (w.1 * pr ψ w)) _ (mer p) := (hρ'.mul hA).const_mul K
    have g2 : HasFDerivAt (fun w : ℝ × ℝ => K * (w.1 * pz ψ w)) _ (mer p) := (hρ'.mul hB).const_mul K
    have k0 : pd 1 (flow f (fun q => volt C K ψ (mer q)) 0) p = K * ((mer p).1 * pr (pr ψ) (mer p) + a) := by
      rw [coordPartial_congr_of_isOpen hV f0 hp, pd_mer g1.differentiableAt, mer_1, g1.fderiv]
      show K * ((mer p).1 * fderiv ℝ (pr ψ) (mer p) (1, 0) + pr ψ (mer p) * 1) = _
      rw [mul_one]; rfl
    have k1 : pd 2 (flow f (fun q => volt C K ψ (mer q)) 1) p = K * ((mer p).1 * pz (pz ψ) (mer p)) := by
      rw [coordPartial_congr_of_isOpen hV f1 hp, pd_mer g2.differentiableAt, mer_2, g2.fderiv]
      show K * ((mer p).1 * fderiv ℝ (pz ψ) (mer p) (0, 1) + pz ψ (mer p) * 0) = _
      rw [mul_zero, add_zero]; rfl
    have k2 : pd 3 (flow f (fun q => volt C K ψ (mer q)) 2) p = 0 := by rw [coordPartial_congr_of_isOpen hV (h := fun _ => 0) f2 hp, coordPartial_const]
    rw [Fin.sum_univ_three]
    show pd 1 (flow f (fun q => volt C K ψ (mer q)) 0) p + pd 2 (flow f (fun q => volt C K ψ (mer q)) 1) p + pd 3 (flow f (fun q => volt C K ψ (mer q)) 2) p = 0
    rw [k0, k1, k2]
    have hl' : pr (pr ψ) (mer p) + a / (mer p).1 + pz (pz ψ) (mer p) = 0 := hl
    have : (mer p).1 * (a / (mer p).1) = a := by field_simp
    linear_combination K * (mer p).1 * hl' - K * this

end boost

/-! ## 3. Charged black holes -/

section holes
variable {κ : Type*} [Fintype κ] {C K : ℝ} {s z : κ → ℝ}

theorem end_order {w : ℝ × ℝ} (h : 0 < w.1) {β β' : ℝ} (hb : β < β') : R β w - (w.2 - β) < R β' w - (w.2 - β') := by
  have h1 := abs_lt_R β h
  have h2 := abs_lt_R β' h
  have s1 := R_sq β w
  have s2 := R_sq β' w
  have p1 := R_pos β h
  have p2 := R_pos β' h
  have k : (R β' w - R β w) * (R β' w + R β w) = (β - β') * (2 * w.2 - β - β') := by linear_combination s2 - s1
  have l1 := le_abs_self (w.2 - β)
  have l2 := le_abs_self (w.2 - β')
  have l3 : 2 * w.2 - β - β' < R β' w + R β w := by linarith
  by_contra hc
  push Not at hc
  have h3 : R β' w - R β w ≤ -(β' - β) := by linarith
  nlinarith

/-- Outside the holes the potential `ψ` is negative: clocks run slower there than far away. -/
theorem psi_nonpos (hs : ∀ i, 0 < s i) {w : ℝ × ℝ} (h : 0 < w.1) : psi s z w ≤ 0 := by
  rw [psi, pot, Fintype.sum_prod_type]
  refine Finset.sum_nonpos fun i _ => ?_
  simp only [Fintype.sum_bool, weight, rodEnd, if_true, Bool.false_eq_true, if_false, L]
  have h1 := Real.log_le_log (end_pos (z i - s i) h) (end_order h (show z i - s i < z i + s i by linarith [hs i])).le
  linarith

theorem hub_pos {x : ℝ} (hC : 0 ≤ C) (hx : x ≤ 0) : 0 < hub C x := by
  have h1 := Real.cosh_pos x
  have h2 : Real.sinh x ≤ 0 := Real.sinh_nonpos_iff.2 hx
  unfold hub
  nlinarith

/-- **Any number of charged black holes at rest on a line**, all with the same charge for each unit of mass: an exact solution of Einstein's and Maxwell's equations. -/
theorem charged_holes (hs : ∀ i, 0 < s i) (hC : 0 ≤ C) (hCK : C ^ 2 - K ^ 2 = 1) :
    IsElectric (weyl (dress C (psi s z)) (gamma s z)) (fun q => volt C K (psi s z) (mer q)) (mer ⁻¹' {w | 0 < w.1}) :=
  charged_empty isOpen_off (fun _ hw => hw) (fun _ hw => smooth_pot hw) (fun _ hw => smooth_gam hw) (holes_empty s z) hCK fun _ hw => hub_pos hC (psi_nonpos hs hw)

/-- **One charged hole is Reissner and Nordström's**: where without charge the clock runs as `1 − 2σ/r₀`, put `r = r₀ + m − σ`. Then it runs as `1 − 2m/r + q²/r²`, and the potential is `−q/r`. -/
theorem one_charged {x σ r₀ : ℝ} (hσ : 0 < σ) (hr : 2 * σ < r₀) (hx : Real.exp (2 * x) = 1 - 2 * σ / r₀) (hC : 1 ≤ C) (hCK : C ^ 2 - K ^ 2 = 1) :
    let m := C * σ
    let q := K * σ
    let r := r₀ + m - σ
    Real.exp (2 * -Real.log (hub C x)) = 1 - 2 * m / r + q ^ 2 / r ^ 2 ∧ K * Real.sinh x / hub C x = -(q / r) := by
  intro m q r
  have hr0 : 0 < r₀ := by linarith
  have hrp : 0 < r := by show 0 < r₀ + C * σ - σ; nlinarith
  have hy : 0 < Real.exp x := Real.exp_pos x
  have hy2 : Real.exp x ^ 2 = 1 - 2 * σ / r₀ := by rw [← hx, two_mul, Real.exp_add, sq]
  have hh : hub C x = r / (r₀ * Real.exp x) := by
    rw [hub, Real.cosh_eq, Real.sinh_eq, Real.exp_neg, eq_div_iff (mul_pos hr0 hy).ne']
    have e : ((Real.exp x + (Real.exp x)⁻¹) / 2 - C * ((Real.exp x - (Real.exp x)⁻¹) / 2)) * (r₀ * Real.exp x) = r₀ * ((Real.exp x ^ 2 + 1) / 2 - C * ((Real.exp x ^ 2 - 1) / 2)) := by field_simp
    rw [e, hy2]
    show _ = r₀ + C * σ - σ
    field_simp
    ring
  have hhp : 0 < hub C x := by rw [hh]; positivity
  have hrn := hrp.ne'
  have hr0n := hr0.ne'
  constructor
  · rw [show 2 * -Real.log (hub C x) = -(Real.log (hub C x ^ 2)) by rw [Real.log_pow]; push_cast; ring, Real.exp_neg, Real.exp_log (pow_pos hhp 2), hh, div_pow, inv_div, mul_pow, hy2]
    have e1 : 1 - 2 * m / r + q ^ 2 / r ^ 2 = (r ^ 2 - 2 * m * r + q ^ 2) / r ^ 2 := by field_simp
    have e2 : r₀ ^ 2 * (1 - 2 * σ / r₀) = r ^ 2 - 2 * m * r + q ^ 2 := by
      have : r₀ ^ 2 * (1 - 2 * σ / r₀) = r₀ ^ 2 - 2 * σ * r₀ := by field_simp
      rw [this]
      show r₀ ^ 2 - 2 * σ * r₀ = (r₀ + C * σ - σ) ^ 2 - 2 * (C * σ) * (r₀ + C * σ - σ) + (K * σ) ^ 2
      linear_combination σ ^ 2 * hCK
    rw [e1, e2]
  · rw [hh, Real.sinh_eq, Real.exp_neg, div_eq_iff (by positivity)]
    have hyn := hy.ne'
    have e : K * ((Real.exp x - (Real.exp x)⁻¹) / 2) = K * (Real.exp x ^ 2 - 1) / (2 * Real.exp x) := by field_simp
    rw [e, hy2]
    show K * (1 - 2 * σ / r₀ - 1) / (2 * Real.exp x) = -(K * σ / r) * (r / (r₀ * Real.exp x))
    field_simp
    ring

/-- **The boost does not touch the angle**: it is that of the holes without charge. -/
theorem charged_angle {h : ℝ} (hh : ∀ i, s i < |h - z i|) (hs : ∀ i, 0 < s i) (hC : 0 ≤ C) :
    Tendsto (fun ρ => 2 * π * (ρ * Real.exp (-dress C (psi s z) (ρ, h))) / ∫ t in (0 : ℝ)..ρ, Real.exp (gamma s z (t, h) - dress C (psi s z) (t, h))) (𝓝[>] 0) (𝓝 (2 * π * Real.exp (gap s z h))) := by
  have ho := ends_off hh hs
  have hz : ∑ k : κ × Bool, weight k * side (rodEnd s z k) h = 0 := by
    simp only [fun k => (ho k).2]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun i _ => by simp [weight]
  obtain ⟨p, hp⟩ := pot_axis (fun k => (ho k).1) weight_sum hz
  have hp' : Tendsto (fun ρ => psi s z (ρ, h)) (𝓝[>] 0) (𝓝 p) := hp
  have hp0 : p ≤ 0 := le_of_tendsto hp' (by filter_upwards [self_mem_nhdsWithin] with ρ hρ using psi_nonpos (w := (ρ, h)) hs hρ)
  have hc : ContinuousAt (fun x => -Real.log (hub C x)) p := (log_hub_deriv (hub_pos hC hp0).ne').continuousAt
  have hl : Continuous fun ρ : ℝ => (ρ, h) := by fun_prop
  have c1 : ContinuousOn (fun ρ => dress C (psi s z) (ρ, h)) (Set.Ioi 0) := fun ρ hρ =>
    ((smooth_dress (smooth_pot (w := (ρ, h)) hρ) (hub_pos hC (psi_nonpos (w := (ρ, h)) hs hρ))).continuousAt.comp (f := fun ρ : ℝ => (ρ, h)) hl.continuousAt).continuousWithinAt
  have c2 : ContinuousOn (fun ρ => gamma s z (ρ, h)) (Set.Ioi 0) := fun ρ hρ => ((smooth_gam (w := (ρ, h)) hρ).continuousAt.comp (f := fun ρ : ℝ => (ρ, h)) hl.continuousAt).continuousWithinAt
  have := angle_limit (ψ := fun ρ => dress C (psi s z) (ρ, h)) (hc.tendsto.comp hp') (gamma_axis hh hs) c1 c2
  rwa [neg_neg] at this

end holes

/-! ## 4. The force -/

/-- **The force between two charged black holes at rest is the pull less the push**: `(m₀m₁ − q₀q₁)/(d² − (σ₀ + σ₁)²)`, with `m = Cσ`, `q = Kσ`. -/
theorem charged_force {C K : ℝ} (hCK : C ^ 2 - K ^ 2 = 1) {s z : Fin 2 → ℝ} {h : ℝ} (hs : ∀ i, 0 < s i) (hh : ∀ i, s i < |h - z i|) (h0 : z 0 < h) (h1 : h < z 1) :
    push s z h = (C * s 0 * (C * s 1) - K * s 0 * (K * s 1)) / ((z 1 - z 0) ^ 2 - (s 0 + s 1) ^ 2) := by
  rw [two_push hs hh h0 h1, force]
  congr 1
  linear_combination (-(s 0 * s 1)) * hCK

/-- The same with the masses and the charge `τ` for each unit of mass: what is left of a mass is `m √(1 − τ²)`. -/
def chargedForce (m m' τ d : ℝ) : ℝ := (m * m' - τ * m * (τ * m')) / (d ^ 2 - (√(1 - τ ^ 2) * m + √(1 - τ ^ 2) * m') ^ 2)

/-- **With charge the force is less.** -/
theorem less_with_charge {m m' τ d : ℝ} (hm : 0 < m) (hm' : 0 < m') (hd : m + m' < d) (h0 : 0 < τ) (h1 : τ ≤ 1) : chargedForce m m' τ d < force m m' d := by
  have ht : 0 ≤ 1 - τ ^ 2 := by nlinarith
  have hd0 : 0 < d := by linarith
  have hq : √(1 - τ ^ 2) ^ 2 = 1 - τ ^ 2 := Real.sq_sqrt ht
  have p1 : 0 < d ^ 2 - (m + m') ^ 2 := by nlinarith
  have e : (√(1 - τ ^ 2) * m + √(1 - τ ^ 2) * m') ^ 2 = (1 - τ ^ 2) * (m + m') ^ 2 := by linear_combination (m + m') ^ 2 * hq
  have p2 : 0 < d ^ 2 - (1 - τ ^ 2) * (m + m') ^ 2 := by nlinarith [sq_nonneg (m + m'), sq_pos_of_pos h0]
  rw [chargedForce, force, e, div_lt_div_iff₀ p2 p1]
  have hmm := mul_pos hm hm'
  nlinarith [mul_pos hmm (sq_pos_of_pos h0), mul_pos (mul_pos hmm (sq_pos_of_pos h0)) (show 0 < d ^ 2 by positivity)]

/-- **At fixed masses the force goes to zero as the charges go to the masses.** -/
theorem force_vanishes {m m' d : ℝ} (hd : 0 < d) : Tendsto (fun τ => chargedForce m m' τ d) (𝓝[<] 1) (𝓝 0) := by
  have hc : ContinuousAt (fun τ => chargedForce m m' τ d) 1 := by
    unfold chargedForce
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    show d ^ 2 - (√(1 - (1 : ℝ) ^ 2) * m + √(1 - (1 : ℝ) ^ 2) * m') ^ 2 ≠ 0
    have : d ^ 2 - (√(1 - (1 : ℝ) ^ 2) * m + √(1 - (1 : ℝ) ^ 2) * m') ^ 2 = d ^ 2 := by rw [one_pow, sub_self, Real.sqrt_zero]; ring
    rw [this]; positivity
  have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
  have e : chargedForce m m' 1 d = 0 := by rw [chargedForce]; simp
  rwa [e] at h1

end RH.ShrinkingPair.ChargedHoles

end

#print axioms RH.ShrinkingPair.ChargedHoles.charged_empty
#print axioms RH.ShrinkingPair.ChargedHoles.charged_holes
#print axioms RH.ShrinkingPair.ChargedHoles.one_charged
#print axioms RH.ShrinkingPair.ChargedHoles.charged_angle
#print axioms RH.ShrinkingPair.ChargedHoles.charged_force
#print axioms RH.ShrinkingPair.ChargedHoles.less_with_charge
#print axioms RH.ShrinkingPair.ChargedHoles.force_vanishes
