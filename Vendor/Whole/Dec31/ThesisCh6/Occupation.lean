import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec31.ThesisCh6.Degree16
import Vendor.Whole.Dec31.ThesisCh6.Sectors

/-!
# Thesis chapter 6 (September text), §6.4.1: `δ` is not a rational multiple of a sector occupation

**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹; the table was chosen with the value of 2018 in view, so its agreement with that value is no test. Item 75 of `dag/plans/2026-12-31_thesis_ch6_lean_todo.md`. Joined by name: the
degree-16 fixed point `RH.ThesisCh6.Degree16.geometry_degree` (minimal polynomial `F₀`, degree exactly 16), the sector split
`RH.ThesisCh6.Sectors.resolvent_sectors` (`steps = light + golden + wild`) and `golden_closed`, the tree's
`δ = 22747610304954587/5503765708800000000` (`RH.AlphaDigits.delta_eq`).

At the network's own fixed point `β₀` (the geometry-only `α⁻¹`, `δ = 0`), each sector occupation — the photon
`3/(β₀ − 3)`, the golden pair `(2 − β₀)/(β₀² + β₀ − 1)`, the wild twelve `wild(β₀)` and their sum `β₀ − 137` — is
irrational: a rational value would make `β₀` a root of a nonzero rational polynomial of degree at most 4, below the degree 16
of its minimal polynomial (`low_degree_root`). So `δ ≠ q·(occupation)` for every `q ∈ ℚ` (`delta_not_occupation`): the
digits are not a function of the gas's occupation numbers at the fixed point of the geometry. (At the full `α⁻¹`, with `δ`
in the map, the same argument needs the degree of `α⁻¹` itself, whose polynomial `F_δ` is not shown irreducible here.)
-/

set_option autoImplicit false

namespace RH.ThesisCh6.Occupation

open Polynomial RH.ThesisCh6.Sectors

/-- A number whose minimal polynomial over `ℚ` has degree 16 is a root of no nonzero rational polynomial of degree `≤ 4`. -/
theorem low_degree_root {β : ℝ} (hdeg : (minpoly ℚ β).natDegree = 16) {p : ℚ[X]} (hp0 : p ≠ 0)
    (hpd : p.natDegree ≤ 4) (hroot : aeval β p = 0) : False := by
  have h := minpoly.degree_le_of_ne_zero ℚ β hp0 hroot
  have h2 := Polynomial.natDegree_le_natDegree h
  omega

theorem ne_zero_of_eval {p : ℚ[X]} {x : ℚ} (h : p.eval x ≠ 0) : p ≠ 0 := by
  rintro rfl; simp at h

/-- **Item 75.** At the geometry-only fixed point every sector occupation is irrational, so `δ` is no rational multiple
of any of them. -/
theorem delta_not_occupation :
    ∃ β ∈ Set.Icc (135 : ℝ) 138, RH.GapSurvival.alpha167 β = β ∧ (minpoly ℚ β).natDegree = 16 ∧
      ∀ q : ℚ, (RH.AlphaDigits.delta : ℝ) ≠ q * RH.LightMass.light β ∧ (RH.AlphaDigits.delta : ℝ) ≠ q * golden β ∧
        (RH.AlphaDigits.delta : ℝ) ≠ q * wild β ∧ (RH.AlphaDigits.delta : ℝ) ≠ q * RH.DressedLight.steps β := by
  obtain ⟨β, hβ, hfix, -, hdeg⟩ := RH.ThesisCh6.Degree16.geometry_degree
  have h3 : β - 3 ≠ 0 := by linarith [hβ.1]
  have hg : β ^ 2 + β - 1 ≠ 0 := by nlinarith [hβ.1]
  have hsteps : RH.DressedLight.steps β = β - 137 := by
    have : RH.GapSurvival.alpha167 β = 137 + RH.DressedLight.steps β := by
      unfold RH.GapSurvival.alpha167 RH.GapSurvival.alphaMap RH.DressedLight.steps; ring
    linarith
  have hgold : golden β = (2 - β) / (β ^ 2 + β - 1) :=
    golden_closed (by linarith [gp_lt_three, hβ.1]) (by linarith [gm_lt_three, hβ.1])
  have hwild : wild β = (β - 137) - 3 / (β - 3) - (2 - β) / (β ^ 2 + β - 1) := by
    have := (resolvent_sectors (show 3 < β by linarith [hβ.1])).2
    rw [hsteps, hgold] at this
    unfold RH.LightMass.light at this
    linarith
  have hδ : (RH.AlphaDigits.delta : ℝ) ≠ 0 := ne_of_gt RH.AlphaDigits.delta_pos_real
  -- a rational value `r` of an occupation is impossible
  have cast_eq : ∀ r : ℚ, (algebraMap ℚ ℝ) r = (r : ℝ) := fun r => rfl
  have no_light : ∀ r : ℚ, 3 / (β - 3) ≠ r := by
    intro r hr
    have hr' := (div_eq_iff h3).1 hr
    refine low_degree_root hdeg (p := C r * X - C (3 * r + 3))
      (ne_zero_of_eval (x := 3) (by simp only [eval_sub, eval_mul, eval_C, eval_X]; ring_nf; norm_num))
      (by compute_degree <;> norm_num) ?_
    simp only [map_sub, map_mul, aeval_C, aeval_X, cast_eq]
    push_cast
    linear_combination -hr'
  have no_golden : ∀ r : ℚ, (2 - β) / (β ^ 2 + β - 1) ≠ r := by
    intro r hr
    have hp0 : (C r * X ^ 2 + C (r + 1) * X - C (r + 2) : ℚ[X]) ≠ 0 := by
      intro h0
      have e0 := congrArg (Polynomial.eval 0) h0
      have e1 := congrArg (Polynomial.eval 1) h0
      simp at e0 e1
      linarith
    have hr' := (div_eq_iff hg).1 hr
    refine low_degree_root hdeg hp0 (by compute_degree <;> norm_num) ?_
    simp only [map_sub, map_add, map_mul, map_pow, aeval_C, aeval_X, cast_eq]
    push_cast
    linear_combination -hr'
  have no_steps : ∀ r : ℚ, β - 137 ≠ r := by
    intro r hr
    refine low_degree_root hdeg (p := X - C (137 + r)) (X_sub_C_ne_zero _) (by compute_degree <;> norm_num) ?_
    simp only [map_sub, aeval_C, aeval_X, cast_eq]
    push_cast
    linarith
  have no_wild : ∀ r : ℚ, (β - 137) - 3 / (β - 3) - (2 - β) / (β ^ 2 + β - 1) ≠ r := by
    intro r hr
    let p : ℚ[X] := (X - C (137 + r)) * (X - 3) * (X ^ 2 + X - 1) - 3 * (X ^ 2 + X - 1) - (2 - X) * (X - 3)
    have hp0 : p ≠ 0 := ne_zero_of_eval (x := 3) (by simp [p]; norm_num)
    refine low_degree_root hdeg hp0 (by simp only [p]; compute_degree <;> norm_num) ?_
    have e1 : 3 / (β - 3) * (β - 3) = 3 := div_mul_cancel₀ _ h3
    have e2 : (2 - β) / (β ^ 2 + β - 1) * (β ^ 2 + β - 1) = 2 - β := div_mul_cancel₀ _ hg
    simp only [p, map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, aeval_C, aeval_X, cast_eq]
    push_cast
    linear_combination (β - 3) * (β ^ 2 + β - 1) * hr + (β ^ 2 + β - 1) * e1 + (β - 3) * e2
  refine ⟨β, hβ, hfix, hdeg, fun q => ?_⟩
  have hq : ∀ o : ℝ, (RH.AlphaDigits.delta : ℝ) = q * o → (q : ℝ) ≠ 0 ∧ o = ((RH.AlphaDigits.delta / q : ℚ) : ℝ) := by
    intro o ho
    have hq0 : (q : ℝ) ≠ 0 := by rintro h; rw [h, zero_mul] at ho; exact hδ ho
    refine ⟨hq0, ?_⟩
    push_cast; rw [ho]; field_simp
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨-, ho⟩ := hq _ h; unfold RH.LightMass.light at ho; exact no_light _ ho
  · obtain ⟨-, ho⟩ := hq _ h; rw [hgold] at ho; exact no_golden _ ho
  · obtain ⟨-, ho⟩ := hq _ h; rw [hwild] at ho; exact no_wild _ ho
  · obtain ⟨-, ho⟩ := hq _ h; rw [hsteps] at ho; exact no_steps _ ho

/-! ## At `α⁻¹` itself: irrational, by the rational root theorem and the `10⁻²¹` window -/

/-- `240⁸/2`, the denominator of `δ`. -/
def Dd : ℤ := 5503765708800000000

/-- `D·F_δ` over `ℤ`: `D·F₀ − (Dδ)·charpoly`, with `Dδ = 22747610304954587`. -/
noncomputable def FZ : ℤ[X] := C Dd * RH.ThesisCh6.Algebraic.F0Z - C 22747610304954587 * RH.ThesisCh4.cpZ

theorem deltaQ : RH.AlphaDigits.delta * (Dd : ℚ) = 22747610304954587 := by
  rw [RH.AlphaDigits.delta_eq]; norm_num [Dd]

theorem deltaR : (RH.AlphaDigits.delta : ℝ) * (Dd : ℝ) = 22747610304954587 := by exact_mod_cast deltaQ

theorem gen_eval (G Q : ℤ[X]) (D N : ℤ) (β : ℝ) :
    ((C D * G - C N * Q).map (Int.castRingHom ℝ)).eval β =
      (D : ℝ) * (G.map (Int.castRingHom ℝ)).eval β - (N : ℝ) * (Q.map (Int.castRingHom ℝ)).eval β := by
  simp [Polynomial.map_sub, Polynomial.map_mul]

theorem gen_step (P0 : ℝ[X]) (δ D N β : ℝ) (h : δ * D = N) :
    D * ((X - C (122 + 0)) * P0 - X * P0.derivative).eval β - N * P0.eval β =
      D * ((X - C (122 + δ)) * P0 - X * P0.derivative).eval β := by
  simp only [eval_sub, eval_mul, eval_X, eval_C]
  linear_combination (P0.eval β) * h

theorem FZ_eval (β : ℝ) : (FZ.map (Int.castRingHom ℝ)).eval β =
    (Dd : ℝ) * ((X - C (122 + (RH.AlphaDigits.delta : ℝ))) * RH.ThesisCh6.Algebraic.P -
      X * RH.ThesisCh6.Algebraic.P.derivative).eval β := by
  rw [FZ, gen_eval, RH.ThesisCh6.Algebraic.F0Z_map, ← RH.ThesisCh6.Algebraic.P_eq_map]
  exact gen_step _ _ _ _ _ (by exact_mod_cast deltaR)

theorem FZ_leading : FZ.leadingCoeff = Dd := by
  have hF : (C Dd * RH.ThesisCh6.Algebraic.F0Z).degree = 16 := by
    rw [degree_C_mul (by norm_num [Dd]), degree_eq_natDegree RH.ThesisCh6.Algebraic.F0Z_monic.ne_zero,
      RH.ThesisCh6.Algebraic.F0Z_natDegree]; rfl
  have hc : (C (22747610304954587 : ℤ) * RH.ThesisCh4.cpZ).degree < (C Dd * RH.ThesisCh6.Algebraic.F0Z).degree := by
    rw [hF, degree_C_mul (by norm_num), degree_eq_natDegree RH.ThesisCh4.cpZ_monic.ne_zero, RH.ThesisCh4.cpZ_natDegree]
    decide
  rw [FZ, leadingCoeff_sub_of_degree_lt hc, leadingCoeff_mul, leadingCoeff_C,
    RH.ThesisCh6.Algebraic.F0Z_monic.leadingCoeff, mul_one]

/-- **`α⁻¹` is irrational**: a root of `F_δ` in the tree's window `(…019, …020)·10⁻²¹` is not rational. A rational root
`r` of `D·F_δ ∈ ℤ[X]` has denominator dividing the leading coefficient `D` (Mathlib `den_dvd_of_is_root`), so `rD ∈ ℤ`; but
no integer lies in `(D·lo, D·hi)` (`D·lo = 754214032629667398906.2…`, `D·hi = 754214032629667398906.99…`). -/
theorem alpha_irrational {β : ℝ}
    (hroot : ((X - C (122 + (RH.AlphaDigits.delta : ℝ))) * RH.ThesisCh6.Algebraic.P -
      X * RH.ThesisCh6.Algebraic.P.derivative).eval β = 0)
    (hlo : (137035999083999997850019 / 10 ^ 21 : ℝ) < β) (hhi : β < 137035999083999997850020 / 10 ^ 21) :
    ∀ r : ℚ, β ≠ r := by
  intro r hr
  subst hr
  have hFZ : aeval r FZ = 0 := by
    apply (algebraMap ℚ ℝ).injective
    rw [← aeval_algebraMap_apply, map_zero, aeval_def, eval₂_eq_eval_map]
    rw [show algebraMap ℤ ℝ = Int.castRingHom ℝ from rfl, FZ_eval]
    rw [show (algebraMap ℚ ℝ) r = (r : ℝ) from rfl, hroot, mul_zero]
  have hd := den_dvd_of_is_root (A := ℤ) (K := ℚ) hFZ
  rw [FZ_leading] at hd
  obtain ⟨e, he⟩ := hd
  have hnd := IsFractionRing.mk'_num_den' ℤ r
  have hden : (algebraMap ℤ ℚ) ((IsFractionRing.den ℤ r : ℤ)) ≠ 0 := by
    rw [eq_intCast]; exact_mod_cast nonZeroDivisors.coe_ne_zero _
  have hrd := (div_eq_iff hden).1 hnd
  have hk : r * (Dd : ℚ) = ((IsFractionRing.num ℤ r * e : ℤ) : ℚ) := by
    rw [he]; simp only [eq_intCast] at hrd; push_cast; rw [hrd]; ring
  set k : ℤ := IsFractionRing.num ℤ r * e
  have hkR : (r : ℝ) * (Dd : ℝ) = (k : ℝ) := by exact_mod_cast hk
  have hDdR : (Dd : ℝ) = 5503765708800000000 := by
    have : (Dd : ℚ) = 5503765708800000000 := by norm_num [Dd]
    exact_mod_cast this
  have hD : (0 : ℝ) < Dd := by rw [hDdR]; norm_num
  have h1 : (Dd : ℝ) * (137035999083999997850019 / 10 ^ 21) < k := by rw [← hkR]; nlinarith
  have h2 : (k : ℝ) < (Dd : ℝ) * (137035999083999997850020 / 10 ^ 21) := by rw [← hkR]; nlinarith
  have i1 : (5503765708800000000 : ℤ) * 137035999083999997850019 < k * 10 ^ 21 := by
    have : ((5503765708800000000 * 137035999083999997850019 : ℤ) : ℝ) < ((k * 10 ^ 21 : ℤ) : ℝ) := by
      push_cast; rw [hDdR] at h1; linarith
    exact_mod_cast this
  have i2 : k * 10 ^ 21 < (5503765708800000000 : ℤ) * 137035999083999997850020 := by
    have : ((k * 10 ^ 21 : ℤ) : ℝ) < ((5503765708800000000 * 137035999083999997850020 : ℤ) : ℝ) := by
      push_cast; rw [hDdR] at h2; linarith
    exact_mod_cast this
  omega

/-- **Item 75 at `α⁻¹`, the photon sector and the total**: for the tree's fixed point `α⁻¹` (`RH.AlphaDigits.alpha_theorem`,
as a root of `F_δ`: `RH.ThesisCh6.Algebraic.alpha_is_root`), `δ ≠ q·3/(α⁻¹ − 3)` and `δ ≠ q·(α⁻¹ − 137 − δ)` for every
`q ∈ ℚ`. (The golden and wild sectors at `α⁻¹` need `α⁻¹` of degree `> 4`, i.e. more than its irrationality.) -/
theorem delta_not_occupation_alpha :
    ∃ β : ℝ, (137035999083999997850019 / 10 ^ 21 : ℝ) < β ∧ β < 137035999083999997850020 / 10 ^ 21 ∧
      (∀ r : ℚ, β ≠ r) ∧ ∀ q : ℚ, (RH.AlphaDigits.delta : ℝ) ≠ q * (3 / (β - 3)) ∧
        (RH.AlphaDigits.delta : ℝ) ≠ q * (β - 137 - RH.AlphaDigits.delta) := by
  obtain ⟨β, hroot, hlo, hhi⟩ := RH.ThesisCh6.Algebraic.alpha_is_root
  have hirr := alpha_irrational hroot hlo hhi
  have h3 : β - 3 ≠ 0 := by intro h; norm_num [show β = 3 by linarith] at hlo
  have hδ : (RH.AlphaDigits.delta : ℝ) ≠ 0 := ne_of_gt RH.AlphaDigits.delta_pos_real
  refine ⟨β, hlo, hhi, hirr, fun q => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hq0 : (q : ℝ) ≠ 0 := by rintro hq; rw [hq, zero_mul] at h; exact hδ h
    apply hirr (3 + 3 * q / RH.AlphaDigits.delta)
    push_cast
    have : (3 : ℝ) / (β - 3) = RH.AlphaDigits.delta / q := by rw [h]; field_simp
    field_simp at this ⊢
    linarith
  · have hq0 : (q : ℝ) ≠ 0 := by rintro hq; rw [hq, zero_mul] at h; exact hδ h
    apply hirr (137 + RH.AlphaDigits.delta + RH.AlphaDigits.delta / q)
    push_cast
    have : β - 137 - RH.AlphaDigits.delta = RH.AlphaDigits.delta / q := by
      rw [eq_div_iff hq0]; linarith [h]
    linarith

end RH.ThesisCh6.Occupation
