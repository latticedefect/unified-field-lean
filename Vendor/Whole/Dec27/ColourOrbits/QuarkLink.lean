import Vendor.Whole.Dec27.PrimeOrbits.OrbitMass
import Vendor.Whole.Dec24.HeckeCoupling.ColourSurface
import Vendor.Whole.Dec23.CubeGlue.ColourSum
import Vendor.Whole.Dec23.OneBox.OneBox

/-!
# One link of `SU(N)`: the quark is the first colour above the empty link

Tom, 2026-12-27: "Do SU(3) next. Extend the orbit count and four-link mass to SU(3); weak coupling stays open".

`RH.PrimeOrbits` counts orbits for any compact group from two facts about one link: `Letter`, that a character is multiplied by a number `u`, and `One`, that on functions of mean zero the step contracts by `u`. For `SU(2)` both came from the Bessel functions. Here they are for `SU(N)`, from Schur's orthogonality of `RH.ColourGlue`.

* `qt N`: `Re tr U`, the character of a quark and an antiquark. `wt N β`: Wilson's weight of one link, normalised.
* **`letter_quark`**, at every coupling and every `N ≥ 1`: a step multiplies `qt` by `quarkLink N β = ⟨Re tr U/N⟩`. By `RH.HeckeCoupling.junction`.
* `quark_glue`: for `N ≥ 3` the convolution of `2N qt` with itself is itself, because a quark is not its own antiquark.
* **`one_quark`**: for `N ≥ 3` and `0 ≤ β ≤ 1/2` nothing of mean zero contracts by less than the quark: `One` holds with `quarkLink`. The state is split into its quark part, where the step is `quarkLink`, and the rest, where `1 + (β/N) qt` acts as zero and only the second order of the weight is left.
* `one_floor`: at every coupling and `N ≥ 1`, `One` with `1 - e^{-2β}`.
* `quarkLink_le`, `quarkLink_ge`: `β/(8N²) ≤ quarkLink ≤ 3β/(4N²)` there.

**What is not here.** That the quark is the first above the empty link for `β > 1/2`. For `SU(2)` that is a theorem at every coupling.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourOrbits

open MeasureTheory StatementsV3 RH.ColourGlue RH.PrimeOrbits RH.TransferOperator
open scoped ComplexConjugate

/-! ### Convolution on a compact group -/

section conv

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsInvInvariant]

/-- `x ↦ ∫ k(g) φ(g x) dg`. -/
def cv (k φ : C(G, ℝ)) : C(G, ℝ) := ⟨fun x => ∫ g, k g * φ (g * x) ∂ν, by
  have h := continuous_parametric_integral_of_continuous (μ := ν) (s := Set.univ) (f := fun (x : G) (g : G) => k g * φ (g * x))
    ((k.continuous.comp continuous_snd).mul (φ.continuous.comp (continuous_snd.mul continuous_fst))) isCompact_univ
  simpa using h⟩

theorem cv_apply (k φ : C(G, ℝ)) (x : G) : cv ν k φ x = ∫ g, k g * φ (g * x) ∂ν := rfl

omit [IsTopologicalGroup G] in
theorem ic {f : G → ℝ} (hf : Continuous f) : Integrable f ν := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [Group G] [IsTopologicalGroup G] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsInvInvariant] in
theorem ic2 {f : G × G → ℝ} (hf : Continuous f) : Integrable f (ν.prod ν) := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Two integrals over the group change places. -/
theorem sw {f : G → G → ℝ} (hf : Continuous fun q : G × G => f q.1 q.2) : ∫ x, ∫ g, f x g ∂ν ∂ν = ∫ g, ∫ x, f x g ∂ν ∂ν := integral_integral_swap (ic2 ν hf)

omit [Group G] [IsTopologicalGroup G] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] [ν.IsInvInvariant] in
theorem lin3 {a b c : G → ℝ} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (p q r : ℝ) : ∫ x, (p * a x + q * b x + r * c x) ∂ν = p * (∫ x, a x ∂ν) + q * (∫ x, b x ∂ν) + r * ∫ x, c x ∂ν := by
  have i : ∀ {f : G → ℝ}, Continuous f → ∀ t : ℝ, Integrable (fun x => t * f x) ν := fun h t => (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul t
  have i2 : Integrable (fun x => p * a x + q * b x) ν := (i ha p).add (i hb q)
  rw [integral_add i2 (i hc r), integral_add (i ha p) (i hb q), integral_const_mul, integral_const_mul, integral_const_mul]

theorem cc (k φ : C(G, ℝ)) (x : G) : Continuous fun g => k g * φ (g * x) := k.continuous.mul (φ.continuous.comp (continuous_id.mul continuous_const))

theorem cv_sub_right (k φ η : C(G, ℝ)) : cv ν k (φ - η) = cv ν k φ - cv ν k η := by
  ext x
  show ∫ g, k g * (φ (g * x) - η (g * x)) ∂ν = ∫ g, k g * φ (g * x) ∂ν - ∫ g, k g * η (g * x) ∂ν
  rw [← integral_sub (ic ν (cc k φ x)) (ic ν (cc k η x))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => by ring)

/-- The mean of a convolution. -/
theorem integral_cv (k φ : C(G, ℝ)) : ∫ x, cv ν k φ x ∂ν = (∫ g, k g ∂ν) * ∫ x, φ x ∂ν := by
  have hc : Continuous fun q : G × G => k q.2 * φ (q.2 * q.1) := (k.continuous.comp continuous_snd).mul (φ.continuous.comp (continuous_snd.mul continuous_fst))
  show ∫ x, ∫ g, k g * φ (g * x) ∂ν ∂ν = _
  rw [sw ν (f := fun x g => k g * φ (g * x)) hc]
  simp only [integral_const_mul, integral_mul_left_eq_self (μ := ν) (fun x => φ x)]
  rw [integral_mul_const]

/-- A kernel that does not see the inverse is symmetric. -/
theorem cv_symm {k : C(G, ℝ)} (hk : ∀ g, k g⁻¹ = k g) (φ η : C(G, ℝ)) : ∫ x, cv ν k φ x * η x ∂ν = ∫ x, φ x * cv ν k η x ∂ν := by
  have h1 : Continuous fun q : G × G => k q.2 * φ (q.2 * q.1) * η q.1 := ((k.continuous.comp continuous_snd).mul (φ.continuous.comp (continuous_snd.mul continuous_fst))).mul (η.continuous.comp continuous_fst)
  have h2 : Continuous fun q : G × G => φ q.1 * (k q.2 * η (q.2 * q.1)) := (φ.continuous.comp continuous_fst).mul ((k.continuous.comp continuous_snd).mul (η.continuous.comp (continuous_snd.mul continuous_fst)))
  have e1 : ∫ x, cv ν k φ x * η x ∂ν = ∫ g, ∫ x, k g * φ (g * x) * η x ∂ν ∂ν := by
    rw [← sw ν (f := fun x g => k g * φ (g * x) * η x) h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (integral_mul_const _ _).symm)
  have e2 : ∫ x, φ x * cv ν k η x ∂ν = ∫ g, ∫ x, φ x * (k g * η (g * x)) ∂ν ∂ν := by
    rw [← sw ν (f := fun x g => φ x * (k g * η (g * x))) h2]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (integral_const_mul _ _).symm)
  rw [e1, e2, ← integral_inv_eq_self (fun g => ∫ x, φ x * (k g * η (g * x)) ∂ν) ν]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  simp only
  rw [← integral_mul_left_eq_self (μ := ν) (fun x => φ x * (k g⁻¹ * η (g⁻¹ * x))) g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [hk, inv_mul_cancel_left]; ring

/-- **Young's inequality**: a convolution is bounded by the mean size of its kernel. -/
theorem cv_bound (k φ : C(G, ℝ)) : ∫ x, cv ν k φ x ^ 2 ∂ν ≤ (∫ g, |k g| ∂ν) ^ 2 * ∫ x, φ x ^ 2 ∂ν := by
  set m := ∫ g, |k g| ∂ν with hm
  have ck : Continuous fun g => |k g| := k.continuous.abs
  have hm0 : 0 ≤ m := integral_nonneg fun g => abs_nonneg _
  have cJ : Continuous fun q : G × G => |k q.2| * φ (q.2 * q.1) ^ 2 := (ck.comp continuous_snd).mul ((φ.continuous.comp (continuous_snd.mul continuous_fst)).pow 2)
  have pt : ∀ x, cv ν k φ x ^ 2 ≤ m * ∫ g, |k g| * φ (g * x) ^ 2 ∂ν := fun x => by
    have c1 : Continuous fun g => |k g| * φ (g * x) ^ 2 := ck.mul ((φ.continuous.comp (continuous_id.mul continuous_const)).pow 2)
    have h : ∀ s : ℝ, 0 ≤ m * (s * s) + (-(2 * cv ν k φ x)) * s + ∫ g, |k g| * φ (g * x) ^ 2 ∂ν := fun s => by
      have e : m * (s * s) + (-(2 * cv ν k φ x)) * s + ∫ g, |k g| * φ (g * x) ^ 2 ∂ν = ∫ g, (|k g| * φ (g * x) ^ 2 - 2 * s * (k g * φ (g * x)) + s ^ 2 * |k g|) ∂ν := by
        have h1 := lin3 ν c1 (cc k φ x) ck 1 (-(2 * s)) (s ^ 2)
        rw [← hm, ← cv_apply] at h1
        have h2 : ∀ g, |k g| * φ (g * x) ^ 2 - 2 * s * (k g * φ (g * x)) + s ^ 2 * |k g| = 1 * (|k g| * φ (g * x) ^ 2) + -(2 * s) * (k g * φ (g * x)) + s ^ 2 * |k g| := fun g => by ring
        simp only [h2]; rw [h1]; ring
      rw [e]
      refine integral_nonneg fun g => ?_
      show 0 ≤ |k g| * φ (g * x) ^ 2 - 2 * s * (k g * φ (g * x)) + s ^ 2 * |k g|
      rcases abs_cases (k g) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1]; nlinarith [mul_nonneg h2 (sq_nonneg (φ (g * x) - s))]
      · rw [h1]; nlinarith [mul_nonneg (neg_nonneg.2 h2.le) (sq_nonneg (φ (g * x) + s))]
    have := discrim_le_zero h
    unfold discrim at this
    nlinarith
  calc ∫ x, cv ν k φ x ^ 2 ∂ν ≤ ∫ x, m * ∫ g, |k g| * φ (g * x) ^ 2 ∂ν ∂ν := by
        have cR : Continuous fun x => ∫ g, |k g| * φ (g * x) ^ 2 ∂ν := by
          have h := continuous_parametric_integral_of_continuous (μ := ν) (s := Set.univ) (f := fun (x : G) (g : G) => |k g| * φ (g * x) ^ 2) cJ isCompact_univ
          simpa using h
        exact integral_mono (ic ν ((cv ν k φ).continuous.pow 2)) ((ic ν cR).const_mul m) pt
    _ = m ^ 2 * ∫ x, φ x ^ 2 ∂ν := by
        rw [integral_const_mul, sw ν (f := fun x g => |k g| * φ (g * x) ^ 2) cJ]
        simp only [integral_const_mul, integral_mul_left_eq_self (μ := ν) (fun x => φ x ^ 2)]
        rw [integral_mul_const, ← hm]; ring

/-- `One` in these words. -/
theorem one_iff {w : C(G, ℝ)} {u : ℝ} : One ν w u ↔ ∀ φ : C(G, ℝ), ∫ x, φ x ∂ν = 0 → ∫ x, cv ν w φ x ^ 2 ∂ν ≤ u ^ 2 * ∫ x, φ x ^ 2 ∂ν := Iff.rfl

/-- **The first letter.** `p` a symmetric kernel of mean zero with `p * p = p`, `w` a symmetric kernel that multiplies `p` by `u`; if `w` less a constant and a multiple of `p` has size at most `u`, then `u` is the contraction of `w` on mean zero. -/
theorem one_of_letter {w p : C(G, ℝ)} {u a b : ℝ} (hu : 0 ≤ u) (hw : ∀ g, w g⁻¹ = w g) (hp : ∀ g, p g⁻¹ = p g) (hp0 : ∫ g, p g ∂ν = 0) (hpp : ∀ φ, cv ν p (cv ν p φ) = cv ν p φ) (hwp : ∀ φ, cv ν w (cv ν p φ) = u • cv ν p φ)
    (hk : ∫ g, |w g - a - b * p g| ∂ν ≤ u) : One ν w u := by
  rw [one_iff]
  intro φ h0
  set ψ := cv ν p φ with hψ
  set η := φ - ψ with hη
  have iψ : ∫ x, ψ x ∂ν = 0 := by rw [hψ, integral_cv, hp0, zero_mul]
  have iη : ∫ x, η x ∂ν = 0 := by
    show ∫ x, (φ x - ψ x) ∂ν = 0
    rw [integral_sub (ic ν φ.continuous) (ic ν ψ.continuous), h0, iψ, sub_zero]
  have pη : cv ν p η = 0 := by rw [hη, cv_sub_right, hψ, hpp, sub_self]
  have o1 : ∫ x, ψ x * η x ∂ν = 0 := by rw [hψ, cv_symm ν hp, pη]; simp
  have o2 : ∫ x, ψ x * cv ν w η x ∂ν = 0 := by
    rw [← cv_symm ν hw, hψ, hwp, ← hψ]
    show ∫ x, u * ψ x * η x ∂ν = 0
    simp only [mul_assoc]
    rw [integral_const_mul, o1, mul_zero]
  have hφ : ∀ x, φ x = ψ x + η x := fun x => by show φ x = ψ x + (φ x - ψ x); ring
  have hwφ : ∀ x, cv ν w φ x = u * ψ x + cv ν w η x := fun x => by
    have e : cv ν w η = cv ν w φ - cv ν w ψ := by rw [hη, cv_sub_right]
    rw [e, hψ, hwp]
    show _ = u * cv ν p φ x + (cv ν w φ x - u * cv ν p φ x); ring
  -- on what is left the constant and the letter act as zero
  let k : C(G, ℝ) := ⟨fun g => w g - a - b * p g, (w.continuous.sub continuous_const).sub (continuous_const.mul p.continuous)⟩
  have hkη : ∀ x, cv ν w η x = cv ν k η x := fun x => by
    have e1 : ∫ g, η (g * x) ∂ν = 0 := by rw [integral_mul_right_eq_self (μ := ν) (fun g => η g), iη]
    have e2 : ∫ g, p g * η (g * x) ∂ν = 0 := by rw [← cv_apply, pη]; rfl
    have cη : Continuous fun g => η (g * x) := η.continuous.comp (continuous_id.mul continuous_const)
    have e3 : cv ν k η x = ∫ g, (1 * (w g * η (g * x)) + -a * η (g * x) + -b * (p g * η (g * x))) ∂ν := by
      rw [cv_apply]; exact integral_congr_ae (Filter.Eventually.of_forall fun g => by show (w g - a - b * p g) * η (g * x) = _; ring)
    rw [e3, lin3 ν (cc w η x) cη (cc p η x), e1, e2, cv_apply]
    ring
  have hk' : ∫ g, |k g| ∂ν ≤ u := hk
  have hη2 : ∫ x, cv ν w η x ^ 2 ∂ν ≤ u ^ 2 * ∫ x, η x ^ 2 ∂ν := by
    simp only [hkη]
    refine (cv_bound ν k η).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (integral_nonneg fun g => abs_nonneg _) hk' 2) (integral_nonneg fun x => sq_nonneg _))
  have s1 : ∫ x, φ x ^ 2 ∂ν = ∫ x, ψ x ^ 2 ∂ν + ∫ x, η x ^ 2 ∂ν := by
    have e : ∀ x, φ x ^ 2 = 1 * ψ x ^ 2 + 2 * (ψ x * η x) + 1 * η x ^ 2 := fun x => by rw [hφ]; ring
    simp only [e]
    rw [lin3 ν (a := fun x => ψ x ^ 2) (b := fun x => ψ x * η x) (c := fun x => η x ^ 2) (ψ.continuous.pow 2) (ψ.continuous.mul η.continuous) (η.continuous.pow 2), o1]; ring
  have s2 : ∫ x, cv ν w φ x ^ 2 ∂ν = u ^ 2 * ∫ x, ψ x ^ 2 ∂ν + ∫ x, cv ν w η x ^ 2 ∂ν := by
    have e : ∀ x, cv ν w φ x ^ 2 = u ^ 2 * ψ x ^ 2 + 2 * u * (ψ x * cv ν w η x) + 1 * cv ν w η x ^ 2 := fun x => by rw [hwφ]; ring
    simp only [e]
    rw [lin3 ν (a := fun x => ψ x ^ 2) (b := fun x => ψ x * cv ν w η x) (c := fun x => cv ν w η x ^ 2) (ψ.continuous.pow 2) (ψ.continuous.mul (cv ν w η).continuous) ((cv ν w η).continuous.pow 2), o2]; ring
  rw [s1, s2, mul_add]
  linarith

end conv

/-! ### The character of a quark -/

variable {N : ℕ} [NeZero N]

/-- `Re tr U`. -/
def qt (N : ℕ) [NeZero N] : C(SUN N, ℝ) := ⟨fun U => ((quark N).char U).re, Complex.continuous_re.comp (quark N).continuous_char⟩

theorem qt_apply (U : SUN N) : qt N U = ((quark N).char U).re := rfl

theorem char_inv (U : SUN N) : (quark N).char U⁻¹ = conj ((quark N).char U) := trace_inv U

theorem qt_inv (U : SUN N) : qt N U⁻¹ = qt N U := by rw [qt_apply, char_inv, Complex.conj_re, qt_apply]

theorem qt_conj (g h : SUN N) : qt N (g * h * g⁻¹) = qt N h := by rw [qt_apply, Flux.char_conj, qt_apply]

theorem qt_one : qt N 1 = N := by rw [qt_apply, Flux.char_one]; rfl

theorem abs_qt_le (U : SUN N) : |qt N U| ≤ N := (Complex.abs_re_le_norm _).trans (norm_trace_le U)

theorem plaq_eq (g : SUN N) : plaq N g = 1 - qt N g / N := rfl

theorem N_pos : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N

theorem icc {f : SUN N → ℂ} (hf : Continuous f) : Integrable f (sunHaar N) := integrable_haar hf

/-- `qt` is half the quark and the antiquark. -/
theorem qt_eq (U : SUN N) : ((qt N U : ℝ) : ℂ) = ((quark N).char U + (quark N).bar.char U) / 2 := by
  rw [Flux.char_bar, char_inv, qt_apply, Complex.add_conj]; push_cast; ring

/-- A quark is not its own antiquark, for three colours or more. -/
theorem quark_apart (hN : 3 ≤ N) : Apart (quark N) (quark N).bar ∧ Apart (quark N).bar (quark N) := by
  have h : root N ^ 1 ≠ root N ^ (N - 1) := fun e => by
    have := (root_primitive (N := N)).pow_inj (by omega) (by omega) e
    omega
  exact ⟨apart_of_nality nality_quark (nality_bar nality_quark (by omega)) h, apart_of_nality (nality_bar nality_quark (by omega)) nality_quark h.symm⟩

/-- **Two `qt` glued along a link**: `∫ qt(gA) qt(g⁻¹B) = qt(BA)/(2N)`. -/
theorem quark_glue (hN : 3 ≤ N) (A B : SUN N) : ∫ g, qt N (g * A) * qt N (g⁻¹ * B) ∂sunHaar N = qt N (B * A) / (2 * N) := by
  obtain ⟨h1, h2⟩ := quark_apart hN
  have c1 : ∀ r s : Flux N, Continuous fun g => r.char (g * A) * s.char (g⁻¹ * B) := fun r s =>
    (r.continuous_char.comp (continuous_id.mul continuous_const)).mul (s.continuous_char.comp (continuous_inv.mul continuous_const))
  have hd : ((quark N).bar.dim : ℂ) = (quark N).dim := rfl
  have hd' : ((quark N).dim : ℂ) = N := rfl
  have key : ((∫ g, qt N (g * A) * qt N (g⁻¹ * B) ∂sunHaar N : ℝ) : ℂ) = ((qt N (B * A) / (2 * N) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    have e : ∀ g, ((qt N (g * A) * qt N (g⁻¹ * B) : ℝ) : ℂ) = ((quark N).char (g * A) * (quark N).char (g⁻¹ * B) + (quark N).char (g * A) * (quark N).bar.char (g⁻¹ * B) + (quark N).bar.char (g * A) * (quark N).char (g⁻¹ * B) + (quark N).bar.char (g * A) * (quark N).bar.char (g⁻¹ * B)) / 4 := fun g => by
      rw [Complex.ofReal_mul, qt_eq, qt_eq]; ring
    simp only [e]
    have j2 : Integrable (fun g => (quark N).char (g * A) * (quark N).char (g⁻¹ * B) + (quark N).char (g * A) * (quark N).bar.char (g⁻¹ * B)) (sunHaar N) := icc ((c1 _ _).add (c1 _ _))
    have j3 : Integrable (fun g => (quark N).char (g * A) * (quark N).char (g⁻¹ * B) + (quark N).char (g * A) * (quark N).bar.char (g⁻¹ * B) + (quark N).bar.char (g * A) * (quark N).char (g⁻¹ * B)) (sunHaar N) := icc (((c1 _ _).add (c1 _ _)).add (c1 _ _))
    rw [integral_div, integral_add j3 (icc (c1 _ _)), integral_add j2 (icc (c1 _ _)), integral_add (icc (c1 _ _)) (icc (c1 _ _)),
      glue_same, glue_same, glue_apart h1, glue_apart h2, hd, hd']
    push_cast
    rw [qt_eq]
    have := (N_pos (N := N)).ne'
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast this
    field_simp; ring
  exact_mod_cast key

/-- `∫ qt² = ½`. -/
theorem qt_sq (hN : 3 ≤ N) : ∫ g, qt N g ^ 2 ∂sunHaar N = 1 / 2 := by
  have h := quark_glue hN (1 : SUN N) 1
  simp only [mul_one, qt_inv, qt_one] at h
  have e : ∀ g, qt N g ^ 2 = qt N g * qt N g := fun g => sq _
  simp only [e]; rw [h]
  have := (N_pos (N := N)).ne'
  field_simp

theorem qt_mean (hN : 3 ≤ N) : ∫ g, qt N g ∂sunHaar N = 0 := by
  -- the centre turns the character by a root of unity
  have h1 : ∫ g, (quark N).char g ∂sunHaar N = root N * ∫ g, (quark N).char g ∂sunHaar N := by
    rw [← integral_const_mul]
    conv_lhs => rw [← integral_mul_left_eq_self (μ := sunHaar N) (fun g => (quark N).char g) (centre N)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by simp only [char_centre nality_quark, pow_one])
  have h2 : ∫ g, (quark N).char g ∂sunHaar N = 0 := by
    have h3 : (1 - root N) * ∫ g, (quark N).char g ∂sunHaar N = 0 := by linear_combination h1
    refine (mul_eq_zero.1 h3).resolve_left fun h4 => ?_
    have h5 := (root_primitive (N := N)).pow_inj (i := 1) (j := 0) (by omega) (by omega) (by rw [pow_one, pow_zero]; linear_combination -h4)
    omega
  have h4 : ∫ g, qt N g ∂sunHaar N = (∫ g, (quark N).char g ∂sunHaar N).re := by
    have := Complex.reCLM.integral_comp_comm (icc (quark N).continuous_char)
    exact this
  rw [h4, h2, Complex.zero_re]

/-- **Every weight that is a class function multiplies the quark by one number**, `⟨Re tr U⟩/N`. -/
theorem letter_class {w : C(SUN N, ℝ)} (hc : ∀ g h, w (g * h * g⁻¹) = w h) (hi : ∀ g, w g⁻¹ = w g) (a b : SUN N) :
    ∫ g, w g * qt N (a * g * b) ∂sunHaar N = (∫ g, w g * qt N g ∂sunHaar N) / N * qt N (a * b) := by
  set r := quark N
  have cw : Continuous fun g : SUN N => ((w g : ℝ) : ℂ) := Complex.continuous_ofReal.comp w.continuous
  have c1 : ∀ x : SUN N, Continuous fun g => (w g : ℂ) * r.char (g * x) := fun x => cw.mul (r.continuous_char.comp (continuous_id.mul continuous_const))
  -- average over the conjugations
  have h1 : ∀ x h : SUN N, ∫ g, (w g : ℂ) * r.char (g * x) ∂sunHaar N = ∫ g, (w g : ℂ) * r.char (h * g * h⁻¹ * x) ∂sunHaar N := fun x h => by
    rw [← integral_mul_left_eq_self (μ := sunHaar N) (fun g => (w g : ℂ) * r.char (g * x)) h, ← integral_mul_right_eq_self (μ := sunHaar N) (fun g => (w (h * g) : ℂ) * r.char (h * g * x)) h⁻¹]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [← mul_assoc]; rw [hc]
  have h2 : ∀ x : SUN N, ∫ g, (w g : ℂ) * r.char (g * x) ∂sunHaar N = (∫ g, (w g : ℂ) * r.char g ∂sunHaar N) / N * r.char x := fun x => by
    have c2 : Continuous fun q : SUN N × SUN N => (w q.2 : ℂ) * r.char (q.1 * q.2 * q.1⁻¹ * x) :=
      (cw.comp continuous_snd).mul (r.continuous_char.comp (((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_const))
    calc ∫ g, (w g : ℂ) * r.char (g * x) ∂sunHaar N = ∫ h, ∫ g, (w g : ℂ) * r.char (h * g * h⁻¹ * x) ∂sunHaar N ∂sunHaar N := by
          simp only [← h1 x, integral_const, probReal_univ, one_smul]
      _ = ∫ g, ∫ h, (w g : ℂ) * r.char (h * g * h⁻¹ * x) ∂sunHaar N ∂sunHaar N := integral_integral_swap (c2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      _ = ∫ g, (w g : ℂ) * r.char g * (r.char x / N) ∂sunHaar N := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
          simp only
          rw [integral_const_mul, RH.HeckeCoupling.junction]
          show _ * (_ / (N : ℂ)) = _; ring
      _ = _ := by rw [integral_mul_const]; ring
  -- the number is real
  have h3 : ∫ g, (w g : ℂ) * r.char g ∂sunHaar N = ((∫ g, w g * qt N g ∂sunHaar N : ℝ) : ℂ) := by
    have e1 : ∫ g, (w g : ℂ) * r.char g ∂sunHaar N = ∫ g, (w g : ℂ) * conj (r.char g) ∂sunHaar N := by
      rw [← integral_inv_eq_self (fun g => (w g : ℂ) * r.char g) (sunHaar N)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun g => by simp only [hi]; rw [char_inv])
    have c3 : Continuous fun g : SUN N => (w g : ℂ) * r.char g := cw.mul r.continuous_char
    have c4 : Continuous fun g : SUN N => (w g : ℂ) * conj (r.char g) := cw.mul (Complex.continuous_conj.comp r.continuous_char)
    have e2 : ((∫ g, w g * qt N g ∂sunHaar N : ℝ) : ℂ) = ((∫ g, (w g : ℂ) * r.char g ∂sunHaar N) + ∫ g, (w g : ℂ) * conj (r.char g) ∂sunHaar N) / 2 := by
      rw [← integral_add (icc c3) (icc c4), ← integral_div, ← integral_complex_ofReal]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      simp only
      rw [← mul_add, Complex.add_conj, Complex.ofReal_mul, qt_apply]; push_cast; ring
    rw [e2, ← e1]; ring
  have e : ∀ g, r.char (a * g * b) = r.char (g * (b * a)) := fun g => by rw [mul_assoc, Flux.char_mul_comm, mul_assoc]
  have h4 : ∫ g, w g * qt N (a * g * b) ∂sunHaar N = (∫ g, (w g : ℂ) * r.char (g * (b * a)) ∂sunHaar N).re := by
    have h5 := Complex.reCLM.integral_comp_comm (icc (c1 (b * a)))
    simp only [Complex.reCLM_apply] at h5
    rw [← h5]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only
    rw [Complex.re_ofReal_mul, ← e]; rfl
  rw [h4, h2, h3, Flux.char_mul_comm, qt_apply (a * b)]
  have : (((∫ g, w g * qt N g ∂sunHaar N : ℝ) : ℂ) / (N : ℂ)) = (((∫ g, w g * qt N g ∂sunHaar N) / N : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

/-! ### Wilson's weight -/

/-- `e^{(β/N) Re tr U}`. -/
def ew (N : ℕ) [NeZero N] (β : ℝ) : C(SUN N, ℝ) := ⟨fun g => Real.exp (β / N * qt N g), Real.continuous_exp.comp (continuous_const.mul (qt N).continuous)⟩

/-- Its mean. -/
def Zq (N : ℕ) [NeZero N] (β : ℝ) : ℝ := ∫ g, ew N β g ∂sunHaar N

/-- **Wilson's weight of one link**, normalised to mean 1. -/
def wt (N : ℕ) [NeZero N] (β : ℝ) : C(SUN N, ℝ) := ⟨fun g => ew N β g / Zq N β, (ew N β).continuous.div_const _⟩

variable {β : ℝ}

theorem icr {f : SUN N → ℝ} (hf : Continuous f) : Integrable f (sunHaar N) := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem ew_pos (g : SUN N) : 0 < ew N β g := Real.exp_pos _

theorem exp_plaq (β : ℝ) (g : SUN N) : Real.exp (-(β * plaq N g)) = Real.exp (-β) * ew N β g := by
  show _ = _ * Real.exp _
  rw [← Real.exp_add, plaq_eq]; congr 1; ring

theorem Zq_pos (N : ℕ) [NeZero N] (β : ℝ) : 0 < Zq N β :=
  (ew N β).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun g => (ew_pos g).le) (x := 1) (ew_pos 1).ne'

theorem integral_wt : ∫ g, wt N β g ∂sunHaar N = 1 := by
  show ∫ g, ew N β g / Zq N β ∂sunHaar N = 1
  rw [integral_div]; exact div_self (Zq_pos N β).ne'

theorem wt_conj (g h : SUN N) : wt N β (g * h * g⁻¹) = wt N β h := by
  show Real.exp (β / N * qt N _) / _ = Real.exp (β / N * qt N _) / _
  rw [qt_conj]

theorem wt_inv (g : SUN N) : wt N β g⁻¹ = wt N β g := by
  show Real.exp (β / N * qt N _) / _ = Real.exp (β / N * qt N _) / _
  rw [qt_inv]

/-- **The weight of a quark on one link**: `⟨Re tr U/N⟩`. -/
def quarkLink (N : ℕ) [NeZero N] (β : ℝ) : ℝ := (∫ g, wt N β g * qt N g ∂sunHaar N) / N

/-- **The quark is a letter**, at every coupling. -/
theorem letter_quark (N : ℕ) [NeZero N] (β : ℝ) : Letter (sunHaar N) (wt N β) (qt N) (quarkLink N β) := by
  refine ⟨letter_class wt_conj wt_inv, fun a b => ?_⟩
  have h : ∫ g, wt N β g * qt N (a * g * b) ∂sunHaar N = quarkLink N β * qt N (a * b) := letter_class wt_conj wt_inv a b
  rw [← h, ← integral_inv_eq_self (fun g => wt N β g * qt N (a * g * b)) (sunHaar N)]
  simp only [wt_inv]

/-! ### Its size -/

theorem abs_arg_le (hβ : 0 ≤ β) (g : SUN N) : |β / N * qt N g| ≤ β := by
  have h := N_pos (N := N)
  rw [abs_mul, abs_of_nonneg (div_nonneg hβ h.le)]
  calc β / N * |qt N g| ≤ β / N * N := mul_le_mul_of_nonneg_left (abs_qt_le g) (div_nonneg hβ h.le)
    _ = β := by field_simp

/-- The second order of the weight. -/
def rest (N : ℕ) [NeZero N] (β : ℝ) (g : SUN N) : ℝ := ew N β g - 1 - β / N * qt N g

theorem rest_nonneg (g : SUN N) : 0 ≤ rest N β g := by have := Real.add_one_le_exp (β / N * qt N g); show 0 ≤ Real.exp _ - 1 - _; linarith

theorem rest_le (hβ : 0 ≤ β) (hb : β ≤ 1) (g : SUN N) : rest N β g ≤ (β / N) ^ 2 * qt N g ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le ((abs_arg_le hβ g).trans hb)
  have := (abs_le.1 h).2
  rw [← mul_pow]; exact this

theorem continuous_rest : Continuous (rest N β) := ((ew N β).continuous.sub continuous_const).sub (continuous_const.mul (qt N).continuous)

theorem integral_rest_le (hN : 3 ≤ N) (hβ : 0 ≤ β) (hb : β ≤ 1) : ∫ g, rest N β g ∂sunHaar N ≤ β ^ 2 / (2 * N ^ 2) := by
  have h := integral_mono (icr (continuous_rest (N := N) (β := β))) ((icr ((qt N).continuous.pow 2)).const_mul ((β / N) ^ 2)) (rest_le hβ hb)
  rw [integral_const_mul] at h
  have e : ∫ g, (⇑(qt N) ^ 2) g ∂sunHaar N = 1 / 2 := qt_sq hN
  refine h.trans (le_of_eq ?_)
  have e' : ∫ g, qt N g ^ 2 ∂sunHaar N = 1 / 2 := qt_sq hN
  first | rw [e'] | rw [e]
  have := (N_pos (N := N)).ne'
  field_simp

theorem Zq_eq (hN : 3 ≤ N) : Zq N β = 1 + ∫ g, rest N β g ∂sunHaar N := by
  have e : ∀ g, ew N β g = 1 + β / N * qt N g + rest N β g := fun g => by unfold rest; ring
  have c := (icr (qt N).continuous).const_mul (β / N)
  unfold Zq
  simp only [e]
  have i1 : Integrable (fun g => 1 + β / N * qt N g) (sunHaar N) := (integrable_const _).add c
  rw [integral_add i1 (icr continuous_rest), integral_add (integrable_const _) c, integral_const_mul, qt_mean hN]
  simp

theorem one_le_Zq (hN : 3 ≤ N) : 1 ≤ Zq N β := by
  have h : 0 ≤ ∫ g, rest N β g ∂sunHaar N := integral_nonneg fun g => rest_nonneg g
  rw [Zq_eq hN]; linarith

/-- `N Z quarkLink = β/(2N) + ∫ rest · qt`. -/
theorem quarkLink_eq (hN : 3 ≤ N) : N * Zq N β * quarkLink N β = β / (2 * N) + ∫ g, rest N β g * qt N g ∂sunHaar N := by
  have hZ := (Zq_pos N β).ne'
  have hN0 := (N_pos (N := N)).ne'
  have c1 := (icr ((qt N).continuous.pow 2)).const_mul (β / N)
  have c2 := icr ((continuous_rest (N := N) (β := β)).mul (qt N).continuous)
  have e : ∀ g, ew N β g * qt N g = qt N g + β / N * qt N g ^ 2 + rest N β g * qt N g := fun g => by unfold rest; ring
  have h1 : ∫ g, wt N β g * qt N g ∂sunHaar N = (∫ g, ew N β g * qt N g ∂sunHaar N) / Zq N β := by
    rw [← integral_div]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by show ew N β g / Zq N β * qt N g = _; ring)
  have h2 : ∫ g, ew N β g * qt N g ∂sunHaar N = β / (2 * N) + ∫ g, rest N β g * qt N g ∂sunHaar N := by
    simp only [e]
    have i1 : Integrable (fun g => qt N g + β / N * qt N g ^ 2) (sunHaar N) := (icr (qt N).continuous).add c1
    have i2 : Integrable (fun g => rest N β g * qt N g) (sunHaar N) := c2
    have i3 : Integrable (fun g => β / N * qt N g ^ 2) (sunHaar N) := c1
    rw [integral_add i1 i2, integral_add (icr (qt N).continuous) i3, integral_const_mul, qt_mean hN, qt_sq hN]
    field_simp; ring
  rw [quarkLink, h1, h2]
  field_simp

theorem abs_rest_qt (hN : 3 ≤ N) (hβ : 0 ≤ β) (hb : β ≤ 1) : |∫ g, rest N β g * qt N g ∂sunHaar N| ≤ β ^ 2 / (2 * N) := by
  have hN0 := N_pos (N := N)
  have h1 : |∫ g, rest N β g * qt N g ∂sunHaar N| ≤ ∫ g, N * rest N β g ∂sunHaar N := by
    refine (abs_integral_le_integral_abs).trans (integral_mono (icr (continuous_rest.mul (qt N).continuous).abs) ((icr continuous_rest).const_mul _) fun g => ?_)
    show |rest N β g * qt N g| ≤ N * rest N β g
    rw [abs_mul, abs_of_nonneg (rest_nonneg g), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_qt_le g) (rest_nonneg g)
  rw [integral_const_mul] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left (integral_rest_le hN hβ hb) hN0.le).trans (le_of_eq ?_))
  field_simp

/-- From above: `quarkLink ≤ 3β/(4N²)` for `β ≤ 1/2`. -/
theorem quarkLink_le (hN : 3 ≤ N) (hβ : 0 ≤ β) (hb : β ≤ 1 / 2) : quarkLink N β ≤ 3 * β / (4 * N ^ 2) := by
  have hN0 := N_pos (N := N)
  have h1 := quarkLink_eq (β := β) hN
  have h2 := (abs_le.1 (abs_rest_qt hN hβ (by linarith))).2
  have h3 := one_le_Zq (β := β) hN
  have h4 : N * Zq N β * quarkLink N β ≤ 3 * β / (4 * N) := by
    rw [h1]
    have : β ^ 2 / (2 * N) ≤ β / (4 * N) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_nonneg hβ hN0.le]
    calc β / (2 * N) + ∫ g, rest N β g * qt N g ∂sunHaar N ≤ β / (2 * N) + β / (4 * N) := by linarith
      _ = 3 * β / (4 * N) := by field_simp; ring
  rcases le_or_gt (quarkLink N β) 0 with h0 | h0
  · exact h0.trans (by positivity)
  · have h5 : N * quarkLink N β ≤ 3 * β / (4 * N) := by nlinarith [mul_pos hN0 h0]
    rw [show 3 * β / (4 * (N : ℝ) ^ 2) = 3 * β / (4 * N) / N by field_simp, le_div_iff₀ hN0]; linarith

/-- From below: `β (1 - β) ≤ 2N² Z quarkLink`. -/
theorem quarkLink_ge' (hN : 3 ≤ N) (hβ : 0 ≤ β) (hb : β ≤ 1) : β * (1 - β) / (2 * N ^ 2) ≤ Zq N β * quarkLink N β := by
  have hN0 := N_pos (N := N)
  have h1 := quarkLink_eq (β := β) hN
  have h2 := (abs_le.1 (abs_rest_qt hN hβ hb)).1
  have h4 : β * (1 - β) / (2 * N) ≤ N * (Zq N β * quarkLink N β) := by
    rw [← mul_assoc, h1, show β * (1 - β) / (2 * (N : ℝ)) = β / (2 * N) - β ^ 2 / (2 * N) by ring]; linarith
  rw [show β * (1 - β) / (2 * (N : ℝ) ^ 2) = β * (1 - β) / (2 * N) / N by field_simp, div_le_iff₀ hN0]; linarith

theorem Zq_le_two (hN : 3 ≤ N) (hβ : 0 ≤ β) (hb : β ≤ 1) : Zq N β ≤ 2 := by
  have h := integral_rest_le hN hβ hb
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have : β ^ 2 / (2 * (N : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  rw [Zq_eq hN]; linarith

theorem quarkLink_ge (hN : 3 ≤ N) (hβ : 0 ≤ β) (hb : β ≤ 1 / 2) : β / (8 * N ^ 2) ≤ quarkLink N β := by
  have hN0 := N_pos (N := N)
  have h1 := quarkLink_ge' hN hβ (by linarith)
  have h2 := Zq_le_two hN hβ (by linarith)
  have hZ := Zq_pos N β
  have h3 : β / (4 * N ^ 2) ≤ β * (1 - β) / (2 * N ^ 2) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_nonneg hβ (sq_nonneg (N : ℝ))]
  have h4 : 0 ≤ quarkLink N β := by
    by_contra hno
    have h5 := mul_neg_of_pos_of_neg hZ (not_le.1 hno)
    have h6 : 0 ≤ β / (4 * (N : ℝ) ^ 2) := by positivity
    linarith
  have h5 : Zq N β * quarkLink N β ≤ 2 * quarkLink N β := mul_le_mul_of_nonneg_right h2 h4
  have h6 : β / (8 * (N : ℝ) ^ 2) = β / (4 * N ^ 2) / 2 := by ring
  rw [h6]; linarith

theorem quarkLink_pos (hN : 3 ≤ N) (hβ : 0 < β) (hb : β ≤ 1 / 2) : 0 < quarkLink N β := by
  have hN0 := N_pos (N := N)
  exact (by positivity : 0 < β / (8 * (N : ℝ) ^ 2)).trans_le (quarkLink_ge hN hβ.le hb)

theorem quarkLink_lt_one (hN : 3 ≤ N) (hβ : 0 ≤ β) (hb : β ≤ 1 / 2) : quarkLink N β < 1 := by
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  refine (quarkLink_le hN hβ hb).trans_lt ?_
  rw [div_lt_one (by positivity)]; nlinarith

/-! ### Nothing between the empty link and the quark -/

/-- The projection on the quark and the antiquark. -/
def pq (N : ℕ) [NeZero N] : C(SUN N, ℝ) := ⟨fun g => 2 * N * qt N g, continuous_const.mul (qt N).continuous⟩

theorem cv_letter {w : C(SUN N, ℝ)} {u : ℝ} (h : Letter (sunHaar N) w (qt N) u) (φ : C(SUN N, ℝ)) : cv (sunHaar N) w (cv (sunHaar N) (pq N) φ) = u • cv (sunHaar N) (pq N) φ := by
  ext x
  have e1 : ∀ h' : SUN N, ∫ g, 2 * N * qt N g * φ (g * (h' * x)) ∂sunHaar N = ∫ g, 2 * N * qt N (g * h'⁻¹) * φ (g * x) ∂sunHaar N := fun h' => by
    rw [← integral_mul_right_eq_self (μ := sunHaar N) (fun g => 2 * N * qt N (g * h'⁻¹) * φ (g * x)) h']
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by simp only [mul_inv_cancel_right]; rw [mul_assoc g h' x])
  have c : Continuous fun q : SUN N × SUN N => w q.1 * (2 * N * qt N (q.2 * q.1⁻¹) * φ (q.2 * x)) :=
    (w.continuous.comp continuous_fst).mul ((continuous_const.mul ((qt N).continuous.comp (continuous_snd.mul continuous_fst.inv))).mul (φ.continuous.comp (continuous_snd.mul continuous_const)))
  calc ∫ h', w h' * ∫ g, 2 * N * qt N g * φ (g * (h' * x)) ∂sunHaar N ∂sunHaar N = ∫ h', ∫ g, w h' * (2 * N * qt N (g * h'⁻¹) * φ (g * x)) ∂sunHaar N ∂sunHaar N := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h' => ?_)
        simp only
        rw [e1, integral_const_mul]
    _ = ∫ g, ∫ h', w h' * (2 * N * qt N (g * h'⁻¹) * φ (g * x)) ∂sunHaar N ∂sunHaar N := sw (sunHaar N) (f := fun h' g => w h' * (2 * N * qt N (g * h'⁻¹) * φ (g * x))) c
    _ = ∫ g, u * (2 * N * qt N g * φ (g * x)) ∂sunHaar N := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        simp only
        have h2 := h.step_inv g 1
        simp only [mul_one] at h2
        have e : ∀ h', w h' * (2 * N * qt N (g * h'⁻¹) * φ (g * x)) = w h' * qt N (g * h'⁻¹) * (2 * N * φ (g * x)) := fun h' => by ring
        simp only [e]
        rw [integral_mul_const, h2]; ring
    _ = _ := integral_const_mul _ _

theorem cv_pq (hN : 3 ≤ N) (φ : C(SUN N, ℝ)) : cv (sunHaar N) (pq N) (cv (sunHaar N) (pq N) φ) = cv (sunHaar N) (pq N) φ := by
  have hN0 := (N_pos (N := N)).ne'
  have h : Letter (sunHaar N) (pq N) (qt N) 1 := by
    have h1 : ∀ a b, ∫ g, pq N g * qt N (a * g * b) ∂sunHaar N = 1 * qt N (a * b) := fun a b => by
      have h2 := letter_class (w := pq N) (fun g h => by show 2 * N * qt N _ = 2 * N * qt N _; rw [qt_conj]) (fun g => by show 2 * N * qt N _ = 2 * N * qt N _; rw [qt_inv]) a b
      rw [h2]; congr 1
      have e : ∀ g, pq N g * qt N g = 2 * N * qt N g ^ 2 := fun g => by show 2 * N * qt N g * qt N g = _; ring
      simp only [e]; rw [integral_const_mul, qt_sq hN]; field_simp
    refine ⟨h1, fun a b => ?_⟩
    rw [← h1, ← integral_inv_eq_self (fun g => pq N g * qt N (a * g * b)) (sunHaar N)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    show 2 * N * qt N g * _ = 2 * N * qt N g⁻¹ * _
    rw [qt_inv]
  rw [cv_letter h, one_smul]

/-- **Nothing lies between the empty link and the quark**: for `N ≥ 3` and `0 ≤ β ≤ 1/2` a step contracts every function of mean zero by the quark's weight. -/
theorem one_quark (hN : 3 ≤ N) (hβ : 0 ≤ β) (hb : β ≤ 1 / 2) : One (sunHaar N) (wt N β) (quarkLink N β) := by
  have hN0 := N_pos (N := N)
  have hZ := Zq_pos N β
  have hu : 0 ≤ quarkLink N β := le_trans (by positivity) (quarkLink_ge hN hβ hb)
  refine one_of_letter (sunHaar N) (p := pq N) (a := 1 / Zq N β) (b := β / (2 * N ^ 2) / Zq N β) hu wt_inv (fun g => by show 2 * N * qt N _ = 2 * N * qt N _; rw [qt_inv]) ?_ (cv_pq hN) (cv_letter (letter_quark N β)) ?_
  · show ∫ g, 2 * N * qt N g ∂sunHaar N = 0
    rw [integral_const_mul, qt_mean hN, mul_zero]
  · have e : ∀ g, |wt N β g - 1 / Zq N β - β / (2 * N ^ 2) / Zq N β * pq N g| = rest N β g / Zq N β := fun g => by
      have e1 : wt N β g - 1 / Zq N β - β / (2 * N ^ 2) / Zq N β * pq N g = rest N β g / Zq N β := by
        show ew N β g / Zq N β - 1 / Zq N β - β / (2 * N ^ 2) / Zq N β * (2 * N * qt N g) = (ew N β g - 1 - β / N * qt N g) / Zq N β
        field_simp
      rw [e1, abs_of_nonneg (div_nonneg (rest_nonneg g) hZ.le)]
    simp only [e]
    rw [integral_div, div_le_iff₀ hZ]
    refine (integral_rest_le hN hβ (by linarith)).trans ?_
    have h1 := quarkLink_ge' hN hβ (by linarith)
    refine le_trans ?_ (h1.trans (le_of_eq (mul_comm _ _)))
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith

/-- **At every coupling**, for every `N ≥ 1`: the step contracts mean zero by `1 - e^{-2β}`. -/
theorem one_floor (hβ : 0 ≤ β) : One (sunHaar N) (wt N β) (1 - Real.exp (-(2 * β))) := by
  rw [one_iff]
  intro φ h0
  have hZ := Zq_pos N β
  have hN0 := N_pos (N := N)
  have hZ1 : Zq N β ≤ Real.exp β := by
    have h := integral_mono (icr (ew N β).continuous) (integrable_const (Real.exp β)) fun g => Real.exp_le_exp.2 ((le_abs_self _).trans (abs_arg_le hβ g))
    simpa [Zq] using h
  have hlo : ∀ g, Real.exp (-(2 * β)) ≤ wt N β g := fun g => by
    show _ ≤ ew N β g / Zq N β
    rw [le_div_iff₀ hZ]
    calc Real.exp (-(2 * β)) * Zq N β ≤ Real.exp (-(2 * β)) * Real.exp β := mul_le_mul_of_nonneg_left hZ1 (Real.exp_pos _).le
      _ = Real.exp (-β) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ ew N β g := Real.exp_le_exp.2 (by have := (abs_le.1 (abs_arg_le hβ g)).1; linarith)
  let k : C(SUN N, ℝ) := ⟨fun g => wt N β g - Real.exp (-(2 * β)), (wt N β).continuous.sub continuous_const⟩
  have e : ∀ x, cv (sunHaar N) (wt N β) φ x = cv (sunHaar N) k φ x := fun x => by
    have e1 : ∫ g, φ (g * x) ∂sunHaar N = 0 := by rw [integral_mul_right_eq_self (μ := sunHaar N) (fun g => φ g), h0]
    have cφ : Continuous fun g => φ (g * x) := φ.continuous.comp (continuous_id.mul continuous_const)
    have e3 : cv (sunHaar N) k φ x = ∫ g, (wt N β g * φ (g * x) - Real.exp (-(2 * β)) * φ (g * x)) ∂sunHaar N :=
      integral_congr_ae (Filter.Eventually.of_forall fun g => by show (wt N β g - Real.exp (-(2 * β))) * φ (g * x) = _; ring)
    rw [e3, integral_sub (icr (cc (wt N β) φ x)) ((icr cφ).const_mul _), integral_const_mul, e1, mul_zero, sub_zero, cv_apply]
  simp only [e]
  refine (cv_bound (sunHaar N) k φ).trans (le_of_eq ?_)
  have e2 : ∀ g, |k g| = wt N β g - Real.exp (-(2 * β)) := fun g => abs_of_nonneg (sub_nonneg.2 (hlo g))
  simp only [e2]
  rw [integral_sub (icr (wt N β).continuous) (integrable_const _), integral_wt]
  simp

end RH.ColourOrbits

end
