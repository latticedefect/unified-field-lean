import Vendor.Whole.Jan01.QuarkFirst.QuarkFirst

/-!
# One link of `SU(3)`: the quark is the slowest colour, at every coupling

`RH.ColourOrbits.one_quark` (Dec27) has it for `0 ≤ β ≤ 1/2`: on functions of mean zero one link step contracts by at least `quarkLink N β = ⟨Re tr U/N⟩`. Here for `SU(3)`
it holds at every `β ≥ 0`, with nothing assumed; for `SU(2)` that is `RH.PrimeOrbits.one_su2`.

* `eigen_zero`: an eigenfunction of the step of mean zero, paired with itself and averaged over the frames, is a class function; each colour it has fixes its eigenvalue
  (`conv_Fn`). With an eigenvalue above the quark's it has no colour, so it is zero (`zero_of_L`).
* **`one_quark_su3`**: so on mean zero the step contracts by `quarkLink 3 β`, at every `β ≥ 0`. `quarkLink_mem`: that number is in `[0, 1)`.
* **`first_orbit_su3`**: on every slice of side `L ≥ 4` and at every `β ≥ 0`, a gauge invariant state of mean zero falls by at least `quarkLink⁴` a step of the links, and the
  plaquette in the quark's colour by exactly that.
* **`excited_le_su3`**: with the plaquettes in, every state of the 4D lattice above the vacuum is at most `Λ quarkLink⁴` (`RH.ColourOrbits.excited_le`).

**What it is not.** A gap. `Λ` is the value of the empty slice, and at weak coupling the vacuum itself lies below `Λ quarkLink⁴` (numerics for one plaquette: from `β` between
`5` and `6` on); `RH.ColourOrbits.ratio_of_orbits` says what is still owed. `SU(N)` for `N ≥ 4` is not here: the walk would be on the partitions.

**Triviality check.** `quarkLink 3 β` is the value on the quark itself (`letter_quark`), so the bound cannot be improved.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

noncomputable section

namespace RH.QuarkFirst

open MeasureTheory StatementsV3 RH.TransferOperator RH.ColourOrbits RH.PatchGap Filter Topology
open RH.PrimeOrbits (One GaugeInv Lk steps nrm orbit_floor)
open scoped ComplexConjugate Matrix

/-- A parameter integral of a continuous function is continuous. -/
theorem cont_par {f : Su → Su → ℝ} (hf : Continuous fun p : Su × Su => f p.1 p.2) : Continuous fun x => ∫ y, f x y ∂sunHaar 3 := by
  have h := continuous_parametric_integral_of_continuous (μ := sunHaar 3) (s := Set.univ) (f := f) hf isCompact_univ
  simpa using h

theorem swC {f : Su → Su → ℂ} (hf : Continuous fun p : Su × Su => f p.1 p.2) : ∫ x, ∫ y, f x y ∂sunHaar 3 ∂sunHaar 3 = ∫ y, ∫ x, f x y ∂sunHaar 3 ∂sunHaar 3 :=
  integral_integral_swap (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem swR {f : Su → Su → ℝ} (hf : Continuous fun p : Su × Su => f p.1 p.2) : ∫ x, ∫ y, f x y ∂sunHaar 3 ∂sunHaar 3 = ∫ y, ∫ x, f x y ∂sunHaar 3 ∂sunHaar 3 :=
  integral_integral_swap (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem conj_real (h : Su) (f : Su → ℝ) : ∫ g, f (h * g * h⁻¹) ∂sunHaar 3 = ∫ g, f g ∂sunHaar 3 :=
  (integral_mul_right_eq_self (μ := sunHaar 3) (fun g => f g) h⁻¹ |>.symm ▸ integral_mul_left_eq_self (μ := sunHaar 3) (fun g => f (g * h⁻¹)) h)

section eigen

variable (η : C(Su, ℝ))

/-- An observable paired with its translate. -/
def kr (a : Su) : ℝ := ∫ x, η (a * x) * η x ∂sunHaar 3

theorem continuous_kr : Continuous (kr η) := cont_par (f := fun (a x : Su) => η (a * x) * η x)
  ((η.continuous.comp (continuous_fst.mul continuous_snd)).mul (η.continuous.comp continuous_snd))

/-- The same averaged over the frames. -/
def cr (g : Su) : ℝ := ∫ h, kr η (h * g * h⁻¹) ∂sunHaar 3

theorem cont_frame : Continuous fun p : Su × Su => kr η (p.2 * p.1 * p.2⁻¹) := by
  have h1 : Continuous fun p : Su × Su => p.2⁻¹ := continuous_inv.comp continuous_snd
  have h2 : Continuous fun p : Su × Su => p.2 * p.1 := continuous_snd.mul continuous_fst
  exact (continuous_kr η).comp (h2.mul h1)

theorem continuous_cr : Continuous (cr η) := cont_par (f := fun (g h : Su) => kr η (h * g * h⁻¹)) (cont_frame η)

theorem cr_class (a g : Su) : cr η (a * g * a⁻¹) = cr η g := by
  unfold cr
  rw [← integral_mul_right_eq_self (μ := sunHaar 3) (fun h => kr η (h * g * h⁻¹)) a]
  exact integral_congr_ae (Eventually.of_forall fun h => by show kr η _ = kr η _; congr 1; group)

theorem cl_cr : Cl fun g => (cr η g : ℂ) := cl_real (continuous_cr η) (cr_class η)

variable {β κ : ℝ}

/-- The pairing of an eigenfunction is one. -/
theorem kr_eigen (h : ∀ x, ∫ b, wt 3 β b * η (b * x) ∂sunHaar 3 = κ * η x) (a : Su) : ∫ b, wt 3 β b * kr η (b * a) ∂sunHaar 3 = κ * kr η a := by
  have hc : Continuous fun p : Su × Su => wt 3 β p.1 * (η (p.1 * a * p.2) * η p.2) :=
    ((wt 3 β).continuous.comp continuous_fst).mul ((η.continuous.comp ((continuous_fst.mul continuous_const).mul continuous_snd)).mul (η.continuous.comp continuous_snd))
  calc ∫ b, wt 3 β b * kr η (b * a) ∂sunHaar 3 = ∫ b, ∫ x, wt 3 β b * (η (b * a * x) * η x) ∂sunHaar 3 ∂sunHaar 3 :=
        integral_congr_ae (Eventually.of_forall fun b => (integral_const_mul _ _).symm)
    _ = ∫ x, ∫ b, wt 3 β b * (η (b * a * x) * η x) ∂sunHaar 3 ∂sunHaar 3 := swR (f := fun (b x : Su) => wt 3 β b * (η (b * a * x) * η x)) hc
    _ = ∫ x, κ * (η (a * x) * η x) ∂sunHaar 3 := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show ∫ b, wt 3 β b * (η (b * a * x) * η x) ∂sunHaar 3 = κ * (η (a * x) * η x)
        rw [← mul_assoc κ, ← h (a * x), ← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun b => by show wt 3 β b * (η (b * a * x) * η x) = wt 3 β b * η (b * (a * x)) * η x; rw [mul_assoc b a x]; ring)
    _ = _ := integral_const_mul _ _

attribute [local irreducible] kr

/-- So is its average over the frames. -/
theorem cr_eigen (h : ∀ x, ∫ b, wt 3 β b * η (b * x) ∂sunHaar 3 = κ * η x) (g : Su) : ∫ b, wt 3 β b * cr η (b * g) ∂sunHaar 3 = κ * cr η g := by
  have hc : Continuous fun p : Su × Su => wt 3 β p.1 * kr η (p.2 * (p.1 * g) * p.2⁻¹) := by
    have h1 : Continuous fun p : Su × Su => p.2⁻¹ := continuous_inv.comp continuous_snd
    have h2 : Continuous fun p : Su × Su => p.1 * g := continuous_fst.mul continuous_const
    have h3 : Continuous fun p : Su × Su => p.2 * (p.1 * g) := continuous_snd.mul h2
    have h4 : Continuous fun p : Su × Su => kr η (p.2 * (p.1 * g) * p.2⁻¹) := (continuous_kr η).comp (h3.mul h1)
    exact ((wt 3 β).continuous.comp continuous_fst).mul h4
  calc ∫ b, wt 3 β b * cr η (b * g) ∂sunHaar 3 = ∫ b, ∫ h, wt 3 β b * kr η (h * (b * g) * h⁻¹) ∂sunHaar 3 ∂sunHaar 3 :=
        integral_congr_ae (Eventually.of_forall fun b => by
          show wt 3 β b * cr η (b * g) = ∫ h, wt 3 β b * kr η (h * (b * g) * h⁻¹) ∂sunHaar 3
          rw [integral_const_mul]; rfl)
    _ = ∫ h, ∫ b, wt 3 β b * kr η (h * (b * g) * h⁻¹) ∂sunHaar 3 ∂sunHaar 3 := swR (f := fun (b h : Su) => wt 3 β b * kr η (h * (b * g) * h⁻¹)) hc
    _ = ∫ h, κ * kr η (h * g * h⁻¹) ∂sunHaar 3 := by
        refine integral_congr_ae (Eventually.of_forall fun a => ?_)
        show ∫ b, wt 3 β b * kr η (a * (b * g) * a⁻¹) ∂sunHaar 3 = κ * kr η (a * g * a⁻¹)
        rw [← kr_eigen η h (a * g * a⁻¹), ← conj_real a fun b => wt 3 β b * kr η (b * (a * g * a⁻¹))]
        refine integral_congr_ae (Eventually.of_forall fun b => ?_)
        show wt 3 β b * kr η (a * (b * g) * a⁻¹) = wt 3 β (a * b * a⁻¹) * kr η (a * b * a⁻¹ * (a * g * a⁻¹))
        rw [wt_conj]; congr 2; group
    _ = κ * cr η g := by rw [integral_const_mul]; rfl

/-- **Each colour an eigenfunction has fixes its eigenvalue.** -/
theorem colour_eigen (h : ∀ x, ∫ b, wt 3 β b * η (b * x) ∂sunHaar 3 = κ * η x) (p q : ℕ) :
    (κ : ℂ) * L (fun g => (cr η g : ℂ)) p q = L (wc β) p q * L (fun g => (cr η g : ℂ)) p q := by
  set c : Su → ℂ := fun g => (cr η g : ℂ) with hcd
  have hcl : Cl c := cl_cr η
  have hw := cl_wc β
  have e1 : ∀ g, (κ : ℂ) * c g = ∫ b, wc β b * c (b * g) ∂sunHaar 3 := fun g => by
    have := congrArg (fun x : ℝ => (x : ℂ)) (cr_eigen η h g)
    simp only [Complex.ofReal_mul] at this
    rw [hcd]; simp only []
    rw [← this, ← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun b => by show ((wt 3 β b * cr η (b * g) : ℝ) : ℂ) = _; push_cast; rfl)
  have c1 : Continuous fun x : Su × Su => wc β x.2 * c (x.2 * x.1) * Fn p q x.1 :=
    ((hw.cont.comp continuous_snd).mul (hcl.cont.comp (continuous_snd.mul continuous_fst))).mul ((continuous_Fn p q).comp continuous_fst)
  have c2 : Continuous fun x : Su × Su => wc β x.1 * (c x.2 * Fn p q (x.1⁻¹ * x.2)) := by
    have h1 : Continuous fun x : Su × Su => x.1⁻¹ := continuous_inv.comp continuous_fst
    exact (hw.cont.comp continuous_fst).mul ((hcl.cont.comp continuous_snd).mul ((continuous_Fn p q).comp (h1.mul continuous_snd)))
  have hinv : ∀ b, wc β b⁻¹ = wc β b := fun b => by unfold wc; rw [wt_inv]
  calc (κ : ℂ) * L c p q = ∫ g, ∫ b, wc β b * c (b * g) * Fn p q g ∂sunHaar 3 ∂sunHaar 3 := by
        unfold L
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        show (κ : ℂ) * (c g * Fn p q g) = ∫ b, wc β b * c (b * g) * Fn p q g ∂sunHaar 3
        rw [integral_mul_const, ← e1]; ring
    _ = ∫ b, ∫ g, wc β b * c (b * g) * Fn p q g ∂sunHaar 3 ∂sunHaar 3 := swC (f := fun g b => wc β b * c (b * g) * Fn p q g) c1
    _ = ∫ b, ∫ g, wc β b * (c g * Fn p q (b⁻¹ * g)) ∂sunHaar 3 ∂sunHaar 3 := by
        refine integral_congr_ae (Eventually.of_forall fun b => ?_)
        show ∫ g, wc β b * c (b * g) * Fn p q g ∂sunHaar 3 = ∫ g, wc β b * (c g * Fn p q (b⁻¹ * g)) ∂sunHaar 3
        rw [← integral_mul_left_eq_self (μ := sunHaar 3) (fun g => wc β b * (c g * Fn p q (b⁻¹ * g))) b]
        exact integral_congr_ae (Eventually.of_forall fun g => by show wc β b * c (b * g) * Fn p q g = wc β b * (c (b * g) * Fn p q (b⁻¹ * (b * g))); rw [inv_mul_cancel_left]; ring)
    _ = ∫ g, ∫ b, wc β b * (c g * Fn p q (b⁻¹ * g)) ∂sunHaar 3 ∂sunHaar 3 := swC (f := fun b g => wc β b * (c g * Fn p q (b⁻¹ * g))) c2
    _ = ∫ g, L (wc β) p q * (c g * Fn p q g) ∂sunHaar 3 := by
        refine integral_congr_ae (Eventually.of_forall fun g => ?_)
        show ∫ b, wc β b * (c g * Fn p q (b⁻¹ * g)) ∂sunHaar 3 = L (wc β) p q * (c g * Fn p q g)
        have h1 := conv_Fn hw p q g
        rw [← integral_inv_eq_self (fun b => wc β b * Fn p q (b * g)) (sunHaar 3)] at h1
        rw [show L (wc β) p q * (c g * Fn p q g) = c g * (L (wc β) p q * Fn p q g) by ring, ← h1, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun b => by show wc β b * (c g * Fn p q (b⁻¹ * g)) = c g * (wc β b⁻¹ * Fn p q (b⁻¹ * g)); rw [hinv]; ring)
    _ = _ := integral_const_mul _ _

/-- **An eigenfunction of mean zero with an eigenvalue above the quark's is zero.** -/
theorem eigen_zero (hβ : 0 ≤ β) (h : ∀ x, ∫ b, wt 3 β b * η (b * x) ∂sunHaar 3 = κ * η x) (h0 : ∫ x, η x ∂sunHaar 3 = 0) (hκ : quarkLink 3 β < |κ|) (x : Su) : η x = 0 := by
  obtain ⟨a, ha, ha0, haq⟩ := L_weight β hβ
  have hq : a 1 0 = quarkLink 3 β := by rw [← L_quark, ha, Complex.ofReal_re]
  have hL : ∀ p q, L (fun g => (cr η g : ℂ)) p q = 0 := fun p q => by
    by_cases hpq : p = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := hpq
      have hc : Continuous fun z : Su × Su => kr η (z.2 * z.1 * z.2⁻¹) := cont_frame η
      have e1 : ∫ g, cr η g ∂sunHaar 3 = 0 := by
        calc ∫ g, cr η g ∂sunHaar 3 = ∫ h, ∫ g, kr η (h * g * h⁻¹) ∂sunHaar 3 ∂sunHaar 3 := swR (f := fun (g h : Su) => kr η (h * g * h⁻¹)) hc
          _ = ∫ _h : Su, ∫ g, kr η g ∂sunHaar 3 ∂sunHaar 3 := integral_congr_ae (Eventually.of_forall fun a => conj_real a (kr η))
          _ = ∫ g, kr η g ∂sunHaar 3 := by simp
          _ = ∫ x, ∫ g, η (g * x) * η x ∂sunHaar 3 ∂sunHaar 3 := by
              unfold kr
              exact swR (f := fun (g x : Su) => η (g * x) * η x)
                ((η.continuous.comp (continuous_fst.mul continuous_snd)).mul (η.continuous.comp continuous_snd))
          _ = ∫ _x : Su, (0 : ℝ) ∂sunHaar 3 := by
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              show ∫ g, η (g * x) * η x ∂sunHaar 3 = 0
              rw [integral_mul_const, integral_mul_right_eq_self (μ := sunHaar 3) (fun g => η g), h0, zero_mul]
          _ = 0 := by simp
      have e2 : L (fun g => (cr η g : ℂ)) 0 0 = ((∫ g, cr η g ∂sunHaar 3 : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]; unfold L
        exact integral_congr_ae (Eventually.of_forall fun g => by show (cr η g : ℂ) * Fn 0 0 g = _; simp [Fn, Fm])
      rw [e2, e1, Complex.ofReal_zero]
    · have h1 := colour_eigen η h p q
      rw [ha] at h1
      have h2 : ((κ : ℂ) - a p q) * L (fun g => (cr η g : ℂ)) p q = 0 := by linear_combination h1
      refine (mul_eq_zero.1 h2).resolve_left fun h3 => ?_
      have h4 : κ = a p q := by exact_mod_cast sub_eq_zero.1 h3
      have h5 := haq p q hpq
      rw [h4, abs_of_nonneg (ha0 p q)] at hκ
      linarith
  have h1 := zero_of_L (cl_cr η) hL 1
  have h2 : cr η 1 = ∫ x, η x ^ 2 ∂sunHaar 3 := by
    have e : ∀ h : Su, kr η (h * 1 * h⁻¹) = ∫ x, η x ^ 2 ∂sunHaar 3 := fun h => by
      rw [mul_one, mul_inv_cancel]; unfold kr
      exact integral_congr_ae (Eventually.of_forall fun x => by show η (1 * x) * η x = η x ^ 2; rw [one_mul, sq])
    unfold cr; simp only [e]; simp
  have h3 : ∫ x, η x ^ 2 ∂sunHaar 3 = 0 := by rw [← h2]; exact_mod_cast h1
  by_contra hne
  exact (((η.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := sunHaar 3) (HasCompactSupport.of_compactSpace _) (fun x => sq_nonneg _) (x := x)
    (pow_ne_zero 2 hne))).ne' h3

end eigen

/-! ## Every state -/

/-- The step of one link as a kernel. -/
def Kq (β : ℝ) : C(Su × Su, ℝ) := ⟨fun p => wt 3 β (p.2 * p.1⁻¹), (wt 3 β).continuous.comp (continuous_snd.mul (continuous_inv.comp continuous_fst))⟩

theorem Kq_symm (β : ℝ) (x y : Su) : Kq β (x, y) = Kq β (y, x) := by
  show wt 3 β (y * x⁻¹) = wt 3 β (x * y⁻¹)
  rw [← wt_inv (x * y⁻¹)]; congr 1; group

theorem act_Kq (β : ℝ) (f : C(Su, ℝ)) (x : Su) : act (sunHaar 3) (Kq β) f x = ∫ b, wt 3 β b * f (b * x) ∂sunHaar 3 := by
  rw [act_apply, ← integral_mul_right_eq_self (μ := sunHaar 3) (fun y => Kq β (x, y) * f y) x]
  refine integral_congr_ae (Eventually.of_forall fun b => ?_)
  show wt 3 β (b * x * x⁻¹) * f (b * x) = _
  rw [mul_inv_cancel_right]

theorem quarkLink_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ quarkLink 3 β := by
  obtain ⟨a, ha, ha0, -⟩ := L_weight β hβ
  rw [← L_quark, ha, Complex.ofReal_re]; exact ha0 1 0

/-- **The quark is the slowest colour on an `SU(3)` link, at every coupling.** On functions of mean zero one link step contracts by `quarkLink 3 β`. -/
theorem one_quark_su3 {β : ℝ} (hβ : 0 ≤ β) : One (sunHaar 3) (wt 3 β) (quarkLink 3 β) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  set u := quarkLink 3 β with hu
  have hu0 : 0 ≤ u := quarkLink_nonneg hβ
  set T := kerOp (sunHaar 3) (Kq β) with hT
  have hs := kerOp_symm (sunHaar 3) (Kq_symm β)
  obtain ⟨ι, -, e, lam, he⟩ := exists_eigenbasis (kerOp_compact (sunHaar 3) (Kq β)) hs
  rw [one_iff]
  intro φ h0
  set f := cls (sunHaar 3) φ with hf
  -- an eigenvector above the quark's value is a constant
  have key : ∀ i, |lam i| ≤ u ∨ inner ℝ (e i) f = 0 := fun i => by
    by_cases hi : |lam i| ≤ u
    · exact Or.inl hi
    · right
      push Not at hi
      have hne : lam i ≠ 0 := fun h => by rw [h, abs_zero] at hi; linarith
      obtain ⟨g, hg, hg'⟩ := exists_continuous_eigen (sunHaar 3) (Kq β) hne (he i)
      have hgx : ∀ x, ∫ b, wt 3 β b * g (b * x) ∂sunHaar 3 = lam i * g x := fun x => by
        rw [← act_Kq, hg']; rfl
      set m := ∫ x, g x ∂sunHaar 3 with hm
      have h1 : m = lam i * m := by
        have h2 := integral_cv (sunHaar 3) (wt 3 β) g
        rw [integral_wt, one_mul] at h2
        have h3 : ∫ x, cv (sunHaar 3) (wt 3 β) g x ∂sunHaar 3 = lam i * m := by
          rw [hm, ← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun x => hgx x)
        rw [← h3, h2]
      let η : C(Su, ℝ) := ⟨fun x => g x - m, g.continuous.sub continuous_const⟩
      have hη0 : ∫ x, η x ∂sunHaar 3 = 0 := by
        show ∫ x, (g x - m) ∂sunHaar 3 = 0
        rw [integral_sub (icr g.continuous) (integrable_const _)]; simp [hm]
      have hη : ∀ x, ∫ b, wt 3 β b * η (b * x) ∂sunHaar 3 = lam i * η x := fun x => by
        have c1 : Continuous fun b => wt 3 β b * g (b * x) := cc (wt 3 β) g x
        have c2 : Continuous fun b => wt 3 β b * m := (wt 3 β).continuous.mul continuous_const
        calc ∫ b, wt 3 β b * η (b * x) ∂sunHaar 3 = ∫ b, (wt 3 β b * g (b * x) - wt 3 β b * m) ∂sunHaar 3 :=
              integral_congr_ae (Eventually.of_forall fun b => by show wt 3 β b * (g (b * x) - m) = _; ring)
          _ = lam i * g x - m := by rw [integral_sub (icr c1) (icr c2), hgx, integral_mul_const, integral_wt, one_mul]
          _ = lam i * η x := by show _ = lam i * (g x - m); rw [mul_sub, ← h1]
      have hz := eigen_zero η hβ hη hη0 hi
      have hgc : ∀ x, g x = m := fun x => sub_eq_zero.1 (hz x)
      rw [← hg, hf, inner_cls]
      simp only [hgc]
      rw [integral_const_mul, h0, mul_zero]
  have hei : ∀ i (g : L2 (sunHaar 3)), inner ℝ (e i) (T g) = lam i * inner ℝ (e i) g := fun i g => by
    have h : inner ℝ (T (e i)) g = inner ℝ (e i) (T g) := hs (e i) g
    rw [← h, he, real_inner_smul_left]
  have hnorm : ∀ g : L2 (sunHaar 3), HasSum (fun i => inner ℝ (e i) g ^ 2) (‖g‖ ^ 2) := fun g => by
    have h := e.hasSum_inner_mul_inner g g
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun i => ?_
    rw [real_inner_comm (e i) g]; ring
  have hTn : ‖T f‖ ^ 2 ≤ u ^ 2 * ‖f‖ ^ 2 := by
    refine hasSum_le (fun i => ?_) (hnorm (T f)) ((hnorm f).mul_left _)
    rw [hei, mul_pow]
    rcases key i with h | h
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    · rw [h]; simp
  have n1 : ∀ g : C(Su, ℝ), ‖cls (sunHaar 3) g‖ ^ 2 = ∫ x, g x ^ 2 ∂sunHaar 3 := fun g => by
    rw [← real_inner_self_eq_norm_sq, inner_cls]; exact integral_congr_ae (Eventually.of_forall fun x => by show g x * g x = g x ^ 2; ring)
  rw [hT, hf, ← cls_act, n1, n1] at hTn
  refine le_trans (le_of_eq ?_) hTn
  exact integral_congr_ae (Eventually.of_forall fun x => by show cv (sunHaar 3) (wt 3 β) φ x ^ 2 = act (sunHaar 3) (Kq β) φ x ^ 2; rw [act_Kq]; rfl)

/-- The quark's number is in `[0, 1)`. -/
theorem quarkLink_mem {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ quarkLink 3 β ∧ quarkLink 3 β < 1 := by
  refine ⟨quarkLink_nonneg hβ, ?_⟩
  have h1 := one_floor (N := 3) hβ (qt 3) (qt_mean le_rfl)
  have h2 : ∀ x, ∫ g, wt 3 β g * qt 3 (g * x) ∂sunHaar 3 = quarkLink 3 β * qt 3 x := fun x => by
    have h : ∫ g, wt 3 β g * qt 3 (1 * g * x) ∂sunHaar 3 = quarkLink 3 β * qt 3 (1 * x) := letter_class wt_conj wt_inv 1 x
    simpa only [one_mul] using h
  simp only [h2, mul_pow] at h1
  rw [integral_const_mul, qt_sq le_rfl] at h1
  have h3 : quarkLink 3 β ^ 2 ≤ (1 - Real.exp (-(2 * β))) ^ 2 := by linarith
  have h4 : 0 ≤ 1 - Real.exp (-(2 * β)) := sub_nonneg.2 (Real.exp_le_one_iff.2 (by linarith))
  have h5 := (pow_le_pow_iff_left₀ (quarkLink_nonneg hβ) h4 two_ne_zero).1 h3
  have := Real.exp_pos (-(2 * β))
  linarith

/-! ## On the lattice -/

/-- **The lightest orbit of `SU(3)` has four quark links, at every coupling**, on every slice of side `L ≥ 4`: a gauge invariant state of mean zero falls by at least
`quarkLink 3 β ^ 4` a step of the links, and one plaquette in the quark's colour by exactly that. -/
theorem first_orbit_su3 {L : ℕ} [NeZero L] (hL : 4 ≤ L) {β : ℝ} (hβ : 0 ≤ β) :
    (∀ f : C(Lk L → SUN 3, ℝ), GaugeInv f → ∫ z, f z ∂pr (sunHaar 3) (Lk L) = 0 →
      nrm (sunHaar 3) (steps (sunHaar 3) (wt 3 β) Finset.univ.toList f) ≤ (quarkLink 3 β ^ 4) ^ 2 * nrm (sunHaar 3) f) ∧
    ∃ f : C(Lk L → SUN 3, ℝ), GaugeInv f ∧ ∫ z, f z ∂pr (sunHaar 3) (Lk L) = 0 ∧ 0 < nrm (sunHaar 3) f ∧
      steps (sunHaar 3) (wt 3 β) Finset.univ.toList f = quarkLink 3 β ^ 4 • f :=
  ⟨fun _ hg h0 => orbit_floor hL integral_wt (quarkLink_mem hβ).1 (quarkLink_mem hβ).2.le (one_quark_su3 hβ) hg h0, _,
    RH.PrimeOrbits.plaq_loop (by omega) integral_wt (letter_quark 3 β) (quarkLink_mem hβ).2.ne qt_conj qt_one_ne 0 (show (0 : Fin 3) ≠ 1 by decide)⟩

/-- **Every state of the 4D `SU(3)` lattice above the vacuum is at most `Λ quarkLink⁴`**, at every coupling, with the plaquettes in, in every volume `L ≥ 4`. -/
theorem excited_le_su3 {L : ℕ} [NeZero L] (hL : 4 ≤ L) {β : ℝ} (hβ : 0 ≤ β) {l0 l1 : ℝ} (h1 : 0 < l1) (h10 : l1 ≤ l0) {ω f : C(SliceConfig 3 L, ℝ)}
    (hω : act (sliceHaar 3 L) (transferKernel 3 L β) ω = l0 • ω) (hf : act (sliceHaar 3 L) (transferKernel 3 L β) f = l1 • f)
    (ho : ∫ U, ω U * f U ∂sliceHaar 3 L = 0) (nω : 0 < ∫ U, ω U ^ 2 ∂sliceHaar 3 L) (nf : 0 < ∫ U, f U ^ 2 ∂sliceHaar 3 L) : l1 ≤ top 3 L β * quarkLink 3 β ^ 4 :=
  excited_le hL hβ (one_quark_su3 hβ) (quarkLink_mem hβ).1 (quarkLink_mem hβ).2.le h1 h10 hω hf ho nω nf

end RH.QuarkFirst

#print axioms RH.QuarkFirst.trace_step
#print axioms RH.QuarkFirst.conj_of_trace
#print axioms RH.QuarkFirst.zero_of_L
#print axioms RH.QuarkFirst.one_quark_su3
#print axioms RH.QuarkFirst.quarkLink_mem
#print axioms RH.QuarkFirst.first_orbit_su3
#print axioms RH.QuarkFirst.excited_le_su3
