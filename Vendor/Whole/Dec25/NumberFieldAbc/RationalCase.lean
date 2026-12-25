import Vendor.Whole.Dec25.NumberFieldAbc.NumberFieldAbc
import Vendor.Whole.Dec14.AbcRow.AbcHeight
import OAI.NumberTheory.ABC.Effective.Rational.Estimates
import OAI.NumberTheory.ABC.Effective.Rational.Replacement
import OAI.NumberTheory.ABC.Rational.ProbesMain
import OAI.NumberTheory.ABC.Rational.ProbesDimensions
import OAI.NumberTheory.ABC.Rational.Transfer

/-!
# The open step at `ℚ`, and abc over `ℚ` through the number-field pipeline

A test of the shape of the open step `NFProbes`: at the field `ℚ` it holds, by OpenAI's own construction
(`Effective/Rational/Deduction.lean`, `build`): the digit form of the triple `a + b = c` behind `x`
(`exists_record`, `digitForm`), its cheap replacements (`Case.labels`), the probe bounds (`Record.good`,
`Case.cheap_probe`) and the saving at the places of `ℚ` (`Saving.place`). The target height is `log c`
(`RH.AbcRow.exists_triple`: `c ≥ max(|n|, d)`, so `log c ≥ ht x`).

* `FormR.ofForm`: an integer form read over a ring.
* `rat_probes`: the open step at `ℚ`.
* `relativeAbc_rat`: Alpöge's relative inequality at `F = ℚ`, through `relativeInequality_at_point`, `exampleOfData`
  (certificates over `𝓞 ℚ` by integer shadows, `witt_lift_primes` at `ℚ`) and `one_target`.
-/

set_option autoImplicit false

noncomputable section

open Real NumberField Module MvPolynomial Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Rational.Probes
open OAI.NumberTheory.ABC.Effective OAI.NumberTheory.ABC.Effective.Rational
open OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Transcendence.Arith
open Alpoge.AbcStatement

namespace RH.NumberFieldAbc

variable {R : Type} [CommRing R] {σ : Type} {E : ℕ}

/-- An integer form read over a ring. -/
def FormR.ofForm (F0 : Form σ E) (χ : ℤ →+* R) : FormR R σ E where
  g ℓ x := map χ (F0.g ℓ x)
  n := F0.n
  K := F0.K
  deg ℓ x := (Finset.sup_mono (support_map_subset χ (F0.g ℓ x))).trans (F0.deg ℓ x)
  bound := F0.bound

theorem FormR.ofForm_val (F0 : Form σ E) (χ : ℤ →+* R) (y : σ → ℤ) (ℓ : Fin 3) :
    (FormR.ofForm F0 χ).val y ℓ = χ (eval y (F0.a ℓ)) := by
  have hy : (⇑χ ∘ y) = (fun i => (y i : R)) := by
    funext i
    simp
  rw [ringHom_eval, hy, FormR.val]
  congr 1
  simp only [FormR.a, Form.a, map_prod, map_pow]
  rfl

theorem FormR.ofForm_S_apply (F0 : Form σ E) (χ : ℤ →+* R) (ε : ℝ) (T J : ℕ) (z : σ → ℤ)
    (ℓ : Fin 3) (r : (FormR.ofForm F0 χ).Row ε T J) (j : Mon σ J) :
    (FormR.ofForm F0 χ).S ε T J z ℓ r j = χ (F0.S ε T J z ℓ r j) := by
  rw [FormR.S_apply]
  change _ = χ (if r.1 = ℓ then (MvPolynomial.translate z (F0.h ε T J ℓ * monomial r.2.val 1)).coeff j.val else 0)
  split_ifs
  · have hz : (⇑χ ∘ z) = (fun i => (z i : R)) := by
      funext i
      simp
    rw [← coeff_map, map_translate, hz]
    simp only [map_mul, map_monomial, map_one, Form.h, FormR.h, map_prod, map_pow]
    rfl
  · simp

/-- **The open step at `ℚ`**, from OpenAI's construction. -/
theorem rat_probes (ε : ℝ) (s k : ℕ) (x : ℚ) (hb : IsBad ε s k ℚ x) :
    ∃ H, ht x ≤ H ∧ ∀ P : Params, P.s = s → P.k = k → P.H = H → Nonempty (NFData P ε ℚ) := by
  classical
  obtain ⟨a, b, c, ha, hb', hab, hcop, habc, hmax⟩ := RH.AbcRow.exists_triple x hb.ne_zero hb.ne_one
  obtain ⟨t, htc, htab⟩ := reorder ha hb' hab hcop
  have hmax1 : (1 : ℝ) ≤ (max x.num.natAbs x.den : ℕ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by have := x.den_pos; omega)).trans (le_max_right _ _)
  have hht : ht x = Real.log (max x.num.natAbs x.den : ℕ) := RH.AbcRow.absoluteLogHeight_rat x
  have hxH : ht x ≤ t.H := by
    rw [hht, Triple.H, htc]
    exact Real.log_le_log (by linarith) (by exact_mod_cast hmax)
  have hR : t.R = logarithmicRadical x := by
    have h1 : t.a * t.b * t.c = a * b * c := by rw [htab, htc]
    rw [Triple.R, h1, habc]
    exact (RH.AbcRow.logarithmicRadical_rat hb.ne_zero hb.ne_one).symm
  refine ⟨t.H, hxH, fun P hs hk hH => ?_⟩
  have hε100 : 0 ≤ 1 - 100 * ε := by linarith [hb.εle]
  let C : Case :=
    { toParams := P
      ε := ε
      t := t
      εpos := hb.εpos
      εle := hb.εle
      init := hs ▸ hb.init
      H_target := hH
      deficit := by
        rw [hR]
        exact hb.deficit.trans (mul_le_mul_of_nonneg_left hxH hε100) }
  obtain ⟨Rc⟩ := exists_record C.param C.t
  let F0 := digitForm Rc.c
  obtain ⟨z, target, label, cong, cheap⟩ := C.labels Rc
  have good : GoodProbe (C.σ.zeta * C.height none) (C.height none)
      (F0.S C.ε C.T (C.param.J C.T) (z none)) := by
    have h : C.height none = C.T * C.t.H := by rw [← C.H_target]; rfl
    rw [h, target]
    exact Rc.good C.bad C.digit_square_le_degree
  have fits := Probes.fits Rc.c C.digit_square_le_degree
  let χ : ℤ →+* 𝓞 ℚ := Int.castRingHom (𝓞 ℚ)
  let G : FormR (𝓞 ℚ) C.param.Axis C.param.E := FormR.ofForm F0 χ
  have hentry : ∀ (i : P.Label) (l : Fin 3) (r : G.Row ε P.T (Jof P)) (c' : Mon C.param.Axis (Jof P)),
      (((Matrix.diagonal (fun _ : G.Row ε P.T (Jof P) => (1 : 𝓞 ℚ)) * G.S ε P.T (Jof P) (z i) l) r c' :
        𝓞 ℚ) : ℚ) =
        ((F0.S C.ε C.T (C.param.J C.T) (z i) l r c' : ℤ) : ℚ) := by
    intro i l r c'
    rw [diagonal_S_apply, one_mul, FormR.ofForm_S_apply]
    simp [χ]
    rfl
  have hval : ∀ i ℓ, G.val (z i) ℓ = ((eval (z i) (F0.a ℓ) : ℤ) : 𝓞 ℚ) := fun i ℓ =>
    FormR.ofForm_val F0 χ (z i) ℓ
  have hcast : ∀ n : ℤ, (n : 𝓞 ℚ) = 0 → n = 0 := by
    intro n hn
    have : ((n : 𝓞 ℚ) : ℚ) = 0 := by rw [hn]; rfl
    exact_mod_cast this
  refine ⟨{
    σ := C.param.Axis
    E := C.param.E
    G := G
    rs := fun _ => 1
    rs_ne := fun _ => one_ne_zero
    z := z
    label := fun i => ⟨by rw [hval, hval, hval, ← Int.cast_add, (label i).1],
      fun ℓ h => (label i).2 ℓ (hcast _ (by rw [← hval]; exact h))⟩
    axis_bound := by
      refine (axis_le C.param).trans ?_
      change C.k ^ 2 ≤ C.k ^ 3
      exact pow_le_pow_right₀ (NeZero.pos C.k) (by decide)
    z_none := fun j => by
      rw [target]
      change |(Rc.z j : ℝ)| ≤ Real.exp (2 * C.H / C.k)
      rw [C.H_target]
      exact Rc.small C.bad j
    z_some := cheap
    z_congr := fun ℓ j => by
      have h := cong ℓ j
      rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]
    row := C.log_dimension_bound Fintype.card_pos fits.row
    col := C.log_dimension_bound Fintype.card_pos fits.col
    aspect := by
      refine fits.aspect.trans (add_le_add ?_ le_rfl)
      change (C.k : ℝ) ^ 5 ≤ (C.k ^ 6 : ℕ)
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ C.one_le_k (by decide)
    upper := fun i l v r c' => by
      rw [hentry]
      apply place_upper
      rcases i with _ | ℓ
      · exact good.1 l r c'
      · exact C.cheap_probe _ _ (cheap ℓ) l r c'
    saving := by
      obtain ⟨f, hf, h⟩ := good.2.1.place (K := ℚ)
      refine ⟨f, hf.light, ?_, fun v => ?_⟩
      · rw [hf.eq, neg_mul]
      · obtain ⟨l, hl⟩ := h v
        exact ⟨l, fun r c' => by rw [hentry]; exact hl r c'⟩ }⟩

/-- At `ℚ` there is no target case. -/
theorem noCaseAt_rat (x : ℚ) : NoCaseAt x := by
  intro ε s k hb
  obtain ⟨H, hH, hdata⟩ := rat_probes ε s k x hb
  refine ⟨H, hH, fun P hs hk hHP => ?_⟩
  obtain ⟨D⟩ := hdata P hs hk hHP
  obtain ⟨ex⟩ := exampleOfData Line.nonvanishing witt_lift_primes hb.εpos hb.εle (hs ▸ hb.init) D
  exact one_target P ℚ ex

/-- **Alpöge's relative inequality at `F = ℚ`**, through the number-field pipeline: certificates over `𝓞 ℚ` by
integer shadows, Witt-lift primes at `ℚ`, OpenAI's one-target criterion. -/
theorem relativeAbc_rat (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, ∀ x : ℚ, x ≠ 0 → x ≠ 1 →
      ht x ≤ (1 + ε) * logarithmicRadical x + A * (1 + Real.log |(discr ℚ : ℝ)|) := by
  obtain ⟨A, hA⟩ := relativeInequality_at_point ε hε 1
  exact ⟨A, fun x hx0 hx1 => hA ℚ (Module.finrank_self ℚ) x hx0 hx1 (noCaseAt_rat x)⟩

end RH.NumberFieldAbc

#print axioms RH.NumberFieldAbc.rat_probes
#print axioms RH.NumberFieldAbc.relativeAbc_rat
