import OAI.NumberTheory.ABC.Rational.Form
import OAI.NumberTheory.ABC.Witt.Defs

/-!
# OpenAI's factorized forms with coefficients in a ring

OpenAI's `Rational.Form σ E` (`Ports/OpenaiErh/OAI/NumberTheory/ABC/Rational/Form.lean`) has integer coefficients: the
three entries `a ℓ = ∏ₓ (g ℓ x)^(x+1)` are integer polynomials in the digit variables, and the probes `Form.S` are the
Taylor coefficients of `h ℓ · monomial` translated to an integer point. Over a number field `F` the factors are
polynomials with coefficients in `𝓞 F` (an integral basis, cofactors), still evaluated at integer points.

* `FormR R σ E`: the same structure with coefficients in a commutative ring `R`; `FormR.S` its probes, `FormR.val` its
  entries at an integer point, `FormR.IsLabel` the exact sum with three nonzero entries (OpenAI's `IsLabel`).
* `FormR.Row`: the row type is OpenAI's, read off the degree data only (`FormR.toForm` with any integer factors).
* `FormR.shadow lift`: an integer form with the same degree data whose coefficients are integers `lift c`. When
  `(lift c : B) = χ c` for a ring hom `χ : R →+* B`, the shadow's probes and entries reduce to `χ` of `G`'s
  (`S_map_shadow`, `val_shadow`). This is how OpenAI's integer certificate machinery (residuals, splitting) applies to
  forms over `𝓞 F`: at each prime the coefficients are replaced by integer representatives modulo `p ^ s`.
* `S_sub_dvd`: probes at congruent integer points are congruent (OpenAI's `probe_mod`, over `R`).
-/

set_option autoImplicit false

noncomputable section

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.ABC.Rational

namespace RH.NumberFieldAbc

/-- `χ (eval x P) = eval (χ ∘ x) (map χ P)`. -/
theorem ringHom_eval {R B : Type*} [CommRing R] [CommRing B] {σ : Type*} (χ : R →+* B) (x : σ → R)
    (P : MvPolynomial σ R) : χ (eval x P) = eval (χ ∘ x) (map χ P) := by
  rw [eval_map]
  change χ (eval₂ (RingHom.id R) x P) = _
  rw [eval₂_comp_left]
  rfl

variable {R : Type} [CommRing R] {σ : Type} {E : ℕ}

/-- OpenAI's `Form` with coefficients in `R`. -/
structure FormR (R : Type) [CommRing R] (σ : Type) (E : ℕ) where
  /-- Factors, indexed by entry and exponent. -/
  g : Fin 3 → Fin E → MvPolynomial σ R
  /-- Degree budget of each factor. -/
  n : Fin 3 → Fin E → ℕ
  /-- Global degree budget. -/
  K : ℕ
  deg : ∀ ℓ x, (g ℓ x).totalDegree ≤ n ℓ x
  bound : ∀ ℓ, ∑ x, powIdx x * n ℓ x ≤ K

namespace FormR

variable (G : FormR R σ E)

/-- An integer form with the degree data of `G` and the given integer factors. -/
def toForm (g' : Fin 3 → Fin E → MvPolynomial σ ℤ) (hg' : ∀ ℓ x, (g' ℓ x).totalDegree ≤ G.n ℓ x) :
    Form σ E where
  g := g'
  n := G.n
  K := G.K
  deg := hg'
  bound := G.bound

/-- The degree skeleton of `G` (zero integer factors). -/
def skel : Form σ E := G.toForm (fun _ _ => 0) (fun _ _ => by simp)

/-- Row index of the probes: OpenAI's, from the degree data. -/
abbrev Row (ε : ℝ) (T J : ℕ) : Type := G.skel.Row ε T J

/-- Entry `ℓ`. -/
def a (ℓ : Fin 3) : MvPolynomial σ R := ∏ x, G.g ℓ x ^ powIdx x

/-- Product furnishing divisibility savings for one probe block. -/
def h (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) : MvPolynomial σ R := ∏ x, G.g ℓ x ^ quota' ε T J x

/-- Value of entry `ℓ` at an integer point. -/
def val (y : σ → ℤ) (ℓ : Fin 3) : R := eval (fun i => (y i : R)) (G.a ℓ)

/-- OpenAI's `IsLabel` over `R`: an exact sum with three nonzero entries. -/
def IsLabel (y : σ → ℤ) : Prop :=
  G.val y 0 + G.val y 1 = G.val y 2 ∧ ∀ ℓ, G.val y ℓ ≠ 0

/-- Probe at an integer point, supported in the row block `ℓ` (OpenAI's `Form.S`). -/
def S (ε : ℝ) (T J : ℕ) (z : σ → ℤ) (ℓ : Fin 3) : Matrix (G.Row ε T J) (Mon σ J) R :=
  .of fun r j =>
    if r.1 = ℓ then
      (translate (fun i => (z i : R)) (G.h ε T J ℓ * monomial r.2.val 1)).coeff j.val
    else 0

theorem S_apply (ε : ℝ) (T J : ℕ) (z : σ → ℤ) (ℓ : Fin 3) (r : G.Row ε T J) (j : Mon σ J) :
    G.S ε T J z ℓ r j =
      if r.1 = ℓ then
        (translate (fun i => (z i : R)) (G.h ε T J ℓ * monomial r.2.val 1)).coeff j.val
      else 0 := rfl

/-- The probe of block `ℓ` vanishes off the rows of block `ℓ`. -/
theorem S_eq_zero (ε : ℝ) (T J : ℕ) (z : σ → ℤ) {ℓ : Fin 3} {r : G.Row ε T J} (hr : r.1 ≠ ℓ)
    (j : Mon σ J) : G.S ε T J z ℓ r j = 0 := by
  rw [S_apply, if_neg hr]

/-! ## Integer shadows -/

/-- Replace each coefficient `c` by the integer `lift c`. -/
def shadowPoly (lift : R → ℤ) (q : MvPolynomial σ R) : MvPolynomial σ ℤ :=
  ∑ m ∈ q.support, monomial m (lift (coeff m q))

theorem coeff_shadowPoly (lift : R → ℤ) (h0 : lift 0 = 0) (q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    coeff m (shadowPoly lift q) = lift (coeff m q) := by
  classical
  rw [shadowPoly, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm, h0]

theorem totalDegree_shadowPoly_le (lift : R → ℤ) (q : MvPolynomial σ R) :
    (shadowPoly lift q).totalDegree ≤ q.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hm)

theorem map_shadowPoly {B : Type*} [CommRing B] (lift : R → ℤ) (h0 : lift 0 = 0) (χ : R →+* B)
    (hl : ∀ c, ((lift c : ℤ) : B) = χ c) (q : MvPolynomial σ R) :
    map (Int.castRingHom B) (shadowPoly lift q) = map χ q := by
  ext m
  rw [coeff_map, coeff_map, coeff_shadowPoly lift h0, eq_intCast, hl]

/-- The integer shadow of `G`: the same degree data, coefficients replaced by `lift`. -/
def shadow (lift : R → ℤ) : Form σ E :=
  G.toForm (fun ℓ x => shadowPoly lift (G.g ℓ x))
    (fun ℓ x => (totalDegree_shadowPoly_le lift _).trans (G.deg ℓ x))

variable {B : Type*} [CommRing B] (lift : R → ℤ) (h0 : lift 0 = 0) (χ : R →+* B)
  (hl : ∀ c, ((lift c : ℤ) : B) = χ c)
include h0 hl

theorem map_shadow_a (ℓ : Fin 3) :
    map (Int.castRingHom B) ((G.shadow lift).a ℓ) = map χ (G.a ℓ) := by
  simp only [Form.a, FormR.a, map_prod, map_pow]
  exact Finset.prod_congr rfl fun x _ => by
    rw [show (G.shadow lift).g ℓ x = shadowPoly lift (G.g ℓ x) from rfl,
      map_shadowPoly lift h0 χ hl]

theorem map_shadow_h (ε : ℝ) (T J : ℕ) (ℓ : Fin 3) :
    map (Int.castRingHom B) ((G.shadow lift).h ε T J ℓ) = map χ (G.h ε T J ℓ) := by
  simp only [Form.h, FormR.h, map_prod, map_pow]
  exact Finset.prod_congr rfl fun x _ => by
    rw [show (G.shadow lift).g ℓ x = shadowPoly lift (G.g ℓ x) from rfl,
      map_shadowPoly lift h0 χ hl]

/-- The entries of the shadow reduce to `χ` of the entries of `G`. -/
theorem val_shadow (y : σ → ℤ) (ℓ : Fin 3) :
    ((eval y ((G.shadow lift).a ℓ) : ℤ) : B) = χ (G.val y ℓ) := by
  have hy : (⇑(Int.castRingHom B) ∘ y) = (⇑χ ∘ fun i => (y i : R)) := by
    funext i
    simp
  rw [← eq_intCast (Int.castRingHom B), ringHom_eval, map_shadow_a G lift h0 χ hl, val,
    ringHom_eval, hy]

/-- The probes of the shadow reduce to `χ` of the probes of `G`, entry by entry. -/
theorem S_shadow_apply (ε : ℝ) (T J : ℕ) (z : σ → ℤ) (ℓ : Fin 3) (r : G.Row ε T J)
    (j : Mon σ J) :
    (((G.shadow lift).S ε T J z ℓ r j : ℤ) : B) = χ (G.S ε T J z ℓ r j) := by
  rw [FormR.S_apply]
  change (((if r.1 = ℓ then (translate z ((G.shadow lift).h ε T J ℓ * monomial r.2.val 1)).coeff
    j.val else 0 : ℤ)) : B) = _
  split_ifs
  · have hz : (⇑(Int.castRingHom B) ∘ z) = (⇑χ ∘ fun i => (z i : R)) := by
      funext i
      simp
    rw [← eq_intCast (Int.castRingHom B), ← coeff_map, ← coeff_map, map_translate,
      map_translate, hz]
    simp only [map_mul, map_monomial, map_one, map_shadow_h G lift h0 χ hl]
  · simp

/-- The probes of the shadow reduce to `χ` of the probes of `G`. -/
theorem S_map_shadow (ε : ℝ) (T J : ℕ) (z : σ → ℤ) (ℓ : Fin 3) :
    (((G.shadow lift).S ε T J z ℓ).map (Int.castRingHom B) : Matrix (G.Row ε T J) (Mon σ J) B) =
      (G.S ε T J z ℓ).map χ := by
  ext r j
  exact S_shadow_apply G lift h0 χ hl ε T J z ℓ r j

end FormR

/-! ## Congruences -/

/-- An `R`-polynomial takes congruent values at congruent integer points. -/
theorem eval_sub_dvd {y z : σ → ℤ} {m : ℤ} (h : ∀ j, m ∣ y j - z j) (Q : MvPolynomial σ R) :
    (m : R) ∣ eval (fun i => (y i : R)) Q - eval (fun i => (z i : R)) Q := by
  let I : Ideal R := Ideal.span {(m : R)}
  have hq : Ideal.Quotient.mk I (eval (fun i => (y i : R)) Q) =
      Ideal.Quotient.mk I (eval (fun i => (z i : R)) Q) := by
    have hyz : (⇑(Ideal.Quotient.mk I) ∘ fun i => (y i : R)) =
        (⇑(Ideal.Quotient.mk I) ∘ fun i => (z i : R)) := by
      funext i
      apply Ideal.Quotient.eq.mpr
      rw [Ideal.mem_span_singleton, ← Int.cast_sub]
      exact Int.cast_dvd_cast _ _ (h i)
    rw [ringHom_eval, ringHom_eval, hyz]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hq)

/-- Probes at congruent integer points are congruent (OpenAI's `probe_mod` over `R`). -/
theorem FormR.S_sub_dvd (G : FormR R σ E) (ε : ℝ) (T J : ℕ) {y z : σ → ℤ} {m : ℤ}
    (h : ∀ j, m ∣ y j - z j) (ℓ : Fin 3) (r : G.Row ε T J) (c : Mon σ J) :
    (m : R) ∣ G.S ε T J y ℓ r c - G.S ε T J z ℓ r c := by
  rw [FormR.S_apply, FormR.S_apply]
  split_ifs
  · rw [coeff_translate, coeff_translate]
    exact eval_sub_dvd h _
  · simp

end RH.NumberFieldAbc
