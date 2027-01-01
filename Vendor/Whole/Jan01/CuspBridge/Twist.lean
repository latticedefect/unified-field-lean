import Vendor.Whole.Jan01.CuspBridge.TwistChar
import Vendor.Whole.Jan01.CuspBridge.TwistNorm

/-!
# The cusp bridge, part B4: the twist of OpenAI's `Atlas.Cusp.spectral`, for gln's cuspidal representations

Tom, 2027-01-01: "do the bridge" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4).

OpenAI's `Atlas.Cusp.spectral` embeds `π` into `L²(A.space)` on the quotient `A.Space = G / A.center`, where `A.center` is the
rational points times the split centre (`A.Scalar z a`, `a > 0`), after a twist `‖g‖ ^ (i t)` by the idèle norm `A.norm`.
gln's cusp forms are left invariant only under `GL_n(F)`; on the centre they carry a character. This file proves that the twist
removes it. For every number field `F`, `C : Completions F`, gln `π : CuspidalRep F`, `A : Atlas C π.n` with `A.Sound`, with no
hypothesis:

* **The split scalars.** `Z A hA x` (`x : ℝ`) is OpenAI's split scalar at `a = exp x`, a continuous homomorphism
  `ℝ → MGL n (Adeles C)` (`Z_add`, `continuous_Z`, `Scalar_Z`), and a split scalar is determined by `a` (`scalar_unique`).
* **The central character on the split scalars is `a ^ (i t₀)`** (`split_char`): one real `t₀` with
  `φ (glEquiv z * g) = a ^ (i t₀) · φ g` for every `φ ∈ π.vectors`, `a > 0`, `A.Scalar z a`. Continuity in `a` comes from
  `IsCuspForm.cont`, unitarity from `norm_char_eq_one`, the form from `exists_eq_exp_I_mul` (`TwistChar.lean`).
* **The twist.** `twist A t φ g = A.norm g ^ (i t) · φ (glEquiv g)`. With `t = −t₀ / (n · [F : ℚ])`:
  `twist_invariant`: `twist A t φ (h * g) = twist A t φ g` for every `h ∈ A.center` (rational points by `IsCuspForm.inv` and the
  product formula `norm_rational`, split scalars by `split_char` and `norm_scalar`).
* **The descent** (`twist_descends`): for every `φ ∈ π.vectors` a function `f : A.Space → ℂ` with
  `f (A.project g) = twist A t φ g`, and (`descend_translate`) the equivariance of OpenAI's `spectral` clause, pointwise:
  `A.norm g ^ (i t) · f_{φ(· g)} x = f_φ (g⁻¹ • x)`, where `φ(· g)` is gln's right translate (in `π.vectors`, `translate_mem`).

Not here: the `L²` closure, `Cusp.unitary`, `Cusp.irred`, the isometry `T` into `Lp ℂ 2 A.space` and cuspidality of its image
(the rest of part B4, blocked on tying `A.space` to `A.haar`, see the plan).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge

open NumberField IsDedekindDomain Filter Topology Function Set
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open RH.GLnGalois.RamanujanSelberg RH.GLnGalois.GeneralLinearForms.MainStatements₂
open scoped RestrictedProduct

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

/-! ## 1. The split scalars, continuously -/

section Split

variable (A : Atlas C n) (hA : A.Sound)
include hA

lemma exists_axis_eq (w : InfinitePlace F) (a : ℝ) : ∃ y, A.axis w y = a := by
  rcases hA.range w with ⟨-, hr⟩ | ⟨-, hs⟩
  · have : (a : ℂ) ∈ range (A.axis w) := hr ▸ mem_range_self a
    exact this
  · exact hs a

/-- The real number `a` inside `C.K w`, read through OpenAI's axis. -/
def ι (w : InfinitePlace F) (a : ℝ) : C.K (Place.infinite w) := (exists_axis_eq A hA w a).choose

lemma axis_ι (w : InfinitePlace F) (a : ℝ) : A.axis w (ι A hA w a) = a := (exists_axis_eq A hA w a).choose_spec

lemma ι_mul (w : InfinitePlace F) (a b : ℝ) : ι A hA w (a * b) = ι A hA w a * ι A hA w b :=
  (A.axis w).injective (by rw [map_mul, axis_ι, axis_ι, axis_ι, Complex.ofReal_mul])

lemma ι_one (w : InfinitePlace F) : ι A hA w 1 = 1 :=
  (A.axis w).injective (by rw [map_one, axis_ι, Complex.ofReal_one])

lemma continuous_ι (w : InfinitePlace F) : Continuous (ι A hA w) := by
  refine Isometry.continuous (Isometry.of_dist_eq fun a b => ?_)
  rw [← (hA.axis w).dist_eq, axis_ι, axis_ι, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
    Real.dist_eq, Real.norm_eq_abs]

/-- The components of the split scalar: `1` at the finite places, `a` at the infinite places. -/
def scal (a : ℝ) : (v : Place F) → C.K v
  | .finite _ => 1
  | .infinite w => ι A hA w a

/-- The split scalar `a`, as an adèle, in the restricted product over the trivial filter. -/
def Xtop (a : ℝ) : Πʳ v : Place F, [C.K v, C.ring v]_[⊤] :=
  ⟨scal A hA a, by
    rw [eventually_top]
    rintro (v | w)
    · exact Subring.one_mem _
    · exact Subring.mem_top _⟩

/-- The split scalar `a`, as an adèle. -/
def X (a : ℝ) : Adeles C := RestrictedProduct.inclusion _ _ le_top (Xtop A hA a)

lemma X_apply (a : ℝ) (v : Place F) : X A hA a v = scal A hA a v := rfl

lemma continuous_X : Continuous (X A hA) := by
  refine (RestrictedProduct.continuous_inclusion le_top).comp ?_
  rw [RestrictedProduct.continuous_rng_of_top]
  refine continuous_pi fun v => ?_
  rcases v with v | w
  · exact continuous_const
  · exact continuous_ι A hA w

lemma X_mul (a b : ℝ) : X A hA (a * b) = X A hA a * X A hA b := by
  refine RestrictedProduct.ext _ _ fun v => ?_
  rcases v with v | w
  · exact (mul_one 1).symm
  · exact ι_mul A hA w a b

lemma X_one : X A hA 1 = 1 := by
  refine RestrictedProduct.ext _ _ fun v => ?_
  rcases v with v | w
  · rfl
  · exact ι_one A hA w

/-- The split scalar `exp x` as a unit of the adèles. -/
def U (x : ℝ) : (Adeles C)ˣ where
  val := X A hA (Real.exp x)
  inv := X A hA (Real.exp (-x))
  val_inv := by rw [← X_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, X_one]
  inv_val := by rw [← X_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, X_one]

lemma U_add (x y : ℝ) : U A hA (x + y) = U A hA x * U A hA y :=
  Units.ext (by change X A hA _ = X A hA _ * X A hA _; rw [Real.exp_add, X_mul])

/-- **OpenAI's split scalar at `a = exp x`.** -/
def Z (x : ℝ) : MGL n (Adeles C) := Matrix.GeneralLinearGroup.scalar (Fin n) (U A hA x)

lemma Z_val (x : ℝ) : (Z A hA x).val = Matrix.diagonal fun _ => X A hA (Real.exp x) := by
  rw [Z, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]; rfl

lemma Z_add (x y : ℝ) : (Z A hA (x + y) : MGL n (Adeles C)) = Z A hA x * Z A hA y := by
  rw [Z, U_add, map_mul]; rfl

lemma Z_zero : (Z A hA 0 : MGL n (Adeles C)) = 1 := by
  have h := Z_add (n := n) A hA 0 0
  rw [add_zero] at h
  exact (mul_eq_left.1 h.symm)

lemma Z_neg (x : ℝ) : (Z A hA x : MGL n (Adeles C))⁻¹ = Z A hA (-x) := by
  rw [inv_eq_iff_mul_eq_one, ← Z_add, add_neg_cancel, Z_zero]

lemma continuous_Z : Continuous (Z (n := n) A hA) := by
  rw [Units.continuous_iff]
  refine ⟨?_, ?_⟩
  · have : (Units.val ∘ Z (n := n) A hA) = fun x => Matrix.diagonal fun _ => X A hA (Real.exp x) :=
      funext fun x => Z_val A hA x
    rw [this]
    exact Continuous.matrix_diagonal (continuous_pi fun _ => (continuous_X A hA).comp Real.continuous_exp)
  · have : (fun x => ((Z (n := n) A hA x)⁻¹ : MGL n (Adeles C)).val) =
        fun x => Matrix.diagonal fun _ => X A hA (Real.exp (-x)) :=
      funext fun x => by rw [Z_neg, Z_val]
    rw [this]
    exact Continuous.matrix_diagonal
      (continuous_pi fun _ => (continuous_X A hA).comp (Real.continuous_exp.comp continuous_neg))

lemma Z_entry (x : ℝ) (i j : Fin n) (v : Place F) :
    (Z A hA x).val i j v = if i = j then scal A hA (Real.exp x) v else 0 := by
  rw [Z_val, Matrix.diagonal_apply]
  split_ifs <;> rfl

/-- `Z x` is OpenAI's split scalar at `exp x`. -/
theorem Scalar_Z (x : ℝ) : A.Scalar (Z A hA x) (Real.exp x) := by
  refine ⟨fun v => Matrix.GeneralLinearGroup.ext fun i j => ?_, fun w i j => ?_⟩
  · change (Z A hA x).val i j (Place.finite v) = (1 : Matrix (Fin n) (Fin n) _) i j
    rw [Z_entry, Matrix.one_apply]
    split_ifs <;> rfl
  · change A.axis w ((Z A hA x).val i j (Place.infinite w)) = _
    rw [Z_entry]
    split_ifs
    · exact axis_ι A hA w _
    · simp

/-- **A split scalar is determined by `a`.** -/
theorem scalar_unique {z z' : MGL n (Adeles C)} {a : ℝ} (hz : A.Scalar z a) (hz' : A.Scalar z' a) :
    z = z' := by
  refine Matrix.GeneralLinearGroup.ext fun i j => RestrictedProduct.ext _ _ fun v => ?_
  rcases v with v | w
  · have h1 := congrArg (fun m : MGL n (C.K (Place.finite v)) => m.val i j) (hz.1 v)
    have h2 := congrArg (fun m : MGL n (C.K (Place.finite v)) => m.val i j) (hz'.1 v)
    exact h1.trans h2.symm
  · exact (A.axis w).injective ((hz.2 w i j).trans (hz'.2 w i j).symm)

end Split

/-! ## 2. The central character on the split scalars -/

section Char

variable {A : Atlas C n}

/-- A split scalar goes to one of gln's block scalars. -/
lemma glEquiv_eq_bsd (hA : A.Sound) (hn : 0 < n) {z : MGL n (Adeles C)} {a : ℝ} (hz : A.Scalar z a) :
    ∃ u : (Ad F)ˣ, glEquiv C n z = blockScalarDiagonal n u := by
  obtain ⟨u, hu⟩ := eq_scalar_of_forall (glEquiv C n z) ⟨0, hn⟩ fun i j => by
    rw [glEquiv_apply, glEquiv_apply, scalar_of_Scalar A hA hz ⟨0, hn⟩ i j]
    split_ifs <;> simp
  refine ⟨u, Units.ext ?_⟩
  rw [hu, bsd_val, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]

lemma char_transfer (π : CuspidalRep F) {φ₀ φ : G F π.n → ℂ} (h₀ : φ₀ ∈ π.vectors) (hφ : φ ∈ π.vectors)
    {h : G F π.n} (hh : ∃ u, h = blockScalarDiagonal π.n u) {c : ℂ} (hc : ∀ g, φ₀ (h * g) = c * φ₀ g) :
    ∀ g, φ (h * g) = c * φ g := by
  obtain ⟨u, rfl⟩ := hh
  exact char_common π h₀ hφ hc

/-- **The central character of a gln cuspidal representation on OpenAI's split scalars is `a ↦ a ^ (i t₀)`.** -/
theorem split_char (π : CuspidalRep F) (A : Atlas C π.n) (hA : A.Sound) :
    ∃ t₀ : ℝ, ∀ φ ∈ π.vectors, ∀ a : ℝ, 0 < a → ∀ z, A.Scalar z a → ∀ g,
      φ (glEquiv C π.n z * g) = (a : ℂ) ^ (Complex.I * t₀) * φ g := by
  obtain ⟨φ₀, h₀⟩ := π.nonempty
  have hcf := isCuspForm_of_mem π h₀
  obtain ⟨g₀, hg₀⟩ := exists_ne_zero hcf
  have hbsd : ∀ x, ∃ u, glEquiv C π.n (Z A hA x) = blockScalarDiagonal π.n u :=
    fun x => glEquiv_eq_bsd hA π.pos (Scalar_Z A hA x)
  set χ : ℝ → ℂ := fun x => φ₀ (glEquiv C π.n (Z A hA x) * g₀) / φ₀ g₀ with hχ
  have hχg : ∀ x g, φ₀ (glEquiv C π.n (Z A hA x) * g) = χ x * φ₀ g := by
    intro x g
    obtain ⟨u, hu⟩ := hbsd x
    obtain ⟨c, hc⟩ := hcf.cen u
    rw [← hu] at hc
    have : χ x = c := by rw [hχ]; simp only; rw [hc, mul_div_assoc, div_self hg₀, mul_one]
    rw [this, hc]
  have hcont : Continuous χ :=
    (hcf.cont.comp (((glEquiv C π.n).continuous.comp (continuous_Z A hA)).mul continuous_const)).div_const _
  have h0 : χ 0 = 1 := by
    rw [hχ]; simp only; rw [Z_zero, map_one, one_mul, div_self hg₀]
  have hadd : ∀ x y, χ (x + y) = χ x * χ y := by
    intro x y
    have h := hχg (x + y) g₀
    rw [Z_add, map_mul, mul_assoc, hχg, hχg, ← mul_assoc] at h
    exact (mul_right_cancel₀ hg₀ h).symm
  have hnorm : ∀ x, ‖χ x‖ = 1 := by
    intro x
    obtain ⟨u, hu⟩ := hbsd x
    exact norm_char_eq_one hcf (z := u) fun g => by rw [← hu]; exact hχg x g
  obtain ⟨t₀, ht₀⟩ := exists_eq_exp_I_mul hcont h0 hadd hnorm
  refine ⟨t₀, fun φ hφ a ha z hz g => ?_⟩
  have hzZ : z = Z A hA (Real.log a) :=
    scalar_unique A hA hz (by simpa [Real.exp_log ha] using Scalar_Z A hA (Real.log a))
  subst hzZ
  rw [char_transfer π h₀ hφ (hbsd _) (hχg _) g, ht₀, cpow_eq_exp_log ha]
  ring_nf

end Char

/-! ## 3. The twist and its descent to `A.Space` -/

section Twist

variable (A : Atlas C n)

/-- **The twist** `g ↦ ‖g‖ ^ (i t) · φ (glEquiv g)` of a function on gln's `GL_n(𝔸)`. -/
def twist (t : ℝ) (φ : G F n → ℂ) (g : MGL n (Adeles C)) : ℂ :=
  (A.norm g : ℂ) ^ (Complex.I * t) * φ (glEquiv C n g)

lemma norm_cpow_mul (hA : A.Sound) (g h : MGL n (Adeles C)) (w : ℂ) :
    (A.norm (g * h) : ℂ) ^ w = (A.norm g : ℂ) ^ w * (A.norm h : ℂ) ^ w := by
  rw [anorm_mul A hA, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (anorm_pos A hA g).le (anorm_pos A hA h).le]

/-- Twisting commutes with right translation, up to the factor `‖g‖ ^ (i t)`. -/
theorem twist_translate (hA : A.Sound) (t : ℝ) (φ : G F n → ℂ) (g h : MGL n (Adeles C)) :
    (A.norm g : ℂ) ^ (Complex.I * t) * twist A t (fun k => φ (k * glEquiv C n g)) h = twist A t φ (h * g) := by
  simp only [twist, norm_cpow_mul A hA, map_mul]
  ring

end Twist

/-- **The twist kills the central character: it is invariant under OpenAI's whole centre.** -/
theorem twist_invariant (π : CuspidalRep F) (A : Atlas C π.n) (hA : A.Sound) :
    ∃ t : ℝ, ∀ φ ∈ π.vectors, ∀ h ∈ A.center, ∀ g, twist A t φ (h * g) = twist A t φ g := by
  obtain ⟨t₀, ht₀⟩ := split_char π A hA
  set m : ℕ := π.n * Module.finrank ℚ F with hm
  have hm0 : (m : ℝ) ≠ 0 := by
    have : 0 < m := Nat.mul_pos π.pos Module.finrank_pos
    exact_mod_cast this.ne'
  refine ⟨-t₀ / m, fun φ hφ h hh g => ?_⟩
  obtain ⟨γ, z, a, ha, hz, rfl⟩ := (hA.center h).1 hh
  have hcf := isCuspForm_of_mem π hφ
  -- the rational points
  have hrat : twist A (-t₀ / m) φ (A.rational γ * (z * g)) = twist A (-t₀ / m) φ (z * g) := by
    simp only [twist]
    rw [anorm_mul A hA, norm_rational A hA, one_mul, map_mul, glEquiv_rational C A hA, hcf.inv]
  rw [mul_assoc, hrat]
  -- the split scalars
  simp only [twist]
  rw [anorm_mul A hA, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (anorm_pos A hA z).le (anorm_pos A hA g).le, map_mul, ht₀ φ hφ a ha z hz,
    norm_scalar A hA π.pos ha hz]
  have hpow : 0 < a ^ m := pow_pos ha m
  have key : ((a ^ m : ℝ) : ℂ) ^ (Complex.I * ((-t₀ / m : ℝ) : ℂ)) * (a : ℂ) ^ (Complex.I * t₀) = 1 := by
    rw [cpow_eq_exp_log hpow, cpow_eq_exp_log ha, ← Complex.exp_add, Real.log_pow]
    convert Complex.exp_zero using 2
    push_cast
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0
    field_simp
    ring
  calc ((a ^ m : ℝ) : ℂ) ^ (Complex.I * ((-t₀ / m : ℝ) : ℂ)) * (A.norm g : ℂ) ^ (Complex.I * ((-t₀ / m : ℝ) : ℂ)) *
        ((a : ℂ) ^ (Complex.I * t₀) * φ (glEquiv C π.n g))
      = (((a ^ m : ℝ) : ℂ) ^ (Complex.I * ((-t₀ / m : ℝ) : ℂ)) * (a : ℂ) ^ (Complex.I * t₀)) *
        ((A.norm g : ℂ) ^ (Complex.I * ((-t₀ / m : ℝ) : ℂ)) * φ (glEquiv C π.n g)) := by ring
    _ = _ := by rw [key, one_mul]

section Descent

variable (A : Atlas C n)

/-- A function on `MGL n (Adeles C)` invariant on the left under `A.center`, read on `A.Space`
(OpenAI's convention: `A.project g` is the coset of `g⁻¹`). -/
def descend (ψ : MGL n (Adeles C) → ℂ) (hψ : ∀ h ∈ A.center, ∀ g, ψ (h * g) = ψ g) : A.Space → ℂ :=
  Quotient.lift (fun x => ψ x⁻¹) fun x y hxy => by
    have hxy' : x⁻¹ * y ∈ A.center := QuotientGroup.leftRel_apply.1 hxy
    have h : y⁻¹ = (y⁻¹ * x) * x⁻¹ := by group
    change ψ x⁻¹ = ψ y⁻¹
    rw [h, hψ _ (by simpa using A.center.inv_mem hxy')]

lemma descend_project (ψ : MGL n (Adeles C) → ℂ) (hψ : ∀ h ∈ A.center, ∀ g, ψ (h * g) = ψ g)
    (g : MGL n (Adeles C)) : descend A ψ hψ (A.project g) = ψ g := by
  change ψ g⁻¹⁻¹ = ψ g
  rw [inv_inv]

lemma smul_project (g h : MGL n (Adeles C)) : g⁻¹ • A.project h = A.project (h * g) := by
  rw [Atlas.project, Atlas.project, MulAction.Quotient.smul_mk, mul_inv_rev]
  rfl

end Descent

/-- **B4, the twist: every vector of a gln cuspidal representation, twisted by `‖g‖ ^ (i t)`, descends to OpenAI's
`A.Space`, and the descent intertwines right translation with OpenAI's action in the form of `Atlas.Cusp.spectral`.** -/
theorem twist_descends (π : CuspidalRep F) (A : Atlas C π.n) (hA : A.Sound) :
    ∃ t : ℝ, ∃ f : ∀ φ ∈ π.vectors, A.Space → ℂ,
      (∀ φ (hφ : φ ∈ π.vectors) g, f φ hφ (A.project g) = twist A t φ g) ∧
      (∀ φ (hφ : φ ∈ π.vectors) g x,
        (A.norm g : ℂ) ^ (Complex.I * t) * f (fun k => φ (k * glEquiv C π.n g)) (translate_mem π hφ _) x =
          f φ hφ (g⁻¹ • x)) := by
  obtain ⟨t, ht⟩ := twist_invariant π A hA
  refine ⟨t, fun φ hφ => descend A (twist A t φ) (ht φ hφ), fun φ hφ g => descend_project A _ _ g,
    fun φ hφ g x => ?_⟩
  induction x using QuotientGroup.induction_on with
  | H k =>
    have hk : (k : A.Space) = A.project k⁻¹ := by rw [Atlas.project, inv_inv]
    dsimp only
    rw [hk, smul_project, descend_project, descend_project, twist_translate A hA]

end RH.CuspBridge

#print axioms RH.CuspBridge.scalar_unique
#print axioms RH.CuspBridge.continuous_Z
#print axioms RH.CuspBridge.Scalar_Z
#print axioms RH.CuspBridge.split_char
#print axioms RH.CuspBridge.twist_translate
#print axioms RH.CuspBridge.twist_invariant
#print axioms RH.CuspBridge.twist_descends
