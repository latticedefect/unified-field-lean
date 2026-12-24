import Vendor.Whole.Dec23.RotorLeeYang.LeeYang.Solution
import Vendor.Whole.Dec23.RotorLeeYang.RotorDecayProof

/-!
# The rotor theorems of this library and the Lee–Yang statements of the tree

The objects are the same: `Challenge.Z` is `RH.RotorLeeYang.rotorZ` (`Z_eq_rotorZ`), the ball of the Lie norm is `CBall`
(`lieNorm_le_one_iff`), the mean over the sphere is `mean` (`mean_eq`).

* `thm_1_1_b_iff`, `cor_1_5_c_iff`: the hypotheses `LeeYangRotors` and `RotorDecay` are the second part of Theorem 1.1 and
  Corollary 1.5(c), for sites in `Type`; `leeYangRotors_of_solution` and `rotorDecay_of_solution` prove them from this library.
* `thm_4_1_iff`: Theorem 4.1 is the tree's `grace'` in the Lie norm.
* `rotorZ_ne_zero_of_mem_Omega`: Theorem 1.1, first part, for `rotorZ`: every field with `Re h₁ > |Im h_⊥|` at each site.
  The tree's zero-free fields are special cases: those along one direction (`leeYangRotors_of_solution`), and those along two
  components with `‖β‖ < ⅔ Re α` (`tube_ne_zero_of_solution`). `exists_mem_Omega_not_directed` is a field of `Ω` along no real
  direction, so the first part covers fields that `LeeYangRotors` does not mention.
* `hecke_rotor_tube`: hence no zero in the whole tube for rotors on the classes of a genus coupled by a Hecke operator.
* `isingField_eq`, `isingField_ne_zero`, `isingField_zeros`: the tree's circle theorem (`RH.Ruelle.NSpinFull.isingZ`) is about
  spins `±1`, which have one component and are not among the rotors, whose number of components is `m + 2`. In the field variable
  `z = e^{-2h}` it has the form of Theorem 1.1: no zero when every `Re h_x > 0`, and zeros on the imaginary axis.

Why it is here: it gives the statements of the tree's rotor and Ising Lee–Yang theorems one form for every number of components.
-/

set_option autoImplicit false

namespace RH.RotorLeeYang.Joins

open MeasureTheory MvPolynomial RH.HeckeLeeYang RH.Ruelle.NSpinFull

/-! ## The same objects -/

variable {m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- The two partition functions are one. -/
theorem Z_eq_rotorZ (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ) : Challenge.Z J h = rotorZ J h := rfl

/-- The closed unit ball of the Lie norm is the tree's closed Lie ball. -/
theorem lieNorm_le_one_iff (q : Fin (m + 1) → ℂ) : Challenge.lieNorm q ≤ 1 ↔ CBall q := by
  have h : Challenge.lieNorm q ≤ 1 ↔ LeeYang.CBall q := LeeYang.lieNorm_le_one_iff q
  rw [h]; simp only [LeeYang.CBall, CBall, nsq, qq]
  have h1 := LeeYang.norm_Q_le q
  have h2 := norm_nonneg (∑ i, q i ^ 2)
  constructor
  · rintro ⟨h3, h4⟩; exact ⟨by nlinarith, h4⟩
  · rintro ⟨h3, h4⟩; exact ⟨h1.trans h3, h4⟩

/-- The point `(1, s)` over the real sphere. -/
theorem onSphere_eq (s : Rotor m) : (Challenge.onSphere s : Idx m → ℂ) = one1 s := by
  funext o; cases o <;> simp [Challenge.onSphere, one1, emb, spin]

/-- The mean over the sphere. -/
theorem mean_eq (P : MvPolynomial (Idx m) ℂ) : ∫ s, eval (Challenge.onSphere s) P ∂(Challenge.sigma m) = mean P := by
  unfold mean; simp only [onSphere_eq]; rfl

/-! ## The same statements -/

/-- The second part of Theorem 1.1 is `LeeYangRotors`. -/
theorem thm_1_1_b_iff : Challenge.Thm_1_1_b.{0} ↔ LeeYangRotors := Iff.rfl

/-- Corollary 1.5(c) is `RotorDecay`. -/
theorem cor_1_5_c_iff : Challenge.Cor_1_5_c.{0} ↔ RotorDecay := Iff.rfl

/-- `LeeYangRotors` from this library. -/
theorem leeYangRotors_of_solution : LeeYangRotors := Solution.thm_1_1_b

/-- `RotorDecay` from this library. -/
theorem rotorDecay_of_solution : RotorDecay := Solution.cor_1_5_c

/-- Theorem 4.1 is the statement of the tree's `grace'`. -/
theorem thm_4_1_iff : Challenge.Thm_4_1 ↔ ∀ (m N : ℕ) (F : MvPolynomial (Idx m) ℂ), F.IsHomogeneous N →
    (∀ q, CBall q → eval (conePt q) F ≠ 0) → mean F ≠ 0 := by
  constructor
  · intro H m N F hF hz
    rw [← mean_eq]
    exact H m N F hF fun q hq => hz q ((lieNorm_le_one_iff q).1 hq)
  · intro H m N F hF hz
    rw [mean_eq]
    exact H m N F hF fun q hq => hz q ((lieNorm_le_one_iff q).2 hq)

/-- Theorem 4.1 from the tree's `grace'`. -/
theorem thm_4_1_of_grace : Challenge.Thm_4_1 := thm_4_1_iff.2 fun _ _ _ hF hz => grace' hF hz

/-! ## The tree's zero-free fields inside `Ω` -/

/-- **Theorem 1.1, first part, for `rotorZ`**: no zero when the field at each site is in `Ω`. -/
theorem rotorZ_ne_zero_of_mem_Omega {J : V → V → ℝ} (hJs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y)
    {h : V → Fin (m + 2) → ℂ} (hh : ∀ x, h x ∈ Challenge.Omega m) : rotorZ J h ≠ 0 :=
  Solution.thm_1_1_a m V J hJs hJ h hh

/-- The field `(α, 0, …, β, …, 0)` with `‖β‖ < ⅔ Re α` is in `Ω`. -/
theorem two_mem_Omega (k : Fin (m + 1)) {α β : ℂ} (h : ‖β‖ < 2 / 3 * α.re) :
    (fun j : Fin (m + 2) => if j = 0 then α else if j = k.succ then β else 0) ∈ Challenge.Omega m := by
  have h0 := norm_nonneg β
  have h1 : ∑ i : Fin (m + 1), ((if i.succ = 0 then α else if i.succ = k.succ then β else 0 : ℂ)).im ^ 2 = β.im ^ 2 := by
    rw [Finset.sum_eq_single k]
    · simp [Fin.succ_ne_zero]
    · intro i _ hi; simp [Fin.succ_ne_zero, hi]
    · simp
  change Real.sqrt (∑ i : Fin (m + 1), ((if i.succ = 0 then α else if i.succ = k.succ then β else 0 : ℂ)).im ^ 2)
    < ((if (0 : Fin (m + 2)) = 0 then α else _ : ℂ)).re
  rw [h1, Real.sqrt_sq_eq_abs, if_pos rfl]
  have := Complex.abs_im_le_norm β
  linarith

/-- The integral of `tube_ne_zero` is `rotorZ` in the field with components `α` and `β`. -/
theorem rotorZ_two (J : V → V → ℝ) (k : Fin (m + 1)) (α β : V → ℂ) :
    rotorZ J (fun v j => if j = 0 then α v else if j = k.succ then β v else 0) =
      ∫ s, Complex.exp (fieldE J k α β s) ∂spins V m := by
  unfold rotorZ
  congr 1; funext s; congr 1
  unfold fieldE pairE
  congr 1
  · push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs
    · simp
    · rw [spin_dot]; push_cast; ring
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [dotProduct, Fin.sum_univ_succ, Finset.sum_eq_single k]
    · simp [spin, comp, Fin.succ_ne_zero]
    · intro i _ hi; simp [Fin.succ_ne_zero, hi]
    · simp

/-- The tree's `tube_ne_zero` from Theorem 1.1, for symmetric couplings. -/
theorem tube_ne_zero_of_solution {J : V → V → ℝ} (hJs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y) (k : Fin (m + 1))
    {α β : V → ℂ} (h : ∀ v, ‖β v‖ < 2 / 3 * (α v).re) : ∫ s, Complex.exp (fieldE J k α β s) ∂spins V m ≠ 0 := by
  rw [← rotorZ_two]
  exact rotorZ_ne_zero_of_mem_Omega hJs hJ fun v => two_mem_Omega k (h v)

/-- There is a field in `Ω` that is not a complex multiple of a real vector, so it is not one of the fields of
`LeeYangRotors`. -/
theorem exists_mem_Omega_not_directed (m : ℕ) : ∃ h ∈ Challenge.Omega m, ∀ (z : ℂ) (e : Fin (m + 2) → ℝ),
    h ≠ fun j => z * (e j : ℂ) := by
  refine ⟨_, two_mem_Omega (m := m) 0 (α := 1) (β := Complex.I / 2) (by simp; norm_num), fun z e he => ?_⟩
  have h0 : (1 : ℂ) = z * e 0 := by simpa using congrFun he 0
  have h1 : Complex.I / 2 = z * e (Fin.succ 0) := by simpa [Fin.succ_ne_zero] using congrFun he (Fin.succ 0)
  have h2 : Complex.I / 2 * (e 0 : ℂ) = (e (Fin.succ 0) : ℂ) := by rw [h1]; linear_combination (-(e (Fin.succ 0) : ℂ)) * h0
  have h3 : (e 0 : ℝ) = 0 := by have := congrArg Complex.im h2; simpa using this
  rw [h3] at h0; simp at h0

/-- **No zero in the tube for a Hecke operator**: rotors with `m + 2` components on the classes of a genus, coupled by the
exchange fluxes of a reciprocal gluing `B ≥ 0`, with a field in `Ω` at each class. -/
theorem hecke_rotor_tube {n : ℕ} {w : Fin n → ℝ} {B : Fin n → Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (hB : ∀ i j, 0 ≤ B i j)
    (hrec : ∀ i j, w i * B i j = w j * B j i) {β : ℝ} (hβ : 0 ≤ β) {h : Fin n → Fin (m + 2) → ℂ}
    (hh : ∀ i, h i ∈ Challenge.Omega m) : rotorZ (fun i j => β * flux w B i j) h ≠ 0 :=
  rotorZ_ne_zero_of_mem_Omega (fun i j => by rw [flux_symm hrec i j]) (fun i j => mul_nonneg hβ (flux_nonneg hw hB i j)) hh

/-! ## One component: the Ising spins -/

variable {n : ℕ}

/-- The spin at `x` when `S` is the set of the spins `-1`. -/
def sgn (S : Finset (Fin n)) (x : Fin n) : ℂ := if x ∈ S then -1 else 1

/-- The partition function of spins `±1` with couplings `J` and complex fields `h`: `rotorZ` for one component, with counting
measure. -/
noncomputable def isingField (J : Fin n → Fin n → ℝ) (h : Fin n → ℂ) : ℂ :=
  ∑ S : Finset (Fin n), Complex.exp
    (1 / 2 * ∑ x, ∑ y, (if x = y then 0 else J x y * (sgn S x * sgn S y)) + ∑ x, h x * sgn S x)

/-- The couplings across the boundary of `S`, as a sum over all pairs. -/
theorem cut_eq (J : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    ((S.sum fun i => (Finset.univ \ S).sum fun j => J i j : ℝ) : ℂ) =
      ∑ x, ∑ y, if x ∈ S then (if y ∈ S then 0 else (J x y : ℂ)) else 0 := by
  push_cast
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ S)
    (fun x => ∑ y, if x ∈ S then (if y ∈ S then 0 else (J x y : ℂ)) else 0)]
  have h2 : ∑ x with ¬ x ∈ S, ∑ y, (if x ∈ S then (if y ∈ S then 0 else (J x y : ℂ)) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => if_neg (Finset.mem_filter.1 hx).2
  rw [h2, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [if_pos hx]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y; simp

/-- **The Ising partition function in a field is the tree's `isingZ`** at the fugacities `e^{-2 h_x}`, times a factor that is
never zero. -/
theorem isingField_eq {J : Fin n → Fin n → ℝ} (hJs : ∀ x y, J x y = J y x) (h : Fin n → ℂ) :
    isingField J h = Complex.exp (1 / 2 * ∑ x, ∑ y, (if x = y then 0 else (J x y : ℂ)) + ∑ x, h x) *
      isingZ n J 1 fun x => Complex.exp (-2 * h x) := by
  unfold isingField isingZ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Complex.exp_sum, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [Complex.ofReal_mul, cut_eq]
  set c : Fin n → Fin n → ℂ := fun x y => if x ∈ S then (if y ∈ S then 0 else (J x y : ℂ)) else 0 with hc
  have hswap : ∑ x, ∑ y, c y x = ∑ x, ∑ y, c x y := Finset.sum_comm
  have hpair : ∑ x, ∑ y, (if x = y then 0 else (J x y : ℂ) * (sgn S x * sgn S y)) =
      ∑ x, ∑ y, (if x = y then 0 else (J x y : ℂ)) - 2 * ∑ x, ∑ y, c x y - 2 * ∑ x, ∑ y, c y x := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : x = y
    · subst hxy; by_cases hx : x ∈ S <;> simp [hc, hx]
    · by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hc, sgn, hx, hy, hxy, hJs y x] <;> ring
  have hfield : ∑ x, h x * sgn S x = ∑ x, h x + ∑ x ∈ S, -2 * h x := by
    have h1 : ∑ x ∈ S, -2 * h x = ∑ x, if x ∈ S then -2 * h x else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ S <;> simp [sgn, hx]
    ring
  rw [hpair, hswap, hfield]
  push_cast; ring

/-- **Theorem 1.1 for one component, from the tree's circle theorem**: spins `±1` with symmetric couplings `J ≥ 0` have no zero
when the field at every site has positive real part. -/
theorem isingField_ne_zero {J : Fin n → Fin n → ℝ} (hJs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y) {h : Fin n → ℂ}
    (hh : ∀ x, 0 < (h x).re) : isingField J h ≠ 0 := by
  rw [isingField_eq hJs]
  refine mul_ne_zero (Complex.exp_ne_zero _) (ruelle_core n J 1 one_pos hJ hJs _ fun x => ?_)
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have := hh x
  simp; linarith

/-- The field `-h` gives the same value as `h`. -/
theorem isingField_neg (J : Fin n → Fin n → ℝ) (h : Fin n → ℂ) : isingField J (fun x => -h x) = isingField J h := by
  unfold isingField
  refine Fintype.sum_equiv (Function.Involutive.toPerm compl compl_involutive) _ _ fun S => ?_
  have hs : ∀ x, sgn Sᶜ x = -sgn S x := fun x => by by_cases hx : x ∈ S <;> simp [sgn, hx]
  change _ = Complex.exp (1 / 2 * ∑ x, ∑ y, (if x = y then 0 else J x y * (sgn Sᶜ x * sgn Sᶜ y)) + ∑ x, h x * sgn Sᶜ x)
  simp only [hs, neg_mul, mul_neg, neg_neg]

/-- **The zeros for one component**: in the field `z c_x` with `c_x > 0` every zero has `Re z = 0`, the statement of
`LeeYangRotors` for spins `±1` and positive weights. -/
theorem isingField_zeros {J : Fin n → Fin n → ℝ} (hJs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y) {c : Fin n → ℝ}
    (hc : ∀ x, 0 < c x) {z : ℂ} (h0 : isingField J (fun x => z * c x) = 0) : z.re = 0 := by
  rcases lt_trichotomy z.re 0 with hz | hz | hz
  · refine absurd h0 ?_
    rw [← isingField_neg]
    refine isingField_ne_zero hJs hJ fun x => ?_
    have := mul_pos_of_neg_of_neg hz (neg_lt_zero.2 (hc x))
    simpa using this
  · exact hz
  · refine absurd h0 (isingField_ne_zero hJs hJ fun x => ?_)
    simpa using mul_pos hz (hc x)

end RH.RotorLeeYang.Joins
