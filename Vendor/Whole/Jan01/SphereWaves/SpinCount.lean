import Vendor.Whole.Dec28.RadiationEntropy.LightHands
import Vendor.Whole.Dec28.RadiationEntropy.WeylCount

/-!
# The number of waves on the three-sphere is the square of the frequency less the square of the spin

The tree counts three kinds of massless waves of a closed universe, each alone: `ν²` scalar ones (`RH.RadiationEntropy.modes_count`), `ν² − ¼` of a Weyl fermion (`weyl_count`), `ν² − 1` for each hand of light (`light_count_hand`).
Here is one theorem for every spin, and with it the graviton's `ν² − 4`.

* `spinModes n l`: the homogeneous solutions of degree `l` in flat four-space of the massless equation of spin `n/2`, `∇_{a0} ψ_k + ∇_{a1} ψ_{k+1} = 0` for `n + 1` components, with the tree's matrices `quat`. This is the chain that
  Penrose's twistor functions solve (`RH.DiracTwistor.every_spin`). For `n = 0` there is no such equation and the wave equation is asked for instead; for `n ≥ 1` it follows (`wave_of_chain`).
* **`spin_count`**: `spinModes n l` has dimension `(l + 1)(l + n + 1)`. **`spin_count_freq`**: that is `ν² − s²` at `s = n/2`, `ν = l + 1 + s`. `spin_scaling`: `ν` is the frequency, as in `light_scaling`.
* `tayE`: the isomorphism behind it. A solution is a table of numbers with `l + n + 1` rows and `l + 1` columns: the derivatives of order `l` of the component `k` depend only on how many of the indices of each kind are 1.
  These are the weights of the representation of `SU(2) × SU(2)` with the spins `(l + n)/2` and `l/2`, whose difference is the spin and whose sum is `ν − 1`. (That the two groups act on the table this way is not proved here.)
* The cases: **`spin_zero`** (`Har l`), **`spin_half`** (`spinModes 1 l = weylPos l`, the same space). Light and the graviton are in `LightGraviton.lean`.

**Triviality check.** `ν² − s² = (ν − s)(ν + s)` is arithmetic. The content is that the solutions of the field equation fill the whole table, and that there are no others.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SphereWaves

open MvPolynomial RH.RadiationEntropy

/-! ## The equation -/

/-- `∇_{ab} = ∑ (q_μ)_{ab} ∂_μ`. Weyl's operator is the matrix of these. -/
def nab (a b : Fin 2) : CPoly →ₗ[ℂ] CPoly := ∑ μ, quat μ a b • (pderiv μ).toLinearMap

theorem nab_apply (a b : Fin 2) (p : CPoly) : nab a b p = ∑ μ, C (quat μ a b) * pderiv μ p := by simp [nab, smul_eq_C_mul]

theorem nab_00 (p : CPoly) : nab 0 0 p = pderiv 0 p + ic * pderiv 3 p := by rw [nab_apply]; simp [Fin.sum_univ_four, quat]
theorem nab_01 (p : CPoly) : nab 0 1 p = ic * pderiv 1 p + pderiv 2 p := by rw [nab_apply]; simp [Fin.sum_univ_four, quat]
theorem nab_10 (p : CPoly) : nab 1 0 p = ic * pderiv 1 p - pderiv 2 p := by rw [nab_apply]; simp [Fin.sum_univ_four, quat]; ring
theorem nab_11 (p : CPoly) : nab 1 1 p = pderiv 0 p - ic * pderiv 3 p := by rw [nab_apply]; simp [Fin.sum_univ_four, quat]; ring

theorem weylOp_nab (ψ : Spin) (a : Fin 2) : weylOp ψ a = nab a 0 (ψ 0) + nab a 1 (ψ 1) := by
  fin_cases a
  · simp only [Fin.zero_eta, weylOp_0, nab_00, nab_01]; ring
  · simp only [Fin.mk_one, weylOp_1, nab_10, nab_11]; ring

/-- The massless equation of spin `n/2`. -/
def Chain {n : ℕ} (ψ : Fin (n + 1) → CPoly) : Prop := ∀ (k : Fin n) (a : Fin 2), nab a 0 (ψ k.castSucc) + nab a 1 (ψ k.succ) = 0

/-- **The massless waves of spin `n/2` and degree `l`.** -/
def spinModes (n l : ℕ) : Submodule ℂ (Fin (n + 1) → CPoly) where
  carrier := {ψ | (∀ k, (ψ k).IsHomogeneous l) ∧ Chain ψ ∧ ∀ k, lapC (ψ k) = 0}
  zero_mem' := ⟨fun _ => isHomogeneous_zero _ _ _, fun _ _ => by simp, fun _ => by simp [lapC]⟩
  add_mem' := fun {ψ χ} h k => ⟨fun i => (h.1 i).add (k.1 i), fun i a => by
    have := congrArg₂ (· + ·) (h.2.1 i a) (k.2.1 i a)
    simp only [Pi.add_apply, map_add, add_zero] at this ⊢; rw [← this]; ring, fun i => by
    have := congrArg₂ (· + ·) (h.2.2 i) (k.2.2 i)
    simpa [lapC, Finset.sum_add_distrib] using this⟩
  smul_mem' := fun c ψ h => ⟨fun i => hom_smul c (h.1 i), fun i a => by
    have := congrArg (c • ·) (h.2.1 i a)
    simpa only [Pi.smul_apply, map_smul, smul_add, smul_zero] using this, fun i => by
    have := congrArg (c • ·) (h.2.2 i)
    simpa only [lapC, Finset.smul_sum, Pi.smul_apply, Derivation.map_smul, smul_zero] using this⟩

/-- For spin at least one half every component solves the wave equation by itself. -/
theorem wave_of_chain {n : ℕ} {ψ : Fin (n + 1) → CPoly} (hn : 1 ≤ n) (h : Chain ψ) (k : Fin (n + 1)) : lapC (ψ k) = 0 := by
  have two : ∀ i : Fin n, lapC (ψ i.castSucc) = 0 ∧ lapC (ψ i.succ) = 0 := fun i => by
    have w : weylOp ![ψ i.castSucc, ψ i.succ] = 0 := funext fun a => by rw [weylOp_nab]; exact h i a
    have l := bar_weyl ![ψ i.castSucc, ψ i.succ]
    rw [w, map_zero] at l
    exact ⟨(congrFun l 0).symm, (congrFun l 1).symm⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine Fin.lastCases ?_ (fun i => (two i).1) k
  exact (two (Fin.last m)).2

/-- **The frequency**: along `x = e^τ θ` the field of spin `s`, with its weight `e^{(s + 1)τ}`, goes as `e^{ντ}`, `ν = l + 1 + s`. -/
theorem spin_scaling {n l : ℕ} {ψ : Fin (n + 1) → CPoly} (h : ψ ∈ spinModes n l) (τ : ℂ) (θ : Fin 4 → ℂ) (k : Fin (n + 1)) :
    Complex.exp (((n : ℂ) / 2 + 1) * τ) * eval (fun i => Complex.exp τ * θ i) (ψ k) = Complex.exp (((l : ℂ) + 1 + n / 2) * τ) * eval θ (ψ k) := by
  have e : eval (fun j => Complex.exp τ * θ j) (ψ k) = Complex.exp τ ^ l * eval θ (ψ k) := by
    rw [eval_eq', eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hw : ∑ j, d j = l := by
      have := (h.1 k) (mem_support_iff.1 hd)
      rwa [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_congr rfl fun j _ => by rw [Pi.one_apply, smul_eq_mul, mul_one]] at this
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]; ring
  rw [e, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]; congr 2; ring

/-! ## Coordinates along light -/

/-- One half, as a polynomial. -/
def hf : CPoly := C (1 / 2)
theorem hf_two : hf + hf = 1 := by rw [hf, ← C_add]; norm_num

/-- Four coordinates in which the operators `∇` are single derivatives: `0, 1` stand for the index 1 and `2, 3` for the index 0. -/
def lin : Fin 4 → CPoly := ![hf * (ic * X 1 - X 2), -hf * (X 0 + ic * X 3), hf * (X 0 - ic * X 3), -hf * (ic * X 1 + X 2)]
/-- And back. -/
def nil : Fin 4 → CPoly := ![X 2 - X 1, -ic * (X 0 - X 3), -(X 0 + X 3), ic * (X 2 + X 1)]

theorem aeval_ic (f : Fin 4 → CPoly) : aeval f ic = ic ∧ aeval f hf = hf := ⟨algHom_C _ _, algHom_C _ _⟩

/-- The change of coordinates. -/
def turnE : CPoly ≃ₐ[ℂ] CPoly := AlgEquiv.ofAlgHom (aeval lin) (aeval nil)
  (by
    have h := hf_two; have s := ic_sq
    obtain ⟨e1, e2⟩ := aeval_ic lin
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    fin_cases i
    · show aeval lin (X 2 - X 1) = X 0
      rw [map_sub, aeval_X, aeval_X]; show hf * (X 0 - ic * X 3) - -hf * (X 0 + ic * X 3) = X 0
      linear_combination X 0 * h
    · show aeval lin (-ic * (X 0 - X 3)) = X 1
      rw [map_mul, map_neg, e1, map_sub, aeval_X, aeval_X]; show -ic * (hf * (ic * X 1 - X 2) - -hf * (ic * X 1 + X 2)) = X 1
      linear_combination -(X 1 * (hf + hf)) * s + X 1 * h
    · show aeval lin (-(X 0 + X 3)) = X 2
      rw [map_neg, map_add, aeval_X, aeval_X]; show -(hf * (ic * X 1 - X 2) + -hf * (ic * X 1 + X 2)) = X 2
      linear_combination X 2 * h
    · show aeval lin (ic * (X 2 + X 1)) = X 3
      rw [map_mul, e1, map_add, aeval_X, aeval_X]; show ic * (hf * (X 0 - ic * X 3) + -hf * (X 0 + ic * X 3)) = X 3
      linear_combination -(X 3 * (hf + hf)) * s + X 3 * h)
  (by
    have h := hf_two; have s := ic_sq
    obtain ⟨e1, e2⟩ := aeval_ic nil
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, aeval_X, AlgHom.id_apply]
    fin_cases i
    · show aeval nil (hf * (ic * X 1 - X 2)) = X 0
      rw [map_mul, e2, map_sub, map_mul, e1, aeval_X, aeval_X]; show hf * (ic * (-ic * (X 0 - X 3)) - -(X 0 + X 3)) = X 0
      linear_combination -(hf * (X 0 - X 3)) * s + X 0 * h
    · show aeval nil (-hf * (X 0 + ic * X 3)) = X 1
      rw [map_mul, map_neg, e2, map_add, map_mul, e1, aeval_X, aeval_X]; show -hf * ((X 2 - X 1) + ic * (ic * (X 2 + X 1))) = X 1
      linear_combination -(hf * (X 2 + X 1)) * s + X 1 * h
    · show aeval nil (hf * (X 0 - ic * X 3)) = X 2
      rw [map_mul, e2, map_sub, map_mul, e1, aeval_X, aeval_X]; show hf * ((X 2 - X 1) - ic * (ic * (X 2 + X 1))) = X 2
      linear_combination -(hf * (X 2 + X 1)) * s + X 2 * h
    · show aeval nil (-hf * (ic * X 1 + X 2)) = X 3
      rw [map_mul, map_neg, e2, map_add, map_mul, e1, aeval_X, aeval_X]; show -hf * (ic * (-ic * (X 0 - X 3)) + -(X 0 + X 3)) = X 3
      linear_combination (hf * (X 0 - X 3)) * s + X 3 * h)

theorem turnE_X (i : Fin 4) : turnE (X i) = lin i := aeval_X _ _
theorem turnE_C (z : ℂ) : turnE (C z) = C z := turnE.commutes z

theorem hom_C {z : ℂ} {p : CPoly} (hp : p.IsHomogeneous 1) : (C z * p).IsHomogeneous 1 := by simpa using (isHomogeneous_C (Fin 4) z).mul hp

theorem lin_hom (i : Fin 4) : (lin i).IsHomogeneous 1 := by
  have x : ∀ j : Fin 4, (X j : CPoly).IsHomogeneous 1 := fun j => isHomogeneous_X ℂ j
  fin_cases i
  · exact hom_C ((hom_C (x 1)).sub (x 2))
  · have := (hom_C (z := 1 / 2) ((x 0).add (hom_C (z := Complex.I) (x 3)))).neg; rwa [← neg_mul] at this
  · exact hom_C ((x 0).sub (hom_C (x 3)))
  · have := (hom_C (z := 1 / 2) ((hom_C (z := Complex.I) (x 1)).add (x 2))).neg; rwa [← neg_mul] at this

theorem nil_hom (i : Fin 4) : (nil i).IsHomogeneous 1 := by
  have x : ∀ j : Fin 4, (X j : CPoly).IsHomogeneous 1 := fun j => isHomogeneous_X ℂ j
  fin_cases i
  · exact (x 2).sub (x 1)
  · have := (hom_C (z := Complex.I) ((x 0).sub (x 3))).neg; rwa [← neg_mul] at this
  · exact ((x 0).add (x 3)).neg
  · exact hom_C ((x 2).add (x 1))

theorem turnE_hom {l : ℕ} {p : CPoly} (h : p.IsHomogeneous l) : (turnE p).IsHomogeneous l := by have := h.aeval lin lin_hom; rwa [one_mul] at this
theorem turnE_symm_hom {l : ℕ} {p : CPoly} (h : p.IsHomogeneous l) : (turnE.symm p).IsHomogeneous l := by have := h.aeval nil nil_hom; rwa [one_mul] at this

theorem turnE_pd (p : CPoly) (μ : Fin 4) : pderiv μ (turnE p) = ∑ j, pderiv μ (lin j) * turnE (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [turnE_C]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have t : ∀ j, turnE (pderiv j (p * X i)) = turnE (pderiv j p) * lin i + turnE p * if j = i then 1 else 0 := fun j => by
      rw [pderiv_mul, pdc_X, map_add, map_mul, map_mul, turnE_X]; split_ifs <;> simp
    simp only [t, mul_add, Finset.sum_add_distrib]
    rw [map_mul, turnE_X, pderiv_mul, hp, Finset.sum_mul]
    have e1 : ∑ j, pderiv μ (lin j) * (turnE p * if j = i then 1 else 0) = turnE p * pderiv μ (lin i) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg hj, mul_zero, mul_zero]) fun h => absurd (Finset.mem_univ i) h, if_pos rfl, mul_one, mul_comm]
    have e2 : ∑ j, pderiv μ (lin j) * (turnE (pderiv j p) * lin i) = ∑ j, pderiv μ (lin j) * turnE (pderiv j p) * lin i := Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
    rw [e1, e2]

theorem turnE_nab (p : CPoly) : nab 0 0 (turnE p) = turnE (pderiv 2 p) ∧ nab 1 0 (turnE p) = turnE (pderiv 3 p) ∧
    nab 0 1 (turnE p) = -turnE (pderiv 0 p) ∧ nab 1 1 (turnE p) = -turnE (pderiv 1 p) := by
  have h := hf_two; have s := ic_sq
  have c : ∀ μ (q : CPoly), pderiv μ (hf * q) = hf * pderiv μ q ∧ pderiv μ (ic * q) = ic * pderiv μ q := fun μ q => ⟨pderiv_C_mul, pderiv_C_mul⟩
  have l0 : ∀ μ, pderiv μ (lin 0) = hf * (ic * (if μ = 1 then 1 else 0) - if μ = 2 then 1 else 0) := fun μ => by
    show pderiv μ (hf * (ic * X 1 - X 2)) = _
    rw [(c _ _).1, map_sub, (c _ _).2, pdc_X, pdc_X]
  have l1 : ∀ μ, pderiv μ (lin 1) = -(hf * ((if μ = 0 then 1 else 0) + ic * if μ = 3 then 1 else 0)) := fun μ => by
    show pderiv μ (-hf * (X 0 + ic * X 3)) = _
    rw [neg_mul, map_neg, (c _ _).1, map_add, (c _ _).2, pdc_X, pdc_X]
  have l2 : ∀ μ, pderiv μ (lin 2) = hf * ((if μ = 0 then 1 else 0) - ic * if μ = 3 then 1 else 0) := fun μ => by
    show pderiv μ (hf * (X 0 - ic * X 3)) = _
    rw [(c _ _).1, map_sub, (c _ _).2, pdc_X, pdc_X]
  have l3 : ∀ μ, pderiv μ (lin 3) = -(hf * (ic * (if μ = 1 then 1 else 0) + if μ = 2 then 1 else 0)) := fun μ => by
    show pderiv μ (-hf * (ic * X 1 + X 2)) = _
    rw [neg_mul, map_neg, (c _ _).1, map_add, (c _ _).2, pdc_X, pdc_X]
  simp only [nab_00, nab_01, nab_10, nab_11, turnE_pd, Fin.sum_univ_four, l0, l1, l2, l3, Fin.isValue, Fin.reduceEq, if_true, if_false]
  generalize turnE (pderiv 0 p) = D₀; generalize turnE (pderiv 1 p) = D₁; generalize turnE (pderiv 2 p) = D₂; generalize turnE (pderiv 3 p) = D₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -(hf * (D₁ + D₂)) * s + D₂ * h
  · linear_combination (hf * (D₀ - D₃)) * s + D₃ * h
  · linear_combination (hf * (D₀ - D₃)) * s - D₀ * h
  · linear_combination (hf * (D₁ + D₂)) * s - D₁ * h

/-! ## The table of a solution -/

/-- The exponent with the four entries `a₀, a₁, b₀, b₁`. -/
def ex (a₀ a₁ b₀ b₁ : ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a₀, a₁, b₀, b₁]

theorem ex_at (a₀ a₁ b₀ b₁ : ℕ) : ex a₀ a₁ b₀ b₁ 0 = a₀ ∧ ex a₀ a₁ b₀ b₁ 1 = a₁ ∧ ex a₀ a₁ b₀ b₁ 2 = b₀ ∧ ex a₀ a₁ b₀ b₁ 3 = b₁ := ⟨rfl, rfl, rfl, rfl⟩

/-- The derivatives of a polynomial at the centre. -/
def tay (p : CPoly) (a₀ a₁ b₀ b₁ : ℕ) : ℂ := ((a₀.factorial * a₁.factorial * b₀.factorial * b₁.factorial : ℕ) : ℂ) * coeff (ex a₀ a₁ b₀ b₁) p

theorem ex_add (a₀ a₁ b₀ b₁ : ℕ) : ex a₀ a₁ b₀ b₁ + Finsupp.single 0 1 = ex (a₀ + 1) a₁ b₀ b₁ ∧ ex a₀ a₁ b₀ b₁ + Finsupp.single 1 1 = ex a₀ (a₁ + 1) b₀ b₁ ∧
    ex a₀ a₁ b₀ b₁ + Finsupp.single 2 1 = ex a₀ a₁ (b₀ + 1) b₁ ∧ ex a₀ a₁ b₀ b₁ + Finsupp.single 3 1 = ex a₀ a₁ b₀ (b₁ + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [ex]

theorem tay_pd (p : CPoly) (a₀ a₁ b₀ b₁ : ℕ) : tay (pderiv 0 p) a₀ a₁ b₀ b₁ = tay p (a₀ + 1) a₁ b₀ b₁ ∧ tay (pderiv 1 p) a₀ a₁ b₀ b₁ = tay p a₀ (a₁ + 1) b₀ b₁ ∧
    tay (pderiv 2 p) a₀ a₁ b₀ b₁ = tay p a₀ a₁ (b₀ + 1) b₁ ∧ tay (pderiv 3 p) a₀ a₁ b₀ b₁ = tay p a₀ a₁ b₀ (b₁ + 1) := by
  obtain ⟨h0, h1, h2, h3⟩ := ex_add a₀ a₁ b₀ b₁
  obtain ⟨e0, e1, e2, e3⟩ := ex_at a₀ a₁ b₀ b₁
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [tay, MvPolynomial.coeff_pderiv, h0, h1, h2, h3, e0, e1, e2, e3, Nat.factorial_succ] <;> push_cast <;> ring

theorem ex_surj (d : Fin 4 →₀ ℕ) : d = ex (d 0) (d 1) (d 2) (d 3) := by ext i; fin_cases i <;> rfl

theorem fact_ne (a b c d : ℕ) : ((a.factorial * b.factorial * c.factorial * d.factorial : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast (by positivity : 0 < a.factorial * b.factorial * c.factorial * d.factorial).ne'

theorem tay_ext {p q : CPoly} (h : ∀ a₀ a₁ b₀ b₁, tay p a₀ a₁ b₀ b₁ = tay q a₀ a₁ b₀ b₁) : p = q := by
  ext d
  have := h (d 0) (d 1) (d 2) (d 3)
  rw [tay, tay, ← ex_surj] at this
  exact mul_left_cancel₀ (fact_ne _ _ _ _) this

theorem ex_degree (a₀ a₁ b₀ b₁ : ℕ) : (ex a₀ a₁ b₀ b₁).degree = a₀ + a₁ + b₀ + b₁ := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_four]; rfl

theorem tay_off {l : ℕ} {p : CPoly} (h : p.IsHomogeneous l) {a₀ a₁ b₀ b₁ : ℕ} (hl : a₀ + a₁ + b₀ + b₁ ≠ l) : tay p a₀ a₁ b₀ b₁ = 0 := by
  rw [tay, h.coeff_eq_zero (by rwa [ex_degree]), mul_zero]

theorem hom_of_tay {l : ℕ} {p : CPoly} (h : ∀ a₀ a₁ b₀ b₁, a₀ + a₁ + b₀ + b₁ ≠ l → tay p a₀ a₁ b₀ b₁ = 0) : p.IsHomogeneous l := by
  intro d hd
  by_contra hne
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_congr rfl fun j _ => by rw [Pi.one_apply, smul_eq_mul, mul_one], Fin.sum_univ_four] at hne
  have := h _ _ _ _ hne
  rw [tay, ← ex_surj, mul_eq_zero] at this
  exact hd (this.resolve_left (fact_ne _ _ _ _))

/-- **A table that obeys the equation depends on two numbers only**: how many indices of the first kind are 1, counting the component, and how many of the second. -/
theorem two_numbers (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) {n l : ℕ}
    (S₀ : ∀ k a₀ a₁ b₀ b₁, k < n → a₀ + a₁ + b₀ + b₁ + 1 = l → F (k + 1) (a₀ + 1) a₁ b₀ b₁ = F k a₀ a₁ (b₀ + 1) b₁)
    (S₁ : ∀ k a₀ a₁ b₀ b₁, k < n → a₀ + a₁ + b₀ + b₁ + 1 = l → F (k + 1) a₀ (a₁ + 1) b₀ b₁ = F k a₀ a₁ b₀ (b₁ + 1))
    (W : ∀ k a₀ a₁ b₀ b₁, k ≤ n → a₀ + a₁ + b₀ + b₁ + 2 = l → F k (a₀ + 1) a₁ b₀ (b₁ + 1) = F k a₀ (a₁ + 1) (b₀ + 1) b₁)
    {k a₀ a₁ b₀ b₁ k' a₀' a₁' b₀' b₁' : ℕ} (hk : k ≤ n) (hk' : k' ≤ n) (hl : a₀ + a₁ + b₀ + b₁ = l) (hl' : a₀' + a₁' + b₀' + b₁' = l)
    (h1 : k + b₀ + b₁ = k' + b₀' + b₁') (h2 : a₁ + b₁ = a₁' + b₁') : F k a₀ a₁ b₀ b₁ = F k' a₀' a₁' b₀' b₁' := by
  -- one component
  have one : ∀ d k a₀ a₁ b₀ b₁ a₀' a₁' b₀' b₁', k ≤ n → a₀ + a₁ + b₀ + b₁ = l → a₀' + a₁' + b₀' + b₁' = l → b₀ + b₁ = b₀' + b₁' → a₁ + b₁ = a₁' + b₁' → b₁' = b₁ + d →
      F k a₀ a₁ b₀ b₁ = F k a₀' a₁' b₀' b₁' := by
    intro d
    induction d with
    | zero =>
      intro k a₀ a₁ b₀ b₁ a₀' a₁' b₀' b₁' _ _ _ _ _ _
      obtain rfl : b₁' = b₁ := by omega
      obtain rfl : b₀' = b₀ := by omega
      obtain rfl : a₁' = a₁ := by omega
      obtain rfl : a₀' = a₀ := by omega
      rfl
    | succ d ih =>
      intro k a₀ a₁ b₀ b₁ a₀' a₁' b₀' b₁' hk _ _ _ _ _
      obtain ⟨a, rfl⟩ : ∃ a, a₁ = a + 1 := ⟨a₁ - 1, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, b₀ = b + 1 := ⟨b₀ - 1, by omega⟩
      rw [← W k a₀ a b b₁ hk (by omega)]
      exact ih k _ _ _ _ _ _ _ _ hk (by omega) (by omega) (by omega) (by omega) (by omega)
  have one' : ∀ k a₀ a₁ b₀ b₁ a₀' a₁' b₀' b₁', k ≤ n → a₀ + a₁ + b₀ + b₁ = l → a₀' + a₁' + b₀' + b₁' = l → b₀ + b₁ = b₀' + b₁' → a₁ + b₁ = a₁' + b₁' →
      F k a₀ a₁ b₀ b₁ = F k a₀' a₁' b₀' b₁' := fun k a₀ a₁ b₀ b₁ a₀' a₁' b₀' b₁' hk e1 e2 e3 e4 => by
    rcases le_total b₁ b₁' with h | h
    · exact one (b₁' - b₁) k _ _ _ _ _ _ _ _ hk e1 e2 e3 e4 (by omega)
    · exact (one (b₁ - b₁') k _ _ _ _ _ _ _ _ hk e2 e1 e3.symm e4.symm (by omega)).symm
  -- and between components
  have up : ∀ d k a₀ a₁ b₀ b₁ k' a₀' a₁' b₀' b₁', k' = k + d → k' ≤ n → a₀ + a₁ + b₀ + b₁ = l → a₀' + a₁' + b₀' + b₁' = l → k + b₀ + b₁ = k' + b₀' + b₁' → a₁ + b₁ = a₁' + b₁' →
      F k a₀ a₁ b₀ b₁ = F k' a₀' a₁' b₀' b₁' := by
    intro d
    induction d with
    | zero =>
      intro k a₀ a₁ b₀ b₁ k' a₀' a₁' b₀' b₁' e hk e1 e2 e3 e4
      obtain rfl : k' = k := by omega
      exact one' _ _ _ _ _ _ _ _ _ hk e1 e2 (by omega) e4
    | succ d ih =>
      intro k a₀ a₁ b₀ b₁ k' a₀' a₁' b₀' b₁' e hk e1 e2 e3 e4
      rcases Nat.eq_zero_or_pos b₀ with h0 | h0
      · obtain ⟨b, rfl⟩ : ∃ b, b₁ = b + 1 := ⟨b₁ - 1, by omega⟩
        rw [← S₁ k a₀ a₁ b₀ b (by omega) (by omega)]
        exact ih _ _ _ _ _ _ _ _ _ _ (by omega) hk (by omega) e2 (by omega) (by omega)
      · obtain ⟨b, rfl⟩ : ∃ b, b₀ = b + 1 := ⟨b₀ - 1, by omega⟩
        rw [← S₀ k a₀ a₁ b b₁ (by omega) (by omega)]
        exact ih _ _ _ _ _ _ _ _ _ _ (by omega) hk (by omega) e2 (by omega) (by omega)
  rcases le_total k k' with h | h
  · exact up (k' - k) _ _ _ _ _ _ _ _ _ _ (by omega) hk' hl hl' h1 h2
  · exact (up (k - k') _ _ _ _ _ _ _ _ _ _ (by omega) hk hl' hl h1.symm h2.symm).symm

/-- A table of numbers, zero outside. -/
def tab {n l : ℕ} (c : Fin (l + n + 1) × Fin (l + 1) → ℂ) (B m : ℕ) : ℂ := if h : B < l + n + 1 ∧ m < l + 1 then c (⟨B, h.1⟩, ⟨m, h.2⟩) else 0

/-- The component `k` of the solution with the table `c`, in the coordinates along light. -/
def build {n l : ℕ} (c : Fin (l + n + 1) × Fin (l + 1) → ℂ) (k : ℕ) : CPoly :=
  ∑ d ∈ Finset.finsuppAntidiag Finset.univ l, monomial d (tab c (k + d 2 + d 3) (d 1 + d 3) / (((d 0).factorial * (d 1).factorial * (d 2).factorial * (d 3).factorial : ℕ) : ℂ))

theorem tay_build {n l : ℕ} (c : Fin (l + n + 1) × Fin (l + 1) → ℂ) (k a₀ a₁ b₀ b₁ : ℕ) :
    tay (build c k) a₀ a₁ b₀ b₁ = if a₀ + a₁ + b₀ + b₁ = l then tab c (k + b₀ + b₁) (a₁ + b₁) else 0 := by
  have m : ex a₀ a₁ b₀ b₁ ∈ Finset.finsuppAntidiag Finset.univ l ↔ a₀ + a₁ + b₀ + b₁ = l := by
    rw [Finset.mem_finsuppAntidiag, and_iff_left (Finset.subset_univ _), Fin.sum_univ_four]; rfl
  obtain ⟨e0, e1, e2, e3⟩ := ex_at a₀ a₁ b₀ b₁
  rw [tay, build, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', m]
  split_ifs
  · rw [e0, e1, e2, e3, mul_div_cancel₀ _ (fact_ne _ _ _ _)]
  · rw [mul_zero]

theorem build_hom {n l : ℕ} (c : Fin (l + n + 1) × Fin (l + 1) → ℂ) (k : ℕ) : (build c k).IsHomogeneous l :=
  hom_of_tay fun a₀ a₁ b₀ b₁ h => by rw [tay_build, if_neg h]

theorem build_chain {n l : ℕ} (c : Fin (l + n + 1) × Fin (l + 1) → ℂ) (k : ℕ) : pderiv 2 (build c k) = pderiv 0 (build c (k + 1)) ∧ pderiv 3 (build c k) = pderiv 1 (build c (k + 1)) ∧
    pderiv 0 (pderiv 3 (build c k)) = pderiv 1 (pderiv 2 (build c k)) := by
  have p := tay_pd
  have g : ∀ {P Q : Prop} [Decidable P] [Decidable Q] {x y : ℂ}, (P ↔ Q) → x = y → (if P then x else 0) = if Q then y else 0 := fun h e => by subst e; exact if_congr h rfl rfl
  have t : ∀ {B B' m m' : ℕ}, B = B' → m = m' → tab c B m = tab c B' m' := fun h e => by rw [h, e]
  refine ⟨tay_ext fun a₀ a₁ b₀ b₁ => ?_, tay_ext fun a₀ a₁ b₀ b₁ => ?_, tay_ext fun a₀ a₁ b₀ b₁ => ?_⟩
  · rw [(p _ _ _ _ _).2.2.1, (p _ _ _ _ _).1, tay_build, tay_build]
    exact g (by omega) (t (by omega) (by omega))
  · rw [(p _ _ _ _ _).2.2.2, (p _ _ _ _ _).2.1, tay_build, tay_build]
    exact g (by omega) (t (by omega) (by omega))
  · rw [(p _ _ _ _ _).1, (p _ _ _ _ _).2.2.2, (p _ _ _ _ _).2.1, (p _ _ _ _ _).2.2.1, tay_build, tay_build]
    exact g (by omega) (t (by omega) (by omega))

theorem lapC_turnE (p : CPoly) : lapC (turnE p) = turnE (pderiv 0 (pderiv 3 p)) - turnE (pderiv 1 (pderiv 2 p)) := by
  have h : lapC (turnE p) = nab 0 0 (nab 1 1 (turnE p)) - nab 0 1 (nab 1 0 (turnE p)) := by
    simp only [nab_00, nab_01, nab_10, nab_11, lapC, Fin.sum_univ_four, map_sub, pderiv_C_mul, pd_comm 3 0, pd_comm 2 1]
    linear_combination (pderiv 3 (pderiv 3 (turnE p)) + pderiv 1 (pderiv 1 (turnE p))) * ic_sq
  rw [h, (turnE_nab p).2.2.2, (turnE_nab p).2.1, map_neg, (turnE_nab _).1, (turnE_nab _).2.2.1, pd_comm 2 1]; ring

/-- From a table to a wave. -/
def tayMap (n l : ℕ) : (Fin (l + n + 1) × Fin (l + 1) → ℂ) →ₗ[ℂ] spinModes n l where
  toFun c := ⟨fun k => turnE (build c k), fun k => turnE_hom (build_hom c k), fun k a => by
    obtain ⟨h1, h2, -⟩ := build_chain c k
    fin_cases a
    · simp only [Fin.zero_eta, (turnE_nab _).1, (turnE_nab _).2.2.1, Fin.val_castSucc, Fin.val_succ, h1, add_neg_cancel]
    · simp only [Fin.mk_one, (turnE_nab _).2.1, (turnE_nab _).2.2.2, Fin.val_castSucc, Fin.val_succ, h2, add_neg_cancel], fun k => by
    rw [lapC_turnE, (build_chain c k).2.2, sub_self]⟩
  map_add' c d := Subtype.ext (funext fun k => by
    change turnE _ = turnE _ + turnE _
    rw [← map_add]; congr 1
    refine tay_ext fun a₀ a₁ b₀ b₁ => ?_
    have : ∀ p q : CPoly, tay (p + q) a₀ a₁ b₀ b₁ = tay p a₀ a₁ b₀ b₁ + tay q a₀ a₁ b₀ b₁ := fun p q => by simp only [tay, coeff_add, mul_add]
    rw [this, tay_build, tay_build, tay_build]; unfold tab; split_ifs <;> simp)
  map_smul' r c := Subtype.ext (funext fun k => by
    change turnE _ = r • turnE _
    rw [← map_smul]; congr 1
    refine tay_ext fun a₀ a₁ b₀ b₁ => ?_
    have : ∀ p : CPoly, tay (r • p) a₀ a₁ b₀ b₁ = r * tay p a₀ a₁ b₀ b₁ := fun p => by simp only [tay, coeff_smul, smul_eq_mul]; ring
    rw [this, tay_build, tay_build]; unfold tab; split_ifs <;> simp)

theorem tayMap_bij (n l : ℕ) : Function.Bijective (tayMap n l) := by
  -- one place of the table for each pair of numbers
  have place : ∀ B m, B ≤ l + n → m ≤ l → ∃ k a₀ a₁ b₀ b₁, k ≤ n ∧ a₀ + a₁ + b₀ + b₁ = l ∧ k + b₀ + b₁ = B ∧ a₁ + b₁ = m := fun B m hB hm => by
    refine ⟨min B n, l - (B - min B n) - (m - min (B - min B n) m), m - min (B - min B n) m, (B - min B n) - min (B - min B n) m, min (B - min B n) m, ?_, ?_, ?_, ?_⟩ <;> omega
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    funext ⟨B, m⟩
    obtain ⟨k, a₀, a₁, b₀, b₁, hk, h1, h2, h3⟩ := place B m (by omega) (by omega)
    have h0 : build c k = 0 := by
      have := congrFun (congrArg Subtype.val hc) ⟨k, by omega⟩
      exact turnE.injective (this.trans (map_zero _).symm)
    have t := tay_build c k a₀ a₁ b₀ b₁
    rw [h0, if_pos h1, h2, h3, tab, dif_pos ⟨B.2, m.2⟩] at t
    exact t.symm.trans (by simp [tay])
  · rintro ⟨ψ, h1, h2, h3⟩
    let φ : ℕ → CPoly := fun k => if h : k < n + 1 then turnE.symm (ψ ⟨k, h⟩) else 0
    have φe : ∀ k : Fin (n + 1), turnE (φ k) = ψ k := fun k => by
      show turnE (if h : (k : ℕ) < n + 1 then turnE.symm (ψ ⟨k, h⟩) else 0) = ψ k
      rw [dif_pos k.2, turnE.apply_symm_apply]
    have hh : ∀ k, (φ k).IsHomogeneous l := fun k => by
      simp only [φ]; split_ifs
      · exact turnE_symm_hom (h1 _)
      · exact isHomogeneous_zero _ _ _
    have ch : ∀ k < n, pderiv 2 (φ k) = pderiv 0 (φ (k + 1)) ∧ pderiv 3 (φ k) = pderiv 1 (φ (k + 1)) := fun k hk => by
      have c0 := h2 ⟨k, hk⟩ 0
      have c1 := h2 ⟨k, hk⟩ 1
      rw [← φe, ← φe] at c0 c1
      simp only [Fin.val_castSucc, Fin.val_succ] at c0 c1
      rw [(turnE_nab _).1, (turnE_nab _).2.2.1, add_neg_eq_zero] at c0
      rw [(turnE_nab _).2.1, (turnE_nab _).2.2.2, add_neg_eq_zero] at c1
      exact ⟨turnE.injective c0, turnE.injective c1⟩
    have wv : ∀ k ≤ n, pderiv 0 (pderiv 3 (φ k)) = pderiv 1 (pderiv 2 (φ k)) := fun k hk => by
      have := h3 ⟨k, by omega⟩
      rw [← φe, lapC_turnE, sub_eq_zero] at this
      exact turnE.injective this
    have p := tay_pd
    have same := @two_numbers (fun k => tay (φ k)) n l
      (fun k a₀ a₁ b₀ b₁ hk _ => by rw [← (p _ _ _ _ _).1, ← (p _ _ _ _ _).2.2.1, (ch k hk).1])
      (fun k a₀ a₁ b₀ b₁ hk _ => by rw [← (p _ _ _ _ _).2.1, ← (p _ _ _ _ _).2.2.2, (ch k hk).2])
      (fun k a₀ a₁ b₀ b₁ hk _ => by
        have h := congrArg (fun q => tay q a₀ a₁ b₀ b₁) (wv k hk)
        simp only [(p _ _ _ _ _).1, (p _ _ _ _ _).2.2.2, (p _ _ _ _ _).2.1, (p _ _ _ _ _).2.2.1] at h
        exact h)
    choose k a₀ a₁ b₀ b₁ q1 q2 q3 q4 using fun (x : Fin (l + n + 1) × Fin (l + 1)) => place x.1 x.2 (by omega) (by omega)
    refine ⟨fun x => tay (φ (k x)) (a₀ x) (a₁ x) (b₀ x) (b₁ x), Subtype.ext (funext fun j => ?_)⟩
    change turnE (build _ j) = ψ j
    rw [← φe]; congr 1
    refine tay_ext fun c₀ c₁ d₀ d₁ => ?_
    rw [tay_build]
    split_ifs with hl
    · rw [tab, dif_pos ⟨by omega, by omega⟩]
      exact same (q1 _) (by omega) (q2 _) hl (q3 _) (q4 _)
    · exact (tay_off (hh _) hl).symm

/-- **The waves of spin `n/2` and degree `l` are the tables with `l + n + 1` rows and `l + 1` columns.** -/
def tayE (n l : ℕ) : (Fin (l + n + 1) × Fin (l + 1) → ℂ) ≃ₗ[ℂ] spinModes n l := LinearEquiv.ofBijective (tayMap n l) (tayMap_bij n l)

instance (n l : ℕ) : FiniteDimensional ℂ (spinModes n l) := Module.Finite.equiv (tayE n l)

/-- **There are `(l + 1)(l + n + 1)` massless waves of spin `n/2` and degree `l`.** -/
theorem spin_count (n l : ℕ) : Module.finrank ℂ (spinModes n l) = (l + 1) * (l + n + 1) := by
  rw [← (tayE n l).finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- **The number of waves is the square of the frequency less the square of the spin**, for every spin `s = n/2`, at the frequency `ν = l + 1 + s`. -/
theorem spin_count_freq (n l : ℕ) : (Module.finrank ℂ (spinModes n l) : ℝ) = ((l : ℝ) + 1 + n / 2) ^ 2 - ((n : ℝ) / 2) ^ 2 := by
  rw [spin_count]; push_cast; ring

/-! ## Spin zero and one half -/

/-- **Spin zero**: the harmonics, and their number is that of `modes_count`. -/
theorem spin_zero (l : ℕ) (ψ : Fin 1 → CPoly) : (ψ ∈ spinModes 0 l ↔ (ψ 0).IsHomogeneous l ∧ lapC (ψ 0) = 0) ∧ Module.finrank ℂ (spinModes 0 l) = Module.finrank ℝ (Har l) := by
  refine ⟨⟨fun h => ⟨h.1 0, h.2.2 0⟩, fun h => ⟨fun k => ?_, fun k => k.elim0, fun k => ?_⟩⟩, by rw [spin_count, modes_count]; ring⟩
  · rw [Fin.fin_one_eq_zero k]; exact h.1
  · rw [Fin.fin_one_eq_zero k]; exact h.2

/-- **Spin one half**: Weyl's equation itself, and the space is the tree's. -/
theorem spin_half (l : ℕ) : spinModes 1 l = weylPos l := by
  ext ψ
  constructor
  · exact fun h => ⟨h.1, funext fun a => by rw [weylOp_nab]; exact h.2.1 0 a⟩
  · intro h
    have c : Chain (n := 1) ψ := fun k a => by rw [Subsingleton.elim k 0]; exact (weylOp_nab ψ a).symm.trans (congrFun h.2 a)
    exact ⟨h.1, c, fun k => wave_of_chain le_rfl c k⟩

/-- `weyl_count` again, from the one theorem. -/
theorem spin_half_count (l : ℕ) : Module.finrank ℂ (weylPos l) = (l + 1) * (l + 2) := by rw [← spin_half, spin_count]

end RH.SphereWaves
