import Vendor.Whole.Dec27.CMTorus.HodgeSl2

/-!
# The first fundamental theorem for `SL₂` on `⋀(ℂ² ⊗ ℂⁿ)`

Every `sl₂`-invariant of `Λ n = ⋀(ℂ² ⊗ ℂⁿ)` is a polynomial in the classes `Dᵢⱼ = αᵢβⱼ − βᵢαⱼ` (`fft`).

The proof is by induction on `n` through the highest-weight vectors: if `F y = 0` and `H y = k y` then `y` is a
combination of `α_I · Q` with `|I| = k` and `Q` a polynomial in the `D`s (`Cov`, `fft_cov`). Write `y` in `Λ (n+1)` as
`y₀ + αₙ y₁ + βₙ y₂ + αₙβₙ y₃` with `yᵢ` in `Λ n` (`dec`, `dec_exists`, `dec_inj`). `F y = 0` and `H y = k y` say that
`y₀, y₃` are highest-weight vectors of weight `k`, `y₂` one of weight `k+1`, and `F y₁ = −y₂` with `y₁` of weight `k−1`.
Then `y₁ + (k+1)⁻¹ E y₂` is a highest-weight vector of weight `k − 1`, and the remaining term `αₙ E y₂ − (k+1) βₙ y₂` is
closed by the identity `αₙ E(α_J) − |J| βₙ α_J = Σ ± α_{J∖j} D_{jn}` (`pol`). A highest-weight vector of negative weight
is `0` (`neg_weight_zero`): `E` lowers the weight by `2`, `F Eʲ⁺¹ y = (j+1)(k−j) Eʲ y`, and eigenvectors of distinct
eigenvalues are independent in the finite-dimensional `Λ n`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CMTorus.HodgeRing

attribute [-instance] Classical.decEq Classical.propDecidable

open ExteriorAlgebra

variable (n : ℕ)

/-- The classes `Dᵢⱼ`. -/
def Dset : Set (Λ n) := Set.range fun ij : Fin n × Fin n => Dc n ij.1 ij.2

/-- The polynomials in the `Dᵢⱼ`. -/
def Dalg : Submodule ℂ (Λ n) := ⨆ q : ℕ, Submodule.span ℂ (Dset n) ^ q

/-- `α_I = α_{i₁} ⋯ α_{i_k}`. -/
def αI (k : ℕ) (I : Fin k → Fin n) : Λ n := ιMulti ℂ k (α n ∘ I)

/-- The highest-weight vectors of weight `k`: `α_I · Q`. -/
def Cov (k : ℕ) : Submodule ℂ (Λ n) := Submodule.span ℂ (Set.range (αI n k)) * Dalg n

variable {n}

theorem Dc_mem_Dset (i j : Fin n) : Dc n i j ∈ Dset n := ⟨(i, j), rfl⟩

theorem pow_le_Dalg (q : ℕ) : Submodule.span ℂ (Dset n) ^ q ≤ Dalg n :=
  le_iSup (fun q : ℕ => Submodule.span ℂ (Dset n) ^ q) q

theorem one_mem_Dalg : (1 : Λ n) ∈ Dalg n := by
  have : (1 : Λ n) ∈ Submodule.span ℂ (Dset n) ^ 0 := by rw [pow_zero]; exact Submodule.one_le.1 le_rfl
  exact pow_le_Dalg 0 this

theorem Dc_mem_Dalg (i j : Fin n) : Dc n i j ∈ Dalg n := by
  have : Dc n i j ∈ Submodule.span ℂ (Dset n) ^ 1 := by
    rw [pow_one]; exact Submodule.subset_span (Dc_mem_Dset i j)
  exact pow_le_Dalg 1 this

theorem Dalg_mul_le : Dalg n * Dalg n ≤ Dalg n := by
  rw [Dalg, Submodule.iSup_mul]
  refine iSup_le fun a => ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun b => ?_
  rw [← pow_add]
  exact pow_le_Dalg (a + b)

theorem mul_mem_Dalg {x y : Λ n} (hx : x ∈ Dalg n) (hy : y ∈ Dalg n) : x * y ∈ Dalg n :=
  Dalg_mul_le (Submodule.mul_mem_mul hx hy)

/-! ## The `D`s are central -/

theorem commute_of_commute_ι {c : Λ n} (h : ∀ m, ι ℂ m * c = c * ι ℂ m) (x : Λ n) : x * c = c * x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact Algebra.commutes r c
  | ι m => exact h m
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]

theorem ι_mul_ι_comm (m a b : M n) : ι ℂ m * (ι ℂ a * ι ℂ b) = ι ℂ a * ι ℂ b * ι ℂ m := by
  rw [← mul_assoc, ι_swap n m a, neg_mul, mul_assoc, ι_swap n m b, mul_neg, neg_neg, mul_assoc]

theorem Dc_central (i j : Fin n) (x : Λ n) : x * Dc n i j = Dc n i j * x := by
  refine commute_of_commute_ι (fun m => ?_) x
  rw [Dc, mul_sub, sub_mul, ι_mul_ι_comm, ι_mul_ι_comm]

/-- The central elements, as a submodule. -/
def centralSub : Submodule ℂ (Λ n) where
  carrier := {c | ∀ x : Λ n, x * c = c * x}
  add_mem' := fun ha hb x => by rw [mul_add, add_mul, ha x, hb x]
  zero_mem' := fun x => by simp
  smul_mem' := fun r c hc x => by rw [mul_smul_comm, smul_mul_assoc, hc x]

theorem centralSub_mul {a b : Λ n} (ha : a ∈ centralSub (n := n)) (hb : b ∈ centralSub (n := n)) :
    a * b ∈ centralSub (n := n) := fun x => by
  rw [← mul_assoc, ha x, mul_assoc, hb x, mul_assoc]

theorem Dalg_le_central : Dalg n ≤ centralSub := by
  refine iSup_le fun q => ?_
  induction q with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact fun x => by simp
  | succ q ih =>
    rw [pow_succ]
    refine Submodule.mul_le.2 fun a ha b hb => centralSub_mul (ih ha) ?_
    have hle : Submodule.span ℂ (Dset n) ≤ centralSub := by
      rw [Submodule.span_le]
      rintro _ ⟨ij, rfl⟩ x
      exact Dc_central ij.1 ij.2 x
    exact hle hb

theorem Dalg_central {Q : Λ n} (hQ : Q ∈ Dalg n) (x : Λ n) : x * Q = Q * x := Dalg_le_central hQ x

/-! ## `Cov` -/

theorem αI_mem_Cov (k : ℕ) (I : Fin k → Fin n) {Q : Λ n} (hQ : Q ∈ Dalg n) : αI n k I * Q ∈ Cov n k :=
  Submodule.mul_mem_mul (Submodule.subset_span ⟨I, rfl⟩) hQ

theorem Cov_mul_Dalg {k : ℕ} {x Q : Λ n} (hx : x ∈ Cov n k) (hQ : Q ∈ Dalg n) : x * Q ∈ Cov n k :=
  Submodule.mul_induction_on (C := fun x => x * Q ∈ Cov n k) hx
    (fun s hs d hd => by rw [mul_assoc]; exact Submodule.mul_mem_mul hs (mul_mem_Dalg hd hQ))
    (fun x y hx hy => by rw [add_mul]; exact add_mem hx hy)

theorem Dalg_mul_Cov {k : ℕ} {x Q : Λ n} (hx : x ∈ Cov n k) (hQ : Q ∈ Dalg n) : Q * x ∈ Cov n k := by
  rw [← Dalg_central hQ x]; exact Cov_mul_Dalg hx hQ

theorem ι_α_mul_αI (i : Fin n) (k : ℕ) (I : Fin k → Fin n) :
    ι ℂ (α n i) * αI n k I = αI n (k + 1) (Fin.cons i I) := by
  rw [αI, αI, ιMulti_succ_apply]
  congr 2

theorem ι_α_mul_Cov (i : Fin n) {k : ℕ} {x : Λ n} (hx : x ∈ Cov n k) : ι ℂ (α n i) * x ∈ Cov n (k + 1) := by
  refine Submodule.mul_induction_on (C := fun x => ι ℂ (α n i) * x ∈ Cov n (k + 1)) hx
    (fun s hs d hd => ?_) (fun x y hx hy => by rw [mul_add]; exact add_mem hx hy)
  rw [← mul_assoc]
  refine Submodule.mul_mem_mul ?_ hd
  induction hs using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨I, rfl⟩ := hy
    rw [ι_α_mul_αI]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy

theorem Cov_zero_le : Cov n 0 ≤ Dalg n := by
  rw [Cov]
  have h1 : Submodule.span ℂ (Set.range (αI n 0)) = 1 := by
    rw [Submodule.one_eq_span]
    congr 1
    ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    constructor
    · rintro ⟨I, rfl⟩; simp [αI, ιMulti_apply]
    · rintro rfl; exact ⟨Fin.elim0, by simp [αI, ιMulti_apply]⟩
  rw [h1, one_mul]

/-! ## The operators on `Dalg` and `Cov` -/

theorem Fo_mul (x y : Λ n) : Fo n (x * y) = Fo n x * y + x * Fo n y := der_mul _ x y
theorem Ho_mul (x y : Λ n) : Ho n (x * y) = Ho n x * y + x * Ho n y := der_mul _ x y
theorem Eo_mul (x y : Λ n) : Eo n (x * y) = Eo n x * y + x * Eo n y := der_mul _ x y

/-- **A derivation killing a subspace kills its powers.** -/
theorem der_kills_pow (A : M n →ₗ[ℂ] M n) {S : Submodule ℂ (Λ n)} (hS : S ≤ LinearMap.ker (der A)) (q : ℕ) :
    S ^ q ≤ LinearMap.ker (der A) := by
  induction q with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact der_one A
  | succ q ih =>
    rw [pow_succ]
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    simp only [LinearMap.mem_ker] at ha hb ⊢
    rw [der_mul, ih ha, hS hb, zero_mul, mul_zero, add_zero]

theorem der_kills_Dalg (A : M n →ₗ[ℂ] M n) (hA : ∀ i j, der A (Dc n i j) = 0) {Q : Λ n} (hQ : Q ∈ Dalg n) :
    der A Q = 0 := by
  have hS : Submodule.span ℂ (Dset n) ≤ LinearMap.ker (der A) := by
    rw [Submodule.span_le]
    rintro _ ⟨ij, rfl⟩
    exact hA ij.1 ij.2
  have : Dalg n ≤ LinearMap.ker (der A) := iSup_le fun q => der_kills_pow A hS q
  exact this hQ

theorem der_Dc (A : M n →ₗ[ℂ] M n) (i j : Fin n) :
    der A (Dc n i j) = ι ℂ (A (α n i)) * ι ℂ (β n j) + ι ℂ (α n i) * ι ℂ (A (β n j)) -
      (ι ℂ (A (β n i)) * ι ℂ (α n j) + ι ℂ (β n i) * ι ℂ (A (α n j))) := by
  rw [Dc, map_sub, der_mul, der_mul, der_ι, der_ι, der_ι, der_ι]

theorem Fo_Dalg {Q : Λ n} (hQ : Q ∈ Dalg n) : Fo n Q = 0 :=
  der_kills_Dalg _ (fun i j => by rw [der_Dc]; simp) hQ

theorem Eo_Dalg {Q : Λ n} (hQ : Q ∈ Dalg n) : Eo n Q = 0 :=
  der_kills_Dalg _ (fun i j => by rw [der_Dc]; simp) hQ

theorem Ho_Dalg {Q : Λ n} (hQ : Q ∈ Dalg n) : Ho n Q = 0 :=
  der_kills_Dalg _ (fun i j => by rw [der_Dc]; simp) hQ

theorem Fo_αI (k : ℕ) (I : Fin k → Fin n) : Fo n (αI n k I) = 0 := by
  rw [Fo, αI, der_ιMulti_eigen _ k _ (fun _ => 0) (fun r => by simp)]
  simp

theorem Ho_αI (k : ℕ) (I : Fin k → Fin n) : Ho n (αI n k I) = (k : ℂ) • αI n k I := by
  rw [Ho, αI, der_ιMulti_eigen _ k _ (fun _ => 1) (fun r => by simp)]
  simp

/-- On a linear combination of `α_I`'s, a linear identity holds if it holds on each `α_I`. -/
theorem span_αI_induction {k : ℕ} {P : Λ n → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsmul : ∀ (c : ℂ) x, P x → P (c • x)) (hgen : ∀ I, P (αI n k I)) {s : Λ n}
    (hs : s ∈ Submodule.span ℂ (Set.range (αI n k))) : P s := by
  induction hs using Submodule.span_induction with
  | mem y hy => obtain ⟨I, rfl⟩ := hy; exact hgen I
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

theorem Cov_induction {k : ℕ} {P : Λ n → Prop} (hadd : ∀ x y, P x → P y → P (x + y))
    (hgen : ∀ s ∈ Submodule.span ℂ (Set.range (αI n k)), ∀ Q ∈ Dalg n, P (s * Q)) {x : Λ n} (hx : x ∈ Cov n k) :
    P x :=
  Submodule.mul_induction_on (C := P) hx hgen hadd

theorem span_αI_F_H {k : ℕ} {s : Λ n} (hs : s ∈ Submodule.span ℂ (Set.range (αI n k))) :
    Fo n s = 0 ∧ Ho n s = (k : ℂ) • s := by
  refine span_αI_induction (P := fun s => Fo n s = 0 ∧ Ho n s = (k : ℂ) • s) ⟨map_zero _, by simp⟩
    (fun x y hx hy => ⟨by rw [map_add, hx.1, hy.1, add_zero], by rw [map_add, hx.2, hy.2, smul_add]⟩)
    (fun c x hx => ⟨by rw [map_smul, hx.1, smul_zero], by rw [map_smul, hx.2, smul_comm]⟩)
    (fun I => ⟨Fo_αI k I, Ho_αI k I⟩) hs

theorem Cov_F {k : ℕ} {x : Λ n} (hx : x ∈ Cov n k) : Fo n x = 0 :=
  Cov_induction (P := fun x => Fo n x = 0) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
    (fun s hs Q hQ => by rw [Fo_mul, (span_αI_F_H hs).1, Fo_Dalg hQ, zero_mul, mul_zero, add_zero])
    hx

theorem Cov_H {k : ℕ} {x : Λ n} (hx : x ∈ Cov n k) : Ho n x = (k : ℂ) • x :=
  Cov_induction (P := fun x => Ho n x = (k : ℂ) • x) (fun x y hx hy => by rw [map_add, hx, hy, smul_add])
    (fun s hs Q hQ => by
      rw [Ho_mul, (span_αI_F_H hs).2, Ho_Dalg hQ, mul_zero, add_zero, smul_mul_assoc]) hx

/-- **`F E = k` on the highest-weight vectors of weight `k`.** -/
theorem Cov_FE {k : ℕ} {x : Λ n} (hx : x ∈ Cov n k) : Fo n (Eo n x) = (k : ℂ) • x := by
  have h := Fo_Eo x
  rw [Cov_F hx, map_zero, sub_zero, Cov_H hx] at h
  exact h

theorem HE_weight {x : Λ n} {μ : ℂ} (hx : Ho n x = μ • x) : Ho n (Eo n x) = (μ - 2) • Eo n x := by
  have h := Ho_Eo x
  rw [hx, map_smul] at h
  rw [sub_smul]
  linear_combination (norm := module) h

/-! ## Highest-weight vectors of negative weight vanish -/

instance : Module.Finite ℂ (Λ n) := Module.Finite.of_basis (bas n).ExteriorAlgebra

theorem FE_pow {k : ℤ} {y : Λ n} (hF : Fo n y = 0) (hH : Ho n y = (k : ℂ) • y) (j : ℕ) :
    Ho n ((Eo n)^[j] y) = ((k - 2 * j : ℤ) : ℂ) • (Eo n)^[j] y ∧
      Fo n ((Eo n)^[j + 1] y) = (((j + 1) * (k - j) : ℤ) : ℂ) • (Eo n)^[j] y := by
  induction j with
  | zero =>
    refine ⟨by simpa using hH, ?_⟩
    have h := Fo_Eo y
    rw [hF, map_zero, sub_zero, hH] at h
    simpa using h
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have h1 : Ho n ((Eo n)^[j + 1] y) = ((k - 2 * (j + 1 : ℕ) : ℤ) : ℂ) • (Eo n)^[j + 1] y := by
      rw [Function.iterate_succ_apply', HE_weight ih1]
      push_cast; ring_nf
    refine ⟨h1, ?_⟩
    have h := Fo_Eo ((Eo n)^[j + 1] y)
    rw [ih2, map_smul, h1] at h
    have e1 : (Eo n)^[j + 1 + 1] y = Eo n ((Eo n)^[j + 1] y) := Function.iterate_succ_apply' _ _ _
    have e2 : Eo n ((Eo n)^[j] y) = (Eo n)^[j + 1] y := (Function.iterate_succ_apply' _ _ _).symm
    rw [e2] at h
    rw [e1, sub_eq_iff_eq_add.1 h, ← add_smul]
    congr 1
    push_cast; ring

/-- **A highest-weight vector of negative weight is `0`.** -/
theorem neg_weight_zero {k : ℤ} (hk : k < 0) {y : Λ n} (hF : Fo n y = 0) (hH : Ho n y = (k : ℂ) • y) : y = 0 := by
  by_contra hy
  have hne : ∀ j, (Eo n)^[j] y ≠ 0 := by
    intro j
    induction j with
    | zero => exact hy
    | succ j ih =>
      intro h0
      have h := (FE_pow hF hH j).2
      rw [h0, map_zero] at h
      have hc : (((j + 1) * (k - j) : ℤ) : ℂ) ≠ 0 := by
        have : ((j + 1) * (k - j) : ℤ) ≠ 0 := by
          apply mul_ne_zero <;> omega
        exact_mod_cast this
      exact ih ((smul_eq_zero.1 h.symm).resolve_left hc)
  have hli : LinearIndependent ℂ (fun j : ℕ => (Eo n)^[j] y) :=
    Module.End.eigenvectors_linearIndependent' (Ho n) (fun j : ℕ => ((k - 2 * j : ℤ) : ℂ))
      (fun a b hab => by
        simp only at hab
        have : (k - 2 * (a : ℤ) : ℤ) = k - 2 * (b : ℤ) := by exact_mod_cast hab
        omega)
      _ (fun j => ⟨Module.End.mem_eigenspace_iff.2 (FE_pow hF hH j).1, hne j⟩)
  have := hli.finite_of_isNoetherian
  exact not_finite ℕ

end RH.CMTorus.HodgeRing
