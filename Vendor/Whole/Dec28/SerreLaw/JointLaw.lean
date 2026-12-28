import Vendor.Whole.Dec28.SerreLaw.Coprime
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The joint law at two primes on the supersingular networks

Tom, 2026-12-28: "Prove the joint law".

`Coprime.pairTrace` gives `(1/h) Tr c_a(T_q) c_b(T_r) → [a = b = 0]` for primes `q ≠ r`. Here that becomes a statement about
the joint spectrum. The two steps are symmetrized by one diagonal, the masses `1/w(x)` of the classes being the same at every
prime (`RH.FltInputs.ramanujan_every_level`), and they commute (`cycMat_mul_eq` at `a = b = 1`), so they have an orthonormal
basis of joint eigenvectors (`exists_joint_basis`, from Mathlib's `directSum_isInternal_of_commute`). On it:

* **`trace_eq_sum_of_eigen`**: the trace of `c_a(T_q) c_b(T_r)` is `Σᵢ c_a(λᵢ) c_b(μᵢ)` over the joint eigenvalues.
* **`JointLim`**, **`poly_span`**: the moments `(1/h) Σᵢ P(λᵢ/2√q) Q(μᵢ/2√r)` tend to `∫ P dμ_q · ∫ Q dμ_r` for every pair of
  polynomials, from the cyclic polynomials `c_a(2√q t)` (`cPoly`, of degree `a`, with `∫ c_a dμ_q = [a = 0]`, `planch_cPoly`).
* **`tendsto_of_jointLim`**: by Stone–Weierstrass in two variables (`exists_ev_near`), the same for every continuous `f`:
  `(1/h) Σᵢ f(λᵢ/2√q, μᵢ/2√r) → ∫∫ f(cos θ, cos φ) μ_q(θ) μ_r(φ) dθ dφ` (`jointPlanch`).
* **`jointLaw`**: on the supersingular networks at the levels for `q r`, the joint eigenvalue pairs of the two Ramanujan
  networks, with multiplicity, equidistribute in `μ_q ⊗ μ_r`. The eigenvalues at `q` and at `r` become independent, each with
  Serre's law.
-/

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000

noncomputable section

open Real Filter Topology Matrix Polynomial ModularCurve

namespace RH.SerreLaw

open RH.PastExtremal RH.GapSurvival RH.BoostRotation YangMills

/-! ## The cyclic polynomials in the law's variable -/

/-- `c_a(2√q t)`: `c₀ = p₀`, `c₁ = p₁`, `c_{k+2} = p_{k+2} − p_k`. -/
def cPoly (q : ℝ) : ℕ → ℝ[X]
  | 0 => hPoly q 0
  | 1 => hPoly q 1
  | k + 2 => hPoly q (k + 2) - hPoly q k

theorem cPoly_degree (q : ℝ) (hq : 0 < q) (k : ℕ) :
    (cPoly q k).natDegree = k ∧ (cPoly q k).leadingCoeff ≠ 0 := by
  have hc : (2 * √q) ≠ 0 := by positivity
  match k with
  | 0 =>
    obtain ⟨d, l⟩ := hPoly_degree q hq 0
    exact ⟨d, by rw [show cPoly q 0 = hPoly q 0 from rfl, l]; exact pow_ne_zero _ hc⟩
  | 1 =>
    obtain ⟨d, l⟩ := hPoly_degree q hq 1
    exact ⟨d, by rw [show cPoly q 1 = hPoly q 1 from rfl, l]; exact pow_ne_zero _ hc⟩
  | k + 2 =>
    obtain ⟨d2, l2⟩ := hPoly_degree q hq (k + 2)
    obtain ⟨d0, -⟩ := hPoly_degree q hq k
    have hlt : (hPoly q k).natDegree < (hPoly q (k + 2)).natDegree := by rw [d2, d0]; omega
    refine ⟨?_, ?_⟩
    · show (hPoly q (k + 2) - hPoly q k).natDegree = k + 2
      rw [natDegree_sub_eq_left_of_natDegree_lt hlt, d2]
    · show (hPoly q (k + 2) - hPoly q k).leadingCoeff ≠ 0
      rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt), l2]
      exact pow_ne_zero _ hc

theorem planch_hPoly {q : ℝ} (hq : 1 < q) (k : ℕ) :
    planch q (fun t => (hPoly q k).eval t) = if Even k then 1 else 0 := by
  unfold planch
  simp only [hPoly_eval]
  exact RH.HeckeAngleLaw.average_heckePow hq k

theorem planch_sub {q : ℝ} (hq : 1 < q) (P Q : ℝ[X]) :
    planch q (fun t => (P - Q).eval t) = planch q (fun t => P.eval t) - planch q (fun t => Q.eval t) := by
  have e : P - Q = P + (-1 : ℝ) • Q := by rw [neg_one_smul, sub_eq_add_neg]
  rw [e, planch_add hq, planch_smul]
  ring

/-- **The law integrates `c_a` to `[a = 0]`**: a non-backtracking walk on the tree closes only when it is empty. -/
theorem planch_cPoly {q : ℝ} (hq : 1 < q) (k : ℕ) :
    planch q (fun t => (cPoly q k).eval t) = if k = 0 then 1 else 0 := by
  match k with
  | 0 => rw [show cPoly q 0 = hPoly q 0 from rfl, planch_hPoly hq, if_pos Even.zero, if_pos rfl]
  | 1 => rw [show cPoly q 1 = hPoly q 1 from rfl, planch_hPoly hq, if_neg Nat.not_even_one, if_neg one_ne_zero]
  | k + 2 =>
    rw [show cPoly q (k + 2) = hPoly q (k + 2) - hPoly q k from rfl, planch_sub hq, planch_hPoly hq, planch_hPoly hq,
      if_neg (by omega : k + 2 ≠ 0)]
    have h : Even (k + 2) ↔ Even k := by
      constructor
      · rintro ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
      · rintro ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    by_cases hk : Even k
    · rw [if_pos (h.2 hk), if_pos hk, sub_self]
    · rw [if_neg (fun h' => hk (h.1 h')), if_neg hk, sub_self]

/-! ## The cyclic matrices on an eigenvector -/

theorem heckeMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) {S : Matrix ι ι ℝ} {v : ι → ℝ} {l : ℝ}
    (hv : S *ᵥ v = l • v) (k : ℕ) : heckeMat q S k *ᵥ v = heckePow q l k • v := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [heckeMat, heckePow]
    | 1, _ => simpa [heckeMat, heckePow] using hv
    | k + 2, ih =>
      show (S * heckeMat q S (k + 1) - q • heckeMat q S k) *ᵥ v = heckePow q l (k + 2) • v
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ih (k + 1) (by omega), Matrix.mulVec_smul, hv,
        Matrix.smul_mulVec, ih k (by omega)]
      simp only [heckePow]
      module

theorem hPoly_eval_div (q l : ℝ) (hq : 0 < q) (k : ℕ) : (hPoly q k).eval (l / (2 * √q)) = heckePow q l k := by
  rw [hPoly_eval, mul_div_cancel₀ _ (by positivity : (2 * √q) ≠ 0)]

/-- **`c_k(S) v = c_k(l) v` on an eigenvector**, `c_k` read in the law's variable `l/2√q`. -/
theorem cycMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℝ} (hq : 0 < q) {S : Matrix ι ι ℝ} {v : ι → ℝ}
    {l : ℝ} (hv : S *ᵥ v = l • v) (k : ℕ) : cycMat q S k *ᵥ v = (cPoly q k).eval (l / (2 * √q)) • v := by
  match k with
  | 0 => simp only [cycMat, cPoly, hPoly_eval_div q l hq, heckePow, Matrix.one_mulVec, one_smul]
  | 1 => simp only [cycMat, cPoly, hPoly_eval_div q l hq, heckePow, hv]
  | k + 2 =>
    have e : cycMat q S (k + 2) = heckeMat q S (k + 2) - heckeMat q S k :=
      eq_sub_of_add_eq (heckeMat_add_two q S k).symm
    rw [e, Matrix.sub_mulVec, heckeMat_mulVec q hv, heckeMat_mulVec q hv,
      show cPoly q (k + 2) = hPoly q (k + 2) - hPoly q k from rfl, eval_sub, hPoly_eval_div q l hq,
      hPoly_eval_div q l hq, sub_smul]

/-- **Conjugation commutes with the cyclic matrices.** -/
theorem cycMat_conj {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (T P Q : Matrix ι ι ℝ) (hQP : Q * P = 1)
    (hPQ : P * Q = 1) (k : ℕ) : cycMat q (P * T * Q) k = P * cycMat q T k * Q := by
  have hmul : ∀ X Y : Matrix ι ι ℝ, P * X * Q * (P * Y * Q) = P * (X * Y) * Q := fun X Y => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q P, hQP, Matrix.one_mul]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [cycMat, hPQ]
    | 1, _ => simp [cycMat]
    | 2, _ =>
      show P * T * Q * (P * T * Q) - (q + 1) • 1 = P * (T * T - (q + 1) • 1) * Q
      rw [hmul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPQ]
    | k + 3, ih =>
      show P * T * Q * cycMat q (P * T * Q) (k + 2) - q • cycMat q (P * T * Q) (k + 1) =
        P * (T * cycMat q T (k + 2) - q • cycMat q T (k + 1)) * Q
      rw [ih (k + 2) (by omega), ih (k + 1) (by omega), hmul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul]

/-! ## Two commuting symmetric matrices -/

/-- **Two commuting symmetric real matrices have an orthonormal basis of joint eigenvectors** (Mathlib's
`LinearMap.IsSymmetric.directSum_isInternal_of_commute` and its subordinate orthonormal basis). -/
theorem exists_joint_basis {n : Type*} [Fintype n] [DecidableEq n] {A B : Matrix n n ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hAB : A * B = B * A) :
    ∃ (u : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (x y : n → ℝ),
      ∀ a, A *ᵥ ⇑(u a) = x a • ⇑(u a) ∧ B *ᵥ ⇑(u a) = y a • ⇑(u a) := by
  letI : DecidableEq (ℝ × ℝ) := fun a b => instDecidableEqProd a b
  have hA' : (Matrix.toEuclideanLin A).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hB' : (Matrix.toEuclideanLin B).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hc : Commute (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) := by
    have h := congrArg (Matrix.toLpLin 2 2) hAB
    rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same] at h
    exact h
  have hV := LinearMap.IsSymmetric.directSum_isInternal_of_commute hA' hB' hc
  have hV' := LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hA' hB'
  -- only finitely many joint eigenspaces are nonzero
  letI := hV.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hW := DirectSum.isInternal_ne_bot_iff.mpr hV
  letI : DecidableEq {i : ℝ × ℝ // Module.End.eigenspace (Matrix.toEuclideanLin A) i.2 ⊓
      Module.End.eigenspace (Matrix.toEuclideanLin B) i.1 ≠ ⊥} := fun a b => Subtype.instDecidableEq a b
  have hW' := hV'.comp (Subtype.val_injective (p := fun i : ℝ × ℝ =>
    Module.End.eigenspace (Matrix.toEuclideanLin A) i.2 ⊓ Module.End.eigenspace (Matrix.toEuclideanLin B) i.1 ≠ ⊥))
  have hn : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
  set e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  refine ⟨(hW.subordinateOrthonormalBasis hn hW').reindex e,
    fun a => (hW.subordinateOrthonormalBasisIndex hn (e.symm a) hW').1.2,
    fun a => (hW.subordinateOrthonormalBasisIndex hn (e.symm a) hW').1.1, fun a => ?_⟩
  have hmem := hW.subordinateOrthonormalBasis_subordinate hn (e.symm a) hW'
  rw [OrthonormalBasis.reindex_apply]
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hmem
  rw [Module.End.mem_eigenspace_iff] at h1 h2
  exact ⟨by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp h1,
    by simpa [Matrix.toLpLin_apply] using congrArg WithLp.ofLp h2⟩

/-- **The trace over an orthonormal eigenbasis**: if `M uₐ = cₐ uₐ` for an orthonormal basis `u`, `Tr M = Σₐ cₐ`. -/
theorem trace_eq_sum_of_eigen {n : Type*} [Fintype n] [DecidableEq n] (u : OrthonormalBasis n ℝ (EuclideanSpace ℝ n))
    {M : Matrix n n ℝ} (c : n → ℝ) (hM : ∀ a, M *ᵥ ⇑(u a) = c a • ⇑(u a)) : M.trace = ∑ a, c a := by
  have h1 : M.trace = LinearMap.trace ℝ _ (Matrix.toLpLin 2 2 M) := by
    rw [Matrix.toLpLin_eq_toLin, Matrix.trace_toLin_eq]
  rw [h1, LinearMap.trace_eq_sum_inner _ u]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h2 : Matrix.toLpLin 2 2 M (u a) = c a • u a := by
    rw [Matrix.toLpLin_apply, hM a, WithLp.toLp_smul, WithLp.toLp_ofLp]
  rw [h2, real_inner_smul_right, real_inner_self_eq_norm_sq, u.orthonormal.1 a, one_pow, mul_one]

/-! ## The network's eigenvalues are bounded by the vacuum -/

/-- `Serre.netEig_mem` for any eigenvector: every eigenvalue of the symmetrized step but the vacuum's is a network value. -/
theorem eig_mem {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) {v : ι → ℝ} {l : ℝ} (hv0 : v ≠ 0)
    (hmv : symStep F *ᵥ v = l • v) (hk : l ≠ (F.q : ℝ) + 1) : l ∈ (brandtStep F).vals := by
  have hrow : ∀ i, ∑ j, symStep F i j * v j = l * v i := fun i => by
    have := congrFun hmv i
    simpa [Matrix.mulVec, dotProduct] using this
  have horth : ∑ i, √(F.mass i) * v i = 0 := by
    have h1 : ∑ i, √(F.mass i) * (∑ j, symStep F i j * v j) = l * ∑ i, √(F.mass i) * v i := by
      simp_rw [hrow]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, √(F.mass i) * (∑ j, symStep F i j * v j) = ((F.q : ℝ) + 1) * ∑ i, √(F.mass i) * v i := by
      calc ∑ i, √(F.mass i) * (∑ j, symStep F i j * v j)
          = ∑ j, v j * ∑ i, symStep F j i * √(F.mass i) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [symStep_symm]; ring
        _ = ∑ j, v j * (((F.q : ℝ) + 1) * √(F.mass j)) := by simp_rw [symStep_vacuum]
        _ = ((F.q : ℝ) + 1) * ∑ i, √(F.mass i) * v i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : (l - ((F.q : ℝ) + 1)) * ∑ i, √(F.mass i) * v i = 0 := by rw [sub_mul]; linarith
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hk)
  refine ⟨fun i => v i / √(F.mass i), ?_, ?_, ?_⟩
  · intro h
    apply hv0
    funext i
    have := congrFun h i
    simp only [Pi.zero_apply, div_eq_zero_iff] at this
    rcases this with h' | h'
    · exact h'
    · exact absurd h' (sqrt_mass_pos F i).ne'
  · rw [← horth]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs := sqrt_mass_pos F i
    have := Real.sq_sqrt (F.mass_pos i).le
    field_simp
    rw [this]
    ring
  · intro i
    have hi := sqrt_mass_pos F i
    have hsum : ∑ j, (F.count i j : ℝ) * (v j / √(F.mass j)) = (∑ j, symStep F i j * v j) / √(F.mass i) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold symStep
      field_simp [(sqrt_mass_pos F j).ne']
    rw [hsum, hrow]
    field_simp

/-- **On a Ramanujan network every eigenvalue is at most the vacuum's** `q + 1` in size. -/
theorem abs_eig_le {ι : Type} [Fintype ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) {v : ι → ℝ} {l : ℝ} (hv0 : v ≠ 0)
    (hmv : symStep F *ᵥ v = l • v) : |l| ≤ (F.q : ℝ) + 1 := by
  have hq0 : (0 : ℝ) ≤ F.q := Nat.cast_nonneg _
  have h2 : 2 * √(F.q : ℝ) ≤ (F.q : ℝ) + 1 := by nlinarith [sq_nonneg (√(F.q : ℝ) - 1), Real.sq_sqrt hq0]
  by_cases hk : l = (F.q : ℝ) + 1
  · rw [hk, abs_of_nonneg (by positivity)]
  · have hmem : l ∈ networkVals F.q := ⟨ι, inferInstance, F, rfl, hR, eig_mem F hv0 hmv hk⟩
    have hb := (RH.WaveDoors.band_iff_abs hq0).1 (networkVals_band hmem)
    linarith

/-! ## Joint moments -/

/-- **The joint moment limit for one pair of polynomials**: `(1/h) Σᵢ P(xᵢ) Q(yᵢ) → ∫ P dμ_q · ∫ Q dμ_r`. -/
def JointLim {ι : ℕ → Type} [∀ j, Fintype (ι j)] (x y : ∀ j, ι j → ℝ) (q r : ℝ) (P Q : ℝ[X]) : Prop :=
  Tendsto (fun j => (Fintype.card (ι j) : ℝ)⁻¹ * ∑ i, P.eval (x j i) * Q.eval (y j i)) atTop
    (𝓝 (planch q (fun t => P.eval t) * planch r (fun t => Q.eval t)))

section Joint

variable {ι : ℕ → Type} [∀ j, Fintype (ι j)] (x y : ∀ j, ι j → ℝ) {q r : ℝ}

theorem jointLim_add_left (hq : 1 < q) {P₁ P₂ Q : ℝ[X]} (h₁ : JointLim x y q r P₁ Q) (h₂ : JointLim x y q r P₂ Q) :
    JointLim x y q r (P₁ + P₂) Q := by
  unfold JointLim at *
  rw [planch_add hq, add_mul]
  refine (h₁.add h₂).congr fun j => ?_
  simp only [eval_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem jointLim_smul_left (c : ℝ) {P Q : ℝ[X]} (h : JointLim x y q r P Q) : JointLim x y q r (c • P) Q := by
  unfold JointLim at *
  rw [planch_smul, mul_assoc]
  refine (h.const_mul c).congr fun j => ?_
  simp only [eval_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem jointLim_add_right (hr : 1 < r) {P Q₁ Q₂ : ℝ[X]} (h₁ : JointLim x y q r P Q₁) (h₂ : JointLim x y q r P Q₂) :
    JointLim x y q r P (Q₁ + Q₂) := by
  unfold JointLim at *
  rw [planch_add hr, mul_add]
  refine (h₁.add h₂).congr fun j => ?_
  simp only [eval_add, mul_add, Finset.sum_add_distrib]

theorem jointLim_smul_right (c : ℝ) {P Q : ℝ[X]} (h : JointLim x y q r P Q) : JointLim x y q r P (c • Q) := by
  unfold JointLim at *
  rw [planch_smul, mul_left_comm]
  refine (h.const_mul c).congr fun j => ?_
  simp only [eval_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end Joint

/-- **A family of polynomials of every degree spans**: a property closed under sums and scalars that holds on polynomials
`B k` of degree `k` with nonzero leading coefficient holds for every polynomial. -/
theorem poly_span {M : ℝ[X] → Prop} (B : ℕ → ℝ[X]) (hB : ∀ k, (B k).natDegree = k ∧ (B k).leadingCoeff ≠ 0)
    (hadd : ∀ P Q, M P → M Q → M (P + Q)) (hsmul : ∀ (c : ℝ) P, M P → M (c • P)) (hb : ∀ k, M (B k))
    (P : ℝ[X]) : M P := by
  suffices H : ∀ n : ℕ, ∀ P : ℝ[X], P.natDegree ≤ n → M P from H _ P le_rfl
  intro n
  induction n with
  | zero =>
    intro P hP
    rw [eq_C_of_natDegree_le_zero hP]
    obtain ⟨d0, l0⟩ := hB 0
    have hlc : (B 0).leadingCoeff = (B 0).coeff 0 := by rw [leadingCoeff, d0]
    rw [hlc] at l0
    set b := (B 0).coeff 0 with hbdef
    have hB0 : B 0 = C b := eq_C_of_natDegree_eq_zero d0
    have e : C (P.coeff 0) = (P.coeff 0 / b) • B 0 := by
      rw [hB0, smul_C, smul_eq_mul, div_mul_cancel₀ _ l0]
    rw [e]
    exact hsmul _ _ (hb 0)
  | succ n ih =>
    intro P hP
    obtain ⟨dH, lH⟩ := hB (n + 1)
    have hQ : (P - (P.coeff (n + 1) / (B (n + 1)).leadingCoeff) • B (n + 1)).natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_sub, coeff_smul, smul_eq_mul]
      rcases Nat.lt_or_ge (n + 1) N with h1 | h1
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP h1),
          coeff_eq_zero_of_natDegree_lt (p := B (n + 1)) (by rw [dH]; exact h1)]
        ring
      · have hN1 : N = n + 1 := by omega
        subst hN1
        have e : (B (n + 1)).coeff (n + 1) = (B (n + 1)).leadingCoeff := by rw [leadingCoeff, dH]
        rw [e, div_mul_cancel₀ _ lH, sub_self]
    have e : P = (P - (P.coeff (n + 1) / (B (n + 1)).leadingCoeff) • B (n + 1)) +
        (P.coeff (n + 1) / (B (n + 1)).leadingCoeff) • B (n + 1) := (sub_add_cancel _ _).symm
    rw [e]
    exact hadd _ _ (ih _ hQ) (hsmul _ _ (hb (n + 1)))

/-! ## The product law -/

/-- The inner integral `∫₀^π f(cos θ, cos φ) μ_r(φ) dφ`. -/
def innerPl (r : ℝ) (f : ℝ × ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..π, f (cos θ, cos φ) * RH.HeckeAngleLaw.plancherel r φ

/-- **The product of the two Plancherel laws**: `∫∫ f(cos θ, cos φ) μ_q(θ) μ_r(φ) dθ dφ`. -/
def jointPlanch (q r : ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, innerPl r f θ * RH.HeckeAngleLaw.plancherel q θ

theorem integrand_continuous {r : ℝ} (hr : 1 < r) {f : ℝ × ℝ → ℝ} (hf : Continuous f) (θ : ℝ) :
    Continuous fun φ => f (cos θ, cos φ) * RH.HeckeAngleLaw.plancherel r φ := by
  have hw := plancherel_continuous hr
  fun_prop

theorem innerPl_continuous {r : ℝ} (hr : 1 < r) {f : ℝ × ℝ → ℝ} (hf : Continuous f) : Continuous (innerPl r f) := by
  have hw := plancherel_continuous hr
  unfold innerPl
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 π
  show Continuous fun p : ℝ × ℝ => f (cos p.1, cos p.2) * RH.HeckeAngleLaw.plancherel r p.2
  fun_prop

theorem outer_continuous {q r : ℝ} (hq : 1 < q) (hr : 1 < r) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous fun θ => innerPl r f θ * RH.HeckeAngleLaw.plancherel q θ :=
  (innerPl_continuous hr hf).mul (plancherel_continuous hq)

theorem jointPlanch_add {q r : ℝ} (hq : 1 < q) (hr : 1 < r) {f g : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) : jointPlanch q r (fun z => f z + g z) = jointPlanch q r f + jointPlanch q r g := by
  have hin : ∀ θ, innerPl r (fun z => f z + g z) θ = innerPl r f θ + innerPl r g θ := fun θ => by
    unfold innerPl
    rw [← intervalIntegral.integral_add ((integrand_continuous hr hf θ).intervalIntegrable 0 π)
      ((integrand_continuous hr hg θ).intervalIntegrable 0 π)]
    congr 1
    funext φ
    simp only [add_mul]
  unfold jointPlanch
  rw [← intervalIntegral.integral_add ((outer_continuous hq hr hf).intervalIntegrable 0 π)
    ((outer_continuous hq hr hg).intervalIntegrable 0 π)]
  congr 1
  funext θ
  rw [hin θ, add_mul]

theorem jointPlanch_sub {q r : ℝ} (hq : 1 < q) (hr : 1 < r) {f g : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hg : Continuous g) : jointPlanch q r (fun z => f z - g z) = jointPlanch q r f - jointPlanch q r g := by
  have hin : ∀ θ, innerPl r (fun z => f z - g z) θ = innerPl r f θ - innerPl r g θ := fun θ => by
    unfold innerPl
    rw [← intervalIntegral.integral_sub ((integrand_continuous hr hf θ).intervalIntegrable 0 π)
      ((integrand_continuous hr hg θ).intervalIntegrable 0 π)]
    congr 1
    funext φ
    simp only [sub_mul]
  unfold jointPlanch
  rw [← intervalIntegral.integral_sub ((outer_continuous hq hr hf).intervalIntegrable 0 π)
    ((outer_continuous hq hr hg).intervalIntegrable 0 π)]
  congr 1
  funext θ
  rw [hin θ, sub_mul]

theorem abs_innerPl_le {r : ℝ} (hr : 1 < r) {f : ℝ × ℝ → ℝ} (hf : Continuous f) {ε : ℝ}
    (hb : ∀ s t : ℝ, s ∈ Set.Icc (-1 : ℝ) 1 → t ∈ Set.Icc (-1 : ℝ) 1 → |f (s, t)| ≤ ε) (θ : ℝ) :
    |innerPl r f θ| ≤ ε := by
  have hw := plancherel_continuous hr
  unfold innerPl
  calc |∫ φ in (0 : ℝ)..π, f (cos θ, cos φ) * RH.HeckeAngleLaw.plancherel r φ|
      ≤ ∫ φ in (0 : ℝ)..π, |f (cos θ, cos φ) * RH.HeckeAngleLaw.plancherel r φ| :=
        intervalIntegral.abs_integral_le_integral_abs pi_pos.le
    _ ≤ ∫ φ in (0 : ℝ)..π, ε * RH.HeckeAngleLaw.plancherel r φ := by
        refine intervalIntegral.integral_mono_on pi_pos.le
          ((integrand_continuous hr hf θ).abs.intervalIntegrable 0 π)
          ((continuous_const.mul hw).intervalIntegrable 0 π) fun φ _ => ?_
        rw [abs_mul, abs_of_nonneg (plancherel_nonneg hr φ)]
        exact mul_le_mul_of_nonneg_right (hb _ _ ⟨neg_one_le_cos θ, cos_le_one θ⟩ ⟨neg_one_le_cos φ, cos_le_one φ⟩)
          (plancherel_nonneg hr φ)
    _ = ε := by rw [intervalIntegral.integral_const_mul, RH.HeckeAngleLaw.plancherel_mass hr, mul_one]

/-- **The product law has mass `1`**: a function at most `ε` in size on `[−1, 1]²` integrates to at most `ε`. -/
theorem abs_jointPlanch_le {q r : ℝ} (hq : 1 < q) (hr : 1 < r) {f : ℝ × ℝ → ℝ} (hf : Continuous f) {ε : ℝ}
    (hb : ∀ s t : ℝ, s ∈ Set.Icc (-1 : ℝ) 1 → t ∈ Set.Icc (-1 : ℝ) 1 → |f (s, t)| ≤ ε) :
    |jointPlanch q r f| ≤ ε := by
  have hw := plancherel_continuous hq
  unfold jointPlanch
  calc |∫ θ in (0 : ℝ)..π, innerPl r f θ * RH.HeckeAngleLaw.plancherel q θ|
      ≤ ∫ θ in (0 : ℝ)..π, |innerPl r f θ * RH.HeckeAngleLaw.plancherel q θ| :=
        intervalIntegral.abs_integral_le_integral_abs pi_pos.le
    _ ≤ ∫ θ in (0 : ℝ)..π, ε * RH.HeckeAngleLaw.plancherel q θ := by
        refine intervalIntegral.integral_mono_on pi_pos.le
          ((outer_continuous hq hr hf).abs.intervalIntegrable 0 π)
          ((continuous_const.mul hw).intervalIntegrable 0 π) fun θ _ => ?_
        rw [abs_mul, abs_of_nonneg (plancherel_nonneg hq θ)]
        exact mul_le_mul_of_nonneg_right (abs_innerPl_le hr hf hb θ) (plancherel_nonneg hq θ)
    _ = ε := by rw [intervalIntegral.integral_const_mul, RH.HeckeAngleLaw.plancherel_mass hq, mul_one]

/-- **On products the law factors**: `∫∫ P(x) Q(y) = ∫ P dμ_q · ∫ Q dμ_r`. -/
theorem jointPlanch_poly (q r : ℝ) (P Q : ℝ[X]) :
    jointPlanch q r (fun z => P.eval z.1 * Q.eval z.2) =
      planch q (fun t => P.eval t) * planch r (fun t => Q.eval t) := by
  have h1 : ∀ θ : ℝ, innerPl r (fun z => P.eval z.1 * Q.eval z.2) θ =
      P.eval (cos θ) * planch r (fun t => Q.eval t) := fun θ => by
    simp only [innerPl, planch]
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext φ
    ring
  simp only [jointPlanch, h1, planch]
  rw [← intervalIntegral.integral_mul_const]
  congr 1
  funext θ
  ring

/-! ## Stone–Weierstrass in two variables -/

/-- A polynomial in two variables, as a function on the plane. -/
def ev (P : MvPolynomial (Fin 2) ℝ) (z : ℝ × ℝ) : ℝ := MvPolynomial.eval ![z.1, z.2] P

theorem vec_continuous : Continuous fun z : ℝ × ℝ => (![z.1, z.2] : Fin 2 → ℝ) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa using continuous_fst
  · simpa using continuous_snd

theorem ev_continuous (P : MvPolynomial (Fin 2) ℝ) : Continuous (ev P) :=
  (MvPolynomial.continuous_eval P).comp vec_continuous

theorem aeval_pt {K : Type*} [TopologicalSpace K] (g : Fin 2 → C(K, ℝ)) (P : MvPolynomial (Fin 2) ℝ) (p : K) :
    (MvPolynomial.aeval g P) p = MvPolynomial.eval (fun i => g i p) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

/-- **Stone–Weierstrass on a box**: every continuous function of two variables is uniformly near a polynomial on
`[−c₁, c₁] × [−c₂, c₂]`. -/
theorem exists_ev_near (c₁ c₂ : ℝ) (f : ℝ × ℝ → ℝ) (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial (Fin 2) ℝ, ∀ z ∈ Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-c₂) c₂, |ev P z - f z| < ε := by
  set S : Set (ℝ × ℝ) := Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-c₂) c₂ with hS
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let co : Fin 2 → C(S, ℝ) := fun i =>
    ⟨fun p => (![p.1.1, p.1.2] : Fin 2 → ℝ) i, (continuous_apply i).comp (vec_continuous.comp continuous_subtype_val)⟩
  let A : Subalgebra ℝ C(S, ℝ) := (MvPolynomial.aeval co).range
  have hco : ∀ i, co i ∈ A := fun i =>
    (MvPolynomial.aeval co).mem_range.2 ⟨MvPolynomial.X i, MvPolynomial.aeval_X co i⟩
  have hsep : A.SeparatesPoints := by
    intro p p' hne
    by_cases h1 : p.1.1 = p'.1.1
    · have h2 : p.1.2 ≠ p'.1.2 := fun h2 => hne (Subtype.ext (Prod.ext h1 h2))
      exact ⟨co 1, ⟨co 1, hco 1, rfl⟩, by simpa [co] using h2⟩
    · exact ⟨co 0, ⟨co 0, hco 0, rfl⟩, by simpa [co] using h1⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep
    (fun p : S => f p.1) (hf.comp continuous_subtype_val) ε hε
  obtain ⟨P, hP⟩ := (MvPolynomial.aeval co).mem_range.1 g.2
  refine ⟨P, fun z hz => ?_⟩
  have h := hg ⟨z, hz⟩
  rw [← hP, aeval_pt, Real.norm_eq_abs] at h
  exact h

/-- **The joint law from the joint moments**: points in a fixed box whose moments `(1/h) Σ P(xᵢ) Q(yᵢ)` tend to the product
law's for every pair of polynomials equidistribute in the product law: `(1/h) Σ f(xᵢ, yᵢ) → ∫∫ f` for every continuous `f`. -/
theorem tendsto_of_jointLim {ι : ℕ → Type} [∀ j, Fintype (ι j)] (x y : ∀ j, ι j → ℝ) {q r : ℝ} (hq : 1 < q)
    (hr : 1 < r) {c₁ c₂ : ℝ} (hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hx : ∀ j i, |x j i| ≤ c₁) (hy : ∀ j i, |y j i| ≤ c₂)
    (hJ : ∀ P Q : ℝ[X], JointLim x y q r P Q) (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    Tendsto (fun j => (Fintype.card (ι j) : ℝ)⁻¹ * ∑ i, f (x j i, y j i)) atTop (𝓝 (jointPlanch q r f)) := by
  -- every polynomial of two variables
  have hev : ∀ P : MvPolynomial (Fin 2) ℝ, Tendsto (fun j => (Fintype.card (ι j) : ℝ)⁻¹ * ∑ i, ev P (x j i, y j i))
      atTop (𝓝 (jointPlanch q r (ev P))) := by
    intro P
    induction P using MvPolynomial.induction_on' with
    | monomial u c =>
      have he : ev (MvPolynomial.monomial u c) = fun z => (C c * X ^ (u 0)).eval z.1 * (X ^ (u 1) : ℝ[X]).eval z.2 := by
        funext z
        simp [ev, MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, mul_assoc]
      rw [he, jointPlanch_poly]
      exact hJ (C c * X ^ (u 0)) (X ^ (u 1))
    | add P Q hP hQ =>
      have he : ev (P + Q) = fun z => ev P z + ev Q z := funext fun z => by simp [ev]
      rw [he, jointPlanch_add hq hr (ev_continuous P) (ev_continuous Q)]
      refine (hP.add hQ).congr fun j => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
  have hbox : ∀ j i, (x j i, y j i) ∈ Set.Icc (-c₁) c₁ ×ˢ Set.Icc (-c₂) c₂ := fun j i =>
    ⟨abs_le.1 (hx j i), abs_le.1 (hy j i)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨P, hP⟩ := exists_ev_near c₁ c₂ f hf (by positivity : 0 < ε / 3)
  -- the law
  have hlaw : |jointPlanch q r f - jointPlanch q r (ev P)| ≤ ε / 3 := by
    rw [← jointPlanch_sub hq hr hf (ev_continuous P)]
    refine abs_jointPlanch_le hq hr (hf.sub (ev_continuous P)) fun s t hs ht => ?_
    have h := hP (s, t) ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    rw [abs_sub_comm] at h
    exact h.le
  -- the points
  have hpts : ∀ j, |(Fintype.card (ι j) : ℝ)⁻¹ * ∑ i, f (x j i, y j i) -
      (Fintype.card (ι j) : ℝ)⁻¹ * ∑ i, ev P (x j i, y j i)| ≤ ε / 3 := by
    intro j
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
    have hs : |∑ i, (f (x j i, y j i) - ev P (x j i, y j i))| ≤ (Fintype.card (ι j) : ℝ) * (ε / 3) := by
      calc |∑ i, (f (x j i, y j i) - ev P (x j i, y j i))| ≤ ∑ i, |f (x j i, y j i) - ev P (x j i, y j i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : ι j, ε / 3 := Finset.sum_le_sum fun i _ => by
            have h := hP _ (hbox j i)
            rw [abs_sub_comm] at h
            exact h.le
        _ = (Fintype.card (ι j) : ℝ) * (ε / 3) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rcases (Nat.cast_nonneg (Fintype.card (ι j)) : (0 : ℝ) ≤ _).eq_or_lt with hc | hc
    · rw [← hc, _root_.inv_zero, zero_mul]
      positivity
    · calc (Fintype.card (ι j) : ℝ)⁻¹ * |∑ i, (f (x j i, y j i) - ev P (x j i, y j i))|
          ≤ (Fintype.card (ι j) : ℝ)⁻¹ * ((Fintype.card (ι j) : ℝ) * (ε / 3)) :=
            mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hc.le)
        _ = ε / 3 := by field_simp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hev P) (ε / 3) (by positivity)
  refine ⟨N, fun j hj => ?_⟩
  have h1 : |(Fintype.card (ι j) : ℝ)⁻¹ * ∑ i, ev P (x j i, y j i) - jointPlanch q r (ev P)| < ε / 3 := by
    have := hN j hj
    rwa [Real.dist_eq] at this
  rw [Real.dist_eq]
  show |(Fintype.card (ι j) : ℝ)⁻¹ * ∑ i, f (x j i, y j i) - jointPlanch q r f| < ε
  have t1 := abs_sub_le ((Fintype.card (ι j) : ℝ)⁻¹ * ∑ i, f (x j i, y j i))
    ((Fintype.card (ι j) : ℝ)⁻¹ * ∑ i, ev P (x j i, y j i)) (jointPlanch q r (ev P))
  have t2 := abs_sub_le ((Fintype.card (ι j) : ℝ)⁻¹ * ∑ i, f (x j i, y j i)) (jointPlanch q r (ev P))
    (jointPlanch q r f)
  rw [abs_sub_comm (jointPlanch q r f)] at hlaw
  linarith [hpts j]

/-! ## The networks -/

section Networks

open RH.PastExtremal.HeckeMatrix RH.PastExtremal.SupersingularSerre

/-- **The Ramanujan network at `ℓ` on the classes at the `j`-th level for `L`**, with the FLT body's counts and the masses
`1/w(x)`, the same at every `ℓ` (`RH.FltInputs.ramanujan_every_level`). -/
theorem exists_fam (L ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (j : ℕ) (hℓp : ℓ ≠ level L j) :
    ∃ F : HalfStepFamily (vert L j), F.q = ℓ ∧ cntMat F = ssStep L ℓ j ∧
      (∀ i, F.mass i = 1 / (placeWidthChar (level L j) 1 i.1 : ℝ)) ∧ F.Ramanujan := by
  haveI : NeZero ((⟨ℓ, hℓ⟩ : Nat.Primes) : ℕ) := ‹NeZero ℓ›
  obtain ⟨F, h1, h2, h3, h4⟩ := RH.FltInputs.ramanujan_every_level (level L j) (level_prime L j) (vring L j)
    (vring_spec L j) ⟨ℓ, hℓ⟩ hℓp (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional (fld L j) 1 ℓ)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional (fld L j) 1 ℓ)
  refine ⟨F, h1, ?_, h3, h4⟩
  ext a b
  show (F.count a b : ℝ) = (ssHeckeMatrixC (level L j) (fld L j) 1 ℓ _ _ b a : ℝ)
  exact_mod_cast h2 a b

/-- **The joint law at two primes**: for primes `q ≠ r`, on the supersingular classes at the levels for `q r`, the Ramanujan
networks of degree `q` and of degree `r` (the FLT body's counts) have an orthonormal basis of joint eigenvectors of their
symmetrized steps, and the joint eigenvalue pairs, with multiplicity and divided by `2√q` and `2√r`, equidistribute in the
product of Serre's two laws: `(1/h) Σₐ f(xₐ, yₐ) → ∫∫ f(cos θ, cos φ) μ_q(θ) μ_r(φ)` for every continuous `f`. -/
theorem jointLaw (q r : Nat.Primes) (hqr : (q : ℕ) ≠ r) :
    haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
    haveI : NeZero (r : ℕ) := ⟨r.2.ne_zero⟩
    ∃ (Fq Fr : ∀ j, HalfStepFamily (vert ((q : ℕ) * r) j))
      (u : ∀ j, OrthonormalBasis (vert ((q : ℕ) * r) j) ℝ (EuclideanSpace ℝ (vert ((q : ℕ) * r) j)))
      (x y : ∀ j, vert ((q : ℕ) * r) j → ℝ),
      (∀ j, (Fq j).q = q ∧ (Fr j).q = r ∧ (Fq j).Ramanujan ∧ (Fr j).Ramanujan ∧
        cntMat (Fq j) = ssStep ((q : ℕ) * r) q j ∧ cntMat (Fr j) = ssStep ((q : ℕ) * r) r j) ∧
      (∀ j a, symStep (Fq j) *ᵥ ⇑(u j a) = (2 * √((q : ℕ) : ℝ) * x j a) • ⇑(u j a) ∧
        symStep (Fr j) *ᵥ ⇑(u j a) = (2 * √((r : ℕ) : ℝ) * y j a) • ⇑(u j a)) ∧
      ∀ f : ℝ × ℝ → ℝ, Continuous f →
        Tendsto (fun j => (Fintype.card (vert ((q : ℕ) * r) j) : ℝ)⁻¹ * ∑ a, f (x j a, y j a)) atTop
          (𝓝 (jointPlanch ((q : ℕ) : ℝ) ((r : ℕ) : ℝ) f)) := by
  haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
  haveI : NeZero (r : ℕ) := ⟨r.2.ne_zero⟩
  have hpt := pairTrace q r hqr
  obtain ⟨L, hL⟩ : ∃ L, L = (q : ℕ) * r := ⟨_, rfl⟩
  rw [← hL]
  rw [← hL] at hpt
  have hq2 := q.2.two_le
  have hr2 := r.2.two_le
  have hLq : (q : ℕ) ≤ L := hL ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hLr : (r : ℕ) ≤ L := hL ▸ Nat.le_mul_of_pos_left _ (by omega)
  have hqp : ∀ j, (q : ℕ) ≠ level L j := fun j => by have := le_level L j; omega
  have hrp : ∀ j, (r : ℕ) ≠ level L j := fun j => by have := le_level L j; omega
  have hp5 : ∀ j, 5 ≤ level L j := fun j => le_trans (by omega) (le_level L j)
  have hq1 : (1 : ℝ) < ((q : ℕ) : ℝ) := by exact_mod_cast (show 1 < (q : ℕ) by omega)
  have hr1 : (1 : ℝ) < ((r : ℕ) : ℝ) := by exact_mod_cast (show 1 < (r : ℕ) by omega)
  have hq0 : (0 : ℝ) < ((q : ℕ) : ℝ) := by linarith
  have hr0 : (0 : ℝ) < ((r : ℕ) : ℝ) := by linarith
  have hsq' : (0 : ℝ) < 2 * √((q : ℕ) : ℝ) := mul_pos two_pos (Real.sqrt_pos.2 hq0)
  have hsr' : (0 : ℝ) < 2 * √((r : ℕ) : ℝ) := mul_pos two_pos (Real.sqrt_pos.2 hr0)
  have hsq : (2 * √((q : ℕ) : ℝ)) ≠ 0 := hsq'.ne'
  have hsr : (2 * √((r : ℕ) : ℝ)) ≠ 0 := hsr'.ne'
  choose Fq hFq using fun j => exists_fam L q q.2 j (hqp j)
  choose Fr hFr using fun j => exists_fam L r r.2 j (hrp j)
  -- one diagonal symmetrizes both steps
  obtain ⟨D, hD⟩ : ∃ D : ∀ j, Matrix (vert L j) (vert L j) ℝ, ∀ j, D j = diagonal fun i => √((Fq j).mass i) :=
    ⟨_, fun j => rfl⟩
  obtain ⟨Di, hDi⟩ : ∃ Di : ∀ j, Matrix (vert L j) (vert L j) ℝ,
      ∀ j, Di j = diagonal fun i => (√((Fq j).mass i))⁻¹ := ⟨_, fun j => rfl⟩
  have hQP : ∀ j, Di j * D j = 1 := fun j => by
    rw [hD, hDi, diagonal_mul_diagonal]
    conv_rhs => rw [← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (sqrt_mass_pos _ i).ne'
  have hPQ : ∀ j, D j * Di j = 1 := fun j => by
    rw [hD, hDi, diagonal_mul_diagonal]
    conv_rhs => rw [← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (sqrt_mass_pos _ i).ne'
  have hSq : ∀ j, symStep (Fq j) = D j * ssStep L q j * Di j := fun j => by
    rw [symStep_eq_conj, (hFq j).2.1, hD, hDi]
  have hSr : ∀ j, symStep (Fr j) = D j * ssStep L r j * Di j := fun j => by
    have hm : ∀ i, (Fr j).mass i = (Fq j).mass i := fun i => by rw [(hFr j).2.2.1 i, (hFq j).2.2.1 i]
    rw [symStep_eq_conj, (hFr j).2.1, hD, hDi]
    simp only [hm]
  have hmul : ∀ j (A B : Matrix (vert L j) (vert L j) ℝ), D j * A * Di j * (D j * B * Di j) = D j * (A * B) * Di j :=
    fun j A B => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Di j) (D j), hQP j, Matrix.one_mul]
  -- the two steps commute
  have hcomm : ∀ j, ssStep L q j * ssStep L r j = ssStep L r j * ssStep L q j := fun j => by
    have h1 := cycMat_mul_eq q r hqr L 1 1 j (hp5 j) (hqp j) (hrp j)
    have h2 := cycMat_mul_eq r q (Ne.symm hqr) L 1 1 j (hp5 j) (hrp j) (hqp j)
    simp only [cycMat] at h1 h2
    rw [h1, h2, nmat_congr (p := level L j) (K := fld L j) (mul_comm ((r : ℕ) ^ 1) ((q : ℕ) ^ 1))
      (pd ((r : ℕ) ^ 1 * (q : ℕ) ^ 1)) (pd ((q : ℕ) ^ 1 * (r : ℕ) ^ 1))]
  have hSS : ∀ j, symStep (Fq j) * symStep (Fr j) = symStep (Fr j) * symStep (Fq j) := fun j => by
    rw [hSq, hSr, hmul, hmul, hcomm]
  choose u lq lr hu using fun j => exists_joint_basis (symStep_isHermitian (Fq j)) (symStep_isHermitian (Fr j)) (hSS j)
  -- the trace over the joint basis
  have htr : ∀ j a' b', (cycMat ((q : ℕ) : ℝ) (ssStep L q j) a' * cycMat ((r : ℕ) : ℝ) (ssStep L r j) b').trace =
      ∑ a, (cPoly ((q : ℕ) : ℝ) a').eval (lq j a / (2 * √((q : ℕ) : ℝ))) *
        (cPoly ((r : ℕ) : ℝ) b').eval (lr j a / (2 * √((r : ℕ) : ℝ))) := by
    intro j a' b'
    have hconj : (cycMat ((q : ℕ) : ℝ) (symStep (Fq j)) a' * cycMat ((r : ℕ) : ℝ) (symStep (Fr j)) b').trace =
        (cycMat ((q : ℕ) : ℝ) (ssStep L q j) a' * cycMat ((r : ℕ) : ℝ) (ssStep L r j) b').trace := by
      rw [hSq j, hSr j, cycMat_conj _ _ _ _ (hQP j) (hPQ j), cycMat_conj _ _ _ _ (hQP j) (hPQ j), hmul,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQP j, Matrix.one_mul]
    rw [← hconj, trace_eq_sum_of_eigen (u j) (fun a => (cPoly ((r : ℕ) : ℝ) b').eval (lr j a / (2 * √((r : ℕ) : ℝ))) *
        (cPoly ((q : ℕ) : ℝ) a').eval (lq j a / (2 * √((q : ℕ) : ℝ)))) fun a => ?_]
    · exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    · rw [← Matrix.mulVec_mulVec, cycMat_mulVec hr0 (hu j a).2 b', Matrix.mulVec_smul,
        cycMat_mulVec hq0 (hu j a).1 a', smul_smul]
  -- the points and their box
  set x : ∀ j, vert L j → ℝ := fun j a => lq j a / (2 * √((q : ℕ) : ℝ)) with hxdef
  set y : ∀ j, vert L j → ℝ := fun j a => lr j a / (2 * √((r : ℕ) : ℝ)) with hydef
  have hv0 : ∀ j a, ⇑(u j a) ≠ 0 := fun j a h => by
    have h1 : ‖u j a‖ = 1 := (u j).orthonormal.1 a
    have h2 : u j a = 0 := by
      ext i
      have := congrFun h i
      simpa using this
    rw [h2, norm_zero] at h1
    exact zero_ne_one h1
  have hcq : 1 ≤ (((q : ℕ) : ℝ) + 1) / (2 * √((q : ℕ) : ℝ)) := by
    rw [one_le_div hsq']
    nlinarith [sq_nonneg (√((q : ℕ) : ℝ) - 1), Real.sq_sqrt hq0.le]
  have hcr : 1 ≤ (((r : ℕ) : ℝ) + 1) / (2 * √((r : ℕ) : ℝ)) := by
    rw [one_le_div hsr']
    nlinarith [sq_nonneg (√((r : ℕ) : ℝ) - 1), Real.sq_sqrt hr0.le]
  have hx : ∀ j a, |x j a| ≤ (((q : ℕ) : ℝ) + 1) / (2 * √((q : ℕ) : ℝ)) := fun j a => by
    have h := abs_eig_le (Fq j) (hFq j).2.2.2 (hv0 j a) (hu j a).1
    rw [(hFq j).1] at h
    simp only [hxdef]
    rw [abs_div, abs_of_pos hsq']
    exact div_le_div_of_nonneg_right h hsq'.le
  have hy : ∀ j a, |y j a| ≤ (((r : ℕ) : ℝ) + 1) / (2 * √((r : ℕ) : ℝ)) := fun j a => by
    have h := abs_eig_le (Fr j) (hFr j).2.2.2 (hv0 j a) (hu j a).2
    rw [(hFr j).1] at h
    simp only [hydef]
    rw [abs_div, abs_of_pos hsr']
    exact div_le_div_of_nonneg_right h hsr'.le
  -- the joint moments on the cyclic polynomials, and then on all polynomials
  have hJ0 : ∀ a' b', JointLim x y ((q : ℕ) : ℝ) ((r : ℕ) : ℝ) (cPoly ((q : ℕ) : ℝ) a') (cPoly ((r : ℕ) : ℝ) b') := by
    intro a' b'
    unfold JointLim
    have hif : (if a' = 0 then (1 : ℝ) else 0) * (if b' = 0 then 1 else 0) = if a' = 0 ∧ b' = 0 then 1 else 0 := by
      by_cases ha : a' = 0 <;> by_cases hb : b' = 0 <;> simp [ha, hb]
    rw [planch_cPoly hq1, planch_cPoly hr1, hif]
    refine (hpt a' b').congr fun j => ?_
    rw [htr j a' b', hxdef, hydef]
  have hJ : ∀ P Q : ℝ[X], JointLim x y ((q : ℕ) : ℝ) ((r : ℕ) : ℝ) P Q := by
    intro P Q
    have hcol : ∀ b', ∀ P, JointLim x y ((q : ℕ) : ℝ) ((r : ℕ) : ℝ) P (cPoly ((r : ℕ) : ℝ) b') := fun b' =>
      poly_span (M := fun P => JointLim x y ((q : ℕ) : ℝ) ((r : ℕ) : ℝ) P (cPoly ((r : ℕ) : ℝ) b'))
        (cPoly ((q : ℕ) : ℝ)) (cPoly_degree _ hq0) (fun _ _ => jointLim_add_left x y hq1)
        (fun c _ => jointLim_smul_left x y c) (fun a' => hJ0 a' b')
    exact poly_span (M := fun Q => JointLim x y ((q : ℕ) : ℝ) ((r : ℕ) : ℝ) P Q) (cPoly ((r : ℕ) : ℝ))
      (cPoly_degree _ hr0) (fun _ _ => jointLim_add_right x y hr1) (fun c _ => jointLim_smul_right x y c)
      (fun b' => hcol b' P) Q
  refine ⟨Fq, Fr, u, x, y, fun j => ⟨(hFq j).1, (hFr j).1, (hFq j).2.2.2, (hFr j).2.2.2, (hFq j).2.1, (hFr j).2.1⟩,
    fun j a => ⟨?_, ?_⟩, fun f hf => tendsto_of_jointLim x y hq1 hr1 hcq hcr hx hy hJ f hf⟩
  · simp only [hxdef]
    rw [mul_div_cancel₀ _ hsq]
    exact (hu j a).1
  · simp only [hydef]
    rw [mul_div_cancel₀ _ hsr]
    exact (hu j a).2

end Networks

end RH.SerreLaw

#print axioms RH.SerreLaw.planch_cPoly
#print axioms RH.SerreLaw.exists_joint_basis
#print axioms RH.SerreLaw.trace_eq_sum_of_eigen
#print axioms RH.SerreLaw.exists_ev_near
#print axioms RH.SerreLaw.tendsto_of_jointLim
#print axioms RH.SerreLaw.jointLaw
