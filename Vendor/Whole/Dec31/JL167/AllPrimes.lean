import Vendor.Whole.Dec31.JL167.JL
import Vendor.Whole.Dec31.JL167.Pair
import Vendor.Whole.Dec30.BrandtCommute.EigenformEveryLevel
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Jacquet–Langlands at 167 for every Hecke operator: `charpoly(T_q | S₂(Γ₀(167)))·(X − (q + 1)) = charpoly(B_q(167))`

Thesis chapter 5, item 67, second clause: "the same holds at every frequency tested (`q ≤ 43`)", i.e. for the Hecke operators
`T_q` at level 167, `q ≤ 43`. Proved here for **every** prime `q ≠ 167`.

`B_q(167)` is FLT's supersingular Hecke matrix at `(167, q)` on the fifteen supersingular `j`'s, in the order of `B167`
(`Bmat q i k = B(q)(σ k, σ i)`, `Bmat_two : Bmat two = B167`).

**Proof.**
* **One basis of Brandt eigenvectors.** `B(2)` has fifteen simple real eigenvalues `3` and the fourteen roots of `(X² + X − 1)Q_b`
  (join 705). Its real eigenvectors `u_j` are a basis; the fourteen cusp ones have sum zero (columns sum to 3). Every `B(q)` commutes
  with `B(2)` (`ss_hecke_comm_every_level`), so it is diagonal in that basis: `B(q) u_j = c_q(j) u_j`, with `c_q(3) = q + 1` (columns
  sum to `q + 1`, and `u_3` is the one basis vector of nonzero sum) and `c_q(j)` real.
* **One basis of eigenforms.** `T₂` has the same fourteen eigenvalues on `S₂(Γ₀(167))` (join 705), so its eigenforms `f_r` are a
  basis, and `T_q` is diagonal in it (`CuspForm.heckeTLin_comm`): `T_q f_r = d_q(r) f_r`.
* **The two sets of eigenvalues are matched, prime by prime.** By `brandt_pair_eigen`, `c_q(r) + k r` is an eigenvalue of
  `T_q + k T₂` for every integer `k` (it is real, so the conjugate case is the same), i.e. `c_q(r) + k r = d_q(s) + k s` for some
  `s`. Only finitely many `k` make this possible with `s ≠ r`; for any other `k`, `s = r` and `c_q(r) = d_q(r)`.
* So **`jl167_joint`**: the eigenform `f_r` has `T_q f_r = c_q(r) f_r` for every prime `q ≠ 167`, where `c_q(r)` is the eigenvalue of
  `B(q)` on the same Brandt eigenvector `u_r`; and **`jl167_every_prime`**: `charpoly(T_q)·(X − (q + 1)) = charpoly(B_q(167))`.
  **`jl167_q_le_43`** is the thesis's range.

**What it teaches.** The fourteen cusp tones of the network at 167 are one eigenform each on the forms side, and the same fourteen
vectors are eigenvectors of every `B_q`: Jacquet–Langlands at 167 is one bijection of eigenvectors for all primes at once, not a
coincidence of fifteen numbers at each prime. The step from one prime to all is the relation of `T_q + k T₂`, carried from the
forms to the curves by the FLT tree's Hecke-algebra transfer.

**Triviality check.** The statement compares the Hecke operators on holomorphic cusp forms with FLT's place-theoretic
supersingular matrices at every prime; nothing is computed at `q ≥ 3`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace RH.JL167

open Polynomial Matrix ModularCurve
open RH.Thesis.Framework.Brandt (B167)
open scoped ComplexConjugate

/-! ## Linear algebra: eigenbases -/

section LA

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]

omit [DecidableEq ι] in
theorem repr_apply_eigen (f : Module.End ℂ V) (b : Module.Basis ι ℂ V) (μ : ι → ℂ) (hb : ∀ j, f (b j) = μ j • b j)
    (w : V) (j : ι) : b.repr (f w) j = μ j * b.repr w j := by
  conv_lhs => rw [← b.sum_repr w]
  rw [map_sum]
  simp_rw [map_smul, hb, smul_smul]
  rw [b.repr_sum_self]
  ring

omit [DecidableEq ι] in
theorem eigen_line (f : Module.End ℂ V) (b : Module.Basis ι ℂ V) (μ : ι → ℂ) (hb : ∀ j, f (b j) = μ j • b j)
    (w : V) (lam : ℂ) (hw : f w = lam • w) (j : ι) (hj : b.repr w j ≠ 0) : μ j = lam := by
  have h := repr_apply_eigen f b μ hb w j
  rw [hw, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  exact (mul_right_cancel₀ hj h).symm

omit [DecidableEq ι] in
/-- An eigenvalue of an endomorphism with a basis of eigenvectors is one of theirs. -/
theorem eigenvalue_mem (f : Module.End ℂ V) (b : Module.Basis ι ℂ V) (μ : ι → ℂ) (hb : ∀ j, f (b j) = μ j • b j)
    (lam : ℂ) (h : f.HasEigenvalue lam) : ∃ j, μ j = lam := by
  obtain ⟨w, hw⟩ := h.exists_hasEigenvector
  have hw0 : w ≠ 0 := hw.2
  have : b.repr w ≠ 0 := fun h0 => hw0 (b.repr.injective (by rw [h0, map_zero]))
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 this
  exact ⟨j, eigen_line f b μ hb w lam hw.apply_eq_smul j hj⟩

omit [DecidableEq ι] in
/-- An endomorphism commuting with one of simple spectrum is diagonal in its eigenbasis. -/
theorem commute_eigen (f g : Module.End ℂ V) (hfg : Commute f g) (b : Module.Basis ι ℂ V) (μ : ι → ℂ)
    (hμ : Function.Injective μ) (hb : ∀ j, f (b j) = μ j • b j) (j : ι) :
    g (b j) = b.repr (g (b j)) j • b j := by
  have hw : f (g (b j)) = μ j • g (b j) := by
    rw [← Module.End.mul_apply, hfg.eq, Module.End.mul_apply, hb, map_smul]
  conv_lhs => rw [← b.sum_repr (g (b j))]
  rw [Finset.sum_eq_single j]
  · intro i _ hij
    by_contra hne
    exact hij (hμ (eigen_line f b μ hb _ _ hw i (fun h0 => hne (by rw [h0, zero_smul]))))
  · intro h; exact absurd (Finset.mem_univ j) h

theorem charpoly_of_eigenbasis [FiniteDimensional ℂ V] (f : Module.End ℂ V) (b : Module.Basis ι ℂ V) (μ : ι → ℂ)
    (hb : ∀ j, f (b j) = μ j • b j) : f.charpoly = ∏ j, (X - C (μ j)) := by
  have hm : LinearMap.toMatrix b b f = Matrix.diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, hb, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [← LinearMap.charpoly_toMatrix f b, hm, Matrix.charpoly_diagonal]

end LA

theorem exists_eigvec_field {K n : Type*} [Field K] [Fintype n] [DecidableEq n] (M : Matrix n n K) (μ : K)
    (h : M.charpoly.IsRoot μ) : ∃ v : n → K, v ≠ 0 ∧ M *ᵥ v = μ • v := by
  have : Module.End.HasEigenvalue (Matrix.toLin' M) μ := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact h
  obtain ⟨v, hv⟩ := this.exists_hasEigenvector
  exact ⟨v, hv.2, by rw [← Matrix.toLin'_apply]; exact hv.apply_eq_smul⟩

/-! ## The place over 167 and the Brandt matrices -/

theorem exists_A167 : ∃ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime 167 :=
  ValuationSubring.exists_liesOverPrime (L := AlgebraicClosure ℚ) (show Nat.Prime 167 by norm_num)

/-- A place of `ℚ̄` over 167. -/
def A167 : ValuationSubring (AlgebraicClosure ℚ) := Classical.choose exists_A167

theorem hA167 : A167.LiesOverPrime 167 := Classical.choose_spec exists_A167

/-- Its residue field, `𝔽̄₁₆₇`. -/
abbrev K167 : Type := IsLocalRing.ResidueField A167

instance : IsAlgClosed K167 := RH.FltInputs.valuationSubring_isAlgClosed_residueField_of_isAlgClosed A167

instance : CharP K167 167 := ValuationSubring.charP_residueField_of_liesOverPrime_def (by norm_num) hA167

instance : DecidableEq K167 := Classical.decEq _

/-- The fifteen supersingular places. -/
abbrev P167 : Type := ↥(ssPlaces 167 1 K167)

/-- Their labels, in the order of `B167`. -/
def σ167 : Fin 15 ≃ P167 := placeEquiv

instance : Fintype P167 := Fintype.ofEquiv (Fin 15) σ167

instance : DecidableEq P167 := Classical.decEq _

instance nzPrime (q : Nat.Primes) : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩

/-- FLT's supersingular Hecke matrix `B(q)` at level 167. -/
def Bq (q : Nat.Primes) : Matrix P167 P167 ℤ :=
  ssHeckeMatrixC 167 K167 1 q (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional K167 1 q)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional K167 1 q)

/-- `B_q(167)` on the fifteen `j`'s in the order of `B167`. -/
def Bmat (q : Nat.Primes) : Matrix (Fin 15) (Fin 15) ℤ := fun i k => Bq q (σ167 k) (σ167 i)

/-- **`B_2(167)` is the thesis's `B167`.** -/
theorem Bmat_two : Bmat two = B167 := by
  ext i k
  exact hecke_entry A167 hA167 _ _ i k

theorem Bmat_charpoly (q : Nat.Primes) : (Bmat q).charpoly = (Bq q).charpoly := by
  have : Bmat q = (Matrix.reindex σ167.symm σ167.symm (Bq q))ᵀ := by
    ext i k; simp [Bmat, Matrix.reindex_apply]
  rw [this, charpoly_transpose, charpoly_reindex]

theorem Bq_two_charpoly : (Bq two).charpoly = (X - 3) * cuspZ := by
  rw [← Bmat_charpoly, Bmat_two, B167_charpoly]

theorem not_dvd (q : Nat.Primes) (hq : (q : ℕ) ≠ 167) : ¬ (q : ℕ) ∣ 167 := fun h =>
  hq ((Nat.prime_dvd_prime_iff_eq q.2 (by norm_num)).1 h)

theorem Bq_comm (q ℓ : Nat.Primes) (hq : (q : ℕ) ≠ 167) (hℓ : (ℓ : ℕ) ≠ 167) : Commute (Bq q) (Bq ℓ) := by
  letI := ZMod.algebra K167 167
  haveI : Algebra.IsAlgebraic (ZMod 167) K167 := RH.BrandtCommute.residue_isAlgebraic 167 A167 hA167
  exact RH.BrandtCommute.ss_hecke_comm_every_level 167 q.2 ℓ.2 hq hℓ _ _ _ _

theorem Bq_col (q : Nat.Primes) (hq : (q : ℕ) ≠ 167) (x : P167) : ∑ y, Bq q y x = (q : ℤ) + 1 := by
  letI := ZMod.algebra K167 167
  haveI : Algebra.IsAlgebraic (ZMod 167) K167 := RH.BrandtCommute.residue_isAlgebraic 167 A167 hA167
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  exact RH.SorryFill.sum_ssHeckeMatrixC_one_col 167 q hq _ _ x

/-- `B(q)` over `ℂ`. -/
def BqC (q : Nat.Primes) : Matrix P167 P167 ℂ := (Bq q).map (Int.cast : ℤ → ℂ)

theorem sum_mulVec (q : Nat.Primes) (hq : (q : ℕ) ≠ 167) (w : P167 → ℂ) :
    ∑ y, (BqC q *ᵥ w) y = ((q : ℂ) + 1) * ∑ x, w x := by
  simp only [BqC, mulVec, dotProduct, Matrix.map_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  have := Bq_col q hq x
  exact_mod_cast this

/-! ## The Brandt eigenbasis -/

/-- The fourteen cusp tones, as real numbers. -/
def Sr : Finset ℝ := cuspR.roots.toFinset

theorem mem_Sr {r : ℝ} : r ∈ Sr ↔ cuspR.IsRoot r := by
  rw [Sr, Multiset.mem_toFinset, mem_roots cuspR_ne_zero]

theorem Sr_card : Sr.card = 14 := by
  rw [Sr, Multiset.toFinset_card_of_nodup cuspR_nodup, cuspR_card, cuspR_natDegree]

theorem three_notin : (3 : ℝ) ∉ Sr := fun h => three_not_root (mem_Sr.1 h)

/-- The fifteen tones of `B(2)`: `3` and the cusp tones. -/
abbrev Idx : Type := Option ↥Sr

/-- The tone of an index. -/
def ev : Idx → ℝ
  | none => 3
  | some r => r

theorem ev_injective : Function.Injective ev := by
  rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) h <;> simp only [ev] at h
  · rfl
  · exact absurd (h ▸ hb) three_notin
  · exact absurd (h ▸ ha) three_notin
  · exact congrArg some (Subtype.ext h)

theorem evC_injective : Function.Injective fun j => (ev j : ℂ) :=
  fun a b h => ev_injective (Complex.ofReal_injective h)

theorem ev_root (j : Idx) : ((Bq two).map (Int.castRingHom ℝ)).charpoly.IsRoot (ev j) := by
  rw [Matrix.charpoly_map, Bq_two_charpoly, Polynomial.map_mul, IsRoot.def, eval_mul]
  rcases j with _ | ⟨r, hr⟩
  · simp [ev]
  · have h := mem_Sr.1 hr
    rw [IsRoot.def, cuspR] at h
    simp only [ev]
    rw [h, mul_zero]

/-- A real eigenvector of `B(2)` for each tone. -/
def vR (j : Idx) : P167 → ℝ := Classical.choose (exists_eigvec_field _ _ (ev_root j))

theorem vR_spec (j : Idx) : vR j ≠ 0 ∧ (Bq two).map (Int.castRingHom ℝ) *ᵥ vR j = ev j • vR j :=
  Classical.choose_spec (exists_eigvec_field _ _ (ev_root j))

/-- The same vector over `ℂ`. -/
def u (j : Idx) : P167 → ℂ := fun y => (vR j y : ℂ)

theorem u_ne (j : Idx) : u j ≠ 0 := by
  intro h
  apply (vR_spec j).1
  funext y
  have := congrFun h y
  simpa [u] using this

theorem mulVec_u (q : Nat.Primes) (j : Idx) (y : P167) :
    (BqC q *ᵥ u j) y = (((Bq q).map (Int.castRingHom ℝ) *ᵥ vR j) y : ℂ) := by
  simp only [BqC, u, mulVec, dotProduct, Matrix.map_apply, eq_intCast, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast]

theorem u_ev (j : Idx) : BqC two *ᵥ u j = (ev j : ℂ) • u j := by
  funext y
  rw [mulVec_u, (vR_spec j).2]
  simp [u]

theorem u_sum_zero (r : ↥Sr) : ∑ y, u (some r) y = 0 := by
  have h := sum_mulVec two (by decide) (u (some r))
  rw [u_ev] at h
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
  have hr : (ev (some r) : ℂ) ≠ (two : ℂ) + 1 := by
    intro h3
    apply three_notin
    have : ((r : ℝ) : ℂ) = 3 := by rw [show ((two : ℕ) : ℂ) = 2 from rfl] at h3; simpa [ev] using h3.trans (by norm_num)
    rw [show (3 : ℝ) = r by exact_mod_cast this.symm]; exact r.2
  have : ((ev (some r) : ℂ) - ((two : ℂ) + 1)) * ∑ y, u (some r) y = 0 := by rw [sub_mul, h, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hr)

theorem card_Idx : Fintype.card Idx = Module.finrank ℂ (P167 → ℂ) := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option, Fintype.card_coe, Sr_card,
    ← Fintype.card_congr σ167, Fintype.card_fin]

/-- The eigenbasis of `B(2)`. -/
def bu : Module.Basis Idx ℂ (P167 → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank
    (Module.End.eigenvectors_linearIndependent' (Matrix.toLin' (BqC two)) (fun j => (ev j : ℂ)) evC_injective u
      fun j => ⟨Module.End.mem_eigenspace_iff.2 (by rw [Matrix.toLin'_apply]; exact u_ev j), u_ne j⟩) card_Idx

theorem bu_apply (j : Idx) : bu j = u j := by simp [bu]

theorem bu_ev (j : Idx) : Matrix.toLin' (BqC two) (bu j) = (ev j : ℂ) • bu j := by
  rw [bu_apply, Matrix.toLin'_apply, u_ev]

theorem BqC_comm (q : Nat.Primes) (hq : (q : ℕ) ≠ 167) :
    Commute (Matrix.toLin' (BqC two)) (Matrix.toLin' (BqC q)) :=
  ((Bq_comm two q (by decide) hq).map (Int.castRingHom ℂ).mapMatrix).map
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := P167))

/-- The eigenvalue of `B(q)` on the `j`-th eigenvector of `B(2)`. -/
def cq (q : Nat.Primes) (j : Idx) : ℂ := bu.repr (BqC q *ᵥ u j) j

theorem cq_spec (q : Nat.Primes) (hq : (q : ℕ) ≠ 167) (j : Idx) : BqC q *ᵥ u j = cq q j • u j := by
  have h := commute_eigen _ _ (BqC_comm q hq) bu (fun j => (ev j : ℂ)) evC_injective bu_ev j
  rw [bu_apply, Matrix.toLin'_apply] at h
  exact h

theorem sum_u_none_ne : ∑ y, u none y ≠ 0 := by
  intro h0
  have hall : ∀ j, ∑ y, bu j y = 0 := by
    rintro (_ | r)
    · rw [bu_apply]; exact h0
    · rw [bu_apply]; exact u_sum_zero r
  have hw : ∀ w : P167 → ℂ, ∑ y, w y = 0 := by
    intro w
    conv_lhs => rw [← bu.sum_repr w]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hall]
  have := hw (Pi.single (σ167 0) 1)
  simp at this

theorem cq_none (q : Nat.Primes) (hq : (q : ℕ) ≠ 167) : cq q none = (q : ℂ) + 1 := by
  have h := sum_mulVec q hq (u none)
  rw [cq_spec q hq] at h
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
  exact mul_right_cancel₀ sum_u_none_ne h

theorem cq_real (q : Nat.Primes) (hq : (q : ℕ) ≠ 167) (j : Idx) : conj (cq q j) = cq q j := by
  obtain ⟨y, hy⟩ : ∃ y, vR j y ≠ 0 := by
    by_contra h; push_neg at h; exact (vR_spec j).1 (funext h)
  have h := congrFun (cq_spec q hq j) y
  rw [mulVec_u] at h
  simp only [Pi.smul_apply, smul_eq_mul, u] at h
  have h2 := congrArg conj h
  rw [Complex.conj_ofReal, map_mul, Complex.conj_ofReal, h] at h2
  exact (mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hy) h2).symm

/-! ## The eigenform basis -/

theorem cusp_root (r : ↥Sr) : (B167.map (Int.castRingHom ℂ)).charpoly.IsRoot (r : ℂ) := by
  rw [Matrix.charpoly_map, B167_charpoly, IsRoot.def]
  have hr0 := mem_Sr.1 r.2
  have : (cuspZ.map (Int.castRingHom ℂ)).eval ((r : ℝ) : ℂ) = 0 := by
    rw [cuspC_eq, eval_map, show ((r : ℝ) : ℂ) = Complex.ofRealHom r from rfl, Polynomial.eval₂_at_apply,
      hr0.eq_zero, map_zero]
  simp [Polynomial.map_mul, this]

theorem cusp_ne_three (r : ↥Sr) : ((r : ℝ) : ℂ) ≠ 3 := by
  intro h
  apply three_notin
  rw [show (3 : ℝ) = r by exact_mod_cast h.symm]; exact r.2

theorem T2_eigen (r : ↥Sr) : Module.End.HasEigenvalue T2 ((r : ℝ) : ℂ) :=
  jl167_eigenvalue _ (cusp_root r) (cusp_ne_three r)

/-- An eigenform of `T₂` for each cusp tone. -/
def fv (r : ↥Sr) : CuspForm (CongruenceSubgroup.Gamma0 167) 2 := Classical.choose (T2_eigen r).exists_hasEigenvector

theorem fv_spec (r : ↥Sr) : Module.End.HasEigenvector T2 ((r : ℝ) : ℂ) (fv r) :=
  Classical.choose_spec (T2_eigen r).exists_hasEigenvector

theorem card_Sr : Fintype.card ↥Sr = Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 167) 2) := by
  rw [Fintype.card_coe, Sr_card, RH.ThesisCh5.VacuumPrime.cusp_dims.1]

theorem srC_injective : Function.Injective fun r : ↥Sr => ((r : ℝ) : ℂ) :=
  fun a b h => Subtype.ext (Complex.ofReal_injective h)

instance : Nonempty ↥Sr := (Finset.card_pos.1 (by rw [Sr_card]; norm_num)).coe_sort

/-- **The eigenforms of `S₂(Γ₀(167))`**, one for each cusp tone: a basis. -/
def bf : Module.Basis ↥Sr ℂ (CuspForm (CongruenceSubgroup.Gamma0 167) 2) :=
  basisOfLinearIndependentOfCardEqFinrank
    (Module.End.eigenvectors_linearIndependent' T2 (fun r : ↥Sr => ((r : ℝ) : ℂ)) srC_injective fv fv_spec) card_Sr

theorem bf_apply (r : ↥Sr) : bf r = fv r := by simp [bf]

theorem bf_ev (r : ↥Sr) : T2 (bf r) = ((r : ℝ) : ℂ) • bf r := by
  rw [bf_apply]; exact (fv_spec r).apply_eq_smul

/-- `T_q` on `S₂(Γ₀(167))`. -/
abbrev Tq (q : Nat.Primes) (hq : (q : ℕ) ≠ 167) : Module.End ℂ (CuspForm (CongruenceSubgroup.Gamma0 167) 2) :=
  CuspForm.heckeTLin 2 q.2 (not_dvd q hq)

theorem T2_comm (q : Nat.Primes) (hq : (q : ℕ) ≠ 167) : Commute T2 (Tq q hq) :=
  CuspForm.heckeTLin_comm 2 Nat.prime_two (by norm_num) q.2 (not_dvd q hq)

/-- The eigenvalue of `T_q` on the eigenform `f_r`. -/
def dq (q : Nat.Primes) (hq : (q : ℕ) ≠ 167) (r : ↥Sr) : ℂ := bf.repr (Tq q hq (bf r)) r

theorem dq_spec (q : Nat.Primes) (hq : (q : ℕ) ≠ 167) (r : ↥Sr) : Tq q hq (bf r) = dq q hq r • bf r :=
  commute_eigen _ _ (T2_comm q hq) bf _ srC_injective bf_ev r

/-! ## The match, prime by prime -/

/-- **The Brandt eigenvalue is the Hecke eigenvalue**: `c_q(r) = d_q(r)` for every cusp tone `r` and every prime `q ≠ 167`. -/
theorem cq_eq_dq (q : Nat.Primes) (hq : (q : ℕ) ≠ 167) (r : ↥Sr) : cq q (some r) = dq q hq r := by
  set c := cq q (some r) with hc
  -- the finitely many bad `k`
  let F : Finset ℂ := (Finset.univ.filter fun s : ↥Sr => s ≠ r).image fun s => (c - dq q hq s) / (((s : ℝ) : ℂ) - (r : ℝ))
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (F.preimage (Int.cast : ℤ → ℂ)
    (fun a _ b _ h => by exact_mod_cast h))
  have hkF : (k : ℂ) ∉ F := fun h => hk (Finset.mem_preimage.2 h)
  -- `c + k r` is an eigenvalue of `T_q + k T₂`
  have hpair := brandt_pair_eigen 167 (by norm_num) A167 hA167 q two (not_dvd q hq) (show ¬ 2 ∣ 167 by norm_num)
    (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional K167 1 q)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional K167 1 q)
    (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional K167 1 2)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional K167 1 2)
    k (u (some r)) c ((r : ℝ) : ℂ) (u_ne _) (u_sum_zero r) (cq_spec q hq (some r)) (u_ev (some r))
  have hconj : conj (c + k * ((r : ℝ) : ℂ)) = c + k * ((r : ℝ) : ℂ) := by
    rw [map_add, map_mul, map_intCast, Complex.conj_ofReal, hc, cq_real q hq]
  rw [hconj, or_self] at hpair
  -- the eigenvalues of `T_q + k T₂` are `d_q(s) + k s`
  have hb : ∀ s : ↥Sr, (Tq q hq + k • T2) (bf s) = (dq q hq s + k * ((s : ℝ) : ℂ)) • bf s := by
    intro s
    rw [LinearMap.add_apply, LinearMap.smul_apply, dq_spec, bf_ev, add_smul, mul_smul, Int.cast_smul_eq_zsmul]
  obtain ⟨s, hs⟩ := eigenvalue_mem _ bf _ hb _ hpair
  by_cases hsr : s = r
  · subst hsr
    linear_combination -hs
  · exfalso
    apply hkF
    refine Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsr⟩, ?_⟩
    have hne : ((s : ℝ) : ℂ) - (r : ℝ) ≠ 0 := sub_ne_zero.2 fun h => hsr (srC_injective h)
    rw [div_eq_iff hne]
    linear_combination -hs

/-- **One eigenform for every prime**: each eigenform `f_r` of `T₂` on `S₂(Γ₀(167))` has, for every prime `q ≠ 167`, `T_q`-eigenvalue
the eigenvalue of `B(q)` on the one Brandt eigenvector `u_r`. -/
theorem jl167_joint (r : ↥Sr) :
    T2 (bf r) = ((r : ℝ) : ℂ) • bf r ∧ BqC two *ᵥ u (some r) = ((r : ℝ) : ℂ) • u (some r) ∧ ∑ y, u (some r) y = 0 ∧
      ∀ (q : Nat.Primes) (hq : (q : ℕ) ≠ 167),
        Tq q hq (bf r) = cq q (some r) • bf r ∧ BqC q *ᵥ u (some r) = cq q (some r) • u (some r) :=
  ⟨bf_ev r, u_ev (some r), u_sum_zero r, fun q hq => ⟨by rw [dq_spec, cq_eq_dq], cq_spec q hq _⟩⟩

/-- **Jacquet–Langlands at 167 for every Hecke operator**: for every prime `q ≠ 167`,
`charpoly(T_q | S₂(Γ₀(167)))·(X − (q + 1)) = charpoly(B_q(167))`. -/
theorem jl167_every_prime (q : Nat.Primes) (hq : (q : ℕ) ≠ 167) :
    LinearMap.charpoly (Tq q hq) * (X - C ((q : ℂ) + 1)) = (Bmat q).charpoly.map (Int.castRingHom ℂ) := by
  have h1 := charpoly_of_eigenbasis (Tq q hq) bf (dq q hq) (dq_spec q hq)
  have h2 := charpoly_of_eigenbasis (Matrix.toLin' (BqC q)) bu (cq q) fun j => by
    rw [bu_apply, Matrix.toLin'_apply]; exact cq_spec q hq j
  rw [Matrix.charpoly_toLin', Fintype.prod_option, cq_none q hq] at h2
  rw [Bmat_charpoly, ← Matrix.charpoly_map, show (Bq q).map (Int.castRingHom ℂ) = BqC q from rfl, h2, h1, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun r _ => by rw [cq_eq_dq q hq r]

/-- **The thesis's range**: at every prime `q ≤ 43`. -/
theorem jl167_q_le_43 (q : Nat.Primes) (h43 : (q : ℕ) ≤ 43) :
    LinearMap.charpoly (Tq q (by omega)) * (X - C ((q : ℂ) + 1)) = (Bmat q).charpoly.map (Int.castRingHom ℂ) :=
  jl167_every_prime q (by omega)

end RH.JL167
