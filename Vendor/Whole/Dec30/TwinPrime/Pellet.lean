import Mathlib
import Vendor.Whole.Dec19.MordellWeil.Stoll.Mathlib.Polynomial
import Vendor.Whole.Dec30.TwinPrime.TwinPrime

/-!
# Pellet's formula: over `𝔽_q[t]` the Möbius function is a character of the discriminant

For `q` odd and `f` monic over `𝔽_q`,

  `μ(f) = (−1)^{deg f} · χ(disc f)`,  `χ` the quadratic character of `𝔽_q` (Pellet 1878, Stickelberger 1897).

This is the `𝔽_q[t]` half of `RH.TwinPrime`: the parity of the number of prime factors, which no sieve can see over `ℤ`,
is over `𝔽_q[t]` a degree sign times a character. Twin primes in `𝔽_q[t]` (Sawin–Shusterman, Ann. of Math. 2022) run
on this.

**Used by name.**
* Michael Stoll's `Polynomial.discr_X_sub_C_mul` (`Vendor/Whole/Dec19/MordellWeil/Stoll/Mathlib/Polynomial.lean`):
  `((X − C r) * g).discr = g.discr * g.eval r ^ 2` for monic `g`; with it `discr_one` and
  `Polynomial.Monic.isUnit_discr_iff_isCoprime_derivative`.
* Mathlib: `Polynomial.discr`, `resultant_deriv`, `resultant_eq_prod_eval`, `resultant_ne_zero`,
  `FiniteField.frobeniusAlgHom` with `orderOf_frobeniusAlgHom` and `bijective_frobeniusAlgHom_pow`,
  `Matrix.det_vandermonde`, `Matrix.det_permute`, `sign_finRotate`, Euler's criterion
  `quadraticChar_eq_pow_of_char_ne_two'`.

**The proof.**
* `discr_map_of_monic`: the discriminant of a monic polynomial commutes with ring maps.
* `discr_prod_X_sub_C_mul`: Stoll's step, once per linear factor:
  `disc(∏(X − aᵢ) · g) = disc(∏(X − aᵢ)) · disc g · (∏ g(aᵢ))²`. **`discr_prod_X_sub_C`**: the discriminant of
  `∏ (X − vᵢ)` is the square of the Vandermonde determinant.
* **`discr_mul_of_monic`**: `disc(fg) = disc f · disc g · Res(f, g)²`, through the roots of `f` in an algebraic closure.
  (The Vandermonde form of this, `Formalism.ResultantValuation.VandermondeSplit`, is stated in Alpöge's Row0b and not
  proved there.)
* **`quadraticChar_discr_of_irreducible`**: for `f` irreducible of degree `n`, `χ(disc f) = (−1)^{n−1}`. In
  `K = 𝔽_q[X]/(f)` the roots are `α, α^q, …, α^{q^{n−1}}`; Frobenius moves them by the `n`-cycle `finRotate n`, so it
  multiplies the Vandermonde determinant `δ` by `sign = (−1)^{n−1}`: `δ^q = (−1)^{n−1} δ`. As `δ² = disc f`, Euler's
  criterion gives `χ(disc f) = δ^{q−1} = (−1)^{n−1}`.
* **`pellet_of_squarefree`**, **`pellet`**: induction on the irreducible factors, with `disc(pg)` split by
  `discr_mul_of_monic` and `χ(Res)² = 1`; a monic `f` that is not squarefree has `disc f = 0`.

**Twin pairs.** `twinFq_characters`: if `f` and `f + 1` are both irreducible, `χ(disc f) = χ(disc(f + 1)) =
(−1)^{deg f − 1}`. **`twin_quadratic_iff`**: a monic quadratic `f` and `f + 1` are both irreducible exactly when `d` and
`d − 4` are both non-squares, `d = disc f` (the input of `intake/raw/plans_2026-11-22/hecke_touch/scratch/twin_ff_exact.py`,
where the count comes out as `q (q − 2 + χ₋₄(q)) / 4`).
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime

section Discr

variable {R : Type*} [CommRing R]

/-- **The discriminant of a monic polynomial commutes with ring maps.** -/
theorem discr_map_of_monic {S : Type*} [CommRing S] [Nontrivial S] (φ : R →+* S) {f : R[X]}
    (hm : f.Monic) : (f.map φ).discr = φ f.discr := by
  have : Nontrivial R := φ.domain_nontrivial
  obtain h0 | hpos := f.natDegree.eq_zero_or_pos
  · rw [eq_one_of_monic_natDegree_zero hm h0]; simp
  have hmm : (f.map φ).Monic := hm.map φ
  have hn : (f.map φ).natDegree = f.natDegree := hm.natDegree_map φ
  have h1 := resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos)
  have h2 := resultant_deriv (f := f.map φ) (natDegree_pos_iff_degree_pos.mp (hn ▸ hpos))
  rw [hn, derivative_map, resultant_map_map, h1, hmm.leadingCoeff, hm.leadingCoeff] at h2
  simp only [map_mul, map_pow, map_neg, map_one, mul_one] at h2
  exact ((isUnit_neg_one.pow _).mul_left_cancel h2).symm

/-- **Stoll's step, once per linear factor.** -/
theorem discr_prod_X_sub_C_mul (s : Multiset R) {g : R[X]} (hg : g.Monic) :
    ((s.map fun a => X - C a).prod * g).discr =
      (s.map fun a => X - C a).prod.discr * g.discr * (s.map g.eval).prod ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have hPt : (t.map fun a => X - C a).prod.Monic :=
      monic_multiset_prod_of_monic _ _ fun b _ => monic_X_sub_C b
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [mul_assoc, discr_X_sub_C_mul (hPt.mul hg), ih, discr_X_sub_C_mul hPt, eval_mul]
    ring

/-- **The discriminant of `∏ (X − vᵢ)` is the square of the Vandermonde determinant.** -/
theorem discr_prod_X_sub_C : ∀ {n : ℕ} (v : Fin n → R),
    (∏ i, (X - C (v i))).discr = (Matrix.vandermonde v).det ^ 2
  | 0, v => by simp
  | n + 1, v => by
    have hrest : (∏ i : Fin n, (X - C (v i.succ))).Monic :=
      monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    rw [Fin.prod_univ_succ, discr_X_sub_C_mul hrest, discr_prod_X_sub_C (fun i => v i.succ),
      Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_succ (n := n), Fin.prod_Ioi_zero,
      eval_prod]
    simp only [Fin.prod_Ioi_succ, eval_sub, eval_X, eval_C]
    rw [mul_pow (∏ j : Fin n, (v j.succ - v 0)), mul_comm]
    congr 1
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by ring

end Discr

section Field

/-- **`disc(fg) = disc f · disc g · Res(f, g)²`** for monic `f`, `g` over a field. -/
theorem discr_mul_of_monic {K : Type*} [Field K] {f g : K[X]} (hf : f.Monic) (hg : g.Monic) :
    (f * g).discr = f.discr * g.discr * resultant f g ^ 2 := by
  let ι := algebraMap K (AlgebraicClosure K)
  apply ι.injective
  set P := f.map ι with hPdef
  set G := g.map ι with hGdef
  have hPm : P.Monic := hf.map ι
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hP : P = (P.roots.map fun a => X - C a).prod := hsplit.eq_prod_roots_of_monic hPm
  have hres : ι (resultant f g) = (P.roots.map G.eval).prod := by
    have h := resultant_eq_prod_eval P G g.natDegree (by rw [hGdef, hg.natDegree_map]) hsplit
    rw [hPm.leadingCoeff, one_pow, one_mul, hPdef, hf.natDegree_map, resultant_map_map] at h
    exact h
  calc ι (f * g).discr = (P * G).discr := by rw [← discr_map_of_monic _ (hf.mul hg), Polynomial.map_mul]
    _ = ((P.roots.map fun a => X - C a).prod * G).discr := by rw [← hP]
    _ = (P.roots.map fun a => X - C a).prod.discr * G.discr * (P.roots.map G.eval).prod ^ 2 :=
        discr_prod_X_sub_C_mul _ (hg.map ι)
    _ = P.discr * G.discr * ι (resultant f g) ^ 2 := by rw [← hP, hres]
    _ = ι (f.discr * g.discr * resultant f g ^ 2) := by
        rw [map_mul, map_mul, map_pow, discr_map_of_monic _ hf, discr_map_of_monic _ hg]

end Field

section FiniteField

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **For `f` irreducible of degree `n` over `𝔽_q`, `q` odd, `χ(disc f) = (−1)^{n−1}`.** Frobenius moves the roots
`α^{q^i}` by the `n`-cycle `finRotate n`, so `δ^q = (−1)^{n−1} δ` for the Vandermonde determinant `δ`, `δ² = disc f`. -/
theorem quadraticChar_discr_of_irreducible (hF : ringChar F ≠ 2) {f : F[X]} (hm : f.Monic)
    (hi : Irreducible f) : quadraticChar F f.discr = (-1) ^ (f.natDegree - 1) := by
  classical
  have : Fact (Irreducible f) := ⟨hi⟩
  have hf0 : f ≠ 0 := hi.ne_zero
  let pb := AdjoinRoot.powerBasis hf0
  have : Module.Finite F (AdjoinRoot f) := pb.finite
  have : Finite (AdjoinRoot f) := Module.finite_of_finite F
  have hrank : Module.finrank F (AdjoinRoot f) = f.natDegree := by
    rw [pb.finrank, AdjoinRoot.powerBasis_dim]
  obtain ⟨m, hm1⟩ : ∃ m, f.natDegree = m + 1 := Nat.exists_eq_succ_of_ne_zero hi.natDegree_pos.ne'
  set φ := FiniteField.frobeniusAlgHom F (AdjoinRoot f) with hφ
  have hord : orderOf φ = m + 1 := by rw [FiniteField.orderOf_frobeniusAlgHom, hrank, hm1]
  set α := AdjoinRoot.root f
  set v : Fin (m + 1) → AdjoinRoot f := fun i => (φ ^ (i : ℕ)) α with hv
  -- every `v i` is a root of `f`
  have hroot : ∀ i, (f.map (algebraMap F (AdjoinRoot f))).IsRoot (v i) := fun i => by
    rw [IsRoot, eval_map_algebraMap, hv, Polynomial.aeval_algHom_apply, AdjoinRoot.aeval_eq,
      AdjoinRoot.mk_self, map_zero]
  -- the `v i` are distinct
  have hinj : Function.Injective v := by
    intro i j hij
    have hpow : φ ^ (i : ℕ) = φ ^ (j : ℕ) := AdjoinRoot.algHom_ext hij
    have hcast : m + 1 = Module.finrank F (AdjoinRoot f) := (hrank.trans hm1).symm
    have := (FiniteField.bijective_frobeniusAlgHom_pow F (AdjoinRoot f)).1
      (a₁ := Fin.cast hcast i) (a₂ := Fin.cast hcast j) hpow
    exact Fin.ext (by simpa using congrArg Fin.val this)
  -- Frobenius moves them by the `n`-cycle
  have hact : ∀ i, φ (v i) = v (finRotate (m + 1) i) := by
    intro i
    have hstep : φ (v i) = (φ ^ ((i : ℕ) + 1)) α := by
      rw [hv, pow_succ', AlgHom.mul_apply]
    rw [hstep]
    by_cases hlast : i = Fin.last m
    · subst hlast
      have hone : φ ^ (m + 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one φ
      rw [finRotate_last, Fin.val_last, hone]
      simp [hv]
    · rw [hv]
      simp only
      rw [coe_finRotate_of_ne_last hlast]
  -- `f` splits in `K` with roots `v i`
  have hsplit : f.map (algebraMap F (AdjoinRoot f)) = ∏ i, (X - C (v i)) := by
    have hP : (∏ i, (X - C (v i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have hfm : (f.map (algebraMap F (AdjoinRoot f))).Monic := hm.map _
    have hdvd : (∏ i, (X - C (v i))) ∣ f.map (algebraMap F (AdjoinRoot f)) := by
      have e : (∏ i, (X - C (v i))) = ((Finset.univ.val.map v).map fun a => X - C a).prod := by
        rw [Multiset.map_map]; rfl
      rw [e, Multiset.prod_X_sub_C_dvd_iff_le_roots hfm.ne_zero,
        Multiset.le_iff_subset (Multiset.Nodup.map hinj Finset.univ.nodup)]
      intro x hx
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx
      exact (mem_roots hfm.ne_zero).mpr (hroot i)
    refine (eq_of_monic_of_dvd_of_natDegree_le hP hfm hdvd ?_)
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _, hm.natDegree_map]
    simp [hm1]
  -- the Vandermonde determinant
  set δ := (Matrix.vandermonde v).det with hδdef
  have hδ : δ ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hdisc : algebraMap F (AdjoinRoot f) f.discr = δ ^ 2 := by
    rw [← discr_map_of_monic _ hm, hsplit, discr_prod_X_sub_C]
  have hfrob : δ ^ Fintype.card F = (-1) ^ m * δ := by
    have h1 : φ δ = δ ^ Fintype.card F := rfl
    have h2 : φ δ = (Matrix.vandermonde (v ∘ finRotate (m + 1))).det := by
      rw [show φ δ = (φ : AdjoinRoot f →+* AdjoinRoot f) δ from rfl, RingHom.map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.vandermonde, Matrix.of_apply,
        Function.comp_apply, map_pow]
      rw [← hact]
      rfl
    have h3 : Matrix.vandermonde (v ∘ finRotate (m + 1)) =
        (Matrix.vandermonde v).submatrix (finRotate (m + 1)) id := by
      ext i j; simp [Matrix.vandermonde]
    rw [← h1, h2, h3, Matrix.det_permute, sign_finRotate]
    simp [hδdef]
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hpow : δ ^ (Fintype.card F - 1) = (-1) ^ m := by
    have : δ ^ (Fintype.card F - 1) * δ = (-1) ^ m * δ := by
      rw [← pow_succ, Nat.sub_add_cancel hq1, hfrob]
    exact mul_right_cancel₀ hδ this
  have hodd := FiniteField.odd_card_of_char_ne_two hF
  have hchar : ((quadraticChar F f.discr : ℤ) : F) = f.discr ^ (Fintype.card F / 2) :=
    quadraticChar_eq_pow_of_char_ne_two' hF _
  have key : algebraMap F (AdjoinRoot f) ((quadraticChar F f.discr : ℤ) : F) =
      algebraMap F (AdjoinRoot f) (((-1) ^ m : ℤ) : F) := by
    rw [hchar, map_pow, hdisc, ← pow_mul,
      show 2 * (Fintype.card F / 2) = Fintype.card F - 1 by omega, hpow]
    simp
  have key' := (algebraMap F (AdjoinRoot f)).injective key
  have hmem1 : (quadraticChar F f.discr : ℤ) ∈ ({0, 1, -1} : Set ℤ) := by
    rcases quadraticChar_isQuadratic F f.discr with h | h | h <;> simp [h]
  have hmem2 : ((-1) ^ m : ℤ) ∈ ({0, 1, -1} : Set ℤ) := by
    rcases neg_one_pow_eq_or ℤ m with h | h <;> simp [h]
  rw [hm1, Nat.add_sub_cancel]
  exact Int.cast_injOn_of_ringChar_ne_two hF hmem1 hmem2 key'

/-- **The Möbius function of `F[X]`**: `(−1)^{number of monic irreducible factors}` on squarefree polynomials, `0`
otherwise. -/
def polyMoebius (f : F[X]) : ℤ :=
  haveI := Classical.propDecidable (Squarefree f)
  if Squarefree f then (-1) ^ (UniqueFactorizationMonoid.normalizedFactors f).card else 0

theorem polyMoebius_of_squarefree {f : F[X]} (hs : Squarefree f) :
    polyMoebius f = (-1) ^ (UniqueFactorizationMonoid.normalizedFactors f).card := by
  simp [polyMoebius, hs]

theorem polyMoebius_of_not_squarefree {f : F[X]} (hs : ¬ Squarefree f) : polyMoebius f = 0 := by
  simp [polyMoebius, hs]

/-- **Pellet's formula, squarefree case.** -/
theorem pellet_of_squarefree (hF : ringChar F ≠ 2) {f : F[X]} (hm : f.Monic) (hs : Squarefree f) :
    polyMoebius f = (-1) ^ f.natDegree * quadraticChar F f.discr := by
  obtain ⟨n, hn⟩ : ∃ n, f.natDegree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing f with
  | _ n ih =>
  obtain h0 | hpos := n.eq_zero_or_pos
  · subst h0
    rw [eq_one_of_monic_natDegree_zero hm hn, polyMoebius_of_squarefree squarefree_one]
    simp
  have hu : ¬ IsUnit f := fun h => by
    rw [natDegree_eq_zero_of_isUnit h] at hn; omega
  obtain ⟨p, hpm, hpi, hpd⟩ := exists_monic_irreducible_factor f hu
  obtain ⟨g, rfl⟩ := hpd
  have hgm : g.Monic := hpm.of_mul_monic_left hm
  have hdeg : (p * g).natDegree = p.natDegree + g.natDegree := hpm.natDegree_mul hgm
  have hp1 : 0 < p.natDegree := hpi.natDegree_pos
  have hgs : Squarefree g := hs.of_mul_right
  have hnd : ¬ p ∣ g := fun ⟨c, hc⟩ => hpi.not_isUnit (hs p ⟨c, by rw [hc, mul_assoc]⟩)
  have hcop : IsCoprime p g := (Irreducible.coprime_iff_not_dvd hpi).mpr hnd
  have hfac : (UniqueFactorizationMonoid.normalizedFactors (p * g)).card =
      (UniqueFactorizationMonoid.normalizedFactors g).card + 1 := by
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hpi.ne_zero hgm.ne_zero,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hpi, Multiset.card_add,
      Multiset.card_singleton, add_comm]
  have hμ : polyMoebius (p * g) = - polyMoebius g := by
    rw [polyMoebius_of_squarefree hs, polyMoebius_of_squarefree hgs, hfac, pow_succ]; ring
  have hirr := quadraticChar_discr_of_irreducible hF hpm hpi
  obtain ⟨k, hk⟩ : ∃ k, p.natDegree = k + 1 := Nat.exists_eq_succ_of_ne_zero hp1.ne'
  have hpsign : (-1 : ℤ) ^ p.natDegree * quadraticChar F p.discr = -1 := by
    rw [hirr, hk, Nat.add_sub_cancel, pow_succ]
    rcases neg_one_pow_eq_or ℤ k with h | h <;> rw [h] <;> norm_num
  obtain hg0 | hgpos := g.natDegree.eq_zero_or_pos
  · have hg1 : g = 1 := eq_one_of_monic_natDegree_zero hgm hg0
    subst hg1
    rw [mul_one] at hμ ⊢
    rw [hμ, polyMoebius_of_squarefree squarefree_one, hpsign]; simp
  have hlt : g.natDegree < n := by omega
  have hIH := ih _ hlt hgm hgs rfl
  have hres : resultant p g ≠ 0 := resultant_ne_zero p g hcop
  rw [hμ, hIH, hdeg, discr_mul_of_monic hpm hgm, map_mul, map_mul, quadraticChar_sq_one' hres, pow_add]
  linear_combination (-(-1 : ℤ) ^ g.natDegree * quadraticChar F g.discr) * hpsign

/-- **Pellet's formula** (Pellet 1878, Stickelberger 1897): for `q` odd and `f` monic over `𝔽_q`,
`μ(f) = (−1)^{deg f} · χ(disc f)`. -/
theorem pellet (hF : ringChar F ≠ 2) {f : F[X]} (hm : f.Monic) :
    polyMoebius f = (-1) ^ f.natDegree * quadraticChar F f.discr := by
  by_cases hs : Squarefree f
  · exact pellet_of_squarefree hF hm hs
  have hsep : ¬ f.Separable := fun h => hs h.squarefree
  have hd : f.discr = 0 := by
    by_contra hd
    exact hsep ((hm.isUnit_discr_iff_isCoprime_derivative).mp (isUnit_iff_ne_zero.mpr hd))
  rw [polyMoebius_of_not_squarefree hs, hd, quadraticChar_zero, mul_zero]

/-! ## Twin pairs over `𝔽_q[t]` -/

/-- A twin prime pair of `𝔽_q[t]`: `f` and `f + 1` monic irreducible. -/
def IsTwinPairFq (f : F[X]) : Prop := f.Monic ∧ Irreducible f ∧ Irreducible (f + 1)

theorem monic_add_one {f : F[X]} (hm : f.Monic) (hpos : 0 < f.natDegree) : (f + 1).Monic :=
  hm.add_of_left (by rw [degree_one]; exact natDegree_pos_iff_degree_pos.mp hpos)

theorem natDegree_add_one' {f : F[X]} (hpos : 0 < f.natDegree) : (f + 1).natDegree = f.natDegree :=
  natDegree_add_eq_left_of_degree_lt (by rw [degree_one]; exact natDegree_pos_iff_degree_pos.mp hpos)

/-- **A twin pair has `χ(disc f) = χ(disc(f + 1)) = (−1)^{deg f − 1}`.** -/
theorem twinFq_characters (hF : ringChar F ≠ 2) {f : F[X]} (h : IsTwinPairFq f) :
    quadraticChar F f.discr = (-1) ^ (f.natDegree - 1) ∧
      quadraticChar F (f + 1).discr = (-1) ^ (f.natDegree - 1) := by
  obtain ⟨hm, hi, hi1⟩ := h
  have hpos := hi.natDegree_pos
  refine ⟨quadraticChar_discr_of_irreducible hF hm hi, ?_⟩
  rw [← natDegree_add_one' hpos]
  exact quadraticChar_discr_of_irreducible hF (monic_add_one hm hpos) hi1

/-- `disc(f + 1) = disc f − 4` for a monic quadratic. -/
theorem discr_add_one_of_quadratic {f : F[X]} (hm : f.Monic) (h2 : f.natDegree = 2) :
    (f + 1).discr = f.discr - 4 := by
  have hd : f.degree = 2 := by rw [degree_eq_natDegree hm.ne_zero, h2]; rfl
  have hd1 : (f + 1).degree = 2 := by
    rw [degree_add_eq_left_of_degree_lt (by rw [hd, degree_one]; decide), hd]
  rw [discr_of_degree_eq_two hd1, discr_of_degree_eq_two hd]
  have hc2 : f.coeff 2 = 1 := by rw [← h2]; exact hm.coeff_natDegree
  simp [coeff_add, coeff_one, hc2]
  ring

/-- **A monic quadratic over `𝔽_q`, `q` odd, is irreducible exactly when its discriminant is a non-square.** -/
theorem irreducible_quadratic_iff (hF : ringChar F ≠ 2) {f : F[X]} (hm : f.Monic)
    (h2 : f.natDegree = 2) : Irreducible f ↔ quadraticChar F f.discr = -1 := by
  constructor
  · intro hi
    rw [quadraticChar_discr_of_irreducible hF hm hi, h2]; norm_num
  · intro hχ
    rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    by_contra hroots
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hroots
    have hdvd : X - C a ∣ f := dvd_iff_isRoot.mpr (isRoot_of_mem_roots ha)
    obtain ⟨g, rfl⟩ := hdvd
    have hgm : g.Monic := (monic_X_sub_C a).of_mul_monic_left hm
    have hg1 : g.natDegree = 1 := by
      rw [(monic_X_sub_C a).natDegree_mul hgm, natDegree_X_sub_C] at h2; omega
    have hgd : g.degree = 1 := by rw [degree_eq_natDegree hgm.ne_zero, hg1]; rfl
    rw [discr_X_sub_C_mul hgm, discr_of_degree_eq_one hgd, one_mul] at hχ
    by_cases he : g.eval a = 0
    · rw [he] at hχ; simp at hχ
    · rw [quadraticChar_sq_one' he] at hχ; norm_num at hχ

/-- **Twin quadratics**: `f` and `f + 1` (monic, degree `2`, `q` odd) are both irreducible exactly when `d = disc f`
and `d − 4` are both non-squares. -/
theorem twin_quadratic_iff (hF : ringChar F ≠ 2) {f : F[X]} (hm : f.Monic) (h2 : f.natDegree = 2) :
    IsTwinPairFq f ↔ quadraticChar F f.discr = -1 ∧ quadraticChar F (f.discr - 4) = -1 := by
  have hpos : 0 < f.natDegree := by omega
  have hm1 := monic_add_one hm hpos
  have h21 : (f + 1).natDegree = 2 := by rw [natDegree_add_one' hpos, h2]
  rw [IsTwinPairFq, irreducible_quadratic_iff hF hm h2, irreducible_quadratic_iff hF hm1 h21,
    discr_add_one_of_quadratic hm h2]
  exact ⟨fun h => h.2, fun h => ⟨hm, h⟩⟩

end FiniteField

end RH.TwinPrime
