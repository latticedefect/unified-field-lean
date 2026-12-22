import Vendor.Whole.Dec22.YangMillsTheta.SU3Torus
import Vendor.Whole.Dec16.ShtukaRH.ShtukaRH
import Theorems.Thm_RH_PhotonSector_chiNeg3_two

/-!
# The Eisenstein count

`RH.SU3Torus.EisensteinCount`: for `Re s > 1`, `Σ_{m,n ≥ 1} (m² + mn + n²)^{−s} = ζ(s) L(s, χ₋₃) − ζ(2s)`.

* **`ζ_K = ζ · L(χ₋₃)`** for `K = ℚ(ζ₃)` (`dedekindZeta_eq_leta0`), by the splitting of primes in `ℚ(ζ₃)` (`eis_splitting`: 3 ramified,
  `p ≡ 1 mod 3` split, `p ≡ 2 mod 3` inert), as `RH.ShtukaRH.dedekindZeta_eq_gaussLFun` does for `ℚ(i)`.
* **Ideals of norm `N` are the points of a sector** (`card_ideals_eq`): with `ε = 1 + ζ₃` a primitive sixth root of unity,
  `𝓞 K = ℤ + ℤε`, `N(m + nε) = m² + mn + n²` (`norm_pt`), the units are `ε^k` (`unit_eq_eps_pow`), multiplying by `ε` is the
  rotation `(m, n) ↦ (−n, m + n)` (`pt_mul_eps`), and every nonzero point has exactly one rotation in `{m ≥ 1, n ≥ 0}`
  (`exists_rot`, `rot_unique`). Ideals are principal (Mathlib's `three_pid`).
* **The sector is the cone plus its edge** (`tsum_split`, `tsum_sec_eq`): the edge `n = 0` carries `ζ(2s)`.
* **One unit of `ℤ/3` flux** (`twisted_eq`): the weighted cone sum is `½[(3^{1−s} − 1) ζ(s) L(s, χ₋₃) + (1 − 3^{1−2s}) ζ(2s)]`.
  With `λ = 1 + ε` of norm 3, the ideals of norm `3M` are `(λ)` times those of norm `M` (`card_ideals_three_mul`), so the norms
  divisible by 3 sum to `3^{−s} ζ_K` (`hasSum_sec_d3`); on the edge `3 ∣ m²` exactly when `3 ∣ m`, giving `3^{−2s} ζ(2s)`
  (`hasSum_edge_d3`).

On the proof path: closes the named input of `RH.SU3Torus.mellin_su3Torus_of_count`, so the SU(3) torus reaches `ζ L(χ₋₃)` with
no hypothesis, with and without flux (`mellin_su3Torus_eq`, `mellin_su3TorusTwisted_eq`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EisensteinCount

open NumberField Ideal IsDedekindDomain RH.ShtukaRH RH.PhotonSector

/-! ## `ζ_K = ζ · L(χ₋₃)` -/

/-- The local factor of `ζ(s) L(s, χ₋₃)` at `p`. -/
def eisLocal (p : ℕ) (s : ℂ) : ℂ := ((1 - (p : ℂ) ^ (-s)) * (1 - chiNeg3 (p : ZMod 3) * (p : ℂ) ^ (-s)))⁻¹

/-- The Euler product of `ζ(s) L(s, χ₋₃)`. -/
theorem leta0_hasProd {s : ℂ} (hs : 1 < s.re) : HasProd (fun p : Nat.Primes => eisLocal p s) (Leta0 s) := by
  have h1 := riemannZeta_eulerProduct_hasProd hs
  have h2 := DirichletCharacter.LSeries_eulerProduct_hasProd chiNeg3 hs
  rw [← DirichletCharacter.LFunction_eq_LSeries chiNeg3 hs] at h2
  unfold eisLocal Leta0
  simp_rw [mul_inv]
  exact h1.mul h2

variable {K : Type} [Field K] [NumberField K] [hK : IsCyclotomicExtension {3} ℚ K]

/-- **The splitting in `ℚ(ζ₃)`**: over `p` there are `g` primes, each of norm `p^f`, with `(g, f) = (1, 1)` at `p = 3`,
`(2, 1)` at `p ≡ 1 mod 3`, `(1, 2)` at `p ≡ 2 mod 3`. -/
theorem eis_splitting (p : Nat.Primes) :
    (∀ P ∈ primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K),
      absNorm P = (p : ℕ) ^ (span {((p : ℕ) : ℤ)}).inertiaDegIn (𝓞 K)) ∧
    (((p : ℕ) = 3 ∧ (primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K)).ncard = 1 ∧
        (span {((p : ℕ) : ℤ)}).inertiaDegIn (𝓞 K) = 1) ∨
      ((p : ℕ) % 3 = 1 ∧ (primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K)).ncard = 2 ∧
        (span {((p : ℕ) : ℤ)}).inertiaDegIn (𝓞 K) = 1) ∨
      ((p : ℕ) % 3 = 2 ∧ (primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K)).ncard = 1 ∧
        (span {((p : ℕ) : ℤ)}).inertiaDegIn (𝓞 K) = 2)) := by
  obtain ⟨p, hp⟩ := p
  have := Fact.mk hp
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {3} ℚ K
  refine ⟨fun P hP => ?_, ?_⟩
  · have := hP.1
    have := hP.2
    rw [← pow_inertiaDeg p P, inertiaDegIn_eq_inertiaDeg (span {(p : ℤ)}) P Gal(K/ℚ)]
  have hcount := ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (span {(p : ℤ)}) (𝓞 K) Gal(K/ℚ)
  rw [IsGaloisGroup.card_eq_finrank Gal(K/ℚ) ℚ K, IsCyclotomicExtension.Rat.finrank 3 K] at hcount
  have htot : Nat.totient 3 = 2 := by decide
  rw [htot] at hcount
  by_cases h3 : p = 3
  · subst h3
    have : IsCyclotomicExtension {3 ^ (0 + 1)} ℚ K := by norm_num; exact hK
    left
    exact ⟨rfl, IsCyclotomicExtension.Rat.ncard_primesOver_of_prime_pow 3 0 K,
      IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_prime_pow 3 0 K⟩
  · have hdvd : ¬ p ∣ 3 := fun h => h3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 h)
    have hf := IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K hdvd
    have he := IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K hdvd
    rw [he, hf, one_mul] at hcount
    rw [hf]
    have hcast : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with h | h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 (Nat.dvd_of_mod_eq_zero h)).symm h3
    · rw [hcast, h] at hcount ⊢
      have h1 : orderOf ((1 : ℕ) : ZMod 3) = 1 := by simp
      rw [h1, mul_one] at hcount
      exact Or.inr (Or.inl ⟨rfl, hcount, h1⟩)
    · rw [hcast, h] at hcount ⊢
      have h22 : ((2 : ℕ) : ZMod 3) ^ 2 = 1 := by rfl
      have h21 : ((2 : ℕ) : ZMod 3) ≠ 1 := by
        intro h
        have := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_one] at this
        norm_num at this
      have h2 : orderOf ((2 : ℕ) : ZMod 3) = 2 := orderOf_eq_prime h22 h21
      rw [h2] at hcount
      exact Or.inr (Or.inr ⟨rfl, Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2) (hcount.trans (one_mul 2).symm),
        h2⟩)

theorem chiNeg3_natCast_of_mod (p : ℕ) :
    (p % 3 = 0 → chiNeg3 (p : ZMod 3) = 0) ∧ (p % 3 = 1 → chiNeg3 (p : ZMod 3) = 1) ∧
      (p % 3 = 2 → chiNeg3 (p : ZMod 3) = -1) := by
  have hcast : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod p 3).symm
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [hcast, h, Nat.cast_zero]
    exact MulChar.map_nonunit _ not_isUnit_zero
  · rw [hcast, h, Nat.cast_one, map_one]
  · rw [hcast, h]
    exact chiNeg3_two

/-- **The local factor of `ζ_{ℚ(ζ₃)}` at `p` is that of `ζ(s) L(s, χ₋₃)`.** -/
theorem prod_primesOver_eq_eisLocal (p : Nat.Primes) (s : ℂ)
    [Fintype (primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K))] :
    ∏ P : primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K), (1 - ((absNorm P.1 : ℕ) : ℂ) ^ (-s))⁻¹ = eisLocal p s := by
  obtain ⟨hnorm, hcase⟩ := eis_splitting (K := K) p
  have hP : ∀ P : primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K), (1 - ((absNorm P.1 : ℕ) : ℂ) ^ (-s))⁻¹ =
      (1 - ((p : ℂ) ^ (-s)) ^ (span {((p : ℕ) : ℤ)}).inertiaDegIn (𝓞 K))⁻¹ := by
    intro P
    rw [hnorm P.1 P.2, natCast_pow_cpow]
  rw [Finset.prod_congr rfl fun P _ => hP P, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card,
    Nat.card_coe_set_eq, eisLocal]
  obtain ⟨c0, c1, c2⟩ := chiNeg3_natCast_of_mod (p : ℕ)
  set x := (p : ℂ) ^ (-s)
  rcases hcase with ⟨h, hg, hf⟩ | ⟨h, hg, hf⟩ | ⟨h, hg, hf⟩
  · rw [hg, hf, c0 (by omega)]
    simp
  · rw [hg, hf, c1 h]
    simp only [pow_one, one_mul, sq, mul_inv]
  · rw [hg, hf, c2 h]
    simp
    rw [← mul_inv]
    congr 1
    ring

/-- **The Euler product of `ζ_{ℚ(ζ₃)}`, regrouped by rational primes**, is that of `ζ(s) L(s, χ₋₃)`. -/
theorem dedekindZeta_hasProd_eisLocal {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => eisLocal p s) (NumberField.dedekindZeta K s) := by
  have h := OAI.NumberTheory.Transcendence.Artin.Dedekind.euler K hs
  rw [← (Equiv.sigmaFiberEquiv (primeBelow K)).hasProd_iff] at h
  refine h.sigma fun p => ?_
  let : Fintype (primesOver (span {((p : ℕ) : ℤ)}) (𝓞 K)) :=
    (Algebra.QuasiFinite.finite_primesOver _).fintype
  let : Fintype {v : HeightOneSpectrum (𝓞 K) // primeBelow K v = p} := Fintype.ofEquiv _ (fiberEquiv p).symm
  have hprod : ∏ v : {v : HeightOneSpectrum (𝓞 K) // primeBelow K v = p},
      (1 - OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K s v.1.asIdeal)⁻¹ = eisLocal p s := by
    rw [← prod_primesOver_eq_eisLocal (K := K) p s]
    exact Fintype.prod_equiv (fiberEquiv p) _ _ fun v => rfl
  have e := hasProd_fintype (fun v : {v : HeightOneSpectrum (𝓞 K) // primeBelow K v = p} =>
    (1 - OAI.NumberTheory.Transcendence.Artin.Dedekind.weight K s v.1.asIdeal)⁻¹)
  rw [hprod] at e
  exact e

/-- **`ζ_{ℚ(ζ₃)} = ζ · L(χ₋₃)`**, `Re s > 1`: the record's `Leta0` is the Dedekind zeta function of the Eisenstein field. -/
theorem dedekindZeta_eq_leta0 {s : ℂ} (hs : 1 < s.re) : NumberField.dedekindZeta K s = Leta0 s :=
  (dedekindZeta_hasProd_eisLocal hs).unique (leta0_hasProd hs)

/-! ## Ideals of norm `N` and the points of a sector -/

section Sector

variable (K)

/-- `ζ₃` as an integer of `K`. -/
def z : 𝓞 K := (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger

/-- `ε = 1 + ζ₃ = −ζ₃²`, a primitive sixth root of unity. -/
def eps : 𝓞 K := 1 + z K

/-- The point `m + nε` of `𝓞 K`. -/
def pt (m n : ℤ) : 𝓞 K := m + n * eps K

/-- The `ℤ`-basis `1, ζ₃` of `𝓞 K`. -/
def bas : Module.Basis (Fin 2) ℤ (𝓞 K) :=
  (IsCyclotomicExtension.zeta_spec 3 ℚ K).integralPowerBasis.basis.reindex
    (finCongr (by rw [IsPrimitiveRoot.integralPowerBasis_dim]; decide))

variable {K}

theorem z_prim : IsPrimitiveRoot (z K) 3 := (IsCyclotomicExtension.zeta_spec 3 ℚ K).toInteger_isPrimitiveRoot

theorem z_sq : z K ^ 2 = -z K - 1 := by
  have h := (z_prim (K := K)).geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  linear_combination h

theorem eps_sq : eps K ^ 2 = eps K - 1 := by
  unfold eps
  linear_combination (z_sq (K := K))

theorem eps_cube : eps K ^ 3 = -1 := by
  linear_combination (eps K + 1) * (eps_sq (K := K))

theorem pt_mul_eps (m n : ℤ) : pt K m n * eps K = pt K (-n) (m + n) := by
  unfold pt
  push_cast
  linear_combination (n : 𝓞 K) * (eps_sq (K := K))

theorem bas_apply (i : Fin 2) : bas K i = z K ^ (i : ℕ) := by
  rw [bas, Module.Basis.reindex_apply, PowerBasis.coe_basis, IsPrimitiveRoot.integralPowerBasis_gen]
  rfl

theorem repr_elt (u v : ℤ) : (bas K).repr ((u : 𝓞 K) + v * z K) 0 = u ∧ (bas K).repr ((u : 𝓞 K) + v * z K) 1 = v := by
  have e : (u : 𝓞 K) + v * z K = (bas K).equivFun.symm ![u, v] := by
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, bas_apply, bas_apply]
    simp [zsmul_eq_mul]
  rw [e, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  exact ⟨rfl, rfl⟩

/-- **The norm of `u + vζ₃`** is `u² − uv + v²`. -/
theorem norm_elt (u v : ℤ) : Algebra.norm ℤ ((u : 𝓞 K) + v * z K) = u ^ 2 - u * v + v ^ 2 := by
  have hz1 : ((u : 𝓞 K) + v * z K) * z K = ((-v : ℤ) : 𝓞 K) + ((u - v : ℤ) : 𝓞 K) * z K := by
    push_cast
    linear_combination (v : 𝓞 K) * (z_sq (K := K))
  have r0 := repr_elt (K := K) u v
  have r1 := repr_elt (K := K) (-v) (u - v)
  have hdet : ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
      @Matrix.det (Fin 2) (Classical.decEq _) _ ℤ _ A = A 0 0 * A 1 1 - A 0 1 * A 1 0 := fun A => by
    convert Matrix.det_fin_two A
  rw [Algebra.norm_eq_matrix_det (bas K), hdet]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, bas_apply, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
  rw [hz1, r0.1, r0.2, r1.1, r1.2]
  ring

theorem pt_eq_elt (m n : ℤ) : pt K m n = ((m + n : ℤ) : 𝓞 K) + (n : ℤ) * z K := by
  unfold pt eps
  push_cast
  ring

/-- **The norm of `m + nε`** is `m² + mn + n²`. -/
theorem norm_pt (m n : ℤ) : Algebra.norm ℤ (pt K m n) = m ^ 2 + m * n + n ^ 2 := by
  rw [pt_eq_elt, norm_elt]
  ring

theorem exists_pt (x : 𝓞 K) : ∃ m n : ℤ, x = pt K m n := by
  have h := (bas K).sum_repr x
  rw [Fin.sum_univ_two, bas_apply, bas_apply] at h
  refine ⟨(bas K).repr x 0 - (bas K).repr x 1, (bas K).repr x 1, ?_⟩
  rw [pt_eq_elt]
  conv_lhs => rw [← h]
  simp [zsmul_eq_mul]

theorem pt_inj {m n m' n' : ℤ} (h : pt K m n = pt K m' n') : m = m' ∧ n = n' := by
  rw [pt_eq_elt, pt_eq_elt] at h
  have h0 := congrArg (fun x => (bas K).repr x 0) h
  have h1 := congrArg (fun x => (bas K).repr x 1) h
  simp only [(repr_elt _ _).1, (repr_elt _ _).2] at h0 h1
  omega

/-- The rotation by `60°`: multiplication by `ε` in the coordinates of `m + nε`. -/
def rot (v : ℤ × ℤ) : ℤ × ℤ := (-v.2, v.1 + v.2)

theorem pt_mul_eps_pow (k : ℕ) (v : ℤ × ℤ) : pt K v.1 v.2 * eps K ^ k = pt K (rot^[k] v).1 (rot^[k] v).2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mul_assoc, ih, pt_mul_eps, Function.iterate_succ_apply']; rfl

theorem rot_iter (x y : ℤ) : rot^[1] (x, y) = (-y, x + y) ∧ rot^[2] (x, y) = (-x - y, x) ∧ rot^[3] (x, y) = (-x, -y) ∧
    rot^[4] (x, y) = (y, -x - y) ∧ rot^[5] (x, y) = (x + y, -x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, rot] <;>
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

/-- The sector `m ≥ 1, n ≥ 0`. -/
def inS (v : ℤ × ℤ) : Prop := 1 ≤ v.1 ∧ 0 ≤ v.2

/-- **Every nonzero point has a rotation in the sector.** -/
theorem exists_rot (x y : ℤ) (hv : x ≠ 0 ∨ y ≠ 0) : ∃ k < 6, inS (rot^[k] (x, y)) := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := rot_iter x y
  rcases (show (1 ≤ x ∧ 0 ≤ y) ∨ (y ≤ -1 ∧ 0 ≤ x + y) ∨ (0 ≤ x ∧ x + y ≤ -1) ∨ (x ≤ -1 ∧ y ≤ 0) ∨
      (1 ≤ y ∧ x + y ≤ 0) ∨ (x ≤ 0 ∧ 1 ≤ x + y) by omega) with h | h | h | h | h | h
  · exact ⟨0, by norm_num, h⟩
  · exact ⟨1, by norm_num, by rw [r1]; unfold inS; dsimp only; omega⟩
  · exact ⟨2, by norm_num, by rw [r2]; unfold inS; dsimp only; omega⟩
  · exact ⟨3, by norm_num, by rw [r3]; unfold inS; dsimp only; omega⟩
  · exact ⟨4, by norm_num, by rw [r4]; unfold inS; dsimp only; omega⟩
  · exact ⟨5, by norm_num, by rw [r5]; unfold inS; dsimp only; omega⟩

/-- **The rotation in the sector is unique**: the six rotations of the sector are disjoint. -/
theorem rot_unique (x y : ℤ) (hv : inS (x, y)) {k : ℕ} (hk : k < 6) (h : inS (rot^[k] (x, y))) : k = 0 := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := rot_iter x y
  unfold inS at hv
  dsimp only at hv
  interval_cases k
  · rfl
  all_goals first
    | (rw [r1] at h; unfold inS at h; dsimp only at h; omega)
    | (rw [r2] at h; unfold inS at h; dsimp only at h; omega)
    | (rw [r3] at h; unfold inS at h; dsimp only at h; omega)
    | (rw [r4] at h; unfold inS at h; dsimp only at h; omega)
    | (rw [r5] at h; unfold inS at h; dsimp only at h; omega)

/-- **The units are the six powers of `ε`.** -/
theorem unit_eq_eps_pow (u : (𝓞 K)ˣ) : ∃ k < 6, (u : 𝓞 K) = eps K ^ k := by
  have hζ := IsCyclotomicExtension.zeta_spec 3 ℚ K
  have hmem := IsCyclotomicExtension.Rat.Three.Units.mem hζ u
  have hz : (hζ.toInteger : 𝓞 K) = z K := rfl
  have e1 : eps K ^ 1 = -(z K) ^ 2 := by
    rw [pow_one]
    unfold eps
    linear_combination (z_sq (K := K))
  have e2 : eps K ^ 2 = z K := by
    rw [eps_sq]
    unfold eps
    ring
  have e3 : eps K ^ 3 = -1 := eps_cube
  have e4 : eps K ^ 4 = (z K) ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, e2]
  have e5 : eps K ^ 5 = -(z K) := by rw [show 5 = 3 + 2 from rfl, pow_add, e3, e2]; ring
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h <;> rw [h]
  · exact ⟨0, by norm_num, by simp⟩
  · exact ⟨3, by norm_num, by rw [e3]; simp⟩
  · exact ⟨2, by norm_num, by rw [e2]; simp [hz]⟩
  · exact ⟨5, by norm_num, by rw [e5]; simp [hz]⟩
  · exact ⟨4, by norm_num, by rw [e4]; simp [hz]⟩
  · exact ⟨1, by norm_num, by rw [e1]; simp [hz]⟩

theorem eps_isUnit : IsUnit (eps K) :=
  IsUnit.of_pow_eq_one (show eps K ^ 6 = 1 by rw [show 6 = 3 * 2 from rfl, pow_mul, eps_cube]; norm_num)
    (by norm_num)

theorem absNorm_span_pt (a b : ℕ) :
    absNorm (span {pt K ((a : ℤ) + 1) b}) = RH.SU3Torus.eisNorm (a + 1) b := by
  rw [absNorm_span_singleton, norm_pt]
  have e : ((a : ℤ) + 1) ^ 2 + ((a : ℤ) + 1) * b + (b : ℤ) ^ 2 = ((RH.SU3Torus.eisNorm (a + 1) b : ℕ) : ℤ) := by
    unfold RH.SU3Torus.eisNorm
    push_cast
    ring
  rw [e, Int.natAbs_natCast]

/-- **Ideals of norm `N` are the points of the sector of norm `N`.** -/
theorem card_ideals_eq (N : ℕ) (hN : 1 ≤ N) :
    Nat.card {I : Ideal (𝓞 K) // absNorm I = N} = Nat.card {p : ℕ × ℕ // RH.SU3Torus.eisNorm (p.1 + 1) p.2 = N} := by
  symm
  let F : {p : ℕ × ℕ // RH.SU3Torus.eisNorm (p.1 + 1) p.2 = N} → {I : Ideal (𝓞 K) // absNorm I = N} :=
    fun p => ⟨span {pt K ((p.1.1 : ℤ) + 1) p.1.2}, by rw [absNorm_span_pt, p.2]⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨fun p q hpq => ?_, fun I => ?_⟩)
  · have h := congrArg Subtype.val hpq
    simp only [F] at h
    obtain ⟨u, hu⟩ := (span_singleton_eq_span_singleton.1 h)
    obtain ⟨k, hk, hku⟩ := unit_eq_eps_pow u
    rw [hku] at hu
    have h2 := pt_mul_eps_pow (K := K) k ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ))
    rw [hu] at h2
    obtain ⟨e1, e2⟩ := pt_inj h2
    have hq : inS (rot^[k] ((p.1.1 : ℤ) + 1, (p.1.2 : ℤ))) := by
      unfold inS
      rw [← e1, ← e2]
      omega
    have hk0 := rot_unique _ _ (by unfold inS; dsimp only; omega) hk hq
    subst hk0
    simp only [Function.iterate_zero_apply] at e1 e2
    apply Subtype.ext
    apply Prod.ext <;> omega
  · obtain ⟨I, hI⟩ := I
    have hI0 : I ≠ ⊥ := by
      rintro rfl
      rw [absNorm_bot] at hI
      omega
    have := IsCyclotomicExtension.Rat.three_pid K
    obtain ⟨m, n, hg⟩ := exists_pt (Submodule.IsPrincipal.generator I)
    have hmn : m ≠ 0 ∨ n ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hI0
      rw [← Ideal.span_singleton_generator I, hg, hc.1, hc.2]
      simp [pt]
    obtain ⟨k, hk, hS⟩ := exists_rot m n hmn
    set w := rot^[k] (m, n) with hw
    obtain ⟨hw1, hw2⟩ := hS
    have hpt : pt K ((((w.1 - 1).toNat : ℕ) : ℤ) + 1) ((w.2.toNat : ℕ) : ℤ) = Submodule.IsPrincipal.generator I * eps K ^ k := by
      rw [hg, pt_mul_eps_pow k (m, n), ← hw]
      congr 1 <;> omega
    have hspan : span {pt K ((((w.1 - 1).toNat : ℕ) : ℤ) + 1) ((w.2.toNat : ℕ) : ℤ)} = I := by
      rw [hpt, Ideal.span_singleton_mul_right_unit (eps_isUnit.pow k), Ideal.span_singleton_generator]
    refine ⟨⟨((w.1 - 1).toNat, w.2.toNat), ?_⟩, Subtype.ext ?_⟩
    · rw [← absNorm_span_pt (K := K), hspan, hI]
    · exact hspan

end Sector

/-! ## The sector sum is `ζ_K`, and it splits into the cone and its edge -/

section Count

open RH.SU3Torus

theorem secNorm_pos (p : ℕ × ℕ) : 0 < eisNorm (p.1 + 1) p.2 := by
  unfold eisNorm
  positivity

theorem le_secNorm (p : ℕ × ℕ) : ((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1) ≤ (eisNorm (p.1 + 1) p.2 : ℝ) := by
  unfold eisNorm
  push_cast
  have ha : (0 : ℝ) ≤ p.1 := Nat.cast_nonneg _
  nlinarith [sq_nonneg (p.2 : ℝ), mul_nonneg ha (by positivity : (0 : ℝ) ≤ (p.1 : ℝ) + 1)]

/-- **The sector sum converges** for `Re s > 1`. -/
theorem summable_sec {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : ℕ × ℕ => ((eisNorm (p.1 + 1) p.2 : ℕ) : ℂ) ^ (-s) := by
  have h1 : Summable fun a : ℕ => 1 / ((a : ℝ) + 1) ^ s.re := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.2 hs)
    refine this.congr fun a => ?_
    push_cast
    rfl
  have hprod := h1.mul_of_nonneg h1 (fun _ => by positivity) (fun _ => by positivity)
  refine Summable.of_norm_bounded hprod (fun p => ?_)
  have hN : (0 : ℝ) < eisNorm (p.1 + 1) p.2 := by exact_mod_cast secNorm_pos p
  have ha : (0 : ℝ) < (p.1 : ℝ) + 1 := by positivity
  have hb : (0 : ℝ) < (p.2 : ℝ) + 1 := by positivity
  have hσ : 0 < s.re := by linarith
  have hle : (((p.1 : ℝ) + 1) * ((p.2 : ℝ) + 1)) ^ s.re ≤ (eisNorm (p.1 + 1) p.2 : ℝ) ^ s.re :=
    Real.rpow_le_rpow (by positivity) (le_secNorm p) hσ.le
  rw [Complex.norm_natCast_cpow_of_pos (secNorm_pos p), Complex.neg_re, Real.rpow_neg hN.le]
  rw [Real.mul_rpow ha.le hb.le] at hle
  rw [div_mul_div_comm, one_mul, one_div]
  exact inv_anti₀ (by positivity) hle

theorem fiber_finite (N : ℕ) : Finite {p : ℕ × ℕ // eisNorm (p.1 + 1) p.2 = N} := by
  have hs : Set.Finite {p : ℕ × ℕ | eisNorm (p.1 + 1) p.2 = N} := by
    refine ((Set.finite_Iio (N + 1)).prod (Set.finite_Iio (N + 1))).subset fun p hp => ?_
    simp only [Set.mem_ofPred_eq] at hp
    simp only [Set.mem_prod, Set.mem_Iio]
    unfold eisNorm at hp
    have h1 : p.1 + 1 ≤ (p.1 + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
    have h2 : p.2 ≤ p.2 ^ 2 := Nat.le_self_pow two_ne_zero _
    constructor <;> nlinarith [Nat.zero_le ((p.1 + 1) * p.2)]
  exact hs.to_subtype

/-- **The fibre of norm `N`** sums to the `N`-th term of the Dedekind `L`-series. -/
theorem hasSum_fiber (s : ℂ) (N : ℕ) :
    HasSum (fun p : {p : ℕ × ℕ // eisNorm (p.1 + 1) p.2 = N} => ((eisNorm (p.1.1 + 1) p.1.2 : ℕ) : ℂ) ^ (-s))
      (LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s N) := by
  have := fiber_finite N
  let : Fintype {p : ℕ × ℕ // eisNorm (p.1 + 1) p.2 = N} := Fintype.ofFinite _
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : IsEmpty {p : ℕ × ℕ // eisNorm (p.1 + 1) p.2 = 0} := ⟨fun p => (secNorm_pos p.1).ne' p.2⟩
    rw [LSeries.term_zero]
    exact hasSum_empty
  have e := hasSum_fintype (fun p : {p : ℕ × ℕ // eisNorm (p.1 + 1) p.2 = N} =>
    ((eisNorm (p.1.1 + 1) p.1.2 : ℕ) : ℂ) ^ (-s))
  have hc : ∀ p : {p : ℕ × ℕ // eisNorm (p.1 + 1) p.2 = N}, ((eisNorm (p.1.1 + 1) p.1.2 : ℕ) : ℂ) ^ (-s) =
      (N : ℂ) ^ (-s) := fun p => by rw [p.2]
  rw [Finset.sum_congr rfl fun p _ => hc p, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    ← card_ideals_eq (K := K) N hN] at e
  rw [LSeries.term_of_ne_zero hN.ne', div_eq_mul_inv, ← Complex.cpow_neg, ← nsmul_eq_mul]
  exact e

/-- **`ζ_K` is the sector sum**: `ζ_{ℚ(ζ₃)}(s) = Σ_{m ≥ 1, n ≥ 0} (m² + mn + n²)^{−s}`. -/
theorem hasSum_sec_dedekindZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : ℕ × ℕ => ((eisNorm (p.1 + 1) p.2 : ℕ) : ℂ) ^ (-s)) (NumberField.dedekindZeta K s) := by
  have h := (summable_sec hs).hasSum
  rw [← (Equiv.sigmaFiberEquiv fun p : ℕ × ℕ => eisNorm (p.1 + 1) p.2).hasSum_iff] at h
  have h2 := h.sigma (g := fun N => LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s N)
    fun N => hasSum_fiber (K := K) s N
  rw [NumberField.dedekindZeta, LSeries, h2.tsum_eq]
  exact (summable_sec hs).hasSum

theorem shift_inj : Function.Injective fun p : ℕ × ℕ => (p.1, p.2 + 1) := fun p q h => by
  simp only [Prod.mk.injEq, add_left_inj] at h
  exact Prod.ext h.1 h.2

/-- **A sum over the sector is its edge `n = 0` plus its cone `n ≥ 1`.** -/
theorem tsum_split (F : ℕ × ℕ → ℂ) (hF : Summable F) :
    ∑' p : ℕ × ℕ, F p = ∑' a : ℕ, F (a, 0) + ∑' p : ℕ × ℕ, F (p.1, p.2 + 1) := by
  have hedge : Summable fun a : ℕ => F (a, 0) :=
    hF.comp_injective (i := fun a : ℕ => (a, 0)) fun _ _ h => (Prod.mk.inj h).1
  have hcone : Summable fun p : ℕ × ℕ => F (p.1, p.2 + 1) := hF.comp_injective shift_inj
  have hcone2 : Summable fun a : ℕ => ∑' b : ℕ, F (a, b + 1) := hcone.prod
  calc ∑' p : ℕ × ℕ, F p = ∑' a : ℕ, ∑' b : ℕ, F (a, b) := hF.tsum_prod' fun a => hF.prod_factor a
    _ = ∑' a : ℕ, (F (a, 0) + ∑' b : ℕ, F (a, b + 1)) :=
          tsum_congr fun a => (hF.prod_factor a).tsum_eq_zero_add
    _ = ∑' a : ℕ, F (a, 0) + ∑' a : ℕ, ∑' b : ℕ, F (a, b + 1) := hedge.tsum_add hcone2
    _ = ∑' a : ℕ, F (a, 0) + ∑' p : ℕ × ℕ, F (p.1, p.2 + 1) := by
          rw [hcone.tsum_prod' fun a => hcone.prod_factor a]

theorem summable_edge {s : ℂ} (hs : 1 < s.re) : Summable fun a : ℕ => ((eisNorm (a + 1) 0 : ℕ) : ℂ) ^ (-s) :=
  (summable_sec hs).comp_injective (i := fun a : ℕ => (a, 0)) fun _ _ h => (Prod.mk.inj h).1

/-- **The edge `n = 0` carries `ζ(2s)`**: its norms are the squares `m²`. -/
theorem tsum_edge {s : ℂ} (hs : 1 < s.re) :
    ∑' a : ℕ, ((eisNorm (a + 1) 0 : ℕ) : ℂ) ^ (-s) = riemannZeta (2 * s) := by
  have h2 : 1 < (2 * s).re := by
    rw [show (2 * s).re = 2 * s.re by simp]
    linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow h2]
  refine tsum_congr fun a => ?_
  have hne : ((a + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  have e : ((eisNorm (a + 1) 0 : ℕ) : ℂ) = ((a + 1 : ℕ) : ℂ) * ((a + 1 : ℕ) : ℂ) := by
    unfold eisNorm
    push_cast
    ring
  rw [e, Complex.natCast_mul_natCast_cpow, ← Complex.cpow_add _ _ hne, one_div, ← Complex.cpow_neg]
  push_cast
  congr 1
  ring

/-- **The sector is the cone plus its edge**: `Σ_{m ≥ 1, n ≥ 0} = Σ_{m, n ≥ 1} + ζ(2s)`. -/
theorem tsum_sec_eq {s : ℂ} (hs : 1 < s.re) :
    ∑' p : ℕ × ℕ, ((eisNorm (p.1 + 1) p.2 : ℕ) : ℂ) ^ (-s) = eisSum s + riemannZeta (2 * s) := by
  rw [tsum_split _ (summable_sec hs), tsum_edge hs, add_comm]
  rfl

/-- **The Eisenstein count**: `Σ_{m,n ≥ 1} (m² + mn + n²)^{−s} = ζ(s) L(s, χ₋₃) − ζ(2s)` for `Re s > 1`, with `ζ L(χ₋₃)` the
Dedekind zeta function of any `ℚ(ζ₃)`. -/
theorem eisSum_eq (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] {s : ℂ} (hs : 1 < s.re) :
    eisSum s = Leta0 s - riemannZeta (2 * s) := by
  rw [← dedekindZeta_eq_leta0 (K := K) hs, ← (hasSum_sec_dedekindZeta (K := K) hs).tsum_eq, tsum_sec_eq hs]
  ring

end Count

/-- Mathlib's `CyclotomicField 3 ℚ` is a `3`-rd cyclotomic extension of `ℚ`. -/
theorem isCyclotomicExtension_three : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := by
  have : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension 3 ℚ

/-- **`RH.SU3Torus.EisensteinCount` holds.** -/
theorem eisensteinCount : RH.SU3Torus.EisensteinCount := fun _ hs =>
  @eisSum_eq (CyclotomicField 3 ℚ) _ _ isCyclotomicExtension_three _ hs

/-- **The area transform of the SU(3) Yang–Mills torus** is `Γ(s) 3^s (ζ(s) L(s, χ₋₃) − ζ(2s))` for `Re s > 1`. -/
theorem mellin_su3Torus_eq {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t => ((Real.exp (-t) * RH.SU3Torus.su3Torus t : ℝ) : ℂ)) s =
      Complex.Gamma s * 3 ^ s * (Leta0 s - riemannZeta (2 * s)) :=
  RH.SU3Torus.mellin_su3Torus_of_count eisensteinCount hs

/-! ## One unit of `ℤ/3` flux: the closed form -/

section Flux

open RH.SU3Torus

variable (K) in
/-- `λ = 1 + ε`, of norm 3: it generates the prime of `𝓞 K` above 3. -/
def lam : 𝓞 K := 1 + eps K

theorem pt_mul_lam (m n : ℤ) : pt K m n * lam K = pt K (m - n) (m + 2 * n) := by
  unfold pt lam
  push_cast
  linear_combination (n : 𝓞 K) * (eps_sq (K := K))

theorem norm_lam : Algebra.norm ℤ (lam K) = 3 := by
  rw [show lam K = pt K 1 1 by unfold lam pt; push_cast; ring, norm_pt]
  norm_num

theorem lam_ne_zero : lam K ≠ 0 := fun h => by
  have := norm_lam (K := K)
  rw [h, Algebra.norm_zero] at this
  norm_num at this

theorem absNorm_span_lam : absNorm (span {lam K}) = 3 := by
  rw [absNorm_span_singleton, norm_lam]
  rfl

/-- **`3 ∣ N(x)` makes `λ` divide `x`**: `N(m + nε) ≡ (m − n)² mod 3`, and `(m − n)/3` gives the quotient. -/
theorem exists_mul_lam (x : 𝓞 K) (h : (3 : ℤ) ∣ Algebra.norm ℤ x) : ∃ y, x = y * lam K := by
  obtain ⟨m, n, rfl⟩ := exists_pt x
  rw [norm_pt] at h
  have h2 : (3 : ℤ) ∣ (m - n) ^ 2 := by
    have e : (m - n) ^ 2 = m ^ 2 + m * n + n ^ 2 - 3 * (m * n) := by ring
    rw [e]
    exact dvd_sub h (dvd_mul_right 3 _)
  obtain ⟨k, hk⟩ := Int.prime_three.dvd_of_dvd_pow h2
  refine ⟨pt K (m - k) (-k), ?_⟩
  rw [pt_mul_lam]
  congr 1 <;> linarith

/-- **Ideals of norm `3M` are `(λ)` times the ideals of norm `M`.** -/
theorem card_ideals_three_mul (M : ℕ) :
    Nat.card {I : Ideal (𝓞 K) // absNorm I = 3 * M} = Nat.card {I : Ideal (𝓞 K) // absNorm I = M} := by
  symm
  have hP : span {lam K} ≠ (0 : Ideal (𝓞 K)) := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact lam_ne_zero
  let F : {I : Ideal (𝓞 K) // absNorm I = M} → {I : Ideal (𝓞 K) // absNorm I = 3 * M} :=
    fun I => ⟨span {lam K} * I.1, by rw [map_mul, absNorm_span_lam, I.2]⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨fun I J h => ?_, fun J => ?_⟩)
  · exact Subtype.ext (mul_left_cancel₀ hP (congrArg Subtype.val h))
  · obtain ⟨J, hJ⟩ := J
    have := IsCyclotomicExtension.Rat.three_pid K
    obtain ⟨g, rfl⟩ : ∃ g, J = span {g} := ⟨_, (Ideal.span_singleton_generator J).symm⟩
    have h3 : (3 : ℤ) ∣ Algebra.norm ℤ g := by
      have h' : 3 ∣ (Algebra.norm ℤ g).natAbs := by
        rw [absNorm_span_singleton] at hJ
        rw [hJ]
        exact dvd_mul_right 3 M
      exact Int.ofNat_dvd_left.2 h'
    obtain ⟨y, rfl⟩ := exists_mul_lam g h3
    have hJ' : span {y * lam K} = span {lam K} * span {y} := by
      rw [mul_comm y, Ideal.span_singleton_mul_span_singleton]
    have hy : absNorm (span {y}) = M := by
      rw [hJ', map_mul, absNorm_span_lam] at hJ
      omega
    exact ⟨⟨span {y}, hy⟩, Subtype.ext hJ'.symm⟩

/-- `1` on multiples of 3, `0` elsewhere. -/
def d3 (N : ℕ) : ℂ := if 3 ∣ N then 1 else 0

theorem fluxWeight_eq (N : ℕ) : fluxWeight N = 3 / 2 * d3 N - 1 / 2 := by
  unfold fluxWeight d3
  split_ifs <;> norm_num

theorem hasSum_fiber_d3 (s : ℂ) (N : ℕ) :
    HasSum (fun p : {p : ℕ × ℕ // eisNorm (p.1 + 1) p.2 = N} =>
        d3 (eisNorm (p.1.1 + 1) p.1.2) * ((eisNorm (p.1.1 + 1) p.1.2 : ℕ) : ℂ) ^ (-s))
      (LSeries.term (fun n => d3 n * (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : IsEmpty {p : ℕ × ℕ // eisNorm (p.1 + 1) p.2 = 0} := ⟨fun p => (secNorm_pos p.1).ne' p.2⟩
    rw [LSeries.term_zero]
    exact hasSum_empty
  have h := (hasSum_fiber (K := K) s N).mul_left (d3 N)
  rw [LSeries.term_of_ne_zero hN.ne'] at h
  have hf : (fun p : {p : ℕ × ℕ // eisNorm (p.1 + 1) p.2 = N} =>
      d3 (eisNorm (p.1.1 + 1) p.1.2) * ((eisNorm (p.1.1 + 1) p.1.2 : ℕ) : ℂ) ^ (-s)) =
      fun p => d3 N * ((eisNorm (p.1.1 + 1) p.1.2 : ℕ) : ℂ) ^ (-s) := funext fun p => by rw [p.2]
  rw [hf, LSeries.term_of_ne_zero hN.ne', mul_div_assoc]
  exact h

/-- The Dedekind `L`-series of `K` term by term. -/
theorem hasSum_term {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun N => LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s N)
      (NumberField.dedekindZeta K s) := by
  have h := (summable_sec hs).hasSum
  rw [← (Equiv.sigmaFiberEquiv fun p : ℕ × ℕ => eisNorm (p.1 + 1) p.2).hasSum_iff] at h
  have h2 := h.sigma (g := fun N => LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s N)
    fun N => hasSum_fiber (K := K) s N
  rw [NumberField.dedekindZeta, LSeries, h2.tsum_eq]
  exact h2

theorem term_three_mul (s : ℂ) (M : ℕ) :
    LSeries.term (fun n => d3 n * (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s (3 * M) =
      (3 : ℂ) ^ (-s) * LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp only [mul_zero, LSeries.term_zero]
  have h3M : 3 * M ≠ 0 := by omega
  have hd : d3 (3 * M) = 1 := by
    unfold d3
    rw [if_pos (dvd_mul_right 3 M)]
  rw [LSeries.term_of_ne_zero h3M, LSeries.term_of_ne_zero hM.ne', card_ideals_three_mul, hd, one_mul, Nat.cast_mul,
    Complex.natCast_mul_natCast_cpow, Nat.cast_ofNat, Complex.cpow_neg]
  have h1 : (3 : ℂ) ^ s ≠ 0 := cpow_ne_zero' (by norm_num) s
  have h2 : (M : ℂ) ^ s ≠ 0 := cpow_ne_zero' (by exact_mod_cast hM.ne') s
  field_simp

/-- **The norms divisible by 3 sum to `3^{−s} ζ_K`**: they are the norms of `(λ) I`. -/
theorem hasSum_sec_d3 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : ℕ × ℕ => d3 (eisNorm (p.1 + 1) p.2) * ((eisNorm (p.1 + 1) p.2 : ℕ) : ℂ) ^ (-s))
      ((3 : ℂ) ^ (-s) * NumberField.dedekindZeta K s) := by
  have hsum : Summable fun p : ℕ × ℕ => d3 (eisNorm (p.1 + 1) p.2) * ((eisNorm (p.1 + 1) p.2 : ℕ) : ℂ) ^ (-s) := by
    refine Summable.of_norm_bounded (summable_norm_iff.2 (summable_sec hs)) fun p => ?_
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    unfold d3
    split_ifs <;> simp
  have h := hsum.hasSum
  rw [← (Equiv.sigmaFiberEquiv fun p : ℕ × ℕ => eisNorm (p.1 + 1) p.2).hasSum_iff] at h
  have h2 := h.sigma
    (g := fun N => LSeries.term (fun n => d3 n * (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s N)
    fun N => hasSum_fiber_d3 (K := K) s N
  have hinj : Function.Injective fun M : ℕ => 3 * M := fun a b h => by simp only at h; omega
  have h3 : HasSum (fun N => LSeries.term (fun n => d3 n * (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s N)
      ((3 : ℂ) ^ (-s) * NumberField.dedekindZeta K s) := by
    rw [← hinj.hasSum_iff]
    · have hfun : ((fun N => LSeries.term (fun n => d3 n * (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s N) ∘
          fun M : ℕ => 3 * M) = fun M => (3 : ℂ) ^ (-s) *
            LSeries.term (fun n => (Nat.card {I : Ideal (𝓞 K) // absNorm I = n} : ℂ)) s M :=
        funext fun M => term_three_mul s M
      rw [hfun]
      exact (hasSum_term hs).mul_left _
    · intro x hx
      have h3 : ¬ 3 ∣ x := fun ⟨k, hk⟩ => hx ⟨k, hk.symm⟩
      have hd : d3 x = 0 := by
        unfold d3
        rw [if_neg h3]
      rcases eq_or_ne x 0 with rfl | hx0
      · exact LSeries.term_zero _ _
      · rw [LSeries.term_of_ne_zero hx0, hd, zero_mul, zero_div]
  rw [← h2.unique h3]
  exact hsum.hasSum

/-- **The edge's norms divisible by 3 sum to `3^{−2s} ζ(2s)`**: `3 ∣ m²` exactly when `3 ∣ m`. -/
theorem hasSum_edge_d3 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : ℕ => d3 (eisNorm (a + 1) 0) * ((eisNorm (a + 1) 0 : ℕ) : ℂ) ^ (-s))
      ((3 : ℂ) ^ (-s) * (3 : ℂ) ^ (-s) * riemannZeta (2 * s)) := by
  have h := (summable_edge hs).hasSum
  rw [tsum_edge hs] at h
  have hinj : Function.Injective fun k : ℕ => 3 * k + 2 := fun a b h => by simp only at h; omega
  rw [← hinj.hasSum_iff]
  · have hfun : ((fun a : ℕ => d3 (eisNorm (a + 1) 0) * ((eisNorm (a + 1) 0 : ℕ) : ℂ) ^ (-s)) ∘ fun k : ℕ => 3 * k + 2) =
        fun k => (3 : ℂ) ^ (-s) * (3 : ℂ) ^ (-s) * ((eisNorm (k + 1) 0 : ℕ) : ℂ) ^ (-s) := by
      funext k
      simp only [Function.comp_apply]
      have e : eisNorm (3 * k + 2 + 1) 0 = 3 * (3 * eisNorm (k + 1) 0) := by
        unfold eisNorm
        ring
      have hd : d3 (3 * (3 * eisNorm (k + 1) 0)) = 1 := by
        unfold d3
        rw [if_pos (dvd_mul_right 3 _)]
      rw [e, hd, one_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow, Nat.cast_ofNat]
      ring
    rw [hfun]
    exact h.mul_left _
  · intro a ha
    have h3 : ¬ 3 ∣ eisNorm (a + 1) 0 := by
      intro h
      have e : eisNorm (a + 1) 0 = (a + 1) ^ 2 := by
        unfold eisNorm
        ring
      rw [e] at h
      have := Nat.prime_three.dvd_of_dvd_pow h
      exact ha ⟨(a + 1) / 3 - 1, show 3 * ((a + 1) / 3 - 1) + 2 = a by omega⟩
    show d3 _ * _ = 0
    unfold d3
    rw [if_neg h3, zero_mul]

/-- **The cone's norms divisible by 3** sum to `3^{−s} ζ L(χ₋₃) − 3^{−2s} ζ(2s)`. -/
theorem tsum_cone_d3 (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] {s : ℂ} (hs : 1 < s.re) :
    ∑' p : ℕ × ℕ, d3 (eisNorm (p.1 + 1) (p.2 + 1)) * ((eisNorm (p.1 + 1) (p.2 + 1) : ℕ) : ℂ) ^ (-s) =
      (3 : ℂ) ^ (-s) * Leta0 s - (3 : ℂ) ^ (-s) * (3 : ℂ) ^ (-s) * riemannZeta (2 * s) := by
  have hsec := hasSum_sec_d3 (K := K) hs
  have hsplit : ∑' p : ℕ × ℕ, d3 (eisNorm (p.1 + 1) p.2) * ((eisNorm (p.1 + 1) p.2 : ℕ) : ℂ) ^ (-s) =
      ∑' a : ℕ, d3 (eisNorm (a + 1) 0) * ((eisNorm (a + 1) 0 : ℕ) : ℂ) ^ (-s) +
        ∑' p : ℕ × ℕ, d3 (eisNorm (p.1 + 1) (p.2 + 1)) * ((eisNorm (p.1 + 1) (p.2 + 1) : ℕ) : ℂ) ^ (-s) :=
    tsum_split _ hsec.summable
  rw [hsec.tsum_eq, (hasSum_edge_d3 hs).tsum_eq, dedekindZeta_eq_leta0 (K := K) hs] at hsplit
  linear_combination -hsplit

/-- **The flux closed form**: with one unit of `ℤ/3` flux the SU(3) lattice sum is
`½[(3^{1−s} − 1) ζ(s) L(s, χ₋₃) + (1 − 3^{1−2s}) ζ(2s)]` for `Re s > 1`. -/
theorem twisted_eq (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {3} ℚ K] {s : ℂ} (hs : 1 < s.re) :
    ∑' p : ℕ × ℕ, fluxWeight (eisNorm (p.1 + 1) (p.2 + 1)) * ((eisNorm (p.1 + 1) (p.2 + 1) : ℕ) : ℂ) ^ (-s) =
      ((3 : ℂ) ^ (1 - s) - 1) * Leta0 s / 2 + (1 - (3 : ℂ) ^ (1 - 2 * s)) * riemannZeta (2 * s) / 2 := by
  have hc : Summable fun p : ℕ × ℕ => ((eisNorm (p.1 + 1) (p.2 + 1) : ℕ) : ℂ) ^ (-s) :=
    (summable_sec hs).comp_injective (i := fun p : ℕ × ℕ => (p.1, p.2 + 1)) shift_inj
  have hd : Summable fun p : ℕ × ℕ =>
      d3 (eisNorm (p.1 + 1) (p.2 + 1)) * ((eisNorm (p.1 + 1) (p.2 + 1) : ℕ) : ℂ) ^ (-s) :=
    (hasSum_sec_d3 (K := K) hs).summable.comp_injective (i := fun p : ℕ × ℕ => (p.1, p.2 + 1)) shift_inj
  have e : ∀ p : ℕ × ℕ, fluxWeight (eisNorm (p.1 + 1) (p.2 + 1)) * ((eisNorm (p.1 + 1) (p.2 + 1) : ℕ) : ℂ) ^ (-s) =
      3 / 2 * (d3 (eisNorm (p.1 + 1) (p.2 + 1)) * ((eisNorm (p.1 + 1) (p.2 + 1) : ℕ) : ℂ) ^ (-s)) -
        1 / 2 * ((eisNorm (p.1 + 1) (p.2 + 1) : ℕ) : ℂ) ^ (-s) := fun p => by
    rw [fluxWeight_eq]
    ring
  have hE : ∑' p : ℕ × ℕ, ((eisNorm (p.1 + 1) (p.2 + 1) : ℕ) : ℂ) ^ (-s) = Leta0 s - riemannZeta (2 * s) :=
    eisSum_eq K hs
  rw [tsum_congr e, (hd.mul_left _).tsum_sub (hc.mul_left _), tsum_mul_left, tsum_mul_left, tsum_cone_d3 K hs, hE]
  have h1 : (3 : ℂ) ^ (1 - s) = 3 * (3 : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one]
  have h2 : (3 : ℂ) ^ (1 - 2 * s) = 3 * ((3 : ℂ) ^ (-s) * (3 : ℂ) ^ (-s)) := by
    rw [show 1 - 2 * s = 1 + (-s + -s) by ring, Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ (by norm_num),
      Complex.cpow_one]
  rw [h1, h2]
  ring

/-- **The SU(3) torus with one unit of `ℤ/3` flux**: its area transform is
`Γ(s) 3^s · ½[(3^{1−s} − 1) ζ(s) L(s, χ₋₃) + (1 − 3^{1−2s}) ζ(2s)]` for `Re s > 1`. -/
theorem mellin_su3TorusTwisted_eq {s : ℂ} (hs : 1 < s.re) :
    mellin (fun t => (Real.exp (-t) : ℂ) * su3TorusTwisted t) s =
      Complex.Gamma s * 3 ^ s *
        (((3 : ℂ) ^ (1 - s) - 1) * Leta0 s / 2 + (1 - (3 : ℂ) ^ (1 - 2 * s)) * riemannZeta (2 * s) / 2) := by
  rw [mellin_su3TorusTwisted hs, @twisted_eq (CyclotomicField 3 ℚ) _ _ isCyclotomicExtension_three _ hs]

end Flux

end RH.EisensteinCount
