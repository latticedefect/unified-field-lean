import Vendor.Whole.Jan01.EichlerTrace.Defs
import Vendor.Whole.Dec14.CdBalance.CdClassOne
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsOrder_conjByFiniteIdele
import Vendor.FLT.P2M.Sol.S_QuaternionAlgebra_IsOrder_heckeKernel_primeHeckeSet_mk_mk_eq_natCard
import Theorems.Thm_HeckeMatch_mem_finiteIdeleStabilizer_iff_of_isOrder

/-!
# Part A: the diagonal of the Brandt matrix counts the elements of norm `ℓ` of the left order

For an order `Λ` of a definite `B = ℍ[ℚ, a, b]`, a prime `ℓ` and a class `[x]`: the Hecke cosets `hΛ̂^×`, `h ∈ primeHeckeSet Λ ℓ`,
with `[xh] = [x]` are in bijection with `{δ ∈ O_x : nrd δ = ℓ} / O_x^×`, `O_x = B ∩ xΛ̂x⁻¹`:
`[xh] = [x]` means `xh = δxu` (`δ ∈ B^×`, `u ∈ Λ̂^×`), i.e. `h ∈ x⁻¹δx Λ̂^×`; the four conditions of `primeHeckeSet` on
`x⁻¹δx` read `δ ∈ O_x`, `ℓδ⁻¹ ∈ O_x`, `δ⁻¹ ∉ O_x`, `ℓ⁻¹δ ∉ O_x`, which for `nrd` positive definite and integral on `O_x`
is `nrd δ = ℓ`; and `x⁻¹δxΛ̂^× = x⁻¹δ'xΛ̂^×` iff `δ⁻¹δ' ∈ O_x^×`.

Uses (by name): FLT's `QuaternionAlgebra.IsOrder.conjByFiniteIdele` (`O_x` is an order),
`QuaternionAlgebra.IsOrder.exists_intCast_eq_nrd_and_exists_intCast_eq_trd` (integral `nrd`, `trd` on an order),
`mem_primeHeckeSet_iff`, `ClassSet.mk_diagonal_mul`, `DoubleCoset.eq`, `DoubleCoset.out_eq'`;
`HeckeMatch.mem_finiteIdeleStabilizer_iff_of_isOrder` (`Λ̂^×` is the stabiliser); the FLT solution's
`DEP0.mul_mem_finiteAdeleBox` (`Λ̂` is a ring) and `q7_mem_conj_iff` (membership in `O_x`);
`RH.CdBalance.nrd_pos_of_ne_zero`, `nrd_mul`, `nrd_smul_rat`, `mul_star_eq_nrd`, `nrd_eq_def`.
New: the bijection `{δ ∈ O_x : nrd δ = ℓ} ≃ (Hecke cosets) × O_x^×` (no finiteness needed), the identification of
the four conditions with `nrd δ = ℓ` (`nrd δ ∣ ℓ²`, the cases `1`, `ℓ²` excluded), and the finiteness of `O^×`
(coordinates in `N⁻¹ℤ` and bounded by the definite norm).
-/

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld

namespace RH.EichlerTrace

variable {a b : ℚ}

namespace PartA

local notation "𝔸H" => ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ

/-! ## Quaternion algebra: inverses, conjugates, integrality -/

theorem star_mul_nrd (x : ℍ[ℚ, a, b]) : star x * x = algebraMap ℚ ℍ[ℚ, a, b] (nrd x) := by
  rw [RH.CdBalance.algebraMap_eq_mk]
  ext <;> simp [RH.CdBalance.nrd_eq_def] <;> ring

theorem star_smul_rat (c : ℚ) (x : ℍ[ℚ, a, b]) : star (c • x) = c • star x := by
  ext <;> simp

/-- The unit `γ` with inverse `nrd(γ)⁻¹ γ̄`. -/
noncomputable def mkUnit (γ : ℍ[ℚ, a, b]) (h : nrd γ ≠ 0) : (ℍ[ℚ, a, b])ˣ where
  val := γ
  inv := (nrd γ)⁻¹ • star γ
  val_inv := by
    rw [mul_smul_comm, RH.CdBalance.mul_star_eq_nrd, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ h, map_one]
  inv_val := by
    rw [smul_mul_assoc, star_mul_nrd, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ h, map_one]

theorem val_inv_eq (d : (ℍ[ℚ, a, b])ˣ) :
    nrd (d : ℍ[ℚ, a, b]) ≠ 0 ∧
      ((d⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) = (nrd (d : ℍ[ℚ, a, b]))⁻¹ • star (d : ℍ[ℚ, a, b]) := by
  have h1 : nrd (d : ℍ[ℚ, a, b]) * nrd ((d⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) = 1 := by
    rw [← RH.CdBalance.nrd_mul, Units.mul_inv, nrd_one]
  have h0 : nrd (d : ℍ[ℚ, a, b]) ≠ 0 := left_ne_zero_of_mul_eq_one h1
  refine ⟨h0, Units.inv_eq_of_mul_eq_one_right ?_⟩
  rw [mul_smul_comm, RH.CdBalance.mul_star_eq_nrd, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ h0, map_one]

theorem star_mem_of_isOrder {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O) {γ : ℍ[ℚ, a, b]} (hγ : γ ∈ O) :
    star γ ∈ O := by
  obtain ⟨-, ⟨t, ht⟩⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd hγ
  have h2 : (((t : ℚ) : ℚ) : ℍ[ℚ, a, b]) = t • (1 : ℍ[ℚ, a, b]) := by ext <;> simp
  have h1 : star γ = t • (1 : ℍ[ℚ, a, b]) - γ := by
    have := add_star_eq_coe_trd γ
    rw [← ht, h2] at this
    rw [← this]; abel
  rw [h1]
  exact O.sub_mem (O.smul_mem t hO.one_mem) hγ

theorem nrd_nonneg' (ha : a < 0) (hb : b < 0) (x : ℍ[ℚ, a, b]) : 0 ≤ nrd x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (RH.CdBalance.nrd_pos_of_ne_zero ha hb hx).le

theorem nrd_eq_one_of_isUnitOf (ha : a < 0) (hb : b < 0) {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O)
    {u : ℍ[ℚ, a, b]} (hu : IsUnitOf O u) : nrd u = 1 := by
  obtain ⟨huO, v, hvO, huv, -⟩ := hu
  obtain ⟨⟨m, hm⟩, -⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd huO
  obtain ⟨⟨k, hk⟩, -⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd hvO
  have hmul : nrd u * nrd v = 1 := by rw [← RH.CdBalance.nrd_mul, huv, nrd_one]
  have hm0 : 0 ≤ m := by
    have := nrd_nonneg' ha hb u
    rw [← hm] at this
    exact_mod_cast this
  have hmk : m * k = 1 := by
    rw [← hm, ← hk] at hmul
    exact_mod_cast hmul
  rw [← hm, Int.eq_one_of_mul_eq_one_right hm0 hmk]
  simp

theorem not_intCast_eq_inv {ℓ : ℕ} (hℓ : ℓ.Prime) (m : ℤ) : (m : ℚ) ≠ (ℓ : ℚ)⁻¹ := by
  intro h
  have h2 : (2 : ℚ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hpos : (0 : ℚ) < (ℓ : ℚ)⁻¹ := by positivity
  have hlt : (ℓ : ℚ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  rw [← h] at hpos hlt
  have h3 : (0 : ℤ) < m := by exact_mod_cast hpos
  have h4 : m < 1 := by exact_mod_cast hlt
  omega

/-- **The four conditions of the prime Hecke set, globally: `nrd δ = ℓ`.** For a unit `δ` of a definite `B` and an
order `O`: `δ ∈ O`, `ℓδ⁻¹ ∈ O`, `δ⁻¹ ∉ O`, `ℓ⁻¹δ ∉ O` iff `δ ∈ O` and `nrd δ = ℓ`. -/
theorem hecke_conditions_iff (ha : a < 0) (hb : b < 0) {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (d : (ℍ[ℚ, a, b])ˣ) :
    ((d : ℍ[ℚ, a, b]) ∈ O ∧ (ℓ : ℚ) • ((d⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) ∈ O ∧
      ((d⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) ∉ O ∧ (ℓ : ℚ)⁻¹ • (d : ℍ[ℚ, a, b]) ∉ O) ↔
    ((d : ℍ[ℚ, a, b]) ∈ O ∧ nrd (d : ℍ[ℚ, a, b]) = ℓ) := by
  obtain ⟨hn0, hinv⟩ := val_inv_eq d
  rw [hinv]
  generalize (d : ℍ[ℚ, a, b]) = δ at hn0 ⊢
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  constructor
  · rintro ⟨hd, h2, h3, h4⟩
    refine ⟨hd, ?_⟩
    obtain ⟨⟨k, hk⟩, -⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd hd
    obtain ⟨⟨j, hj⟩, -⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd h2
    have hδ0 : δ ≠ 0 := fun h0 => hn0 (by rw [h0, nrd_zero])
    have hnpos : 0 < nrd δ := RH.CdBalance.nrd_pos_of_ne_zero ha hb hδ0
    have hj' : (j : ℚ) = (ℓ : ℚ) ^ 2 / nrd δ := by
      rw [hj, RH.CdBalance.nrd_smul_rat, RH.CdBalance.nrd_smul_rat, nrd_star]
      field_simp
    have hkpos : 0 < k := by
      have : (0 : ℚ) < k := by rw [hk]; exact hnpos
      exact_mod_cast this
    have hkj : (k : ℚ) * j = (ℓ : ℚ) ^ 2 := by
      rw [hk, hj']
      field_simp
    have hkj' : k * j = (ℓ : ℤ) ^ 2 := by exact_mod_cast hkj
    have hdvd : k.toNat ∣ ℓ ^ 2 := by
      have : (k.toNat : ℤ) ∣ ((ℓ ^ 2 : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hkpos.le]
        push_cast
        exact ⟨j, hkj'.symm⟩
      exact_mod_cast this
    obtain ⟨i, hi, hki⟩ := (Nat.dvd_prime_pow hℓ).mp hdvd
    have hk' : k = ((ℓ ^ i : ℕ) : ℤ) := by rw [← hki, Int.toNat_of_nonneg hkpos.le]
    have hnk : nrd δ = (ℓ : ℚ) ^ i := by rw [← hk, hk']; push_cast; ring
    interval_cases i
    · exfalso
      apply h3
      rw [hnk, pow_zero, inv_one, one_smul]
      exact star_mem_of_isOrder hO hd
    · simpa using hnk
    · exfalso
      apply h4
      have : (ℓ : ℚ)⁻¹ • δ = star ((ℓ : ℚ) • ((nrd δ)⁻¹ • star δ)) := by
        rw [smul_smul, star_smul_rat, star_star, hnk]
        congr 1
        field_simp
      rw [this]
      exact star_mem_of_isOrder hO h2
  · rintro ⟨hd, hnl⟩
    refine ⟨hd, ?_, ?_, ?_⟩
    · rw [hnl, smul_smul, mul_inv_cancel₀ hℓ0, one_smul]
      exact star_mem_of_isOrder hO hd
    · intro h
      obtain ⟨⟨m, hm⟩, -⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd h
      apply not_intCast_eq_inv hℓ m
      rw [hm, RH.CdBalance.nrd_smul_rat, nrd_star, hnl]
      field_simp
    · intro h
      obtain ⟨⟨m, hm⟩, -⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd h
      apply not_intCast_eq_inv hℓ m
      rw [hm, RH.CdBalance.nrd_smul_rat, hnl]
      field_simp

/-! ## Finiteness of the units of a definite order -/

theorem exists_den_of_fg {O : Submodule ℤ ℍ[ℚ, a, b]} (hfg : O.FG) :
    ∃ N : ℕ, 0 < N ∧ ∀ γ ∈ O, (∃ z : ℤ, (N : ℚ) * γ.re = z) ∧ (∃ z : ℤ, (N : ℚ) * γ.imI = z) ∧
      (∃ z : ℤ, (N : ℚ) * γ.imJ = z) ∧ (∃ z : ℤ, (N : ℚ) * γ.imK = z) := by
  classical
  obtain ⟨s, hs⟩ := hfg
  set N : ℕ := ∏ g ∈ s, (g.re.den * g.imI.den * g.imJ.den * g.imK.den) with hN
  refine ⟨N, Finset.prod_pos fun g _ => by positivity, ?_⟩
  have key : ∀ q : ℚ, q.den ∣ N → ∃ z : ℤ, (N : ℚ) * q = z := by
    rintro q ⟨k, hk⟩
    refine ⟨k * q.num, ?_⟩
    rw [hk]
    push_cast
    rw [mul_comm (q.den : ℚ) k, mul_assoc, Rat.den_mul_eq_num]
  have hdv : ∀ g ∈ s, g.re.den ∣ N ∧ g.imI.den ∣ N ∧ g.imJ.den ∣ N ∧ g.imK.den ∣ N := by
    intro g hg
    have h := Finset.dvd_prod_of_mem (fun g : ℍ[ℚ, a, b] => g.re.den * g.imI.den * g.imJ.den * g.imK.den) hg
    refine ⟨dvd_trans ?_ h, dvd_trans ?_ h, dvd_trans ?_ h, dvd_trans ?_ h⟩
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · exact dvd_mul_left _ _
  intro γ hγ
  rw [← hs] at hγ
  induction hγ using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨h0, h1, h2, h3⟩ := hdv g hg
    exact ⟨key _ h0, key _ h1, key _ h2, key _ h3⟩
  | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨x0, hx0⟩, ⟨x1, hx1⟩, ⟨x2, hx2⟩, ⟨x3, hx3⟩⟩ := hx
    obtain ⟨⟨y0, hy0⟩, ⟨y1, hy1⟩, ⟨y2, hy2⟩, ⟨y3, hy3⟩⟩ := hy
    refine ⟨⟨x0 + y0, ?_⟩, ⟨x1 + y1, ?_⟩, ⟨x2 + y2, ?_⟩, ⟨x3 + y3, ?_⟩⟩ <;>
      simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add, QuaternionAlgebra.imJ_add,
        QuaternionAlgebra.imK_add, mul_add] <;> push_cast <;> linarith
  | smul n x _ hx =>
    obtain ⟨⟨x0, hx0⟩, ⟨x1, hx1⟩, ⟨x2, hx2⟩, ⟨x3, hx3⟩⟩ := hx
    rw [← Int.cast_smul_eq_zsmul ℚ n x]
    refine ⟨⟨n * x0, ?_⟩, ⟨n * x1, ?_⟩, ⟨n * x2, ?_⟩, ⟨n * x3, ?_⟩⟩ <;>
      simp only [QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul,
        QuaternionAlgebra.imK_smul, smul_eq_mul] <;> push_cast
    · rw [← hx0]; ring
    · rw [← hx1]; ring
    · rw [← hx2]; ring
    · rw [← hx3]; ring

theorem finite_coord (N : ℕ) (hN : 0 < N) (c : ℚ) (hc : 0 < c) (C : ℚ) :
    {q : ℚ | (∃ z : ℤ, (N : ℚ) * q = z) ∧ c * q ^ 2 ≤ C}.Finite := by
  set M : ℤ := ⌈(N : ℚ) ^ 2 * C / c⌉
  refine ((Set.finite_Icc (-M) M).image (fun z : ℤ => (z : ℚ) / N)).subset ?_
  rintro q ⟨⟨z, hz⟩, hq⟩
  have hN' : (0 : ℚ) < N := by exact_mod_cast hN
  refine ⟨z, ?_, ?_⟩
  · have hzq : (z : ℚ) ^ 2 ≤ (N : ℚ) ^ 2 * C / c := by
      rw [← hz, le_div_iff₀ hc]
      have : (N : ℚ) ^ 2 * (c * q ^ 2) ≤ (N : ℚ) ^ 2 * C := mul_le_mul_of_nonneg_left hq (by positivity)
      nlinarith
    have habs : ((z.natAbs : ℤ) : ℚ) ≤ (z : ℚ) ^ 2 := by exact_mod_cast Int.natAbs_le_self_sq z
    have hM : ((z.natAbs : ℤ) : ℚ) ≤ (M : ℚ) := (habs.trans hzq).trans (Int.le_ceil _)
    have hM' : (z.natAbs : ℤ) ≤ M := by exact_mod_cast hM
    rw [Set.mem_Icc]
    constructor <;> omega
  · show (z : ℚ) / N = q
    rw [← hz]
    field_simp

theorem finite_nrd_le (ha : a < 0) (hb : b < 0) {O : Submodule ℤ ℍ[ℚ, a, b]} (hfg : O.FG) (C : ℚ) :
    {γ : ℍ[ℚ, a, b] | γ ∈ O ∧ nrd γ ≤ C}.Finite := by
  obtain ⟨N, hN, hden⟩ := exists_den_of_fg hfg
  let f : ℍ[ℚ, a, b] → ℚ × ℚ × ℚ × ℚ := fun γ => (γ.re, γ.imI, γ.imJ, γ.imK)
  have hf : Function.Injective f := by
    intro x y h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨h0, h1, h2, h3⟩ := h
    ext <;> assumption
  refine Set.Finite.of_finite_image ?_ hf.injOn
  refine ((finite_coord N hN 1 one_pos C).prod ((finite_coord N hN (-a) (by linarith) C).prod
    ((finite_coord N hN (-b) (by linarith) C).prod
      (finite_coord N hN (a * b) (mul_pos_of_neg_of_neg ha hb) C)))).subset ?_
  rintro _ ⟨γ, ⟨hγO, hγC⟩, rfl⟩
  obtain ⟨h0, h1, h2, h3⟩ := hden γ hγO
  rw [RH.CdBalance.nrd_eq_def] at hγC
  have t0 := sq_nonneg γ.re
  have t1 := mul_nonneg (neg_nonneg.mpr ha.le) (sq_nonneg γ.imI)
  have t2 := mul_nonneg (neg_nonneg.mpr hb.le) (sq_nonneg γ.imJ)
  have t3 := mul_nonneg (mul_pos_of_neg_of_neg ha hb).le (sq_nonneg γ.imK)
  simp only [Set.mem_prod, Set.mem_ofPred_eq, f]
  refine ⟨⟨h0, by nlinarith⟩, ⟨h1, by nlinarith⟩, ⟨h2, by nlinarith⟩, ⟨h3, by nlinarith⟩⟩

theorem finite_units (ha : a < 0) (hb : b < 0) {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O) :
    Finite {u : ℍ[ℚ, a, b] // IsUnitOf O u} := by
  have hsub : {u : ℍ[ℚ, a, b] | IsUnitOf O u} ⊆ {γ | γ ∈ O ∧ nrd γ ≤ 1} :=
    fun u hu => ⟨hu.1, (nrd_eq_one_of_isUnitOf ha hb hO hu).le⟩
  exact ((finite_nrd_le ha hb hO.fg 1).subset hsub).to_subtype

theorem unitCount_pos' (ha : a < 0) (hb : b < 0) {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O) :
    0 < Nat.card {u : ℍ[ℚ, a, b] // IsUnitOf O u} := by
  have := finite_units ha hb hO
  have : Nonempty {u : ℍ[ℚ, a, b] // IsUnitOf O u} :=
    ⟨⟨1, hO.one_mem, 1, hO.one_mem, one_mul 1, one_mul 1⟩⟩
  exact Nat.card_pos

/-! ## The adelic side: conjugates of global units -/

/-- `x⁻¹ δ x` for a global unit `δ`. -/
noncomputable def cj (x : (𝔸H)ˣ) (d : (ℍ[ℚ, a, b])ˣ) : (𝔸H)ˣ :=
  x⁻¹ * Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] d * x

theorem val_cj (x : (𝔸H)ˣ) (d : (ℍ[ℚ, a, b])ˣ) :
    ((cj x d : (𝔸H)ˣ) : 𝔸H) =
      ((x⁻¹ : (𝔸H)ˣ) : 𝔸H) * ((d : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ)) * (x : 𝔸H) := by
  simp only [cj, Units.val_mul, Submodule.val_finiteIdeleDiagonal_apply]

theorem cj_inv (x : (𝔸H)ˣ) (d : (ℍ[ℚ, a, b])ˣ) : (cj x d)⁻¹ = cj x d⁻¹ := by
  simp only [cj, map_inv]
  group

theorem cj_inv_mul (x : (𝔸H)ˣ) (d d' : (ℍ[ℚ, a, b])ˣ) : (cj x d)⁻¹ * cj x d' = cj x (d⁻¹ * d') := by
  simp only [cj, map_mul, map_inv]
  group

theorem smul_conj (x : (𝔸H)ˣ) (q : ℚ) (z : ℍ[ℚ, a, b]) :
    q • (((x⁻¹ : (𝔸H)ˣ) : 𝔸H) * (z ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ)) * (x : 𝔸H)) =
      ((x⁻¹ : (𝔸H)ˣ) : 𝔸H) * ((q • z) ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ)) * (x : 𝔸H) := by
  rw [← TensorProduct.smul_tmul', mul_smul_comm, smul_mul_assoc]

theorem mem_conj_iff (Λ : Submodule ℤ ℍ[ℚ, a, b]) (x : (𝔸H)ˣ) (z : ℍ[ℚ, a, b]) :
    z ∈ Submodule.conjByFiniteIdele Λ x ↔
      ((x⁻¹ : (𝔸H)ˣ) : 𝔸H) * (z ⊗ₜ[ℚ] (1 : FiniteAdeleRing (𝓞 ℚ) ℚ)) * (x : 𝔸H) ∈
        Submodule.finiteAdeleBox Λ := by
  rw [P2MW.S_QuaternionAlgebra_IsOrder_conjByFiniteIdele.q7_mem_conj_iff]
  constructor
  · rintro ⟨u, hu, h⟩
    rw [← h]
    simpa [mul_assoc] using hu
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

theorem cj_mem_primeHeckeSet_iff (ha : a < 0) (hb : b < 0) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (x : (𝔸H)ˣ) (d : (ℍ[ℚ, a, b])ˣ) :
    cj x d ∈ primeHeckeSet Λ ℓ ↔
      (d : ℍ[ℚ, a, b]) ∈ Submodule.conjByFiniteIdele Λ x ∧ nrd (d : ℍ[ℚ, a, b]) = ℓ := by
  rw [← hecke_conditions_iff ha hb (QuaternionAlgebra.IsOrder.conjByFiniteIdele Λ hΛ x) hℓ d,
    mem_primeHeckeSet_iff, cj_inv]
  simp only [val_cj, smul_conj, mem_conj_iff]

theorem primeHeckeSet_mul_right {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsOrder Λ) (ℓ : ℕ) {h u : (𝔸H)ˣ}
    (hh : h ∈ primeHeckeSet Λ ℓ) (hu : u ∈ Submodule.finiteIdeleStabilizer Λ) : h * u ∈ primeHeckeSet Λ ℓ := by
  obtain ⟨hu1, hu2⟩ := (HeckeMatch.mem_finiteIdeleStabilizer_iff_of_isOrder Λ hΛ u).mp hu
  obtain ⟨h1, h2, h3, h4⟩ := hh
  have hm : ∀ {s t : 𝔸H}, s ∈ Submodule.finiteAdeleBox Λ → t ∈ Submodule.finiteAdeleBox Λ →
      s * t ∈ Submodule.finiteAdeleBox Λ := fun hs ht =>
    P2MW.S_QuaternionAlgebra_IsOrder_heckeKernel_primeHeckeSet_mk_mk_eq_natCard.DEP0.mul_mem_finiteAdeleBox hΛ hs ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Units.val_mul]; exact hm h1 hu1
  · rw [mul_inv_rev, Units.val_mul, ← mul_smul_comm]; exact hm hu2 h2
  · intro h5
    apply h3
    rw [mul_inv_rev, Units.val_mul] at h5
    have := hm hu1 h5
    rwa [Units.mul_inv_cancel_left] at this
  · intro h5
    apply h4
    rw [Units.val_mul] at h5
    have := hm h5 hu2
    rwa [smul_mul_assoc, Units.mul_inv_cancel_right] at this

theorem cj_coset_eq_iff (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ) (x : (𝔸H)ˣ) (d d' : (ℍ[ℚ, a, b])ˣ) :
    ((cj x d : (𝔸H)ˣ) : (𝔸H)ˣ ⧸ Submodule.finiteIdeleStabilizer Λ) = ((cj x d' : (𝔸H)ˣ) : (𝔸H)ˣ ⧸ _) ↔
      IsUnitOf (Submodule.conjByFiniteIdele Λ x) ((d⁻¹ * d' : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) := by
  rw [QuotientGroup.eq, cj_inv_mul, HeckeMatch.mem_finiteIdeleStabilizer_iff_of_isOrder Λ hΛ, cj_inv, val_cj,
    val_cj, ← mem_conj_iff, ← mem_conj_iff]
  generalize d⁻¹ * d' = w
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, _, h2, Units.mul_inv w, Units.inv_mul w⟩
  · rintro ⟨h1, v, hv, hwv, -⟩
    refine ⟨h1, ?_⟩
    rwa [Units.inv_eq_of_mul_eq_one_right hwv]

end PartA

open PartA in
/-- **Part A.** The diagonal entry of the FLT Brandt kernel at `ℓ` is `#{γ ∈ O_x : nrd γ = ℓ} / |O_x^×|`. -/
theorem heckeKernel_diag (ha : a < 0) (hb : b < 0) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (i : ClassSet (Submodule.finiteIdeleStabilizer Λ)) :
    ((heckeKernel (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ ℓ) i i : ℤ) : ℚ) =
      (normCount Λ i.out ℓ : ℚ) / unitCount (Submodule.conjByFiniteIdele Λ i.out) := by
  classical
  unfold heckeKernel normCount unitCount
  obtain ⟨x, hx⟩ : ∃ x, i.out = x := ⟨_, rfl⟩
  have hmk : ClassSet.mk (Submodule.finiteIdeleStabilizer Λ) x = i := hx ▸ DoubleCoset.out_eq' _ _ i
  rw [hx]
  let U := Submodule.finiteIdeleStabilizer Λ
  let O := Submodule.conjByFiniteIdele Λ x
  have hOo : IsOrder O := QuaternionAlgebra.IsOrder.conjByFiniteIdele Λ hΛ x
  have hℓ0 : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  let X := {γ : ℍ[ℚ, a, b] // γ ∈ O ∧ nrd γ = (ℓ : ℚ)}
  let H := HeckeIncidence U (primeHeckeSet Λ ℓ) x i
  let W := {u : ℍ[ℚ, a, b] // IsUnitOf O u}
  have hne : ∀ γ : X, nrd γ.1 ≠ 0 := fun γ => by rw [γ.2.2]; exact hℓ0
  let uo : X → (ℍ[ℚ, a, b])ˣ := fun γ => mkUnit γ.1 (hne γ)
  have hmkx : ∀ d : (ℍ[ℚ, a, b])ˣ, ClassSet.mk U (x * cj x d) = i := fun d => by
    rw [cj, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, ClassSet.mk_diagonal_mul, hmk]
  let Φ : X → H := fun γ => ⟨((cj x (uo γ) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ U), cj x (uo γ),
      (cj_mem_primeHeckeSet_iff ha hb Λ hΛ hℓ x (uo γ)).mpr γ.2, rfl, hmkx _⟩
  have hΦ : ∀ γ γ' : X, Φ γ = Φ γ' ↔ IsUnitOf O (((uo γ)⁻¹ * uo γ' : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) :=
    fun γ γ' => by
      rw [← cj_coset_eq_iff Λ hΛ x]
      exact Subtype.ext_iff
  have hsurj : Function.Surjective Φ := by
    rintro ⟨c, h, hhS, hc, hy⟩
    rw [← hmk] at hy
    obtain ⟨g, hg, u, hu, hxe⟩ := (DoubleCoset.eq _ _ _ _).mp hy
    obtain ⟨δ₀, rfl⟩ := MonoidHom.mem_range.mp hg
    have key : cj x δ₀⁻¹ = h * u := by
      calc cj x δ₀⁻¹ = x⁻¹ * (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] δ₀)⁻¹ * x := by rw [cj, map_inv]
        _ = x⁻¹ * (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] δ₀)⁻¹ *
            (Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] δ₀ * (x * h) * u) := by rw [← hxe]
        _ = h * u := by group
    have hS' : cj x δ₀⁻¹ ∈ primeHeckeSet Λ ℓ := key ▸ primeHeckeSet_mul_right hΛ ℓ hhS hu
    have hmem := (cj_mem_primeHeckeSet_iff ha hb Λ hΛ hℓ x δ₀⁻¹).mp hS'
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    have hu' : uo ⟨_, hmem⟩ = δ₀⁻¹ := Units.ext rfl
    show ((cj x (uo ⟨_, hmem⟩) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ U) = c
    rw [hu', ← hc, key, QuotientGroup.eq]
    simpa [mul_assoc] using hu
  let sec : H → X := Function.surjInv hsurj
  have hsec : ∀ c, Φ (sec c) = c := Function.surjInv_eq hsurj
  have hnrdW : ∀ w : W, nrd w.1 = 1 := fun w => nrd_eq_one_of_isUnitOf ha hb hOo w.2
  let ψ : H × W → X := fun p => ⟨(sec p.1).1 * p.2.1, hOo.mul_mem (sec p.1).2.1 p.2.2.1, by
    rw [RH.CdBalance.nrd_mul, (sec p.1).2.2, hnrdW, mul_one]⟩
  have hψ : ∀ p : H × W, (((uo (sec p.1))⁻¹ * uo (ψ p) : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) = p.2.1 := by
    intro p
    rw [Units.val_mul]
    show (((uo (sec p.1))⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * ((uo (sec p.1) : ℍ[ℚ, a, b]) * p.2.1) = p.2.1
    rw [← mul_assoc, Units.inv_mul, one_mul]
  have hΦψ : ∀ p : H × W, Φ (ψ p) = p.1 := by
    intro p
    have h1 := (hΦ (sec p.1) (ψ p)).mpr (by rw [hψ]; exact p.2.2)
    rw [← h1, hsec]
  let e : X ≃ H × W :=
    { toFun := fun γ => (Φ γ, ⟨_, (hΦ (sec (Φ γ)) γ).mp (hsec (Φ γ))⟩)
      invFun := ψ
      left_inv := fun γ => by
        apply Subtype.ext
        show (sec (Φ γ)).1 * ((((uo (sec (Φ γ)))⁻¹ * uo γ : (ℍ[ℚ, a, b])ˣ)) : ℍ[ℚ, a, b]) = γ.1
        rw [Units.val_mul, ← mul_assoc]
        show ((uo (sec (Φ γ)) : ℍ[ℚ, a, b]) * (((uo (sec (Φ γ)))⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b])) *
          (uo γ : ℍ[ℚ, a, b]) = γ.1
        rw [Units.mul_inv, one_mul]
        rfl
      right_inv := fun p => by
        refine Prod.ext (hΦψ p) (Subtype.ext ?_)
        show (((uo (sec (Φ (ψ p))))⁻¹ * uo (ψ p) : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) = p.2.1
        rw [hΦψ p]
        exact hψ p }
  have hcard : Nat.card X = Nat.card H * Nat.card W := by rw [Nat.card_congr e, Nat.card_prod]
  have hW : 0 < Nat.card W := unitCount_pos' ha hb hOo
  show ((Nat.card H : ℤ) : ℚ) = (Nat.card X : ℚ) / (Nat.card W : ℚ)
  rw [hcard]
  push_cast
  field_simp

/-- **Part A, traced.** `Tr B(ℓ) = grossTrace Λ ℓ` for the FLT Brandt matrix `classSetHeckeMatrix (Λ̂^×) (primeHeckeSet Λ ℓ)`.
From `heckeKernel_diag` and `Matrix.trace` (the matrix is `of fun i j => heckeKernel j i`, the same diagonal). -/
theorem trace_classSetHeckeMatrix (ha : a < 0) (hb : b < 0) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))] (ℓ : ℕ) (hℓ : ℓ.Prime) :
    (((classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ ℓ)).trace : ℤ) : ℚ) =
      grossTrace Λ ℓ := by
  simp only [Matrix.trace, Matrix.diag, classSetHeckeMatrix, Matrix.of_apply, Int.cast_sum, grossTrace]
  exact Finset.sum_congr rfl fun i _ => heckeKernel_diag ha hb Λ hΛ ℓ hℓ i

end RH.EichlerTrace
