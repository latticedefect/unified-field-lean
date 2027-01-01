import Vendor.Whole.Jan01.EichlerTrace.Defs
import Vendor.Whole.Jan01.EichlerTrace.PartA
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsOrder_exists_intCast_eq_nrd_and_exists_intCast_eq_trd
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsOrder_conjByFiniteIdele

set_option autoImplicit false

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld

namespace RH.EichlerTrace

namespace PartB

variable {a b : ℚ}

/-! ### B0. Coordinates in `ℍ[ℚ, a, b]` -/

theorem trd_eq (x : ℍ[ℚ, a, b]) : trd x = 2 * x.re := rfl

theorem nrd_parts (ha : a < 0) (hb : b < 0) (x : ℍ[ℚ, a, b]) :
    0 ≤ (-a) * x.imI ^ 2 ∧ 0 ≤ (-b) * x.imJ ^ 2 ∧ 0 ≤ (a * b) * x.imK ^ 2 :=
  ⟨mul_nonneg (by linarith) (sq_nonneg _), mul_nonneg (by linarith) (sq_nonneg _),
    mul_nonneg (mul_pos_of_neg_of_neg ha hb).le (sq_nonneg _)⟩

theorem re_sq_le_nrd (ha : a < 0) (hb : b < 0) (x : ℍ[ℚ, a, b]) : x.re ^ 2 ≤ nrd x := by
  obtain ⟨h1, h2, h3⟩ := nrd_parts ha hb x
  rw [RH.CdBalance.nrd_eq_def]; nlinarith

theorem lin_re (α : ℍ[ℚ, a, b]) (c e : ℚ) : (c • (1 : ℍ[ℚ, a, b]) + e • α).re = c + e * α.re := by simp
theorem lin_imI (α : ℍ[ℚ, a, b]) (c e : ℚ) : (c • (1 : ℍ[ℚ, a, b]) + e • α).imI = e * α.imI := by simp
theorem lin_imJ (α : ℍ[ℚ, a, b]) (c e : ℚ) : (c • (1 : ℍ[ℚ, a, b]) + e • α).imJ = e * α.imJ := by simp
theorem lin_imK (α : ℍ[ℚ, a, b]) (c e : ℚ) : (c • (1 : ℍ[ℚ, a, b]) + e • α).imK = e * α.imK := by simp

theorem nrd_lin (α : ℍ[ℚ, a, b]) (c e : ℚ) :
    nrd (c • (1 : ℍ[ℚ, a, b]) + e • α) = c ^ 2 + c * e * trd α + e ^ 2 * nrd α := by
  rw [RH.CdBalance.nrd_eq_def, RH.CdBalance.nrd_eq_def, trd_eq, lin_re, lin_imI, lin_imJ, lin_imK]; ring

theorem trd_lin (α : ℍ[ℚ, a, b]) (c e : ℚ) :
    trd (c • (1 : ℍ[ℚ, a, b]) + e • α) = 2 * c + e * trd α := by
  rw [trd_eq, trd_eq, lin_re]; ring

theorem lin_comm (α : ℍ[ℚ, a, b]) (c e : ℚ) :
    (c • (1 : ℍ[ℚ, a, b]) + e • α) * α = α * (c • (1 : ℍ[ℚ, a, b]) + e • α) := by
  rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one]

theorem lin_smul_add (α : ℍ[ℚ, a, b]) (r k c e : ℚ) :
    r • (c • (1 : ℍ[ℚ, a, b]) + e • α) + k • (1 : ℍ[ℚ, a, b]) = (r * c + k) • 1 + (r * e) • α := by
  module

theorem lin_congr (α : ℍ[ℚ, a, b]) {c e c' e' : ℚ} (h1 : c = c') (h2 : e = e') :
    c • (1 : ℍ[ℚ, a, b]) + e • α = c' • 1 + e' • α := by rw [h1, h2]

/-- `α` is not in `ℚ`. -/
def NonScalar (α : ℍ[ℚ, a, b]) : Prop := α.imI ≠ 0 ∨ α.imJ ≠ 0 ∨ α.imK ≠ 0

theorem lin_inj {α : ℍ[ℚ, a, b]} (hα : NonScalar α) {c e c' e' : ℚ}
    (h : c • (1 : ℍ[ℚ, a, b]) + e • α = c' • 1 + e' • α) : c = c' ∧ e = e' := by
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  rw [lin_re, lin_re] at h0
  rw [lin_imI, lin_imI] at h1
  rw [lin_imJ, lin_imJ] at h2
  rw [lin_imK, lin_imK] at h3
  have he : e = e' := by
    rcases hα with hI | hJ | hK
    · exact mul_right_cancel₀ hI h1
    · exact mul_right_cancel₀ hJ h2
    · exact mul_right_cancel₀ hK h3
  subst he
  exact ⟨by linarith, rfl⟩

/-! ### Integers -/

theorem int_of_sq_eq_four_mul {t n : ℤ} (h : t ^ 2 = 4 * n) : ∃ k, t = 2 * k := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' t
  · exact ⟨k, hk⟩
  · exfalso
    subst hk
    have h5 : 4 * (k ^ 2 + k - n) = -1 := by linear_combination h
    generalize k ^ 2 + k - n = X at h5
    omega

theorem intCast_smul_mem {O : Submodule ℤ ℍ[ℚ, a, b]} {x : ℍ[ℚ, a, b]} (hx : x ∈ O) (k : ℤ) :
    (k : ℚ) • x ∈ O := by
  rw [Int.cast_smul_eq_zsmul]; exact O.smul_mem k hx

theorem natCast_smul_mem {O : Submodule ℤ ℍ[ℚ, a, b]} {x : ℍ[ℚ, a, b]} (hx : x ∈ O) (k : ℕ) :
    (k : ℚ) • x ∈ O := by
  have := intCast_smul_mem hx (k : ℤ)
  rwa [Int.cast_natCast] at this

theorem trd_smul_one (c : ℚ) : trd (c • (1 : ℍ[ℚ, a, b])) = 2 * c := by rw [trd_eq]; simp
theorem nrd_smul_one (c : ℚ) : nrd (c • (1 : ℍ[ℚ, a, b])) = c ^ 2 := by rw [RH.CdBalance.nrd_eq_def]; simp

/-- A rational element of an order is an integer. -/
theorem exists_int_of_smul_one_mem {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O) {c : ℚ}
    (h : c • (1 : ℍ[ℚ, a, b]) ∈ O) : ∃ k : ℤ, c = k := by
  obtain ⟨⟨n, hn⟩, ⟨t, ht⟩⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd h
  rw [nrd_smul_one] at hn
  rw [trd_smul_one] at ht
  have h4 : t ^ 2 = 4 * n := by
    have : (t : ℚ) ^ 2 = 4 * n := by rw [ht, hn]; ring
    exact_mod_cast this
  obtain ⟨k, hk⟩ := int_of_sq_eq_four_mul h4
  refine ⟨k, ?_⟩
  have : (t : ℚ) = 2 * k := by exact_mod_cast hk
  linarith

/-- A rational number whose square is an integer is an integer. -/
theorem exists_int_of_sq {q : ℚ} {n : ℤ} (h : q ^ 2 = n) : ∃ k : ℤ, q = k := by
  have hd : q.den ^ 2 = 1 := by
    rw [← Rat.den_pow, h]; exact Rat.den_intCast n
  have : q.den = 1 := by
    rcases Nat.lt_or_ge q.den 2 with h1 | h1
    · have := q.den_pos; omega
    · have : 4 ≤ q.den ^ 2 := by nlinarith
      omega
  exact ⟨q.num, (Rat.den_eq_one_iff q).1 this |>.symm⟩

/-! ### B1. Quadratic data are the elements of given trace and norm -/

theorem quad_re (α : ℍ[ℚ, a, b]) (s m : ℚ) :
    (α * α - s • α + m • (1 : ℍ[ℚ, a, b])).re =
      α.re ^ 2 + a * α.imI ^ 2 + b * α.imJ ^ 2 - a * b * α.imK ^ 2 - s * α.re + m := by
  simp only [QuaternionAlgebra.re_sub, QuaternionAlgebra.re_add, QuaternionAlgebra.re_mul]
  simp; ring

theorem quad_imI (α : ℍ[ℚ, a, b]) (s m : ℚ) :
    (α * α - s • α + m • (1 : ℍ[ℚ, a, b])).imI = (2 * α.re - s) * α.imI := by
  simp only [QuaternionAlgebra.imI_sub, QuaternionAlgebra.imI_add, QuaternionAlgebra.imI_mul]
  simp; ring

theorem quad_imJ (α : ℍ[ℚ, a, b]) (s m : ℚ) :
    (α * α - s • α + m • (1 : ℍ[ℚ, a, b])).imJ = (2 * α.re - s) * α.imJ := by
  simp only [QuaternionAlgebra.imJ_sub, QuaternionAlgebra.imJ_add, QuaternionAlgebra.imJ_mul]
  simp; ring

theorem quad_imK (α : ℍ[ℚ, a, b]) (s m : ℚ) :
    (α * α - s • α + m • (1 : ℍ[ℚ, a, b])).imK = (2 * α.re - s) * α.imK := by
  simp only [QuaternionAlgebra.imK_sub, QuaternionAlgebra.imK_add, QuaternionAlgebra.imK_mul]
  simp; ring

theorem quad_iff {s m : ℤ} (hs : s ^ 2 ≤ 4 * m) (α : ℍ[ℚ, a, b]) :
    IsQuadraticDatum s m α ↔ trd α = s ∧ nrd α = m := by
  unfold IsQuadraticDatum
  constructor
  · intro h
    have h0 : α.re ^ 2 + a * α.imI ^ 2 + b * α.imJ ^ 2 - a * b * α.imK ^ 2 - s * α.re + m = 0 := by
      rw [← quad_re]; exact congrArg QuaternionAlgebra.re h
    have h1 : (2 * α.re - s) * α.imI = 0 := by rw [← quad_imI α s m]; exact congrArg QuaternionAlgebra.imI h
    have h2 : (2 * α.re - s) * α.imJ = 0 := by rw [← quad_imJ α s m]; exact congrArg QuaternionAlgebra.imJ h
    have h3 : (2 * α.re - s) * α.imK = 0 := by rw [← quad_imK α s m]; exact congrArg QuaternionAlgebra.imK h
    have htr : 2 * α.re = s := by
      by_contra hne
      have hne' : 2 * α.re - (s : ℚ) ≠ 0 := sub_ne_zero.mpr hne
      have e1 := (mul_eq_zero.mp h1).resolve_left hne'
      have e2 := (mul_eq_zero.mp h2).resolve_left hne'
      have e3 := (mul_eq_zero.mp h3).resolve_left hne'
      rw [e1, e2, e3] at h0
      have hsq : (2 * α.re - s) ^ 2 = (s : ℚ) ^ 2 - 4 * m := by linear_combination 4 * h0
      have hpos : 0 < (2 * α.re - s) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne'))
      have hs' : (s : ℚ) ^ 2 ≤ 4 * m := by exact_mod_cast hs
      linarith
    refine ⟨by rw [trd_eq]; exact htr, ?_⟩
    rw [RH.CdBalance.nrd_eq_def]
    linear_combination -h0 + α.re * htr
  · rintro ⟨ht, hn⟩
    rw [trd_eq] at ht
    rw [RH.CdBalance.nrd_eq_def] at hn
    ext
    · rw [quad_re]; show _ = (0 : ℚ); linear_combination α.re * ht - hn
    · rw [quad_imI]; show _ = (0 : ℚ); linear_combination α.imI * ht
    · rw [quad_imJ]; show _ = (0 : ℚ); linear_combination α.imJ * ht
    · rw [quad_imK]; show _ = (0 : ℚ); linear_combination α.imK * ht

theorem nonScalar_of_datum {s m : ℤ} (hs : s ^ 2 < 4 * m) {α : ℍ[ℚ, a, b]} (hα : IsQuadraticDatum s m α) :
    NonScalar α := by
  obtain ⟨ht, hn⟩ := (quad_iff hs.le α).1 hα
  by_contra h
  simp only [NonScalar, not_or, not_not] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [trd_eq] at ht
  rw [RH.CdBalance.nrd_eq_def, h1, h2, h3] at hn
  have hs' : (s : ℚ) ^ 2 < 4 * m := by exact_mod_cast hs
  have : (s : ℚ) ^ 2 = 4 * m := by rw [← ht]; linear_combination 4 * hn
  linarith

/-- An `EmbeddingDatum` from its element. -/
def mkDatum {O : Submodule ℤ ℍ[ℚ, a, b]} {t n : ℤ} (α : ℍ[ℚ, a, b]) (h1 : α ∈ O)
    (h2 : IsQuadraticDatum t n α) : EmbeddingDatum O t n :=
  (⟨α, h1, h2⟩ : {α : ℍ[ℚ, a, b] // α ∈ O ∧ IsQuadraticDatum t n α})

theorem finite_embeddingDatum (ha : a < 0) (hb : b < 0) {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O)
    {s m : ℤ} (hs : s ^ 2 ≤ 4 * m) : Finite (EmbeddingDatum O s m) := by
  have hsub : {α : ℍ[ℚ, a, b] | α ∈ O ∧ IsQuadraticDatum s m α} ⊆ {x | x ∈ O ∧ nrd x ≤ (m : ℚ)} :=
    fun α ⟨hαO, hα⟩ => ⟨hαO, ((quad_iff hs α).1 hα).2.le⟩
  exact ((PartA.finite_nrd_le ha hb hO.fg (m : ℚ)).subset hsub).to_subtype

/-! ### Units -/

theorem isUnitOf_iff (ha : a < 0) (hb : b < 0) {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O)
    (u : ℍ[ℚ, a, b]) : IsUnitOf O u ↔ u ∈ O ∧ nrd u = 1 := by
  constructor
  · intro hu
    exact ⟨hu.1, PartA.nrd_eq_one_of_isUnitOf ha hb hO hu⟩
  · rintro ⟨hu, h1⟩
    refine ⟨hu, star u, PartA.star_mem_of_isOrder hO hu, ?_, ?_⟩
    · rw [RH.CdBalance.mul_star_eq_nrd, h1, map_one]
    · rw [star_mul_eq_coe_nrd, h1]; rfl

/-- The unit group of an order, inside `ℍ^×`. -/
def unitGroup (O : Submodule ℤ ℍ[ℚ, a, b]) [hO : Fact (IsOrder O)] : Subgroup (ℍ[ℚ, a, b])ˣ where
  carrier := {u | (u : ℍ[ℚ, a, b]) ∈ O ∧ ((u⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) ∈ O}
  mul_mem' := by
    rintro u v ⟨hu, hu'⟩ ⟨hv, hv'⟩
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact hO.out.mul_mem hu hv
    · rw [mul_inv_rev, Units.val_mul]; exact hO.out.mul_mem hv' hu'
  one_mem' := ⟨by rw [Units.val_one]; exact hO.out.one_mem, by rw [inv_one, Units.val_one]; exact hO.out.one_mem⟩
  inv_mem' := by
    rintro u ⟨hu, hu'⟩
    exact ⟨hu', by rw [inv_inv]; exact hu⟩

theorem mem_unitGroup {O : Submodule ℤ ℍ[ℚ, a, b]} [Fact (IsOrder O)] (u : (ℍ[ℚ, a, b])ˣ) :
    u ∈ unitGroup O ↔ (u : ℍ[ℚ, a, b]) ∈ O ∧ ((u⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) ∈ O := Iff.rfl

/-- The unit of `unitGroup O` given by an `IsUnitOf` witness. -/
noncomputable def ofIsUnitOf {O : Submodule ℤ ℍ[ℚ, a, b]} [Fact (IsOrder O)] {u : ℍ[ℚ, a, b]}
    (hu : IsUnitOf O u) : unitGroup O :=
  ⟨⟨u, hu.2.choose, hu.2.choose_spec.2.1, hu.2.choose_spec.2.2⟩, hu.1, hu.2.choose_spec.1⟩

@[simp] theorem val_ofIsUnitOf {O : Submodule ℤ ℍ[ℚ, a, b]} [Fact (IsOrder O)] {u : ℍ[ℚ, a, b]}
    (hu : IsUnitOf O u) : (((ofIsUnitOf hu : unitGroup O) : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) = u := rfl

theorem isUnitOf_of_mem {O : Submodule ℤ ℍ[ℚ, a, b]} [Fact (IsOrder O)] (g : unitGroup O) :
    IsUnitOf O ((g : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) :=
  ⟨g.2.1, _, g.2.2, Units.mul_inv _, Units.inv_mul _⟩

noncomputable def unitGroupEquiv (O : Submodule ℤ ℍ[ℚ, a, b]) [Fact (IsOrder O)] :
    unitGroup O ≃ {u : ℍ[ℚ, a, b] // IsUnitOf O u} where
  toFun g := ⟨((g : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]), isUnitOf_of_mem g⟩
  invFun u := ofIsUnitOf u.2
  left_inv g := Subtype.ext (Units.ext rfl)
  right_inv u := rfl

theorem unitCount_eq_card (O : Submodule ℤ ℍ[ℚ, a, b]) [Fact (IsOrder O)] :
    unitCount O = Nat.card (unitGroup O) := (Nat.card_congr (unitGroupEquiv O)).symm

theorem even_unitCount (ha : a < 0) (hb : b < 0) {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O) :
    Even (unitCount O) := by
  haveI : Fact (IsOrder O) := ⟨hO⟩
  let g : unitGroup O := ⟨-1, by simpa using hO.one_mem, by simpa using hO.one_mem⟩
  have hg2 : g ^ 2 = 1 := by
    apply Subtype.ext; apply Units.ext; simp [g]
  have hg1 : g ≠ 1 := by
    intro h
    have := congrArg (fun x : unitGroup O => (((x : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b])).re) h
    norm_num [g] at this
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hord : orderOf g = 2 := orderOf_eq_prime hg2 hg1
  rw [unitCount_eq_card, even_iff_two_dvd, ← hord]
  exact orderOf_dvd_natCard g

/-! ### B3. Conjugation by units -/

theorem conj_conj {u w : ℍ[ℚ, a, b]} (h : w * u = 1) (x : ℍ[ℚ, a, b]) : w * (u * x * w) * u = x := by
  calc w * (u * x * w) * u = (w * u) * x * (w * u) := by simp only [mul_assoc]
    _ = x := by rw [h, one_mul, mul_one]

theorem conj_lin (u w y : ℍ[ℚ, a, b]) (c e : ℚ) :
    u * (c • (1 : ℍ[ℚ, a, b]) + e • y) * w = c • (u * w) + e • (u * y * w) := by
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one]

theorem condClause_conj {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O) {u w : ℍ[ℚ, a, b]} (hu : u ∈ O)
    (hw : w ∈ O) (huw : u * w = 1) (hwu : w * u = 1) {α : ℍ[ℚ, a, b]} {g : ℕ}
    (h : ∀ x ∈ O, (∃ c e : ℚ, x = c • (1 : ℍ[ℚ, a, b]) + e • α) →
      ∃ p q : ℤ, (g : ℚ) • x = (p : ℚ) • (1 : ℍ[ℚ, a, b]) + (q : ℚ) • α) :
    ∀ x ∈ O, (∃ c e : ℚ, x = c • (1 : ℍ[ℚ, a, b]) + e • (u * α * w)) →
      ∃ p q : ℤ, (g : ℚ) • x = (p : ℚ) • (1 : ℍ[ℚ, a, b]) + (q : ℚ) • (u * α * w) := by
  rintro x hx ⟨c, e, hxe⟩
  have hy : w * x * u ∈ O := hO.mul_mem (hO.mul_mem hw hx) hu
  have hye : w * x * u = c • (1 : ℍ[ℚ, a, b]) + e • α := by rw [hxe, conj_lin, hwu, conj_conj hwu]
  obtain ⟨p, q, hpq⟩ := h _ hy ⟨c, e, hye⟩
  refine ⟨p, q, ?_⟩
  calc (g : ℚ) • x = (g : ℚ) • (u * (w * x * u) * w) := by rw [conj_conj huw]
    _ = u * ((g : ℚ) • (w * x * u)) * w := by rw [mul_smul_comm, smul_mul_assoc]
    _ = u * ((p : ℚ) • (1 : ℍ[ℚ, a, b]) + (q : ℚ) • α) * w := by rw [hpq]
    _ = (p : ℚ) • (1 : ℍ[ℚ, a, b]) + (q : ℚ) • (u * α * w) := by rw [conj_lin, huw]

theorem hasCond_conj {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O) {u w : ℍ[ℚ, a, b]} (hu : u ∈ O)
    (hw : w ∈ O) (huw : u * w = 1) (hwu : w * u = 1) {α : ℍ[ℚ, a, b]} {f : ℕ}
    (h : HasEmbeddingConductor O α f) : HasEmbeddingConductor O (u * α * w) f := by
  refine ⟨condClause_conj hO hu hw huw hwu h.1, fun g hg hgf hg' => h.2 g hg hgf ?_⟩
  have := condClause_conj hO hw hu hwu huw hg'
  rwa [conj_conj hwu] at this

theorem quad_conj {u w : ℍ[ℚ, a, b]} (huw : u * w = 1) (hwu : w * u = 1) {t n : ℤ} {α : ℍ[ℚ, a, b]}
    (h : IsQuadraticDatum t n α) : IsQuadraticDatum t n (u * α * w) := by
  unfold IsQuadraticDatum at *
  have e1 : (u * α * w) * (u * α * w) = u * (α * α) * w := by
    calc (u * α * w) * (u * α * w) = u * α * (w * u) * α * w := by simp only [mul_assoc]
      _ = u * (α * α) * w := by rw [hwu, mul_one]; simp only [mul_assoc]
  have e2 : u * (α * α - (t : ℚ) • α + (n : ℚ) • (1 : ℍ[ℚ, a, b])) * w =
      u * (α * α) * w - (t : ℚ) • (u * α * w) + (n : ℚ) • (1 : ℍ[ℚ, a, b]) := by
    rw [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      mul_one, huw]
  rw [e1, ← e2, h, mul_zero, zero_mul]

/-- The data of conductor `f`. -/
abbrev CondData (O : Submodule ℤ ℍ[ℚ, a, b]) (s m : ℤ) (f : ℕ) : Type :=
  {α : ℍ[ℚ, a, b] // α ∈ O ∧ IsQuadraticDatum s m α ∧ HasEmbeddingConductor O α f}

noncomputable instance condAction (O : Submodule ℤ ℍ[ℚ, a, b]) [hO : Fact (IsOrder O)] (s m : ℤ) (f : ℕ) :
    MulAction (unitGroup O) (CondData O s m f) where
  smul g x := ⟨((g : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * x.1 * (((g : (ℍ[ℚ, a, b])ˣ)⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]),
    hO.out.mul_mem (hO.out.mul_mem g.2.1 x.2.1) g.2.2,
    quad_conj (Units.mul_inv _) (Units.inv_mul _) x.2.2.1,
    hasCond_conj hO.out g.2.1 g.2.2 (Units.mul_inv _) (Units.inv_mul _) x.2.2.2⟩
  one_smul x := by
    apply Subtype.ext
    show (((1 : unitGroup O) : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * x.1 *
      ((((1 : unitGroup O) : (ℍ[ℚ, a, b])ˣ)⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) = x.1
    simp
  mul_smul g h x := by
    apply Subtype.ext
    show (((g * h : unitGroup O) : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * x.1 *
      ((((g * h : unitGroup O) : (ℍ[ℚ, a, b])ˣ)⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) =
      ((g : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * (((h : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * x.1 *
        (((h : (ℍ[ℚ, a, b])ˣ)⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b])) *
        (((g : (ℍ[ℚ, a, b])ˣ)⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b])
    rw [Subgroup.coe_mul, mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]

theorem smul_val {O : Submodule ℤ ℍ[ℚ, a, b]} [Fact (IsOrder O)] {s m : ℤ} {f : ℕ} (g : unitGroup O)
    (x : CondData O s m f) :
    (g • x).1 = ((g : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * x.1 *
      (((g : (ℍ[ℚ, a, b])ˣ)⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) := rfl

/-- Orbit–stabilizer, summed over the orbits. -/
theorem card_mul_stab {G X : Type*} [Group G] [MulAction G X] [Finite G] [Finite X] (k : ℕ)
    (hk : ∀ x : X, Nat.card (MulAction.stabilizer G x) = k) :
    Nat.card X * k = Nat.card (Quotient (MulAction.orbitRel G X)) * Nat.card G := by
  classical
  haveI : Fintype (Quotient (MulAction.orbitRel G X)) := Fintype.ofFinite _
  rw [Nat.card_congr (MulAction.selfEquivSigmaOrbits G X), Nat.card_sigma, Finset.sum_mul,
    Nat.card_eq_fintype_card (α := Quotient (MulAction.orbitRel G X)), ← Finset.card_univ,
    Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [one_mul, ← hk (Quotient.out ω), Nat.card_coe_set_eq, ← MulAction.index_stabilizer, mul_comm,
    Subgroup.card_mul_index]

/-- The stabilizer of a datum is the set of units commuting with it. -/
theorem card_stabilizer {O : Submodule ℤ ℍ[ℚ, a, b]} [Fact (IsOrder O)] {s m : ℤ} {f : ℕ}
    (x : CondData O s m f) :
    Nat.card (MulAction.stabilizer (unitGroup O) x) =
      Nat.card {v : ℍ[ℚ, a, b] // IsUnitOf O v ∧ v * x.1 = x.1 * v} := by
  have key : ∀ g : unitGroup O, g • x = x ↔
      ((g : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * x.1 = x.1 * ((g : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) := by
    intro g
    constructor
    · intro h
      have h' := congrArg Subtype.val h
      rw [smul_val] at h'
      calc ((g : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * x.1
          = (((g : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * x.1 *
              (((g : (ℍ[ℚ, a, b])ˣ)⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b])) * ((g : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) := by
            rw [mul_assoc _ (((g : (ℍ[ℚ, a, b])ˣ)⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]), Units.inv_mul, mul_one]
        _ = x.1 * ((g : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) := by rw [h']
    · intro h
      apply Subtype.ext
      rw [smul_val, h, mul_assoc, Units.mul_inv, mul_one]
  refine Nat.card_congr (Equiv.ofBijective (fun g => ⟨(((g : unitGroup O) : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]),
    isUnitOf_of_mem g.1, (key g.1).1 (MulAction.mem_stabilizer_iff.1 g.2)⟩) ⟨?_, ?_⟩)
  · intro g g' h
    have := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext (Units.ext this))
  · rintro ⟨v, hv, hvx⟩
    exact ⟨⟨ofIsUnitOf hv, MulAction.mem_stabilizer_iff.2 ((key _).2 hvx)⟩, rfl⟩

/-- `EqvGen UnitConj` is conjugation by one unit. -/
theorem eqvGen_unitConj {O : Submodule ℤ ℍ[ℚ, a, b]} [Fact (IsOrder O)] {s m : ℤ}
    {d d' : EmbeddingDatum O s m} (h : Relation.EqvGen UnitConj d d') :
    ∃ g : unitGroup O, ((g : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) * d.1 *
      (((g : (ℍ[ℚ, a, b])ˣ)⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) = d'.1 := by
  induction h with
  | rel x y hxy =>
    obtain ⟨u, hu, hyu⟩ := hxy
    refine ⟨ofIsUnitOf hu, ?_⟩
    show u * x.1 * _ = y.1
    rw [← hyu, mul_assoc, show u * ((((ofIsUnitOf hu : unitGroup O) : (ℍ[ℚ, a, b])ˣ)⁻¹ : (ℍ[ℚ, a, b])ˣ) :
      ℍ[ℚ, a, b]) = 1 from Units.mul_inv ((ofIsUnitOf hu : unitGroup O) : (ℍ[ℚ, a, b])ˣ), mul_one]
  | refl x => exact ⟨1, by simp⟩
  | symm x y _ ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨g⁻¹, ?_⟩
    rw [← hg]
    simp [mul_assoc]
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨g, hg⟩ := ih1
    obtain ⟨g', hg'⟩ := ih2
    refine ⟨g' * g, ?_⟩
    rw [← hg', ← hg, Subgroup.coe_mul, mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]

theorem card_orbits_eq (O : Submodule ℤ ℍ[ℚ, a, b]) [Fact (IsOrder O)] (s m : ℤ) (f : ℕ) :
    Nat.card (Quotient (MulAction.orbitRel (unitGroup O) (CondData O s m f))) = condEmbeddingCount O s m f := by
  unfold condEmbeddingCount
  let F : CondData O s m f → {c : EmbeddingClassSet O s m //
      ∃ d : EmbeddingDatum O s m, Quot.mk _ d = c ∧ d.HasConductor f} := fun x =>
    ⟨Quot.mk _ (mkDatum x.1 x.2.1 x.2.2.1), mkDatum x.1 x.2.1 x.2.2.1, rfl, x.2.2.2⟩
  have hF : ∀ x y : CondData O s m f, MulAction.orbitRel (unitGroup O) (CondData O s m f) x y → F x = F y := by
    intro x y hxy
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hxy
    obtain ⟨g, hg⟩ := hxy
    apply Subtype.ext
    symm
    apply Quot.sound
    refine ⟨((g : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]), isUnitOf_of_mem g, ?_⟩
    show x.1 * _ = _ * y.1
    rw [← hg, smul_val, mul_assoc _ (((g : (ℍ[ℚ, a, b])ˣ)⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]), Units.inv_mul,
      mul_one]
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift F hF) ⟨?_, ?_⟩)
  · intro X Y hXY
    induction X using Quotient.inductionOn with | h x => ?_
    induction Y using Quotient.inductionOn with | h y => ?_
    have h1 : Quot.mk UnitConj (mkDatum x.1 x.2.1 x.2.2.1 : EmbeddingDatum O s m) =
        Quot.mk UnitConj (mkDatum y.1 y.2.1 y.2.2.1) := congrArg Subtype.val hXY
    obtain ⟨g, hg⟩ := eqvGen_unitConj (Quot.eqvGen_exact h1)
    apply Quotient.sound
    change x ∈ MulAction.orbit _ y
    rw [MulAction.mem_orbit_iff]
    exact ⟨g⁻¹, Subtype.ext (by
      rw [smul_val]
      show _ * y.1 * _ = x.1
      rw [← show _ = y.1 from hg]
      simp [mul_assoc]
      rfl)⟩
  · rintro ⟨c, d, rfl, hd⟩
    exact ⟨⟦(⟨d.1, d.2.1, d.2.2, hd⟩ : CondData O s m f)⟧, rfl⟩

/-! ### B3. The commutant of a non-scalar element is `ℚ(α)` -/

theorem mem_span_of_comm (ha : a < 0) (hb : b < 0) {α : ℍ[ℚ, a, b]} (hα : NonScalar α) {v : ℍ[ℚ, a, b]}
    (h : v * α = α * v) : ∃ c e : ℚ, v = c • (1 : ℍ[ℚ, a, b]) + e • α := by
  have hI := congrArg QuaternionAlgebra.imI h
  have hJ := congrArg QuaternionAlgebra.imJ h
  have hK := congrArg QuaternionAlgebra.imK h
  rw [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imI_mul] at hI
  rw [QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imJ_mul] at hJ
  rw [QuaternionAlgebra.imK_mul, QuaternionAlgebra.imK_mul] at hK
  have R1 : v.imK * α.imJ - v.imJ * α.imK = 0 := by
    have : (2 * b) * (v.imK * α.imJ - v.imJ * α.imK) = 0 := by linear_combination hI
    exact (mul_eq_zero.mp this).resolve_left (by linarith : 2 * b < 0).ne
  have R2 : v.imI * α.imK - v.imK * α.imI = 0 := by
    have : (2 * a) * (v.imI * α.imK - v.imK * α.imI) = 0 := by linear_combination hJ
    exact (mul_eq_zero.mp this).resolve_left (by linarith : 2 * a < 0).ne
  have R3 : v.imI * α.imJ - v.imJ * α.imI = 0 := by
    have : (2 : ℚ) * (v.imI * α.imJ - v.imJ * α.imI) = 0 := by linear_combination hK
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  obtain ⟨p1, p2, p3⟩ := nrd_parts ha hb α
  have hQ : 0 < (-a) * α.imI ^ 2 + (-b) * α.imJ ^ 2 + (a * b) * α.imK ^ 2 := by
    rcases hα with h' | h' | h'
    · have : 0 < (-a) * α.imI ^ 2 :=
        mul_pos (by linarith) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h')))
      linarith
    · have : 0 < (-b) * α.imJ ^ 2 :=
        mul_pos (by linarith) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h')))
      linarith
    · have : 0 < (a * b) * α.imK ^ 2 :=
        mul_pos (mul_pos_of_neg_of_neg ha hb) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h')))
      linarith
  refine ⟨v.re - ((-a) * v.imI * α.imI + (-b) * v.imJ * α.imJ + (a * b) * v.imK * α.imK) /
      ((-a) * α.imI ^ 2 + (-b) * α.imJ ^ 2 + (a * b) * α.imK ^ 2) * α.re,
    ((-a) * v.imI * α.imI + (-b) * v.imJ * α.imJ + (a * b) * v.imK * α.imK) /
      ((-a) * α.imI ^ 2 + (-b) * α.imJ ^ 2 + (a * b) * α.imK ^ 2), ?_⟩
  ext
  · rw [lin_re]; ring
  · rw [lin_imI, div_mul_eq_mul_div, eq_div_iff hQ.ne']
    linear_combination (-b) * α.imJ * R3 + (a * b) * α.imK * R2
  · rw [lin_imJ, div_mul_eq_mul_div, eq_div_iff hQ.ne']
    linear_combination a * α.imI * R3 - (a * b) * α.imK * R1
  · rw [lin_imK, div_mul_eq_mul_div, eq_div_iff hQ.ne']
    linear_combination a * α.imI * R2 - b * α.imJ * R1

/-! ### B3. The conductor -/

theorem cond_unique {O : Submodule ℤ ℍ[ℚ, a, b]} {α : ℍ[ℚ, a, b]} {f f' : ℕ} (hf : 0 < f) (hf' : 0 < f')
    (h : HasEmbeddingConductor O α f) (h' : HasEmbeddingConductor O α f') : f = f' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h'.2 f hf hlt h.1
  · exact h.2 f' hf' hlt h'.1

theorem exists_conductor {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O) {s m : ℤ} (hs : s ^ 2 < 4 * m)
    {α : ℍ[ℚ, a, b]} (hα : IsQuadraticDatum s m α) : ∃ f : ℕ, 0 < f ∧ HasEmbeddingConductor O α f := by
  classical
  obtain ⟨htr, hnrd⟩ := (quad_iff hs.le α).1 hα
  let P : ℕ → Prop := fun g => ∀ x ∈ O, (∃ c e : ℚ, x = c • (1 : ℍ[ℚ, a, b]) + e • α) →
      ∃ p q : ℤ, (g : ℚ) • x = (p : ℚ) • (1 : ℍ[ℚ, a, b]) + (q : ℚ) • α
  have hN : 0 < 4 * m - s ^ 2 := by linarith
  have hP : P (2 * (4 * m - s ^ 2)).toNat := by
    rintro x hx ⟨c, e, rfl⟩
    obtain ⟨⟨n, hn⟩, ⟨t, ht⟩⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd hx
    rw [nrd_lin, htr, hnrd] at hn
    rw [trd_lin, htr] at ht
    have hsq : ((((4 * m - s ^ 2 : ℤ)) : ℚ) * e) ^ 2 = ((4 * m - s ^ 2) * (4 * n - t ^ 2) : ℤ) := by
      push_cast; rw [hn, ht]; ring
    obtain ⟨j, hj⟩ := exists_int_of_sq hsq
    push_cast at hj
    refine ⟨(4 * m - s ^ 2) * t - j * s, 2 * j, ?_⟩
    have hcq : (((2 * (4 * m - s ^ 2)).toNat : ℕ) : ℚ) = 2 * (4 * m - s ^ 2) := by
      have h1 : (((2 * (4 * m - s ^ 2)).toNat : ℕ) : ℤ) = 2 * (4 * m - s ^ 2) := Int.toNat_of_nonneg (by omega)
      have h2 := congrArg (fun z : ℤ => (z : ℚ)) h1
      push_cast at h2 ⊢; linarith
    rw [hcq, smul_add, smul_smul, smul_smul]
    apply lin_congr
    · push_cast; rw [ht, ← hj]; ring
    · push_cast; rw [← hj]; ring
  have hex : ∃ g, 0 < g ∧ P g := ⟨_, by omega, hP⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun g hg hgf hPg => Nat.find_min hex hgf ⟨hg, hPg⟩⟩

/-- `ℚ(α) ∩ O = ℤ[(p₀ + α)/f]`: the generator. -/
theorem exists_omega {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O) {α : ℍ[ℚ, a, b]} (hαO : α ∈ O)
    {f : ℕ} (hf : 0 < f) (hc : HasEmbeddingConductor O α f) :
    ∃ p₀ : ℤ, (1 / (f : ℚ)) • ((p₀ : ℚ) • (1 : ℍ[ℚ, a, b]) + α) ∈ O := by
  classical
  have hf' : (f : ℚ) ≠ 0 := by positivity
  let E : ℕ → Prop := fun q => ∃ p : ℤ, (1 / (f : ℚ)) • ((p : ℚ) • (1 : ℍ[ℚ, a, b]) + (q : ℚ) • α) ∈ O
  have hαf : (1 / (f : ℚ)) • (((0 : ℤ) : ℚ) • (1 : ℍ[ℚ, a, b]) + (f : ℚ) • α) ∈ O := by
    have : (1 / (f : ℚ)) • (((0 : ℤ) : ℚ) • (1 : ℍ[ℚ, a, b]) + (f : ℚ) • α) = α := by
      rw [Int.cast_zero, zero_smul, zero_add, smul_smul, one_div, inv_mul_cancel₀ hf', one_smul]
    rw [this]; exact hαO
  have hex : ∃ q, 0 < q ∧ E q := ⟨f, hf, 0, hαf⟩
  obtain ⟨he0, pe, hpe⟩ := Nat.find_spec hex
  have hmin : ∀ q, 0 < q → q < Nat.find hex → ¬ E q := fun q hq hqe hE => Nat.find_min hex hqe ⟨hq, hE⟩
  set e := Nat.find hex with he_def
  have hdiv : ∀ p q : ℤ, (1 / (f : ℚ)) • ((p : ℚ) • (1 : ℍ[ℚ, a, b]) + (q : ℚ) • α) ∈ O → (e : ℤ) ∣ q := by
    intro p q hpq
    have he' : (0 : ℤ) < e := by exact_mod_cast he0
    obtain ⟨k, r, hsplit, hr0, hr1⟩ : ∃ k r : ℤ, q = e * k + r ∧ 0 ≤ r ∧ r < e :=
      ⟨q / e, q % e, by linarith [Int.mul_ediv_add_emod q e], Int.emod_nonneg _ he'.ne', Int.emod_lt_of_pos _ he'⟩
    rcases eq_or_lt_of_le hr0 with hr | hr
    · exact ⟨k, by rw [hsplit, ← hr, add_zero]⟩
    · exfalso
      apply hmin r.toNat (by omega) (by omega)
      refine ⟨p - k * pe, ?_⟩
      have hmem := O.sub_mem hpq (intCast_smul_mem hpe k)
      have hrc : ((r.toNat : ℕ) : ℚ) = (r : ℚ) := by
        have : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
        exact_mod_cast this
      convert hmem using 1
      rw [hrc, hsplit]; push_cast; module
  have hef : (e : ℤ) ∣ (f : ℤ) := hdiv 0 f (by rw [Int.cast_natCast]; exact hαf)
  obtain ⟨f', hf'def⟩ := Int.natCast_dvd_natCast.mp hef
  by_cases he1 : e = 1
  · refine ⟨pe, ?_⟩
    have := hpe
    rw [he1, Nat.cast_one, one_smul] at this
    exact this
  · exfalso
    have he2 : 2 ≤ e := by omega
    have hf'pos : 0 < f' := Nat.pos_of_ne_zero (by rintro rfl; simp at hf'def; omega)
    have hlt : f' < f := by rw [hf'def]; nlinarith
    apply hc.2 f' hf'pos hlt
    intro x hx hxs
    obtain ⟨p, q, hpq⟩ := hc.1 x hx hxs
    have hx' : x = (1 / (f : ℚ)) • ((p : ℚ) • (1 : ℍ[ℚ, a, b]) + (q : ℚ) • α) := by
      rw [← hpq, smul_smul, one_div, inv_mul_cancel₀ hf', one_smul]
    obtain ⟨q', hq'⟩ := hdiv p q (hx' ▸ hx)
    have hy : (f' : ℚ) • x - (q' : ℚ) • α ∈ O := O.sub_mem (natCast_smul_mem hx f') (intCast_smul_mem hαO q')
    have he0' : (e : ℚ) ≠ 0 := by positivity
    have hf0' : (f' : ℚ) ≠ 0 := by positivity
    have hye : (f' : ℚ) • x - (q' : ℚ) • α = ((p : ℚ) / e) • (1 : ℍ[ℚ, a, b]) := by
      rw [hx', hq', hf'def, smul_smul, smul_add, smul_smul, smul_smul, sub_eq_iff_eq_add]
      push_cast
      apply lin_congr <;> (field_simp; try ring)
    obtain ⟨k, hk⟩ := exists_int_of_smul_one_mem hO (hye ▸ hy)
    refine ⟨k, q', ?_⟩
    rw [← hk, ← hye, sub_add_cancel]

/-! ### B3. The units of `ℚ(α) ∩ O` -/

/-- The solutions `(t, q)` of `t² + D f² q² = 4 f²`, for `D ≥ 3`. -/
def unitSols (D : ℕ) (f : ℤ) : Finset (ℤ × ℤ) :=
  if D = 3 then [(2 * f, 0), (-(2 * f), 0), (f, 1), (-f, 1), (f, -1), (-f, -1)].toFinset
  else if D = 4 then [(2 * f, 0), (-(2 * f), 0), (0, 1), (0, -1)].toFinset
  else [(2 * f, 0), (-(2 * f), 0)].toFinset

theorem card_unitSols (D : ℕ) {f : ℤ} (hf : 0 < f) :
    (unitSols D f).card = 2 * RH.CMCorners.unitIndex D := by
  unfold unitSols RH.CMCorners.unitIndex
  split_ifs <;> rw [List.toFinset_card_of_nodup] <;> first | rfl | (simp <;> omega)

theorem eq_of_mem_unitSols {D : ℕ} {f t q : ℤ} (h : (t, q) ∈ unitSols D f) :
    t ^ 2 + (D : ℤ) * f ^ 2 * q ^ 2 = 4 * f ^ 2 := by
  unfold unitSols at h
  split_ifs at h with h3 h4
  · subst h3
    simp at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;> ring
  · subst h4
    simp at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast <;> ring
  · simp at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

theorem mem_unitSols_of_eq {D : ℕ} (hD : 3 ≤ D) {f t q : ℤ} (hf : 0 < f)
    (h : t ^ 2 + (D : ℤ) * f ^ 2 * q ^ 2 = 4 * f ^ 2) : (t, q) ∈ unitSols D f := by
  have hf2 : 0 < f ^ 2 := by positivity
  have hDz : (3 : ℤ) ≤ D := by exact_mod_cast hD
  by_cases hq : q = 0
  · subst hq
    have : (t - 2 * f) * (t + 2 * f) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · have : t = 2 * f := by linarith
      subst this
      unfold unitSols; split_ifs <;> simp
    · have : t = -(2 * f) := by linarith
      subst this
      unfold unitSols; split_ifs <;> simp
  · have hpos : 0 < q ^ 2 := lt_of_le_of_ne (sq_nonneg q) (Ne.symm (pow_ne_zero 2 hq))
    have hq1 : 1 ≤ q ^ 2 := hpos
    have ht2 := sq_nonneg t
    have hDq : (D : ℤ) * q ^ 2 ≤ 4 := by nlinarith
    have hq2 : q ^ 2 = 1 := by nlinarith
    have hD4 : (D : ℤ) ≤ 4 := by nlinarith
    have hqq : q = 1 ∨ q = -1 := by
      have : (q - 1) * (q + 1) = 0 := by linear_combination hq2
      rcases mul_eq_zero.mp this with h1 | h1
      · left; linarith
      · right; linarith
    have hD34 : D = 3 ∨ D = 4 := by omega
    rcases hD34 with rfl | rfl
    · have : (t - f) * (t + f) = 0 := by rw [hq2] at h; push_cast at h; linear_combination h
      rcases mul_eq_zero.mp this with h1 | h1
      · have : t = f := by linarith
        subst this
        rcases hqq with rfl | rfl <;> simp [unitSols]
      · have : t = -f := by linarith
        subst this
        rcases hqq with rfl | rfl <;> simp [unitSols]
    · have : t ^ 2 = 0 := by rw [hq2] at h; push_cast at h; linear_combination h
      have : t = 0 := pow_eq_zero_iff two_ne_zero |>.mp this
      subst this
      rcases hqq with rfl | rfl <;> simp [unitSols]

/-- The element `((t − q s) + 2 q α)/(2 f)`. -/
noncomputable def phi (α : ℍ[ℚ, a, b]) (s : ℤ) (f : ℕ) (x : ℤ × ℤ) : ℍ[ℚ, a, b] :=
  (((x.1 : ℚ) - x.2 * s) / (2 * f)) • (1 : ℍ[ℚ, a, b]) + ((2 * (x.2 : ℚ)) / (2 * f)) • α

theorem phi_injective {α : ℍ[ℚ, a, b]} (hα : NonScalar α) (s : ℤ) {f : ℕ} (hf : 0 < f) :
    Function.Injective (phi α s f) := by
  rintro ⟨t, q⟩ ⟨t', q'⟩ h
  simp only [phi] at h
  obtain ⟨h1, h2⟩ := lin_inj hα h
  have h2f : (2 * (f : ℚ)) ≠ 0 := by positivity
  rw [div_left_inj' h2f] at h1 h2
  have hq : q = q' := by exact_mod_cast (by linarith : (q : ℚ) = q')
  subst hq
  have ht : t = t' := by exact_mod_cast (by linarith : (t : ℚ) = t')
  rw [ht]

theorem nrd_frac {F : ℚ} (hF : F ≠ 0) (X Y s m : ℚ) :
    (X / F) ^ 2 + X / F * (Y / F) * s + (Y / F) ^ 2 * m = (X ^ 2 + X * Y * s + Y ^ 2 * m) / F ^ 2 := by
  field_simp; try ring

theorem card_stab (ha : a < 0) (hb : b < 0) {O : Submodule ℤ ℍ[ℚ, a, b]} (hO : IsOrder O) {s m : ℤ}
    (hs : s ^ 2 < 4 * m) {α : ℍ[ℚ, a, b]} (hαO : α ∈ O) (hα : IsQuadraticDatum s m α) {f : ℕ} (hf : 0 < f)
    (hc : HasEmbeddingConductor O α f) :
    f ∈ conductorsOf (4 * m - s ^ 2).toNat ∧
      Nat.card {v : ℍ[ℚ, a, b] // IsUnitOf O v ∧ v * α = α * v} =
        2 * RH.CMCorners.unitIndex ((4 * m - s ^ 2).toNat / (f * f)) := by
  classical
  obtain ⟨htr, hnrd⟩ := (quad_iff hs.le α).1 hα
  have hns := nonScalar_of_datum hs hα
  have hf' : (f : ℚ) ≠ 0 := by positivity
  have h2f : (2 * (f : ℚ)) ≠ 0 := by positivity
  obtain ⟨p₀, hω⟩ := exists_omega hO hαO hf hc
  obtain ⟨⟨n, hn⟩, ⟨T, hT⟩⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd hω
  have hω' : (1 / (f : ℚ)) • ((p₀ : ℚ) • (1 : ℍ[ℚ, a, b]) + α) =
      ((p₀ : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α := by module
  rw [hω', nrd_lin, htr, hnrd] at hn
  rw [hω', trd_lin, htr] at hT
  have hTi : T * f = 2 * p₀ + s := by
    have : (T : ℚ) * f = 2 * p₀ + s := by rw [hT]; field_simp; try ring
    exact_mod_cast this
  have hni : n * f ^ 2 = p₀ ^ 2 + s * p₀ + m := by
    have : (n : ℚ) * f ^ 2 = p₀ ^ 2 + s * p₀ + m := by rw [hn]; field_simp; try ring
    exact_mod_cast this
  have hND : 4 * m - s ^ 2 = (4 * n - T ^ 2) * (f : ℤ) ^ 2 := by
    linear_combination (-4) * hni + (T * f + 2 * p₀ + s) * hTi
  have hNpos : 0 < 4 * m - s ^ 2 := by linarith
  have hfz : (0 : ℤ) < (f : ℤ) ^ 2 := by positivity
  have hDpos : 0 < 4 * n - T ^ 2 := by
    by_contra h; push_neg at h; nlinarith
  obtain ⟨Dn, hDn⟩ := Int.eq_ofNat_of_zero_le hDpos.le
  have hmod : Dn % 4 = 0 ∨ Dn % 4 = 3 := by
    obtain ⟨j, hj | hj⟩ := Int.even_or_odd' T
    · left
      have : (Dn : ℤ) = 4 * (n - j ^ 2) := by rw [← hDn, hj]; ring
      generalize n - j ^ 2 = X at this; omega
    · right
      have : (Dn : ℤ) = 4 * (n - j ^ 2 - j) - 1 := by rw [← hDn, hj]; ring
      generalize n - j ^ 2 - j = X at this; omega
  have hDn3 : 3 ≤ Dn := by
    have : (0 : ℤ) < Dn := hDn ▸ hDpos
    omega
  have hND' : 4 * m - s ^ 2 = (Dn : ℤ) * (f : ℤ) ^ 2 := by rw [hND, hDn]
  have hNn : ((4 * m - s ^ 2).toNat : ℤ) = 4 * m - s ^ 2 := Int.toNat_of_nonneg hNpos.le
  have hNnD : (4 * m - s ^ 2).toNat = Dn * (f * f) := by
    have : ((4 * m - s ^ 2).toNat : ℤ) = ((Dn * (f * f) : ℕ) : ℤ) := by rw [hNn, hND']; push_cast; ring
    exact_mod_cast this
  have hdivD : (4 * m - s ^ 2).toNat / (f * f) = Dn := by
    rw [hNnD, Nat.mul_div_cancel _ (by positivity)]
  refine ⟨?_, ?_⟩
  · unfold conductorsOf
    rw [List.mem_filter, List.mem_range, hdivD]
    refine ⟨?_, by simp only [decide_eq_true_eq]; exact ⟨hf, ⟨Dn, by rw [hNnD, mul_comm]⟩, hmod⟩⟩
    rw [hNnD]; nlinarith
  · have hsub : ∀ v : ℍ[ℚ, a, b], (IsUnitOf O v ∧ v * α = α * v) ↔
        v ∈ (unitSols Dn (f : ℤ)).image (phi α s f) := by
      intro v
      rw [Finset.mem_image]
      constructor
      · rintro ⟨hu, hcomm⟩
        obtain ⟨hvO, hv1⟩ := (isUnitOf_iff ha hb hO v).1 hu
        obtain ⟨c, e, hce⟩ := mem_span_of_comm ha hb hns hcomm
        obtain ⟨p, q, hpq⟩ := hc.1 v hvO ⟨c, e, hce⟩
        have hv : v = (((2 * p : ℤ) : ℚ) / (2 * f)) • (1 : ℍ[ℚ, a, b]) + ((2 * (q : ℚ)) / (2 * f)) • α := by
          have := congrArg (fun y => (1 / (f : ℚ)) • y) hpq
          simp only [smul_smul, one_div, inv_mul_cancel₀ hf', one_smul] at this
          rw [this, smul_add, smul_smul, smul_smul]
          apply lin_congr <;> (push_cast; field_simp; try ring)
        refine ⟨(2 * p + q * s, q), mem_unitSols_of_eq hDn3 (by exact_mod_cast hf) ?_, ?_⟩
        · rw [hv, nrd_lin, htr, hnrd, nrd_frac h2f, div_eq_one_iff_eq (pow_ne_zero 2 h2f)] at hv1
          have keyQ : (((2 * p) ^ 2 + (2 * p) * (2 * q) * s + (2 * q) ^ 2 * m : ℤ) : ℚ) =
              (((2 * (f : ℤ)) ^ 2 : ℤ) : ℚ) := by
            push_cast; push_cast at hv1; linear_combination hv1
          have keyZ := Int.cast_injective keyQ
          linear_combination keyZ - q ^ 2 * hND'
        · rw [hv]; unfold phi; apply lin_congr <;> (push_cast; ring)
      · rintro ⟨⟨t, q⟩, hx, rfl⟩
        have heq := eq_of_mem_unitSols hx
        obtain ⟨k, hk⟩ : ∃ k : ℤ, t - q * T * f = 2 * f * k := by
          unfold unitSols at hx
          split_ifs at hx with h3 h4
          · obtain ⟨j, hj⟩ : ∃ j, T = 2 * j + 1 := by
              obtain ⟨j, hj | hj⟩ := Int.even_or_odd' T
              · exfalso
                have : (4 : ℤ) * (n - j ^ 2) = 3 := by
                  rw [h3] at hDn; rw [hj] at hDn; push_cast at hDn; linear_combination hDn
                generalize n - j ^ 2 = X at this; omega
              · exact ⟨j, hj⟩
            simp at hx
            rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨1, by ring⟩
            · exact ⟨-1, by ring⟩
            · exact ⟨-j, by rw [hj]; ring⟩
            · exact ⟨-j - 1, by rw [hj]; ring⟩
            · exact ⟨j + 1, by rw [hj]; ring⟩
            · exact ⟨j, by rw [hj]; ring⟩
          · obtain ⟨j, hj⟩ : ∃ j, T = 2 * j := by
              obtain ⟨j, hj | hj⟩ := Int.even_or_odd' T
              · exact ⟨j, hj⟩
              · exfalso
                have : (4 : ℤ) * (n - j ^ 2 - j) = 5 := by
                  rw [h4] at hDn; rw [hj] at hDn; push_cast at hDn; linear_combination hDn
                generalize n - j ^ 2 - j = X at this; omega
            simp at hx
            rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨1, by ring⟩
            · exact ⟨-1, by ring⟩
            · exact ⟨-j, by rw [hj]; ring⟩
            · exact ⟨j, by rw [hj]; ring⟩
          · simp at hx
            rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨1, by ring⟩
            · exact ⟨-1, by ring⟩
        refine ⟨(isUnitOf_iff ha hb hO _).2 ⟨?_, ?_⟩, ?_⟩
        · have e1 : phi α s f (t, q) = ((q : ℤ) : ℚ) • (((p₀ : ℚ) / f) • (1 : ℍ[ℚ, a, b]) + (1 / (f : ℚ)) • α) +
              ((k : ℤ) : ℚ) • (1 : ℍ[ℚ, a, b]) := by
            rw [lin_smul_add]; unfold phi
            apply lin_congr
            · rw [show ((q : ℚ) * ((p₀ : ℚ) / f) + k) = (2 * q * p₀ + 2 * f * k) / (2 * f) by field_simp; try ring]
              rw [div_left_inj' h2f]
              have hkq : (t : ℚ) - q * T * f = 2 * f * k := by exact_mod_cast hk
              have hTq : (T : ℚ) * f = 2 * p₀ + s := by exact_mod_cast hTi
              linear_combination hkq + q * hTq
            · simp only; ring
          rw [e1, ← hω']
          exact O.add_mem (intCast_smul_mem hω q) (intCast_smul_mem hO.one_mem k)
        · unfold phi
          rw [nrd_lin, htr, hnrd, nrd_frac h2f, div_eq_one_iff_eq (pow_ne_zero 2 h2f)]
          have heqQ : (t : ℚ) ^ 2 + Dn * f ^ 2 * q ^ 2 = 4 * f ^ 2 := by exact_mod_cast heq
          have hNDq : (4 * m - s ^ 2 : ℚ) = Dn * f ^ 2 := by exact_mod_cast hND'
          simp only
          linear_combination heqQ + q ^ 2 * hNDq
        · unfold phi; exact lin_comm _ _ _
    rw [Nat.card_congr (Equiv.subtypeEquivRight hsub), Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_image_of_injective _ (phi_injective hns s hf), card_unitSols Dn (by exact_mod_cast hf), hdivD]

/-! ## The statements -/

end PartB

open PartB

variable {a b : ℚ}

/-- **B1. Norm `m` sorted by trace.** -/
theorem normCount_eq_sum_trace (ha : a < 0) (hb : b < 0) (O : Submodule ℤ ℍ[ℚ, a, b]) (hO : IsOrder O)
    (m : ℕ) (hm : 0 < m) :
    Nat.card {γ : ℍ[ℚ, a, b] // γ ∈ O ∧ nrd γ = (m : ℚ)} =
      ((RH.CMCorners.traceRange m).map fun s => Nat.card (EmbeddingDatum O s (m : ℤ))).sum := by
  classical
  set T := (RH.CMCorners.traceRange m).toFinset with hT
  have memT : ∀ s : ℤ, s ∈ T ↔ s ^ 2 ≤ 4 * (m : ℤ) := fun s => by
    rw [hT, List.mem_toFinset, RH.CMCorners.mem_traceRange]
  haveI : ∀ s : T, Finite (EmbeddingDatum O (s : ℤ) (m : ℤ)) :=
    fun s => finite_embeddingDatum ha hb hO ((memT s).1 s.2)
  let g : (Σ s : T, EmbeddingDatum O (s : ℤ) (m : ℤ)) → {γ : ℍ[ℚ, a, b] // γ ∈ O ∧ nrd γ = (m : ℚ)} :=
    fun x => ⟨x.2.1, x.2.2.1, by
      have := ((quad_iff ((memT x.1).1 x.1.2) x.2.1).1 x.2.2.2).2
      simpa using this⟩
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨⟨s, hs⟩, ⟨α, hαO, hα⟩⟩ ⟨⟨s', hs'⟩, ⟨α', hαO', hα'⟩⟩ h
      have hαα : α = α' := congrArg Subtype.val h
      subst hαα
      have e1 := ((quad_iff ((memT s).1 hs) α).1 hα).1
      have e2 := ((quad_iff ((memT s').1 hs') α).1 hα').1
      have : s = s' := by exact_mod_cast e1.symm.trans e2
      subst this
      rfl
    · rintro ⟨γ, hγO, hγ⟩
      obtain ⟨-, ⟨t, ht⟩⟩ := hO.exists_intCast_eq_nrd_and_exists_intCast_eq_trd hγO
      have htT : t ∈ T := by
        rw [memT]
        have h1 := re_sq_le_nrd ha hb γ
        rw [hγ] at h1
        have : (t : ℚ) ^ 2 ≤ 4 * m := by rw [ht, trd_eq]; nlinarith
        exact_mod_cast this
      exact ⟨⟨⟨t, htT⟩, mkDatum γ hγO ((quad_iff ((memT t).1 htT) γ).2 ⟨ht.symm, by simpa using hγ⟩)⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_sigma,
    Finset.sum_coe_sort T (fun s => Nat.card (EmbeddingDatum O s (m : ℤ))), hT,
    List.sum_toFinset _ (RH.CMCorners.nodup_traceRange m)]

/-- **B2. The scalar traces.** At `s² = 4m` the only datum is `s/2`. -/
theorem card_embeddingDatum_scalar (ha : a < 0) (hb : b < 0) (O : Submodule ℤ ℍ[ℚ, a, b]) (hO : IsOrder O)
    (s : ℤ) (m : ℕ) (hs : s ^ 2 = 4 * (m : ℤ)) :
    Nat.card (EmbeddingDatum O s (m : ℤ)) = 1 := by
  have hs' : s ^ 2 ≤ 4 * (m : ℤ) := hs.le
  obtain ⟨k, hk⟩ := int_of_sq_eq_four_mul hs
  have hkm : k ^ 2 = (m : ℤ) := by
    have : 4 * k ^ 2 = 4 * (m : ℤ) := by rw [← hs, hk]; ring
    linarith
  have key : ∀ γ : ℍ[ℚ, a, b], IsQuadraticDatum s (m : ℤ) γ → γ = (k : ℚ) • (1 : ℍ[ℚ, a, b]) := by
    intro γ hγ
    obtain ⟨ht, hn⟩ := (quad_iff hs' γ).1 hγ
    rw [trd_eq] at ht
    have hsk : (s : ℚ) = 2 * k := by exact_mod_cast hk
    have hre : γ.re = k := by linarith
    have hkmq : (k : ℚ) ^ 2 = m := by exact_mod_cast hkm
    rw [RH.CdBalance.nrd_eq_def, hre] at hn
    obtain ⟨p1, p2, p3⟩ := nrd_parts ha hb γ
    have z1 : (-a) * γ.imI ^ 2 = 0 := by push_cast at hn; linarith
    have z2 : (-b) * γ.imJ ^ 2 = 0 := by push_cast at hn; linarith
    have z3 : (a * b) * γ.imK ^ 2 = 0 := by push_cast at hn; linarith
    have w1 := pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp z1).resolve_left (by linarith))
    have w2 := pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp z2).resolve_left (by linarith))
    have w3 := pow_eq_zero_iff two_ne_zero |>.mp
      ((mul_eq_zero.mp z3).resolve_left (mul_pos_of_neg_of_neg ha hb).ne')
    ext
    · simp [hre]
    · simp [w1]
    · simp [w2]
    · simp [w3]
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => ?_⟩, ⟨mkDatum ((k : ℚ) • (1 : ℍ[ℚ, a, b])) (intCast_smul_mem hO.one_mem k)
    ((quad_iff hs' _).2 ⟨?_, ?_⟩)⟩⟩
  · obtain ⟨α, hαO, hα⟩ := x
    obtain ⟨β, hβO, hβ⟩ := y
    exact Subtype.ext ((key α hα).trans (key β hβ).symm)
  · rw [trd_smul_one]; exact_mod_cast hk.symm
  · rw [nrd_smul_one]; exact_mod_cast hkm

/-- **B3. The optimal embeddings by conductor, with orbit–stabilizer.** For `s² < 4m`, `N = 4m − s²`. -/
theorem card_embeddingDatum_div_units (ha : a < 0) (hb : b < 0) (O : Submodule ℤ ℍ[ℚ, a, b]) (hO : IsOrder O)
    (s : ℤ) (m : ℕ) (hs : s ^ 2 < 4 * (m : ℤ)) :
    (Nat.card (EmbeddingDatum O s (m : ℤ)) : ℚ) / unitCount O =
      ((conductorsOf (4 * (m : ℤ) - s ^ 2).toNat).map fun f =>
        (condEmbeddingCount O s (m : ℤ) f : ℚ) /
          (2 * RH.CMCorners.unitIndex ((4 * (m : ℤ) - s ^ 2).toNat / (f * f)))).sum := by
  classical
  haveI : Fact (IsOrder O) := ⟨hO⟩
  set N := (4 * (m : ℤ) - s ^ 2).toNat with hN
  set F := (conductorsOf N).toFinset with hF
  have hposF : ∀ f ∈ F, 0 < f := fun f hf => by
    rw [hF, List.mem_toFinset] at hf
    unfold conductorsOf at hf
    rw [List.mem_filter] at hf
    simp only [decide_eq_true_eq] at hf
    exact hf.2.1
  haveI := finite_embeddingDatum ha hb hO hs.le
  haveI : ∀ f : ℕ, Finite (CondData O s (m : ℤ) f) := fun f =>
    Finite.of_injective (fun x : CondData O s (m : ℤ) f => (mkDatum (O := O) x.1 x.2.1 x.2.2.1 :
      EmbeddingDatum O s (m : ℤ)))
      (fun x y h => Subtype.ext (congrArg (fun d : EmbeddingDatum O s (m : ℤ) => d.1) h))
  let g : (Σ f : F, CondData O s (m : ℤ) f) → EmbeddingDatum O s (m : ℤ) :=
    fun x => mkDatum x.2.1 x.2.2.1 x.2.2.2.1
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨⟨f, hf⟩, ⟨α, hαO, hα, hc⟩⟩ ⟨⟨f', hf'⟩, ⟨α', hαO', hα', hc'⟩⟩ h
      have hαα : α = α' := congrArg (fun d : EmbeddingDatum O s (m : ℤ) => d.1) h
      subst hαα
      have : f = f' := cond_unique (hposF f hf) (hposF f' hf') hc hc'
      subst this
      rfl
    · intro d
      obtain ⟨f, hf0, hc⟩ := exists_conductor hO hs d.2.2
      have hfF : f ∈ F := by
        rw [hF, List.mem_toFinset]
        exact (card_stab ha hb hO hs d.2.1 d.2.2 hf0 hc).1
      exact ⟨⟨⟨f, hfF⟩, ⟨d.1, d.2.1, d.2.2, hc⟩⟩, rfl⟩
  have hdec : Nat.card (EmbeddingDatum O s (m : ℤ)) = ∑ f ∈ F, Nat.card (CondData O s (m : ℤ) f) := by
    rw [← Nat.card_congr (Equiv.ofBijective g hg), Nat.card_sigma,
      Finset.sum_coe_sort F (fun f => Nat.card (CondData O s (m : ℤ) f))]
  haveI : Finite {u : ℍ[ℚ, a, b] // IsUnitOf O u} := PartA.finite_units ha hb hO
  haveI : Finite (unitGroup O) := Finite.of_equiv _ (unitGroupEquiv O).symm
  have hUpos : (0 : ℚ) < unitCount O := by exact_mod_cast PartA.unitCount_pos' ha hb hO
  have hper : ∀ f ∈ F, (Nat.card (CondData O s (m : ℤ) f) : ℚ) / unitCount O =
      (condEmbeddingCount O s (m : ℤ) f : ℚ) / (2 * RH.CMCorners.unitIndex (N / (f * f))) := by
    intro f hfF
    have hk : ∀ x : CondData O s (m : ℤ) f,
        Nat.card (MulAction.stabilizer (unitGroup O) x) = 2 * RH.CMCorners.unitIndex (N / (f * f)) := by
      intro x
      rw [card_stabilizer]
      exact (card_stab ha hb hO hs x.2.1 x.2.2.1 (hposF f hfF) x.2.2.2).2
    have key := card_mul_stab _ hk
    rw [card_orbits_eq] at key
    have hu : (0 : ℚ) < 2 * RH.CMCorners.unitIndex (N / (f * f)) := by
      unfold RH.CMCorners.unitIndex; split_ifs <;> norm_num
    rw [div_eq_div_iff hUpos.ne' hu.ne', unitCount_eq_card O]
    exact_mod_cast key
  rw [hdec, Nat.cast_sum, Finset.sum_div, ← List.sum_toFinset _ (show (conductorsOf N).Nodup from List.nodup_range.filter _)]
  exact Finset.sum_congr rfl hper

/-- **B4. The tree's class weight is half the units.** -/
theorem two_mul_classWeight (ha : a < 0) (hb : b < 0) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
    (i : ClassSet (Submodule.finiteIdeleStabilizer Λ)) :
    2 * ((classWeight (Submodule.finiteIdeleStabilizer Λ) Λ i : ℕ)) = unitCount (Submodule.conjByFiniteIdele Λ i.out) := by
  have hO' := QuaternionAlgebra.IsOrder.conjByFiniteIdele Λ hΛ i.out
  obtain ⟨k, hk⟩ := even_unitCount ha hb hO'
  have hpos := PartA.unitCount_pos' ha hb hO'
  show 2 * ((Nat.toPNat' (unitCount (Submodule.conjByFiniteIdele Λ i.out) / 2) : ℕ)) = _
  rw [Nat.toPNat'_coe, hk]
  have : 0 < k + k := hk ▸ hpos
  split_ifs <;> omega

/-- **B5. The norm-one elements are the units**, so `Tr B(1) = h`. -/
theorem normCount_one (ha : a < 0) (hb : b < 0) (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
    (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    normCount Λ x 1 = unitCount (Submodule.conjByFiniteIdele Λ x) := by
  have hO' := QuaternionAlgebra.IsOrder.conjByFiniteIdele Λ hΛ x
  unfold normCount unitCount
  refine Nat.card_congr (Equiv.subtypeEquivRight fun γ => ?_)
  rw [isUnitOf_iff ha hb hO' γ, Nat.cast_one]

/-- **B6. An order of a definite algebra has finitely many units, and at least `±1`.** -/
theorem unitCount_pos (ha : a < 0) (hb : b < 0) (O : Submodule ℤ ℍ[ℚ, a, b]) (hO : IsOrder O) :
    0 < unitCount O :=
  PartA.unitCount_pos' ha hb hO

/-- The left orders `O_x` are orders (for the assembly): FLT's `IsOrder.conjByFiniteIdele`. -/
theorem isOrder_conjByFiniteIdele (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsOrder Λ)
    (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : IsOrder (Submodule.conjByFiniteIdele Λ x) :=
  QuaternionAlgebra.IsOrder.conjByFiniteIdele Λ hΛ x

end RH.EichlerTrace

