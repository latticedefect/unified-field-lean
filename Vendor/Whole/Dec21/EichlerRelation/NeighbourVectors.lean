import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka

/-!
# The vectors of a Kneser neighbour, at every norm

For a Kneser step `K` at `p` (`RH.AbsoluteShtuka.KneserData`: an even lattice `L`, `v ∈ L` with `B(v, v) ∈ 2p²ℤ`,
the neighbour `L' = M + ℤ·(v/p)`, `M = {x ∈ L : B(x, v) ∈ pℤ}`):
- a vector `w` of even norm lies in `L'` iff it is old (`w ∈ L`, `B(w, v) ∈ pℤ`) or new (`w ∉ L`, `pw ∈ pL + ℤv`)
  (`mem_L'_even_iff`);
- every `z = k v + p y` with `y ∈ L`, `p ∤ k` and `B(z, z) = 2p²c` gives `z/p ∈ L'` (`lift_mem_L'`), and then `y ∈ M`
  (`mem_M_of_lift`);
- a `g`-tuple lies in `L'` iff each entry does (`tuple_mem_L'_iff`).

Why it is here: it is the vector-level step of Eichler's commutation relation between Kneser's operator `T_p` on a
genus of even unimodular lattices and the Hecke operators on their theta series. Summed over the isotropic lines of
`L/pL`, a configuration of `g` vectors of a neighbour with Gram matrix `T` is either a configuration of `L` orthogonal to
the line mod `p` (old) or `1/p` times a configuration of `L` with Gram `p²T` lying on the line mod `p` (new). In degree
`g = 4` this is the relation the rank-16 node `RH.GluedGenus.CountCL` needs: `E8 ⊕ E8` and `D16⁺` share every theta
coefficient of degree `≤ 3` and first differ in degree 4.
-/

set_option autoImplicit false

namespace RH.EichlerRelation

open RH.AbsoluteShtuka

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V} (K : KneserData B)

theorem zsmul_cancel {x y : V} (h : (K.p : ℤ) • x = (K.p : ℤ) • y) : x = y := by
  rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ] at h
  exact smul_right_injective V (by exact_mod_cast K.p_ne_zero) h

/-- If `z = k v + p y` with `y ∈ L` has norm `2p²c` and `p ∤ k`, then `y ∈ M`. -/
theorem mem_M_of_lift {y : V} (hy : y ∈ K.L) {k c : ℤ} (hk : ¬ (K.p : ℤ) ∣ k)
    (hz : B (k • K.v + (K.p : ℤ) • y) (k • K.v + (K.p : ℤ) • y) = 2 * (K.p : ℚ) ^ 2 * c) : y ∈ K.M := by
  obtain ⟨z1, hz1⟩ := K.even y hy
  obtain ⟨z0, hz0⟩ := K.hvv
  obtain ⟨z2, hz2⟩ := K.integral y hy K.v K.hv
  simp only [← Int.cast_smul_eq_zsmul ℚ, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hz1, hz0, hz2, K.symm K.v y] at hz
  have hp0 : (K.p : ℚ) ≠ 0 := K.p_ne_zero
  have hkey : ((k * z2 : ℤ) : ℚ) = ((K.p * (c - z1 - k ^ 2 * z0) : ℤ) : ℚ) := by
    push_cast
    have : (K.p : ℚ) * (2 * (k * z2 - K.p * (c - z1 - k ^ 2 * z0))) = 0 := by linear_combination hz
    have h2 := (mul_eq_zero.mp this).resolve_left hp0
    linear_combination h2 / 2
  have hdiv : (K.p : ℤ) ∣ k * z2 := ⟨_, by exact_mod_cast hkey⟩
  rcases Int.Prime.dvd_mul' K.hp hdiv with hpk | ⟨j, hj⟩
  · exact absurd hpk hk
  · exact ⟨hy, j, by rw [hz2, hj]; push_cast; ring⟩

/-- `(k v + p y)/p = y + k (v/p)`. -/
theorem div_eq (y : V) (k : ℤ) : (K.p : ℚ)⁻¹ • (k • K.v + (K.p : ℤ) • y) = y + k • K.w := by
  have hp : (K.p : ℚ)⁻¹ * (K.p : ℚ) = 1 := inv_mul_cancel₀ K.p_ne_zero
  rw [KneserData.w]
  simp only [← Int.cast_smul_eq_zsmul ℚ, smul_add, smul_smul, Int.cast_natCast, hp, one_smul]
  rw [mul_comm, add_comm]

/-- **A new vector.** If `z = k v + p y` with `y ∈ L` has norm `2p²c` and `p ∤ k`, then `z/p ∈ L'`. -/
theorem lift_mem_L' {y : V} (hy : y ∈ K.L) {k c : ℤ} (hk : ¬ (K.p : ℤ) ∣ k)
    (hz : B (k • K.v + (K.p : ℤ) • y) (k • K.v + (K.p : ℤ) • y) = 2 * (K.p : ℚ) ^ 2 * c) :
    (K.p : ℚ)⁻¹ • (k • K.v + (K.p : ℤ) • y) ∈ K.L' := by
  rw [div_eq K y k]
  exact K.mem_L'_iff.mpr ⟨y, mem_M_of_lift K hy hk hz, k, rfl⟩

/-- **The vectors of a Kneser neighbour.** A vector of even norm lies in `L'` iff it is old (`w ∈ L`, `B(w, v) ∈ pℤ`)
or new (`w ∉ L`, `pw ∈ pL + ℤv`). -/
theorem mem_L'_even_iff {w : V} {c : ℤ} (hw : B w w = 2 * c) :
    w ∈ K.L' ↔ (w ∈ K.L ∧ ∃ z : ℤ, B w K.v = K.p * z) ∨
      (w ∉ K.L ∧ ∃ m ∈ K.L, ∃ k : ℤ, (K.p : ℤ) • w = (K.p : ℤ) • m + k • K.v) := by
  constructor
  · intro hw'
    by_cases hL : w ∈ K.L
    · left
      have hM : w ∈ K.M := by rw [← K.inf_eq]; exact AddSubgroup.mem_inf.mpr ⟨hL, hw'⟩
      exact ⟨hL, hM.2⟩
    · right
      obtain ⟨m, hm, k, rfl⟩ := K.mem_L'_iff.mp hw'
      refine ⟨hL, m, K.M_le_L hm, k, ?_⟩
      rw [smul_add, smul_smul, K.zsmul_w]
  · rintro (⟨hL, z, hz⟩ | ⟨hL, m, hm, k, hk⟩)
    · exact K.M_le_L' ⟨hL, z, hz⟩
    · have hpk : ¬ (K.p : ℤ) ∣ k := by
        rintro ⟨j, rfl⟩
        apply hL
        have : w = m + j • K.v := by
          refine zsmul_cancel K ?_
          rw [hk, smul_add, smul_smul]
        rw [this]
        exact K.L.add_mem hm (K.L.zsmul_mem K.hv j)
      have hzw : k • K.v + (K.p : ℤ) • m = (K.p : ℤ) • w := by rw [hk, add_comm]
      have hnorm : B (k • K.v + (K.p : ℤ) • m) (k • K.v + (K.p : ℤ) • m) = 2 * (K.p : ℚ) ^ 2 * c := by
        rw [hzw, ← Int.cast_smul_eq_zsmul ℚ]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hw]
        push_cast
        ring
      have hmem := lift_mem_L' K hm hpk hnorm
      rw [hzw, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, inv_mul_cancel₀ K.p_ne_zero,
        one_smul] at hmem
      exact hmem

/-- A `g`-tuple lies in `L'` iff each of its vectors is old or new. -/
theorem tuple_mem_L'_iff {g : ℕ} (x : Fin g → V) (hx : ∀ i, ∃ c : ℤ, B (x i) (x i) = 2 * c) :
    (∀ i, x i ∈ K.L') ↔ ∀ i, (x i ∈ K.L ∧ ∃ z : ℤ, B (x i) K.v = K.p * z) ∨
      (x i ∉ K.L ∧ ∃ m ∈ K.L, ∃ k : ℤ, (K.p : ℤ) • x i = (K.p : ℤ) • m + k • K.v) := by
  refine forall_congr' fun i => ?_
  obtain ⟨c, hc⟩ := hx i
  exact mem_L'_even_iff K hc

end RH.EichlerRelation
