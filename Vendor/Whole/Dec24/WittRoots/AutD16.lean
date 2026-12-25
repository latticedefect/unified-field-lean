import Mathlib
import Vendor.Whole.Dec24.WittRoots.RealInterface

/-!
# `|Aut(D16⁺)| = 2¹⁵ · 16!`, and `D16⁺` is not `E8 ⊕ E8`, over `ℝ`

The two targets of `RealInterface.lean` taken here: `autD16 : AutD16` and `notIsoR : NotIsoR`, for the real points
`d16R`, `e8e8R` of `RH.D16Rung.latA RH.CodeLadder.d16Gen` and `RH.D16Rung.latA RH.D16Rung.H2`.

Found in the tree and used by name: `RH.CodeLadder.d16Gen` and `RH.CodeLadder.d16_even_unimodular` (Construction A of
`d₁₆⁺` is its own dual, `Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean`); `RH.D16Rung.mem_rowCode`, `redN_toQ_mem`,
`redN_apply'`, and for the non-isometry `rootsOf`, `ham_le_closure_roots` (the roots of `E8 ⊕ E8` generate it),
`d16_roots_le` (those of `D16⁺` lie in Construction A of the seven tetrads), `glue`, `glue_mem`, `glue_not_mem`
(`Vendor/Whole/Dec24/D16Rung/D16Neighbour.lean`, the rational `d16_not_e8e8`, lifted here to `ℝ`);
`RH.D16Rung.two_smul_mem` (`KneserCount.lean`), `RH.D16Rung.mem_latA`, `toQ_apply` (`Neighbours.lean`). The tree's
`RH.D16Rung.aut_ratio` (`Reciprocity.lean`) fixes only the ratio `|Aut E| : |Aut D|`, and the orders `2¹⁵ · 16!` in
`RH.GluedGenus` (`Definitions/Def_U64_GluedGenus.lean`), `RH.ShtukaMassLaw.aut16` and `RH.ExchangeCoupling.autD` are
cited numbers; this file proves the second one.

* **The frame** (`Fm`, `Cf`, `Bf`, `Cl`): `f_{2a} = e_{2a} + e_{2a+1}`, `f_{2a+1} = e_{2a} − e_{2a+1}` are orthogonal of norm
  `2` (`Fm_mul_T`, `FmT_mul`, kernel checks). In the coordinates `c = Cf v = (v · fᵢ / 2)ᵢ`, `d16R` is the standard
  `D16⁺ = D16 ∪ (D16 + ½𝟙)` (`mem_iff`, the predicate `DP`): one way by two linear functionals that vanish on the rows of
  `d₁₆⁺` (`Fm2_rows`, `gen_ev`), the other by self-duality (`mem_of_dual`, from `d16_even_unimodular`) and the integrality of
  `D16⁺` (`DP_dot`).
* **The isometries are even signed permutations** (`signed_of`): an isometry permutes the roots (`IsRt`: `DP`, norm `2`), so
  it permutes the vectors of norm `1` with integral products against all roots (`InT`), and these are exactly `±eᵢ`
  (`single_InT`, `InT_eq`). The spinor `½𝟙` then forces an even number of signs (`four_dvd_iff`: `4 ∣ Σ εᵢ ↔ ∏ εᵢ = 1`).
* **Every even signed permutation is one** (`DP_S`, `Phi_map`), and the map `(σ, ε) ↦ Cf⁻¹ ∘ S σ ε ∘ Cf` is a bijection
  from `Perm (Fin 16) × {ε // ∏ ε = 1}` onto the isometry group (`Phi_injective`, `Phi_surj`), whose order is
  `16! · 2¹⁵` (`card_dom`).
* **`notIsoR`**: `d16_not_e8e8` over `ℝ`; the roots of `e8e8R` generate it, those of `d16R` miss the glue vector.
* `autCard_eq_of_isometricD`: isometric lattices have isometry groups of the same order (conjugation).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace RH.WittRoots

open Matrix

namespace D16Aut

open RH.OpenAIERH.Tensor

/-! ## 1. The frame `f` of `D16⁺` -/

/-- Row `i` is `fᵢ`: `f_{2a} = e_{2a} + e_{2a+1}`, `f_{2a+1} = e_{2a} − e_{2a+1}`. -/
def Fm : Matrix (Fin 16) (Fin 16) ℤ :=
  Matrix.of fun i j => if j.val / 2 = i.val / 2 then (if i.val % 2 = 1 ∧ j.val % 2 = 1 then -1 else 1) else 0

theorem Fm_mul_T : Fm * Fmᵀ = (2 : ℤ) • 1 := by decide +kernel

theorem FmT_mul : Fmᵀ * Fm = (2 : ℤ) • 1 := by decide +kernel

/-- `Fm` over `ℝ`. -/
noncomputable def FR : Matrix (Fin 16) (Fin 16) ℝ := Fm.map (Int.castRingHom ℝ)

theorem FR_apply (i j : Fin 16) : FR i j = (Fm i j : ℝ) := rfl

theorem two_smul_one_map :
    ((2 : ℤ) • (1 : Matrix (Fin 16) (Fin 16) ℤ)).map (Int.castRingHom ℝ) = (2 : ℝ) • 1 := by
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem FR_mul_T : FR * FRᵀ = (2 : ℝ) • 1 := by
  rw [FR, ← Matrix.transpose_map, ← Matrix.map_mul, Fm_mul_T, two_smul_one_map]

theorem FRT_mul : FRᵀ * FR = (2 : ℝ) • 1 := by
  rw [FR, ← Matrix.transpose_map, ← Matrix.map_mul, FmT_mul, two_smul_one_map]

/-- The coordinates in the frame: `Cf v = (v · fᵢ / 2)ᵢ`. -/
noncomputable def Cf (v : Fin 16 → ℝ) : Fin 16 → ℝ := (1 / 2 : ℝ) • (FR *ᵥ v)

/-- Back from the coordinates: `Bf c = Σ cᵢ fᵢ`. -/
noncomputable def Bf (c : Fin 16 → ℝ) : Fin 16 → ℝ := c ᵥ* FR

theorem Cf_Bf (c : Fin 16 → ℝ) : Cf (Bf c) = c := by
  rw [Cf, Bf, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, FR_mul_T, Matrix.smul_mulVec, Matrix.one_mulVec,
    smul_smul]
  norm_num

theorem Bf_Cf (v : Fin 16 → ℝ) : Bf (Cf v) = v := by
  rw [Cf, Bf, Matrix.smul_vecMul, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, FRT_mul, Matrix.vecMul_smul,
    Matrix.vecMul_one, smul_smul]
  norm_num

theorem Bf_dot (c z : Fin 16 → ℝ) : Bf c ⬝ᵥ z = 2 * (c ⬝ᵥ Cf z) := by
  rw [Bf, Cf, ← Matrix.dotProduct_mulVec, dotProduct_smul, smul_eq_mul]
  ring

theorem Bf_Bf_dot (c d : Fin 16 → ℝ) : Bf c ⬝ᵥ Bf d = 2 * (c ⬝ᵥ d) := by
  rw [Bf_dot, Cf_Bf]

theorem Cf_dot (v w : Fin 16 → ℝ) : Cf v ⬝ᵥ Cf w = v ⬝ᵥ w / 2 := by
  have h := Bf_Bf_dot (Cf v) (Cf w)
  rw [Bf_Cf, Bf_Cf] at h
  linarith

/-- The coordinates as a linear equivalence. -/
noncomputable def Cl : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ) where
  toFun := Cf
  invFun := Bf
  map_add' x y := by simp only [Cf, Matrix.mulVec_add, smul_add]
  map_smul' r x := by
    simp only [Cf, Matrix.mulVec_smul, RingHom.id_apply]
    rw [smul_comm]
  left_inv := Bf_Cf
  right_inv := Cf_Bf

/-! ## 2. The standard `D16⁺` -/

/-- `c` is a point of `D16⁺ = D16 ∪ (D16 + ½𝟙)`: all coordinates in `ℤ` or all in `½ + ℤ`, and an even sum. -/
def DP (c : Fin 16 → ℝ) : Prop :=
  ((∃ n : Fin 16 → ℤ, ∀ i, c i = n i) ∨ (∃ n : Fin 16 → ℤ, ∀ i, c i = n i + 1 / 2)) ∧
    ∃ m : ℤ, ∑ i, c i = 2 * m

theorem sum_const_16 (a : ℝ) : ∑ _i : Fin 16, a = 16 * a := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- **`D16⁺` is integral.** -/
theorem DP_dot {c d : Fin 16 → ℝ} (hc : DP c) (hd : DP d) : ∃ n : ℤ, c ⬝ᵥ d = n := by
  obtain ⟨hc1, mc, hmc⟩ := hc
  obtain ⟨hd1, md, hmd⟩ := hd
  rcases hc1 with ⟨n, hn⟩ | ⟨n, hn⟩ <;> rcases hd1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨∑ i, n i * k i, ?_⟩
    simp [dotProduct, hn, hk]
  · have hs : ∑ i, (n i : ℝ) = 2 * mc := by rw [← hmc]; simp [hn]
    refine ⟨∑ i, n i * k i + mc, ?_⟩
    have e : c ⬝ᵥ d = ∑ i, (n i : ℝ) * k i + (1 / 2) * ∑ i, (n i : ℝ) := by
      simp only [dotProduct, hn, hk, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hs]
    push_cast
    ring
  · have hs : ∑ i, (k i : ℝ) = 2 * md := by rw [← hmd]; simp [hk]
    refine ⟨∑ i, n i * k i + md, ?_⟩
    have e : c ⬝ᵥ d = ∑ i, (n i : ℝ) * k i + (1 / 2) * ∑ i, (k i : ℝ) := by
      simp only [dotProduct, hn, hk, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hs]
    push_cast
    ring
  · have hs : ∑ i, (n i : ℝ) = 2 * mc - 8 := by
      have e : ∑ i, c i = ∑ i, (n i : ℝ) + 8 := by
        simp only [hn, Finset.sum_add_distrib, sum_const_16]
        norm_num
      linarith
    have hs' : ∑ i, (k i : ℝ) = 2 * md - 8 := by
      have e : ∑ i, d i = ∑ i, (k i : ℝ) + 8 := by
        simp only [hk, Finset.sum_add_distrib, sum_const_16]
        norm_num
      linarith
    refine ⟨∑ i, n i * k i + mc + md - 4, ?_⟩
    have e : c ⬝ᵥ d =
        ∑ i, (n i : ℝ) * k i + (1 / 2) * ∑ i, (n i : ℝ) + (1 / 2) * ∑ i, (k i : ℝ) + ∑ _i : Fin 16, (1 / 4 : ℝ) := by
      simp only [dotProduct, hn, hk, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hs, hs', sum_const_16]
    push_cast
    ring

/-! ## 3. `d16R` in the coordinates of the frame is `D16⁺` -/

theorem mem_d16R {v : Fin 16 → ℝ} :
    v ∈ d16R ↔ ∃ y ∈ constrA RH.CodeLadder.d16Gen, v = fun i => (y i : ℝ) := by
  simp only [d16R, AddSubgroup.mem_map, RH.D16Rung.mem_latA]
  constructor
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, funext fun i => by simp [realOf_apply, RH.D16Rung.toQ_apply]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, funext fun i => by simp [realOf_apply, RH.D16Rung.toQ_apply]⟩

/-- `Fm` mod 2. -/
def Fm2 : Matrix (Fin 16) (Fin 16) (ZMod 2) := Fm.map (fun x : ℤ => (x : ZMod 2))

/-- Every word of `d₁₆⁺` has the same parity on each pair `{2a, 2a + 1}`. -/
theorem Fm2_rows : ∀ i, (Fm2 * RH.CodeLadder.d16Genᵀ) i = (Fm2 * RH.CodeLadder.d16Genᵀ) 0 := by decide +kernel

/-- The even coordinates. -/
def ev : Fin 16 → ℤ := fun j => if j.val % 2 = 0 then 1 else 0

theorem Fm_colsum : ∀ j, ∑ i, Fm i j = 2 * ev j := by decide +kernel

/-- Every word of `d₁₆⁺` has an even number of even coordinates. -/
theorem gen_ev : RH.CodeLadder.d16Gen *ᵥ (fun j => (ev j : ZMod 2)) = 0 := by decide +kernel

theorem FR_mulVec_int (y : Fin 16 → ℤ) : FR *ᵥ (fun i => (y i : ℝ)) = fun i => ((Fm *ᵥ y) i : ℝ) := by
  funext i
  simp [Matrix.mulVec, dotProduct, FR_apply]

/-- **The coordinates of a vector of `d16R` are a point of `D16⁺`.** -/
theorem DP_of_mem {v : Fin 16 → ℝ} (hv : v ∈ d16R) : DP (Cf v) := by
  obtain ⟨y, hy, rfl⟩ := mem_d16R.1 hv
  obtain ⟨a, ha⟩ := RH.D16Rung.mem_rowCode.1 (RH.D16Rung.redN_toQ_mem.1 hy)
  set u := Fm *ᵥ y with hu_def
  have hc : Cf (fun i => (y i : ℝ)) = fun i => (u i : ℝ) / 2 := by
    rw [Cf, FR_mulVec_int]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have key : ∀ i, (u i : ZMod 2) = ((Fm2 * RH.CodeLadder.d16Genᵀ) *ᵥ a) i := by
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, ha]
    simp [hu_def, Matrix.mulVec, dotProduct, Fm2, RH.D16Rung.redN_apply']
  have hpar : ∀ i, (u 0 : ZMod 2) = (u i : ZMod 2) := by
    intro i
    rw [key 0, key i]
    simp only [Matrix.mulVec]
    rw [Fm2_rows i]
  have hsumZ : ∑ i, u i = 2 * ∑ j, ev j * y j := by
    simp only [hu_def, Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, Fm_colsum]
    ring
  have hev : (2 : ℤ) ∣ ∑ j, ev j * y j := by
    have h0 : ((∑ j, ev j * y j : ℤ) : ZMod 2) = 0 := by
      have e : ((∑ j, ev j * y j : ℤ) : ZMod 2) =
          (a ᵥ* RH.CodeLadder.d16Gen) ⬝ᵥ (fun j => (ev j : ZMod 2)) := by
        rw [ha]
        simp [dotProduct, RH.D16Rung.redN_apply', mul_comm]
      rw [e, ← Matrix.dotProduct_mulVec, gen_ev, dotProduct_zero]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h0
  rw [hc]
  obtain ⟨m, hm⟩ := hev
  refine ⟨?_, m, ?_⟩
  · have ht : ∀ i, ∃ t : ℤ, u i = u 0 + 2 * t := by
      intro i
      obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (u 0) (u i) 2).1 (hpar i)
      exact ⟨t, by push_cast at ht; linarith⟩
    choose t ht using ht
    rcases Int.even_or_odd (u 0) with ⟨r, hr⟩ | ⟨r, hr⟩
    · left
      refine ⟨fun i => r + t i, fun i => ?_⟩
      show (u i : ℝ) / 2 = ((r + t i : ℤ) : ℝ)
      rw [ht i, hr]
      push_cast
      ring
    · right
      refine ⟨fun i => r + t i, fun i => ?_⟩
      show (u i : ℝ) / 2 = ((r + t i : ℤ) : ℝ) + 1 / 2
      rw [ht i, hr]
      push_cast
      ring
  · rw [← Finset.sum_div]
    have e : (∑ i, (u i : ℝ)) = 2 * (2 * m) := by
      have : ∑ i, u i = 2 * (2 * m) := by rw [hsumZ, hm]
      exact_mod_cast this
    rw [e]
    ring

/-- **`d16R` is its own dual** (from `RH.CodeLadder.d16_even_unimodular`). -/
theorem mem_of_dual {v : Fin 16 → ℝ} (h : ∀ z ∈ d16R, ∃ t : ℤ, v ⬝ᵥ z = 2 * t) : v ∈ d16R := by
  have hint : ∀ j, ∃ t : ℤ, v j = t := by
    intro j
    have hz : (fun i => (((2 : ℤ) • (Pi.single j 1 : Fin 16 → ℤ)) i : ℝ)) ∈ d16R :=
      mem_d16R.2 ⟨_, RH.D16Rung.two_smul_mem _ _, rfl⟩
    obtain ⟨t, ht⟩ := h _ hz
    refine ⟨t, ?_⟩
    have e : v ⬝ᵥ (fun i => (((2 : ℤ) • (Pi.single j 1 : Fin 16 → ℤ)) i : ℝ)) = 2 * v j := by
      simp [dotProduct, Pi.single_apply, mul_comm]
    linarith
  choose t ht using hint
  have hQ : ∀ y ∈ constrA RH.CodeLadder.d16Gen, ∃ s : ℤ,
      (fun j => (t j : ℚ)) ⬝ᵥ (fun i => (y i : ℚ)) = 2 * s := by
    intro y hy
    obtain ⟨s, hs⟩ := h _ (mem_d16R.2 ⟨y, hy, rfl⟩)
    refine ⟨s, ?_⟩
    have e1 : v ⬝ᵥ (fun i => (y i : ℝ)) = ((∑ j, t j * y j : ℤ) : ℝ) := by
      simp [dotProduct, ht]
    have e2 : ∑ j, t j * y j = 2 * s := by
      rw [e1] at hs
      exact_mod_cast hs
    simp only [dotProduct]
    exact_mod_cast e2
  obtain ⟨y, hy, hyv⟩ := ((RH.CodeLadder.d16_even_unimodular).2.2.1 (fun j => (t j : ℚ))).1 hQ
  refine mem_d16R.2 ⟨y, hy, funext fun i => ?_⟩
  have e : (t i : ℚ) = (y i : ℚ) := congrFun hyv i
  rw [ht i]
  exact_mod_cast e

/-- **A point of `D16⁺` gives a vector of `d16R`.** -/
theorem Bf_mem {c : Fin 16 → ℝ} (hc : DP c) : Bf c ∈ d16R := by
  refine mem_of_dual fun z hz => ?_
  obtain ⟨n, hn⟩ := DP_dot hc (DP_of_mem hz)
  exact ⟨n, by rw [Bf_dot, hn]⟩

/-- **`d16R` is `D16⁺` in the coordinates of the frame.** -/
theorem mem_iff {v : Fin 16 → ℝ} : v ∈ d16R ↔ DP (Cf v) :=
  ⟨DP_of_mem, fun h => Bf_Cf v ▸ Bf_mem h⟩

/-! ## 4. Signs -/

/-- A sign in `ℝ`. -/
def sg (u : ℤˣ) : ℝ := ((u : ℤ) : ℝ)

theorem sg_mul_self (u : ℤˣ) : sg u * sg u = 1 := by
  rw [sg, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem sg_ne_zero (u : ℤˣ) : sg u ≠ 0 := by
  intro h
  have := sg_mul_self u
  rw [h, zero_mul] at this
  exact zero_ne_one this

/-- `Σ εᵢ ≡ |s| − 1 + ∏ εᵢ (mod 4)` for signs `εᵢ`. -/
theorem sum_units_mod4 {ι : Type*} [DecidableEq ι] (ε : ι → ℤˣ) (s : Finset ι) :
    (4 : ℤ) ∣ ∑ i ∈ s, (ε i : ℤ) + 1 - s.card - ((∏ i ∈ s, ε i : ℤˣ) : ℤ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Units.val_mul]
    obtain ⟨k, hk⟩ := ih
    rcases Int.units_eq_one_or (ε a) with h | h <;>
      rcases Int.units_eq_one_or (∏ i ∈ s, ε i) with h' | h' <;>
      · rw [h'] at hk
        rw [h, h']
        simp only [Units.val_one, Units.val_neg] at hk ⊢
        push_cast at hk ⊢
        omega

/-- **An even number of signs is a sum divisible by 4.** -/
theorem four_dvd_iff (ε : Fin 16 → ℤˣ) : (4 : ℤ) ∣ ∑ i, (ε i : ℤ) ↔ ∏ i, ε i = 1 := by
  have h := sum_units_mod4 ε Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h
  rcases Int.units_eq_one_or (∏ i, ε i) with h' | h'
  · rw [h'] at h
    simp only [Units.val_one] at h
    exact ⟨fun _ => h', fun _ => by omega⟩
  · rw [h'] at h
    simp only [Units.val_neg, Units.val_one] at h
    refine ⟨fun h4 => ?_, fun h1 => ?_⟩
    · exfalso
      omega
    · exact absurd (h1.symm.trans h') (by decide)

/-- `Σ εᵢ xᵢ ≡ Σ xᵢ (mod 2)`. -/
theorem two_dvd_sum_sub (ε : Fin 16 → ℤˣ) (x : Fin 16 → ℤ) :
    (2 : ℤ) ∣ ∑ j, (ε j : ℤ) * x j - ∑ j, x j := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun j _ => ?_
  rcases Int.units_eq_one_or (ε j) with h | h
  · rw [h]; simp
  · rw [h]
    exact ⟨-x j, by simp only [Units.val_neg, Units.val_one]; ring⟩

/-! ## 5. Signed permutations -/

/-- The signed permutation `c ↦ (εⱼ c_{σ⁻¹ j})ⱼ`. -/
noncomputable def S (σ : Equiv.Perm (Fin 16)) (ε : Fin 16 → ℤˣ) : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ) where
  toFun c j := sg (ε j) * c (σ.symm j)
  invFun c i := sg (ε (σ i)) * c (σ i)
  map_add' c d := by
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' r c := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring
  left_inv c := by
    funext i
    simp only [Equiv.symm_apply_apply, ← mul_assoc, sg_mul_self, one_mul]
  right_inv c := by
    funext j
    simp only [Equiv.apply_symm_apply, ← mul_assoc, sg_mul_self, one_mul]

theorem S_apply (σ : Equiv.Perm (Fin 16)) (ε : Fin 16 → ℤˣ) (c : Fin 16 → ℝ) (j : Fin 16) :
    S σ ε c j = sg (ε j) * c (σ.symm j) := rfl

theorem S_symm_eq (σ : Equiv.Perm (Fin 16)) (ε : Fin 16 → ℤˣ) (c : Fin 16 → ℝ) :
    (S σ ε).symm c = S σ.symm (fun i => ε (σ i)) c := by
  funext i
  rfl

theorem S_dot (σ : Equiv.Perm (Fin 16)) (ε : Fin 16 → ℤˣ) (c d : Fin 16 → ℝ) : S σ ε c ⬝ᵥ S σ ε d = c ⬝ᵥ d := by
  simp only [dotProduct, S_apply]
  calc ∑ j, sg (ε j) * c (σ.symm j) * (sg (ε j) * d (σ.symm j)) = ∑ j, c (σ.symm j) * d (σ.symm j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show sg (ε j) * c (σ.symm j) * (sg (ε j) * d (σ.symm j)) =
          (sg (ε j) * sg (ε j)) * (c (σ.symm j) * d (σ.symm j)) by ring, sg_mul_self, one_mul]
    _ = ∑ i, c i * d i := Equiv.sum_comp σ.symm (fun i => c i * d i)

/-- **Even signed permutations preserve `D16⁺`.** -/
theorem DP_S {σ : Equiv.Perm (Fin 16)} {ε : Fin 16 → ℤˣ} (hε : ∏ i, ε i = 1) {c : Fin 16 → ℝ} (hc : DP c) :
    DP (S σ ε c) := by
  obtain ⟨hc1, m, hm⟩ := hc
  have hsum : ∑ j, c (σ.symm j) = 2 * m := by rw [Equiv.sum_comp σ.symm c, hm]
  rcases hc1 with ⟨n, hn⟩ | ⟨n, hn⟩
  · refine ⟨Or.inl ⟨fun j => (ε j : ℤ) * n (σ.symm j), fun j => by simp [S_apply, hn, sg]⟩, ?_⟩
    have hn' : ∑ j, n (σ.symm j) = 2 * m := by
      have e : ((∑ j, n (σ.symm j) : ℤ) : ℝ) = 2 * m := by rw [← hsum]; push_cast; simp [hn]
      exact_mod_cast e
    obtain ⟨k, hk⟩ := two_dvd_sum_sub ε (fun j => n (σ.symm j))
    refine ⟨m + k, ?_⟩
    have e : ∑ j, S σ ε c j = ((∑ j, (ε j : ℤ) * n (σ.symm j) : ℤ) : ℝ) := by
      simp [S_apply, hn, sg]
    have e' : ∑ j, (ε j : ℤ) * n (σ.symm j) = 2 * (m + k) := by
      linarith
    rw [e, e']
    push_cast
    ring
  · have hhalf : ∀ j, ∃ k : ℤ, S σ ε c j = k + 1 / 2 := by
      intro j
      rcases Int.units_eq_one_or (ε j) with h | h
      · exact ⟨n (σ.symm j), by rw [S_apply, hn, h, sg]; simp⟩
      · exact ⟨-n (σ.symm j) - 1, by rw [S_apply, hn, h, sg]; push_cast; ring⟩
    refine ⟨Or.inr (by choose k hk using hhalf; exact ⟨k, hk⟩), ?_⟩
    have hn' : ∑ j, (n (σ.symm j) : ℝ) = 2 * m - 8 := by
      have e : ∑ j, c (σ.symm j) = ∑ j, (n (σ.symm j) : ℝ) + 8 := by
        simp only [hn, Finset.sum_add_distrib, sum_const_16]
        norm_num
      linarith
    obtain ⟨k, hk⟩ := two_dvd_sum_sub ε (fun j => n (σ.symm j))
    obtain ⟨q, hq⟩ := (four_dvd_iff ε).2 hε
    refine ⟨m - 4 + k + q, ?_⟩
    have e : ∑ j, S σ ε c j =
        ((∑ j, (ε j : ℤ) * n (σ.symm j) : ℤ) : ℝ) + (1 / 2) * ((∑ j, (ε j : ℤ) : ℤ) : ℝ) := by
      simp only [S_apply, hn, sg]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hk' : ((∑ j, (ε j : ℤ) * n (σ.symm j) : ℤ) : ℝ) = 2 * k + ∑ j, (n (σ.symm j) : ℝ) := by
      have e2 : ∑ j, (ε j : ℤ) * n (σ.symm j) = 2 * k + ∑ j, n (σ.symm j) := by
        linarith
      rw [e2]
      push_cast
      ring
    rw [e, hk', hn', hq]
    push_cast
    ring

/-! ## 6. The vectors `±eᵢ`, intrinsically -/

/-- The roots of `D16⁺`: its vectors of norm 2. -/
def IsRt (r : Fin 16 → ℝ) : Prop := DP r ∧ r ⬝ᵥ r = 2

/-- Vectors of norm 1 with integral products against every root. -/
def InT (w : Fin 16 → ℝ) : Prop := w ⬝ᵥ w = 1 ∧ ∀ r, IsRt r → ∃ n : ℤ, w ⬝ᵥ r = n

theorem half_sq_sum (n : Fin 16 → ℤ) : 4 ≤ ∑ i, ((n i : ℝ) + 1 / 2) * ((n i : ℝ) + 1 / 2) := by
  have h : ∀ i, (1 / 4 : ℝ) ≤ ((n i : ℝ) + 1 / 2) * ((n i : ℝ) + 1 / 2) := by
    intro i
    have h0 : (0 : ℝ) ≤ (n i : ℝ) * (n i + 1) := by
      have : (0 : ℤ) ≤ n i * (n i + 1) := by
        rcases le_or_gt 0 (n i) with h | h <;> nlinarith
      exact_mod_cast this
    nlinarith
  calc (4 : ℝ) = ∑ _i : Fin 16, (1 / 4 : ℝ) := by rw [sum_const_16]; norm_num
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i

theorem int_of_isRt {r : Fin 16 → ℝ} (hr : IsRt r) : ∃ n : Fin 16 → ℤ, ∀ i, r i = n i := by
  obtain ⟨⟨h | ⟨n, hn⟩, -⟩, h2⟩ := hr
  · exact h
  · exfalso
    have h4 := half_sq_sum n
    have e : r ⬝ᵥ r = ∑ i, ((n i : ℝ) + 1 / 2) * ((n i : ℝ) + 1 / 2) := by simp only [dotProduct, hn]
    linarith

theorem single_InT (i : Fin 16) : InT (Pi.single i 1) := by
  refine ⟨by simp, fun r hr => ?_⟩
  obtain ⟨n, hn⟩ := int_of_isRt hr
  exact ⟨n i, by rw [single_dotProduct, one_mul, hn]⟩

theorem isRt_add {i j : Fin 16} (hij : i ≠ j) : IsRt (Pi.single i 1 + Pi.single j 1) := by
  refine ⟨⟨Or.inl ⟨Pi.single i 1 + Pi.single j 1, fun k => ?_⟩, 1, ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.single_apply]
    split_ifs <;> norm_num
  · norm_num [Finset.sum_add_distrib]
  · simp only [add_dotProduct, dotProduct_add, single_dotProduct, Pi.single_apply, if_neg hij, if_neg hij.symm]
    norm_num

theorem isRt_sub {i j : Fin 16} (hij : i ≠ j) : IsRt (Pi.single i 1 - Pi.single j 1) := by
  refine ⟨⟨Or.inl ⟨Pi.single i 1 - Pi.single j 1, fun k => ?_⟩, 0, ?_⟩, ?_⟩
  · simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs <;> simp
  · norm_num [Finset.sum_sub_distrib]
  · simp only [sub_dotProduct, dotProduct_sub, single_dotProduct, Pi.single_apply, if_neg hij, if_neg hij.symm]
    norm_num

theorem sq_sum_one {m : Fin 16 → ℤ} (h : ∑ j, m j * m j = 1) :
    ∃ k, (m k = 1 ∨ m k = -1) ∧ ∀ j, j ≠ k → m j = 0 := by
  have hex : ∃ k, m k ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at h
  obtain ⟨k, hk⟩ := hex
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => m j * m j) (Finset.mem_univ k)
  rw [h] at hsplit
  have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase k, m j * m j := Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hk1 : 1 ≤ m k * m k := by
    have := mul_self_pos.2 hk
    linarith [Int.add_one_le_iff.2 this]
  have hrest : ∑ j ∈ Finset.univ.erase k, m j * m j = 0 := by linarith
  have hkk : m k * m k = 1 := by linarith
  refine ⟨k, mul_self_eq_one_iff.1 hkk, fun j hj => ?_⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (m j))).1 hrest j
    (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
  exact mul_self_eq_zero.1 this

/-- **The vectors of norm 1 with integral products against every root are `±eₖ`.** -/
theorem InT_eq {w : Fin 16 → ℝ} (hw : InT w) : ∃ (k : Fin 16) (s : ℤˣ), w = sg s • Pi.single k 1 := by
  obtain ⟨h1, h⟩ := hw
  have hp : ∀ i j, i ≠ j → ∃ n : ℤ, w i + w j = n := fun i j hij => by
    obtain ⟨n, hn⟩ := h _ (isRt_add hij)
    exact ⟨n, by rw [← hn, dotProduct_add, dotProduct_single, dotProduct_single, mul_one, mul_one]⟩
  have hm : ∀ i j, i ≠ j → ∃ n : ℤ, w i - w j = n := fun i j hij => by
    obtain ⟨n, hn⟩ := h _ (isRt_sub hij)
    exact ⟨n, by rw [← hn, dotProduct_sub, dotProduct_single, dotProduct_single, mul_one, mul_one]⟩
  obtain ⟨a, ha⟩ : ∃ a : ℤ, 2 * w 0 = a := by
    obtain ⟨p, hp'⟩ := hp 0 1 (by decide)
    obtain ⟨q, hq⟩ := hm 0 1 (by decide)
    exact ⟨p + q, by push_cast; linarith⟩
  have hb : ∀ j, ∃ b : ℤ, w j = w 0 + b := fun j => by
    by_cases hj : j = 0
    · exact ⟨0, by simp [hj]⟩
    · obtain ⟨b, hb⟩ := hm j 0 hj
      exact ⟨b, by linarith⟩
  choose b hb using hb
  have hsum : ∑ j, w j * w j = 1 := h1
  rcases Int.even_or_odd a with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hw0 : w 0 = q := by
      have : (2 : ℝ) * w 0 = (q : ℝ) + q := by rw [ha, hq]; push_cast; ring
      linarith
    set m : Fin 16 → ℤ := fun j => q + b j with hm_def
    have hw' : ∀ j, w j = (m j : ℝ) := fun j => by rw [hb j, hw0, hm_def]; push_cast; ring
    have hmZ : ∑ j, m j * m j = 1 := by
      have : ((∑ j, m j * m j : ℤ) : ℝ) = 1 := by
        push_cast
        rw [← hsum]
        exact Finset.sum_congr rfl fun j _ => by rw [hw' j]
      exact_mod_cast this
    obtain ⟨k, hk, hz⟩ := sq_sum_one hmZ
    rcases hk with hk | hk
    · refine ⟨k, 1, funext fun j => ?_⟩
      by_cases hj : j = k
      · subst hj
        simp [hw', hk, sg]
      · simp [hw', hz j hj, hj]
    · refine ⟨k, -1, funext fun j => ?_⟩
      by_cases hj : j = k
      · subst hj
        simp [hw', hk, sg]
      · simp [hw', hz j hj, hj]
  · exfalso
    have hw0 : w 0 = q + 1 / 2 := by
      have : (2 : ℝ) * w 0 = 2 * (q : ℝ) + 1 := by rw [ha, hq]; push_cast; ring
      linarith
    have h4 := half_sq_sum (fun j => q + b j)
    have e : ∑ j, w j * w j = ∑ j, (((q + b j : ℤ) : ℝ) + 1 / 2) * (((q + b j : ℤ) : ℝ) + 1 / 2) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hb j, hw0]
      push_cast
      ring
    linarith

/-! ## 7. The isometries of `D16⁺` are the even signed permutations -/

/-- **An isometry of `ℝ¹⁶` preserving `D16⁺` both ways is an even signed permutation.** -/
theorem signed_of {G : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ)} {H : (Fin 16 → ℝ) → (Fin 16 → ℝ)}
    (hiso : ∀ x y, G x ⬝ᵥ G y = x ⬝ᵥ y) (hGH : ∀ c, G (H c) = c)
    (hG : ∀ c, DP c → DP (G c)) (hH : ∀ c, DP c → DP (H c)) :
    ∃ (σ : Equiv.Perm (Fin 16)) (ε : Fin 16 → ℤˣ), ∏ i, ε i = 1 ∧ ∀ c, G c = S σ ε c := by
  have hT : ∀ w, InT w → InT (G w) := by
    rintro w ⟨h1, h⟩
    refine ⟨by rw [hiso, h1], fun r hr => ?_⟩
    have hHr : IsRt (H r) := ⟨hH r hr.1, by rw [← hiso, hGH, hr.2]⟩
    obtain ⟨n, hn⟩ := h _ hHr
    exact ⟨n, by rw [← hGH r, hiso, hn]⟩
  have hsing : ∀ i, ∃ (k : Fin 16) (s : ℤˣ), G (Pi.single i 1) = sg s • Pi.single k 1 :=
    fun i => InT_eq (hT _ (single_InT i))
  choose κ s hκ using hsing
  have hinj : Function.Injective κ := by
    intro i j hij
    by_contra hne
    have h0 : G (Pi.single i 1) ⬝ᵥ G (Pi.single j 1) = 0 := by
      rw [hiso, single_dotProduct]
      simp [hne]
    rw [hκ i, hκ j, hij, smul_dotProduct, dotProduct_smul, single_dotProduct, Pi.single_eq_same, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one] at h0
    exact mul_ne_zero (sg_ne_zero _) (sg_ne_zero _) h0
  set σ : Equiv.Perm (Fin 16) := Equiv.ofBijective κ (Finite.injective_iff_bijective.1 hinj) with hσ
  have hσκ : ∀ i, σ i = κ i := fun i => rfl
  set ε : Fin 16 → ℤˣ := fun j => s (σ.symm j) with hε
  have hGS : ∀ c, G c = S σ ε c := by
    have hL : G = (S σ ε).toLinearMap := by
      refine LinearMap.pi_ext fun i x => ?_
      have hx : (Pi.single i x : Fin 16 → ℝ) = x • Pi.single i 1 := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hx, map_smul, map_smul, hκ i]
      congr 1
      funext j
      simp only [LinearEquiv.coe_coe, Pi.smul_apply, smul_eq_mul, S_apply]
      by_cases hj : j = κ i
      · subst hj
        have h1 : σ.symm (κ i) = i := by rw [← hσκ, Equiv.symm_apply_apply]
        simp [hε, h1]
      · have h1 : σ.symm j ≠ i := by
          intro h1
          apply hj
          rw [← h1, ← hσκ, Equiv.apply_symm_apply]
        simp [hj, h1]
    intro c
    rw [hL]
    rfl
  have hprod : ∏ i, ε i = 1 := by
    have hh : DP (fun _ : Fin 16 => (1 / 2 : ℝ)) := by
      refine ⟨Or.inr ⟨0, fun i => by simp⟩, 4, ?_⟩
      show ∑ _i : Fin 16, (1 / 2 : ℝ) = 2 * ((4 : ℤ) : ℝ)
      rw [sum_const_16]
      norm_num
    obtain ⟨-, m, hm⟩ := hG _ hh
    rw [hGS] at hm
    simp only [S_apply] at hm
    refine (four_dvd_iff ε).1 ⟨m, ?_⟩
    have e : ((∑ j, (ε j : ℤ) : ℤ) : ℝ) = 4 * m := by
      rw [← Finset.sum_mul] at hm
      simp only [sg] at hm
      push_cast
      linarith
    exact_mod_cast e
  exact ⟨σ, ε, hprod, hGS⟩

/-! ## 8. The isometry group of `d16R` -/

/-- The isometry group of a lattice of `ℝ¹⁶`, as in `autCard`. -/
abbrev AutSet (L : AddSubgroup (Fin 16 → ℝ)) :=
  {g : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ) //
    (∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y) ∧ L.map (g : (Fin 16 → ℝ) →+ (Fin 16 → ℝ)) = L}

theorem autCard_eq (L : AddSubgroup (Fin 16 → ℝ)) : autCard L = Nat.card (AutSet L) := rfl

theorem mem_map_iff {L : AddSubgroup (Fin 16 → ℝ)} (g : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ)) {x : Fin 16 → ℝ} :
    x ∈ L.map (g : (Fin 16 → ℝ) →+ (Fin 16 → ℝ)) ↔ g.symm x ∈ L := by
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, by simp⟩

/-- The even signed permutations. -/
abbrev Dom := Equiv.Perm (Fin 16) × {ε : Fin 16 → ℤˣ // ∏ i, ε i = 1}

/-- An even signed permutation in the coordinates of the frame. -/
noncomputable def Phi (p : Dom) : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ) :=
  Cl.trans ((S p.1 p.2.1).trans Cl.symm)

theorem Phi_apply (p : Dom) (v : Fin 16 → ℝ) : Phi p v = Bf (S p.1 p.2.1 (Cf v)) := rfl

theorem Phi_symm_apply (p : Dom) (v : Fin 16 → ℝ) : (Phi p).symm v = Bf ((S p.1 p.2.1).symm (Cf v)) := rfl

theorem Phi_dot (p : Dom) (x y : Fin 16 → ℝ) : Phi p x ⬝ᵥ Phi p y = x ⬝ᵥ y := by
  rw [Phi_apply, Phi_apply, Bf_Bf_dot, S_dot, Cf_dot]
  ring

theorem Phi_map (p : Dom) : d16R.map (Phi p : (Fin 16 → ℝ) →+ (Fin 16 → ℝ)) = d16R := by
  ext x
  rw [mem_map_iff, Phi_symm_apply, mem_iff, mem_iff, Cf_Bf]
  constructor
  · intro h
    have := DP_S (σ := p.1) (ε := p.2.1) p.2.2 h
    rwa [LinearEquiv.apply_symm_apply] at this
  · intro h
    rw [S_symm_eq]
    refine DP_S ?_ h
    rw [Equiv.prod_comp p.1 p.2.1]
    exact p.2.2

theorem Phi_injective : Function.Injective Phi := by
  rintro ⟨σ, ε, hε⟩ ⟨σ', ε', hε'⟩ h
  have hS : ∀ c, S σ ε c = S σ' ε' c := by
    intro c
    have := congrArg (fun g : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ) => Cf (g (Bf c))) h
    simpa only [Phi_apply, Cf_Bf] using this
  have hj : ∀ j, σ.symm j = σ'.symm j ∧ ε j = ε' j := by
    intro j
    have e := congrFun (hS (Pi.single (σ.symm j) 1)) j
    simp only [S_apply, Pi.single_eq_same, mul_one] at e
    by_cases hne : σ'.symm j = σ.symm j
    · rw [hne, Pi.single_eq_same, mul_one] at e
      exact ⟨hne.symm, Units.ext (by simpa [sg] using e)⟩
    · rw [Pi.single_apply, if_neg hne, mul_zero] at e
      exact absurd e (sg_ne_zero _)
  have hσ : σ = σ' := by
    have h1 : σ.symm = σ'.symm := Equiv.ext fun j => (hj j).1
    simpa using congrArg Equiv.symm h1
  subst hσ
  have hε2 : ε = ε' := funext fun j => (hj j).2
  subst hε2
  rfl

/-- `g` in the coordinates of the frame. -/
noncomputable def conjL (g : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ)) : (Fin 16 → ℝ) →ₗ[ℝ] (Fin 16 → ℝ) :=
  (Cl.symm.trans (g.trans Cl)).toLinearMap

theorem conjL_apply (g : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ)) (c : Fin 16 → ℝ) : conjL g c = Cf (g (Bf c)) := rfl

theorem Phi_surj (g : AutSet d16R) : ∃ p, Phi p = g.1 := by
  obtain ⟨g, hiso, hmap⟩ := g
  obtain ⟨σ, ε, hε, hGS⟩ := signed_of (G := conjL g) (H := fun c => Cf (g.symm (Bf c)))
    (fun x y => by rw [conjL_apply, conjL_apply, Cf_dot, hiso, Bf_Bf_dot]; ring)
    (fun c => by rw [conjL_apply, Bf_Cf, LinearEquiv.apply_symm_apply, Cf_Bf])
    (fun c hc => by
      rw [conjL_apply, ← mem_iff]
      have h1 : g (Bf c) ∈ d16R.map (g : (Fin 16 → ℝ) →+ (Fin 16 → ℝ)) :=
        AddSubgroup.mem_map_of_mem _ (Bf_mem hc)
      rwa [hmap] at h1)
    (fun c hc => by
      show DP (Cf (g.symm (Bf c)))
      rw [← mem_iff, ← mem_map_iff, hmap]
      exact Bf_mem hc)
  refine ⟨(σ, ⟨ε, hε⟩), LinearEquiv.ext fun v => ?_⟩
  rw [Phi_apply]
  show Bf (S σ ε (Cf v)) = g v
  rw [← hGS, conjL_apply, Bf_Cf, Bf_Cf]

/-! ## 9. The count -/

/-- An even sign vector is its first fifteen signs. -/
def signEquiv : {ε : Fin 16 → ℤˣ // ∏ i, ε i = 1} ≃ (Fin 15 → ℤˣ) where
  toFun ε i := ε.1 i.castSucc
  invFun δ := ⟨Fin.snoc δ (∏ i, δ i)⁻¹, by
    rw [Fin.prod_univ_castSucc, Fin.snoc_last]
    simp [Fin.snoc_castSucc]⟩
  left_inv ε := by
    obtain ⟨ε, hε⟩ := ε
    apply Subtype.ext
    have hl : ε (Fin.last 15) = (∏ i : Fin 15, ε i.castSucc)⁻¹ := by
      rw [Fin.prod_univ_castSucc] at hε
      exact eq_inv_of_mul_eq_one_right hε
    show Fin.snoc (fun i : Fin 15 => ε i.castSucc) (∏ i : Fin 15, ε i.castSucc)⁻¹ = ε
    rw [← hl]
    exact Fin.snoc_init_self ε
  right_inv δ := by
    funext i
    simp [Fin.snoc_castSucc]

theorem card_signs : Nat.card {ε : Fin 16 → ℤˣ // ∏ i, ε i = 1} = 2 ^ 15 := by
  rw [Nat.card_congr signEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_units_int,
    Fintype.card_fin]

theorem card_dom : Nat.card Dom = 2 ^ 15 * Nat.factorial 16 := by
  rw [Nat.card_prod, card_signs, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin 16), Fintype.card_fin, mul_comm]

/-! ## 10. Isometric lattices have isometry groups of the same order -/

/-- `x ↦ k (g (k⁻¹ x))`. -/
noncomputable def conjAut (k g : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ)) : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ) :=
  k.symm.trans (g.trans k)

theorem conjAut_apply (k g : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ)) (x : Fin 16 → ℝ) : conjAut k g x = k (g (k.symm x)) :=
  rfl

theorem conjAut_symm_apply (k g : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ)) (x : Fin 16 → ℝ) :
    (conjAut k g).symm x = k (g.symm (k.symm x)) := rfl

theorem symm_dot {k : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ)} (hk : ∀ x y, k x ⬝ᵥ k y = x ⬝ᵥ y) (x y : Fin 16 → ℝ) :
    k.symm x ⬝ᵥ k.symm y = x ⬝ᵥ y := by
  rw [← hk, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem conjAut_mem {L : AddSubgroup (Fin 16 → ℝ)} {k : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ)}
    (hk : ∀ x y, k x ⬝ᵥ k y = x ⬝ᵥ y) (g : AutSet L) :
    (∀ x y, conjAut k g.1 x ⬝ᵥ conjAut k g.1 y = x ⬝ᵥ y) ∧
      (L.map (k : (Fin 16 → ℝ) →+ (Fin 16 → ℝ))).map (conjAut k g.1 : (Fin 16 → ℝ) →+ (Fin 16 → ℝ)) =
        L.map (k : (Fin 16 → ℝ) →+ (Fin 16 → ℝ)) := by
  obtain ⟨g, hg, hmap⟩ := g
  refine ⟨fun x y => by rw [conjAut_apply, conjAut_apply, hk, hg, symm_dot hk], ?_⟩
  ext x
  rw [mem_map_iff, mem_map_iff, mem_map_iff, conjAut_symm_apply, LinearEquiv.symm_apply_apply,
    ← mem_map_iff (L := L) g, hmap]

theorem map_map_symm (L : AddSubgroup (Fin 16 → ℝ)) (k : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ)) :
    (L.map (k : (Fin 16 → ℝ) →+ (Fin 16 → ℝ))).map (k.symm : (Fin 16 → ℝ) →+ (Fin 16 → ℝ)) = L := by
  ext x
  rw [mem_map_iff, mem_map_iff, LinearEquiv.symm_symm, LinearEquiv.symm_apply_apply]

/-- Conjugation by an isometry `k`: the isometries of `L` and of `k L`. -/
noncomputable def conjEquiv (L : AddSubgroup (Fin 16 → ℝ)) {k : (Fin 16 → ℝ) ≃ₗ[ℝ] (Fin 16 → ℝ)}
    (hk : ∀ x y, k x ⬝ᵥ k y = x ⬝ᵥ y) : AutSet L ≃ AutSet (L.map (k : (Fin 16 → ℝ) →+ (Fin 16 → ℝ))) where
  toFun g := ⟨conjAut k g.1, conjAut_mem hk g⟩
  invFun g := ⟨conjAut k.symm g.1, by
    have h := conjAut_mem (symm_dot hk) g
    rwa [map_map_symm] at h⟩
  left_inv g := Subtype.ext (LinearEquiv.ext fun x => by simp [conjAut_apply])
  right_inv g := Subtype.ext (LinearEquiv.ext fun x => by simp [conjAut_apply])

/-! ## 11. `D16⁺` is not `E8 ⊕ E8`, over `ℝ` -/

theorem realOf_dot (x y : Fin 16 → ℚ) : realOf x ⬝ᵥ realOf y = ((x ⬝ᵥ y : ℚ) : ℝ) := by
  simp [dotProduct, realOf_apply]

theorem realOf_injective : Function.Injective realOf := fun x y h => funext fun i => by
  have := congrFun h i
  simpa [realOf_apply] using this

/-- **The roots of `e8e8R` generate it** (`RH.D16Rung.ham_le_closure_roots`, over `ℝ`). -/
theorem e8e8R_le_closure : e8e8R ≤ AddSubgroup.closure (rootsR e8e8R) := by
  have h := AddSubgroup.map_mono (f := realOf) RH.D16Rung.ham_le_closure_roots
  rw [AddMonoidHom.map_closure] at h
  refine h.trans (AddSubgroup.closure_mono ?_)
  rintro _ ⟨x, ⟨hx, hxx⟩, rfl⟩
  refine ⟨AddSubgroup.mem_map_of_mem _ hx, ?_⟩
  rw [realOf_dot, hxx]
  norm_num

/-- **The roots of `d16R` lie in Construction A of the seven tetrads** (`RH.D16Rung.d16_roots_le`, over `ℝ`). -/
theorem d16R_closure_le :
    AddSubgroup.closure (rootsR d16R) ≤ (RH.D16Rung.latA RH.D16Rung.gen7).map realOf := by
  rw [AddSubgroup.closure_le]
  rintro r ⟨hr, hrr⟩
  obtain ⟨x, hx, rfl⟩ := AddSubgroup.mem_map.1 hr
  refine AddSubgroup.mem_map_of_mem _ (RH.D16Rung.d16_roots_le (AddSubgroup.subset_closure ⟨hx, ?_⟩))
  rw [realOf_dot] at hrr
  exact_mod_cast hrr

end D16Aut

open D16Aut

/-- **Isometric lattices of `ℝ¹⁶` have isometry groups of the same order.** -/
theorem autCard_eq_of_isometricD {L₁ L₂ : AddSubgroup (Fin 16 → ℝ)} (h : IsometricR L₁ L₂) :
    autCard L₁ = autCard L₂ := by
  obtain ⟨k, hk, hmap⟩ := h
  rw [autCard_eq, autCard_eq, hmap]
  exact Nat.card_congr (conjEquiv L₁ hk)

/-- **`|Aut(D16⁺)| = 2¹⁵ · 16!`**: the isometries of `d16R` are the even signed permutations of the frame `f`. -/
theorem autD16 : AutD16 := by
  show autCard d16R = 2 ^ 15 * Nat.factorial 16
  rw [autCard_eq, ← card_dom]
  symm
  exact Nat.card_eq_of_bijective (fun p => (⟨Phi p, Phi_dot p, Phi_map p⟩ : AutSet d16R))
    ⟨fun p q h => Phi_injective (congrArg Subtype.val h),
      fun g => by
        obtain ⟨p, hp⟩ := Phi_surj g
        exact ⟨p, Subtype.ext hp⟩⟩

/-- **`E8 ⊕ E8` and `D16⁺` are not isometric over `ℝ`.** -/
theorem notIsoR : NotIsoR := by
  rintro ⟨g, hg, hmap⟩
  have hroots : (g : (Fin 16 → ℝ) →+ (Fin 16 → ℝ)) '' rootsR e8e8R ⊆ rootsR d16R := by
    rintro _ ⟨r, ⟨hr, hrr⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hmap]
      exact AddSubgroup.mem_map_of_mem _ hr
    · show g r ⬝ᵥ g r = 4
      rw [hg]
      exact hrr
  have h1 : d16R ≤ AddSubgroup.closure (rootsR d16R) :=
    calc d16R = e8e8R.map (g : (Fin 16 → ℝ) →+ (Fin 16 → ℝ)) := hmap
      _ ≤ (AddSubgroup.closure (rootsR e8e8R)).map (g : (Fin 16 → ℝ) →+ (Fin 16 → ℝ)) :=
        AddSubgroup.map_mono e8e8R_le_closure
      _ = AddSubgroup.closure ((g : (Fin 16 → ℝ) →+ (Fin 16 → ℝ)) '' rootsR e8e8R) := AddMonoidHom.map_closure _ _
      _ ≤ AddSubgroup.closure (rootsR d16R) := AddSubgroup.closure_mono hroots
  have hglue : realOf (RH.D16Rung.toQ 16 RH.D16Rung.glue) ∈ d16R :=
    AddSubgroup.mem_map_of_mem _ RH.D16Rung.glue_mem
  obtain ⟨z, hz, hzg⟩ := AddSubgroup.mem_map.1 (d16R_closure_le (h1 hglue))
  have hz' : z = RH.D16Rung.toQ 16 RH.D16Rung.glue := realOf_injective hzg
  subst hz'
  exact RH.D16Rung.glue_not_mem hz

end RH.WittRoots

#print axioms RH.WittRoots.autD16
#print axioms RH.WittRoots.notIsoR
#print axioms RH.WittRoots.autCard_eq_of_isometricD
