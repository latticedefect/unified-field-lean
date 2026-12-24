import Mathlib
import Vendor.Whole.Dec24.D16Rung.Neighbours

/-!
# A `D16⁺`-neighbour of `E8 ⊕ E8` at every odd prime

Tom, 2026-12-24: "Define the counts from the lattices, find a D16⁺-neighbour per odd p".

**The family.** For an odd prime `p` write `p − 2 = x² + y² + z² + t²` (Lagrange) and let `w` be `(x + y, x − y, z + t,
z − t)` or its two halves swapped, so that `w₀, w₁` are odd and `w₂, w₃` even (`exists_w`); then `w · w = 2p − 4`. Put
`c = (1, 1, 1, 0, 1, 0, 0, 0 | w₀, w₁, w₂, w₃, 0, 0, 0, 0)` (`cvec`): `c · c = 2p`. Its first block is `1` on
`{0, 1, 2, 4}`, a 4-set that is not a Hamming word.

**The neighbour along `c` is a reflected `D16⁺`** (`nbrOf_family`). With the lift `v = 2(c − p e₀)` (`v · v = 4p²`,
`lift_family`), the `p`-neighbour of `E8 ⊕ E8` along the line of `c` is `s_c(L₀)`, where `s_c` is the reflection in `c`
(`refl`, an isometry and an involution since `c · c = 2p`) and `L₀` is Construction A of the code `C₀` (`C0gen`). That
code is the image of Hamming ⊕ Hamming under the transvection `x ↦ x + (x · c̄) c̄` of `𝔽₂¹⁶` (`ham_T`, `C0_T`, two
`8 × 16` matrix identities over `𝔽₂`), and it is `d₁₆⁺` with its first eight coordinates permuted by
`(0, 2, 4, 6, 7, 5, 3, 1)` (`C0gen_eq`). Both inclusions are proved from these identities and `c · c = 2p`, `c₀ = 1`; no
property of `p` beyond oddness enters. So the neighbour is isometric to `D16⁺` (`isIsom_family`).

**`D16⁺` is not `E8 ⊕ E8`** (`d16_not_e8e8`): the roots (vectors with `x · x = 4`, i.e. `½ x · x = 2`) of `E8 ⊕ E8`
generate it (`ham_le_closure_roots`), while those of `D16⁺` lie in Construction A of the seven tetrads (`d16_roots_le`,
from `wt_le_dot` and the fact that every word of `d₁₆⁺` of weight `≤ 4` avoids the glue row), which misses the glue
vector (`glue_mem`, `glue_not_mem`).

**So** (`exists_d16_neighbour`, `genusNbr_pos`): at every odd prime `E8 ⊕ E8` has a `p`-neighbour isometric to `D16⁺`,
in class `1` of `RH.D16Rung.genusNbr`, and `genusNbr p 0 1 ≥ 1`. With `RH.D16Rung.massGap_genusNbr`
(`massGap_lattices`): the rank-16 walk of the lattices' own counts has a positive gap at every odd prime, with unique
vacuum, and no hypothesis.
-/

set_option autoImplicit false

namespace RH.D16Rung

open Finset Matrix RH.OpenAIERH.Tensor RH.CodeLadder RH.GluedGenus RH.Rank16Holonomy

/-! ## 1. The codes over `𝔽₂` -/

/-- Hamming ⊕ Hamming, the code of `E8 ⊕ E8`. -/
def H2 : Matrix (Fin 8) (Fin 16) (ZMod 2) := hamPow 2

/-- The coordinate permutation `(0, 2, 4, 6, 7, 5, 3, 1)` of the first block. -/
def sig : Fin 16 → Fin 16 := ![0, 2, 4, 6, 7, 5, 3, 1, 8, 9, 10, 11, 12, 13, 14, 15]

/-- Its inverse. -/
def sigInv : Fin 16 → Fin 16 := ![0, 7, 1, 6, 2, 5, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15]

theorem sig_sigInv : ∀ i, sig (sigInv i) = i := by decide
theorem sigInv_sig : ∀ i, sigInv (sig i) = i := by decide

/-- The code `C₀`: `d₁₆⁺` with the first block permuted. -/
def C0gen : Matrix (Fin 8) (Fin 16) (ZMod 2) :=
  !![1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1;
     0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1]

theorem C0gen_eq : C0gen = d16Gen.submatrix id sig := by decide

theorem C0gen_sigInv : C0gen.submatrix id sigInv = d16Gen := by decide

/-- `c̄ = c mod 2`. -/
def cbar : Fin 16 → ZMod 2 := ![1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]

/-- The transvection `x ↦ x + (x · c̄) c̄` of `𝔽₂¹⁶`, as a matrix. -/
def Tm : Matrix (Fin 16) (Fin 16) (ZMod 2) := 1 + vecMulVec cbar cbar

def Aham : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![1, 0, 1, 0, 0, 0, 0, 0;
     1, 1, 0, 1, 0, 0, 0, 0;
     1, 0, 0, 1, 0, 0, 0, 0;
     1, 0, 1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 1, 0;
     1, 0, 1, 1, 0, 0, 0, 1;
     0, 0, 0, 0, 0, 1, 1, 0;
     0, 0, 0, 0, 0, 0, 1, 0]

def Ad16 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![1, 0, 1, 1, 0, 0, 0, 0;
     0, 1, 1, 0, 0, 0, 0, 0;
     0, 0, 1, 1, 0, 0, 0, 0;
     1, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 1;
     0, 0, 0, 0, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 1;
     0, 0, 0, 1, 0, 1, 0, 0]

/-- **The transvection carries Hamming ⊕ Hamming into `C₀`.** -/
theorem ham_T : H2 * Tm = Aham * C0gen := by decide +kernel

/-- **and `C₀` into Hamming ⊕ Hamming.** -/
theorem C0_T : C0gen * Tm = Ad16 * H2 := by decide +kernel

theorem vecMul_Tm (x : Fin 16 → ZMod 2) : x ᵥ* Tm = x + (x ⬝ᵥ cbar) • cbar := by
  rw [Tm, vecMul_add, vecMul_one, vecMul_vecMulVec]

theorem mem_rowCode {k : ℕ} {gen : Matrix (Fin k) (Fin 16) (ZMod 2)} {x : Fin 16 → ZMod 2} :
    x ∈ rowCode gen ↔ ∃ a, a ᵥ* gen = x := by
  simp [rowCode]

theorem T_ham {x : Fin 16 → ZMod 2} (hx : x ∈ rowCode H2) : x + (x ⬝ᵥ cbar) • cbar ∈ rowCode C0gen := by
  obtain ⟨a, rfl⟩ := mem_rowCode.1 hx
  rw [← vecMul_Tm, vecMul_vecMul, ham_T, ← vecMul_vecMul]
  exact mem_rowCode.2 ⟨_, rfl⟩

theorem T_C0 {x : Fin 16 → ZMod 2} (hx : x ∈ rowCode C0gen) : x + (x ⬝ᵥ cbar) • cbar ∈ rowCode H2 := by
  obtain ⟨a, rfl⟩ := mem_rowCode.1 hx
  rw [← vecMul_Tm, vecMul_vecMul, C0_T, ← vecMul_vecMul]
  exact mem_rowCode.2 ⟨_, rfl⟩

/-! ## 2. The reflection in `c` -/

/-- The reflection `x ↦ x − ((x · c)/p) c`; it is the reflection in `c` when `c · c = 2p`. -/
def refl (c : Fin 16 → ℚ) (p : ℚ) : (Fin 16 → ℚ) →ₗ[ℚ] (Fin 16 → ℚ) where
  toFun x := x - ((x ⬝ᵥ c) / p) • c
  map_add' x y := by
    rw [add_dotProduct, add_div, add_smul]
    abel
  map_smul' a x := by
    simp only [smul_dotProduct, smul_eq_mul, RingHom.id_apply, smul_sub, smul_smul, mul_div_assoc]

theorem refl_apply (c : Fin 16 → ℚ) (p : ℚ) (x : Fin 16 → ℚ) : refl c p x = x - ((x ⬝ᵥ c) / p) • c := rfl

theorem refl_dot {c : Fin 16 → ℚ} {p : ℚ} (hp : p ≠ 0) (hc : c ⬝ᵥ c = 2 * p) (x y : Fin 16 → ℚ) :
    refl c p x ⬝ᵥ refl c p y = x ⬝ᵥ y := by
  simp only [refl_apply, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hc,
    dotProduct_comm c y]
  field_simp
  ring

theorem refl_refl {c : Fin 16 → ℚ} {p : ℚ} (hp : p ≠ 0) (hc : c ⬝ᵥ c = 2 * p) (x : Fin 16 → ℚ) :
    refl c p (refl c p x) = x := by
  simp only [refl_apply, sub_dotProduct, smul_dotProduct, smul_eq_mul, hc]
  rw [sub_sub, ← add_smul]
  have : x ⬝ᵥ c / p + (x ⬝ᵥ c - x ⬝ᵥ c / p * (2 * p)) / p = 0 := by
    field_simp
    ring
  rw [this, zero_smul, sub_zero]

/-- The coordinate permutation as a linear map: `x ↦ x ∘ sig`. -/
def permL : (Fin 16 → ℚ) →ₗ[ℚ] (Fin 16 → ℚ) where
  toFun x := fun i => x (sig i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `sig` as a permutation. -/
def sigPerm : Equiv.Perm (Fin 16) := ⟨sig, sigInv, sigInv_sig, sig_sigInv⟩

theorem permL_dot (x y : Fin 16 → ℚ) : permL x ⬝ᵥ permL y = x ⬝ᵥ y := by
  simp only [permL, LinearMap.coe_mk, AddHom.coe_mk, dotProduct]
  exact Equiv.sum_comp sigPerm (fun i => x i * y i)

/-! ## 3. Construction A and its reductions -/

theorem redN_toQ_mem {k : ℕ} {gen : Matrix (Fin k) (Fin 16) (ZMod 2)} {y : Fin 16 → ℤ} :
    y ∈ constrA gen ↔ redN 16 y ∈ rowCode gen := Iff.rfl

theorem redN_apply' (y : Fin 16 → ℤ) (i : Fin 16) : redN 16 y i = (y i : ZMod 2) := rfl

theorem redN_dot (y y' : Fin 16 → ℤ) : ((y ⬝ᵥ y' : ℤ) : ZMod 2) = redN 16 y ⬝ᵥ redN 16 y' := by
  simp [dotProduct, redN_apply']

/-- **The permutation carries `D16⁺` onto `L₀`.** -/
theorem map_permL : (latA d16Gen).map permL.toAddMonoidHom = latA C0gen := by
  ext x
  simp only [AddSubgroup.mem_map, mem_latA]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨fun i => y (sig i), ?_, rfl⟩
    obtain ⟨a, ha⟩ := mem_rowCode.1 (redN_toQ_mem.1 hy)
    refine redN_toQ_mem.2 (mem_rowCode.2 ⟨a, ?_⟩)
    rw [C0gen_eq]
    funext i
    have := congrFun ha (sig i)
    simp only [redN_apply'] at this ⊢
    rw [← this]
    simp [vecMul, dotProduct]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨toQ 16 (fun i => z (sigInv i)), ⟨fun i => z (sigInv i), ?_, rfl⟩, ?_⟩
    · obtain ⟨a, ha⟩ := mem_rowCode.1 (redN_toQ_mem.1 hz)
      refine redN_toQ_mem.2 (mem_rowCode.2 ⟨a, ?_⟩)
      rw [← C0gen_sigInv]
      funext i
      have := congrFun ha (sigInv i)
      simp only [redN_apply'] at this ⊢
      rw [← this]
      simp [vecMul, dotProduct]
    · funext i
      simp [permL, toQ_apply, sigInv_sig]

/-! ## 4. The family -/

section Family

variable {p : ℕ} [Fact p.Prime]

/-- `c = (1, 1, 1, 0, 1, 0, 0, 0 | w₀, w₁, w₂, w₃, 0, 0, 0, 0)`. -/
def cvec (w : Fin 4 → ℤ) : Fin 16 → ℤ := ![1, 1, 1, 0, 1, 0, 0, 0, w 0, w 1, w 2, w 3, 0, 0, 0, 0]

/-- `e₀`. -/
def e0 : Fin 16 → ℤ := Pi.single 0 1

/-- The lift `v = 2(c − p e₀)`. -/
def vlift (p : ℕ) (w : Fin 4 → ℤ) : Fin 16 → ℤ := (2 : ℤ) • (cvec w - (p : ℤ) • e0)

/-- The hypotheses on `w`: `w₀, w₁` odd, `w₂, w₃` even, `w · w = 2p − 4`. -/
structure GoodW (p : ℕ) (w : Fin 4 → ℤ) : Prop where
  odd0 : (w 0 : ZMod 2) = 1
  odd1 : (w 1 : ZMod 2) = 1
  even2 : (w 2 : ZMod 2) = 0
  even3 : (w 3 : ZMod 2) = 0
  norm : w ⬝ᵥ w = 2 * p - 4

theorem cvec_dot (w : Fin 4 → ℤ) : cvec w ⬝ᵥ cvec w = 4 + w ⬝ᵥ w := by
  simp [cvec, dotProduct, Fin.sum_univ_succ]
  ring

omit [Fact p.Prime] in
theorem cvec_dot_self {w : Fin 4 → ℤ} (hw : GoodW p w) : cvec w ⬝ᵥ cvec w = 2 * p := by
  rw [cvec_dot, hw.norm]; ring

theorem cvec_zero (w : Fin 4 → ℤ) : cvec w 0 = 1 := rfl

theorem dot_e0 (y : Fin 16 → ℤ) : y ⬝ᵥ e0 = y 0 := by simp [e0, dotProduct_single]
theorem e0_dot (y : Fin 16 → ℤ) : e0 ⬝ᵥ y = y 0 := by simp [e0, single_dotProduct]

omit [Fact p.Prime] in
theorem redN_cvec {w : Fin 4 → ℤ} (hw : GoodW p w) : redN 16 (cvec w) = cbar := by
  funext i
  rw [redN_apply']
  fin_cases i <;> simp [cvec, cbar, hw.odd0, hw.odd1, hw.even2, hw.even3]

theorem two_eq_zero_two : (2 : ZMod 2) = 0 := rfl

theorem p_odd_zmod2 (hp2 : p ≠ 2) : ((p : ℤ) : ZMod 2) = 1 := by
  obtain ⟨q, hq⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  rw [hq]
  push_cast
  rw [two_eq_zero_two, zero_mul, zero_add]

theorem p_odd_nat (hp2 : p ≠ 2) : ((p : ℕ) : ZMod 2) = 1 := by
  have := p_odd_zmod2 (p := p) hp2
  exact_mod_cast this

theorem p_dvd_of_dvd_two_mul (hp2 : p ≠ 2) {z : ℤ} (h : (p : ℤ) ∣ 2 * z) : (p : ℤ) ∣ z := by
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 Fact.out
  rcases hpr.dvd_or_dvd h with h2 | h2
  · exfalso
    have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h2
    have h2le : 2 ≤ p := (Fact.out : p.Prime).two_le
    have : p ≤ 2 := by exact_mod_cast this
    exact hp2 (le_antisymm this h2le)
  · exact h2

omit [Fact p.Prime] in
theorem vlift_dot (w : Fin 4 → ℤ) (y : Fin 16 → ℤ) : y ⬝ᵥ vlift p w = 2 * (y ⬝ᵥ cvec w) - 2 * p * y 0 := by
  simp only [vlift, dotProduct_smul, dotProduct_sub, smul_eq_mul, dot_e0]
  ring

/-- **The lift.** `v = 2(c − p e₀)` is an admissible lift of the line of `c̄_p = c mod p`, with `v · v = 4p²`. -/
theorem lift_family (hp2 : p ≠ 2) {w : Fin 4 → ℤ} (hw : GoodW p w) :
    IsLift H2 p (redModP 16 p (cvec w)) (vlift p w) := by
  refine ⟨two_smul_mem H2 _, ⟨2, RH.HurwitzShtuka.two_ne_zero_zmod hp2, ?_⟩, ⟨4, ?_⟩⟩
  · rw [vlift, map_zsmul, map_sub, map_zsmul]
    have : ((p : ℤ) : ZMod p) = 0 := by simp
    rw [← Int.cast_smul_eq_zsmul (ZMod p) (p : ℤ), this, zero_smul, sub_zero, ← Int.cast_smul_eq_zsmul (ZMod p)]
    norm_num
  · have he00 : e0 0 = 1 := by simp [e0]
    simp only [vlift, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, smul_eq_mul,
      cvec_dot_self hw, dot_e0, e0_dot, cvec_zero, he00]
    ring

/-- The line of `c` is isotropic and nonzero. -/
theorem line_family {w : Fin 4 → ℤ} (hw : GoodW p w) : redModP 16 p (cvec w) ∈ lineVecs p := by
  simp only [lineVecs, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => ?_, ?_⟩
  · have := congrFun h 0
    rw [redModP_apply, cvec_zero] at this
    simp at this
  · rw [← redModP_dot, cvec_dot_self hw]
    simp

/-- `c` in `ℚ¹⁶`. -/
def cq (w : Fin 4 → ℤ) : Fin 16 → ℚ := toQ 16 (cvec w)

omit [Fact p.Prime] in
theorem cq_dot {w : Fin 4 → ℤ} (hw : GoodW p w) : cq w ⬝ᵥ cq w = 2 * (p : ℚ) := by
  rw [cq, toQ_dot, cvec_dot_self hw]
  push_cast
  ring

theorem p_ne_zero_q : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

/-- On an integer vector with `y · c = j p`, the reflection is `y − j c`. -/
theorem refl_toQ {w : Fin 4 → ℤ} {y : Fin 16 → ℤ} {j : ℤ} (hj : y ⬝ᵥ cvec w = p * j) :
    refl (cq w) p (toQ 16 y) = toQ 16 (y - j • cvec w) := by
  rw [refl_apply, cq, toQ_dot, hj, map_sub, map_zsmul]
  push_cast
  rw [mul_div_cancel_left₀ _ p_ne_zero_q, Int.cast_smul_eq_zsmul]

/-- **The neighbour along `c` is the reflection of `L₀`.** -/
theorem nbrOf_family (hp2 : p ≠ 2) {w : Fin 4 → ℤ} (hw : GoodW p w) :
    nbrOf H2 p (vlift p w) = (latA C0gen).map (refl (cq w) p).toAddMonoidHom := by
  have hc := cq_dot (p := p) hw
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rintro _ ⟨y, ⟨hy, hyv⟩, rfl⟩
      rw [vlift_dot] at hyv
      obtain ⟨j, hj⟩ : (p : ℤ) ∣ y ⬝ᵥ cvec w := by
        apply p_dvd_of_dvd_two_mul hp2
        obtain ⟨t, ht⟩ := hyv
        exact ⟨t + 2 * y 0, by linear_combination ht⟩
      refine ⟨refl (cq w) p (toQ 16 y), ?_, refl_refl p_ne_zero_q hc _⟩
      rw [refl_toQ hj]
      refine AddSubgroup.mem_map_of_mem _ (redN_toQ_mem.2 ?_)
      have hjm : (j : ZMod 2) = redN 16 y ⬝ᵥ cbar := by
        rw [← redN_cvec hw, ← redN_dot, hj]
        push_cast
        rw [p_odd_nat hp2, one_mul]
      have : redN 16 (y - j • cvec w) = redN 16 y + (redN 16 y ⬝ᵥ cbar) • cbar := by
        rw [map_sub, map_zsmul, redN_cvec hw, ← Int.cast_smul_eq_zsmul (ZMod 2), hjm, sub_eq_add_neg,
          ← neg_smul, ZMod.neg_eq_self_mod_two]
      rw [this]
      exact T_ham hy
    · rw [AddSubgroup.zmultiples_le]
      refine ⟨toQ 16 ((-2 : ℤ) • e0), AddSubgroup.mem_map_of_mem _ ?_, ?_⟩
      · rw [show (-2 : ℤ) • e0 = (2 : ℤ) • (-e0) by rw [smul_neg, neg_smul]]
        exact two_smul_mem C0gen _
      · show refl (cq w) p (toQ 16 ((-2 : ℤ) • e0)) = (p : ℚ)⁻¹ • toQ 16 (vlift p w)
        funext i
        simp only [refl_apply, cq, toQ_dot, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toQ_apply, vlift,
          smul_dotProduct, e0_dot, cvec_zero]
        have hp0 := p_ne_zero_q (p := p)
        field_simp
        simp [e0, Pi.single_apply]
        split_ifs <;> ring
  · rw [AddSubgroup.map_le_iff_le_comap]
    rintro _ ⟨g, hg, rfl⟩
    show refl (cq w) p (toQ 16 g) ∈ nbrOf H2 p (vlift p w)
    obtain ⟨q, hq⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
    set k : ℤ := g ⬝ᵥ cvec w with hk
    set a : Fin 16 → ℤ := g + (k * (2 * q)) • e0 - k • cvec w with ha
    have hsplit : refl (cq w) p (toQ 16 g) = toQ 16 a + ((k * q : ℤ) : ℚ) • ((p : ℚ)⁻¹ • toQ 16 (vlift p w)) := by
      have hai : ∀ i, a i = g i + k * (2 * q) * e0 i - k * cvec w i := fun i => by
        rw [ha]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hvi : ∀ i, vlift p w i = 2 * (cvec w i - p * e0 i) := fun i => by
        simp only [vlift, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hpq : (p : ℚ) = 2 * q + 1 := by exact_mod_cast hq
      have hq0 : (2 * (q : ℚ) + 1) ≠ 0 := by positivity
      funext i
      rw [refl_apply]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cq, toQ_dot, toQ_apply, ← hk, hai, hvi]
      push_cast
      rw [hpq]
      field_simp
      ring
    rw [hsplit, Int.cast_smul_eq_zsmul]
    refine add_mem (AddSubgroup.mem_sup_left (AddSubgroup.mem_map_of_mem _ ⟨?_, ?_⟩))
      (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)) _)
    · refine redN_toQ_mem.2 ?_
      have hkm : (k : ZMod 2) = redN 16 g ⬝ᵥ cbar := by rw [hk, redN_dot, redN_cvec hw]
      have : redN 16 a = redN 16 g + (redN 16 g ⬝ᵥ cbar) • cbar := by
        rw [ha, map_sub, map_add, map_zsmul, map_zsmul, redN_cvec hw, ← Int.cast_smul_eq_zsmul (ZMod 2),
          ← Int.cast_smul_eq_zsmul (ZMod 2), hkm]
        push_cast
        rw [two_eq_zero_two, zero_mul, mul_zero, zero_smul, add_zero, sub_eq_add_neg, ← neg_smul,
          ZMod.neg_eq_self_mod_two]
      rw [this]
      exact T_C0 hg
    · refine ⟨-2 * g 0 - 4 * q * k, ?_⟩
      rw [vlift_dot, ha]
      simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, e0_dot, cvec_zero,
        cvec_dot_self hw, ← hk, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
      simp [e0]
      rw [hq]
      push_cast
      ring

/-- **The neighbour along `c` is isometric to `D16⁺`.** -/
theorem isIsom_family (hp2 : p ≠ 2) {w : Fin 4 → ℤ} (hw : GoodW p w) :
    IsIsom (latA d16Gen) (nbrOf H2 p (vlift p w)) := by
  refine IsIsom.trans (B := latA C0gen) ⟨permL, permL_dot, map_permL⟩ ⟨refl (cq w) p,
    refl_dot p_ne_zero_q (cq_dot hw), (nbrOf_family hp2 hw).symm⟩

/-- **The good `w` exist at every odd prime**, from Lagrange's four squares for `p − 2`. -/
theorem exists_w (hp2 : p ≠ 2) : ∃ w : Fin 4 → ℤ, GoodW p w := by
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  obtain ⟨x, y, z, t, h⟩ := Nat.sum_four_squares (p - 2)
  have hZ : ((x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 + (t : ℤ) ^ 2) = (p : ℤ) - 2 := by
    have : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by push_cast [Nat.cast_sub (by omega : 2 ≤ p)]; ring
    rw [← this, ← h]
    push_cast
    ring
  have hsq : ∀ u : ZMod 2, u ^ 2 = u := by decide
  have hpar : ((x : ℤ) : ZMod 2) + ((y : ℤ) : ZMod 2) + (((z : ℤ) : ZMod 2) + ((t : ℤ) : ZMod 2)) = 1 := by
    have := congrArg (fun r : ℤ => (r : ZMod 2)) hZ
    simp only [Int.cast_add, Int.cast_pow, Int.cast_sub, hsq] at this
    rw [show (((p : ℤ) : ZMod 2)) = 1 from p_odd_zmod2 hp2] at this
    rw [show ((2 : ℤ) : ZMod 2) = 0 from rfl, sub_zero] at this
    rw [← this]
    ring
  have hnorm : ∀ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (p : ℤ) - 2 →
      (![a + b, a - b, c + d, c - d] : Fin 4 → ℤ) ⬝ᵥ ![a + b, a - b, c + d, c - d] = 2 * p - 4 := by
    intro a b c d habcd
    simp [dotProduct, Fin.sum_univ_succ]
    linear_combination 2 * habcd
  by_cases hA : ((x : ℤ) : ZMod 2) + ((y : ℤ) : ZMod 2) = 1
  · have hC : ((z : ℤ) : ZMod 2) + ((t : ℤ) : ZMod 2) = 0 := by
      rw [hA] at hpar
      have := hpar
      generalize ((z : ℤ) : ZMod 2) + ((t : ℤ) : ZMod 2) = s at this ⊢
      revert s; decide
    refine ⟨![(x : ℤ) + y, (x : ℤ) - y, (z : ℤ) + t, (z : ℤ) - t], ⟨?_, ?_, ?_, ?_, hnorm _ _ _ _ hZ⟩⟩
    · simpa using hA
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_eq_add_neg]; simpa using hA
    · simpa using hC
    · simp only [sub_eq_add_neg]; simpa using hC
  · have hA0 : ((x : ℤ) : ZMod 2) + ((y : ℤ) : ZMod 2) = 0 := by
      generalize ((x : ℤ) : ZMod 2) + ((y : ℤ) : ZMod 2) = s at hA ⊢
      revert s; decide
    have hC : ((z : ℤ) : ZMod 2) + ((t : ℤ) : ZMod 2) = 1 := by
      rw [hA0, zero_add] at hpar
      exact hpar
    have hZ' : (z : ℤ) ^ 2 + (t : ℤ) ^ 2 + (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (p : ℤ) - 2 := by linear_combination hZ
    refine ⟨![(z : ℤ) + t, (z : ℤ) - t, (x : ℤ) + y, (x : ℤ) - y], ⟨?_, ?_, ?_, ?_, hnorm _ _ _ _ hZ'⟩⟩
    · simpa using hC
    · simp only [sub_eq_add_neg]; simpa using hC
    · simpa using hA0
    · simp only [sub_eq_add_neg]; simpa using hA0

end Family

/-! ## 5. `D16⁺` is not `E8 ⊕ E8` -/

section NotIso

/-- The roots of a lattice in these coordinates: `x · x = 4`, that is `½ x · x = 2`. -/
def rootsOf (A : AddSubgroup (Fin 16 → ℚ)) : Set (Fin 16 → ℚ) := {x | x ∈ A ∧ x ⬝ᵥ x = 4}

/-- Eight words of weight 4 spanning Hamming ⊕ Hamming. -/
def Bmod : Matrix (Fin 8) (Fin 16) (ZMod 2) :=
  !![1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1]

def A3 : Matrix (Fin 8) (Fin 8) (ZMod 2) :=
  !![1, 0, 0, 1, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0, 0, 1;
     0, 0, 0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 0, 0, 1]

theorem H2_eq : H2 = A3 * Bmod := by decide +kernel
theorem Bmod_eq : Bmod = A3 * H2 := by decide +kernel

/-- The `0/1` lift of a row. -/
def liftRow (b : Fin 16 → ZMod 2) : Fin 16 → ℤ := fun j => ((b j).val : ℤ)

theorem redN_liftRow (b : Fin 16 → ZMod 2) : redN 16 (liftRow b) = b := by
  funext j
  simp [redN_apply', liftRow]

theorem liftRow_Bmod_dot : ∀ i, liftRow (Bmod i) ⬝ᵥ liftRow (Bmod i) = 4 := by decide

theorem Bmod_row_mem (i : Fin 8) : Bmod i ∈ rowCode H2 := by
  refine mem_rowCode.2 ⟨A3 i, ?_⟩
  rw [Bmod_eq]
  rfl

/-- **The roots of `E8 ⊕ E8` generate it.** -/
theorem ham_le_closure_roots : latA H2 ≤ AddSubgroup.closure (rootsOf (latA H2)) := by
  rintro _ ⟨y, hy, rfl⟩
  have hroot : ∀ i, toQ 16 (liftRow (Bmod i)) ∈ AddSubgroup.closure (rootsOf (latA H2)) := by
    intro i
    refine AddSubgroup.subset_closure ⟨AddSubgroup.mem_map_of_mem _ (redN_toQ_mem.2 ?_), ?_⟩
    · rw [redN_liftRow]; exact Bmod_row_mem i
    · rw [toQ_dot, liftRow_Bmod_dot]; norm_num
  have hframe : ∀ j : Fin 16, toQ 16 ((2 : ℤ) • (Pi.single j 1 : Fin 16 → ℤ)) ∈
      AddSubgroup.closure (rootsOf (latA H2)) := by
    intro j
    refine AddSubgroup.subset_closure ⟨AddSubgroup.mem_map_of_mem _ (two_smul_mem H2 _), ?_⟩
    rw [toQ_dot]
    simp [dotProduct, Pi.single_apply]
  obtain ⟨a, ha⟩ := mem_rowCode.1 (redN_toQ_mem.1 hy)
  rw [H2_eq, ← vecMul_vecMul] at ha
  set b := a ᵥ* A3
  set z : Fin 16 → ℤ := ∑ i, ((b i).val : ℤ) • liftRow (Bmod i) with hz
  have hrz : redN 16 z = redN 16 y := by
    rw [← ha, hz, map_sum]
    funext j
    simp only [map_zsmul, redN_liftRow, Finset.sum_apply, Pi.smul_apply, vecMul, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul]
    simp
  obtain ⟨t, ht⟩ : ∃ t : Fin 16 → ℤ, y - z = (2 : ℤ) • t := by
    have hd : ∀ j, (2 : ℤ) ∣ (y - z) j := fun j => by
      have h2 : (((y - z) j : ℤ) : ZMod 2) = 0 := by
        have := congrFun hrz j
        simp only [redN_apply'] at this
        push_cast [Pi.sub_apply]
        rw [this, sub_self]
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
      exact_mod_cast this
    choose t ht using hd
    exact ⟨t, funext fun j => by rw [ht j, Pi.smul_apply, smul_eq_mul]⟩
  have hy' : y = z + ∑ j, t j • ((2 : ℤ) • (Pi.single j 1 : Fin 16 → ℤ)) := by
    rw [← sub_eq_iff_eq_add', ht]
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_comm]
  rw [hy', map_add, hz, map_sum, map_sum]
  refine add_mem (AddSubgroup.sum_mem _ fun i _ => ?_) (AddSubgroup.sum_mem _ fun j _ => ?_)
  · rw [map_zsmul]; exact AddSubgroup.zsmul_mem _ (hroot i) _
  · rw [map_zsmul]; exact AddSubgroup.zsmul_mem _ (hframe j) _

/-- The seven tetrads of `d₁₆⁺` (the code `d₁₆`). -/
def gen7 : Matrix (Fin 7) (Fin 16) (ZMod 2) := fun i j => d16Gen i.castSucc j

theorem wt4_avoids_glue : ∀ a : Fin 8 → ZMod 2, wt (a ᵥ* d16Gen) ≤ 4 → a 7 = 0 := by decide +kernel

theorem glue_not_in_gen7 : ∀ a : Fin 7 → ZMod 2, a ᵥ* gen7 ≠ d16Gen 7 := by decide +kernel

theorem vecMul_d16_of (a : Fin 8 → ZMod 2) (ha : a 7 = 0) : a ᵥ* d16Gen = (fun i : Fin 7 => a i.castSucc) ᵥ* gen7 := by
  funext j
  simp only [vecMul, dotProduct, gen7, Fin.sum_univ_castSucc]
  rw [show (Fin.last 7) = 7 from rfl, ha, zero_mul, add_zero]

/-- The weight of `y mod 2` is at most `y · y`. -/
theorem wt_le_dot (y : Fin 16 → ℤ) : (wt (redN 16 y) : ℤ) ≤ y ⬝ᵥ y := by
  rw [wt, Finset.card_filter]
  push_cast
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · have : y i ≠ 0 := fun h0 => h (by rw [redN_apply', h0]; simp)
    have : 1 ≤ y i * y i := by nlinarith [mul_self_pos.2 this, Int.one_le_abs this, abs_mul_abs_self (y i)]
    exact this
  · exact mul_self_nonneg _

/-- **The roots of `D16⁺` lie in Construction A of the tetrads.** -/
theorem d16_roots_le : AddSubgroup.closure (rootsOf (latA d16Gen)) ≤ latA gen7 := by
  rw [AddSubgroup.closure_le]
  rintro _ ⟨⟨y, hy, rfl⟩, hyy⟩
  refine AddSubgroup.mem_map_of_mem _ ?_
  rw [toQ_dot] at hyy
  have hyy' : y ⬝ᵥ y = 4 := by exact_mod_cast hyy
  obtain ⟨a, ha⟩ := mem_rowCode.1 (redN_toQ_mem.1 hy)
  have hw : wt (a ᵥ* d16Gen) ≤ 4 := by
    have := wt_le_dot y
    rw [hyy', ← ha] at this
    exact_mod_cast this
  show redN 16 y ∈ rowCode gen7
  rw [← ha, vecMul_d16_of a (wt4_avoids_glue a hw)]
  exact mem_rowCode.2 ⟨_, rfl⟩

/-- The glue vector of `D16⁺`: the `0/1` lift of its last row. -/
def glue : Fin 16 → ℤ := liftRow (d16Gen 7)

theorem glue_mem : toQ 16 glue ∈ latA d16Gen := by
  refine AddSubgroup.mem_map_of_mem _ (redN_toQ_mem.2 ?_)
  rw [glue, redN_liftRow]
  exact mem_rowCode.2 ⟨Pi.single 7 1, by funext j; simp [vecMul, dotProduct, Pi.single_apply]⟩

theorem glue_not_mem : toQ 16 glue ∉ latA gen7 := by
  rintro ⟨z, hz, hzg⟩
  have := toQ_injective hzg
  subst this
  obtain ⟨a, ha⟩ := mem_rowCode.1 (redN_toQ_mem.1 hz)
  rw [glue, redN_liftRow] at ha
  exact glue_not_in_gen7 a ha

/-- **`D16⁺` is not isometric to `E8 ⊕ E8`.** -/
theorem d16_not_e8e8 : ¬ IsIsom (latA d16Gen) (latA H2) := by
  rintro ⟨f, hf, hmap⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    have : (x - y) ⬝ᵥ (x - y) = 0 := by
      rw [← hf, map_sub, hxy, sub_self, zero_dotProduct]
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 this)
  have hroots : rootsOf (latA H2) ⊆ f.toAddMonoidHom '' rootsOf (latA d16Gen) := by
    rintro r ⟨hr, hrr⟩
    rw [← hmap] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    exact ⟨a, ⟨ha, by rw [← hf]; exact hrr⟩, rfl⟩
  have hg : f (toQ 16 glue) ∈ (AddSubgroup.closure (rootsOf (latA d16Gen))).map f.toAddMonoidHom := by
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono hroots (ham_le_closure_roots ?_)
    rw [← hmap]
    exact AddSubgroup.mem_map_of_mem _ glue_mem
  obtain ⟨z, hz, hzg⟩ := hg
  have : z = toQ 16 glue := hinj hzg
  exact glue_not_mem (this ▸ d16_roots_le hz)

end NotIso

/-! ## 6. A `D16⁺`-neighbour at every odd prime, and the gap of the lattices' walk -/

section Main

variable (p : ℕ) [Fact p.Prime]

/-- **At every odd prime `E8 ⊕ E8` has a `p`-neighbour isometric to `D16⁺`**, which is in class `1`. -/
theorem exists_d16_neighbour (hp2 : p ≠ 2) :
    ∃ vb ∈ lineVecs p, (∃ v, IsLift H2 p vb v ∧ IsIsom (latA d16Gen) (nbrOf H2 p v)) ∧ ¬ ClassE8E8 p H2 vb := by
  obtain ⟨w, hw⟩ := exists_w (p := p) hp2
  refine ⟨_, line_family hw, ⟨_, lift_family hp2 hw, isIsom_family hp2 hw⟩, ?_⟩
  rintro ⟨v', hv', hiso⟩
  rw [← nbrOf_eq_of_lift hp2 (lift_family hp2 hw) hv'] at hiso
  exact d16_not_e8e8 ((isIsom_family hp2 hw).trans hiso)

/-- **`E8 ⊕ E8` has a `D16⁺`-class `p`-neighbour line at every odd prime**: `genusNbr p 0 1 ≥ 1`. -/
theorem genusNbr_pos (hp2 : p ≠ 2) : 0 < genusNbr p 0 1 := by
  classical
  obtain ⟨vb, hvb, -, hnot⟩ := exists_d16_neighbour p hp2
  rw [genusNbr_eq]
  have hpos : 0 < vecCount p (classGen 0) 1 := by
    refine Finset.card_pos.2 ⟨vb, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨hvb, ?_⟩
    simp only [InClass, show (1 : Fin 2) ≠ 0 by decide, if_false]
    exact hnot
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  exact Nat.div_pos (Nat.le_of_dvd hpos (dvd_vecCount p _ 1)) hp1

/-- **The mass gap of the rank-16 walk of the lattices, at every odd prime, with no hypothesis.** On
`rank16 genusNbr` (the neighbour counts of `E8 ⊕ E8` and `D16⁺` themselves): the constants are the vacuum and the only
one, and every other eigenvalue of `H_p` is the gap `a + b > 0`, `a`, `b` the two cross counts, `a ≥ 1`. -/
theorem massGap_lattices (hp2 : p ≠ 2) :
    (ham16 genusNbr p).mulVec ![1, 1] = 0 ∧
    (∀ w, (ham16 genusNbr p).mulVec w = 0 ↔ ∃ c : ℚ, w = c • ![1, 1]) ∧
    (∀ w, w ≠ 0 → ∀ E : ℚ, (ham16 genusNbr p).mulVec w = E • w →
      E = 0 ∨ E = (genusNbr p 0 1 : ℚ) + genusNbr p 1 0) ∧
    0 < (genusNbr p 0 1 : ℚ) + genusNbr p 1 0 := by
  obtain ⟨h1, h2, h3⟩ := massGap_genusNbr p Fact.out hp2
  have hpos : 0 < (genusNbr p 0 1 : ℚ) + genusNbr p 1 0 := by
    have := genusNbr_pos p hp2
    have : (0 : ℚ) < genusNbr p 0 1 := by exact_mod_cast this
    positivity
  exact ⟨h1, h3 hpos.ne', h2, hpos⟩

end Main

end RH.D16Rung

#print axioms RH.D16Rung.sig_sigInv
#print axioms RH.D16Rung.sigInv_sig
#print axioms RH.D16Rung.C0gen_eq
#print axioms RH.D16Rung.C0gen_sigInv
#print axioms RH.D16Rung.ham_T
#print axioms RH.D16Rung.C0_T
#print axioms RH.D16Rung.vecMul_Tm
#print axioms RH.D16Rung.mem_rowCode
#print axioms RH.D16Rung.T_ham
#print axioms RH.D16Rung.T_C0
#print axioms RH.D16Rung.refl_dot
#print axioms RH.D16Rung.refl_refl
#print axioms RH.D16Rung.permL_dot
#print axioms RH.D16Rung.redN_dot
#print axioms RH.D16Rung.map_permL
#print axioms RH.D16Rung.cvec_dot
#print axioms RH.D16Rung.cvec_dot_self
#print axioms RH.D16Rung.redN_cvec
#print axioms RH.D16Rung.p_odd_zmod2
#print axioms RH.D16Rung.p_odd_nat
#print axioms RH.D16Rung.p_dvd_of_dvd_two_mul
#print axioms RH.D16Rung.vlift_dot
#print axioms RH.D16Rung.lift_family
#print axioms RH.D16Rung.line_family
#print axioms RH.D16Rung.cq_dot
#print axioms RH.D16Rung.refl_toQ
#print axioms RH.D16Rung.nbrOf_family
#print axioms RH.D16Rung.isIsom_family
#print axioms RH.D16Rung.exists_w
#print axioms RH.D16Rung.H2_eq
#print axioms RH.D16Rung.Bmod_eq
#print axioms RH.D16Rung.redN_liftRow
#print axioms RH.D16Rung.liftRow_Bmod_dot
#print axioms RH.D16Rung.Bmod_row_mem
#print axioms RH.D16Rung.ham_le_closure_roots
#print axioms RH.D16Rung.wt4_avoids_glue
#print axioms RH.D16Rung.glue_not_in_gen7
#print axioms RH.D16Rung.vecMul_d16_of
#print axioms RH.D16Rung.wt_le_dot
#print axioms RH.D16Rung.d16_roots_le
#print axioms RH.D16Rung.glue_mem
#print axioms RH.D16Rung.glue_not_mem
#print axioms RH.D16Rung.d16_not_e8e8
#print axioms RH.D16Rung.exists_d16_neighbour
#print axioms RH.D16Rung.genusNbr_pos
#print axioms RH.D16Rung.massGap_lattices
