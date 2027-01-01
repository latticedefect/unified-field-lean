import Mathlib
import Vendor.Nov01.BrandtGolden
import Vendor.Whole.Dec31.ThesisCh4.HeckeLadder
import Vendor.Whole.Dec31.ThesisCh4.Spectrum167
import Vendor.Whole.Dec31.ThesisCh7.GoldenPID
import Vendor.Whole.Dec31.ThesisCh7.Spectral
import Vendor.Whole.Dec31.ThesisCh7.Kohnen
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Chapter 5 §5.3.3: the golden abelian surface, on the network's data and as named statements

Thesis chapter 5 (September text), §5.3.3; work list `dag/plans/2026-12-31_thesis_ch5_lean_todo.md`, items 68, 73, 74, 77
(with 235, and chapter 6 item 153).

**What the chapter says.** The golden pair `1/φ, −φ` of `B₂(167)` is one newform `f₆` (167.2.a.a) with coefficient field
`ℚ(√5)`; its abelian surface `A_f` (Shimura) has real multiplication by the maximal order `ℤ[φ]` (the Hecke order `ℤ[a₂]`
has index 1); the root number is `−1`; by Kolyvagin–Logachev `rank A_f(ℚ) = 2` and Ш is finite; and since `ℤ[φ]` is a
principal ideal domain, `A_f(ℚ)/tors ≅ ℤ[φ]·P`. The Heegner points are `±φᵏ, ±√5φᵏ, ±2φᵏ` times one point, and the Kohnen
multipliers vanish at the inert discriminants.

## 1. Real multiplication, on the Brandt side (proved, no hypothesis)

`goldenRep : ℤ[φ] →ₐ[ℤ] M₂(ℤ)` sends `ω` (`ω² = 1 + ω`, Mathlib's `QuadraticAlgebra ℤ 1 1`, the tree's `GoldenPID.Zφ`) to
`−goldBlock`, minus the matrix of `B₂` on the golden basis `g₁ = e₄ − e₆`, `g₂ = e₇ − e₈`. It is injective
(`goldenRep_injective`) and its determinant is the norm (`det_goldenRep`).

* `OnGoldenZ T z` (`T` acts on the golden plane as `z ∈ ℤ[φ]`) is the tree's `HeckeLadder.OnGolden T z.re (−z.im)`;
  it is additive and multiplicative in `T` (`onGoldenZ_add`, `onGoldenZ_mul`, `onGoldenZ_one`) and determines `z`
  (`onGoldenZ_unique`).
* **Every integer matrix commuting with `B₂(167)` and with the Fricke/Frobenius permutation `W = (4 6)(7 8)` acts on the
  golden plane through `ℤ[φ]`** (`golden_of_commute`), and every element of `ℤ[φ]` is so realised, by `a + b·B₂`
  (`golden_realised`). So the ring of such operators, restricted to the golden plane, is exactly `ℤ[φ]`: the maximal order,
  not a suborder (`golden_commutant`). The Hecke operators commute with `B₂` and `W`; the tree's
  `HeckeLadder.golden_hecke_table` gives the element for each `q ≤ 97`, and `hecke_elements` restates it in `ℤ[φ]`.
  `B₂` itself is `−ω`, so `ℤ[a₂] = ℤ[φ]` (`index_one`).

## 2. The surface as named statements, and what follows (proved from them)

Mathlib and the tree have no abelian varieties. `Surface` carries the outside theorems as fields, each tied to the
tree's data: Jacquet–Langlands at the ramified prime (`U₁₆₇` is the Frobenius permutation on the Brandt module, stated on
`g₁`), Atkin–Lehner–Li (`a_p = −w_p`), the weight-2 root number `ε = −w_N`, the functional equation `ε = (−1)^ord`,
the computed `L′(f₆, 1) ≠ 0` (Dokchitser), Kolyvagin–Logachev, and the Heegner and Kohnen data. From them:
`a167 = −1`, `w = 1`, `ε = −1` (`root_number`: from the tree's `frob_on_golden`), `ord = 1` (`analytic_rank_one`),
`rank A_f(ℚ) = 2` and Ш finite (`rank_two`, `sha_finite`), **`A_f(ℚ)/tors ≅ ℤ[φ]`** (`mordell_weil_golden`, from the
module theorem `rank_one_of_finrank_two` and the tree's `GoldenPID.isPrincipalIdealRing`), the Heegner points span
`ℤ[φ]·y_K` (`heegner_span`), and the Kohnen multiplier vanishes at the ten inert `d` of `Spectral.heegner_symbols`
(`kohnen_inert`).

**In the tree before this file**, used by name: `RH.ThesisCh4.HeckeLadder.OnGolden`, `golden_hecke_table`;
`RH.Connect.BrandtGolden.brandt_on_golden_vendored`, `frob167_comm_vendored`; `RH.ThesisCh4.Wmat`, `fricke_minus`;
`RH.ThesisCh4.frob_on_golden`; `RH.ThesisCh7.GoldenPID.{Zφ, norm_apply, norm_eq_zero, isPrincipalIdealRing}`;
`RH.ThesisCh7.Spectral.heegner_symbols`. The Brandt-side Atkin–Lehner hypothesis of November is
`RH.Connect.BrandtGolden.CuspidalFrobAL` (`golden_in_AL_plus_vendored`); here the sign enters through the newform's own
fields.

**Not here.** The abelian variety itself, its period `Ω = 7.3326…`, the heights, the 36 Heegner points (receipts 104,
109, 110) and the BSD ratio are computations; Kolyvagin–Logachev, Gross–Zagier and Shimura's construction stay named.
-/

namespace RH.ThesisCh5.GoldenSurface

open Matrix RH.Connect.BrandtGolden
open RH.ThesisCh7.GoldenPID (Zφ)
open RH.ThesisCh4.HeckeLadder (OnGolden)

/-! ## 1. `ℤ[φ]` on the golden plane -/

theorem omega_sq : (-goldBlock) * (-goldBlock) = (1 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) + (1 : ℤ) • (-goldBlock) := by
  decide

/-- **`ω ↦ −B₂`** on the golden plane: the real multiplication. -/
def goldenRep : Zφ →ₐ[ℤ] Matrix (Fin 2) (Fin 2) ℤ := QuadraticAlgebra.lift ⟨-goldBlock, omega_sq⟩

theorem goldenRep_apply (z : Zφ) : goldenRep z = z.re • (1 : Matrix (Fin 2) (Fin 2) ℤ) + z.im • (-goldBlock) := rfl

theorem goldenRep_entries (z : Zφ) : goldenRep z = !![z.re, z.im; z.im, z.re + z.im] := by
  rw [goldenRep_apply]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> simp [goldBlock]

/-- The real multiplication is faithful. -/
theorem goldenRep_injective : Function.Injective goldenRep := by
  intro z w h
  rw [goldenRep_entries, goldenRep_entries] at h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  simp at h0 h1
  exact QuadraticAlgebra.ext h0 h1

/-- **The determinant of the real multiplication is the norm** `x² + xy − y²`. -/
theorem det_goldenRep (z : Zφ) : (goldenRep z).det = z.norm := by
  rw [goldenRep_entries, RH.ThesisCh7.GoldenPID.norm_apply, det_fin_two_of]; ring

/-- `T` acts on the golden plane as `z ∈ ℤ[φ]`. -/
def OnGoldenZ (T : Matrix (Fin 15) (Fin 15) ℤ) (z : Zφ) : Prop := OnGolden T z.re (-z.im)

/-- In the golden basis: `T g₁ = x g₁ + y g₂`, `T g₂ = y g₁ + (x + y) g₂`, i.e. the matrix `goldenRep (x + yω)`. -/
theorem onGoldenZ_iff (T : Matrix (Fin 15) (Fin 15) ℤ) (z : Zφ) :
    OnGoldenZ T z ↔ T *ᵥ gold1 = z.re • gold1 + z.im • gold2 ∧ T *ᵥ gold2 = z.im • gold1 + (z.re + z.im) • gold2 := by
  unfold OnGoldenZ OnGolden
  rw [brandt_on_golden_vendored.1, brandt_on_golden_vendored.2]
  have e1 : z.re • gold1 + -z.im • -gold2 = z.re • gold1 + z.im • gold2 := by
    funext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  have e2 : z.re • gold2 + -z.im • (-gold1 - gold2) = z.im • gold1 + (z.re + z.im) • gold2 := by
    funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
  rw [e1, e2]

theorem onGoldenZ_one : OnGoldenZ 1 1 := by
  rw [onGoldenZ_iff, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]; simp

theorem onGoldenZ_add {S T : Matrix (Fin 15) (Fin 15) ℤ} {z w : Zφ} (hS : OnGoldenZ S z) (hT : OnGoldenZ T w) :
    OnGoldenZ (S + T) (z + w) := by
  rw [onGoldenZ_iff] at *
  refine ⟨?_, ?_⟩
  · rw [add_mulVec, hS.1, hT.1]; funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring
  · rw [add_mulVec, hS.2, hT.2]; funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring

/-- **Composition is multiplication in `ℤ[φ]`.** -/
theorem onGoldenZ_mul {S T : Matrix (Fin 15) (Fin 15) ℤ} {z w : Zφ} (hS : OnGoldenZ S z) (hT : OnGoldenZ T w) :
    OnGoldenZ (S * T) (z * w) := by
  rw [onGoldenZ_iff] at *
  refine ⟨?_, ?_⟩
  · rw [← mulVec_mulVec, hT.1, mulVec_add, mulVec_smul, mulVec_smul, hS.1, hS.2]; funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring
  · rw [← mulVec_mulVec, hT.2, mulVec_add, mulVec_smul, mulVec_smul, hS.1, hS.2]; funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring

/-- The element is determined by the operator. -/
theorem onGoldenZ_unique {T : Matrix (Fin 15) (Fin 15) ℤ} {z w : Zφ} (hz : OnGoldenZ T z) (hw : OnGoldenZ T w) :
    z = w := by
  rw [onGoldenZ_iff] at hz hw
  have h := hz.1.symm.trans hw.1
  have h4 := congrFun h 4
  have h7 := congrFun h 7
  simp [gold1, gold2] at h4 h7
  exact QuadraticAlgebra.ext h4 h7

/-- `W` acts on vectors by `v ↦ v ∘ frob`. -/
theorem Wmat_mulVec (v : Fin 15 → ℤ) : RH.ThesisCh4.Wmat *ᵥ v = fun i => v (frob167 i) := by
  funext i
  simp [RH.ThesisCh4.Wmat, mulVec, dotProduct]

theorem W_gold1 : RH.ThesisCh4.Wmat *ᵥ gold1 = -gold1 := by rw [Wmat_mulVec]; exact RH.ThesisCh4.frob_on_golden.1

theorem W_gold2 : RH.ThesisCh4.Wmat *ᵥ gold2 = -gold2 := by rw [Wmat_mulVec]; exact RH.ThesisCh4.frob_on_golden.2

/-- The `W`-odd integer vectors are the golden lattice `ℤg₁ ⊕ ℤg₂`. -/
theorem odd_is_golden (v : Fin 15 → ℤ) (hv : (fun i => v (frob167 i)) = -v) : v = v 4 • gold1 + v 7 • gold2 := by
  have e : ∀ i, v (frob167 i) = -v i := fun i => congrFun hv i
  have h0 := e 0; rw [show frob167 0 = 0 by decide] at h0
  have h1 := e 1; rw [show frob167 1 = 1 by decide] at h1
  have h2 := e 2; rw [show frob167 2 = 2 by decide] at h2
  have h3 := e 3; rw [show frob167 3 = 3 by decide] at h3
  have h4 := e 4; rw [show frob167 4 = 6 by decide] at h4
  have h5 := e 5; rw [show frob167 5 = 5 by decide] at h5
  have h7 := e 7; rw [show frob167 7 = 8 by decide] at h7
  have h9 := e 9; rw [show frob167 9 = 9 by decide] at h9
  have h10 := e 10; rw [show frob167 10 = 10 by decide] at h10
  have h11 := e 11; rw [show frob167 11 = 11 by decide] at h11
  have h12 := e 12; rw [show frob167 12 = 12 by decide] at h12
  have h13 := e 13; rw [show frob167 13 = 13 by decide] at h13
  have h14 := e 14; rw [show frob167 14 = 14 by decide] at h14
  funext i
  fin_cases i <;> simp [gold1, gold2] <;> omega

theorem W_brandt : RH.ThesisCh4.Wmat * brandt167 = brandt167 * RH.ThesisCh4.Wmat := by decide +kernel

/-- **Every operator commuting with `B₂(167)` and `W` acts on the golden plane through `ℤ[φ]`**: the element is
`x + yω` with `T g₁ = x g₁ + y g₂`. -/
theorem golden_of_commute (T : Matrix (Fin 15) (Fin 15) ℤ) (hB : T * brandt167 = brandt167 * T)
    (hW : T * RH.ThesisCh4.Wmat = RH.ThesisCh4.Wmat * T) :
    OnGoldenZ T ⟨(T *ᵥ gold1) 4, (T *ᵥ gold1) 7⟩ := by
  set u := T *ᵥ gold1 with hu_def
  have hu_odd : (fun i => u (frob167 i)) = -u := by
    rw [← Wmat_mulVec, hu_def, mulVec_mulVec, ← hW, ← mulVec_mulVec, W_gold1, mulVec_neg]
  have hu := odd_is_golden u hu_odd
  have hBv : T *ᵥ (brandt167 *ᵥ gold1) = brandt167 *ᵥ u := by rw [mulVec_mulVec, hB, ← mulVec_mulVec]
  rw [brandt_on_golden_vendored.1, mulVec_neg, hu, mulVec_add, mulVec_smul, mulVec_smul,
    brandt_on_golden_vendored.1, brandt_on_golden_vendored.2] at hBv
  rw [onGoldenZ_iff]
  refine ⟨hu, ?_⟩
  funext i
  have := congrFun hBv i
  simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at this ⊢
  linarith

/-- Every element of `ℤ[φ]` is realised, by `x − y·B₂`, which commutes with `B₂` and `W`. -/
theorem golden_realised (z : Zφ) :
    let T := z.re • (1 : Matrix (Fin 15) (Fin 15) ℤ) + (-z.im) • brandt167
    T * brandt167 = brandt167 * T ∧ T * RH.ThesisCh4.Wmat = RH.ThesisCh4.Wmat * T ∧ OnGoldenZ T z := by
  intro T
  refine ⟨?_, ?_, ?_⟩
  · simp only [T, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  · simp only [T, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, W_brandt]
  · unfold OnGoldenZ OnGolden
    exact ⟨by simp only [T, add_mulVec, smul_mulVec, one_mulVec], by simp only [T, add_mulVec, smul_mulVec, one_mulVec]⟩

/-- **The golden commutant is exactly `ℤ[φ]`**: restricted to the golden plane, the operators commuting with `B₂(167)` and
`W` form the ring `ℤ[φ]` (each acts through exactly one element, every element occurs, sums and products match), and
`ℤ[φ] → M₂(ℤ)` is faithful. This is the real multiplication by the maximal order, on the network. -/
theorem golden_commutant :
    (∀ T : Matrix (Fin 15) (Fin 15) ℤ, T * brandt167 = brandt167 * T → T * RH.ThesisCh4.Wmat = RH.ThesisCh4.Wmat * T →
      ∃! z : Zφ, OnGoldenZ T z) ∧
    (∀ z : Zφ, ∃ T : Matrix (Fin 15) (Fin 15) ℤ, T * brandt167 = brandt167 * T ∧
      T * RH.ThesisCh4.Wmat = RH.ThesisCh4.Wmat * T ∧ OnGoldenZ T z) ∧
    Function.Injective goldenRep :=
  ⟨fun T hB hW => ⟨_, golden_of_commute T hB hW, fun _ hw => onGoldenZ_unique hw (golden_of_commute T hB hW)⟩,
    fun z => ⟨_, golden_realised z⟩, goldenRep_injective⟩

/-- **`ℤ[a₂] = ℤ[φ]`** (index 1): `B₂` acts as `−ω`, and every element is `x + y·(−ω)`. The discriminant of
`T² + T − 1` is `5`, that of `ℚ(√5)`. -/
theorem index_one : OnGoldenZ brandt167 (-QuadraticAlgebra.omega) ∧
    (∀ z : Zφ, z = (z.re : Zφ) + ((-z.im : ℤ) : Zφ) * (-QuadraticAlgebra.omega)) ∧ (1 : ℤ) ^ 2 - 4 * (-1) = 5 := by
  refine ⟨?_, fun z => ?_, by norm_num⟩
  · unfold OnGoldenZ OnGolden; simp
  · ext <;> simp

open RH.ThesisCh4.HeckeLadder in
/-- **The Hecke eigenvalues of the golden form, as elements of `ℤ[φ]`** (the tree's table, `q ≤ 13`): `T₃ = −1 + ω`,
`T₅ = −1`, `T₇ = −2 − ω`, `T₁₁ = 0`, `T₁₃ = −3 + ω` on the golden plane. -/
theorem hecke_elements :
    OnGoldenZ B3 ⟨-1, 1⟩ ∧ OnGoldenZ B5 ⟨-1, 0⟩ ∧ OnGoldenZ B7 ⟨-2, -1⟩ ∧ OnGoldenZ B11 ⟨0, 0⟩ ∧
      OnGoldenZ B13 ⟨-3, 1⟩ := by
  obtain ⟨h3, h5, h7, h11, h13, -⟩ := golden_hecke_table
  exact ⟨by simpa [OnGoldenZ] using h3, by simpa [OnGoldenZ] using h5, by simpa [OnGoldenZ] using h7,
    by simpa [OnGoldenZ] using h11, by simpa [OnGoldenZ] using h13⟩

/-! ## 2. Module theory: a torsion-free `ℤ[φ]`-module of `ℤ`-rank 2 is `ℤ[φ]` -/

instance : NoZeroDivisors Zφ where
  eq_zero_or_eq_zero_of_mul_eq_zero {z w} h := by
    have h0 : (z * w).norm = 0 := by rw [h, RH.ThesisCh7.GoldenPID.norm_apply]; simp
    have hn : z.norm * w.norm = 0 := by rw [← map_mul]; exact h0
    rcases mul_eq_zero.1 hn with h | h
    · exact Or.inl (RH.ThesisCh7.GoldenPID.norm_eq_zero h)
    · exact Or.inr (RH.ThesisCh7.GoldenPID.norm_eq_zero h)

instance : IsDomain Zφ := NoZeroDivisors.to_isDomain Zφ

/-- **A finitely generated torsion-free `ℤ[φ]`-module of `ℤ`-rank 2 is free of rank one**: `ℤ[φ]` is a principal ideal
domain (the tree's `GoldenPID`), so the module is free; `2 = [ℤ[φ] : ℤ]·rank`, so the rank is 1. -/
theorem rank_one_of_finrank_two (M : Type*) [AddCommGroup M] [Module Zφ M] [Module.Finite Zφ M]
    [Module.IsTorsionFree Zφ M] (h : Module.finrank ℤ M = 2) : Nonempty (M ≃ₗ[Zφ] Zφ) := by
  have := RH.ThesisCh7.GoldenPID.isPrincipalIdealRing
  have : Module.Free Zφ M := Module.free_of_finite_type_torsion_free'
  have h2 := Module.finrank_mul_finrank ℤ Zφ M
  rw [(QuadraticAlgebra.finrank_eq_two 1 1), h] at h2
  have h1 : Module.finrank Zφ M = 1 := by omega
  exact ⟨(Module.finBasisOfFinrankEq Zφ M h1).equivFun.trans (LinearEquiv.funUnique (Fin 1) Zφ Zφ)⟩

/-! ## 3. The golden surface, as named statements -/

instance fact167 : Fact (Nat.Prime 167) := ⟨by norm_num⟩

/-- **The golden abelian surface `A_f`, `f = f₆ = 167.2.a.a`, with the outside theorems as fields.**

* `MW` is `A_f(ℚ)/tors`, a finitely generated torsion-free module over `End(A_f) = ℤ[φ]` (Shimura 1971, Thm 7.14, with
  the index-1 computation `index_one`; Mordell–Weil).
* `a167`, `w`, `ε`, `ord`: the Hecke eigenvalue at 167, the Atkin–Lehner eigenvalue, the root number, the order of vanishing
  of `L(f^σ, s)` at `s = 1` (the same at both real places).
* `frobenius_is_U`: Jacquet–Langlands at the ramified prime: on the Brandt module `U₁₆₇ = a₁₆₇` is the Frobenius
  permutation `j ↦ j¹⁶⁷` (Eichler; stated on the golden vector `g₁`).
* `atkinLehnerLi`: `a_p = −w_p` for `p ‖ N` (Atkin–Lehner 1970, Li 1975).
* `rootNumber_eq`: in weight 2 at prime level, `ε = −w_N`.
* `functional_equation`: `ε = (−1)^ord`.
* `derivative_nonzero`: `L′(f₆^σ, 1) ≠ 0` (Dokchitser at 120 bits: `0.8196…`, `1.1167…`; by Gross–Zagier, a Heegner point of
  non-zero height), i.e. `ord ≤ 1`.
* `kolyvaginLogachev`: analytic rank one at each place gives `rank A_f(ℚ) = [K_f : ℚ] = 2` and Ш finite (Kolyvagin–Logachev
  1989).
* `yK`, `heegner`, `gkz`: the Heegner points `y_D`, and Gross–Kohnen–Zagier (Math. Ann. 278, 1987) on the rank-one line:
  `y_D = c(|D|)·y_K`, with `c` the Kohnen coefficients (`kohnen`) normalised by `c(20) = 1`, so `y_{−20} = y_K`
  (`heegner_unit`). Receipt 109's finding that every `c` is `c₀·φᵏ` with `c₀ ∈ {±1, ±√5, ±2}` holds below `200`
  (`heegner_norms_below_200`) and fails past it (`c(571) = −3`, `heegner_571`); the earlier field stating it for every `D`
  (`heegner_multiplier`) contradicted Tom's table and is removed, 2027-01-01.
* `kohnen`, `kohnen_sign`, `kohnen_table`: the weight-3/2 Kohnen coefficients of `f₆` (Gross–Kohnen–Zagier, receipt 110), in
  `ℤ[φ]`, zero where `(−d | 167) = −1` (Kohnen's sign condition), equal to Tom's table `RH.ThesisCh7.Kohnen.c` for `n ≤ 1000`
  (retyped from `ℤ → ℤ`, which cannot hold `−φ`, 2027-01-01). -/
structure Surface where
  MW : Type
  [instGroup : AddCommGroup MW]
  [instModule : Module Zφ MW]
  [instFinite : Module.Finite Zφ MW]
  [instTorsionFree : Module.IsTorsionFree Zφ MW]
  Sha : Type
  a167 : ℤ
  w : ℤ
  ε : ℤ
  ord : ℕ
  frobenius_is_U : RH.ThesisCh4.Wmat *ᵥ gold1 = a167 • gold1
  atkinLehnerLi : a167 = -w
  rootNumber_eq : ε = -w
  functional_equation : ε = (-1) ^ ord
  derivative_nonzero : ord ≤ 1
  kolyvaginLogachev : ord = 1 → Module.finrank ℤ MW = 2 ∧ Finite Sha
  yK : MW
  heegner : ℤ → MW
  kohnen : ℤ → Zφ
  kohnen_sign : ∀ d : ℤ, legendreSym 167 (-d) = -1 → kohnen d = 0
  kohnen_table : ∀ n : ℕ, n ≤ 1000 → kohnen n = RH.ThesisCh7.Kohnen.c n
  gkz : ∀ D : ℤ, heegner D = kohnen (-D) • yK

attribute [instance] Surface.instGroup Surface.instModule Surface.instFinite
  Surface.instTorsionFree

variable (A : Surface)

/-- **`a₁₆₇ = −1`, `w₁₆₇ = +1`, root number `−1`**: the Frobenius permutation is `−1` on the golden plane (the tree's
`frob_on_golden`, the Fricke sign `fricke_minus`). -/
theorem root_number : A.a167 = -1 ∧ A.w = 1 ∧ A.ε = -1 := by
  have h := A.frobenius_is_U
  rw [W_gold1] at h
  have h4 := congrFun h 4
  simp [gold1] at h4
  have ha : A.a167 = -1 := by linarith
  have hw : A.w = 1 := by have := A.atkinLehnerLi; linarith
  exact ⟨ha, hw, by rw [A.rootNumber_eq, hw]⟩

/-- **`L(f₆, 1) = 0` to odd order, and the order is exactly one.** -/
theorem analytic_rank_one : Odd A.ord ∧ A.ord = 1 := by
  have he := A.functional_equation
  rw [(root_number A).2.2] at he
  have hodd : Odd A.ord := by
    rcases Nat.even_or_odd A.ord with h | h
    · rw [h.neg_one_pow] at he; norm_num at he
    · exact h
  refine ⟨hodd, ?_⟩
  obtain ⟨k, hk⟩ := hodd
  have := A.derivative_nonzero
  omega

/-- **`rank A_f(ℚ) = 2`** (Kolyvagin–Logachev on the analytic rank one). -/
theorem rank_two : Module.finrank ℤ A.MW = 2 := (A.kolyvaginLogachev (analytic_rank_one A).2).1

/-- **Ш(A_f) is finite.** -/
theorem sha_finite : Finite A.Sha := (A.kolyvaginLogachev (analytic_rank_one A).2).2

/-- **`A_f(ℚ)/tors ≅ ℤ[φ]`**: the Mordell–Weil group is one `ℤ[φ]`-line, every rational point `(a + bφ)P`. -/
theorem mordell_weil_golden : Nonempty (A.MW ≃ₗ[Zφ] Zφ) := rank_one_of_finrank_two A.MW (rank_two A)

/-- `y_{−20} = y_K`: Gross–Kohnen–Zagier at `c(20) = 1`. -/
theorem heegner_unit : A.heegner (-20) = A.yK := by
  have h := A.kohnen_table 20 (by norm_num)
  rw [A.gkz, show -(-20 : ℤ) = ((20 : ℕ) : ℤ) by norm_num, h, RH.ThesisCh7.Kohnen.chapter_values.2.1, one_smul]

/-- **The Heegner points generate the `ℤ[φ]`-line of `y_K`.** -/
theorem heegner_span : Submodule.span Zφ (Set.range A.heegner) = Submodule.span Zφ {A.yK} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨D, rfl⟩
    rw [A.gkz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff, ← heegner_unit A]
    exact Submodule.subset_span ⟨-20, rfl⟩

/-- **Receipt 109, below 200.** `y_{−n} = c(n)·y_K` with `N(c(n)) ∈ {0, ±1, ±4, ±5}` for `n < 200`. -/
theorem heegner_norms_below_200 (n : ℕ) (hn : n < 200) :
    A.heegner (-n) = RH.ThesisCh7.Kohnen.c n • A.yK ∧
      ([0, 1, -1, 4, -4, 5, -5] : List ℤ).contains (RH.ThesisCh7.Kohnen.normP (RH.ThesisCh7.Kohnen.cP n)) = true := by
  refine ⟨?_, ?_⟩
  · rw [A.gkz, neg_neg, A.kohnen_table n (by omega)]
  · have := RH.ThesisCh7.Kohnen.norms_below_200
    rw [List.all_eq_true] at this
    exact this n (List.mem_range.2 hn)

/-- **Past 200.** `y_{−571} = −3·y_K`, and `N(−3) = 9`: not `c₀·φᵏ` with `c₀ ∈ {±1, ±√5, ±2}`. -/
theorem heegner_571 : A.heegner (-571) = RH.ThesisCh7.Kohnen.c 571 • A.yK ∧
    RH.ThesisCh7.Kohnen.cP 571 = (-3, 0) ∧ RH.ThesisCh7.Kohnen.normP (RH.ThesisCh7.Kohnen.cP 571) = 9 := by
  refine ⟨?_, RH.ThesisCh7.Kohnen.c571⟩
  rw [A.gkz, show -(-571 : ℤ) = ((571 : ℕ) : ℤ) by norm_num, A.kohnen_table 571 (by norm_num)]

/-- The Heegner multipliers' norms: `N(φ) = −1`, `N(√5) = −5`, `N(2) = 4`; so `±φᵏ` are units and the others are not. -/
theorem multiplier_norms : (QuadraticAlgebra.omega : Zφ).norm = -1 ∧ (2 * QuadraticAlgebra.omega - 1 : Zφ).norm = -5 ∧
    (2 : Zφ).norm = 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [RH.ThesisCh7.GoldenPID.norm_apply] <;>
    simp [QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im, QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat,
      QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

/-- **The Kohnen multiplier vanishes at the inert discriminants** `d = 1, 2, 3, 4, 7, 8, 11, 19, 24, 31` (every cell of the
vacuum), by Kohnen's sign condition on the tree's `(−d | 167) = −1` (`Spectral.heegner_symbols`). -/
theorem kohnen_inert : ∀ d ∈ ([1, 2, 3, 4, 7, 8, 11, 19, 24, 31] : List ℤ), A.kohnen d = 0 :=
  fun d hd => A.kohnen_sign d (RH.ThesisCh7.Spectral.heegner_symbols.1 d hd)

/-- **The Kohnen multipliers at the chapter's discriminants**, from Tom's table (`RH.ThesisCh7.Kohnen.chapter_values`):
`c(15) = −φ`, `c(20) = 1`, `c(43) = −1/φ`, `c(163) = 2`, `c(67) = −φ²`. -/
theorem kohnen_values :
    A.kohnen 15 = -RH.ThesisCh7.Kohnen.φ ∧ A.kohnen 20 = 1 ∧ A.kohnen 43 = -(RH.ThesisCh7.Kohnen.φ - 1) ∧
      A.kohnen 163 = 2 ∧ A.kohnen 67 = -(RH.ThesisCh7.Kohnen.φ + 1) := by
  obtain ⟨h15, h20, -, h43, -, -, -, -, h163, -⟩ := RH.ThesisCh7.Kohnen.chapter_values
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← h15]; exact_mod_cast A.kohnen_table 15 (by norm_num)
  · rw [← h20]; exact_mod_cast A.kohnen_table 20 (by norm_num)
  · rw [← h43]; exact_mod_cast A.kohnen_table 43 (by norm_num)
  · rw [← h163]; exact_mod_cast A.kohnen_table 163 (by norm_num)
  · rw [← RH.ThesisCh7.Kohnen.c67_correction]; exact_mod_cast A.kohnen_table 67 (by norm_num)

/-- **Item 77: the moduli counts.** The moduli of abelian surfaces with real multiplication by `𝒪_K` is the Hilbert modular
surface `ℍ^[K:ℚ]/SL(𝒪_K ⊕ 𝔡⁻¹)` (named: Goren, *Lectures on Hilbert modular varieties* I.1; van der Geer IX–X), of
dimension `[K : ℚ] = rank_ℤ ℤ[φ] = 2`, against the `j`-line's `1`: the golden sector is not an elliptic modulus. -/
theorem moduli_dims : Module.finrank ℤ Zφ = 2 ∧ Module.finrank ℤ ℤ = 1 :=
  ⟨(QuadraticAlgebra.finrank_eq_two 1 1), Module.finrank_self ℤ⟩

end RH.ThesisCh5.GoldenSurface

#print axioms RH.ThesisCh5.GoldenSurface.goldenRep_injective
#print axioms RH.ThesisCh5.GoldenSurface.det_goldenRep
#print axioms RH.ThesisCh5.GoldenSurface.onGoldenZ_mul
#print axioms RH.ThesisCh5.GoldenSurface.golden_of_commute
#print axioms RH.ThesisCh5.GoldenSurface.golden_commutant
#print axioms RH.ThesisCh5.GoldenSurface.index_one
#print axioms RH.ThesisCh5.GoldenSurface.hecke_elements
#print axioms RH.ThesisCh5.GoldenSurface.rank_one_of_finrank_two
#print axioms RH.ThesisCh5.GoldenSurface.root_number
#print axioms RH.ThesisCh5.GoldenSurface.analytic_rank_one
#print axioms RH.ThesisCh5.GoldenSurface.rank_two
#print axioms RH.ThesisCh5.GoldenSurface.sha_finite
#print axioms RH.ThesisCh5.GoldenSurface.mordell_weil_golden
#print axioms RH.ThesisCh5.GoldenSurface.heegner_span
#print axioms RH.ThesisCh5.GoldenSurface.heegner_unit
#print axioms RH.ThesisCh5.GoldenSurface.heegner_norms_below_200
#print axioms RH.ThesisCh5.GoldenSurface.heegner_571
#print axioms RH.ThesisCh5.GoldenSurface.multiplier_norms
#print axioms RH.ThesisCh5.GoldenSurface.kohnen_inert
#print axioms RH.ThesisCh5.GoldenSurface.moduli_dims
