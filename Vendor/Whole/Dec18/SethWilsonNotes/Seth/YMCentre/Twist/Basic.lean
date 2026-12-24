import Mathlib

/-!
# 't Hooft twist classes on `ℤ₂⁶`: definitions (`YMCentre/Twist/Basic.lean`)

Unit TWIST-LEAN. Exact finite combinatorics of the owner's twist structure. Nothing here is about the
Yang–Mills measure: every spectrum `Z : Tw → ℝ` is arbitrary, and the owner's theorems enter only as
explicit hypotheses on `Z`.

Sources (owner's September corpus, read-only, `ym-2026-09/docs/preprint_YM_mass_gap_v2-10.tex`, `v2-10`):
* def:twists (v2-10:173-180): "its class `n = [Σ] ∈ H²(T⁴;ℤ₂)` has components `n_{μν}` ... We write
  `m = (m_s, m_t) ∈ ℤ₂³ × ℤ₂³` for the spatial (`ij`) and temporal (`0i`) components, and
  `q(n) = n01 n23 + n02 n13 + n03 n12` for the cup-square. The 36 classes with `q = 0` are soft ...,
  the 28 with `q = 1` are hard".
* thm:duality (v2-10:253-259): "For each `m_s ∈ ℤ₂³` and `k ∈ ℤ₂³`,
  `Z_e[m_s,k] := ∑_{m_t ∈ ℤ₂³} (-1)^{k·m_t} Z[m_s,m_t] = 8 Tr_{H_{m_s}}[P_k T^{L_t}] ≥ 0`".
  Only the inequality is used, as the hypothesis `Duality` (time axis 0) or `DualityAll` (every axis).
* thm:loop (v2-10:322-324): "`H` the 64×64 character matrix of `ℤ₂⁶` with respect to the intersection
  pairing and `D = H/8`" (`DZ`).
* sec:lock (v2-10:359-361): "`Z̄_soft = (1/35) ∑_{q(m)=0, m≠0} Z[m]/Z[0]` and
  `Z̄_hard = (1/28) ∑_{q(m)=1} Z[m]/Z[0]`. Under the symmetry group `S₄` of the cubic torus ..."

Planes are indexed `0 = (01), 1 = (02), 2 = (03), 3 = (12), 4 = (13), 5 = (23)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Twist

open Finset

/-- A twist class `n ∈ H²(T⁴;ℤ₂) = ℤ₂⁶`, planes `(01),(02),(03),(12),(13),(23)`. -/
abbrev Tw := Fin 6 → ZMod 2

/-- The owner's cup-square `q(n) = n01 n23 + n02 n13 + n03 n12` (v2-10:177). -/
def q (n : Tw) : ZMod 2 := n 0 * n 5 + n 1 * n 4 + n 2 * n 3

/-- The intersection pairing `B(e,n) = ∫ e ∪ n` on `H²(T⁴;ℤ₂)` (thm:loop, v2-10:323). -/
def pair (e n : Tw) : ZMod 2 :=
  e 0 * n 5 + e 5 * n 0 + e 1 * n 4 + e 4 * n 1 + e 2 * n 3 + e 3 * n 2

/-- `B` is the polarisation of the cup-square. -/
theorem pair_eq (e n : Tw) : pair e n = q (e + n) - q e - q n := by
  simp only [pair, q, Pi.add_apply]; ring

/-- Temporal/spatial split for time axis `0`: `m_t = (n01, n02, n03)`, `m_s = (n12, n13, n23)`. -/
def tw (mt ms : Fin 3 → ZMod 2) : Tw := ![mt 0, mt 1, mt 2, ms 0, ms 1, ms 2]

/-- `k · m` on `ℤ₂³`; `k_i` pairs with `n_{0i}` (the owner's `P_k`, v2-10:188). -/
def dot (k m : Fin 3 → ZMod 2) : ZMod 2 := k 0 * m 0 + k 1 * m 1 + k 2 * m 2

/-- The owner's `Z_e[m_s,k] = ∑_{m_t} (-1)^{k·m_t} Z[m_s,m_t]` (thm:duality, v2-10:257). -/
def Ze (Z : Tw → ℝ) (ms k : Fin 3 → ZMod 2) : ℝ :=
  ∑ mt, (-1 : ℝ) ^ (dot k mt).val * Z (tw mt ms)

/-- thm:duality with time axis `0`, as a hypothesis on `Z`: every `Z_e[m_s,k] ≥ 0`. -/
def Duality (Z : Tw → ℝ) : Prop := ∀ ms k : Fin 3 → ZMod 2, 0 ≤ Ze Z ms k

/-- The owner's `D = H/8`: `(DZ)[e] = (1/8) ∑_n (-1)^{B(e,n)} Z[n]` (thm:loop, v2-10:322-324). -/
def DZ (Z : Tw → ℝ) (e : Tw) : ℝ := (1 / 8) * ∑ n, (-1 : ℝ) ^ (pair e n).val * Z n

/-- Endpoints of each plane. -/
def ends : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Index of the plane `{a, b}` (`a ≠ b`; the diagonal entries are never used). -/
def plane : Fin 4 → Fin 4 → Fin 6 :=
  ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]]

/-- Axis relabelling by `σ ∈ S₄` on twist classes: `(act σ n)_{ab} = n_{σa σb}`. -/
def act (σ : Equiv.Perm (Fin 4)) (n : Tw) : Tw :=
  fun p => n (plane (σ (ends p).1) (σ (ends p).2))

/-- "`S₄` symmetry of the cubic torus" (sec:lock, v2-10:361; thm:lock, v2-10:366). -/
def S4Symm (Z : Tw → ℝ) : Prop := ∀ (σ : Equiv.Perm (Fin 4)) (n : Tw), Z (act σ n) = Z n

/-- thm:duality with time axis `μ`: `swap 0 μ` relabels axis `μ` as time, then slice as in `Ze`.
The temporal planes `(μ i)` carry `m_t` and the spatial planes carry `m_s`, with `k_i` paired with
the temporal plane it labels; the base point is `m_t = 0`, as in thm:duality. -/
def DualityAt (Z : Tw → ℝ) (μ : Fin 4) : Prop :=
  ∀ ms k : Fin 3 → ZMod 2,
    0 ≤ ∑ mt, (-1 : ℝ) ^ (dot k mt).val * Z (act (Equiv.swap 0 μ) (tw mt ms))

/-- thm:lock's "Theorem duality (positivity in every slicing)" (v2-10:366). -/
def DualityAll (Z : Tw → ℝ) : Prop := ∀ μ : Fin 4, DualityAt Z μ

/-- `Z̄_soft = (1/35) ∑_{q(m)=0, m≠0} Z[m]/Z[0]` (v2-10:360). -/
def zSoft (Z : Tw → ℝ) : ℝ := (1 / 35) * ∑ n ∈ univ.filter (fun n => q n = 0 ∧ n ≠ 0), Z n / Z 0

/-- `Z̄_hard = (1/28) ∑_{q(m)=1} Z[m]/Z[0]` (v2-10:360). -/
def zHard (Z : Tw → ℝ) : ℝ := (1 / 28) * ∑ n ∈ univ.filter (fun n => q n = 1), Z n / Z 0

/-! ### Finite enumeration helpers (reduce sums and `∀` over `ℤ₂³`, `ℤ₂⁶` to `ZMod 2` variables) -/

/-- `ℤ₂³` as a triple. -/
def e3 : ZMod 2 × ZMod 2 × ZMod 2 ≃ (Fin 3 → ZMod 2) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl

/-- The temporal/spatial split is a bijection `ℤ₂³ × ℤ₂³ ≃ ℤ₂⁶`. -/
def twEquiv : (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2) ≃ Tw where
  toFun p := tw p.1 p.2
  invFun n := (![n 0, n 1, n 2], ![n 3, n 4, n 5])
  left_inv p := by
    obtain ⟨a, b⟩ := p
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i <;> rfl
  right_inv n := by funext i; fin_cases i <;> rfl

theorem sum3 {M : Type*} [AddCommMonoid M] (f : (Fin 3 → ZMod 2) → M) :
    ∑ v, f v = ∑ a, ∑ b, ∑ c, f ![a, b, c] := by
  rw [← e3.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

theorem sum_split {M : Type*} [AddCommMonoid M] (f : Tw → M) :
    ∑ n, f n = ∑ mt, ∑ ms, f (tw mt ms) := by
  rw [← twEquiv.sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_tw {M : Type*} [AddCommMonoid M] (f : Tw → M) :
    ∑ n, f n = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f (tw ![a, b, c] ![d, e, g]) := by
  rw [sum_split, sum3]
  simp only [sum3]

theorem forall3 {P : (Fin 3 → ZMod 2) → Prop} (h : ∀ a b c : ZMod 2, P ![a, b, c])
    (v : Fin 3 → ZMod 2) : P v := by
  have hv : ![v 0, v 1, v 2] = v := e3.right_inv v
  rw [← hv]; exact h _ _ _

theorem forall_tw {P : Tw → Prop} (h : ∀ a b c d e g : ZMod 2, P (tw ![a, b, c] ![d, e, g]))
    (n : Tw) : P n := by
  have hn : tw ![n 0, n 1, n 2] ![n 3, n 4, n 5] = n := twEquiv.right_inv n
  rw [← hn]; exact h _ _ _ _ _ _

theorem zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

end YMCentre.Twist
