import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Raising four indices with a Kerr–Schild metric

`S4 f = Σ_{pqrs} f p q r s`. For a tensor `T` with the symmetries of a curvature tensor and an inverse metric
`diag(ε) − H k k` with `k` null, `S4 (T · raised T) = S4 (ε⁴ T²) − 4 H Σ ε³ V²`, `V` the contraction of `T` with `k`
(`kret_raise`), provided the contraction of `V` with `k` is a multiple of `k k`.

* `S4_KN_zero`: such a `T` is orthogonal to `k_p k_s Z_{qr} + k_q k_r Z_{ps} − k_p k_r Z_{qs} − k_q k_s Z_{pr}`.
* `sumV_zero`: `Σ ε³ V² = 0` for `V_{qrs} = k_s x_{qr} − k_r x_{qs} + k_q y_{rs}` with `x` killed by `k`.

On the proof path: the contraction `R_{abcd} R^{abcd}` in `RH.MPHole.kretschmann_eq_flat`.
-/

set_option autoImplicit false

namespace RH.MPHole

variable {ι : Type*} [Fintype ι]

/-- `Σ_{pqrs} f p q r s`. -/
def S4 (f : ι → ι → ι → ι → ℝ) : ℝ := ∑ p, ∑ q, ∑ r, ∑ s, f p q r s

theorem S4_congr {f g : ι → ι → ι → ι → ℝ} (h : ∀ p q r s, f p q r s = g p q r s) : S4 f = S4 g := by
  rw [show f = g from funext fun p => funext fun q => funext fun r => funext fun s => h p q r s]

theorem S4_add (f g : ι → ι → ι → ι → ℝ) : S4 (fun p q r s => f p q r s + g p q r s) = S4 f + S4 g := by
  simp only [S4, Finset.sum_add_distrib]

theorem S4_smul (c : ℝ) (f : ι → ι → ι → ι → ℝ) : S4 (fun p q r s => c * f p q r s) = c * S4 f := by
  simp only [S4, Finset.mul_sum]

theorem S4_swap12 (f : ι → ι → ι → ι → ℝ) : S4 f = S4 fun p q r s => f q p r s := Finset.sum_comm

theorem S4_swap34 (f : ι → ι → ι → ι → ℝ) : S4 f = S4 fun p q r s => f p q s r :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem S4_swap23 (f : ι → ι → ι → ι → ℝ) : S4 f = S4 fun p q r s => f p r q s :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The exchange of the two pairs. -/
theorem S4_pair (f : ι → ι → ι → ι → ℝ) : S4 f = S4 fun p q r s => f r s p q := by
  rw [S4_swap23 f, S4_swap12, S4_swap34, S4_swap23]

/-- The first index summed innermost. -/
theorem S4_in1 (f : ι → ι → ι → ι → ℝ) : S4 f = ∑ q, ∑ r, ∑ s, ∑ p, f p q r s := by
  unfold S4
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_comm

variable {ε k : ι → ℝ} {H lam : ℝ} {T : ι → ι → ι → ι → ℝ} {V : ι → ι → ι → ℝ}

/-- The symmetries of a curvature tensor, and its contractions with `k`. -/
structure Curv (ε k : ι → ℝ) (lam : ℝ) (T : ι → ι → ι → ι → ℝ) (V : ι → ι → ι → ℝ) : Prop where
  kk : ∑ p, ε p * k p * k p = 0
  anti : ∀ p q r s, T p q r s = -T q p r s
  pair : ∀ p q r s, T p q r s = T r s p q
  c1 : ∀ q r s, ∑ p, ε p * k p * T p q r s = V q r s
  v2 : ∀ q s, ∑ r, ε r * k r * V q r s = -(lam / 2) * (k q * k s)

namespace Curv

variable (h : Curv ε k lam T V)
include h

theorem anti' (p q r s : ι) : T p q r s = -T p q s r := by rw [h.pair, h.anti, ← h.pair]

theorem c2 (p r s : ι) : ∑ q, ε q * k q * T p q r s = -V p r s := by
  rw [← h.c1, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun q _ => by rw [h.anti p q r s]; ring

theorem c3 (p q s : ι) : ∑ r, ε r * k r * T p q r s = V s p q := by
  rw [← h.c1]; exact Finset.sum_congr rfl fun r _ => by rw [h.pair p q r s]

theorem c4 (p q r : ι) : ∑ s, ε s * k s * T p q r s = -V r p q := by
  rw [← h.c2]; exact Finset.sum_congr rfl fun s _ => by rw [h.pair p q r s]

theorem v3 (q r : ι) : ∑ s, ε s * k s * V q r s = lam / 2 * (k q * k r) := by
  have hV : ∀ s, V q r s = -V q s r := fun s => by
    rw [← h.c1, ← h.c1, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [h.anti' p q r s]; ring
  have h2 := h.v2 q r
  have : ∑ s, ε s * k s * V q r s = -∑ s, ε s * k s * V q s r := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [hV]; ring
  rw [this, h2]; ring

theorem v1 (r s : ι) : ∑ q, ε q * k q * V q r s = 0 := by
  have h1 : ∑ q, ε q * k q * V q r s = ∑ q, ∑ p, ε q * k q * (ε p * k p * T p q r s) :=
    Finset.sum_congr rfl fun q _ => by rw [← h.c1, Finset.mul_sum]
  have h2 : ∑ q, ∑ p, ε q * k q * (ε p * k p * T p q r s) = -∑ q, ∑ p, ε q * k q * (ε p * k p * T p q r s) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ => by rw [h.anti q p r s]; ring
  linarith

/-- `T` is orthogonal to `k_p k_s Z_{qr} + k_q k_r Z_{ps} − k_p k_r Z_{qs} − k_q k_s Z_{pr}`. -/
theorem S4_KN_zero {Z : ι → ι → ℝ} {z : ℝ} (hZ : ∀ r, ∑ q, ε q * k q * Z q r = z * k r) :
    S4 (fun p q r s => ε p * ε q * ε r * ε s * (T p q r s *
      (k p * k s * Z q r + k q * k r * Z p s - k p * k r * Z q s - k q * k s * Z p r))) = 0 := by
  set F : ι → ι → ι → ι → ℝ := fun p q r s => ε p * ε q * ε r * ε s * (T p q r s * (k p * k s * Z q r)) with hF
  have h1 : S4 F = 0 := by
    rw [S4_in1]
    have e1 : ∀ q r, ∑ s, ∑ p, F p q r s = lam / 2 * (ε q * k q * (ε r * k r) * Z q r) := by
      intro q r
      have : ∑ s, ∑ p, F p q r s = ε q * ε r * Z q r * ∑ s, ε s * k s * ∑ p, ε p * k p * T p q r s := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => by rw [hF]; ring
      rw [this, Finset.sum_congr rfl fun s _ => by rw [h.c1], h.v3]; ring
    have e2 : ∑ q, ∑ r, lam / 2 * (ε q * k q * (ε r * k r) * Z q r)
        = lam / 2 * z * ∑ r, ε r * k r * k r := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : ∑ q, lam / 2 * (ε q * k q * (ε r * k r) * Z q r) = lam / 2 * (ε r * k r) * ∑ q, ε q * k q * Z q r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
      rw [this, hZ]; ring
    rw [Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => e1 q r, e2, h.kk, mul_zero]
  have h2 : S4 (fun p q r s => ε p * ε q * ε r * ε s * (T p q r s * (k q * k r * Z p s))) = 0 := by
    rw [S4_swap12, S4_swap34, ← h1]
    exact S4_congr fun p q r s => by rw [hF, h.anti q p s r, h.anti' p q s r]; ring
  have h3 : S4 (fun p q r s => ε p * ε q * ε r * ε s * (T p q r s * (k p * k r * Z q s))) = -S4 F := by
    rw [S4_swap34, show -S4 F = (-1) * S4 F by ring, ← S4_smul]
    exact S4_congr fun p q r s => by rw [hF, h.anti' p q s r]; ring
  have h4 : S4 (fun p q r s => ε p * ε q * ε r * ε s * (T p q r s * (k q * k s * Z p r))) = -S4 F := by
    rw [S4_swap12, show -S4 F = (-1) * S4 F by ring, ← S4_smul]
    exact S4_congr fun p q r s => by rw [hF, h.anti q p r s]; ring
  have hs : S4 (fun p q r s => ε p * ε q * ε r * ε s * (T p q r s *
      (k p * k s * Z q r + k q * k r * Z p s - k p * k r * Z q s - k q * k s * Z p r)))
      = S4 F + S4 (fun p q r s => ε p * ε q * ε r * ε s * (T p q r s * (k q * k r * Z p s)))
        + (-1) * S4 (fun p q r s => ε p * ε q * ε r * ε s * (T p q r s * (k p * k r * Z q s)))
        + (-1) * S4 (fun p q r s => ε p * ε q * ε r * ε s * (T p q r s * (k q * k s * Z p r))) := by
    rw [← S4_smul, ← S4_smul, ← S4_add, ← S4_add, ← S4_add]
    exact S4_congr fun p q r s => by rw [hF]; ring
  rw [hs, h1, h2, h3, h4, h1]; ring

end Curv

/-- Raise all four indices of `T` with the matrix `G`: `G^{pp'} G^{qq'} G^{rr'} G^{ss'} T_{p'q'r's'}`. -/
def raise4 (G : ι → ι → ℝ) (T : ι → ι → ι → ι → ℝ) (p q r s : ι) : ℝ :=
  ∑ p', G p p' * ∑ q', G q q' * ∑ r', G r r' * ∑ s', G s s' * T p' q' r' s'

variable [DecidableEq ι]

/-- Raising one index with `diag(ε) − H k k`. -/
theorem raise_one {G : ι → ι → ℝ} (hG : ∀ i j, G i j = (if i = j then ε i else 0) - H * (ε i * k i) * (ε j * k j))
    (f : ι → ℝ) (i : ι) : ∑ j, G i j * f j = ε i * (f i - H * k i * ∑ j, ε j * k j * f j) := by
  have : ∑ j, G i j * f j = (∑ j, (if i = j then ε i else 0) * f j) - H * (ε i * k i) * ∑ j, ε j * k j * f j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hG]; ring
  rw [this]; simp; ring

theorem raise4_eq (h : Curv ε k lam T V) {G : ι → ι → ℝ}
    (hG : ∀ i j, G i j = (if i = j then ε i else 0) - H * (ε i * k i) * (ε j * k j)) (p q r s : ι) :
    raise4 G T p q r s = ε p * ε q * ε r * ε s *
      (T p q r s + H * (k s * V r p q - k r * V s p q + k q * V p r s - k p * V q r s)) := by
  have hs : ∀ p' q' r', ∑ s', G s s' * T p' q' r' s' = ε s * (T p' q' r' s + H * k s * V r' p' q') := by
    intro p' q' r'; rw [raise_one hG, h.c4]; ring
  have hr : ∀ p' q', ∑ r', G r r' * ∑ s', G s s' * T p' q' r' s'
      = ε r * ε s * (T p' q' r s + H * (k s * V r p' q' - k r * V s p' q')) := by
    intro p' q'
    rw [Finset.sum_congr rfl fun r' _ => by rw [hs], raise_one hG]
    have : ∑ j, ε j * k j * (ε s * (T p' q' j s + H * k s * V j p' q'))
        = ε s * ((∑ j, ε j * k j * T p' q' j s) + H * k s * ∑ j, ε j * k j * V j p' q') := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, h.c3, h.v1]; ring
  have hq : ∀ p', ∑ q', G q q' * ∑ r', G r r' * ∑ s', G s s' * T p' q' r' s'
      = ε q * ε r * ε s * (T p' q r s + H * (k s * V r p' q - k r * V s p' q + k q * V p' r s)) := by
    intro p'
    rw [Finset.sum_congr rfl fun q' _ => by rw [hr], raise_one hG]
    have : ∑ j, ε j * k j * (ε r * ε s * (T p' j r s + H * (k s * V r p' j - k r * V s p' j)))
        = ε r * ε s * ((∑ j, ε j * k j * T p' j r s) + H * (k s * (∑ j, ε j * k j * V r p' j)
          - k r * ∑ j, ε j * k j * V s p' j)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, h.c2, h.v3, h.v3]; ring
  unfold raise4
  rw [Finset.sum_congr rfl fun p' _ => by rw [hq], raise_one hG]
  have : ∑ j, ε j * k j * (ε q * ε r * ε s * (T j q r s + H * (k s * V r j q - k r * V s j q + k q * V j r s)))
      = ε q * ε r * ε s * ((∑ j, ε j * k j * T j q r s) + H * (k s * (∑ j, ε j * k j * V r j q)
        - k r * (∑ j, ε j * k j * V s j q) + k q * ∑ j, ε j * k j * V j r s)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, h.c1, h.v2, h.v2, h.v1]; ring

/-- `T_{pqrs} T^{pqrs} = Σ ε⁴ T² − 4 H Σ ε³ V²`. -/
theorem kret_raise (h : Curv ε k lam T V) {G : ι → ι → ℝ}
    (hG : ∀ i j, G i j = (if i = j then ε i else 0) - H * (ε i * k i) * (ε j * k j)) :
    S4 (fun p q r s => T p q r s * raise4 G T p q r s)
      = S4 (fun p q r s => ε p * ε q * ε r * ε s * (T p q r s * T p q r s))
        - 4 * H * ∑ q, ∑ r, ∑ s, ε q * ε r * ε s * V q r s ^ 2 := by
  set F : ι → ι → ι → ι → ℝ := fun p q r s => ε p * ε q * ε r * ε s * (T p q r s * (k p * V q r s)) with hF
  have h1 : S4 F = ∑ q, ∑ r, ∑ s, ε q * ε r * ε s * V q r s ^ 2 := by
    rw [S4_in1]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    have : ∑ p, F p q r s = ε q * ε r * ε s * V q r s * ∑ p, ε p * k p * T p q r s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by rw [hF]; ring
    rw [this, h.c1]; ring
  have h2 : S4 (fun p q r s => ε p * ε q * ε r * ε s * (T p q r s * (k q * V p r s))) = -S4 F := by
    rw [S4_swap12, show -S4 F = (-1) * S4 F by ring, ← S4_smul]
    exact S4_congr fun p q r s => by rw [hF, h.anti q p r s]; ring
  have h3 : S4 (fun p q r s => ε p * ε q * ε r * ε s * (T p q r s * (k r * V s p q))) = S4 F := by
    rw [S4_pair]; exact S4_congr fun p q r s => by rw [hF, h.pair r s p q]; ring
  have h4 : S4 (fun p q r s => ε p * ε q * ε r * ε s * (T p q r s * (k s * V r p q))) = -S4 F := by
    rw [S4_swap34, ← h3, ← neg_one_mul, ← S4_smul]
    exact S4_congr fun p q r s => by rw [h.anti' p q s r]; ring
  have hs : S4 (fun p q r s => T p q r s * raise4 G T p q r s)
      = S4 (fun p q r s => ε p * ε q * ε r * ε s * (T p q r s * T p q r s))
        + H * S4 (fun p q r s => ε p * ε q * ε r * ε s * (T p q r s * (k s * V r p q)))
        + (-H) * S4 (fun p q r s => ε p * ε q * ε r * ε s * (T p q r s * (k r * V s p q)))
        + H * S4 (fun p q r s => ε p * ε q * ε r * ε s * (T p q r s * (k q * V p r s))) + (-H) * S4 F := by
    rw [← S4_smul, ← S4_smul, ← S4_smul, ← S4_smul, ← S4_add, ← S4_add, ← S4_add, ← S4_add]
    exact S4_congr fun p q r s => by rw [raise4_eq h hG, hF]; ring
  rw [hs, h2, h3, h4, h1]; ring

omit [DecidableEq ι] in
/-- `Σ ε³ V² = 0` for `V_{qrs} = k_s x_{qr} − k_r x_{qs} + k_q y_{rs}`, `x` killed by `k` in both indices. -/
theorem sumV_zero (hkk : ∑ p, ε p * k p * k p = 0) {x y : ι → ι → ℝ} (hx1 : ∀ r, ∑ q, ε q * k q * x q r = 0)
    (hx2 : ∀ q, ∑ r, ε r * k r * x q r = 0) :
    ∑ q, ∑ r, ∑ s, ε q * ε r * ε s * (k s * x q r - k r * x q s + k q * y r s) ^ 2 = 0 := by
  have hs : ∑ q, ∑ r, ∑ s, ε q * ε r * ε s * (k s * x q r - k r * x q s + k q * y r s) ^ 2
      = (∑ q, ∑ r, ε q * ε r * x q r ^ 2 * ∑ s, ε s * k s * k s)
        + (∑ q, ∑ s, ε s * ε q * x q s ^ 2 * ∑ r, ε r * k r * k r)
        + (∑ r, ∑ s, ε r * ε s * y r s ^ 2 * ∑ q, ε q * k q * k q)
        - 2 * (∑ q, ∑ r, ε q * ε r * k r * x q r * ∑ s, ε s * k s * x q s)
        + 2 * (∑ r, ∑ s, ε r * ε s * k s * y r s * ∑ q, ε q * k q * x q r)
        - 2 * (∑ r, ∑ s, ε r * ε s * k r * y r s * ∑ q, ε q * k q * x q s) := by
    have e1 : ∑ q, ∑ s, ε s * ε q * x q s ^ 2 * ∑ r, ε r * k r * k r
        = ∑ q, ∑ r, ∑ s, ε s * ε q * x q s ^ 2 * (ε r * k r * k r) := by
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => Finset.mul_sum _ _ _
    have e2 : ∀ g : ι → ι → ι → ℝ, ∑ r, ∑ s, ∑ q, g q r s = ∑ q, ∑ r, ∑ s, g q r s := by
      intro g
      rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ => Finset.univ) (t' := Finset.univ) (s' := fun _ => Finset.univ)
        (by simp)]
      rw [Finset.sum_comm]
      conv_lhs => enter [2, r]; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [e1]
    simp only [Finset.mul_sum]
    rw [e2 fun q r s => ε r * ε s * y r s ^ 2 * (ε q * k q * k q)]
    rw [e2 fun q r s => 2 * (ε r * ε s * k s * y r s * (ε q * k q * x q r))]
    rw [e2 fun q r s => 2 * (ε r * ε s * k r * y r s * (ε q * k q * x q s))]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  rw [hs]
  simp only [hkk, hx1, hx2, mul_zero, Finset.sum_const_zero]
  ring

end RH.MPHole
