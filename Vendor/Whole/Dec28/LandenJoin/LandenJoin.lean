import Vendor.Whole.Dec18.TurokCmHartnollMp.SheetSwap

/-!
# Turok's 2021 and 2022 moduli are one Landen step apart, and their Legendre curves are 2-isogenous

Tom, 2026-12-28: "Landen join in Lean while the port builds".

**What was there.** Boyle and Turok 2021 (arXiv:2109.06204, eq. 6) write the universe with the modulus `m′ = A₁/A₂`, the ratio of
the turning points of `λA² − 3κA + r`, with `(1 + m′)²/m′ = x = (3κ)²/(λr)` (`RH.SheetSwap.turok_eq6`). Boyle and Turok 2022
(arXiv:2210.01142, eq. 11a) write it with `m = a₂₃a₁₄/(a₁₃a₂₄)`, the cross-ratio of the four roots `aᵢ` of `V(a) = λa⁴ − 3κa² + r`
(no dust). The tree has `jLegendre m′ = jTurok x` (`RH.CMCorners.jLegendre_eq_jTurok`), the `j` of the torus of `sn` with modulus
`m′`, `jSn x` (`RH.CMCorners.snCurve_j`, `jSn_turokX`), and `Φ₂(jSn x, jTurok x) = 0` (`RH.SheetSwap.sheet_quotient_isogenous`):
the time torus and its quotient by `a ↦ −a` are 2-isogenous. The reader of the 2022 paper found the two moduli one Landen step apart
(`literature/papers/boyle2022thermodynamic.md`); neither paper states it.

**In Lean.**
* `crossRatio`, `landen t = 4t/(1 + t)²`. **`crossRatio_pm`**: the four roots `α, β, −β, −α` have cross-ratio `landen (α/β)`.
* **`jLegendre_landen`**: Legendre's `j` at `landen t` is `jSn (turokX (t²))`, the `j` of the torus of `sn` with modulus `t²`.
* **`landen_isogenous`**: `Φ₂(jLegendre (landen t), jLegendre (t²)) = 0`: the Legendre curves of the two moduli are 2-isogenous.
* **`universe_landen`**: for a universe whose turning points are `α²` and `β²`: the four roots `±α, ±β` of `V`; its 2022 modulus
  is Landen's transform of its 2021 modulus `(α/β)²`; the Legendre curve of the 2022 modulus has `j = jSn x`, that of the 2021
  modulus `j = jTurok x`, with `x = (3κ)²/(λr)`; and the two curves are 2-isogenous.

**What it says.** The 2022 modulus is the Legendre modulus of the time torus itself, the torus of `sn`; the 2021 modulus is that of
its quotient by `a ↦ −a`. Landen's transformation is the 2-isogeny between them, and both papers' elliptic functions are the two
ends of it.

**Triviality check.** `crossRatio_pm` and `jLegendre_landen` are identities of rational functions; `landen_isogenous` is them with
two theorems of the tree. Not put in: that the cross-ratio of the four roots is Landen's transform of the ratio of two of their
squares, and that its `j` is the `sn` torus's. The labelling `a₁ = α, a₂ = β, a₃ = −β, a₄ = −α` is the one for which (11a) gives
the reader's `4√m′/(1 + √m′)²`; other labellings give the other values of the cross-ratio, with the same `j`. **Not here:** dust
(`µ ≠ 0`), the periods, the paper's thermodynamics.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LandenJoin

open RH.CMCorners RH.SheetSwap

variable {K : Type*} [Field K] [CharZero K]

/-- The cross-ratio `(a₂ − a₃)(a₁ − a₄)/((a₁ − a₃)(a₂ − a₄))` of Boyle and Turok 2022, eq. 11a. -/
def crossRatio (a₁ a₂ a₃ a₄ : K) : K := (a₂ - a₃) * (a₁ - a₄) / ((a₁ - a₃) * (a₂ - a₄))

/-- Landen's transformation of the parameter, `4t/(1 + t)²` at `t² = m′`. -/
def landen (t : K) : K := 4 * t / (1 + t) ^ 2

/-- **The four roots `±α, ±β` have cross-ratio `landen (α/β)`.** -/
theorem crossRatio_pm {α β : K} (hβ : β ≠ 0) (hab : α + β ≠ 0) : crossRatio α β (-β) (-α) = landen (α / β) := by
  have hs : (α + β) ^ 2 ≠ 0 := pow_ne_zero 2 hab
  have e1 : crossRatio α β (-β) (-α) = 4 * α * β / (α + β) ^ 2 := by
    unfold crossRatio
    rw [show (β - -β) * (α - -α) = 4 * α * β by ring, show (α - -β) * (β - -α) = (α + β) ^ 2 by ring]
  have e2 : landen (α / β) = 4 * α * β / (α + β) ^ 2 := by
    unfold landen
    rw [show 1 + α / β = (α + β) / β by field_simp; ring, div_pow, div_div_eq_mul_div]
    field_simp
  rw [e1, e2]

/-- **Landen's step in `j`**: Legendre's `j` at `landen t` is the `j` of the torus of `sn` with modulus `t²`. -/
theorem jLegendre_landen {t : K} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1) :
    jLegendre (landen t) = jSn (turokX (t ^ 2)) := by
  have hp : 1 + t ≠ 0 := by
    intro h; apply htm1; linear_combination h
  have hm : 1 - t ≠ 0 := by
    intro h; apply ht1; linear_combination -h
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have hq : t ^ 2 - 1 ≠ 0 := by
    rw [show t ^ 2 - 1 = -((1 + t) * (1 - t)) by ring]
    exact neg_ne_zero.2 (mul_ne_zero hp hm)
  have hl1 : landen t - 1 = -((1 - t) ^ 2 / (1 + t) ^ 2) := by
    unfold landen; field_simp; ring
  have hl2 : landen t ^ 2 - landen t + 1 = (t ^ 4 + 14 * t ^ 2 + 1) / (1 + t) ^ 4 := by
    unfold landen; field_simp; ring
  have hx4 : turokX (t ^ 2) - 4 = (t ^ 2 - 1) ^ 2 / t ^ 2 := turokX_sub_four ht2
  have hx12 : turokX (t ^ 2) + 12 = (t ^ 4 + 14 * t ^ 2 + 1) / t ^ 2 := by
    unfold turokX; field_simp; ring
  have hl0 : landen t = 4 * t / (1 + t) ^ 2 := rfl
  unfold jLegendre jSn
  rw [hl2, hl1, hx12, hx4, hl0]
  field_simp
  ring

/-- **The two moduli's Legendre curves are 2-isogenous**: `Φ₂(jLegendre (landen t), jLegendre (t²)) = 0`. -/
theorem landen_isogenous {t : K} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htm1 : t ≠ -1) :
    phi2 (jLegendre (landen t)) (jLegendre (t ^ 2)) = 0 := by
  have hp : 1 + t ≠ 0 := by
    intro h; apply htm1; linear_combination h
  have hm : 1 - t ≠ 0 := by
    intro h; apply ht1; linear_combination -h
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
  have hq1 : t ^ 2 ≠ 1 := by
    intro h
    have : (1 + t) * (1 - t) = 0 := by linear_combination -h
    rcases mul_eq_zero.1 this with h' | h'
    · exact hp h'
    · exact hm h'
  have hx : turokX (t ^ 2) ≠ 4 := by
    intro h
    have h4 := turokX_sub_four ht2
    rw [h, sub_self] at h4
    have : (t ^ 2 - 1) ^ 2 = 0 := by
      have := h4.symm
      rwa [div_eq_zero_iff, or_iff_left ht2] at this
    exact hq1 (sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this))
  rw [jLegendre_landen ht0 ht1 htm1, jLegendre_eq_jTurok ht2 hq1]
  exact sheet_quotient_isogenous hx

/-- **For a Boyle–Turok universe** whose turning points are `α²` and `β²`: the numbers `±α, ±β` are the four roots of
`λa⁴ − 3κa² + r`; its 2022 modulus, the cross-ratio of those roots, is Landen's transform of its 2021 modulus `(α/β)²`; the Legendre
curve of the first has `j = jSn x`, that of the second `j = jTurok x`, with `x = (3κ)²/(λr)`; and the two curves are 2-isogenous. -/
theorem universe_landen {lam κ r α β : K} (hl : lam ≠ 0) (hr : r ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hne : α ^ 2 ≠ β ^ 2)
    (h1 : turning lam κ r (α ^ 2) = 0) (h2 : turning lam κ r (β ^ 2) = 0) :
    (turning lam κ r ((-α) ^ 2) = 0 ∧ turning lam κ r ((-β) ^ 2) = 0) ∧
      crossRatio α β (-β) (-α) = landen (α / β) ∧
      jLegendre (crossRatio α β (-β) (-α)) = jSn ((3 * κ) ^ 2 / (lam * r)) ∧
      jLegendre (α ^ 2 / β ^ 2) = jTurok ((3 * κ) ^ 2 / (lam * r)) ∧
      phi2 (jLegendre (crossRatio α β (-β) (-α))) (jLegendre (α ^ 2 / β ^ 2)) = 0 := by
  have hab : α + β ≠ 0 := by
    intro h; apply hne; rw [show α = -β by linear_combination h]; ring
  have hamb : α - β ≠ 0 := by
    intro h; apply hne; rw [show α = β by linear_combination h]
  have ht0 : α / β ≠ 0 := div_ne_zero hα hβ
  have ht1 : α / β ≠ 1 := by
    intro h; apply hamb; rw [div_eq_one_iff_eq hβ] at h; rw [h, sub_self]
  have htm1 : α / β ≠ -1 := by
    intro h; apply hab; rw [div_eq_iff hβ] at h; rw [h]; ring
  have hsq : (α / β) ^ 2 = α ^ 2 / β ^ 2 := div_pow α β 2
  have hx : turokX (α ^ 2 / β ^ 2) = (3 * κ) ^ 2 / (lam * r) := (turok_eq6 hl hr hne h1 h2).1
  have hcr := crossRatio_pm hβ hab
  refine ⟨⟨by rw [neg_sq]; exact h1, by rw [neg_sq]; exact h2⟩, hcr, ?_, ?_, ?_⟩
  · rw [hcr, jLegendre_landen ht0 ht1 htm1, hsq, hx]
  · rw [jLegendre_eq_jTurok (div_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 2 hβ)) ?_, hx]
    intro h; apply hne; rwa [div_eq_one_iff_eq (pow_ne_zero 2 hβ)] at h
  · rw [hcr, ← hsq]
    exact landen_isogenous ht0 ht1 htm1

end RH.LandenJoin
