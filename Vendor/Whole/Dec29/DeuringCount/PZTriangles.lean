import Vendor.Whole.Dec29.DeuringCount.PZReduction

/-!
# Popa–Zagier's triangles and cones, as identities in integers

Fix a point `P = (x, y)`, `y > 0`, and let `M = (y x; 0 1)`. For `γ = (a b; c d) ∈ SL₂(ℤ)`, `c > 0`, the matrix `Mγ`
has the form `(A, B, C) = (c, d − cx − ay, −dx − by)` (`γx² + (δ − α)xy − βy²` of `Mγ = (α β; γ δ)`), so `z_{Mγ} ∈ F⁻`
exactly when `(x, y)` lies in Popa–Zagier's semi-infinite triangle
`Δ(γ) = {0 ≤ d − cx − ay ≤ c ≤ −dx − by}`. `wt γ P` is `12 χ⁻(z_{Mγ})` (`chiMinus12`).

The triangles of `γ ∈ T⁺` (`c, d ≥ 1`, `−d ≤ b ≤ −1`: the words in `S, U` starting with `U` and ending in `U` or `U²`)
fill the cone `C(γ) = {B ≤ A ≤ C}` (vertex where `B = A = C`), and those below `γS` fill
`C(γS) = {B(γS) ≥ 0, A(γS) ≤ C(γS)}`. With `T = (1 1; 0 1)`, `T' = (1 0; 1 1)` (`γSU = γT`, `γSU² = γT'`):

* **`cone_plus`**: `κ⁺(γ) = wt(γ) + κ⁻(γS)`;
* **`cone_minus`**: `κ⁻(γS) = wt(γS) + κ⁺(γT) + κ⁺(γT')` for `d ≥ 1`;
* **`cone_step`**: `κ⁺(γ) = wt(γ) + wt(γS) + κ⁺(γT) + κ⁺(γT')`.

`κ⁺` weighs its cone `12` inside, `6` on an edge, `2` at the vertex; `κ⁻` weighs `12`, `6`, `3`. These are the vertex sums
`1/6 + 1/6 + 1/6 + 1/2 = 1` and `1/4 + 1/4 + 1/2 = 1` of Popa–Zagier's proof of their Theorem 3. Every identity is
a finite case analysis on linear inequalities in `(c, d, d + f, g)`, where `f = −cx − ay`, `g = −dx − by`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeuringCount

/-- A matrix `(a b; c d)`, as a quadruple. -/
abbrev Quad : Type := ℤ × ℤ × ℤ × ℤ

/-- `f = −cx − ay`. -/
def fCoord (x y : ℤ) (γ : Quad) : ℤ := -γ.2.2.1 * x - γ.1 * y
/-- `g = −dx − by`. -/
def gCoord (x y : ℤ) (γ : Quad) : ℤ := -γ.2.2.2 * x - γ.2.1 * y

/-- `12 χ⁻` at the root of `(A, B, C)`, `1 ≤ A`, `0 ≤ B ≤ A ≤ C`; `0` off `F⁻`. -/
def triW (A B C : ℤ) : ℕ := if 1 ≤ A ∧ 0 ≤ B ∧ B ≤ A ∧ A ≤ C then chiMinus12 A B C else 0

/-- The weight of a `T⁺` cone `{B ≤ A ≤ C}`: `12` inside, `6` on an edge, `2` at the vertex. -/
def plusW (A B C : ℤ) : ℕ :=
  if B ≤ A ∧ A ≤ C then (if B = A ∧ A = C then 2 else if B = A ∨ A = C then 6 else 12) else 0

/-- The weight of a `T⁻` cone `{B ≥ 0, A ≤ C}`: `12` inside, `6` on an edge, `3` at the vertex. -/
def minusW (A B C : ℤ) : ℕ :=
  if 0 ≤ B ∧ A ≤ C then (if B = 0 ∧ A = C then 3 else if B = 0 ∨ A = C then 6 else 12) else 0

/-- `12 χ⁻(z_{Mγ})`: the form `(c, d + f, g)` in `F⁻`. -/
def wt (x y : ℤ) (γ : Quad) : ℕ := triW γ.2.2.1 (γ.2.2.2 + fCoord x y γ) (gCoord x y γ)

/-- The weight of the cone `C(γ) = {B ≤ A ≤ C}` of `γ ∈ T⁺`. -/
def kPlus (x y : ℤ) (γ : Quad) : ℕ := plusW γ.2.2.1 (γ.2.2.2 + fCoord x y γ) (gCoord x y γ)

/-- The weight of the cone `C(γ') = {B ≥ 0, A ≤ C}` of `γ' ∈ T⁻`. -/
def kMinus (x y : ℤ) (γ : Quad) : ℕ := minusW γ.2.2.1 (γ.2.2.2 + fCoord x y γ) (gCoord x y γ)

/-- `γS = (b −a; d −c)`. -/
def mulS (γ : Quad) : Quad := (γ.2.1, -γ.1, γ.2.2.2, -γ.2.2.1)
/-- `γT = (a a+b; c c+d)`. -/
def mulT (γ : Quad) : Quad := (γ.1, γ.1 + γ.2.1, γ.2.2.1, γ.2.2.1 + γ.2.2.2)
/-- `γT' = (a+b b; c+d d)`. -/
def mulT' (γ : Quad) : Quad := (γ.1 + γ.2.1, γ.2.1, γ.2.2.1 + γ.2.2.2, γ.2.2.2)

theorem fCoord_mulS (x y : ℤ) (γ : Quad) : fCoord x y (mulS γ) = gCoord x y γ := by
  simp only [fCoord, gCoord, mulS]
theorem gCoord_mulS (x y : ℤ) (γ : Quad) : gCoord x y (mulS γ) = -fCoord x y γ := by
  simp only [fCoord, gCoord, mulS]; ring
theorem fCoord_mulT (x y : ℤ) (γ : Quad) : fCoord x y (mulT γ) = fCoord x y γ := by
  simp only [fCoord, mulT]
theorem gCoord_mulT (x y : ℤ) (γ : Quad) : gCoord x y (mulT γ) = fCoord x y γ + gCoord x y γ := by
  simp only [fCoord, gCoord, mulT]; ring
theorem fCoord_mulT' (x y : ℤ) (γ : Quad) : fCoord x y (mulT' γ) = fCoord x y γ + gCoord x y γ := by
  simp only [fCoord, gCoord, mulT']; ring
theorem gCoord_mulT' (x y : ℤ) (γ : Quad) : gCoord x y (mulT' γ) = gCoord x y γ := by
  simp only [gCoord, mulT']

theorem chiMinus12_def (a b c : ℤ) : chiMinus12 a b c =
    if b = 0 ∧ a = c then 3 else if b = a ∧ a = c then 2 else if b = 0 ∨ b = a ∨ a = c then 6 else 12 := rfl

/-- The first cone identity in coordinates: `C(γ) = Δ(γ) ∪ C(γS)`, `B = d + f`, `C = g`. -/
theorem plus_split (c d f g : ℤ) (hc : 1 ≤ c) :
    plusW c (d + f) g = triW c (d + f) g + minusW d (-c + g) (-f) := by
  simp only [plusW, triW, minusW, chiMinus12_def]
  split_ifs <;> omega

/-- The second cone identity in coordinates: `C(γS) = Δ(γS) ∪ C(γT) ∪ C(γT')`, for `d ≥ 1`. -/
theorem minus_split (c d f g : ℤ) (hd : 1 ≤ d) :
    minusW d (-c + g) (-f) = triW d (-c + g) (-f) + plusW c (c + d + f) (f + g) + plusW (c + d) (d + (f + g)) g := by
  simp only [plusW, triW, minusW, chiMinus12_def]
  split_ifs <;> omega

/-- **The cone of `γ` is its triangle and the cone of `γS`.** -/
theorem cone_plus (x y : ℤ) (γ : Quad) (hc : 1 ≤ γ.2.2.1) :
    kPlus x y γ = wt x y γ + kMinus x y (mulS γ) := by
  simp only [kPlus, wt, kMinus, fCoord_mulS, gCoord_mulS]
  simp only [mulS]
  exact plus_split _ _ _ _ hc

/-- **The cone of `γS` is its triangle and the cones of `γT`, `γT'`** (`d ≥ 1`). -/
theorem cone_minus (x y : ℤ) (γ : Quad) (hd : 1 ≤ γ.2.2.2) :
    kMinus x y (mulS γ) = wt x y (mulS γ) + kPlus x y (mulT γ) + kPlus x y (mulT' γ) := by
  simp only [kPlus, wt, kMinus, fCoord_mulS, gCoord_mulS, fCoord_mulT, gCoord_mulT, fCoord_mulT', gCoord_mulT']
  simp only [mulS, mulT, mulT']
  have := minus_split γ.2.2.1 γ.2.2.2 (fCoord x y γ) (gCoord x y γ) hd
  rw [show γ.2.2.1 + γ.2.2.2 + fCoord x y γ = γ.2.2.1 + (γ.2.2.2 + fCoord x y γ) by ring] at this
  convert this using 3
  ring_nf

/-- **One step down the tree**: `κ⁺(γ) = wt(γ) + wt(γS) + κ⁺(γT) + κ⁺(γT')` for `c, d ≥ 1`. -/
theorem cone_step (x y : ℤ) (γ : Quad) (hc : 1 ≤ γ.2.2.1) (hd : 1 ≤ γ.2.2.2) :
    kPlus x y γ = wt x y γ + wt x y (mulS γ) + kPlus x y (mulT γ) + kPlus x y (mulT' γ) := by
  rw [cone_plus x y γ hc, cone_minus x y γ hd]
  ring

end RH.DeuringCount
