import Vendor.Whole.Dec27.SyntheticRR.BCFWFour
import Vendor.Whole.Dec27.SyntheticRR.BlockCanonicalFour

/-!
# Positivity of the `m = 4` canonical form for every number of zeros (2026-12-27)

Tom, 2026-12-27: "Prove it for every n", "Find the dual triangulation in closed form and prove positivity for all n in Lean".

**Theorem** (`canonical4_pos`, `block_canonical4_pos`). Let `t₀ < t₁ < … < t_N`, `N ≥ 4`, be nodes with weights `w_l > 0`, and
`Y = Σ_l w_l Z(t_l)` the moment point of the cyclic polytope `C(N + 1, 4)` (the `k = 1`, `m = 4` amplituhedron). Wherever its BCFW
terms are defined, the canonical form `canonical4` equals a sum over the boundary facets,

  `Ω(Y) = Σ_{i + 1 < j, j + 1 ≤ N} B₄(i, i+1, j, j+1) − Σ_{1 ≤ i ≤ N − 2} B₄(0, i, i+1, N)`,

in which every inner term is `≥ 0`, every term through the closing pair is `≤ 0`, and one is strict (`facetSum_pos`); so `Ω(Y) > 0`.
On a block the nodes are the ordinates of OpenAI's Artin operator and the weights a window's transform; for five zeros this is
`BlockCanonicalFour.block_canonical4_five_pos`.

**The closed form.** With `M(f) = Σ_l w_l f(t_l)`, `B₄(F)` of a facet `F` is a sum over its `24` flags `v ⊂ vu ⊂ vux ⊂ F`, `y` the
fourth node, of
  `±(t_u − t_v)(t_x − t_v)(t_x − t_u)(t_y − t_c) / (M(1) · M((x − t_v)²) · M((x − t_v)²(x − t_u)²) · M(π_{vux}·(x − t_c)) · M(π_F))`,
with `c = c(v, u, x)` a reference node (`cfN`). Its denominators are the moment of `1`, moments of squares, and facet brackets; no
spurious pole of the BCFW terms survives. This is the dual triangulation in closed form: the volume of the dual polytope as a sum
of flag simplices over the boundary.

**Proof.** (i) Each simplex form, written by Lagrange interpolation at its nodes, is a signed sum of `B₄` over its faces
(`StokesFour.stokes4`). (ii) In the BCFW sum every interior face occurs twice with opposite signs (`BCFWFour.bcfw_eq`). (iii) The sign
of `B₄(F)` is read level by level (`W1`–`W4`, `B4_sign`): at the bottom `π_{vux c}(t_y) / M(π_{vux c}) ≥ 0` when the quartic through
`v u x` and the reference `c` is one-signed at the nodes, and `cfN` takes `c` with `{v, u, x, c}` a facet, which exists for every
triangle of a boundary facet (Gale's evenness, `inner_quartic`, `wrap_quartic`); the moments of squares are positive; and at each
level the alternating signs of the interpolation and the Vandermonde factors of the removed nodes combine to `V₄(F) > 0` times the
sign `ε_F` of the facet bracket (`+` inner, `−` through `{N, 0}`). Strictness: the triangle `0 1 2` lies in the facets `{0, 1, 2, 3}`
and `{0, 1, 2, N}`; its reference misses one of them, and that facet's first flag is strict (`B4_sign_pos`).

**What it shows.** Positivity of the canonical form needs nothing beyond what put the moment point inside the polytope: the
one-sidedness of the facet quartics at the nodes (`BlockCanonicalFour.facet_pos`, `wrap_facet_pos`). The facet inequalities, read
on the triangles of the boundary, give the sign of every flag of the dual volume.

**Hypothesis.** The brackets `⟨Y Z_v Z_u Z_x Z_y⟩` of the faces of the BCFW simplices are nonzero (`hB`): this is where the terms of
`canonical4` are defined. Each such bracket is `V₄ · Σ_l w_l π(t_l)` with `π(t_l) ≠ 0` off the face, a nonzero linear form in the
weights, so the condition removes finitely many hyperplanes from the positive orthant. The closed form needs no hypothesis: at every
positive point each of its terms is defined and signed.
-/

open RH.Thesis RH.FieldWeilLevels.Formula RH.FieldWeilLevels.ExplicitFormulaWindows
open OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC
open RH.SyntheticRR.BlockAmplituhedron

namespace RH.SyntheticRR.PositiveFour

open RH.SyntheticRR.StokesFour RH.SyntheticRR.BCFWFour

theorem p1_apply (s x : ℝ) : p1 s x = x - s := rfl

/-! ## One-signed functions at the nodes -/

section Sign

variable {K : ℕ} {t μ : ℕ → ℝ}

/-- `f` keeps one sign at the nodes `t 0, …, t K`. -/
def OneSided (K : ℕ) (t : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ l, l ≤ K → 0 ≤ f (t l)) ∨ (∀ l, l ≤ K → f (t l) ≤ 0)

theorem mem_range_le {l K : ℕ} (h : l ∈ Finset.range (K + 1)) : l ≤ K :=
  Nat.lt_succ_iff.mp (Finset.mem_range.mp h)

theorem Mo_nonneg (hμ : ∀ l, l ≤ K → 0 ≤ μ l) {f : ℝ → ℝ} (hf : ∀ l, l ≤ K → 0 ≤ f (t l)) :
    0 ≤ Mo K t μ f :=
  Finset.sum_nonneg fun l hl => mul_nonneg (hμ l (mem_range_le hl)) (hf l (mem_range_le hl))

theorem Mo_nonpos (hμ : ∀ l, l ≤ K → 0 ≤ μ l) {f : ℝ → ℝ} (hf : ∀ l, l ≤ K → f (t l) ≤ 0) :
    Mo K t μ f ≤ 0 :=
  Finset.sum_nonpos fun l hl => mul_nonpos_of_nonneg_of_nonpos (hμ l (mem_range_le hl)) (hf l (mem_range_le hl))

theorem Mo_pos (hμ : ∀ l, l ≤ K → 0 < μ l) {f : ℝ → ℝ} (hf : ∀ l, l ≤ K → 0 ≤ f (t l)) {l₀ : ℕ} (hl₀ : l₀ ≤ K)
    (h₀ : f (t l₀) ≠ 0) : 0 < Mo K t μ f :=
  Finset.sum_pos' (fun l hl => mul_nonneg (hμ l (mem_range_le hl)).le (hf l (mem_range_le hl)))
    ⟨l₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hl₀),
      mul_pos (hμ l₀ hl₀) (lt_of_le_of_ne (hf l₀ hl₀) (Ne.symm h₀))⟩

theorem Mo_neg (hμ : ∀ l, l ≤ K → 0 < μ l) {f : ℝ → ℝ} (hf : ∀ l, l ≤ K → f (t l) ≤ 0) {l₀ : ℕ} (hl₀ : l₀ ≤ K)
    (h₀ : f (t l₀) ≠ 0) : Mo K t μ f < 0 :=
  Finset.sum_neg' (fun l hl => mul_nonpos_of_nonneg_of_nonpos (hμ l (mem_range_le hl)).le (hf l (mem_range_le hl)))
    ⟨l₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hl₀),
      mul_neg_of_pos_of_neg (hμ l₀ hl₀) (lt_of_le_of_ne (hf l₀ hl₀) h₀)⟩

theorem oneSided_mul (hμ : ∀ l, l ≤ K → 0 ≤ μ l) {f : ℝ → ℝ} (hf : OneSided K t f) {y : ℕ} (hy : y ≤ K) :
    0 ≤ f (t y) * Mo K t μ f := by
  rcases hf with h | h
  · exact mul_nonneg (h y hy) (Mo_nonneg hμ h)
  · exact mul_nonneg_of_nonpos_of_nonpos (h y hy) (Mo_nonpos hμ h)

theorem oneSided_mul_pos (hμ : ∀ l, l ≤ K → 0 < μ l) {f : ℝ → ℝ} (hf : OneSided K t f) {y : ℕ} (hy : y ≤ K)
    (h₀ : f (t y) ≠ 0) : 0 < f (t y) * Mo K t μ f := by
  rcases hf with h | h
  · exact mul_pos (lt_of_le_of_ne (h y hy) (Ne.symm h₀)) (Mo_pos hμ h hy h₀)
  · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (h y hy) h₀) (Mo_neg hμ h hy h₀)

theorem oneSided_ne (hμ : ∀ l, l ≤ K → 0 < μ l) {f : ℝ → ℝ} (hf : OneSided K t f) {y : ℕ} (hy : y ≤ K)
    (h₀ : f (t y) ≠ 0) : Mo K t μ f ≠ 0 := by
  have h := oneSided_mul_pos hμ hf hy h₀
  intro h'
  rw [h', mul_zero] at h
  exact lt_irrefl _ h

end Sign

/-! ## The sign of the face function, level by level -/

section Levels

variable {K : ℕ} {t μ : ℕ → ℝ}

theorem W1 (q : ℝ → ℝ) (y c : ℕ) {ε : ℝ} (hc : 0 ≤ (q * p1 (t c)) (t y) * Mo K t μ (q * p1 (t c)))
    (hy : 0 ≤ ε * Mo K t μ (q * p1 (t y))) : ε * q (t y) * StokesFour.B1 K t μ q y c ≤ 0 := by
  have h1 := div_nonneg_iff.2 (mul_nonneg_iff.1 hc)
  have h2 := div_nonneg_iff.2 (mul_nonneg_iff.1 hy)
  rw [Pi.mul_apply, p1_apply] at h1
  unfold StokesFour.B1 StokesFour.B0
  have e : ε * q (t y) * (-(t y - t c) / Mo K t μ (q * p1 (t c)) * (1 / Mo K t μ (q * p1 (t y)))) =
      -(q (t y) * (t y - t c) / Mo K t μ (q * p1 (t c)) * (ε / Mo K t μ (q * p1 (t y)))) := by ring
  rw [e]
  exact neg_nonpos.2 (mul_nonneg h1 h2)

theorem W1s (q : ℝ → ℝ) (y c : ℕ) {ε : ℝ} (hc : 0 < (q * p1 (t c)) (t y) * Mo K t μ (q * p1 (t c)))
    (hy : 0 < ε * Mo K t μ (q * p1 (t y))) : ε * q (t y) * StokesFour.B1 K t μ q y c < 0 := by
  have h1 := div_pos_iff.2 (mul_pos_iff.1 hc)
  have h2 := div_pos_iff.2 (mul_pos_iff.1 hy)
  rw [Pi.mul_apply, p1_apply] at h1
  unfold StokesFour.B1 StokesFour.B0
  have e : ε * q (t y) * (-(t y - t c) / Mo K t μ (q * p1 (t c)) * (1 / Mo K t μ (q * p1 (t y)))) =
      -(q (t y) * (t y - t c) / Mo K t μ (q * p1 (t c)) * (ε / Mo K t μ (q * p1 (t y)))) := by ring
  rw [e]
  linarith [mul_pos h1 h2]

theorem W2 (q : ℝ → ℝ) (x₁ x₂ v u : ℕ) (cf : ℕ → ℕ → ℕ → ℕ) {ε : ℝ}
    (hA₁ : 0 ≤ q (t x₁) * ((t x₁ - t v) * (t x₁ - t u))) (hA₂ : 0 ≤ q (t x₂) * ((t x₂ - t v) * (t x₂ - t u)))
    (hR : 0 ≤ Mo K t μ (q * (p1 (t v) * p1 (t u))))
    (h₁ : ε * (q * p1 (t x₁)) (t x₂) * StokesFour.B1 K t μ (q * p1 (t x₁)) x₂ (cf v u x₁) ≤ 0)
    (h₂ : ε * (q * p1 (t x₂)) (t x₁) * StokesFour.B1 K t μ (q * p1 (t x₂)) x₁ (cf v u x₂) ≤ 0) :
    0 ≤ ε * ((t x₂ - t x₁) * q (t x₁) * q (t x₂)) * StokesFour.B2 K t μ q x₁ x₂ v u cf := by
  rw [Pi.mul_apply, p1_apply] at h₁ h₂
  unfold StokesFour.B2
  generalize StokesFour.B1 K t μ (q * p1 (t x₁)) x₂ (cf v u x₁) = b₁ at h₁ ⊢
  generalize StokesFour.B1 K t μ (q * p1 (t x₂)) x₁ (cf v u x₂) = b₂ at h₂ ⊢
  generalize Mo K t μ (q * (p1 (t v) * p1 (t u))) = R at hR ⊢
  have e : ε * ((t x₂ - t x₁) * q (t x₁) * q (t x₂)) *
      (-1 / R * ((t x₁ - t v) * (t x₁ - t u) * b₁ - (t x₂ - t v) * (t x₂ - t u) * b₂)) =
      1 / R * (-(q (t x₁) * ((t x₁ - t v) * (t x₁ - t u)) * (ε * (q (t x₂) * (t x₂ - t x₁)) * b₁)) -
        q (t x₂) * ((t x₂ - t v) * (t x₂ - t u)) * (ε * (q (t x₁) * (t x₁ - t x₂)) * b₂)) := by ring
  rw [e]
  refine mul_nonneg (one_div_nonneg.2 hR) ?_
  have := mul_nonpos_of_nonneg_of_nonpos hA₁ h₁
  have := mul_nonpos_of_nonneg_of_nonpos hA₂ h₂
  linarith

theorem W2s (q : ℝ → ℝ) (x₁ x₂ v u : ℕ) (cf : ℕ → ℕ → ℕ → ℕ) {ε : ℝ}
    (hA₁ : 0 < q (t x₁) * ((t x₁ - t v) * (t x₁ - t u))) (hA₂ : 0 ≤ q (t x₂) * ((t x₂ - t v) * (t x₂ - t u)))
    (hR : 0 < Mo K t μ (q * (p1 (t v) * p1 (t u))))
    (h₁ : ε * (q * p1 (t x₁)) (t x₂) * StokesFour.B1 K t μ (q * p1 (t x₁)) x₂ (cf v u x₁) < 0)
    (h₂ : ε * (q * p1 (t x₂)) (t x₁) * StokesFour.B1 K t μ (q * p1 (t x₂)) x₁ (cf v u x₂) ≤ 0) :
    0 < ε * ((t x₂ - t x₁) * q (t x₁) * q (t x₂)) * StokesFour.B2 K t μ q x₁ x₂ v u cf := by
  rw [Pi.mul_apply, p1_apply] at h₁ h₂
  unfold StokesFour.B2
  generalize StokesFour.B1 K t μ (q * p1 (t x₁)) x₂ (cf v u x₁) = b₁ at h₁ ⊢
  generalize StokesFour.B1 K t μ (q * p1 (t x₂)) x₁ (cf v u x₂) = b₂ at h₂ ⊢
  generalize Mo K t μ (q * (p1 (t v) * p1 (t u))) = R at hR ⊢
  have e : ε * ((t x₂ - t x₁) * q (t x₁) * q (t x₂)) *
      (-1 / R * ((t x₁ - t v) * (t x₁ - t u) * b₁ - (t x₂ - t v) * (t x₂ - t u) * b₂)) =
      1 / R * (-(q (t x₁) * ((t x₁ - t v) * (t x₁ - t u)) * (ε * (q (t x₂) * (t x₂ - t x₁)) * b₁)) -
        q (t x₂) * ((t x₂ - t v) * (t x₂ - t u)) * (ε * (q (t x₁) * (t x₁ - t x₂)) * b₂)) := by ring
  rw [e]
  refine mul_pos (one_div_pos.2 hR) ?_
  have := mul_neg_of_pos_of_neg hA₁ h₁
  have := mul_nonpos_of_nonneg_of_nonpos hA₂ h₂
  linarith

theorem W3 (q : ℝ → ℝ) (u₁ u₂ u₃ v : ℕ) (cf : ℕ → ℕ → ℕ → ℕ) {ε : ℝ}
    (hq₁ : 0 ≤ q (t u₁) * (t u₁ - t v)) (hq₂ : 0 ≤ q (t u₂) * (t u₂ - t v)) (hq₃ : 0 ≤ q (t u₃) * (t u₃ - t v))
    (hR : 0 ≤ Mo K t μ (q * p1 (t v)))
    (h₁ : 0 ≤ ε * ((t u₃ - t u₂) * (q * p1 (t u₁)) (t u₂) * (q * p1 (t u₁)) (t u₃)) *
      StokesFour.B2 K t μ (q * p1 (t u₁)) u₂ u₃ v u₁ cf)
    (h₂ : 0 ≤ ε * ((t u₃ - t u₁) * (q * p1 (t u₂)) (t u₁) * (q * p1 (t u₂)) (t u₃)) *
      StokesFour.B2 K t μ (q * p1 (t u₂)) u₁ u₃ v u₂ cf)
    (h₃ : 0 ≤ ε * ((t u₂ - t u₁) * (q * p1 (t u₃)) (t u₁) * (q * p1 (t u₃)) (t u₂)) *
      StokesFour.B2 K t μ (q * p1 (t u₃)) u₁ u₂ v u₃ cf) :
    ε * ((t u₂ - t u₁) * (t u₃ - t u₁) * (t u₃ - t u₂) * q (t u₁) * q (t u₂) * q (t u₃)) *
      StokesFour.B3 K t μ q u₁ u₂ u₃ v cf ≤ 0 := by
  simp only [Pi.mul_apply, p1_apply] at h₁ h₂ h₃
  unfold StokesFour.B3
  generalize StokesFour.B2 K t μ (q * p1 (t u₁)) u₂ u₃ v u₁ cf = b₁ at h₁ ⊢
  generalize StokesFour.B2 K t μ (q * p1 (t u₂)) u₁ u₃ v u₂ cf = b₂ at h₂ ⊢
  generalize StokesFour.B2 K t μ (q * p1 (t u₃)) u₁ u₂ v u₃ cf = b₃ at h₃ ⊢
  generalize Mo K t μ (q * p1 (t v)) = R at hR ⊢
  have e : ε * ((t u₂ - t u₁) * (t u₃ - t u₁) * (t u₃ - t u₂) * q (t u₁) * q (t u₂) * q (t u₃)) *
      (-1 / R * ((t u₁ - t v) * b₁ - (t u₂ - t v) * b₂ + (t u₃ - t v) * b₃)) =
      -(1 / R * (q (t u₁) * (t u₁ - t v) *
          (ε * ((t u₃ - t u₂) * (q (t u₂) * (t u₂ - t u₁)) * (q (t u₃) * (t u₃ - t u₁))) * b₁) +
        q (t u₂) * (t u₂ - t v) *
          (ε * ((t u₃ - t u₁) * (q (t u₁) * (t u₁ - t u₂)) * (q (t u₃) * (t u₃ - t u₂))) * b₂) +
        q (t u₃) * (t u₃ - t v) *
          (ε * ((t u₂ - t u₁) * (q (t u₁) * (t u₁ - t u₃)) * (q (t u₂) * (t u₂ - t u₃))) * b₃))) := by ring
  rw [e]
  refine neg_nonpos.2 (mul_nonneg (one_div_nonneg.2 hR) ?_)
  have := mul_nonneg hq₁ h₁
  have := mul_nonneg hq₂ h₂
  have := mul_nonneg hq₃ h₃
  linarith

theorem W3s (q : ℝ → ℝ) (u₁ u₂ u₃ v : ℕ) (cf : ℕ → ℕ → ℕ → ℕ) {ε : ℝ}
    (hq₁ : 0 < q (t u₁) * (t u₁ - t v)) (hq₂ : 0 ≤ q (t u₂) * (t u₂ - t v)) (hq₃ : 0 ≤ q (t u₃) * (t u₃ - t v))
    (hR : 0 < Mo K t μ (q * p1 (t v)))
    (h₁ : 0 < ε * ((t u₃ - t u₂) * (q * p1 (t u₁)) (t u₂) * (q * p1 (t u₁)) (t u₃)) *
      StokesFour.B2 K t μ (q * p1 (t u₁)) u₂ u₃ v u₁ cf)
    (h₂ : 0 ≤ ε * ((t u₃ - t u₁) * (q * p1 (t u₂)) (t u₁) * (q * p1 (t u₂)) (t u₃)) *
      StokesFour.B2 K t μ (q * p1 (t u₂)) u₁ u₃ v u₂ cf)
    (h₃ : 0 ≤ ε * ((t u₂ - t u₁) * (q * p1 (t u₃)) (t u₁) * (q * p1 (t u₃)) (t u₂)) *
      StokesFour.B2 K t μ (q * p1 (t u₃)) u₁ u₂ v u₃ cf) :
    ε * ((t u₂ - t u₁) * (t u₃ - t u₁) * (t u₃ - t u₂) * q (t u₁) * q (t u₂) * q (t u₃)) *
      StokesFour.B3 K t μ q u₁ u₂ u₃ v cf < 0 := by
  simp only [Pi.mul_apply, p1_apply] at h₁ h₂ h₃
  unfold StokesFour.B3
  generalize StokesFour.B2 K t μ (q * p1 (t u₁)) u₂ u₃ v u₁ cf = b₁ at h₁ ⊢
  generalize StokesFour.B2 K t μ (q * p1 (t u₂)) u₁ u₃ v u₂ cf = b₂ at h₂ ⊢
  generalize StokesFour.B2 K t μ (q * p1 (t u₃)) u₁ u₂ v u₃ cf = b₃ at h₃ ⊢
  generalize Mo K t μ (q * p1 (t v)) = R at hR ⊢
  have e : ε * ((t u₂ - t u₁) * (t u₃ - t u₁) * (t u₃ - t u₂) * q (t u₁) * q (t u₂) * q (t u₃)) *
      (-1 / R * ((t u₁ - t v) * b₁ - (t u₂ - t v) * b₂ + (t u₃ - t v) * b₃)) =
      -(1 / R * (q (t u₁) * (t u₁ - t v) *
          (ε * ((t u₃ - t u₂) * (q (t u₂) * (t u₂ - t u₁)) * (q (t u₃) * (t u₃ - t u₁))) * b₁) +
        q (t u₂) * (t u₂ - t v) *
          (ε * ((t u₃ - t u₁) * (q (t u₁) * (t u₁ - t u₂)) * (q (t u₃) * (t u₃ - t u₂))) * b₂) +
        q (t u₃) * (t u₃ - t v) *
          (ε * ((t u₂ - t u₁) * (q (t u₁) * (t u₁ - t u₃)) * (q (t u₂) * (t u₂ - t u₃))) * b₃))) := by ring
  rw [e]
  refine neg_neg_of_pos (mul_pos (one_div_pos.2 hR) ?_)
  have := mul_pos hq₁ h₁
  have := mul_nonneg hq₂ h₂
  have := mul_nonneg hq₃ h₃
  linarith

theorem W4 (a b c d : ℕ) (cf : ℕ → ℕ → ℕ → ℕ) {ε : ℝ} (hR : 0 ≤ Mo K t μ 1)
    (h₁ : ε * ((t c - t b) * (t d - t b) * (t d - t c) * (1 * p1 (t a)) (t b) * (1 * p1 (t a)) (t c) *
      (1 * p1 (t a)) (t d)) * StokesFour.B3 K t μ (1 * p1 (t a)) b c d a cf ≤ 0)
    (h₂ : ε * ((t c - t a) * (t d - t a) * (t d - t c) * (1 * p1 (t b)) (t a) * (1 * p1 (t b)) (t c) *
      (1 * p1 (t b)) (t d)) * StokesFour.B3 K t μ (1 * p1 (t b)) a c d b cf ≤ 0)
    (h₃ : ε * ((t b - t a) * (t d - t a) * (t d - t b) * (1 * p1 (t c)) (t a) * (1 * p1 (t c)) (t b) *
      (1 * p1 (t c)) (t d)) * StokesFour.B3 K t μ (1 * p1 (t c)) a b d c cf ≤ 0)
    (h₄ : ε * ((t b - t a) * (t c - t a) * (t c - t b) * (1 * p1 (t d)) (t a) * (1 * p1 (t d)) (t b) *
      (1 * p1 (t d)) (t c)) * StokesFour.B3 K t μ (1 * p1 (t d)) a b c d cf ≤ 0) :
    0 ≤ ε * V4 (t a) (t b) (t c) (t d) * StokesFour.B4 K t μ 1 a b c d cf := by
  simp only [Pi.mul_apply, Pi.one_apply, p1_apply] at h₁ h₂ h₃ h₄
  unfold StokesFour.B4
  generalize StokesFour.B3 K t μ (1 * p1 (t a)) b c d a cf = T₁ at h₁ ⊢
  generalize StokesFour.B3 K t μ (1 * p1 (t b)) a c d b cf = T₂ at h₂ ⊢
  generalize StokesFour.B3 K t μ (1 * p1 (t c)) a b d c cf = T₃ at h₃ ⊢
  generalize StokesFour.B3 K t μ (1 * p1 (t d)) a b c d cf = T₄ at h₄ ⊢
  generalize Mo K t μ 1 = R at hR ⊢
  have e : ε * V4 (t a) (t b) (t c) (t d) * (-1 / R * (T₁ - T₂ + T₃ - T₄)) =
      1 / R * (-(ε * V4 (t a) (t b) (t c) (t d) * (T₁ - T₂ + T₃ - T₄))) := by ring
  rw [e]
  refine mul_nonneg (one_div_nonneg.2 hR) ?_
  unfold StokesFour.V4 StokesFour.V3
  linarith

theorem W4s (a b c d : ℕ) (cf : ℕ → ℕ → ℕ → ℕ) {ε : ℝ} (hR : 0 < Mo K t μ 1)
    (h₁ : ε * ((t c - t b) * (t d - t b) * (t d - t c) * (1 * p1 (t a)) (t b) * (1 * p1 (t a)) (t c) *
      (1 * p1 (t a)) (t d)) * StokesFour.B3 K t μ (1 * p1 (t a)) b c d a cf < 0)
    (h₂ : ε * ((t c - t a) * (t d - t a) * (t d - t c) * (1 * p1 (t b)) (t a) * (1 * p1 (t b)) (t c) *
      (1 * p1 (t b)) (t d)) * StokesFour.B3 K t μ (1 * p1 (t b)) a c d b cf ≤ 0)
    (h₃ : ε * ((t b - t a) * (t d - t a) * (t d - t b) * (1 * p1 (t c)) (t a) * (1 * p1 (t c)) (t b) *
      (1 * p1 (t c)) (t d)) * StokesFour.B3 K t μ (1 * p1 (t c)) a b d c cf ≤ 0)
    (h₄ : ε * ((t b - t a) * (t c - t a) * (t c - t b) * (1 * p1 (t d)) (t a) * (1 * p1 (t d)) (t b) *
      (1 * p1 (t d)) (t c)) * StokesFour.B3 K t μ (1 * p1 (t d)) a b c d cf ≤ 0) :
    0 < ε * V4 (t a) (t b) (t c) (t d) * StokesFour.B4 K t μ 1 a b c d cf := by
  simp only [Pi.mul_apply, Pi.one_apply, p1_apply] at h₁ h₂ h₃ h₄
  unfold StokesFour.B4
  generalize StokesFour.B3 K t μ (1 * p1 (t a)) b c d a cf = T₁ at h₁ ⊢
  generalize StokesFour.B3 K t μ (1 * p1 (t b)) a c d b cf = T₂ at h₂ ⊢
  generalize StokesFour.B3 K t μ (1 * p1 (t c)) a b d c cf = T₃ at h₃ ⊢
  generalize StokesFour.B3 K t μ (1 * p1 (t d)) a b c d cf = T₄ at h₄ ⊢
  generalize Mo K t μ 1 = R at hR ⊢
  have e : ε * V4 (t a) (t b) (t c) (t d) * (-1 / R * (T₁ - T₂ + T₃ - T₄)) =
      1 / R * (-(ε * V4 (t a) (t b) (t c) (t d) * (T₁ - T₂ + T₃ - T₄))) := by ring
  rw [e]
  refine mul_pos (one_div_pos.2 hR) ?_
  unfold StokesFour.V4 StokesFour.V3
  linarith

end Levels

/-! ## The face function of a tetrahedron has the sign of its bracket -/

section Face

variable {K : ℕ} {t μ : ℕ → ℝ}

theorem sq_term (v u x : ℕ) : 0 ≤ (1 * p1 (t v) * p1 (t u)) (t x) * ((t x - t v) * (t x - t u)) := by
  simp only [Pi.mul_apply, Pi.one_apply, p1_apply]
  nlinarith [sq_nonneg ((t x - t v) * (t x - t u))]

theorem lin_term (v u : ℕ) : 0 ≤ (1 * p1 (t v)) (t u) * (t u - t v) := by
  simp only [Pi.mul_apply, Pi.one_apply, p1_apply]
  nlinarith [sq_nonneg (t u - t v)]

/-- **The face function `B₄` of a tetrahedron `a b c d` has the sign `ε` of its brackets**, when every level-one reference is
one-sided at the remaining node and the moments of squares are `≥ 0`. -/
theorem B4_sign (τ : Finset ℕ) (a b c d : ℕ) (cf : ℕ → ℕ → ℕ → ℕ) {ε : ℝ}
    (ha : a ∈ τ) (hb : b ∈ τ) (hc : c ∈ τ) (hd : d ∈ τ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hR : 0 ≤ Mo K t μ 1)
    (hR₁ : ∀ v, v ∈ τ → 0 ≤ Mo K t μ (1 * p1 (t v) * p1 (t v)))
    (hR₂ : ∀ v u, v ∈ τ → u ∈ τ → v ≠ u → 0 ≤ Mo K t μ (1 * p1 (t v) * p1 (t u) * (p1 (t v) * p1 (t u))))
    (hcf : ∀ v u x y, v ∈ τ → u ∈ τ → x ∈ τ → y ∈ τ → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y → x ≠ y →
      0 ≤ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t (cf v u x))) (t y) *
        Mo K t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t (cf v u x))))
    (hF : ∀ v u x y, v ∈ τ → u ∈ τ → x ∈ τ → y ∈ τ → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y → x ≠ y →
      0 ≤ ε * Mo K t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t y))) :
    0 ≤ ε * V4 (t a) (t b) (t c) (t d) * StokesFour.B4 K t μ 1 a b c d cf := by
  have hB1 : ∀ v u x y, v ∈ τ → u ∈ τ → x ∈ τ → y ∈ τ → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y → x ≠ y →
      ε * (1 * p1 (t v) * p1 (t u) * p1 (t x)) (t y) *
        StokesFour.B1 K t μ (1 * p1 (t v) * p1 (t u) * p1 (t x)) y (cf v u x) ≤ 0 :=
    fun v u x y hv hu hx hy h1 h2 h3 h4 h5 h6 =>
      W1 _ y (cf v u x) (hcf v u x y hv hu hx hy h1 h2 h3 h4 h5 h6) (hF v u x y hv hu hx hy h1 h2 h3 h4 h5 h6)
  have hB2 : ∀ v u x y, v ∈ τ → u ∈ τ → x ∈ τ → y ∈ τ → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y → x ≠ y →
      0 ≤ ε * ((t y - t x) * (1 * p1 (t v) * p1 (t u)) (t x) * (1 * p1 (t v) * p1 (t u)) (t y)) *
        StokesFour.B2 K t μ (1 * p1 (t v) * p1 (t u)) x y v u cf :=
    fun v u x y hv hu hx hy h1 h2 h3 h4 h5 h6 =>
      W2 _ x y v u cf (sq_term v u x) (sq_term v u y) (hR₂ v u hv hu h1)
        (hB1 v u x y hv hu hx hy h1 h2 h3 h4 h5 h6) (hB1 v u y x hv hu hy hx h1 h3 h2 h5 h4 h6.symm)
  have hB3 : ∀ v u x y, v ∈ τ → u ∈ τ → x ∈ τ → y ∈ τ → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y → x ≠ y →
      ε * ((t x - t u) * (t y - t u) * (t y - t x) * (1 * p1 (t v)) (t u) * (1 * p1 (t v)) (t x) *
        (1 * p1 (t v)) (t y)) * StokesFour.B3 K t μ (1 * p1 (t v)) u x y v cf ≤ 0 :=
    fun v u x y hv hu hx hy h1 h2 h3 h4 h5 h6 =>
      W3 _ u x y v cf (lin_term v u) (lin_term v x) (lin_term v y) (hR₁ v hv)
        (hB2 v u x y hv hu hx hy h1 h2 h3 h4 h5 h6)
        (hB2 v x u y hv hx hu hy h2 h1 h3 h4.symm h6 h5)
        (hB2 v y u x hv hy hu hx h3 h1 h2 h5.symm h6.symm h4)
  exact W4 a b c d cf hR (hB3 a b c d ha hb hc hd hab hac had hbc hbd hcd)
    (hB3 b a c d hb ha hc hd hab.symm hbc hbd hac had hcd)
    (hB3 c a b d hc ha hb hd hac.symm hbc.symm hcd hab had hbd)
    (hB3 d a b c hd ha hb hc had.symm hbd.symm hcd.symm hab hac hbc)

/-- **Strictly**, when the flag `a ⊂ ab ⊂ abc ⊂ abcd` has a strict sign at every level. -/
theorem B4_sign_pos (τ : Finset ℕ) (a b c d : ℕ) (cf : ℕ → ℕ → ℕ → ℕ) {ε : ℝ}
    (ha : a ∈ τ) (hb : b ∈ τ) (hc : c ∈ τ) (hd : d ∈ τ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hR : 0 < Mo K t μ 1)
    (hR₁ : ∀ v, v ∈ τ → 0 ≤ Mo K t μ (1 * p1 (t v) * p1 (t v)))
    (hR₂ : ∀ v u, v ∈ τ → u ∈ τ → v ≠ u → 0 ≤ Mo K t μ (1 * p1 (t v) * p1 (t u) * (p1 (t v) * p1 (t u))))
    (hcf : ∀ v u x y, v ∈ τ → u ∈ τ → x ∈ τ → y ∈ τ → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y → x ≠ y →
      0 ≤ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t (cf v u x))) (t y) *
        Mo K t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t (cf v u x))))
    (hF : ∀ v u x y, v ∈ τ → u ∈ τ → x ∈ τ → y ∈ τ → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y → x ≠ y →
      0 ≤ ε * Mo K t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t y)))
    (hR₁s : 0 < Mo K t μ (1 * p1 (t a) * p1 (t a)))
    (hR₂s : 0 < Mo K t μ (1 * p1 (t a) * p1 (t b) * (p1 (t a) * p1 (t b))))
    (hcfs : 0 < (1 * p1 (t a) * p1 (t b) * p1 (t c) * p1 (t (cf a b c))) (t d) *
      Mo K t μ (1 * p1 (t a) * p1 (t b) * p1 (t c) * p1 (t (cf a b c))))
    (hFs : 0 < ε * Mo K t μ (1 * p1 (t a) * p1 (t b) * p1 (t c) * p1 (t d)))
    (htab : t a ≠ t b) (htac : t a ≠ t c) (htbc : t b ≠ t c) :
    0 < ε * V4 (t a) (t b) (t c) (t d) * StokesFour.B4 K t μ 1 a b c d cf := by
  have hB1 : ∀ v u x y, v ∈ τ → u ∈ τ → x ∈ τ → y ∈ τ → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y → x ≠ y →
      ε * (1 * p1 (t v) * p1 (t u) * p1 (t x)) (t y) *
        StokesFour.B1 K t μ (1 * p1 (t v) * p1 (t u) * p1 (t x)) y (cf v u x) ≤ 0 :=
    fun v u x y hv hu hx hy h1 h2 h3 h4 h5 h6 =>
      W1 _ y (cf v u x) (hcf v u x y hv hu hx hy h1 h2 h3 h4 h5 h6) (hF v u x y hv hu hx hy h1 h2 h3 h4 h5 h6)
  have hB2 : ∀ v u x y, v ∈ τ → u ∈ τ → x ∈ τ → y ∈ τ → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y → x ≠ y →
      0 ≤ ε * ((t y - t x) * (1 * p1 (t v) * p1 (t u)) (t x) * (1 * p1 (t v) * p1 (t u)) (t y)) *
        StokesFour.B2 K t μ (1 * p1 (t v) * p1 (t u)) x y v u cf :=
    fun v u x y hv hu hx hy h1 h2 h3 h4 h5 h6 =>
      W2 _ x y v u cf (sq_term v u x) (sq_term v u y) (hR₂ v u hv hu h1)
        (hB1 v u x y hv hu hx hy h1 h2 h3 h4 h5 h6) (hB1 v u y x hv hu hy hx h1 h3 h2 h5 h4 h6.symm)
  have hB3 : ∀ v u x y, v ∈ τ → u ∈ τ → x ∈ τ → y ∈ τ → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y → x ≠ y →
      ε * ((t x - t u) * (t y - t u) * (t y - t x) * (1 * p1 (t v)) (t u) * (1 * p1 (t v)) (t x) *
        (1 * p1 (t v)) (t y)) * StokesFour.B3 K t μ (1 * p1 (t v)) u x y v cf ≤ 0 :=
    fun v u x y hv hu hx hy h1 h2 h3 h4 h5 h6 =>
      W3 _ u x y v cf (lin_term v u) (lin_term v x) (lin_term v y) (hR₁ v hv)
        (hB2 v u x y hv hu hx hy h1 h2 h3 h4 h5 h6)
        (hB2 v x u y hv hx hu hy h2 h1 h3 h4.symm h6 h5)
        (hB2 v y u x hv hy hu hx h3 h1 h2 h5.symm h6.symm h4)
  have hA : 0 < (1 * p1 (t a) * p1 (t b)) (t c) * ((t c - t a) * (t c - t b)) := by
    have h0 : (t c - t a) * (t c - t b) ≠ 0 := mul_ne_zero (sub_ne_zero.2 htac.symm) (sub_ne_zero.2 htbc.symm)
    have e : (1 * p1 (t a) * p1 (t b)) (t c) * ((t c - t a) * (t c - t b)) = ((t c - t a) * (t c - t b)) ^ 2 := by
      simp only [Pi.mul_apply, Pi.one_apply, p1_apply]; ring
    rw [e]
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h0))
  have hL : 0 < (1 * p1 (t a)) (t b) * (t b - t a) := by
    have h0 : t b - t a ≠ 0 := sub_ne_zero.2 htab.symm
    have e : (1 * p1 (t a)) (t b) * (t b - t a) = (t b - t a) ^ 2 := by
      simp only [Pi.mul_apply, Pi.one_apply, p1_apply]; ring
    rw [e]
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h0))
  have s1 := W1s (1 * p1 (t a) * p1 (t b) * p1 (t c)) d (cf a b c) hcfs hFs
  have s2 := W2s (1 * p1 (t a) * p1 (t b)) c d a b cf hA (sq_term a b d) hR₂s s1
    (hB1 a b d c ha hb hd hc hab had hac hbd hbc hcd.symm)
  have s3 := W3s (1 * p1 (t a)) b c d a cf hL (lin_term a c) (lin_term a d) hR₁s s2
    (hB2 a c b d ha hc hb hd hac hab had hbc.symm hcd hbd)
    (hB2 a d b c ha hd hb hc had hab hac hbd.symm hcd.symm hbc)
  exact W4s a b c d cf hR s3 (hB3 b a c d hb ha hc hd hab.symm hbc hbd hac had hcd)
    (hB3 c a b d hc ha hb hd hac.symm hbc.symm hcd hab had hbd)
    (hB3 d a b c hd ha hb hc had.symm hbd.symm hcd.symm hab hac hbc)

end Face

/-! ## Gale's evenness and the reference choice -/

section Gale

variable {t μ : ℕ → ℝ} {N : ℕ}

open BlockCanonicalFour (Increasing)

theorem incr_le (ht : Increasing t N) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) : t i ≤ t j := by
  rcases hij.lt_or_eq with h | rfl
  · exact (ht i j h hj).le
  · exact le_rfl

theorem incr_ne (ht : Increasing t N) {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (h : i ≠ j) : t i ≠ t j := by
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · exact (ht i j h' hj).ne
  · exact (ht j i h' hi).ne'

/-- **Gale's evenness, inner facets**: `(t − t_i)(t − t_{i+1})(t − t_j)(t − t_{j+1}) ≥ 0` at every node. -/
theorem inner_quartic (ht : Increasing t N) {i j l : ℕ} (hij : i + 1 < j) (hj : j + 1 ≤ N) (hl : l ≤ N) :
    0 ≤ (t l - t i) * (t l - t (i + 1)) * (t l - t j) * (t l - t (j + 1)) := by
  rcases le_or_gt l i with h | h
  · have a1 := sub_nonpos.2 (incr_le ht h (by omega))
    have a2 := sub_nonpos.2 (incr_le ht (by omega : l ≤ i + 1) (by omega))
    have a3 := sub_nonpos.2 (incr_le ht (by omega : l ≤ j) (by omega))
    have a4 := sub_nonpos.2 (incr_le ht (by omega : l ≤ j + 1) hj)
    have := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos a1 a2) (mul_nonneg_of_nonpos_of_nonpos a3 a4)
    linarith
  rcases le_or_gt l j with h' | h'
  · have a1 := sub_nonneg.2 (incr_le ht h.le hl)
    have a2 := sub_nonneg.2 (incr_le ht (by omega : i + 1 ≤ l) hl)
    have a3 := sub_nonpos.2 (incr_le ht h' (by omega))
    have a4 := sub_nonpos.2 (incr_le ht (by omega : l ≤ j + 1) hj)
    have := mul_nonneg (mul_nonneg a1 a2) (mul_nonneg_of_nonpos_of_nonpos a3 a4)
    linarith
  · have a1 := sub_nonneg.2 (incr_le ht (by omega : i ≤ l) hl)
    have a2 := sub_nonneg.2 (incr_le ht (by omega : i + 1 ≤ l) hl)
    have a3 := sub_nonneg.2 (incr_le ht h'.le hl)
    have a4 := sub_nonneg.2 (incr_le ht (by omega : j + 1 ≤ l) hl)
    have := mul_nonneg (mul_nonneg a1 a2) (mul_nonneg a3 a4)
    linarith

/-- **Gale's evenness, facets through the closing pair**: `(t − t₀)(t − t_i)(t − t_{i+1})(t − t_N) ≤ 0` at every node. -/
theorem wrap_quartic (ht : Increasing t N) {i l : ℕ} (hiN : i + 2 ≤ N) (hl : l ≤ N) :
    (t l - t 0) * (t l - t i) * (t l - t (i + 1)) * (t l - t N) ≤ 0 := by
  have a0 := sub_nonneg.2 (incr_le ht (Nat.zero_le l) hl)
  have aN := sub_nonpos.2 (incr_le ht hl le_rfl)
  have hmid : 0 ≤ (t l - t i) * (t l - t (i + 1)) := by
    rcases le_or_gt l i with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (incr_le ht h (by omega)))
        (sub_nonpos.2 (incr_le ht (by omega) (by omega)))
    · exact mul_nonneg (sub_nonneg.2 (incr_le ht h.le hl)) (sub_nonneg.2 (incr_le ht (by omega) hl))
  have := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg a0 hmid) aN
  linarith

/-- The quartic of four distinct members of `{a, b, c, d}` is the quartic of `a b c d`. -/
theorem perm4 {a b c d v u x y : ℕ} (hv : v ∈ ({a, b, c, d} : Finset ℕ)) (hu : u ∈ ({a, b, c, d} : Finset ℕ))
    (hx : x ∈ ({a, b, c, d} : Finset ℕ)) (hy : y ∈ ({a, b, c, d} : Finset ℕ))
    (hvu : v ≠ u) (hvx : v ≠ x) (hvy : v ≠ y) (hux : u ≠ x) (huy : u ≠ y) (hxy : x ≠ y) (s : ℕ → ℝ) (z : ℝ) :
    (z - s v) * (z - s u) * (z - s x) * (z - s y) = (z - s a) * (z - s b) * (z - s c) * (z - s d) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv hu hx hy
  rcases hv with rfl | rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl <;>
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    first | (exfalso; omega) | ring

open Classical in
/-- **The reference choice.** For a triangle `v u x`, a fourth node `c ≤ N` whose quartic `(t − t_v)(t − t_u)(t − t_x)(t − t_c)`
is one-signed at the nodes and has nonzero moment, if there is one (every boundary triangle has one: a facet through it);
otherwise a node with nonzero moment, if there is one. -/
noncomputable def cfN (N : ℕ) (t μ : ℕ → ℝ) (v u x : ℕ) : ℕ :=
  if h : ∃ c, c ≤ N ∧ OneSided N t (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t c)) ∧
      Mo N t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t c)) ≠ 0 then h.choose
  else if h' : ∃ c, c ≤ N ∧ Mo N t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t c)) ≠ 0 then h'.choose else 0

theorem cfN_side {v u x : ℕ} (h : ∃ c, c ≤ N ∧ OneSided N t (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t c)) ∧
      Mo N t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t c)) ≠ 0) :
    cfN N t μ v u x ≤ N ∧ OneSided N t (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t (cfN N t μ v u x))) ∧
      Mo N t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t (cfN N t μ v u x))) ≠ 0 := by
  unfold cfN
  rw [dif_pos h]
  exact h.choose_spec

theorem cfN_ne {v u x : ℕ} (h : ∃ c, c ≤ N ∧ Mo N t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t c)) ≠ 0) :
    Mo N t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t (cfN N t μ v u x))) ≠ 0 := by
  unfold cfN
  split_ifs with h₁
  · exact h₁.choose_spec.2.2
  · exact h.choose_spec.2

end Gale

/-! ## Every boundary facet carries the sign of its bracket -/

section Facet

variable {t μ : ℕ → ℝ} {N : ℕ}

open BlockCanonicalFour (Increasing)

theorem V4_pos' {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) : 0 < V4 a b c d := by
  unfold V4 V3
  have := sub_pos.2 hab; have := sub_pos.2 hbc; have := sub_pos.2 hcd
  have : 0 < c - a := by linarith
  have : 0 < d - a := by linarith
  have : 0 < d - b := by linarith
  positivity

/-- **A facet's face function has the sign `ε` of its quartic**, for the reference choice `cfN`. -/
theorem facet_sign (hμ : ∀ l, l ≤ N → 0 < μ l) (ht : Increasing t N)
    {a b c d : ℕ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (haN : a ≤ N) (hbN : b ≤ N) (hcN : c ≤ N) (hdN : d ≤ N) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hQ : ∀ l, l ≤ N → 0 ≤ ε * ((t l - t a) * (t l - t b) * (t l - t c) * (t l - t d)))
    {l₀ : ℕ} (hl₀N : l₀ ≤ N) (hl₀ : l₀ ≠ a ∧ l₀ ≠ b ∧ l₀ ≠ c ∧ l₀ ≠ d) :
    0 ≤ ε * V4 (t a) (t b) (t c) (t d) * StokesFour.B4 N t μ 1 a b c d (cfN N t μ) ∧
      (cfN N t μ a b c ≠ d → 0 < ε * V4 (t a) (t b) (t c) (t d) * StokesFour.B4 N t μ 1 a b c d (cfN N t μ)) := by
  have hμ' : ∀ l, l ≤ N → 0 ≤ μ l := fun l hl => (hμ l hl).le
  have hmemN : ∀ v, v ∈ ({a, b, c, d} : Finset ℕ) → v ≤ N := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hval : ∀ v u x y, v ∈ ({a, b, c, d} : Finset ℕ) → u ∈ ({a, b, c, d} : Finset ℕ) →
      x ∈ ({a, b, c, d} : Finset ℕ) → y ∈ ({a, b, c, d} : Finset ℕ) → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y →
      x ≠ y → ∀ z, (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t y)) z =
        (z - t a) * (z - t b) * (z - t c) * (z - t d) := by
    intro v u x y hv hu hx hy h1 h2 h3 h4 h5 h6 z
    simp only [Pi.mul_apply, p1_apply, one_mul]
    exact perm4 hv hu hx hy h1 h2 h3 h4 h5 h6 t z
  have hQ0 : (t l₀ - t a) * (t l₀ - t b) * (t l₀ - t c) * (t l₀ - t d) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (incr_ne ht hl₀N haN hl₀.1))
      (sub_ne_zero.2 (incr_ne ht hl₀N hbN hl₀.2.1))) (sub_ne_zero.2 (incr_ne ht hl₀N hcN hl₀.2.2.1)))
      (sub_ne_zero.2 (incr_ne ht hl₀N hdN hl₀.2.2.2))
  have hside : ∀ v u x y, v ∈ ({a, b, c, d} : Finset ℕ) → u ∈ ({a, b, c, d} : Finset ℕ) →
      x ∈ ({a, b, c, d} : Finset ℕ) → y ∈ ({a, b, c, d} : Finset ℕ) → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y →
      x ≠ y → OneSided N t (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t y)) := by
    intro v u x y hv hu hx hy h1 h2 h3 h4 h5 h6
    rcases hε with rfl | rfl
    · left; intro l hl; rw [hval v u x y hv hu hx hy h1 h2 h3 h4 h5 h6]; linarith [hQ l hl]
    · right; intro l hl; rw [hval v u x y hv hu hx hy h1 h2 h3 h4 h5 h6]; linarith [hQ l hl]
  have hne : ∀ v u x y, v ∈ ({a, b, c, d} : Finset ℕ) → u ∈ ({a, b, c, d} : Finset ℕ) →
      x ∈ ({a, b, c, d} : Finset ℕ) → y ∈ ({a, b, c, d} : Finset ℕ) → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y →
      x ≠ y → Mo N t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t y)) ≠ 0 :=
    fun v u x y hv hu hx hy h1 h2 h3 h4 h5 h6 => oneSided_ne hμ (hside v u x y hv hu hx hy h1 h2 h3 h4 h5 h6) hl₀N
      (by rw [hval v u x y hv hu hx hy h1 h2 h3 h4 h5 h6]; exact hQ0)
  have hR : 0 < Mo N t μ 1 := Mo_pos hμ (fun l _ => by simp) (Nat.zero_le N) (by simp)
  have hR₁ : ∀ v, v ∈ ({a, b, c, d} : Finset ℕ) → 0 ≤ Mo N t μ (1 * p1 (t v) * p1 (t v)) := fun v _ =>
    Mo_nonneg hμ' fun l _ => by
      simp only [Pi.mul_apply, Pi.one_apply, p1_apply]; nlinarith [sq_nonneg (t l - t v)]
  have hR₂ : ∀ v u, v ∈ ({a, b, c, d} : Finset ℕ) → u ∈ ({a, b, c, d} : Finset ℕ) → v ≠ u →
      0 ≤ Mo N t μ (1 * p1 (t v) * p1 (t u) * (p1 (t v) * p1 (t u))) := fun v u _ _ _ =>
    Mo_nonneg hμ' fun l _ => by
      simp only [Pi.mul_apply, Pi.one_apply, p1_apply]; nlinarith [sq_nonneg ((t l - t v) * (t l - t u))]
  have hcf : ∀ v u x y, v ∈ ({a, b, c, d} : Finset ℕ) → u ∈ ({a, b, c, d} : Finset ℕ) →
      x ∈ ({a, b, c, d} : Finset ℕ) → y ∈ ({a, b, c, d} : Finset ℕ) → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y →
      x ≠ y → 0 ≤ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t (cfN N t μ v u x))) (t y) *
        Mo N t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t (cfN N t μ v u x))) := by
    intro v u x y hv hu hx hy h1 h2 h3 h4 h5 h6
    have s := cfN_side (μ := μ) ⟨y, hmemN y hy, hside v u x y hv hu hx hy h1 h2 h3 h4 h5 h6,
      hne v u x y hv hu hx hy h1 h2 h3 h4 h5 h6⟩
    exact oneSided_mul hμ' s.2.1 (hmemN y hy)
  have hF : ∀ v u x y, v ∈ ({a, b, c, d} : Finset ℕ) → u ∈ ({a, b, c, d} : Finset ℕ) →
      x ∈ ({a, b, c, d} : Finset ℕ) → y ∈ ({a, b, c, d} : Finset ℕ) → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y →
      x ≠ y → 0 ≤ ε * Mo N t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t y)) := by
    intro v u x y hv hu hx hy h1 h2 h3 h4 h5 h6
    rcases hε with rfl | rfl
    · rw [one_mul]
      exact Mo_nonneg hμ' fun l hl => by rw [hval v u x y hv hu hx hy h1 h2 h3 h4 h5 h6]; linarith [hQ l hl]
    · have := Mo_nonpos hμ' (t := t) (f := 1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t y)) fun l hl => by
        rw [hval v u x y hv hu hx hy h1 h2 h3 h4 h5 h6]; linarith [hQ l hl]
      linarith
  have ha : a ∈ ({a, b, c, d} : Finset ℕ) := by simp
  have hb : b ∈ ({a, b, c, d} : Finset ℕ) := by simp
  have hc : c ∈ ({a, b, c, d} : Finset ℕ) := by simp
  have hd : d ∈ ({a, b, c, d} : Finset ℕ) := by simp
  refine ⟨B4_sign _ a b c d _ ha hb hc hd hab hac had hbc hbd hcd hR.le hR₁ hR₂ hcf hF, fun hcd' => ?_⟩
  have hR₁s : 0 < Mo N t μ (1 * p1 (t a) * p1 (t a)) := by
    refine Mo_pos hμ (fun l _ => ?_) hl₀N ?_
    · simp only [Pi.mul_apply, Pi.one_apply, p1_apply]; nlinarith [sq_nonneg (t l - t a)]
    · simp only [Pi.mul_apply, p1_apply, one_mul]
      exact mul_ne_zero (sub_ne_zero.2 (incr_ne ht hl₀N haN hl₀.1)) (sub_ne_zero.2 (incr_ne ht hl₀N haN hl₀.1))
  have hR₂s : 0 < Mo N t μ (1 * p1 (t a) * p1 (t b) * (p1 (t a) * p1 (t b))) := by
    refine Mo_pos hμ (fun l _ => ?_) hl₀N ?_
    · simp only [Pi.mul_apply, Pi.one_apply, p1_apply]; nlinarith [sq_nonneg ((t l - t a) * (t l - t b))]
    · simp only [Pi.mul_apply, p1_apply, one_mul]
      have e1 := sub_ne_zero.2 (incr_ne ht hl₀N haN hl₀.1)
      have e2 := sub_ne_zero.2 (incr_ne ht hl₀N hbN hl₀.2.1)
      exact mul_ne_zero (mul_ne_zero e1 e2) (mul_ne_zero e1 e2)
  have s := cfN_side (μ := μ) ⟨d, hdN, hside a b c d ha hb hc hd hab hac had hbc hbd hcd,
    hne a b c d ha hb hc hd hab hac had hbc hbd hcd⟩
  have hcfs : 0 < (1 * p1 (t a) * p1 (t b) * p1 (t c) * p1 (t (cfN N t μ a b c))) (t d) *
      Mo N t μ (1 * p1 (t a) * p1 (t b) * p1 (t c) * p1 (t (cfN N t μ a b c))) := by
    refine oneSided_mul_pos hμ s.2.1 hdN ?_
    simp only [Pi.mul_apply, p1_apply, one_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 (incr_ne ht hdN haN had.symm))
      (sub_ne_zero.2 (incr_ne ht hdN hbN hbd.symm))) (sub_ne_zero.2 (incr_ne ht hdN hcN hcd.symm)))
      (sub_ne_zero.2 (incr_ne ht hdN s.1 (Ne.symm hcd')))
  have hFs : 0 < ε * Mo N t μ (1 * p1 (t a) * p1 (t b) * p1 (t c) * p1 (t d)) := by
    have hv := hval a b c d ha hb hc hd hab hac had hbc hbd hcd
    rcases hε with rfl | rfl
    · rw [one_mul]
      exact Mo_pos hμ (fun l hl => by rw [hv]; linarith [hQ l hl]) hl₀N (by rw [hv]; exact hQ0)
    · have := Mo_neg hμ (t := t) (f := 1 * p1 (t a) * p1 (t b) * p1 (t c) * p1 (t d))
        (fun l hl => by rw [hv]; linarith [hQ l hl]) hl₀N (by rw [hv]; exact hQ0)
      linarith
  exact B4_sign_pos _ a b c d _ ha hb hc hd hab hac had hbc hbd hcd hR hR₁ hR₂ hcf hF hR₁s hR₂s hcfs hFs
    (incr_ne ht haN hbN hab) (incr_ne ht haN hcN hac) (incr_ne ht hbN hcN hbc)

end Facet

/-! ## The closed form is positive -/

section Closed

variable {t μ : ℕ → ℝ} {N : ℕ}

open BlockCanonicalFour (Increasing)

theorem inner_l0 {i j : ℕ} (hij : i + 1 < j) (hN : 4 ≤ N) :
    ∃ l₀, l₀ ≤ N ∧ (l₀ ≠ i ∧ l₀ ≠ i + 1 ∧ l₀ ≠ j ∧ l₀ ≠ j + 1) := by
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · by_cases hj2 : j = 2
    · exact ⟨4, hN, by omega⟩
    · exact ⟨2, by omega, by omega⟩
  · exact ⟨0, by omega, by omega⟩

/-- **Inner facets**: `B₄(i, i+1, j, j+1) ≥ 0`, and `> 0` when the reference of `i, i+1, j` is not `j + 1`. -/
theorem inner_B4 (hN : 4 ≤ N) (ht : Increasing t N) (hμ : ∀ l, l ≤ N → 0 < μ l) {i j : ℕ} (hij : i + 1 < j)
    (hj : j + 1 ≤ N) :
    0 ≤ StokesFour.B4 N t μ 1 i (i + 1) j (j + 1) (cfN N t μ) ∧
      (cfN N t μ i (i + 1) j ≠ j + 1 → 0 < StokesFour.B4 N t μ 1 i (i + 1) j (j + 1) (cfN N t μ)) := by
  obtain ⟨l₀, hl₀N, hl₀⟩ := inner_l0 hij hN
  have h := facet_sign hμ ht (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) hj (Or.inl rfl) (fun l hl => by rw [one_mul]; exact inner_quartic ht hij hj hl) hl₀N hl₀
  have hV : 0 < V4 (t i) (t (i + 1)) (t j) (t (j + 1)) :=
    V4_pos' (ht i (i + 1) (by omega) (by omega)) (ht (i + 1) j hij (by omega)) (ht j (j + 1) (by omega) hj)
  simp only [one_mul] at h
  exact ⟨(mul_nonneg_iff_of_pos_left hV).1 h.1, fun hc => (mul_pos_iff_of_pos_left hV).1 (h.2 hc)⟩

/-- **Facets through the closing pair**: `B₄(0, i, i+1, N) ≤ 0`, and `< 0` when the reference of `0, i, i+1` is not `N`. -/
theorem wrap_B4 (hN : 4 ≤ N) (ht : Increasing t N) (hμ : ∀ l, l ≤ N → 0 < μ l) {i : ℕ} (hi : 1 ≤ i)
    (hiN : i + 2 ≤ N) :
    StokesFour.B4 N t μ 1 0 i (i + 1) N (cfN N t μ) ≤ 0 ∧
      (cfN N t μ 0 i (i + 1) ≠ N → StokesFour.B4 N t μ 1 0 i (i + 1) N (cfN N t μ) < 0) := by
  obtain ⟨l₀, hl₀N, hl₀⟩ : ∃ l₀, l₀ ≤ N ∧ (l₀ ≠ 0 ∧ l₀ ≠ i ∧ l₀ ≠ i + 1 ∧ l₀ ≠ N) := by
    by_cases hi' : i = 1
    · exact ⟨3, by omega, by omega⟩
    · exact ⟨1, by omega, by omega⟩
  have h := facet_sign hμ ht (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (Nat.zero_le N)
    (by omega) (by omega) le_rfl (Or.inr rfl) (fun l hl => by linarith [wrap_quartic ht hiN hl (i := i)]) hl₀N hl₀
  have hV : 0 < V4 (t 0) (t i) (t (i + 1)) (t N) :=
    V4_pos' (ht 0 i (by omega) (by omega)) (ht i (i + 1) (by omega) (by omega)) (ht (i + 1) N (by omega) le_rfl)
  refine ⟨not_lt.1 fun hpos => ?_, fun hc => not_le.1 fun hpos => ?_⟩
  · have := mul_pos hV hpos
    linarith [h.1]
  · have := mul_nonneg hV.le hpos
    linarith [h.2 hc]

/-- **The closed form is positive**: for `N ≥ 4` zeros-plus-one and positive weights at increasing nodes,
`Σ_inner B₄ − Σ_wrap B₄ > 0`. Every inner term is `≥ 0`, every wrap term `≤ 0`, and the triangle `0 1 2` lies in the two facets
`{0, 1, 2, 3}` and `{0, 1, 2, N}`, of which its reference misses at least one: that facet's term is strict. -/
theorem facetSum_pos (hN : 4 ≤ N) (ht : Increasing t N) (hμ : ∀ l, l ≤ N → 0 < μ l) :
    0 < innerSum N t μ (cfN N t μ) N - wrapSum N t μ (cfN N t μ) N := by
  have hin : ∀ j ∈ Finset.Ico 2 N, ∀ i ∈ Finset.range (j - 1),
      0 ≤ StokesFour.B4 N t μ 1 i (i + 1) j (j + 1) (cfN N t μ) := by
    intro j hj i hi
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_range] at hi
    exact (inner_B4 hN ht hμ (by omega) (by omega)).1
  have hwr : ∀ i ∈ Finset.Ico 1 (N - 1), StokesFour.B4 N t μ 1 0 i (i + 1) N (cfN N t μ) ≤ 0 := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    exact (wrap_B4 hN ht hμ hi.1 (by omega)).1
  have hI : 0 ≤ innerSum N t μ (cfN N t μ) N := Finset.sum_nonneg fun j hj => Finset.sum_nonneg (hin j hj)
  have hW : wrapSum N t μ (cfN N t μ) N ≤ 0 := Finset.sum_nonpos hwr
  by_cases hc : cfN N t μ 0 1 2 = 3
  · have hneg := (wrap_B4 hN ht hμ (le_refl 1) (by omega)).2 (by rw [show (1 : ℕ) + 1 = 2 from rfl, hc]; omega)
    have h1 : (1 : ℕ) ∈ Finset.Ico 1 (N - 1) := by rw [Finset.mem_Ico]; omega
    have hle : wrapSum N t μ (cfN N t μ) N ≤ StokesFour.B4 N t μ 1 0 1 (1 + 1) N (cfN N t μ) := by
      unfold wrapSum
      rw [← Finset.add_sum_erase _ _ h1]
      have : ∑ i ∈ (Finset.Ico 1 (N - 1)).erase 1, StokesFour.B4 N t μ 1 0 i (i + 1) N (cfN N t μ) ≤ 0 :=
        Finset.sum_nonpos fun i hi => hwr i (Finset.mem_of_mem_erase hi)
      linarith
    linarith
  · have hpos := (inner_B4 hN ht hμ (by omega : 0 + 1 < 2) (by omega)).2 hc
    have h2 : (2 : ℕ) ∈ Finset.Ico 2 N := by rw [Finset.mem_Ico]; omega
    have hle : StokesFour.B4 N t μ 1 0 (0 + 1) 2 (2 + 1) (cfN N t μ) ≤ innerSum N t μ (cfN N t μ) N := by
      unfold innerSum
      have := Finset.single_le_sum (f := fun j => ∑ i ∈ Finset.range (j - 1),
        StokesFour.B4 N t μ 1 i (i + 1) j (j + 1) (cfN N t μ)) (fun j hj => Finset.sum_nonneg (hin j hj)) h2
      simpa only [show (2 : ℕ) - 1 = 1 from rfl, Finset.sum_range_one] using this
    linarith

/-- The denominators of the Stokes forms of the BCFW simplices are nonzero once their face brackets are. -/
theorem stokesGood_bcfw (ht : Increasing t N) (hμ : ∀ l, l ≤ N → 0 < μ l) {i j : ℕ} (hi : 1 ≤ i)
    (hij : i + 2 ≤ j) (hj : j + 1 ≤ N)
    (hB : ∀ v u x y, v ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) → u ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) →
      x ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) → y ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) →
      v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y → x ≠ y →
      Mo N t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t y)) ≠ 0) :
    StokesGood N t μ (cfN N t μ) {0, i, i + 1, j, j + 1} := by
  have hmemN : ∀ v, v ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) → v ≤ N := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    omega
  refine ⟨hB, (Mo_pos hμ (fun l _ => by simp) (Nat.zero_le N) (by simp)).ne', ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨l₀, hl₀N, hl₀⟩ : ∃ l₀, l₀ ≤ N ∧ l₀ ≠ v := by
      by_cases h0 : v = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, Nat.zero_le N, Ne.symm h0⟩
    refine (Mo_pos hμ (fun l _ => ?_) hl₀N ?_).ne'
    · simp only [Pi.mul_apply, Pi.one_apply, p1_apply]; nlinarith [sq_nonneg (t l - t v)]
    · simp only [Pi.mul_apply, p1_apply, one_mul]
      have e := sub_ne_zero.2 (incr_ne ht hl₀N (hmemN v hv) hl₀)
      exact mul_ne_zero e e
  · intro v u hv hu hvu
    obtain ⟨l₀, hl₀N, h1, h2⟩ : ∃ l₀, l₀ ≤ N ∧ l₀ ≠ v ∧ l₀ ≠ u := by
      by_cases h0 : v ≠ 0 ∧ u ≠ 0
      · exact ⟨0, Nat.zero_le N, Ne.symm h0.1, Ne.symm h0.2⟩
      by_cases h1 : v ≠ 1 ∧ u ≠ 1
      · exact ⟨1, by omega, Ne.symm h1.1, Ne.symm h1.2⟩
      exact ⟨2, by omega, by omega, by omega⟩
    refine (Mo_pos hμ (fun l _ => ?_) hl₀N ?_).ne'
    · simp only [Pi.mul_apply, Pi.one_apply, p1_apply]; nlinarith [sq_nonneg ((t l - t v) * (t l - t u))]
    · simp only [Pi.mul_apply, p1_apply, one_mul]
      have e1 := sub_ne_zero.2 (incr_ne ht hl₀N (hmemN v hv) h1)
      have e2 := sub_ne_zero.2 (incr_ne ht hl₀N (hmemN u hu) h2)
      exact mul_ne_zero (mul_ne_zero e1 e2) (mul_ne_zero e1 e2)
  · intro v u x hv hu hx h1 h2 h3
    obtain ⟨w, hw, hwv, hwu, hwx⟩ : ∃ w, w ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) ∧ w ≠ v ∧ w ≠ u ∧ w ≠ x := by
      have m0 : (0 : ℕ) ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) := by simp
      have m1 : i ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) := by simp
      have m2 : i + 1 ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) := by simp
      have m3 : j ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) := by simp
      have m4 : j + 1 ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) := by simp
      clear hv hu hx
      by_cases e0 : 0 ≠ v ∧ 0 ≠ u ∧ 0 ≠ x
      · exact ⟨0, m0, e0⟩
      by_cases e1 : i ≠ v ∧ i ≠ u ∧ i ≠ x
      · exact ⟨i, m1, e1⟩
      by_cases e2 : i + 1 ≠ v ∧ i + 1 ≠ u ∧ i + 1 ≠ x
      · exact ⟨i + 1, m2, e2⟩
      by_cases e3 : j ≠ v ∧ j ≠ u ∧ j ≠ x
      · exact ⟨j, m3, e3⟩
      exact ⟨j + 1, m4, by omega, by omega, by omega⟩
    exact cfN_ne ⟨w, hmemN w hw, hB v u x w hv hu hx hw h1 h2 (Ne.symm hwv) h3 (Ne.symm hwu) (Ne.symm hwx)⟩

/-- **The BCFW sum equals the closed form and is positive, for every `N ≥ 4`**, at a point with increasing nodes and positive
weights off the brackets of the BCFW simplices' faces. -/
theorem bcfw_pos (hN : 4 ≤ N) (ht : Increasing t N) (hμ : ∀ l, l ≤ N → 0 < μ l)
    (hB : ∀ i j, 1 ≤ i → i + 2 ≤ j → j + 1 ≤ N → ∀ v u x y, v ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) →
      u ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) → x ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) →
      y ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y → x ≠ y →
      Mo N t μ (1 * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t y)) ≠ 0) :
    bcfw N t μ N = innerSum N t μ (cfN N t μ) N - wrapSum N t μ (cfN N t μ) N ∧ 0 < bcfw N t μ N := by
  have h := bcfw_eq N (by omega) fun i j hi hij hj => stokesGood_bcfw ht hμ hi hij hj (hB i j hi hij hj)
  exact ⟨h, by rw [h]; exact facetSum_pos hN ht hμ⟩

end Closed

/-! ## On the moment curve: `canonical4` is the BCFW sum of the `Ω₄` -/

section Moment

open BlockCanonicalFour (Increasing br5 mz4 momentVec4 simplex4 canonical4)

/-- A bracket at the moment point is `V₄` times the moment of the quartic. -/
theorem br5_eq_Mo (t w : ℕ → ℝ) (N : ℕ) (a b c d : ℝ) :
    br5 (momentVec4 t w N) (mz4 a) (mz4 b) (mz4 c) (mz4 d) =
      BlockCanonicalFour.V4 a b c d * Mo N t w (1 * p1 a * p1 b * p1 c * p1 d) := by
  rw [BlockCanonicalFour.br5_moment]
  congr 1
  unfold Mo
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.mul_apply, Pi.one_apply, p1_apply]
  ring

/-- `V₅⁴ = V₅ · ∏` (the five face Vandermondes): every pair of nodes lies in three faces. -/
theorem V5_pow_four (a b c d e : ℝ) : BlockCanonicalFour.V5 a b c d e ^ 4 = V5 a b c d e *
    (BlockCanonicalFour.V4 a b c d * BlockCanonicalFour.V4 b c d e * BlockCanonicalFour.V4 c d e a *
      BlockCanonicalFour.V4 d e a b * BlockCanonicalFour.V4 e a b c) := by
  have h1 : BlockCanonicalFour.V5 a b c d e =
      (b - a) * (c - a) * (d - a) * (e - a) * (c - b) * (d - b) * (e - b) * (d - c) * (e - c) * (e - d) := by
    unfold BlockCanonicalFour.V5 BlockCanonicalFour.V4; ring
  have h2 : V5 a b c d e =
      (b - a) * (c - a) * (d - a) * (e - a) * (c - b) * (d - b) * (e - b) * (d - c) * (e - c) * (e - d) := by
    unfold V5 V4 V3; ring
  have h3 : BlockCanonicalFour.V4 a b c d = (b - a) * (c - a) * (d - a) * (c - b) * (d - b) * (d - c) := rfl
  have h4 : BlockCanonicalFour.V4 b c d e = (c - b) * (d - b) * (e - b) * (d - c) * (e - c) * (e - d) := rfl
  have h5 : BlockCanonicalFour.V4 c d e a = -((d - c) * (e - c) * (c - a) * (e - d) * (d - a) * (e - a)) := by
    unfold BlockCanonicalFour.V4; ring
  have h6 : BlockCanonicalFour.V4 d e a b = (e - d) * (d - a) * (d - b) * (e - a) * (e - b) * (b - a) := by
    unfold BlockCanonicalFour.V4; ring
  have h7 : BlockCanonicalFour.V4 e a b c = -((e - a) * (e - b) * (e - c) * (b - a) * (c - a) * (c - b)) := by
    unfold BlockCanonicalFour.V4; ring
  rw [h1, h2, h3, h4, h5, h6, h7]
  generalize b - a = x₁
  generalize c - a = x₂
  generalize d - a = x₃
  generalize e - a = x₄
  generalize c - b = x₅
  generalize d - b = x₆
  generalize e - b = x₇
  generalize d - c = x₈
  generalize e - c = x₉
  generalize e - d = x₁₀
  ring

theorem V4_ne {x y z w : ℝ} (h1 : x ≠ y) (h2 : x ≠ z) (h3 : x ≠ w) (h4 : y ≠ z) (h5 : y ≠ w) (h6 : z ≠ w) :
    BlockCanonicalFour.V4 x y z w ≠ 0 := by
  unfold BlockCanonicalFour.V4
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 h1.symm)
    (sub_ne_zero.2 h2.symm)) (sub_ne_zero.2 h3.symm)) (sub_ne_zero.2 h4.symm)) (sub_ne_zero.2 h5.symm))
    (sub_ne_zero.2 h6.symm)

/-- **On the moment curve the simplex form is `Ω₄`**: `⟨abcde⟩⁴/∏⟨Y …⟩ = V₅/∏_k M(π_{σ∖k})`, for distinct nodes. -/
theorem simplex4_eq_Om4 (t w : ℕ → ℝ) (N : ℕ) {a b c d e : ℝ} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    simplex4 (momentVec4 t w N) (mz4 a) (mz4 b) (mz4 c) (mz4 d) (mz4 e) = Om4 N t w 1 a b c d e := by
  unfold simplex4 Om4
  rw [BlockCanonicalFour.br5_mz4, br5_eq_Mo, br5_eq_Mo, br5_eq_Mo, br5_eq_Mo, br5_eq_Mo, V5_pow_four]
  have e1 : Mo N t w (1 * p1 c * p1 d * p1 e * p1 a) = Mo N t w (1 * p1 a * p1 c * p1 d * p1 e) :=
    Mo_congr fun x => by simp only [Pi.mul_apply, Pi.one_apply, p1_apply]; ring
  have e2 : Mo N t w (1 * p1 d * p1 e * p1 a * p1 b) = Mo N t w (1 * p1 a * p1 b * p1 d * p1 e) :=
    Mo_congr fun x => by simp only [Pi.mul_apply, Pi.one_apply, p1_apply]; ring
  have e3 : Mo N t w (1 * p1 e * p1 a * p1 b * p1 c) = Mo N t w (1 * p1 a * p1 b * p1 c * p1 e) :=
    Mo_congr fun x => by simp only [Pi.mul_apply, Pi.one_apply, p1_apply]; ring
  rw [e1, e2, e3]
  have hP : BlockCanonicalFour.V4 a b c d * BlockCanonicalFour.V4 b c d e * BlockCanonicalFour.V4 c d e a *
      BlockCanonicalFour.V4 d e a b * BlockCanonicalFour.V4 e a b c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (V4_ne hab hac had hbc hbd hcd)
      (V4_ne hbc hbd hbe hcd hce hde)) (V4_ne hcd hce hac.symm hde had.symm hae.symm))
      (V4_ne hde had.symm hbd.symm hae.symm hbe.symm hab)) (V4_ne hae.symm hbe.symm hce.symm hab hac hbc)
  have key : ∀ (V P M₁ M₂ M₃ M₄ M₅ v₁ v₂ v₃ v₄ v₅ : ℝ), P = v₁ * v₂ * v₃ * v₄ * v₅ → P ≠ 0 →
      V * P / (v₁ * M₅ * (v₂ * M₁) * (v₃ * M₂) * (v₄ * M₃) * (v₅ * M₄)) = V / (M₁ * M₂ * M₃ * M₄ * M₅) := by
    intro V P M₁ M₂ M₃ M₄ M₅ v₁ v₂ v₃ v₄ v₅ hPdef hP0
    rw [show V * P / (v₁ * M₅ * (v₂ * M₁) * (v₃ * M₂) * (v₄ * M₃) * (v₅ * M₄)) =
      P * V / (P * (M₁ * M₂ * M₃ * M₄ * M₅)) by rw [hPdef]; ring]
    exact mul_div_mul_left _ _ hP0
  exact key _ _ _ _ _ _ _ _ _ _ _ _ rfl hP

/-- **The `m = 4` canonical form at the moment point is the BCFW sum of the `Ω₄`.** -/
theorem canonical4_eq_bcfw {t w : ℕ → ℝ} {N : ℕ} (ht : Increasing t N) :
    canonical4 (momentVec4 t w N) (fun l => mz4 (t l)) N = bcfw N t w N := by
  unfold canonical4 bcfw
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Ico] at hi hj
  exact simplex4_eq_Om4 t w N (incr_ne ht (by omega) (by omega) (by omega))
    (incr_ne ht (by omega) (by omega) (by omega)) (incr_ne ht (by omega) (by omega) (by omega))
    (incr_ne ht (by omega) (by omega) (by omega)) (incr_ne ht (by omega) (by omega) (by omega))
    (incr_ne ht (by omega) (by omega) (by omega)) (incr_ne ht (by omega) (by omega) (by omega))
    (incr_ne ht (by omega) (by omega) (by omega)) (incr_ne ht (by omega) (by omega) (by omega))
    (incr_ne ht (by omega) (by omega) (by omega))

/-- **Positivity of the `m = 4` canonical form for every `N ≥ 4`**: at the moment point of positive weights on increasing nodes,
off the brackets of the BCFW simplices' faces, `canonical4` equals the closed form `Σ_inner B₄ − Σ_wrap B₄` and is `> 0`. -/
theorem canonical4_pos {t w : ℕ → ℝ} {N : ℕ} (hN : 4 ≤ N) (ht : Increasing t N) (hw : ∀ l, l ≤ N → 0 < w l)
    (hB : ∀ i j, 1 ≤ i → i + 2 ≤ j → j + 1 ≤ N → ∀ v u x y, v ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) →
      u ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) → x ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) →
      y ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y → x ≠ y →
      br5 (momentVec4 t w N) (mz4 (t v)) (mz4 (t u)) (mz4 (t x)) (mz4 (t y)) ≠ 0) :
    canonical4 (momentVec4 t w N) (fun l => mz4 (t l)) N = innerSum N t w (cfN N t w) N - wrapSum N t w (cfN N t w) N ∧
      0 < canonical4 (momentVec4 t w N) (fun l => mz4 (t l)) N := by
  rw [canonical4_eq_bcfw ht]
  refine bcfw_pos hN ht hw fun i j hi hij hj v u x y hv hu hx hy h1 h2 h3 h4 h5 h6 hM =>
    hB i j hi hij hj v u x y hv hu hx hy h1 h2 h3 h4 h5 h6 ?_
  rw [br5_eq_Mo, hM, mul_zero]

end Moment

/-! ## On the blocks -/

section Blocks

open BlockCanonicalFour (Increasing br5 mz4 momentVec4 canonical4)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

/-- **The `m = 4` canonical form of a block's zeros is positive at a window's moment point, for every number `N + 1 ≥ 5` of
zeros**, and equals the closed form over the boundary facets of the cyclic polytope. For indices `y₀, …, y_N` of OpenAI's Artin
operator with increasing ordinates, a window with `ĝ > 0` at them, off the brackets of the BCFW faces. -/
theorem block_canonical4_pos (M : ∀ ψ : Spectral.Character L, Spectral.Model ψ) (g : ℝ → ℝ) (y : ℕ → artinIdx M)
    {N : ℕ} (hN : 4 ≤ N) (hy : Increasing (fun l => artinOrd M (y l)) N)
    (hg : ∀ l, l ≤ N → 0 < (zeroTransform g (Spectral.critical (artinOrd M (y l)))).re)
    (hB : ∀ i j, 1 ≤ i → i + 2 ≤ j → j + 1 ≤ N → ∀ v u x z, v ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) →
      u ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) → x ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) →
      z ∈ ({0, i, i + 1, j, j + 1} : Finset ℕ) → v ≠ u → v ≠ x → v ≠ z → u ≠ x → u ≠ z → x ≠ z →
      br5 (momentVec4 (fun l => artinOrd M (y l)) (fun l => blockWeight M g (y l)) N) (mz4 (artinOrd M (y v)))
        (mz4 (artinOrd M (y u))) (mz4 (artinOrd M (y x))) (mz4 (artinOrd M (y z))) ≠ 0) :
    canonical4 (momentVec4 (fun l => artinOrd M (y l)) (fun l => blockWeight M g (y l)) N)
        (fun l => mz4 (artinOrd M (y l))) N =
      innerSum N (fun l => artinOrd M (y l)) (fun l => blockWeight M g (y l))
          (cfN N (fun l => artinOrd M (y l)) (fun l => blockWeight M g (y l))) N -
        wrapSum N (fun l => artinOrd M (y l)) (fun l => blockWeight M g (y l))
          (cfN N (fun l => artinOrd M (y l)) (fun l => blockWeight M g (y l))) N ∧
    0 < canonical4 (momentVec4 (fun l => artinOrd M (y l)) (fun l => blockWeight M g (y l)) N)
      (fun l => mz4 (artinOrd M (y l))) N :=
  canonical4_pos hN hy (fun l hl => BlockCanonicalFour.blockWeight_pos M g (y l) (hg l hl)) hB

end Blocks

end RH.SyntheticRR.PositiveFour
