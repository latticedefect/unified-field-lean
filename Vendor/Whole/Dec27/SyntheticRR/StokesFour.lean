import Mathlib

/-!
# The `m = 4` simplex form as a signed sum over its faces, by Lagrange interpolation (2026-12-27)

Tom, 2026-12-27: "Prove it for every n", "Find the dual triangulation in closed form and prove positivity for all n in Lean".

On the moment curve a point `Y = Σ_l μ_l Z_l` acts on polynomials by `M(f) = Σ_l μ_l f(t_l)`, and every bracket is a Vandermonde
times `M` of a product of linear factors: the canonical function of a `4`-simplex is `V₅/∏_k M(π_{σ∖k})` (`Om4`), with `π_S = ∏_{s∈S}
(x − s)`. Interpolating a reference polynomial `r` of degree `≤ m` at the nodes of an `m`-simplex gives

  `Ω_m(q; σ) · M(q r) = Σ_k (−1)^k r(s_k) Ω_{m−1}(q (x − s_k); σ ∖ s_k)`   (`level4` … `level1`),

with `q` the product of the factors already taken out (the projected point). With the references `1`, `x − v`, `(x − v)(x − u)` and
`x − c`, the four levels compose to **the Stokes form of the simplex** (`stokes4`): `Ω₄(σ) = Σ_z (−1)^{pos z} B₄(σ ∖ z)`, a signed sum
over the five faces of one function `B₄` of a face (`B4`, defined level by level from `B3`, `B2`, `B1`, `B0`). Summed over a
triangulation, interior faces cancel (`BCFWFour.lean`); on the moment curve every term of `B₄` at a facet is positive
(`PositiveFour.lean`).
-/

namespace RH.SyntheticRR.StokesFour

section Defs

variable (K : ℕ) (t : ℕ → ℝ) (μ : ℕ → ℝ)

/-- The point `Y` acting on functions: `M(f) = Σ_{l ≤ K} μ_l f(t_l)`. -/
def Mo (f : ℝ → ℝ) : ℝ := ∑ l ∈ Finset.range (K + 1), μ l * f (t l)

/-- The linear factor `x − s`. -/
def p1 (s : ℝ) : ℝ → ℝ := fun x => x - s

def V3 (a b c : ℝ) : ℝ := (b - a) * (c - a) * (c - b)
def V4 (a b c d : ℝ) : ℝ := V3 a b c * (d - a) * (d - b) * (d - c)
def V5 (a b c d e : ℝ) : ℝ := V4 a b c d * (e - a) * (e - b) * (e - c) * (e - d)

/-- `Ω₀`. -/
noncomputable def Om0 (q : ℝ → ℝ) : ℝ := 1 / Mo K t μ q
/-- `Ω₁` of the segment `a b` at the point `q · Y`. -/
noncomputable def Om1 (q : ℝ → ℝ) (a b : ℝ) : ℝ :=
  -(b - a) / (Mo K t μ (q * p1 b) * Mo K t μ (q * p1 a))
/-- `Ω₂` of the triangle `a b c`. -/
noncomputable def Om2 (q : ℝ → ℝ) (a b c : ℝ) : ℝ :=
  -V3 a b c / (Mo K t μ (q * p1 b * p1 c) * Mo K t μ (q * p1 a * p1 c) * Mo K t μ (q * p1 a * p1 b))
/-- `Ω₃` of the tetrahedron `a b c d`. -/
noncomputable def Om3 (q : ℝ → ℝ) (a b c d : ℝ) : ℝ :=
  V4 a b c d / (Mo K t μ (q * p1 b * p1 c * p1 d) * Mo K t μ (q * p1 a * p1 c * p1 d) *
    Mo K t μ (q * p1 a * p1 b * p1 d) * Mo K t μ (q * p1 a * p1 b * p1 c))
/-- `Ω₄` of the `4`-simplex `a b c d e`. -/
noncomputable def Om4 (q : ℝ → ℝ) (a b c d e : ℝ) : ℝ :=
  V5 a b c d e / (Mo K t μ (q * p1 b * p1 c * p1 d * p1 e) * Mo K t μ (q * p1 a * p1 c * p1 d * p1 e) *
    Mo K t μ (q * p1 a * p1 b * p1 d * p1 e) * Mo K t μ (q * p1 a * p1 b * p1 c * p1 e) *
    Mo K t μ (q * p1 a * p1 b * p1 c * p1 d))

/-! The face functions, by levels. The nodes are indices; `cf v u x` is the root of the level-one reference. -/

noncomputable def B0 (q : ℝ → ℝ) : ℝ := 1 / Mo K t μ q

noncomputable def B1 (q : ℝ → ℝ) (y c : ℕ) : ℝ :=
  -(t y - t c) / Mo K t μ (q * p1 (t c)) * B0 K t μ (q * p1 (t y))

noncomputable def B2 (q : ℝ → ℝ) (x₁ x₂ v u : ℕ) (cf : ℕ → ℕ → ℕ → ℕ) : ℝ :=
  -1 / Mo K t μ (q * (p1 (t v) * p1 (t u))) *
    ((t x₁ - t v) * (t x₁ - t u) * B1 K t μ (q * p1 (t x₁)) x₂ (cf v u x₁) -
      (t x₂ - t v) * (t x₂ - t u) * B1 K t μ (q * p1 (t x₂)) x₁ (cf v u x₂))

noncomputable def B3 (q : ℝ → ℝ) (u₁ u₂ u₃ v : ℕ) (cf : ℕ → ℕ → ℕ → ℕ) : ℝ :=
  -1 / Mo K t μ (q * p1 (t v)) *
    ((t u₁ - t v) * B2 K t μ (q * p1 (t u₁)) u₂ u₃ v u₁ cf - (t u₂ - t v) * B2 K t μ (q * p1 (t u₂)) u₁ u₃ v u₂ cf +
      (t u₃ - t v) * B2 K t μ (q * p1 (t u₃)) u₁ u₂ v u₃ cf)

/-- **The face function `B₄`** of a `3`-face `a b c d` (top level, reference `1`). -/
noncomputable def B4 (q : ℝ → ℝ) (a b c d : ℕ) (cf : ℕ → ℕ → ℕ → ℕ) : ℝ :=
  -1 / Mo K t μ q *
    (B3 K t μ (q * p1 (t a)) b c d a cf - B3 K t μ (q * p1 (t b)) a c d b cf + B3 K t μ (q * p1 (t c)) a b d c cf -
      B3 K t μ (q * p1 (t d)) a b c d cf)

end Defs

/-! ## Linearity -/

section Lin

variable {K : ℕ} {t : ℕ → ℝ} {μ : ℕ → ℝ}

theorem Mo_congr {f g : ℝ → ℝ} (h : ∀ x, f x = g x) : Mo K t μ f = Mo K t μ g := by
  unfold Mo; exact Finset.sum_congr rfl fun l _ => by rw [h]

theorem Mo_add (f g : ℝ → ℝ) : Mo K t μ (fun x => f x + g x) = Mo K t μ f + Mo K t μ g := by
  unfold Mo; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by ring

theorem Mo_sub (f g : ℝ → ℝ) : Mo K t μ (fun x => f x - g x) = Mo K t μ f - Mo K t μ g := by
  unfold Mo; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring

theorem Mo_smul (c : ℝ) (f : ℝ → ℝ) : Mo K t μ (fun x => c * f x) = c * Mo K t μ f := by
  unfold Mo; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring

/-- **A pointwise linear relation passes through `M`.** -/
theorem Mo_comb {n : ℕ} (c : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (h : ∀ x, ∑ i, c i * f i x = 0) :
    ∑ i, c i * Mo K t μ (f i) = 0 := by
  unfold Mo
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  have h' := h (t l)
  calc ∑ i, c i * (μ l * f i (t l)) = μ l * ∑ i, c i * f i (t l) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [h', mul_zero]

end Lin

/-! ## The levels: Lagrange interpolation of the reference at the simplex's nodes -/

section Levels

variable {K : ℕ} {t : ℕ → ℝ} {μ : ℕ → ℝ}

/-- **Level 1** (reference `x − c`): `Ω₁(q; a b) · M(q (x − c)) = (a − c) Ω₀(q (x − a)) − (b − c) Ω₀(q (x − b))`. -/
theorem level1 (q : ℝ → ℝ) (a b c : ℝ) (ha : Mo K t μ (q * p1 a) ≠ 0) (hb : Mo K t μ (q * p1 b) ≠ 0) :
    Om1 K t μ q a b * Mo K t μ (q * p1 c) = (a - c) * Om0 K t μ (q * p1 a) - (b - c) * Om0 K t μ (q * p1 b) := by
  have key := Mo_comb (K := K) (t := t) (μ := μ) ![b - a, -(b - c), a - c] ![q * p1 c, q * p1 a, q * p1 b]
    (fun x => by simp [Fin.sum_univ_succ, p1]; ring)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero] at key
  unfold Om1 Om0
  generalize Mo K t μ (q * p1 a) = A at ha key ⊢
  generalize Mo K t μ (q * p1 b) = B at hb key ⊢
  generalize Mo K t μ (q * p1 c) = C at key ⊢
  field_simp
  linear_combination -key

/-- **Level 2** (reference `(x − v)(x − u)`). -/
theorem level2 (q : ℝ → ℝ) (a b c v u : ℝ) (ha : Mo K t μ (q * p1 b * p1 c) ≠ 0)
    (hb : Mo K t μ (q * p1 a * p1 c) ≠ 0) (hc : Mo K t μ (q * p1 a * p1 b) ≠ 0) :
    Om2 K t μ q a b c * Mo K t μ (q * (p1 v * p1 u)) =
      (a - v) * (a - u) * Om1 K t μ (q * p1 a) b c - (b - v) * (b - u) * Om1 K t μ (q * p1 b) a c +
        (c - v) * (c - u) * Om1 K t μ (q * p1 c) a b := by
  have key := Mo_comb (K := K) (t := t) (μ := μ)
    ![V3 a b c, -((c - b) * ((a - v) * (a - u))), (c - a) * ((b - v) * (b - u)), -((b - a) * ((c - v) * (c - u)))]
    ![q * (p1 v * p1 u), q * p1 b * p1 c, q * p1 a * p1 c, q * p1 a * p1 b]
    (fun x => by simp [Fin.sum_univ_succ, p1, V3]; ring)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero] at key
  unfold Om2 Om1
  simp only [mul_right_comm _ (p1 b) (p1 a), mul_right_comm _ (p1 c) (p1 a), mul_right_comm _ (p1 c) (p1 b)]
  generalize Mo K t μ (q * (p1 v * p1 u)) = R at key ⊢
  generalize Mo K t μ (q * p1 b * p1 c) = A at ha key ⊢
  generalize Mo K t μ (q * p1 a * p1 c) = B at hb key ⊢
  generalize Mo K t μ (q * p1 a * p1 b) = C at hc key ⊢
  unfold V3 at key ⊢
  field_simp
  linear_combination -key

/-- **Level 3** (reference `x − v`). -/
theorem level3 (q : ℝ → ℝ) (a b c d v : ℝ) (ha : Mo K t μ (q * p1 b * p1 c * p1 d) ≠ 0)
    (hb : Mo K t μ (q * p1 a * p1 c * p1 d) ≠ 0) (hc : Mo K t μ (q * p1 a * p1 b * p1 d) ≠ 0)
    (hd : Mo K t μ (q * p1 a * p1 b * p1 c) ≠ 0) :
    Om3 K t μ q a b c d * Mo K t μ (q * p1 v) =
      (a - v) * Om2 K t μ (q * p1 a) b c d - (b - v) * Om2 K t μ (q * p1 b) a c d +
        (c - v) * Om2 K t μ (q * p1 c) a b d - (d - v) * Om2 K t μ (q * p1 d) a b c := by
  have key := Mo_comb (K := K) (t := t) (μ := μ)
    ![V4 a b c d, V3 b c d * (a - v), -(V3 a c d * (b - v)), V3 a b d * (c - v), -(V3 a b c * (d - v))]
    ![q * p1 v, q * p1 b * p1 c * p1 d, q * p1 a * p1 c * p1 d, q * p1 a * p1 b * p1 d, q * p1 a * p1 b * p1 c]
    (fun x => by simp [Fin.sum_univ_succ, p1, V3, V4]; ring)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero] at key
  unfold Om3 Om2
  simp only [mul_right_comm _ (p1 b) (p1 a), mul_right_comm _ (p1 c) (p1 a), mul_right_comm _ (p1 c) (p1 b),
    mul_right_comm _ (p1 d) (p1 a), mul_right_comm _ (p1 d) (p1 b), mul_right_comm _ (p1 d) (p1 c)]
  generalize Mo K t μ (q * p1 v) = R at key ⊢
  generalize Mo K t μ (q * p1 b * p1 c * p1 d) = A at ha key ⊢
  generalize Mo K t μ (q * p1 a * p1 c * p1 d) = B at hb key ⊢
  generalize Mo K t μ (q * p1 a * p1 b * p1 d) = C at hc key ⊢
  generalize Mo K t μ (q * p1 a * p1 b * p1 c) = D at hd key ⊢
  unfold V4 V3 at key ⊢
  field_simp
  linear_combination key

/-- **Level 4** (reference `1`). -/
theorem level4 (q : ℝ → ℝ) (a b c d e : ℝ) (ha : Mo K t μ (q * p1 b * p1 c * p1 d * p1 e) ≠ 0)
    (hb : Mo K t μ (q * p1 a * p1 c * p1 d * p1 e) ≠ 0) (hc : Mo K t μ (q * p1 a * p1 b * p1 d * p1 e) ≠ 0)
    (hd : Mo K t μ (q * p1 a * p1 b * p1 c * p1 e) ≠ 0) (he : Mo K t μ (q * p1 a * p1 b * p1 c * p1 d) ≠ 0) :
    Om4 K t μ q a b c d e * Mo K t μ q =
      Om3 K t μ (q * p1 a) b c d e - Om3 K t μ (q * p1 b) a c d e + Om3 K t μ (q * p1 c) a b d e -
        Om3 K t μ (q * p1 d) a b c e + Om3 K t μ (q * p1 e) a b c d := by
  have key := Mo_comb (K := K) (t := t) (μ := μ)
    ![V5 a b c d e, -V4 b c d e, V4 a c d e, -V4 a b d e, V4 a b c e, -V4 a b c d]
    ![q, q * p1 b * p1 c * p1 d * p1 e, q * p1 a * p1 c * p1 d * p1 e, q * p1 a * p1 b * p1 d * p1 e,
      q * p1 a * p1 b * p1 c * p1 e, q * p1 a * p1 b * p1 c * p1 d]
    (fun x => by simp [Fin.sum_univ_succ, p1, V3, V4, V5]; ring)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero] at key
  unfold Om4 Om3
  simp only [mul_right_comm _ (p1 b) (p1 a), mul_right_comm _ (p1 c) (p1 a), mul_right_comm _ (p1 c) (p1 b),
    mul_right_comm _ (p1 d) (p1 a), mul_right_comm _ (p1 d) (p1 b), mul_right_comm _ (p1 d) (p1 c),
    mul_right_comm _ (p1 e) (p1 a), mul_right_comm _ (p1 e) (p1 b), mul_right_comm _ (p1 e) (p1 c),
    mul_right_comm _ (p1 e) (p1 d)]
  generalize Mo K t μ q = R at key ⊢
  generalize Mo K t μ (q * p1 b * p1 c * p1 d * p1 e) = A at ha key ⊢
  generalize Mo K t μ (q * p1 a * p1 c * p1 d * p1 e) = B at hb key ⊢
  generalize Mo K t μ (q * p1 a * p1 b * p1 d * p1 e) = C at hc key ⊢
  generalize Mo K t μ (q * p1 a * p1 b * p1 c * p1 e) = D at hd key ⊢
  generalize Mo K t μ (q * p1 a * p1 b * p1 c * p1 d) = E at he key ⊢
  unfold V5 V4 V3 at key ⊢
  field_simp
  linear_combination key

end Levels

/-! ## The Stokes form, level by level -/

section Stokes

variable {K : ℕ} {t : ℕ → ℝ} {μ : ℕ → ℝ}

theorem stokes1 (q : ℝ → ℝ) (a b c : ℕ) (ha : Mo K t μ (q * p1 (t a)) ≠ 0) (hb : Mo K t μ (q * p1 (t b)) ≠ 0)
    (hc : Mo K t μ (q * p1 (t c)) ≠ 0) : Om1 K t μ q (t a) (t b) = B1 K t μ q b c - B1 K t μ q a c := by
  have L := level1 q (t a) (t b) (t c) ha hb
  apply mul_right_cancel₀ hc
  rw [L]
  unfold Om0 B1 B0
  field_simp
  ring

theorem stokes2 (q : ℝ → ℝ) (τ : Finset ℕ) (a b c v u : ℕ) (cf : ℕ → ℕ → ℕ → ℕ)
    (ha : a ∈ τ) (hb : b ∈ τ) (hc : c ∈ τ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h2 : ∀ x y, x ∈ τ → y ∈ τ → x ≠ y → Mo K t μ (q * p1 (t x) * p1 (t y)) ≠ 0)
    (hr : Mo K t μ (q * (p1 (t v) * p1 (t u))) ≠ 0)
    (hcf : ∀ x, x ∈ τ → Mo K t μ (q * p1 (t x) * p1 (t (cf v u x))) ≠ 0) :
    Om2 K t μ q (t a) (t b) (t c) = B2 K t μ q b c v u cf - B2 K t μ q a c v u cf + B2 K t μ q a b v u cf := by
  have L := level2 q (t a) (t b) (t c) (t v) (t u) (h2 b c hb hc hbc) (h2 a c ha hc hac) (h2 a b ha hb hab)
  rw [stokes1 (q * p1 (t a)) b c (cf v u a) (h2 a b ha hb hab) (h2 a c ha hc hac) (hcf a ha),
    stokes1 (q * p1 (t b)) a c (cf v u b) (h2 b a hb ha hab.symm) (h2 b c hb hc hbc) (hcf b hb),
    stokes1 (q * p1 (t c)) a b (cf v u c) (h2 c a hc ha hac.symm) (h2 c b hc hb hbc.symm) (hcf c hc)] at L
  apply mul_right_cancel₀ hr
  rw [L]
  unfold B2
  generalize Mo K t μ (q * (p1 (t v) * p1 (t u))) = R at hr ⊢
  field_simp
  ring

theorem stokes3 (q : ℝ → ℝ) (τ : Finset ℕ) (a b c d v : ℕ) (cf : ℕ → ℕ → ℕ → ℕ)
    (ha : a ∈ τ) (hb : b ∈ τ) (hc : c ∈ τ) (hd : d ∈ τ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h3 : ∀ x y z, x ∈ τ → y ∈ τ → z ∈ τ → x ≠ y → x ≠ z → y ≠ z →
      Mo K t μ (q * p1 (t x) * p1 (t y) * p1 (t z)) ≠ 0)
    (hv : Mo K t μ (q * p1 (t v)) ≠ 0)
    (hsq : ∀ u, u ∈ τ → Mo K t μ (q * p1 (t u) * (p1 (t v) * p1 (t u))) ≠ 0)
    (hcf : ∀ u x, u ∈ τ → x ∈ τ → u ≠ x → Mo K t μ (q * p1 (t u) * p1 (t x) * p1 (t (cf v u x))) ≠ 0) :
    Om3 K t μ q (t a) (t b) (t c) (t d) =
      B3 K t μ q b c d v cf - B3 K t μ q a c d v cf + B3 K t μ q a b d v cf - B3 K t μ q a b c v cf := by
  have L := level3 q (t a) (t b) (t c) (t d) (t v) (h3 b c d hb hc hd hbc hbd hcd) (h3 a c d ha hc hd hac had hcd)
    (h3 a b d ha hb hd hab had hbd) (h3 a b c ha hb hc hab hac hbc)
  have key : ∀ x, x ∈ τ → ∀ y z w, y ≠ x → z ≠ x → w ≠ x → y ∈ τ → z ∈ τ → w ∈ τ → y ≠ z → y ≠ w → z ≠ w →
      Om2 K t μ (q * p1 (t x)) (t y) (t z) (t w) = B2 K t μ (q * p1 (t x)) z w v x cf -
        B2 K t μ (q * p1 (t x)) y w v x cf + B2 K t μ (q * p1 (t x)) y z v x cf := by
    intro x hx y z w hyx hzx hwx hy hz hw hyz hyw hzw
    refine stokes2 (q * p1 (t x)) (τ.erase x) y z w v x cf (Finset.mem_erase.2 ⟨hyx, hy⟩)
      (Finset.mem_erase.2 ⟨hzx, hz⟩) (Finset.mem_erase.2 ⟨hwx, hw⟩) hyz hyw hzw ?_ (hsq x hx) ?_
    · intro y' z' hy' hz' hne
      rw [Finset.mem_erase] at hy' hz'
      exact h3 x y' z' hx hy'.2 hz'.2 (Ne.symm hy'.1) (Ne.symm hz'.1) hne
    · intro y' hy'
      rw [Finset.mem_erase] at hy'
      exact hcf x y' hx hy'.2 (Ne.symm hy'.1)
  rw [key a ha b c d hab.symm hac.symm had.symm hb hc hd hbc hbd hcd,
    key b hb a c d hab hbc.symm hbd.symm ha hc hd hac had hcd,
    key c hc a b d hac hbc hcd.symm ha hb hd hab had hbd,
    key d hd a b c had hbd hcd ha hb hc hab hac hbc] at L
  apply mul_right_cancel₀ hv
  rw [L]
  unfold B3
  generalize Mo K t μ (q * p1 (t v)) = R at hv ⊢
  field_simp
  ring

/-- **The Stokes form of a `4`-simplex**: `Ω₄(a b c d e) = Σ_z (−1)^{pos z} B₄(σ ∖ z)`. -/
theorem stokes4 (q : ℝ → ℝ) (τ : Finset ℕ) (a b c d e : ℕ) (cf : ℕ → ℕ → ℕ → ℕ)
    (ha : a ∈ τ) (hb : b ∈ τ) (hc : c ∈ τ) (hd : d ∈ τ) (he : e ∈ τ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (h4 : ∀ v u x y, v ∈ τ → u ∈ τ → x ∈ τ → y ∈ τ → v ≠ u → v ≠ x → v ≠ y → u ≠ x → u ≠ y → x ≠ y →
      Mo K t μ (q * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t y)) ≠ 0)
    (h0 : Mo K t μ q ≠ 0)
    (h1 : ∀ v, v ∈ τ → Mo K t μ (q * p1 (t v) * p1 (t v)) ≠ 0)
    (h2 : ∀ v u, v ∈ τ → u ∈ τ → v ≠ u → Mo K t μ (q * p1 (t v) * p1 (t u) * (p1 (t v) * p1 (t u))) ≠ 0)
    (hcf : ∀ v u x, v ∈ τ → u ∈ τ → x ∈ τ → v ≠ u → v ≠ x → u ≠ x →
      Mo K t μ (q * p1 (t v) * p1 (t u) * p1 (t x) * p1 (t (cf v u x))) ≠ 0) :
    Om4 K t μ q (t a) (t b) (t c) (t d) (t e) =
      B4 K t μ q b c d e cf - B4 K t μ q a c d e cf + B4 K t μ q a b d e cf - B4 K t μ q a b c e cf +
        B4 K t μ q a b c d cf := by
  have L := level4 q (t a) (t b) (t c) (t d) (t e)
    (h4 b c d e hb hc hd he hbc hbd hbe hcd hce hde) (h4 a c d e ha hc hd he hac had hae hcd hce hde)
    (h4 a b d e ha hb hd he hab had hae hbd hbe hde) (h4 a b c e ha hb hc he hab hac hae hbc hbe hce)
    (h4 a b c d ha hb hc hd hab hac had hbc hbd hcd)
  have key : ∀ x, x ∈ τ → ∀ y z w r, y ≠ x → z ≠ x → w ≠ x → r ≠ x → y ∈ τ → z ∈ τ → w ∈ τ → r ∈ τ →
      y ≠ z → y ≠ w → y ≠ r → z ≠ w → z ≠ r → w ≠ r →
      Om3 K t μ (q * p1 (t x)) (t y) (t z) (t w) (t r) = B3 K t μ (q * p1 (t x)) z w r x cf -
        B3 K t μ (q * p1 (t x)) y w r x cf + B3 K t μ (q * p1 (t x)) y z r x cf -
          B3 K t μ (q * p1 (t x)) y z w x cf := by
    intro x hx y z w r hyx hzx hwx hrx hy hz hw hr hyz hyw hyr hzw hzr hwr
    refine stokes3 (q * p1 (t x)) (τ.erase x) y z w r x cf (Finset.mem_erase.2 ⟨hyx, hy⟩)
      (Finset.mem_erase.2 ⟨hzx, hz⟩) (Finset.mem_erase.2 ⟨hwx, hw⟩) (Finset.mem_erase.2 ⟨hrx, hr⟩)
      hyz hyw hyr hzw hzr hwr ?_ (h1 x hx) ?_ ?_
    · intro y' z' w' hy' hz' hw' h₁ h₂ h₃
      rw [Finset.mem_erase] at hy' hz' hw'
      exact h4 x y' z' w' hx hy'.2 hz'.2 hw'.2 (Ne.symm hy'.1) (Ne.symm hz'.1) (Ne.symm hw'.1) h₁ h₂ h₃
    · intro u hu
      rw [Finset.mem_erase] at hu
      exact h2 x u hx hu.2 (Ne.symm hu.1)
    · intro u y' hu hy' hne
      rw [Finset.mem_erase] at hu hy'
      exact hcf x u y' hx hu.2 hy'.2 (Ne.symm hu.1) (Ne.symm hy'.1) hne
  rw [key a ha b c d e hab.symm hac.symm had.symm hae.symm hb hc hd he hbc hbd hbe hcd hce hde,
    key b hb a c d e hab hbc.symm hbd.symm hbe.symm ha hc hd he hac had hae hcd hce hde,
    key c hc a b d e hac hbc hcd.symm hce.symm ha hb hd he hab had hae hbd hbe hde,
    key d hd a b c e had hbd hcd hde.symm ha hb hc he hab hac hae hbc hbe hce,
    key e he a b c d hae hbe hce hde ha hb hc hd hab hac had hbc hbd hcd] at L
  apply mul_right_cancel₀ h0
  rw [L]
  unfold B4
  generalize Mo K t μ q = R at h0 ⊢
  field_simp
  ring

end Stokes

end RH.SyntheticRR.StokesFour
