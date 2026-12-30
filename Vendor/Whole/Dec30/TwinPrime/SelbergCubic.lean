import Mathlib
import Vendor.Whole.Dec30.TwinPrime.Anderson

/-!
# The cubic Selberg sum: `Sel₃ = J · Sel₂ + 4 J̄³`

Tom, 2026-12-30: "Formalize Sel₃".

`𝔽_q`, `q ≡ 1 mod 8`, `χ` quadratic, `C` octic with `C⁴ = χ`, `e = C² = χ̄₄`, `L'(u) = e(u(1 − u))`,
`Sel₃ = Σ_{a, b, c} χ(a(1 − a) b(1 − b) c(1 − c)) e((a − b)(b − c)(a − c))`.

**The chain** (the agent's cross-ratio argument, made explicit over `F`):
* *σ-coordinates.* For a pair `(v, s)` write `σ = (v + s, v s)`; for `v = v₀ + v₁√ν ∈ 𝔽_{q²}`, `σ = (Tr v, N v)`. In both cases
  `L'(v) L'(s) = e(σ₂(1 − σ₁ + σ₂))`, and the fibres have `1 + χ(Δ)` and `1 − χ(Δ)` points, `Δ = σ₁² − 4σ₂` (`sum_pairs`,
  `sum_pairsK`).
* *The branch locus* `D(u; σ) = (u + σ₁ − uσ₂)² − 4(uσ₁ + σ₂ − 2uσ₂)`, symmetric in the three cross-ratios `u, v, s`. In
  `r = 1 − σ₁ + σ₂` it is `r² − 2(1 − u)(1 + σ₂) r + (1 − u)²(1 − σ₂)²`, so scaling `r ↦ (1 − u) r` removes `u`:
  `Σ_σ χ(D(u; σ)) e(σ₂ r) = e(1 − u) · J(e, e)²` (`sum_D`). Hence `Σ_{u, σ} χ(D) L'(u) e(σ₂ r) = J(e, χ) J(e, e)²` and
  `Σ_{u, σ} χ(Δ) L'(u) e(σ₂ r) = J(e, e)³` (`sum_Dsigma`, `sum_Delta`).
* *Sel₃ and Ψ.* `Sel₃ = S⁺` and `Ψ = S⁻`, `S^± = Σ_{u, σ} (1 ± χ(Δ))(1 ± χ(D)) L'(u) e(σ₂ r)`, by the double covers of the
  cross-ratio maps; so `Sel₃ − Ψ = 2 J(e, e)² (J(e, e) + J(e, χ)) = 4 J̄³`.
* *Ψ = J · Sel₂*: Anderson's recursion with the nodes `±√ν` (`SelbergNodes.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Finset

namespace RH.TwinPrime.Selberg

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ## Counting roots of quadratics -/

/-- **The number of roots of a monic quadratic** is `1 + χ(disc)`, `q` odd. -/
theorem card_quad (hF : ringChar F ≠ 2) (b c : F) :
    (((univ.filter fun v : F => v ^ 2 + b * v + c = 0).card : ℕ) : ℤ) =
      quadraticChar F (b ^ 2 - 4 * c) + 1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  rw [← quadraticChar_card_sqrts hF]
  congr 1
  refine card_bij (fun v _ => 2 * v + b) ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    simp only [Set.mem_toFinset, Set.mem_setOf_eq]
    linear_combination 4 * hv
  · intro v _ w _ h
    exact mul_left_cancel₀ h2 (add_right_cancel h)
  · intro y hy
    simp only [Set.mem_toFinset, Set.mem_setOf_eq] at hy
    refine ⟨(y - b) / 2, ?_, by field_simp; ring⟩
    simp only [mem_filter, mem_univ, true_and]
    field_simp
    linear_combination hy

/-- `1 + χ(disc)` roots, as a complex number. -/
theorem card_quad_C (hF : ringChar F ≠ 2) (b c : F) :
    ((univ.filter fun v : F => v ^ 2 + b * v + c = 0).card : ℂ) =
      1 + RH.TwinPrime.Octic.qc F (b ^ 2 - 4 * c) := by
  have := congrArg (fun z : ℤ => (z : ℂ)) (card_quad hF b c)
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_one] at this
  rw [this, RH.TwinPrime.Octic.qc_apply]; ring

/-! ## σ-coordinates -/

/-- **Pairs over `F`**: `Σ_{v, s} G(v + s, v s) = Σ_σ (1 + χ(σ₁² − 4σ₂)) G(σ)`. -/
theorem sum_pairs (hF : ringChar F ≠ 2) (G : F → F → ℂ) :
    ∑ v, ∑ s, G (v + s) (v * s) =
      ∑ σ₁, ∑ σ₂, (1 + RH.TwinPrime.Octic.qc F (σ₁ ^ 2 - 4 * σ₂)) * G σ₁ σ₂ := by
  rw [← Fintype.sum_prod_type' (fun v s => G (v + s) (v * s)),
    ← Fintype.sum_prod_type' (fun σ₁ σ₂ => (1 + RH.TwinPrime.Octic.qc F (σ₁ ^ 2 - 4 * σ₂)) * G σ₁ σ₂)]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := fun p : F × F => (p.1 + p.2, p.1 * p.2)) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun σ _ => ?_
  have hcard : (univ.filter fun p : F × F => (p.1 + p.2, p.1 * p.2) = σ).card =
      (univ.filter fun v : F => v ^ 2 + (-σ.1) * v + σ.2 = 0).card := by
    refine card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and, Prod.ext_iff] at hp ⊢
      obtain ⟨h1, h2⟩ := hp
      rw [← h1, ← h2]; ring
    · intro p hp p' hp' h
      simp only [mem_filter, mem_univ, true_and, Prod.ext_iff] at hp hp'
      refine Prod.ext h ?_
      have := hp.1.trans hp'.1.symm
      rw [h] at this
      exact add_left_cancel this
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv
      refine ⟨(v, σ.1 - v), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
      constructor
      · ring
      · linear_combination -hv
  have hfib : ∑ p ∈ univ.filter (fun p : F × F => (p.1 + p.2, p.1 * p.2) = σ), G (p.1 + p.2) (p.1 * p.2) =
      ∑ p ∈ univ.filter (fun p : F × F => (p.1 + p.2, p.1 * p.2) = σ), G σ.1 σ.2 := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (mem_filter.1 hp).2
    simp only at h1 h2
    rw [h1, h2]
  rw [hfib, sum_const, hcard, nsmul_eq_mul, card_quad_C hF]
  ring_nf

/-- **Conjugate pairs, in coordinates**: `v = v₀ + v₁√ν`, `σ = (2v₀, v₀² − νv₁²)`, fibres of `1 − χ(Δ)` points. -/
theorem sum_pairsK (hF : ringChar F ≠ 2) {ν : F} (hν : ¬ IsSquare ν) (G : F → F → ℂ) :
    ∑ v₀, ∑ v₁, G (2 * v₀) (v₀ ^ 2 - ν * v₁ ^ 2) =
      ∑ σ₁, ∑ σ₂, (1 - RH.TwinPrime.Octic.qc F (σ₁ ^ 2 - 4 * σ₂)) * G σ₁ σ₂ := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hν0 : ν ≠ 0 := fun h => hν (h ▸ ⟨0, by ring⟩)
  have h2ν : 2 * ν ≠ 0 := mul_ne_zero h2 hν0
  have hχν : quadraticChar F ν = -1 := quadraticChar_neg_one_iff_not_isSquare.2 hν
  rw [← Fintype.sum_prod_type' (fun v₀ v₁ => G (2 * v₀) (v₀ ^ 2 - ν * v₁ ^ 2)),
    ← Fintype.sum_prod_type' (fun σ₁ σ₂ => (1 - RH.TwinPrime.Octic.qc F (σ₁ ^ 2 - 4 * σ₂)) * G σ₁ σ₂)]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ)
    (g := fun p : F × F => (2 * p.1, p.1 ^ 2 - ν * p.2 ^ 2)) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun σ _ => ?_
  have hcard : (univ.filter fun p : F × F => (2 * p.1, p.1 ^ 2 - ν * p.2 ^ 2) = σ).card =
      {y : F | y ^ 2 = ν * (σ.1 ^ 2 - 4 * σ.2)}.toFinset.card := by
    refine card_bij (fun p _ => 2 * ν * p.2) ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_univ, true_and, Prod.ext_iff] at hp
      simp only [Set.mem_toFinset, Set.mem_setOf_eq]
      obtain ⟨h1, h2'⟩ := hp
      rw [← h1, ← h2']; ring
    · intro p hp p' hp' h
      simp only [mem_filter, mem_univ, true_and, Prod.ext_iff] at hp hp'
      exact Prod.ext (mul_left_cancel₀ h2 (hp.1.trans hp'.1.symm)) (mul_left_cancel₀ h2ν h)
    · intro y hy
      simp only [Set.mem_toFinset, Set.mem_setOf_eq] at hy
      refine ⟨(σ.1 / 2, y / (2 * ν)), ?_, by field_simp⟩
      simp only [mem_filter, mem_univ, true_and, Prod.ext_iff]
      constructor
      · field_simp
      · field_simp
        linear_combination -hy
  have hfib : ∑ p ∈ univ.filter (fun p : F × F => (2 * p.1, p.1 ^ 2 - ν * p.2 ^ 2) = σ),
      G (2 * p.1) (p.1 ^ 2 - ν * p.2 ^ 2) =
      ∑ p ∈ univ.filter (fun p : F × F => (2 * p.1, p.1 ^ 2 - ν * p.2 ^ 2) = σ), G σ.1 σ.2 := by
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2'⟩ := Prod.ext_iff.1 (mem_filter.1 hp).2
    simp only at h1 h2'
    rw [h1, h2']
  rw [hfib, sum_const, hcard, nsmul_eq_mul]
  have hc := congrArg (fun z : ℤ => (z : ℂ)) (quadraticChar_card_sqrts hF (ν * (σ.1 ^ 2 - 4 * σ.2)))
  simp only [Int.cast_natCast, Int.cast_add, Int.cast_one] at hc
  rw [hc, map_mul, hχν, RH.TwinPrime.Octic.qc_apply]
  push_cast; ring

/-! ## The σ-sums -/

/-- `L''(σ) = e(σ₂(1 − σ₁ + σ₂))`. -/
def Lpp (e : MulChar F ℂ) (σ₁ σ₂ : F) : ℂ := e (σ₂ * (1 - σ₁ + σ₂))

/-- The branch locus `D(u; σ)`. -/
def Dq (u σ₁ σ₂ : F) : F := (u + σ₁ - u * σ₂) ^ 2 - 4 * (u * σ₁ + σ₂ - 2 * u * σ₂)

/-- `D(u, v, s)` is `D(u; v + s, v s)`. -/
def Dsym (u v s : F) : F := (u + v + s - u * v * s) ^ 2 - 4 * (u * v + u * s + v * s - 2 * u * v * s)

theorem Dsym_eq (u v s : F) : Dsym u v s = Dq u (v + s) (v * s) := by unfold Dsym Dq; ring

theorem Dq_zero (σ₁ σ₂ : F) : Dq 0 σ₁ σ₂ = σ₁ ^ 2 - 4 * σ₂ := by unfold Dq; ring

/-- `L'(v) L'(s) = L''(v + s, v s)`. -/
theorem Lpp_pair (e : MulChar F ℂ) (v s : F) : e (v * (1 - v)) * e (s * (1 - s)) = Lpp e (v + s) (v * s) := by
  rw [← map_mul, Lpp]; congr 1; ring

/-- `Σ_σ L''(σ) = 0`. -/
theorem sum_Lpp (e : MulChar F ℂ) (he : e ≠ 1) : ∑ σ₁, ∑ σ₂, Lpp e σ₁ σ₂ = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun σ₂ _ => ?_
  have : ∑ σ₁, Lpp e σ₁ σ₂ = ∑ r, e (σ₂ * r) :=
    Fintype.sum_equiv (Equiv.subLeft (1 + σ₂)) _ _ fun σ₁ => by
      simp only [Lpp, Equiv.subLeft_apply]; congr 2; ring
  rw [this]
  simp only [map_mul, ← mul_sum, MulChar.sum_eq_zero_of_ne_one he, mul_zero]

/-- **`Y₀ = Σ_σ χ(Δ) L''(σ) = J(e, e)²`**. -/
theorem sum_Delta_Lpp (hF : ringChar F ≠ 2) (e : MulChar F ℂ) (he : e ≠ 1) :
    ∑ σ₁, ∑ σ₂, RH.TwinPrime.Octic.qc F (σ₁ ^ 2 - 4 * σ₂) * Lpp e σ₁ σ₂ = jacobiSum e e ^ 2 := by
  have key := sum_pairs hF (Lpp e)
  have hL : ∑ v, ∑ s, Lpp e (v + s) (v * s) = jacobiSum e e ^ 2 := by
    simp_rw [← Lpp_pair]
    rw [sq, jacobiSum, sum_mul_sum]
    refine sum_congr rfl fun v _ => sum_congr rfl fun s _ => ?_
    rw [map_mul, map_mul]
  rw [hL] at key
  have hsplit : ∑ σ₁, ∑ σ₂, (1 + RH.TwinPrime.Octic.qc F (σ₁ ^ 2 - 4 * σ₂)) * Lpp e σ₁ σ₂ =
      ∑ σ₁, ∑ σ₂, Lpp e σ₁ σ₂ + ∑ σ₁, ∑ σ₂, RH.TwinPrime.Octic.qc F (σ₁ ^ 2 - 4 * σ₂) * Lpp e σ₁ σ₂ := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun σ₁ _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun σ₂ _ => by ring
  rw [hsplit, sum_Lpp e he, zero_add] at key
  exact key.symm

/-- `D` in the coordinate `r = 1 − σ₁ + σ₂`. -/
theorem Dq_r (u σ₁ σ₂ : F) :
    Dq u σ₁ σ₂ = (1 - σ₁ + σ₂) ^ 2 - 2 * (1 - u) * (1 + σ₂) * (1 - σ₁ + σ₂) +
      (1 - u) ^ 2 * (1 - σ₂) ^ 2 := by
  unfold Dq; ring

/-- **The scaling identity**, slice by slice: `Σ_{σ₁} χ(D(u; σ)) L''(σ) = e(1 − u) Σ_{σ₁} χ(Δ) L''(σ)`. -/
theorem sum_D_slice (e : MulChar F ℂ) (he : e ≠ 1) (u σ₂ : F) :
    ∑ σ₁, RH.TwinPrime.Octic.qc F (Dq u σ₁ σ₂) * Lpp e σ₁ σ₂ =
      e (1 - u) * ∑ σ₁, RH.TwinPrime.Octic.qc F (σ₁ ^ 2 - 4 * σ₂) * Lpp e σ₁ σ₂ := by
  by_cases hm : 1 - u = 0
  · rw [hm, MulChar.map_zero, zero_mul]
    have hsub : ∑ σ₁, RH.TwinPrime.Octic.qc F (Dq u σ₁ σ₂) * Lpp e σ₁ σ₂ =
        ∑ r, RH.TwinPrime.Octic.qc F (r ^ 2) * e (σ₂ * r) :=
      Fintype.sum_equiv (Equiv.subLeft (1 + σ₂)) _ _ fun σ₁ => by
        simp only [Lpp, Equiv.subLeft_apply]
        rw [Dq_r, hm]
        congr 2 <;> ring
    rw [hsub]
    have hpt : ∀ r : F, RH.TwinPrime.Octic.qc F (r ^ 2) * e (σ₂ * r) = e σ₂ * e r := by
      intro r
      by_cases hr : r = 0
      · subst hr; simp
      · rw [RH.TwinPrime.Octic.qc_apply, quadraticChar_sq_one' hr, map_mul]; push_cast; ring
    simp_rw [hpt, ← mul_sum, MulChar.sum_eq_zero_of_ne_one he, mul_zero]
  · have hbij : Function.Bijective (fun x : F => 1 + σ₂ - (1 - u) * (1 + σ₂ - x)) :=
      ⟨fun x y h => by
        have : (1 - u) * (1 + σ₂ - x) = (1 - u) * (1 + σ₂ - y) := by linear_combination -h
        have := mul_left_cancel₀ hm this
        linear_combination -this,
      fun y => ⟨1 + σ₂ - (1 + σ₂ - y) / (1 - u), by field_simp; ring⟩⟩
    rw [mul_sum]
    refine (Fintype.sum_bijective _ hbij _ _ fun x => ?_).symm
    have hD : Dq u (1 + σ₂ - (1 - u) * (1 + σ₂ - x)) σ₂ = (1 - u) ^ 2 * (x ^ 2 - 4 * σ₂) := by
      unfold Dq; ring
    have hL : Lpp e (1 + σ₂ - (1 - u) * (1 + σ₂ - x)) σ₂ = e (1 - u) * Lpp e x σ₂ := by
      simp only [Lpp]
      rw [← map_mul]; congr 1; ring
    rw [hD, hL, RH.TwinPrime.Octic.qc_apply, RH.TwinPrime.Octic.qc_apply, map_mul,
      quadraticChar_sq_one' hm]
    push_cast; ring

/-- `L'(u) = e(u(1 − u))`. -/
def Lp (e : MulChar F ℂ) (u : F) : ℂ := e (u * (1 - u))

/-- **`Σ_{u, σ} χ(D) L'(u) L''(σ) = J(e, e²) J(e, e)²`**. -/
theorem sum_D (hF : ringChar F ≠ 2) (e : MulChar F ℂ) (he : e ≠ 1) :
    ∑ u, ∑ σ₁, ∑ σ₂, RH.TwinPrime.Octic.qc F (Dq u σ₁ σ₂) * (Lp e u * Lpp e σ₁ σ₂) =
      jacobiSum e (e * e) * jacobiSum e e ^ 2 := by
  have hslice : ∀ u, ∑ σ₁, ∑ σ₂, RH.TwinPrime.Octic.qc F (Dq u σ₁ σ₂) * (Lp e u * Lpp e σ₁ σ₂) =
      Lp e u * (e (1 - u) * jacobiSum e e ^ 2) := by
    intro u
    have e1 : ∑ σ₁, ∑ σ₂, RH.TwinPrime.Octic.qc F (Dq u σ₁ σ₂) * (Lp e u * Lpp e σ₁ σ₂) =
        Lp e u * ∑ σ₂, ∑ σ₁, RH.TwinPrime.Octic.qc F (Dq u σ₁ σ₂) * Lpp e σ₁ σ₂ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun σ₂ _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun σ₁ _ => by ring
    have e2 : ∑ σ₂, ∑ σ₁, RH.TwinPrime.Octic.qc F (Dq u σ₁ σ₂) * Lpp e σ₁ σ₂ =
        e (1 - u) * ∑ σ₂, ∑ σ₁, RH.TwinPrime.Octic.qc F (σ₁ ^ 2 - 4 * σ₂) * Lpp e σ₁ σ₂ := by
      rw [mul_sum]
      exact sum_congr rfl fun σ₂ _ => sum_D_slice e he u σ₂
    rw [e1, e2, Finset.sum_comm, sum_Delta_Lpp hF e he]
  rw [sum_congr rfl fun u _ => hslice u,
    show jacobiSum e (e * e) = ∑ x, e x * (e * e) (1 - x) from rfl, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [Lp, MulChar.mul_apply, map_mul]
  ring

/-- **`Σ_{u, σ} χ(Δ) L'(u) L''(σ) = J(e, e)³`**. -/
theorem sum_Delta (hF : ringChar F ≠ 2) (e : MulChar F ℂ) (he : e ≠ 1) :
    ∑ u, ∑ σ₁, ∑ σ₂, RH.TwinPrime.Octic.qc F (σ₁ ^ 2 - 4 * σ₂) * (Lp e u * Lpp e σ₁ σ₂) =
      jacobiSum e e ^ 3 := by
  have hslice : ∀ u, ∑ σ₁, ∑ σ₂, RH.TwinPrime.Octic.qc F (σ₁ ^ 2 - 4 * σ₂) * (Lp e u * Lpp e σ₁ σ₂) =
      Lp e u * jacobiSum e e ^ 2 := by
    intro u
    rw [← sum_Delta_Lpp hF e he, mul_sum]
    refine sum_congr rfl fun σ₁ _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun σ₂ _ => by ring
  rw [sum_congr rfl fun u _ => hslice u, ← sum_mul]
  have : ∑ u, Lp e u = jacobiSum e e := by
    rw [jacobiSum]; exact sum_congr rfl fun u _ => by rw [Lp, map_mul]
  rw [this]; ring

/-- `S^± = Σ_{u, σ} (1 ± χ(Δ))(1 ± χ(D)) L'(u) L''(σ)`. -/
def Spm (e : MulChar F ℂ) (ε : ℂ) : ℂ :=
  ∑ u, ∑ σ₁, ∑ σ₂, (1 + ε * RH.TwinPrime.Octic.qc F (σ₁ ^ 2 - 4 * σ₂)) *
    (1 + ε * RH.TwinPrime.Octic.qc F (Dq u σ₁ σ₂)) * (Lp e u * Lpp e σ₁ σ₂)

/-- **`S⁺ − S⁻ = 2 J(e, e)² (J(e, e) + J(e, e²))`**. -/
theorem Spm_diff (hF : ringChar F ≠ 2) (e : MulChar F ℂ) (he : e ≠ 1) :
    Spm e 1 - Spm e (-1) = 2 * jacobiSum e e ^ 2 * (jacobiSum e e + jacobiSum e (e * e)) := by
  have h := sum_D hF e he
  have h' := sum_Delta hF e he
  have hexp : Spm e 1 - Spm e (-1) =
      2 * (∑ u, ∑ σ₁, ∑ σ₂, RH.TwinPrime.Octic.qc F (σ₁ ^ 2 - 4 * σ₂) * (Lp e u * Lpp e σ₁ σ₂)) +
      2 * (∑ u, ∑ σ₁, ∑ σ₂, RH.TwinPrime.Octic.qc F (Dq u σ₁ σ₂) * (Lp e u * Lpp e σ₁ σ₂)) := by
    simp only [Spm, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun σ₁ _ => sum_congr rfl fun σ₂ _ => ?_
    ring
  rw [hexp, h, h']
  ring

/-! ## `Sel₃` as a double cover of the cross-ratio space -/

theorem qc_mul_self : RH.TwinPrime.Octic.qc F * RH.TwinPrime.Octic.qc F = 1 := MulChar.ext fun a => by
  rw [MulChar.mul_apply, MulChar.one_apply_coe, RH.TwinPrime.Octic.qc_apply, ← Int.cast_mul, ← sq,
    quadraticChar_sq_one a.ne_zero, Int.cast_one]

/-- The cubic Selberg sum `Sel₃ = Σ_{a, b, c} χ(a(1 − a) b(1 − b) c(1 − c)) e((a − b)(b − c)(a − c))`. -/
def Sel3 (e : MulChar F ℂ) : ℂ :=
  ∑ a, ∑ b, ∑ c, RH.TwinPrime.Octic.qc F (a * (1 - a) * (b * (1 - b)) * (c * (1 - c))) *
    e ((a - b) * (b - c) * (a - c))

/-- The quadratic whose roots `t = x₃` are the configurations over the cross-ratios `(u, v, s)`:
`Q(t) = u x₂ (x₁ − 1) − (x₁ − x₂)` with `x₁ = t(1 − v)`, `x₂ = s + t(1 − s)`. -/
def Qt (u v s t : F) : F :=
  u * (1 - s) * (1 - v) * t ^ 2 + (u * (2 * s - s * v - 1) - s + v) * t + s * (1 - u)

theorem Qt_eq (u v s t : F) :
    Qt u v s t = u * (s + t * (1 - s)) * (t * (1 - v) - 1) - (t * (1 - v) - (s + t * (1 - s))) := by
  unfold Qt; ring

theorem Qt_disc (u v s : F) :
    (u * (2 * s - s * v - 1) - s + v) ^ 2 - 4 * (u * (1 - s) * (1 - v)) * (s * (1 - u)) = Dsym u v s := by
  unfold Dsym; ring

/-- **The fibre count**: `Σ_t [Q(t) = 0] L'(u) L'(v) L'(s) = (1 + χ(D)) L'(u) L'(v) L'(s)`. -/
theorem sum_Qt (hF : ringChar F ≠ 2) (e : MulChar F ℂ) (u v s : F) :
    ∑ t, (if Qt u v s t = 0 then Lp e u * Lp e v * Lp e s else 0) =
      (1 + RH.TwinPrime.Octic.qc F (Dsym u v s)) * (Lp e u * Lp e v * Lp e s) := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases hdeg : u = 0 ∨ s = 1 ∨ v = 1
  · have : Lp e u * Lp e v * Lp e s = 0 := by
      rcases hdeg with h | h | h <;> subst h <;> simp [Lp]
    rw [this]; ring
  · push Not at hdeg
    obtain ⟨hu, hs, hv⟩ := hdeg
    have ha : u * (1 - s) * (1 - v) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hu (sub_ne_zero.2 (Ne.symm hs))) (sub_ne_zero.2 (Ne.symm hv))
    have hfilt : (univ.filter fun t => Qt u v s t = 0) = univ.filter fun t =>
        t ^ 2 + ((u * (2 * s - s * v - 1) - s + v) / (u * (1 - s) * (1 - v))) * t +
          (s * (1 - u)) / (u * (1 - s) * (1 - v)) = 0 := by
      refine Finset.filter_congr fun t _ => ?_
      unfold Qt
      constructor
      · intro h; field_simp; linear_combination h
      · intro h; field_simp at h; linear_combination h
    rw [hfilt, card_quad_C hF]
    congr 1
    rw [show ((u * (2 * s - s * v - 1) - s + v) / (u * (1 - s) * (1 - v))) ^ 2 -
        4 * ((s * (1 - u)) / (u * (1 - s) * (1 - v))) =
        Dsym u v s * ((u * (1 - s) * (1 - v))⁻¹) ^ 2 by
      rw [← Qt_disc]; field_simp]
    rw [RH.TwinPrime.Octic.qc_apply, RH.TwinPrime.Octic.qc_apply, map_mul,
      quadraticChar_sq_one' (inv_ne_zero ha)]
    push_cast; ring

/-- The weight of a configuration as a product over its three cross-ratios. -/
theorem weight_cross (e : MulChar F ℂ) (hee : e * e = RH.TwinPrime.Octic.qc F) {x₁ x₂ x₃ : F}
    (h1 : x₁ ≠ 0) (h1' : x₁ ≠ 1) (h2 : x₂ ≠ 0) (h2' : x₂ ≠ 1) (h3 : x₃ ≠ 0) (h3' : x₃ ≠ 1) :
    RH.TwinPrime.Octic.qc F (x₁ * (1 - x₁) * (x₂ * (1 - x₂)) * (x₃ * (1 - x₃))) *
        e ((x₁ - x₂) * (x₂ - x₃) * (x₁ - x₃)) =
      Lp e ((x₁ - x₂) / (x₂ * (x₁ - 1))) * Lp e ((x₃ - x₁) / x₃) * Lp e ((x₂ - x₃) / (1 - x₃)) := by
  have d1 : x₁ - 1 ≠ 0 := sub_ne_zero.2 h1'
  have d3 : 1 - x₃ ≠ 0 := sub_ne_zero.2 (Ne.symm h3')
  set M := x₂ * (x₁ - 1) * x₃ * (1 - x₃) with hM
  have hM0 : M ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero h2 d1) h3) d3
  have he4 : e * e * (e * e) = 1 := by rw [hee, qc_mul_self]
  have heM : e M * e M * (e M * e M) = 1 := by
    have := congrArg (fun φ : MulChar F ℂ => φ M) he4
    simp only [MulChar.mul_apply, MulChar.one_apply (Ne.isUnit hM0)] at this
    exact this
  have hid : (x₁ * (1 - x₁) * (x₂ * (1 - x₂)) * (x₃ * (1 - x₃))) ^ 2 *
      ((x₁ - x₂) * (x₂ - x₃) * (x₁ - x₃)) =
      ((x₁ - x₂) / (x₂ * (x₁ - 1)) * (1 - (x₁ - x₂) / (x₂ * (x₁ - 1)))) *
        ((x₃ - x₁) / x₃ * (1 - (x₃ - x₁) / x₃)) *
        ((x₂ - x₃) / (1 - x₃) * (1 - (x₂ - x₃) / (1 - x₃))) * (M * M * (M * M)) := by
    rw [hM]; field_simp; ring
  have heMM : e (M * M * (M * M)) = 1 := by rw [map_mul e (M * M) (M * M), map_mul e M M]; exact heM
  rw [← hee, MulChar.mul_apply, ← map_mul, ← map_mul,
    show x₁ * (1 - x₁) * (x₂ * (1 - x₂)) * (x₃ * (1 - x₃)) *
      (x₁ * (1 - x₁) * (x₂ * (1 - x₂)) * (x₃ * (1 - x₃))) * ((x₁ - x₂) * (x₂ - x₃) * (x₁ - x₃)) =
      (x₁ * (1 - x₁) * (x₂ * (1 - x₂)) * (x₃ * (1 - x₃))) ^ 2 * ((x₁ - x₂) * (x₂ - x₃) * (x₁ - x₃)) by ring,
    hid, map_mul e _ (M * M * (M * M)), heMM, mul_one, Lp, Lp, Lp, ← map_mul, ← map_mul]

/-- **`Sel₃` over the cross-ratios**: `Sel₃ = Σ_{u, v, s} (1 + χ(D(u, v, s))) L'(u) L'(v) L'(s)`. -/
theorem Sel3_cover (hF : ringChar F ≠ 2) (e : MulChar F ℂ) (hee : e * e = RH.TwinPrime.Octic.qc F) :
    Sel3 e = ∑ u, ∑ v, ∑ s, (1 + RH.TwinPrime.Octic.qc F (Dsym u v s)) * (Lp e u * Lp e v * Lp e s) := by
  let W : F × F × F → ℂ := fun x =>
    RH.TwinPrime.Octic.qc F (x.1 * (1 - x.1) * (x.2.1 * (1 - x.2.1)) * (x.2.2 * (1 - x.2.2))) *
      e ((x.1 - x.2.1) * (x.2.1 - x.2.2) * (x.1 - x.2.2))
  let G : F × F × F × F → ℂ := fun y =>
    if Qt y.1 y.2.1 y.2.2.1 y.2.2.2 = 0 then Lp e y.1 * Lp e y.2.1 * Lp e y.2.2.1 else 0
  let μ : F × F × F → F × F × F × F := fun x =>
    ((x.1 - x.2.1) / (x.2.1 * (x.1 - 1)), (x.2.2 - x.1) / x.2.2, (x.2.1 - x.2.2) / (1 - x.2.2), x.2.2)
  -- nonzero weight forces `xᵢ ∉ {0, 1}`
  have hvalid : ∀ x : F × F × F, W x ≠ 0 →
      x.1 ≠ 0 ∧ x.1 ≠ 1 ∧ x.2.1 ≠ 0 ∧ x.2.1 ≠ 1 ∧ x.2.2 ≠ 0 ∧ x.2.2 ≠ 1 := by
    rintro ⟨x₁, x₂, x₃⟩ hW
    have hP : x₁ * (1 - x₁) * (x₂ * (1 - x₂)) * (x₃ * (1 - x₃)) ≠ 0 := fun h => hW (by
      simp only [W]; rw [h, MulChar.map_zero, zero_mul])
    simp only [mul_ne_zero_iff, sub_ne_zero] at hP
    obtain ⟨⟨⟨h1, h1'⟩, h2, h2'⟩, h3, h3'⟩ := hP
    exact ⟨h1, Ne.symm h1', h2, Ne.symm h2', h3, Ne.symm h3'⟩
  have key : ∑ x : F × F × F, W x = ∑ y : F × F × F × F, G y := by
    refine Finset.sum_bij_ne_zero (fun x _ _ => μ x) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
    · rintro ⟨x₁, x₂, x₃⟩ _ hx ⟨y₁, y₂, y₃⟩ _ hy h
      obtain ⟨h1, h1', h2, h2', h3, h3'⟩ := hvalid _ hx
      obtain ⟨k1, k1', k2, k2', k3, k3'⟩ := hvalid _ hy
      simp only [μ, Prod.mk.injEq] at h
      obtain ⟨-, hv, hs, ht⟩ := h
      subst ht
      have d3 : 1 - x₃ ≠ 0 := sub_ne_zero.2 (Ne.symm h3')
      have e1 : x₁ = y₁ := by
        field_simp at hv; linear_combination -hv
      have e2 : x₂ = y₂ := by
        field_simp at hs; linear_combination hs
      rw [e1, e2]
    · rintro ⟨u, v, s, t⟩ _ hG
      have hQ : Qt u v s t = 0 := by
        by_contra h; exact hG (by simp only [G, if_neg h])
      have hL : Lp e u * Lp e v * Lp e s ≠ 0 := by
        intro h; exact hG (by simp only [G, if_pos hQ, h])
      have hLu : u * (1 - u) ≠ 0 := fun h => hL (by simp only [Lp, h, MulChar.map_zero, zero_mul])
      have hLv : v * (1 - v) ≠ 0 := fun h => hL (by simp only [Lp, h, MulChar.map_zero, zero_mul, mul_zero])
      have hLs : s * (1 - s) ≠ 0 := fun h => hL (by simp only [Lp, h, MulChar.map_zero, mul_zero])
      simp only [mul_ne_zero_iff, sub_ne_zero] at hLu hLv hLs
      obtain ⟨hu, hu'⟩ := hLu; obtain ⟨hv, hv'⟩ := hLv; obtain ⟨hs, hs'⟩ := hLs
      have hQe := Qt_eq u v s t
      rw [hQ] at hQe
      have ht0 : t ≠ 0 := fun h => by
        subst h; unfold Qt at hQ
        exact mul_ne_zero hs (sub_ne_zero.2 hu') (by linear_combination hQ)
      have ht1 : t ≠ 1 := fun h => by
        subst h; unfold Qt at hQ
        exact mul_ne_zero hv (sub_ne_zero.2 hu') (by linear_combination hQ)
      have hx2 : s + t * (1 - s) - 1 = (1 - s) * (t - 1) := by ring
      have hx2' : s + t * (1 - s) ≠ 1 := fun h =>
        mul_ne_zero (sub_ne_zero.2 hs') (sub_ne_zero.2 ht1) (by rw [← hx2, h, sub_self])
      have hx1' : t * (1 - v) ≠ 1 := fun h => hx2' (by rw [h] at hQe; linear_combination -hQe)
      have hx1 : t * (1 - v) ≠ 0 := mul_ne_zero ht0 (sub_ne_zero.2 hv')
      have hx2z : s + t * (1 - s) ≠ 0 := fun h => hx1 (by rw [h] at hQe; linear_combination hQe)
      refine ⟨(t * (1 - v), s + t * (1 - s), t), mem_univ _, ?_, ?_⟩
      · simp only [W]
        rw [weight_cross e hee hx1 hx1' hx2z hx2' ht0 ht1]
        have e12 : (t * (1 - v) - (s + t * (1 - s))) / ((s + t * (1 - s)) * (t * (1 - v) - 1)) = u := by
          rw [div_eq_iff (mul_ne_zero hx2z (sub_ne_zero.2 hx1'))]; linear_combination hQe
        have e13 : (t - t * (1 - v)) / t = v := by field_simp; ring
        have e23 : (s + t * (1 - s) - t) / (1 - t) = s := by
          rw [div_eq_iff (sub_ne_zero.2 (Ne.symm ht1))]; ring
        rw [e12, e13, e23]; exact hL
      · simp only [μ, Prod.mk.injEq]
        refine ⟨?_, ?_, ?_, trivial⟩
        · rw [div_eq_iff (mul_ne_zero hx2z (sub_ne_zero.2 hx1'))]; linear_combination hQe
        · field_simp; ring
        · rw [div_eq_iff (sub_ne_zero.2 (Ne.symm ht1))]; ring
    · rintro ⟨x₁, x₂, x₃⟩ _ hx
      obtain ⟨h1, h1', h2, h2', h3, h3'⟩ := hvalid _ hx
      have d1 : x₁ - 1 ≠ 0 := sub_ne_zero.2 h1'
      have d3 : 1 - x₃ ≠ 0 := sub_ne_zero.2 (Ne.symm h3')
      have hQ : Qt ((x₁ - x₂) / (x₂ * (x₁ - 1))) ((x₃ - x₁) / x₃) ((x₂ - x₃) / (1 - x₃)) x₃ = 0 := by
        unfold Qt; field_simp; ring
      simp only [W, G, μ, if_pos hQ]
      exact weight_cross e hee h1 h1' h2 h2' h3 h3'
  have hL : Sel3 e = ∑ x : F × F × F, W x := by
    rw [Sel3, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => by rw [Fintype.sum_prod_type]
  have hR : ∑ y : F × F × F × F, G y =
      ∑ u, ∑ v, ∑ s, (1 + RH.TwinPrime.Octic.qc F (Dsym u v s)) * (Lp e u * Lp e v * Lp e s) := by
    simp only [Fintype.sum_prod_type, G]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun s _ => sum_Qt hF e u v s
  rw [hL, key, hR]

/-- **`Sel₃ = S⁺`**. -/
theorem Sel3_eq (hF : ringChar F ≠ 2) (e : MulChar F ℂ) (hee : e * e = RH.TwinPrime.Octic.qc F) :
    Sel3 e = Spm e 1 := by
  rw [Sel3_cover hF e hee, Spm]
  refine sum_congr rfl fun u _ => ?_
  have h1 : ∑ v, ∑ s, (1 + RH.TwinPrime.Octic.qc F (Dsym u v s)) * (Lp e u * Lp e v * Lp e s) =
      ∑ v, ∑ s, (1 + RH.TwinPrime.Octic.qc F (Dq u (v + s) (v * s))) * (Lp e u * Lpp e (v + s) (v * s)) := by
    refine sum_congr rfl fun v _ => sum_congr rfl fun s _ => ?_
    rw [Dsym_eq, ← Lpp_pair]
    simp only [Lp]
    ring
  have h2 := sum_pairs hF (fun σ₁ σ₂ => (1 + RH.TwinPrime.Octic.qc F (Dq u σ₁ σ₂)) * (Lp e u * Lpp e σ₁ σ₂))
  rw [h1, h2]
  exact sum_congr rfl fun σ₁ _ => sum_congr rfl fun σ₂ _ => by ring

/-! ## `Ψ`, the configurations with Frobenius swapping two pairs -/

/-- `Ψ = Σ_{a, b, c} χ(a² − ν) χ(N(β² − ν)) e(N(β − a)) e(4cν)`, `β = b + c√ν`, written over `F`. -/
def Psi (e : MulChar F ℂ) (ν : F) : ℂ :=
  ∑ a, ∑ b, ∑ c, RH.TwinPrime.Octic.qc F (a ^ 2 - ν) *
    RH.TwinPrime.Octic.qc F ((b ^ 2 + ν * c ^ 2 - ν) ^ 2 - 4 * ν * b ^ 2 * c ^ 2) *
      e ((b - a) ^ 2 - ν * c ^ 2) * e (4 * c * ν)

/-- The quadratic in `a` over the coordinates `(u, v₀, v₁)`: `u N(β + √ν) + 4cν` with `β = a(1 − v) + v√ν`. -/
def Q2 (ν u v₀ v₁ a : F) : F :=
  u * ((a * (1 - v₀) + ν * v₁) ^ 2 - ν * (v₀ - a * v₁ + 1) ^ 2) + 4 * ν * (v₀ - a * v₁)

theorem Q2_coeffs (ν u v₀ v₁ a : F) :
    Q2 ν u v₀ v₁ a = u * ((1 - v₀) ^ 2 - ν * v₁ ^ 2) * a ^ 2 + 4 * ν * v₁ * (u - 1) * a +
      ν * (4 * v₀ - u * ((1 + v₀) ^ 2 - ν * v₁ ^ 2)) := by
  unfold Q2; ring

theorem Q2_disc (ν u v₀ v₁ : F) :
    (4 * ν * v₁ * (u - 1)) ^ 2 - 4 * (u * ((1 - v₀) ^ 2 - ν * v₁ ^ 2)) *
      (ν * (4 * v₀ - u * ((1 + v₀) ^ 2 - ν * v₁ ^ 2))) = 4 * ν * Dq u (2 * v₀) (v₀ ^ 2 - ν * v₁ ^ 2) := by
  unfold Dq; ring

/-- **The fibre count over `𝔽_{q²}`**: `1 − χ(D)` values of `a`. -/
theorem sum_Q2 (hF : ringChar F ≠ 2) {ν : F} (hν : ¬ IsSquare ν) (e : MulChar F ℂ) (u v₀ v₁ : F) :
    ∑ a, (if Q2 ν u v₀ v₁ a = 0 then Lp e u * Lpp e (2 * v₀) (v₀ ^ 2 - ν * v₁ ^ 2) else 0) =
      (1 - RH.TwinPrime.Octic.qc F (Dq u (2 * v₀) (v₀ ^ 2 - ν * v₁ ^ 2))) *
        (Lp e u * Lpp e (2 * v₀) (v₀ ^ 2 - ν * v₁ ^ 2)) := by
  have hν0 : ν ≠ 0 := fun h => hν (h ▸ ⟨0, by ring⟩)
  have hχν : quadraticChar F ν = -1 := quadraticChar_neg_one_iff_not_isSquare.2 hν
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  by_cases hdeg : u = 0 ∨ (1 - v₀) ^ 2 - ν * v₁ ^ 2 = 0
  · have : Lp e u * Lpp e (2 * v₀) (v₀ ^ 2 - ν * v₁ ^ 2) = 0 := by
      rcases hdeg with h | h
      · subst h; simp [Lp]
      · have h' : (v₀ ^ 2 - ν * v₁ ^ 2) * (1 - 2 * v₀ + (v₀ ^ 2 - ν * v₁ ^ 2)) = 0 := by
          rw [show 1 - 2 * v₀ + (v₀ ^ 2 - ν * v₁ ^ 2) = (1 - v₀) ^ 2 - ν * v₁ ^ 2 by ring, h, mul_zero]
        simp only [Lpp, h', MulChar.map_zero, mul_zero]
    rw [this]; ring
  · push Not at hdeg
    obtain ⟨hu, hN⟩ := hdeg
    have ha : u * ((1 - v₀) ^ 2 - ν * v₁ ^ 2) ≠ 0 := mul_ne_zero hu hN
    have hfilt : (univ.filter fun a => Q2 ν u v₀ v₁ a = 0) = univ.filter fun a =>
        a ^ 2 + (4 * ν * v₁ * (u - 1) / (u * ((1 - v₀) ^ 2 - ν * v₁ ^ 2))) * a +
          (ν * (4 * v₀ - u * ((1 + v₀) ^ 2 - ν * v₁ ^ 2))) / (u * ((1 - v₀) ^ 2 - ν * v₁ ^ 2)) = 0 := by
      refine Finset.filter_congr fun a _ => ?_
      rw [Q2_coeffs]
      constructor
      · intro h; field_simp; linear_combination h
      · intro h; field_simp at h; linear_combination h
    rw [hfilt, card_quad_C hF]
    congr 1
    rw [show (4 * ν * v₁ * (u - 1) / (u * ((1 - v₀) ^ 2 - ν * v₁ ^ 2))) ^ 2 -
        4 * ((ν * (4 * v₀ - u * ((1 + v₀) ^ 2 - ν * v₁ ^ 2))) / (u * ((1 - v₀) ^ 2 - ν * v₁ ^ 2))) =
        ((4 * ν * v₁ * (u - 1)) ^ 2 - 4 * (u * ((1 - v₀) ^ 2 - ν * v₁ ^ 2)) *
          (ν * (4 * v₀ - u * ((1 + v₀) ^ 2 - ν * v₁ ^ 2)))) * ((u * ((1 - v₀) ^ 2 - ν * v₁ ^ 2))⁻¹) ^ 2 by
      field_simp]
    rw [Q2_disc, RH.TwinPrime.Octic.qc_apply, RH.TwinPrime.Octic.qc_apply, map_mul, map_mul, map_mul,
      quadraticChar_sq_one' (inv_ne_zero ha), hχν,
      show (4 : F) = 2 ^ 2 by norm_num, quadraticChar_sq_one' (Ring.two_ne_zero hF)]
    push_cast; ring

/-- The cross-ratio `u = μ(β, β^q) = −4cν / N(β + √ν)`. -/
def uΨ (ν b c : F) : F := -(4 * c * ν) / (b ^ 2 - ν * (c + 1) ^ 2)

/-- The coordinates of `v = μ(a, β) = (a − β)/(a − √ν) = v₀ + v₁√ν`. -/
def v0Ψ (ν a b c : F) : F := (a * (a - b) - c * ν) / (a ^ 2 - ν)

def v1Ψ (ν a b c : F) : F := (a - b - a * c) / (a ^ 2 - ν)

/-- **The weight of a swapped configuration over its cross-ratios.** -/
theorem weight_psi (e : MulChar F ℂ) (hee : e * e = RH.TwinPrime.Octic.qc F) (he1 : e (-1) = 1)
    {ν a b c : F} (hA : a ^ 2 - ν ≠ 0) (hX : b ^ 2 - ν * (c + 1) ^ 2 ≠ 0) :
    RH.TwinPrime.Octic.qc F (a ^ 2 - ν) *
        RH.TwinPrime.Octic.qc F ((b ^ 2 + ν * c ^ 2 - ν) ^ 2 - 4 * ν * b ^ 2 * c ^ 2) *
        e ((b - a) ^ 2 - ν * c ^ 2) * e (4 * c * ν) =
      Lp e (uΨ ν b c) * Lpp e (2 * v0Ψ ν a b c) (v0Ψ ν a b c ^ 2 - ν * v1Ψ ν a b c ^ 2) := by
  set M := (b ^ 2 - ν * (c + 1) ^ 2) * (a ^ 2 - ν) with hM
  have hM0 : M ≠ 0 := mul_ne_zero hX hA
  have he4 : e * e * (e * e) = 1 := by rw [hee, qc_mul_self]
  have heM : e M * e M * (e M * e M) = 1 := by
    have := congrArg (fun φ : MulChar F ℂ => φ M) he4
    simp only [MulChar.mul_apply, MulChar.one_apply (Ne.isUnit hM0)] at this
    exact this
  have heMM : e (M * M * (M * M)) = 1 := by rw [map_mul e (M * M) (M * M), map_mul e M M]; exact heM
  have hL : RH.TwinPrime.Octic.qc F (a ^ 2 - ν) *
        RH.TwinPrime.Octic.qc F ((b ^ 2 + ν * c ^ 2 - ν) ^ 2 - 4 * ν * b ^ 2 * c ^ 2) *
        e ((b - a) ^ 2 - ν * c ^ 2) * e (4 * c * ν) =
      e ((a ^ 2 - ν) * (a ^ 2 - ν) * (((b ^ 2 + ν * c ^ 2 - ν) ^ 2 - 4 * ν * b ^ 2 * c ^ 2) *
        ((b ^ 2 + ν * c ^ 2 - ν) ^ 2 - 4 * ν * b ^ 2 * c ^ 2)) * ((b - a) ^ 2 - ν * c ^ 2) * (4 * c * ν)) := by
    rw [← hee]; simp only [MulChar.mul_apply, map_mul]; try ring
  have hR : Lp e (uΨ ν b c) * Lpp e (2 * v0Ψ ν a b c) (v0Ψ ν a b c ^ 2 - ν * v1Ψ ν a b c ^ 2) =
      e (uΨ ν b c * (1 - uΨ ν b c) * ((v0Ψ ν a b c ^ 2 - ν * v1Ψ ν a b c ^ 2) *
        (1 - 2 * v0Ψ ν a b c + (v0Ψ ν a b c ^ 2 - ν * v1Ψ ν a b c ^ 2)))) := by
    rw [Lp, Lpp, ← map_mul]
  have hid : (a ^ 2 - ν) * (a ^ 2 - ν) * (((b ^ 2 + ν * c ^ 2 - ν) ^ 2 - 4 * ν * b ^ 2 * c ^ 2) *
        ((b ^ 2 + ν * c ^ 2 - ν) ^ 2 - 4 * ν * b ^ 2 * c ^ 2)) * ((b - a) ^ 2 - ν * c ^ 2) * (4 * c * ν) =
      (-1) * (uΨ ν b c * (1 - uΨ ν b c) * ((v0Ψ ν a b c ^ 2 - ν * v1Ψ ν a b c ^ 2) *
        (1 - 2 * v0Ψ ν a b c + (v0Ψ ν a b c ^ 2 - ν * v1Ψ ν a b c ^ 2)))) * (M * M * (M * M)) := by
    rw [hM]; simp only [uΨ, v0Ψ, v1Ψ]; field_simp; ring
  rw [hL, hR, hid, map_mul e _ (M * M * (M * M)), heMM, mul_one, map_mul e (-1) _, he1, one_mul]

/-- **`Ψ` over the cross-ratios**: `Ψ = Σ_{u, v₀, v₁} (1 − χ(D)) L'(u) L''(Tr v, N v)`. -/
theorem Psi_cover (hF : ringChar F ≠ 2) {ν : F} (hν : ¬ IsSquare ν) (e : MulChar F ℂ)
    (hee : e * e = RH.TwinPrime.Octic.qc F) (he1 : e (-1) = 1) :
    Psi e ν = ∑ u, ∑ v₀, ∑ v₁, (1 - RH.TwinPrime.Octic.qc F (Dq u (2 * v₀) (v₀ ^ 2 - ν * v₁ ^ 2))) *
      (Lp e u * Lpp e (2 * v₀) (v₀ ^ 2 - ν * v₁ ^ 2)) := by
  have hA : ∀ a : F, a ^ 2 - ν ≠ 0 := fun a h => hν ⟨a, by linear_combination -h⟩
  have hν0 : ν ≠ 0 := fun h => hν (h ▸ ⟨0, by ring⟩)
  let W : F × F × F → ℂ := fun x =>
    RH.TwinPrime.Octic.qc F (x.1 ^ 2 - ν) *
      RH.TwinPrime.Octic.qc F ((x.2.1 ^ 2 + ν * x.2.2 ^ 2 - ν) ^ 2 - 4 * ν * x.2.1 ^ 2 * x.2.2 ^ 2) *
      e ((x.2.1 - x.1) ^ 2 - ν * x.2.2 ^ 2) * e (4 * x.2.2 * ν)
  let G : F × F × F × F → ℂ := fun y =>
    if Q2 ν y.1 y.2.1 y.2.2.1 y.2.2.2 = 0 then
      Lp e y.1 * Lpp e (2 * y.2.1) (y.2.1 ^ 2 - ν * y.2.2.1 ^ 2) else 0
  let μ : F × F × F → F × F × F × F := fun x =>
    (uΨ ν x.2.1 x.2.2, v0Ψ ν x.1 x.2.1 x.2.2, v1Ψ ν x.1 x.2.1 x.2.2, x.1)
  have hW : ∀ x : F × F × F, W x ≠ 0 → x.2.1 ^ 2 - ν * (x.2.2 + 1) ^ 2 ≠ 0 := by
    rintro ⟨a, b, c⟩ hx hX
    apply hx
    simp only [W]
    rw [show (b ^ 2 + ν * c ^ 2 - ν) ^ 2 - 4 * ν * b ^ 2 * c ^ 2 =
      (b ^ 2 - ν * (c + 1) ^ 2) * (b ^ 2 - ν * (c - 1) ^ 2) by ring, hX, zero_mul, MulChar.map_zero,
      mul_zero, zero_mul, zero_mul]
  have key : ∑ x : F × F × F, W x = ∑ y : F × F × F × F, G y := by
    refine Finset.sum_bij_ne_zero (fun x _ _ => μ x) (fun _ _ _ => mem_univ _) ?_ ?_ ?_
    · rintro ⟨a, b, c⟩ _ hx ⟨a', b', c'⟩ _ hx' h
      simp only [μ, Prod.mk.injEq] at h
      obtain ⟨-, h0, h1, ha⟩ := h
      subst ha
      have hAa := hA a
      simp only [v0Ψ, v1Ψ] at h0 h1
      rw [div_left_inj' hAa] at h0 h1
      have hb : b = b' := by
        have : (a ^ 2 - ν) * (b - b') = 0 := by linear_combination -a * h0 + ν * h1
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hAa)
      subst hb
      have hc : c = c' := by
        have : ν * (c - c') = 0 := by linear_combination -h0
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hν0)
      rw [hc]
    · rintro ⟨u, v₀, v₁, a⟩ _ hG
      have hQ : Q2 ν u v₀ v₁ a = 0 := by
        by_contra h; exact hG (by simp only [G, if_neg h])
      have hL : Lp e u * Lpp e (2 * v₀) (v₀ ^ 2 - ν * v₁ ^ 2) ≠ 0 := by
        intro h; exact hG (by simp only [G, if_pos hQ, h])
      have hu : u ≠ 0 := fun h => hL (by simp only [Lp, h, zero_mul, MulChar.map_zero, zero_mul])
      have hu1 : 1 - u ≠ 0 := fun h => hL (by simp only [Lp, h, mul_zero, MulChar.map_zero, zero_mul])
      have hσ : v₀ ^ 2 - ν * v₁ ^ 2 ≠ 0 := fun h => hL (by simp only [Lpp, h, zero_mul, MulChar.map_zero, mul_zero])
      set b := a * (1 - v₀) + ν * v₁ with hb
      set c := v₀ - a * v₁ with hc
      have hQ' : u * (b ^ 2 - ν * (c + 1) ^ 2) + 4 * ν * c = 0 := hQ
      have hX : b ^ 2 - ν * (c + 1) ^ 2 ≠ 0 := by
        intro hX
        rw [hX, mul_zero, zero_add] at hQ'
        have hc0 : c = 0 := by
          have h4ν : 4 * ν ≠ 0 := mul_ne_zero (by
            rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero (Ring.two_ne_zero hF)
              (Ring.two_ne_zero hF)) (fun h => hν (h ▸ ⟨0, by ring⟩))
          exact (mul_eq_zero.1 hQ').resolve_left h4ν
        rw [hc0] at hX
        exact hν ⟨b, by linear_combination -hX⟩
      refine ⟨(a, b, c), mem_univ _, ?_, ?_⟩
      · have hval : μ (a, b, c) = (u, v₀, v₁, a) := by
          simp only [μ, Prod.mk.injEq, uΨ, v0Ψ, v1Ψ]
          refine ⟨?_, ?_, ?_, trivial⟩
          · rw [div_eq_iff hX]; linear_combination -hQ'
          · rw [div_eq_iff (hA a), hb, hc]; ring
          · rw [div_eq_iff (hA a), hb, hc]; ring
        simp only [W]
        rw [weight_psi e hee he1 (hA a) hX]
        simp only [μ, Prod.mk.injEq] at hval
        obtain ⟨h1, h2, h3, -⟩ := hval
        rw [h1, h2, h3]; exact hL
      · simp only [μ, Prod.mk.injEq, uΨ, v0Ψ, v1Ψ]
        refine ⟨?_, ?_, ?_, trivial⟩
        · rw [div_eq_iff hX]; linear_combination -hQ'
        · rw [div_eq_iff (hA a), hb, hc]; ring
        · rw [div_eq_iff (hA a), hb, hc]; ring
    · rintro ⟨a, b, c⟩ _ hx
      have hX := hW _ hx
      have hQ : Q2 ν (uΨ ν b c) (v0Ψ ν a b c) (v1Ψ ν a b c) a = 0 := by
        have hAa := hA a
        unfold Q2 uΨ v0Ψ v1Ψ; field_simp; ring
      simp only [W, G, μ, if_pos hQ]
      exact weight_psi e hee he1 (hA a) hX
  have hL : Psi e ν = ∑ x : F × F × F, W x := by
    rw [Psi, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => by rw [Fintype.sum_prod_type]
  have hR : ∑ y : F × F × F × F, G y = ∑ u, ∑ v₀, ∑ v₁,
      (1 - RH.TwinPrime.Octic.qc F (Dq u (2 * v₀) (v₀ ^ 2 - ν * v₁ ^ 2))) *
        (Lp e u * Lpp e (2 * v₀) (v₀ ^ 2 - ν * v₁ ^ 2)) := by
    simp only [Fintype.sum_prod_type, G]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v₀ _ => sum_congr rfl fun v₁ _ =>
      sum_Q2 hF hν e u v₀ v₁
  rw [hL, key, hR]

/-- **`Ψ = S⁻`**. -/
theorem Psi_eq (hF : ringChar F ≠ 2) {ν : F} (hν : ¬ IsSquare ν) (e : MulChar F ℂ)
    (hee : e * e = RH.TwinPrime.Octic.qc F) (he1 : e (-1) = 1) : Psi e ν = Spm e (-1) := by
  rw [Psi_cover hF hν e hee he1, Spm]
  refine sum_congr rfl fun u _ => ?_
  have h2 := sum_pairsK hF hν (fun σ₁ σ₂ => (1 - RH.TwinPrime.Octic.qc F (Dq u σ₁ σ₂)) * (Lp e u * Lpp e σ₁ σ₂))
  rw [h2]
  exact sum_congr rfl fun σ₁ _ => sum_congr rfl fun σ₂ _ => by ring

/-- **`Sel₃ − Ψ = 2 J(e, e)² (J(e, e) + J(e, χ))`**. -/
theorem Sel3_sub_Psi (hF : ringChar F ≠ 2) {ν : F} (hν : ¬ IsSquare ν) (e : MulChar F ℂ) (he : e ≠ 1)
    (hee : e * e = RH.TwinPrime.Octic.qc F) (he1 : e (-1) = 1) :
    Sel3 e - Psi e ν = 2 * jacobiSum e e ^ 2 * (jacobiSum e e + jacobiSum e (RH.TwinPrime.Octic.qc F)) := by
  rw [Sel3_eq hF e hee, Psi_eq hF hν e hee he1, Spm_diff hF e he, hee]

end RH.TwinPrime.Selberg
