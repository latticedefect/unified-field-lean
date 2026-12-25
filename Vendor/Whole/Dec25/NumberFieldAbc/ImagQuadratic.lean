import Vendor.Whole.Dec25.NumberFieldAbc.NumberFieldAbc

/-!
# Fields with one archimedean place: `ℚ` and the imaginary quadratic fields

A number field has exactly one infinite place iff it is `ℚ` (up to isomorphism) or imaginary quadratic
(`finrank_of_card_eq_one`, `card_eq_one_of_imagQuadratic`). There OpenAI's gain (one improved block, sized by the
smaller summand at the single archimedean place) has no competing places.

* `NFProbesOnePlace θ` (**open**): the open step `NFProbes` at fields with one infinite place, at the bad points with
  `exp(k³) (1 + log |disc F|)^θ ≤ ht x`. For `θ = 1` that condition is part of `IsBad`, and `NFProbesOnePlace 1` is
  `NFProbes` at these fields.
* `relativeAbc_onePlace_pow_of_probes`: `NFProbesOnePlace θ` gives, uniformly over all fields with one infinite place,
  `ht x ≤ (1 + ε) logarithmicRadical x + A (1 + log |disc F|)^θ`; `relativeAbc_imagQuadratic_pow_of_probes` is the
  imaginary quadratic case.
* `relativeAbc_imagQuadratic_of_probes`, `relativeAbc_onePlace_of_probes`: the linear statement (`θ = 1`).

## Why `θ`: the scales of the cheap replacements

OpenAI's one-target criterion fixes the scales of the cheap replacement labels, with `H = X^1000`:
- their integer coordinates are at most `exp(X^5)` (`Example.z_some`);
- their probes are at most `exp(3 T X^995)` (`Controlled.height`).

Over an imaginary quadratic field `𝓞 F = ℤ + ℤω` with `Im ω = √|D|/2`. So an integer of `F` outside `ℤ` has absolute
value at least `√|D|/2`, and a factor `g` of the form with `g(z) ∉ ℤ + ℓ𝓞F` at the target keeps `|g(y)| ≥ √|D|/2` at
every replacement `y ≡ z (mod ℓ^s)`. Two constraints follow.

* **Probe sizes, for every form at integer labels.** The entry of row `(ℓ, 0)`, column `0` of a replacement probe is
  `h_ℓ(y) = ∏ₓ g_{ℓ,x}(y)^{q_x}` with `q_x ≈ T (x−1)/2`. It is at least `(√|D|/2)^{T/2}` once one square-full factor is
  outside `ℤ`, so `log|D| ≲ X^995 = H^{0.995}`. Hence `θ ≥ 1000/995`, and the linear statement (`θ = 1`) is out of
  reach of `one_target` with probes from forms.
* **OpenAI's replacement construction.** `replace_label` restores the sum relation at `y` with multipliers
  `u_i ≡ 1 (mod ℓ^s)`, `u₀A₀ + u₁A₁ = u₂A₂`, applied to one block of digits. Solutions in that coset have size about
  `ℓ^s |A|^{1/2}` or more, and `|A_i(y)| ≥ (√|D|/2)^{Ω(1)}`. So the replacement coordinates carry `|D|^{Ω(1)}`, and the
  bound `exp(X^5)` needs `log|D| ≲ X^5 = H^{1/200}`. Hence `θ > 200` with this construction.

So `NFProbesOnePlace 201` is the step OpenAI's construction can meet at imaginary quadratic fields. Exponents in
`[1000/995, 200]` would need replacements of size `exp(X^5)` built another way, and `θ = 1` is not reachable through
`one_target` with probes from forms. The obstruction lies in the scales of `Effective.Params`, not in the field.
-/

set_option autoImplicit false

noncomputable section

open Real NumberField NumberField.InfinitePlace Module
open OAI.NumberTheory.ABC.Effective
open Alpoge.AbcStatement

namespace RH.NumberFieldAbc

/-- **The open step at fields with one infinite place**, at the bad points with
`exp(k³) (1 + log |disc F|)^θ ≤ ht x`. -/
def NFProbesOnePlace (θ : ℝ) : Prop :=
  ∀ (ε : ℝ) (s k : ℕ) (F : Type) [Field F] [NumberField F] (x : F),
    Fintype.card (InfinitePlace F) = 1 → IsBad ε s k F x →
    Real.exp ((k : ℝ) ^ 3) * (1 + Real.log |(discr F : ℝ)|) ^ θ ≤ ht x →
      ∃ H, ht x ≤ H ∧ ∀ P : Params, P.s = s → P.k = k → P.H = H → Nonempty (NFData P ε F)

/-- A field with one infinite place has degree `1` or `2`. -/
theorem finrank_of_card_eq_one (F : Type) [Field F] [NumberField F]
    (hF : Fintype.card (InfinitePlace F) = 1) : finrank ℚ F = 1 ∨ finrank ℚ F = 2 := by
  have h1 := card_eq_nrRealPlaces_add_nrComplexPlaces (K := F)
  have h2 := card_add_two_mul_card_eq_rank (K := F)
  omega

/-- An imaginary quadratic field has one infinite place. -/
theorem card_eq_one_of_imagQuadratic (F : Type) [Field F] [NumberField F]
    (h2 : finrank ℚ F = 2) (hc : IsTotallyComplex F) : Fintype.card (InfinitePlace F) = 1 := by
  have h0 : nrRealPlaces F = 0 := nrRealPlaces_eq_zero_iff.mpr hc
  have h1 := card_eq_nrRealPlaces_add_nrComplexPlaces (K := F)
  have h3 := card_add_two_mul_card_eq_rank (K := F)
  omega

theorem noCaseAtPow_of_probes {θ : ℝ} (h : NFProbesOnePlace θ) {F : Type} [Field F] [NumberField F]
    (hF : Fintype.card (InfinitePlace F) = 1) (x : F) : NoCaseAtPow θ x := by
  intro ε s k hb hd
  obtain ⟨H, hH, hdata⟩ := h ε s k F x hF hb hd
  refine ⟨H, hH, fun P hs hk hHP => ?_⟩
  obtain ⟨D⟩ := hdata P hs hk hHP
  obtain ⟨ex⟩ := exampleOfData Line.nonvanishing witt_lift_primes hb.εpos hb.εle (hs ▸ hb.init) D
  exact one_target P F ex

/-- The relative inequality with `(1 + log |disc F|)^θ`, uniformly over all fields with one infinite place, from
`NFProbesOnePlace θ`. -/
theorem relativeAbc_onePlace_pow_of_probes (θ : ℝ) (hθ : 1 ≤ θ) (h : NFProbesOnePlace θ) :
    ∀ ε > 0, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F],
      Fintype.card (InfinitePlace F) = 1 → ∀ x : F, x ≠ 0 → x ≠ 1 →
        ht x ≤ (1 + ε) * logarithmicRadical x + A * (1 + Real.log |(discr F : ℝ)|) ^ θ := by
  intro ε hε
  obtain ⟨A₁, hA₁⟩ := relativeInequality_at_point_pow ε hε θ hθ 1
  obtain ⟨A₂, hA₂⟩ := relativeInequality_at_point_pow ε hε θ hθ 2
  refine ⟨max A₁ A₂, fun F _ _ hF x hx0 hx1 => ?_⟩
  have hL : 0 ≤ (1 + Real.log |(discr F : ℝ)|) ^ θ :=
    Real.rpow_nonneg (by linarith [log_abs_discr_nonneg F]) θ
  have hx := noCaseAtPow_of_probes h hF x
  rcases finrank_of_card_eq_one F hF with hd | hd
  · refine (hA₁ F hd x hx0 hx1 hx).trans ?_
    gcongr
    exact le_max_left _ _
  · refine (hA₂ F hd x hx0 hx1 hx).trans ?_
    gcongr
    exact le_max_right _ _

/-- The relative inequality with `(1 + log |disc F|)^θ`, uniformly over imaginary quadratic fields. -/
theorem relativeAbc_imagQuadratic_pow_of_probes (θ : ℝ) (hθ : 1 ≤ θ) (h : NFProbesOnePlace θ) :
    ∀ ε > 0, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → IsTotallyComplex F →
      ∀ x : F, x ≠ 0 → x ≠ 1 →
        ht x ≤ (1 + ε) * logarithmicRadical x + A * (1 + Real.log |(discr F : ℝ)|) ^ θ := by
  intro ε hε
  obtain ⟨A, hA⟩ := relativeAbc_onePlace_pow_of_probes θ hθ h ε hε
  exact ⟨A, fun F _ _ h2 hc x => hA F (card_eq_one_of_imagQuadratic F h2 hc) x⟩

/-- The linear statement over all fields with one infinite place, from `NFProbesOnePlace 1`. -/
theorem relativeAbc_onePlace_of_probes (h : NFProbesOnePlace 1) :
    ∀ ε > 0, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F],
      Fintype.card (InfinitePlace F) = 1 → ∀ x : F, x ≠ 0 → x ≠ 1 →
        ht x ≤ (1 + ε) * logarithmicRadical x + A * (1 + Real.log |(discr F : ℝ)|) := by
  intro ε hε
  obtain ⟨A, hA⟩ := relativeAbc_onePlace_pow_of_probes 1 le_rfl h ε hε
  refine ⟨A, fun F _ _ hF x hx0 hx1 => ?_⟩
  have := hA F hF x hx0 hx1
  rwa [Real.rpow_one] at this

/-- **The relative inequality uniformly over imaginary quadratic fields** (the linear statement), from
`NFProbesOnePlace 1`. -/
theorem relativeAbc_imagQuadratic_of_probes (h : NFProbesOnePlace 1) :
    ∀ ε > 0, ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = 2 → IsTotallyComplex F →
      ∀ x : F, x ≠ 0 → x ≠ 1 →
        ht x ≤ (1 + ε) * logarithmicRadical x + A * (1 + Real.log |(discr F : ℝ)|) := by
  intro ε hε
  obtain ⟨A, hA⟩ := relativeAbc_onePlace_of_probes h ε hε
  exact ⟨A, fun F _ _ h2 hc x => hA F (card_eq_one_of_imagQuadratic F h2 hc) x⟩

/-- `NFProbes` at the degrees `≤ 2` gives the open step at one infinite place, at every `θ`. -/
theorem probesOnePlace_of_probes {θ : ℝ} (h : NFProbes (· ≤ 2)) : NFProbesOnePlace θ := by
  intro ε s k F _ _ x hF hb _
  have hd : finrank ℚ F ≤ 2 := by rcases finrank_of_card_eq_one F hF with h1 | h1 <;> omega
  exact h ε s k F x hd hb

end RH.NumberFieldAbc

#print axioms RH.NumberFieldAbc.relativeAbc_onePlace_pow_of_probes
#print axioms RH.NumberFieldAbc.relativeAbc_imagQuadratic_pow_of_probes
#print axioms RH.NumberFieldAbc.relativeAbc_imagQuadratic_of_probes
#print axioms RH.NumberFieldAbc.relativeAbc_onePlace_of_probes
