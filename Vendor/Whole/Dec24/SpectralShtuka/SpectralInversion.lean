import Vendor.Whole.Dec24.SpectralShtuka.SpectralShtuka
import Vendor.Whole.Dec24.InversionPath.ArithJoin
import OAI.NumberTheory.Beal.Cyclic.Global

/-!
# SpectralInversion: Beal's inverse-stable ratio sets are the inversion path's holes

OpenAI's Beal height bound `OAI.NumberTheory.Beal.Cyclic.Global` asks its finite set `R` of ratios to be
`inverseStable w R`: an embedding fixing the shape's root `w` keeps `R`, one moving it sends `R` to the inverses of `R`;
and every ratio is `≠ 0, ±1`. The inversion path (`RH.InversionPath`) has the hole of a Hecke value `a` at `q`: two
complex horizons `(√q/2) e^{±iθ}`, exchanged by the inversion `r ↦ (√q/2)²/r` and by complex conjugation
(`matter_inversion`, `matter_conj`). This file joins the two (Tom: "so chase it futher we have this").

* **The ratio of a Satake pair.** For `α + β = a`, `αβ = q` (`a, q ∈ ℤ`) in any field, every ring endomorphism fixes or
  exchanges `α` and `β` (`satake_perm`), so `{α/β, β/α}` is carried into itself and is closed under inversion, hence
  inverse-stable for every `w` (`inverseStable_of_closed`, `satake_inverseStable`); it avoids `0` and `±1` exactly when
  `q ≠ 0`, `a ≠ 0` and `a² ≠ 4q` (`satake_admissible`). A pair exists in `ℚ̄` for every `a`, `q` (`exists_satake`), and
  unions of inverse-stable sets are inverse-stable (`inverseStable_union`).
* **The Frey curve.** At a prime `p` of good reduction with `p ∤ a_p`, the Frey curve's Satake ratios are an admissible
  inverse-stable set for Beal's bound (`frey_ratios`), from `a_p² < 4p` (`RH.FreyStitch.freyAB_matter`).
* **The hole.** In `ℂ` the doubled horizons are the Satake pair (`matter_satake`); the inversion carries the horizon
  ratio to its inverse (`matter_ratio_inversion`), and so does complex conjugation, which moves `i`, the root of Beal's
  square shape (`matter_ratio_conj`, `conj_I_ne`): Beal's branch "`σ w ≠ w` ⇒ `(σ t)⁻¹ ∈ R`" is the hole's inversion.
  Every ring endomorphism of `ℂ` fixes or inverts the ratio (`matter_ratio_perm`).
-/

set_option autoImplicit false

namespace RH.SpectralShtuka

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic RH.InversionPath RH.FreyStitch Complex ComplexConjugate

/-! ## 9. Satake ratios are inverse-stable -/

section Satake

/-- A ratio set carried into itself by every embedding and closed under inversion is inverse-stable for every `w`. -/
theorem inverseStable_of_closed (w : Qbar) (R : Finset Qbar) (hσ : ∀ t ∈ R, ∀ σ : Qbar →+* Qbar, σ t ∈ R)
    (hinv : ∀ t ∈ R, t⁻¹ ∈ R) : inverseStable w R :=
  fun t ht σ => ⟨fun _ => hσ t ht σ, fun _ => hinv _ (hσ t ht σ)⟩

/-- **The union of inverse-stable sets is inverse-stable.** -/
theorem inverseStable_union {w : Qbar} {R R' : Finset Qbar} (h : inverseStable w R) (h' : inverseStable w R') :
    inverseStable w (R ∪ R') := by
  classical
  intro t ht σ
  rcases Finset.mem_union.1 ht with ht | ht
  · exact ⟨fun hw => Finset.mem_union_left _ ((h t ht σ).1 hw), fun hw => Finset.mem_union_left _ ((h t ht σ).2 hw)⟩
  · exact ⟨fun hw => Finset.mem_union_right _ ((h' t ht σ).1 hw),
      fun hw => Finset.mem_union_right _ ((h' t ht σ).2 hw)⟩

/-- **A ring endomorphism fixes or exchanges a Satake pair**: `α + β = a`, `αβ = q` with `a, q ∈ ℤ`. -/
theorem satake_perm {K : Type*} [Field K] {a q : ℤ} {α β : K} (hs : α + β = a) (hp : α * β = q) (σ : K →+* K) :
    (σ α = α ∧ σ β = β) ∨ (σ α = β ∧ σ β = α) := by
  have hs' : σ α + σ β = a := by rw [← map_add, hs, map_intCast]
  have hp' : σ α * σ β = q := by rw [← map_mul, hp, map_intCast]
  have hq : (σ α - α) * (σ α - β) = 0 := by
    linear_combination (-(σ α)) * hs + hp + (σ α) * hs' - hp'
  rcases mul_eq_zero.1 hq with h | h
  · left
    have h1 : σ α = α := sub_eq_zero.1 h
    exact ⟨h1, by linear_combination hs' - hs - h1⟩
  · right
    have h1 : σ α = β := sub_eq_zero.1 h
    exact ⟨h1, by linear_combination hs' - hs - h1⟩

/-- **The Satake ratios are inverse-stable for every `w`.** -/
theorem satake_inverseStable (w : Qbar) {a q : ℤ} {α β : Qbar} (hs : α + β = a) (hp : α * β = q) :
    inverseStable w {α / β, β / α} := by
  classical
  refine inverseStable_of_closed w _ ?_ ?_
  · intro t ht σ
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    rcases satake_perm hs hp σ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ht with rfl | rfl <;>
      simp [map_div₀, h1, h2]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    rcases ht with rfl | rfl <;> simp [inv_div]

/-- **The Satake ratios avoid `0` and `±1`** when `q ≠ 0`, `a ≠ 0` and `a² ≠ 4q`. -/
theorem satake_admissible {a q : ℤ} {α β : Qbar} (hs : α + β = a) (hp : α * β = q) (hq : q ≠ 0) (ha : a ≠ 0)
    (hd : a ^ 2 ≠ 4 * q) : ∀ t ∈ ({α / β, β / α} : Finset Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
  have hαβ : α * β ≠ 0 := by rw [hp]; exact_mod_cast hq
  have hα : α ≠ 0 := left_ne_zero_of_mul hαβ
  have hβ : β ≠ 0 := right_ne_zero_of_mul hαβ
  have hne : α ≠ β := by
    intro h
    apply hd
    have : ((a : Qbar)) ^ 2 = 4 * (q : Qbar) := by rw [← hs, ← hp, h]; ring
    exact_mod_cast this
  have hneg : α ≠ -β := by
    intro h
    apply ha
    have : (a : Qbar) = 0 := by rw [← hs, h]; ring
    exact_mod_cast this
  intro t ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · refine ⟨div_ne_zero hα hβ, fun h => hne ((div_eq_one_iff_eq hβ).1 h), fun h => hneg ?_⟩
    rw [div_eq_iff hβ] at h
    rw [h]; ring
  · refine ⟨div_ne_zero hβ hα, fun h => hne ((div_eq_one_iff_eq hα).1 h).symm, fun h => hneg ?_⟩
    rw [div_eq_iff hα] at h
    linear_combination h

/-- **A Satake pair exists in `ℚ̄`** for every `a` and `q`. -/
theorem exists_satake (a q : ℤ) : ∃ α β : Qbar, α + β = a ∧ α * β = q := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self ((a : Qbar) ^ 2 - 4 * q)
  refine ⟨((a : Qbar) + s) / 2, ((a : Qbar) - s) / 2, by ring, ?_⟩
  linear_combination (1 / 4 : Qbar) * hs

end Satake

/-! ## 10. The Frey curve's ratios on Beal's bound -/

section Frey

/-- **The Frey curve's Satake ratios are an admissible inverse-stable set.** At a prime `p` where the Frey curve of
`A`, `B` is elliptic and `p ∤ a_p`, a Satake pair of `a_p` at `p` has ratios inverse-stable for every `w` and avoiding
`0`, `±1`: an admissible ratio set of Beal's `Cyclic.Global`. -/
theorem frey_ratios {p : ℕ} [Fact p.Prime] (A B : ℤ) [(freyAB (A : ZMod p) (B : ZMod p)).IsElliptic]
    (hord : ¬ (p : ℤ) ∣ (freyAB A B).apOfModel p) (w : Qbar) :
    ∃ α β : Qbar, α + β = ((freyAB A B).apOfModel p : ℤ) ∧ α * β = ((p : ℤ) : Qbar) ∧
      inverseStable w {α / β, β / α} ∧ ∀ t ∈ ({α / β, β / α} : Finset Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 := by
  obtain ⟨α, β, hs, hp⟩ := exists_satake ((freyAB A B).apOfModel p) p
  have hlt := (freyAB_matter (p := p) A B).1
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have ha : (freyAB A B).apOfModel p ≠ 0 := fun h => hord (h ▸ dvd_zero _)
  exact ⟨α, β, hs, hp, satake_inverseStable w hs hp, satake_admissible hs hp hp0 ha hlt.ne⟩

end Frey

/-! ## 11. The hole's inversion is Beal's moving branch -/

section Hole

/-- `i`, the root of Beal's square shape (`w² + 1 = 0`), is moved by complex conjugation. -/
theorem conj_I_ne : conj I ≠ I := by
  rw [Complex.conj_I]
  intro h
  have := congrArg Complex.im h
  norm_num at this

/-- `matterRp ≠ 0`. -/
theorem matterRp_ne_zero (a : ℤ) {q : ℕ} (hq : 0 < q) : matterRp a q ≠ 0 := by
  have h : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.2 (by exact_mod_cast hq)
  exact mul_ne_zero (div_ne_zero (by exact_mod_cast h.ne') two_ne_zero) (Complex.exp_ne_zero _)

/-- `matterRm ≠ 0`. -/
theorem matterRm_ne_zero (a : ℤ) {q : ℕ} (hq : 0 < q) : matterRm a q ≠ 0 := by
  have h : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.2 (by exact_mod_cast hq)
  exact mul_ne_zero (div_ne_zero (by exact_mod_cast h.ne') two_ne_zero) (Complex.exp_ne_zero _)

/-- **The doubled horizons are the Satake pair**: `2r₊ + 2r₋ = a`, `2r₊ · 2r₋ = q`. -/
theorem matter_satake {a : ℤ} {q : ℕ} (hq : 0 < q) (hram : (a : ℝ) ^ 2 ≤ 4 * q) :
    2 * matterRp a q + 2 * matterRm a q = a ∧ 2 * matterRp a q * (2 * matterRm a q) = (q : ℤ) := by
  obtain ⟨-, -, h3, -⟩ := matter_inversion hq hram
  have hsq : ((Real.sqrt q : ℂ)) ^ 2 = q := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q)]; simp
  refine ⟨?_, ?_⟩
  · have h := RH.PhaseIndependence.satake_add hq hram
    unfold matterRp matterRm
    linear_combination h
  · rw [div_eq_iff (matterRp_ne_zero a hq)] at h3
    push_cast
    linear_combination (-4 : ℂ) * h3 + hsq

/-- **The inversion carries the horizon ratio to its inverse.** -/
theorem matter_ratio_inversion {a : ℤ} {q : ℕ} (hq : 0 < q) (hram : (a : ℝ) ^ 2 ≤ 4 * q) :
    (((Real.sqrt q : ℂ) / 2) ^ 2 / matterRp a q) / (((Real.sqrt q : ℂ) / 2) ^ 2 / matterRm a q) =
      (matterRp a q / matterRm a q)⁻¹ := by
  obtain ⟨-, -, h3, h4⟩ := matter_inversion hq hram
  rw [h3, h4, inv_div]

/-- **Complex conjugation carries the horizon ratio to its inverse**: on the hole, conjugation, which moves the shape's
root `i`, acts as the inversion. -/
theorem matter_ratio_conj (a : ℤ) (q : ℕ) : conj (matterRp a q / matterRm a q) = (matterRp a q / matterRm a q)⁻¹ := by
  have h1 := matter_conj a q
  have h2 : conj (matterRm a q) = matterRp a q := by rw [← h1, Complex.conj_conj]
  rw [map_div₀, h1, h2, inv_div]

/-- **Every ring endomorphism of `ℂ` fixes or inverts the horizon ratio**: the hole's ratio set
`{r₊/r₋, r₋/r₊}` is carried into itself, Beal's inverse-stability in `ℂ`. -/
theorem matter_ratio_perm {a : ℤ} {q : ℕ} (hq : 0 < q) (hram : (a : ℝ) ^ 2 ≤ 4 * q) (σ : ℂ →+* ℂ) :
    σ (matterRp a q / matterRm a q) = matterRp a q / matterRm a q ∨
      σ (matterRp a q / matterRm a q) = (matterRp a q / matterRm a q)⁻¹ := by
  obtain ⟨hs, hp⟩ := matter_satake hq hram
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hr : matterRp a q / matterRm a q = (2 * matterRp a q) / (2 * matterRm a q) := by
    rw [mul_div_mul_left _ _ h2]
  rw [hr]
  rcases satake_perm hs hp σ with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · left; rw [map_div₀, e1, e2]
  · right; rw [map_div₀, e1, e2, inv_div]

end Hole

end RH.SpectralShtuka
