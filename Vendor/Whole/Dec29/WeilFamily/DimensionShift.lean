import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Degree one from degree zero, by dimension shifting

Tom, 2026-12-29: "build the universal curve for tau too".

The algebra behind the Frobenius equivariance of proper base change in degree one
(`StalkLevelExt`, `StalkBaseChange.lean`). Embed the coefficient sheaf `F` into an injective `I`
with quotient `Q`. On the stalk side `R¹f_* I = 0`, so `(R¹f_* F)_ȳ` is the cokernel of
`(f_* I)_ȳ → (f_* Q)_ȳ`; on the fibre side the connecting map `δ : H⁰(Q|) → H¹(F|)` has kernel the
image of `H⁰(I|)`, but need not be onto (the restriction of `I` to the fibre is not injective). A
degree-zero comparison `c₀, c₁` (onto on `I`, one-to-one on `Q`) then induces a one-to-one
`c : (R¹f_* F)_ȳ → H¹(F|)`, and any endomorphisms compatible in degree zero and with `δ` are
compatible through `c`. When the two sides are finite of the same order, `c` is a bijection.

* **`exists_degreeOne_comparison`**: the induced `c` with `c ∘ d = δ ∘ c₁`, one-to-one.
* **`degreeOne_comparison_comm`**: `c` intertwines the endomorphisms.
* **`exists_degreeOne_addEquiv`**: with `#T = #B₂` finite, an additive bijection `T ≃+ B₂`
  intertwining the endomorphisms.
-/

set_option autoImplicit false

namespace RH.WeilFamily

section DimensionShift

variable {A₀ A₁ T B₀ B₁ B₂ : Type*} [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup T]
  [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup B₂]
  (α : A₀ →+ A₁) (d : A₁ →+ T) (α' : B₀ →+ B₁) (δ : B₁ →+ B₂) (c₀ : A₀ →+ B₀) (c₁ : A₁ →+ B₁)

/-- **Degree one from degree zero.** For `A₀ → A₁ → T → 0` exact (`d` onto, `ker d = im α`), `B₀ → B₁ → B₂`
exact at `B₁`, and a map `c₀, c₁` of the first two terms with `c₀` onto and `c₁` one-to-one, there is a
one-to-one `c : T → B₂` with `c ∘ d = δ ∘ c₁`. -/
theorem exists_degreeOne_comparison (hd : Function.Surjective d) (hdα : ∀ x, d (α x) = 0)
    (hker : ∀ x, d x = 0 → ∃ a, α a = x) (hδα : ∀ x, δ (α' x) = 0)
    (hker' : ∀ x, δ x = 0 → ∃ b, α' b = x) (hc : ∀ x, c₁ (α x) = α' (c₀ x))
    (hc₀ : Function.Surjective c₀) (hc₁ : Function.Injective c₁) :
    ∃ c : T →+ B₂, (∀ x, c (d x) = δ (c₁ x)) ∧ Function.Injective c := by
  have hle : d.ker ≤ (δ.comp c₁).ker := fun x hx => by
    obtain ⟨a, rfl⟩ := hker x hx
    show δ (c₁ (α a)) = 0
    rw [hc, hδα]
  let e := QuotientAddGroup.quotientKerEquivOfSurjective d hd
  let L := QuotientAddGroup.lift d.ker (δ.comp c₁) hle
  refine ⟨L.comp e.symm.toAddMonoidHom, fun x => ?_, fun s t hst => ?_⟩
  · have : e.symm (d x) = (x : A₁ ⧸ d.ker) := e.symm_apply_eq.2 rfl
    show L (e.symm (d x)) = δ (c₁ x)
    rw [this]
    rfl
  · obtain ⟨x, rfl⟩ := hd s
    obtain ⟨z, rfl⟩ := hd t
    have hx : e.symm (d x) = (x : A₁ ⧸ d.ker) := e.symm_apply_eq.2 rfl
    have hz : e.symm (d z) = (z : A₁ ⧸ d.ker) := e.symm_apply_eq.2 rfl
    change L (e.symm (d x)) = L (e.symm (d z)) at hst
    rw [hx, hz] at hst
    change δ (c₁ x) = δ (c₁ z) at hst
    have h0 : δ (c₁ (x - z)) = 0 := by rw [map_sub, map_sub, hst, sub_self]
    obtain ⟨b, hb⟩ := hker' _ h0
    obtain ⟨a, rfl⟩ := hc₀ b
    have : α a = x - z := hc₁ ((hc a).trans hb)
    have h1 : d (x - z) = 0 := by rw [← this, hdα]
    rw [map_sub, sub_eq_zero] at h1
    exact h1

/-- **The induced map intertwines the endomorphisms**: if `d ∘ ψ₁ = ψ ∘ d`, `c₁ ∘ ψ₁ = Φ₁ ∘ c₁` and
`δ ∘ Φ₁ = Φ ∘ δ`, then `c ∘ ψ = Φ ∘ c` for every `c` with `c ∘ d = δ ∘ c₁` (`d` onto). -/
theorem degreeOne_comparison_comm (hd : Function.Surjective d) (c : T →+ B₂)
    (hcd : ∀ x, c (d x) = δ (c₁ x)) (ψ₁ : A₁ →+ A₁) (ψ : T →+ T) (Φ₁ : B₁ →+ B₁) (Φ : B₂ →+ B₂)
    (hψ : ∀ x, d (ψ₁ x) = ψ (d x)) (hc₁ψ : ∀ x, c₁ (ψ₁ x) = Φ₁ (c₁ x))
    (hδΦ : ∀ x, δ (Φ₁ x) = Φ (δ x)) (t : T) : c (ψ t) = Φ (c t) := by
  obtain ⟨x, rfl⟩ := hd t
  rw [← hψ, hcd, hc₁ψ, hδΦ, hcd]

/-- **Degree one from degree zero, as a bijection.** With the data of `exists_degreeOne_comparison` and
`T`, `B₂` finite of the same order, there is an additive bijection `T ≃+ B₂` carrying `ψ` to `Φ`, for any
endomorphisms compatible in degree zero and with `δ`. -/
theorem exists_degreeOne_addEquiv [Finite B₂] (hd : Function.Surjective d) (hdα : ∀ x, d (α x) = 0)
    (hker : ∀ x, d x = 0 → ∃ a, α a = x) (hδα : ∀ x, δ (α' x) = 0)
    (hker' : ∀ x, δ x = 0 → ∃ b, α' b = x) (hc : ∀ x, c₁ (α x) = α' (c₀ x))
    (hc₀ : Function.Surjective c₀) (hc₁ : Function.Injective c₁) (hcard : Nat.card T = Nat.card B₂)
    (ψ₁ : A₁ →+ A₁) (ψ : T →+ T) (Φ₁ : B₁ →+ B₁) (Φ : B₂ →+ B₂)
    (hψ : ∀ x, d (ψ₁ x) = ψ (d x)) (hc₁ψ : ∀ x, c₁ (ψ₁ x) = Φ₁ (c₁ x))
    (hδΦ : ∀ x, δ (Φ₁ x) = Φ (δ x)) :
    ∃ e : T ≃+ B₂, ∀ t, e (ψ t) = Φ (e t) := by
  obtain ⟨c, hcd, hinj⟩ := exists_degreeOne_comparison α d α' δ c₀ c₁ hd hdα hker hδα hker' hc hc₀ hc₁
  have hT : Finite T := Finite.of_injective c hinj
  have hbij : Function.Bijective c := by
    refine ⟨hinj, ?_⟩
    have := (Function.Injective.bijective_of_nat_card_le hinj hcard.ge)
    exact this.2
  exact ⟨AddEquiv.ofBijective c hbij,
    degreeOne_comparison_comm d δ c₁ hd c hcd ψ₁ ψ Φ₁ Φ hψ hc₁ψ hδΦ⟩

end DimensionShift

end RH.WeilFamily
