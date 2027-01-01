import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Analysis.Complex.Basic

/-!
# Pauli's exclusion principle: two kinds of identical particles, and one of them never shares a state

**In plain words.** Particles that cannot be told apart: if any two change places, the wave is the same up to a factor. That factor can only be `+1` for every exchange or `−1` for every exchange (`two_kinds`). With `−1`, the chance of two particles in one state is zero, whatever the state (`no_two_in_state`).

* `Same Ψ`, `Anti Ψ`: exchange changes nothing; exchange changes the sign.
* **`two_kinds`**: for any number of particles on any set of places, if each reordering multiplies the wave by a number, the wave is of one of the two kinds.
* `no_two_alike`, **`no_two_in_state`**: exclusion, for places and for every state.
* **`slater_ne_zero_iff`**: `n` particles of the second kind can have the states `φ₁ … φₙ` exactly if these are independent.

Which kind the electron is, is `Stable.lean`; what a warm world of them holds, `Warm.lean`; what a hole radiates of them, `Hole.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Pauli

open Finset Equiv Matrix

variable {X : Type*} {n : ℕ}

/-- Exchange changes nothing. -/
def Same (Ψ : (Fin n → X) → ℂ) : Prop := ∀ (σ : Perm (Fin n)) x, Ψ (x ∘ σ) = Ψ x

/-- Exchange of two particles changes the sign. -/
def Anti (Ψ : (Fin n → X) → ℂ) : Prop := ∀ (σ : Perm (Fin n)) x, Ψ (x ∘ σ) = ((Perm.sign σ : ℤ) : ℂ) * Ψ x

/-- **There are two kinds of identical particles and no third.** -/
theorem two_kinds {Ψ : (Fin n → X) → ℂ} (h0 : Ψ ≠ 0) (h : ∀ σ : Perm (Fin n), ∃ c : ℂ, ∀ x, Ψ (x ∘ σ) = c * Ψ x) : Same Ψ ∨ Anti Ψ := by
  choose c hc using h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  have hy : Ψ y ≠ 0 := hy
  have c1 : c 1 = 1 := by
    have := hc 1 y
    exact mul_right_cancel₀ hy (by rw [← this, one_mul]; rfl)
  have cm : ∀ σ τ, c (σ * τ) = c σ * c τ := fun σ τ => by
    have e1 := hc (σ * τ) y
    have e2 : Ψ (y ∘ ⇑(σ * τ)) = c τ * (c σ * Ψ y) := by rw [← hc σ y, ← hc τ]; rfl
    exact mul_right_cancel₀ hy (by rw [← e1, e2]; ring)
  let χ : Perm (Fin n) →* ℂ := ⟨⟨c, c1⟩, cm⟩
  have sq : ∀ i j, c (swap i j) * c (swap i j) = 1 := fun i j => by rw [← cm, swap_mul_self, c1]
  by_cases hs : ∃ i j, i ≠ j ∧ c (swap i j) ≠ 1
  · obtain ⟨i, j, hij, hne⟩ := hs
    have m1 : c (swap i j) = -1 := (mul_self_eq_one_iff.1 (sq i j)).resolve_left hne
    have all : ∀ k l, k ≠ l → c (swap k l) = -1 := fun k l hkl => by
      rw [← m1]; exact isConj_iff_eq.1 (χ.map_isConj (Perm.isConj_swap hkl hij))
    have sg : ∀ σ, c σ = ((Perm.sign σ : ℤ) : ℂ) := fun σ => by
      refine Perm.swap_induction_on σ (by simp [c1]) fun f x y hxy ih => ?_
      rw [cm, all x y hxy, ih, Perm.sign_mul, Perm.sign_swap hxy]; simp
    exact .inr fun σ x => by rw [hc, sg]
  · push Not at hs
    have sg : ∀ σ, c σ = 1 := fun σ => by
      refine Perm.swap_induction_on σ c1 fun f x y hxy ih => ?_
      rw [cm, hs x y hxy, ih, one_mul]
    exact .inl fun σ x => by rw [hc, sg, one_mul]

/-- **Exclusion**: the wave is zero where two particles are at one place, with one spin. -/
theorem no_two_alike {Ψ : (Fin n → X) → ℂ} (h : Anti Ψ) {x : Fin n → X} {i j : Fin n} (hij : i ≠ j) (hx : x i = x j) : Ψ x = 0 := by
  have e : x ∘ swap i j = x := by
    funext k
    by_cases h1 : k = i
    · subst h1; simp [hx]
    · by_cases h2 : k = j
      · subst h2; simp [hx]
      · simp [swap_apply_of_ne_of_ne h1 h2]
  have := h (swap i j) x
  rw [e, Perm.sign_swap hij] at this
  have t : Ψ x = -Ψ x := by simpa using this
  exact self_eq_neg.1 t

/-- **Exclusion, for every state**: the amplitude to find the particles `i` and `j` both in the state `φ`, whatever the others do, is zero. -/
theorem no_two_in_state [Fintype X] {Ψ : (Fin n → X) → ℂ} (h : Anti Ψ) {i j : Fin n} (hij : i ≠ j) (φ : X → ℂ) (x : Fin n → X) :
    ∑ a, ∑ b, star (φ a) * star (φ b) * Ψ (Function.update (Function.update x i a) j b) = 0 := by
  have e : ∀ a b, Ψ (Function.update (Function.update x i b) j a) = -Ψ (Function.update (Function.update x i a) j b) := fun a b => by
    have t : Function.update (Function.update x i a) j b ∘ swap i j = Function.update (Function.update x i b) j a := by
      funext k
      by_cases h1 : k = i
      · subst h1; simp [hij]
      · by_cases h2 : k = j
        · subst h2; simp [hij]
        · simp [swap_apply_of_ne_of_ne h1 h2, h1, h2]
    rw [← t, h, Perm.sign_swap hij]; simp
  refine self_eq_neg.1 ?_
  conv_lhs => rw [Finset.sum_comm]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [e]; ring

/-- `n` particles of the second kind in the states `φ` (Slater's determinant). -/
def slater (φ : Fin n → X → ℂ) (x : Fin n → X) : ℂ := (of fun i j => φ i (x j)).det

theorem slater_anti (φ : Fin n → X → ℂ) : Anti (slater φ) := fun σ x => by
  rw [slater, slater, ← det_permute' σ]; rfl

/-- Independent states take independent values at some `n` places. -/
theorem exists_places {φ : Fin n → X → ℂ} (h : LinearIndependent ℂ φ) : ∃ x : Fin n → X, slater φ x ≠ 0 := by
  have top : Submodule.span ℂ (Set.range fun (x : X) (i : Fin n) => φ i x) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hz⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have key : ∀ x, ∑ i, f (Pi.single i 1) * φ i x = 0 := fun x => by
      have : f (fun i => φ i x) = 0 := hz (Submodule.subset_span ⟨x, rfl⟩)
      rw [← this]
      conv_rhs => rw [← LinearMap.sum_single_apply (fun _ => ℂ) (fun i => φ i x), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (Pi.single i (φ i x) : Fin n → ℂ) = φ i x • Pi.single i 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, smul_eq_mul, mul_comm]
    have z := Fintype.linearIndependent_iff.1 h (fun i => f (Pi.single i 1)) (by funext x; simpa using key x)
    apply hf
    refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
    simpa using z i
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range fun (x : X) (i : Fin n) => φ i x)
  rw [top] at hspan
  let B := Module.Basis.mk hli (by rw [Subtype.range_coe, hspan])
  let e := B.indexEquiv (Pi.basisFun ℂ (Fin n))
  have q : ∀ j : Fin n, ∃ x : X, (fun i => φ i x) = ((e.symm j : b) : Fin n → ℂ) := fun j => hb (e.symm j).2
  choose x hx using q
  refine ⟨x, fun hz => ?_⟩
  obtain ⟨g, hg, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
  have li := Fintype.linearIndependent_iff.1 (hli.comp e.symm e.symm.injective) g (by
    funext i
    have := congrFun hv i
    simp only [mulVec, dotProduct, of_apply, Pi.zero_apply] at this
    rw [Finset.sum_apply, Pi.zero_apply, ← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := congrFun (hx j) i
    simp only [Function.comp, Pi.smul_apply, smul_eq_mul, ← this]; ring)
  exact hg (funext li)

/-- **Which states can be filled together**: exactly the independent ones. In particular no state twice. -/
theorem slater_ne_zero_iff (φ : Fin n → X → ℂ) : slater φ ≠ 0 ↔ LinearIndependent ℂ φ := by
  refine ⟨fun h => ?_, fun h hz => ?_⟩
  · by_contra hd
    obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hd
    refine h (funext fun x => ?_)
    refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨g, fun z => hi (congrFun z i), funext fun j => ?_⟩
    have := congrFun hg (x j)
    simpa [vecMul, dotProduct] using this
  · obtain ⟨x, hx⟩ := exists_places h
    exact hx (congrFun hz x)

theorem not_twice {φ : Fin n → X → ℂ} {i j : Fin n} (hij : i ≠ j) (h : φ i = φ j) : slater φ = 0 := by
  by_contra hz
  exact hij (((slater_ne_zero_iff φ).1 hz).injective h)

end RH.Pauli

#print axioms RH.Pauli.two_kinds
#print axioms RH.Pauli.no_two_in_state
#print axioms RH.Pauli.slater_ne_zero_iff
