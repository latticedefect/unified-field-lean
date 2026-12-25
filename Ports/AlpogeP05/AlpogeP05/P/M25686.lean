module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M25686.lean`, readable `P/AbcPolynomialMethod/GradedOperatorSlices/StabKeep.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M61352  -- PORT: their `P.M61352`
public import AlpogeP05.Backport.GCongr  -- PORT: their pin's `gcongr` attribute on `Nat.pow_le_pow_right` (AlpogeP05/Backport/GCongr.lean)

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

noncomputable section
namespace w357961.w560388.w779380
open w357961.w080701
variable {K : Type} [Field K] {M : w322504.{0} K}

section Over
variable {Z Z' : Type} {L : Z → w816164 M} {L' : Z' → w816164 M} {φ φ' : v879065 M}

def Over (L : Z → w816164 M) (φ : v879065 M) : Prop := ∀ ψ, (∀ z, (L z).w697109 ψ) → Commute ψ φ

theorem Over.v688623 (z : Z) (f : ℝ → K) : Over L ((L z).v688623 f) := fun _ h => (h z f).symm
theorem Over.mul (h : Over L φ) (h' : Over L φ') : Over L (φ * φ') := fun ψ hψ => (h ψ hψ).mul_right (h' ψ hψ)
theorem Over.v308409 {u : (v879065 M)ˣ} (h : Over L u.1) : Over L u⁻¹.1 := fun ψ hψ => (h ψ hψ).units_inv_right

theorem Over.v796371 (keep : ∀ z z', (L z).w746031 (L' z').up ∧ (L z).w746031 (L' z').w807418) (h : Over L φ)
    (h' : Over L' φ') : Commute φ φ' :=
  h' φ fun z' f => h _ fun z => w816164.w961386 (keep z z').1 (keep z z').2 f
end Over

section w696799
variable {p n D : ℕ} [Fact p.Prime] {L : ZMod (p ^ n) → w816164 M} {c c' : ℝ}

-- PORT: their `_root_.w357961.` is the top-level framework namespace, here `AlpogeP05.w357961`
theorem _root_.AlpogeP05.w357961.w560388.w891323.over (u : w891323 L D c) (ξ : WittVector p K) : Over L (u.U ξ).1 :=
  fun ψ h => (u.w067924 ψ h).1 ξ

-- PORT: their `_root_.w357961.` is the top-level framework namespace, here `AlpogeP05.w357961`
theorem _root_.AlpogeP05.w357961.w560388.w891323.w809559 (u : w891323 L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).w911999 T) : Stab (u.U ξ).1 T := ((u.w006465 T h).1 ξ).1

-- PORT: their `_root_.w357961.` is the top-level framework namespace, here `AlpogeP05.w357961`
theorem _root_.AlpogeP05.w357961.w560388.w891323.w881769 (u : w891323 L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).w911999 T) : Stab (u.U ξ)⁻¹.1 T := ((u.w006465 T h).1 ξ).2

-- PORT: their `_root_.w357961.` is the top-level framework namespace, here `AlpogeP05.w357961`
def _root_.AlpogeP05.w357961.w560388.w891323.mono (u : w891323 L D c) (h : c ≤ c') : w891323 L D c' :=
  { u with
    w692588 := fun ξ ε => (u.w692588 ξ ε).mono (by gcongr)
    pt := fun z => (u.pt z).mono (by gcongr) }
end w696799

theorem w839227 {φ e : v879065 M} (he : e * e = e) (h : Stab φ (v825352 e)) (h' : Stab φ (v825352 (1 - e))) :
    Commute φ e := by
  have h₁ : e * (φ * e) = φ * e := (w210015 he).1 ((w613999 φ e).trans_le h)
  have h₂ : (1 - e) * (φ * (1 - e)) = φ * (1 - e) :=
    (w210015 (IsIdempotentElem.one_sub he)).1 ((w613999 φ _).trans_le h')
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm

section Prod
variable {σ : Type}

theorem w624607 {A : Type} [Monoid A] {f g : σ → A} (h : ∀ β β', β ≠ β' → Commute (g β) (f β'))
    {l : List σ} (hl : l.Nodup) : (l.map fun β => f β * g β).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have w067924 : Commute (g β) (l.map f).prod := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      exact h β β' fun e => hβ (e ▸ hβ')
    simp only [List.map_cons, List.prod_cons, ih hl]
    rw [mul_assoc, ← mul_assoc (g β), w067924.eq, mul_assoc, mul_assoc]

theorem w742442 {f : σ → v879065 M} {S : M.Sub Unit} (h : ∀ β, Stab (f β) S) (l : List σ) :
    Stab (l.map f).prod S := by
  induction l with
  | nil => exact .v122109 S
  | cons β l ih => exact (h β).mul ih

theorem w940374 {f : σ → v879065 M} {x : M.F} {c : ℝ} (h : ∀ β, w633124 (f β) x x c) (l : List σ) :
    w633124 (l.map f).prod x x (l.length * c) := by
  induction l with
  | nil => simpa using w633124.w480367 fun a => Stab.v122109 (x.step a)
  | cons β l ih => simpa [add_mul, add_comm] using (h β).mul ih

variable [Fintype σ]

def w836132 {A : Type} [Monoid A] (f : σ → A) : A := (Finset.univ.toList.map f).prod

theorem w242503 {A : Type} [Monoid A] : w836132 (fun _ : σ => (1 : A)) = 1 := by simp [w836132]

variable {Z : σ → Type} {L : ∀ β, Z β → w816164 M}
  (keep : ∀ β β', β ≠ β' → ∀ z z', (L β z).w746031 (L β' z').up ∧ (L β z).w746031 (L β' z').w807418)
include keep

theorem w016867 {f g : σ → v879065 M} (hf : ∀ β, Over (L β) (f β)) (hg : ∀ β, Over (L β) (g β)) :
    w836132 f * w836132 g = w836132 fun β => f β * g β :=
  (w624607 (fun β β' h => (hg β).v796371 (keep β β' h) (hf β')) (Finset.nodup_toList _)).symm

def w763363 (u : σ → (v879065 M)ˣ) (hu : ∀ β, Over (L β) (u β).1) : (v879065 M)ˣ where
  val := w836132 fun β => (u β).1
  inv := w836132 fun β => (u β)⁻¹.1
  val_inv := by simp only [w016867 keep hu fun β => (hu β).v308409, Units.mul_inv, w242503]
  inv_val := by simp only [w016867 keep (fun β => (hu β).v308409) hu, Units.inv_mul, w242503]
end Prod

end w357961.w560388.w779380

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
