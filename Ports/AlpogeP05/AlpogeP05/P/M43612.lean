module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M43612.lean`, readable `P/Framework/PointHyperplaneModels/ModelConstruction/SubgroupZModEq.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M48901  -- PORT: their `P.M48901`
import AlpogeP05.P.M23618  -- PORT: their `P.M23618`
import AlpogeP05.P.M95519  -- PORT: their `P.M95519`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w163986
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
open v287062 w830403

theorem w069798 {L : Type*} [w694147 L] {x y : w560912 L} (hx : x.v463997 = 0)
    (h : ∀ t, 0 ≤ w530770 (w560912.v777704 (y.step t)) x) : 0 ≤ w530770 y x := by
  rw [w560912.w447700]
  exact integral_nonneg fun t => by simpa only [hx, ite_self, sub_zero, Pi.zero_apply] using h t

theorem w329430 (Q : w960669 a) (i : w024512 a b) : ∃ Q' : w960669 b, ∀ v, Q'.F v = i.w392085 (Q.F v) :=
  ⟨{ F v := i.w392085 (Q.F v)
     w062493 g d hd := by rw [← i.w861383, Q.w062493 g d hd]
     w306921 c d hc := by rw [Q.w306921 c d hc]
     mean := (w028751 _ _ _).trans Q.mean
     w365569 := (w314965 _ _ _ _).trans Q.w365569
     w357752 := by simp only [w024512.w392085, ← w127528, Q.w357752] }, fun _ => rfl⟩

theorem w021577 {v : v954643 p} {ψ : w042895 p} (w573381 : w864331 p 1 v = 0) (hψ : w736061 p ψ) (h : ψ v = 1) :
    ∃ g : w921064 p, g.1 (e p 0) = v ∧ w246182 g (w864331 p 0) = ψ ∧ w246182 g (w864331 p 1) = w864331 p 1 := by
  obtain ⟨g, hg⟩ := w921064.w911203 ![v, e p 1 - ψ (e p 1) • v] ![ψ, w864331 p 1]
    (by simp [Fin.forall_fin_two, hψ, w689043]) (by simp [Fin.forall_fin_two, h, w573381])
  exact ⟨g, (hg 0).1, (hg 0).2, (hg 1).2⟩

theorem w642828 (X : v287062 a) {z : M.F} (hz : ∀ g, w246182 g (w864331 p 1) = w864331 p 1 → a.w392085 g z = z)
    (h : X.w628572 0 z) {v ψ} (w573381 : w864331 p 1 v = 0) (hψ : w736061 p ψ) (h' : ψ v ≠ 0) :
    w560912.w746031 (X.F v) (X.H ψ) z := by
  obtain ⟨g, h₀, h₁, h₂⟩ := w021577 (v := (ψ v)⁻¹ • v) (by simp [w573381]) hψ (by simp [h'])
  have := w471909 a g h
  rwa [hz g h₂, X.w062493 g _ (v107074 0), X.w985462 g _ (w689043 0), h₀, X.w306921 _ _ (inv_ne_zero h'),
    show w864331 p 0 ∘ₗ _ = ψ from h₁] at this

theorem w538923 (Q : w960669 a) (g : w921064 p) (hg : w246182 g (w864331 p 1) = w864331 p 1) :
    (a.comp (v918804 p)).w392085 g (Q.F (e p 1)) = Q.F (e p 1) := by
  rw [w696799.w936682, Q.w062493 _ _ (v107074 1), ← w601462, w610687 g (w689043 1), hg]

end w357961.w080701.w163986

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
