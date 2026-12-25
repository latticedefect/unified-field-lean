module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M27911.lean`, readable `P/Framework/GaussianModels/StepRankIntegrals/IntegralCongrAeOfForallGt.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M21999  -- PORT: their `P.M21999`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open MeasureTheory Filter Topology
noncomputable section
namespace w357961.w547288
universe u

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

private theorem w293479 (Z : A → Prop) (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    ∃ (v' : Matrix ρ κ ℤ) (a' : κ → Option ({a // ¬Z a} × ℝ)), ∀ (P : w322504.{u} ℚ) (y : A → P.F),
      (∀ a, Z a → y a = 0) → v747052.Sub.v814383 v (fun k => (a k).elim ⊤ (w137331 y)) =
        w104239 v' fun k => (a' k).elim ⊤ (w137331 fun a => y a.1) := by
  classical
  obtain ⟨w, hw⟩ := w622185.{u} v
  refine ⟨fun j k => if ∃ p ∈ a k, Z p.1 ∧ 0 < p.2 then 0 else w j k,
    fun k => (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2), fun P y hy => ?_⟩
  rw [hw, ← w828466]
  refine iSup_congr fun k => ?_
  beta_reduce
  rcases a k with _ | ⟨x, b⟩
  · simp
  by_cases hx : Z x
  · rcases le_or_gt b 0 with hb | hb
    · simp [hx, hb, hb.not_gt, w137331, hy x hx, w560912.w767154]
    · simp only [hx, hb, hb.not_ge, w137331, hy x hx, w560912.w767154, Option.elim_some, Option.mem_def,
        Option.some.injEq, exists_eq_left', and_self, ite_true, ite_false, Int.cast_zero, v747052.Sub.v345744,
        v747052.Sub.v985778]
      exact (v747052.Sub.w679744 _).symm
  · simp [hx, w137331]

theorem w654428 {I : Type*} (l : Filter I) (M : I → w322504.{u} ℚ) (hM : ∀ i, (M i).v296260 = 1)
    (y : ∀ i, A → (M i).F) (N : w322504.{u} ℚ) (hN : N.v296260 = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (w173738 : ∀ a, ¬Z a → ∀ b, (z a).v008408 {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      w803745 v → Tendsto (fun i => w083718 v (fun k => y i (a k)) β) l (𝓝 (w083718 v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => w322504.w553964 (M := M i) (v747052.Sub.v814383 v fun k => (a k).elim ⊤ (w137331 (y i)))) l
      (𝓝 (w322504.w553964 (M := N) (v747052.Sub.v814383 v fun k => (a k).elim ⊤ (w137331 z)))) := by
  obtain ⟨v', a', e⟩ := w293479.{u} Z v a
  rw [e N z hz]
  refine (w887277 (A := {a // ¬Z a}) l M hM (fun i a => y i a.1) N hN (fun a => z a.1)
    (fun a => w173738 a.1 a.2) (fun w c β hw => ?_) v' a').congr fun i => by rw [e (M i) (y i) (hy i)]
  have read : ∀ {P : w322504.{u} ℚ} (x : A → P.F), x a₀ = 0 →
      (fun k => (c k).elim 0 fun a => x a.1) = fun k => x ((c k).elim a₀ Subtype.val) := fun x hx =>
    funext fun k => by cases c k <;> simp [hx]
  rw [read z (hz a₀ h₀)]
  exact (h w _ β hw).congr fun i => by rw [read (y i) (hy i a₀ h₀)]

theorem w498769 {K : Type} [Field K] {M N : w322504.{u} K} {φ : M.tov747052.Hom N.tov747052} (hφ : w322504.w289513 φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    w083718 v (fun k => w322504.w842033 φ (hφ Unit) (y k)) β = w083718 v y β := by
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [w704412, w828466, v747052.Sub.v814383, w322504.w829031, ← φ.w294839, ← φ.w710231, hφ ρ]

end w357961.w547288

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
