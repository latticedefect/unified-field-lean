module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M52599.lean`, readable `P/Framework/PrimePowerFiltrations/StableGLAndDigitModels/SpanIdentity.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M41576  -- PORT: their `P.M41576`
public import AlpogeP05.P.M94857  -- PORT: their `P.M94857`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 w080701
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ τ : Type}

namespace w903466.w062227
variable {𝒦 : Set X} (h : w062227 𝒦)
include h
theorem w159539 {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (w573381 : ∀ i ∈ t, v i ∈ 𝒦) (e : ∀ z ∈ 𝒦, ∑ i ∈ s, w530770 z (u i) = ∑ i ∈ t, w530770 z (v i)) : w381257 s u = w381257 t v :=
  h.ext (h.w298875 hu) (h.w298875 w573381) fun z hz => by rw [h.w667358 hz hu, h.w667358 hz w573381, e z hz]
theorem w132189 {s : Finset σ} {t : Finset τ} {u : σ → τ → X} (hu : ∀ i ∈ s, ∀ k ∈ t, u i k ∈ 𝒦) :
    (w381257 s fun i => w381257 t fun k => u i k) = w381257 t fun k => w381257 s fun i => u i k := by
  refine h.w159539 (fun i hi => h.w298875 (hu i hi)) (fun k hk => h.w298875 fun i hi => hu i hi k hk) fun z hz => ?_
  rw [Finset.sum_congr rfl fun i hi => h.w667358 hz (hu i hi),
    Finset.sum_congr rfl fun k hk => h.w667358 hz fun i hi => hu i hi k hk, Finset.sum_comm]
theorem w300962 [DecidableEq σ] {s t : Finset σ} (hd : Disjoint s t) {u : σ → X} (hu : ∀ i ∈ s ∪ t, u i ∈ 𝒦) :
    w381257 (s ∪ t) u = w381257 s u ⊞₂ w381257 t u := by
  have hs : ∀ i ∈ s, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_left t hi)
  have ht : ∀ i ∈ t, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_union_right s hi)
  refine h.ext (h.w298875 hu) (h.box _ (h.w298875 hs) _ (h.w298875 ht)) fun z hz => ?_
  rw [h.add _ (h.w298875 hs) _ (h.w298875 ht) _ hz, h.w667358 hz hu, h.w667358 hz hs, h.w667358 hz ht,
    Finset.sum_union hd]
theorem w200271 (f : τ ↪ σ) {t : Finset τ} {u : σ → X} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    w381257 (t.map f) u = w381257 t fun i => u (f i) :=
  h.w159539 (by simpa using hu) hu fun z _ => Finset.sum_map t f fun i => w530770 z (u i)
theorem w456797 {s : Finset σ} {t : Finset τ} {u : σ → X} {v : τ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (w573381 : ∀ i ∈ t, v i ∈ 𝒦) : w530770 (w381257 s u) (w381257 t v) = ∑ i ∈ s, ∑ k ∈ t, w530770 (u i) (v k) := by
  rw [w044525, h.w667358 (h.w298875 w573381) hu]
  exact Finset.sum_congr rfl fun i hi => by rw [w044525, h.w667358 (hu i hi) w573381]
end w903466.w062227

namespace w080701
variable {K : Type} [Field K] {M : w322504.{0} K}
theorem w975095 (s : Finset σ) (x : M.F) : (w381257 s fun _ => x) = (s.card : ℝ≥0) • x := by
  have flat := w717349 x x
  have mem : x ∈ {y | ∃ a b : ℝ≥0, y = a • x ⊞₂ b • x} := ⟨1, 0, by simp⟩
  refine flat.ext (flat.w298875 fun _ _ => mem) (flat.smul _ _ mem) fun z hz => ?_
  rw [flat.w667358 hz fun _ _ => mem, w659468]
  simp
theorem w441121 (u : Fin 2 → M.F) : w381257 Finset.univ u = u 0 ⊞₂ u 1 := by
  have flat := w717349 (u 0) (u 1)
  have m₀ : u 0 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨1, 0, by simp⟩
  have m₁ : u 1 ∈ {y | ∃ a b : ℝ≥0, y = a • u 0 ⊞₂ b • u 1} := ⟨0, 1, by simp⟩
  have mem := fun (i : Fin 2) (_ : i ∈ Finset.univ) => (Fin.forall_fin_two (p := fun i => u i ∈ _)).2 ⟨m₀, m₁⟩ i
  refine flat.ext (flat.w298875 mem) (flat.box _ m₀ _ m₁) fun z hz => ?_
  rw [flat.w667358 hz mem, flat.add _ m₀ _ m₁ _ hz, Fin.sum_univ_two]
end w080701

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
