module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M57263.lean`, readable `P/Framework/PrimePowerFiltrations/AsymptoticGeometry/ClosedAppSubAppDataTriv.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.

public import AlpogeP05.P.M17972  -- PORT: their `P.M17972`
import AlpogeP05.P.M67763  -- PORT: their `P.M67763`
import AlpogeP05.P.M81617  -- PORT: their `P.M81617`

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
universe u

namespace w322504
variable {R : Type} [CommRing R]
open w903466
theorem w733367 (M : w322504.{u} R) (V : M.F) {G : Type} [Group G] (a : w696799 G M)
    (hV : ∀ g, a.w392085 g V = V) : ∃ (C : ℕ → M.w392143) (𝒰 : Ultrafilter ℕ) (N : w322504.{u} R)
      (U : v821677 𝒰 (fun i => (C i).w779923) N) (V' : N.F) (b : w696799 G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      w344565 (U.w954380 fun i => (C i).w954380) V V' ∧ (U.w954380 fun i => (C i).w954380).w852154 a b ∧
      (∀ g, b.w392085 g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), w560912.w911999 (w860461 ι ((U.w954380 fun i => (C i).w954380).w392085 V)) (w860461 ι V')
        ((U.w954380 fun i => (C i).w954380).w779923 ι S) := w930137 M V a hV
theorem v821677.w049863 {M N : w322504.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → w322504.{u} R}
    (U : v821677 𝒰 P N) (d : ∀ i, w976979 M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), w560912.w880964 ((d i).w392085 n) ((d i).w392085 n')) :
    w560912.w880964 ((U.w954380 d).w392085 n) ((U.w954380 d).w392085 n') := by
  rw [w560912.w880964, U.w768032, U.w768032, ← ((U.w521594 Unit).w675445 (v821677.w988071 d n) (v821677.w988071 d n')).2,
    (U.w521594 Unit).w369019 (y := fun _ => w560912.const 0) h, ((U.w521594 Unit).v506958 0).2, w560912.v974325]
theorem w066405 (M : w322504.{u} R) (V : M.F) {G : Type} [Group G] (a : w696799 G M)
    (hV : ∀ g, a.w392085 g V = V) : ∃ (N : w322504.{u} R) (d : w976979 M N) (V' : N.F) (b : w696799 G N),
      w344565 d V V' ∧ d.w852154 a b ∧ (∀ g, b.w392085 g V' = V') ∧
      (∀ n n' : M.F, w560912.w880964 n n' → w560912.w746031 n n' V → w560912.w880964 (d.w392085 n) (d.w392085 n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), w560912.w911999 (w860461 ι (d.w392085 V)) (w860461 ι V') (d.w779923 ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, h₁, h₂, h₃, h₄⟩ := w733367 M V a hV
  refine ⟨N, _, V', b, h₁, h₂, h₃, fun n n' h hk => U.w049863 _ (.of_forall fun i => ?_), h₄⟩
  refine (C i).w578390 h fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [h.w426676.2.1, h.w426676.1, hk t]
def w696799.triv (G : Type) [Group G] (M : w322504.{u} R) : w696799 G M :=
  ⟨⟨fun _ => v747052.Hom.v011996 _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
theorem w528901 (M : w322504.{u} R) (V : M.F) :
    ∃ (N : w322504.{u} R) (d : w976979 M N) (V' : N.F), w344565 d V V' :=
  let ⟨N, d, V', _, h, _⟩ := w066405 M V (w696799.triv Unit M) fun _ => rfl
  ⟨N, d, V', h⟩
namespace w344565
variable {M N : w322504.{u} R} {d : w976979 M N} {V : M.F} {V' : N.F} (h : w344565 d V V')
include h
theorem w371982 (x : M.F) (t : ℝ≥0) : d.w392085 (x ⊞₂ t • V) = d.w392085 x ⊞₂ t • d.w392085 V := by
  rw [d.w939713, d.w547964]
  rw [d.w547964, w659468, w659468, h.w360990]
theorem w675766 (x y : M.F) : dist (d.w392085 x) (d.w392085 y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (w250285 V x y)
theorem w609940 {x y : M.F} (e : w530770 V (x ⊞₂ y) = w530770 V x + w530770 V y) : dist (d.w392085 x) (d.w392085 y) = dist x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    w867172 (by simp only [w126598, e, mul_add])
  simp only [h.w675766, flat, ciInf_const]
end w344565
theorem w392143.w609940 {M : w322504.{u} R} (C : M.w392143) {V x y : M.F}
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) (e : w530770 V (x ⊞₂ y) = w530770 V x + w530770 V y) :
    w530770 (C.w267956 x) (C.w267956 y) = w530770 x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    w867172 (by simp only [w126598, e, mul_add])
  have ge := C.w176407 hC x y
  simp only [flat, ciInf_const] at ge
  have eq : dist (C.w954380.w392085 x) (C.w954380.w392085 y) = dist x y :=
    le_antisymm (by simpa using C.w954380.w178083.dist_le_mul x y) ge
  rw [← C.w768032, ← C.w768032, w530770, w530770, eq, C.w954380.w785356, C.w954380.w785356]
theorem w116094 {M : w322504.{u} R} {V x y : M.F} (e : w530770 V (x ⊞₂ y) = w530770 V x + w530770 V y) (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y :=
  w867172 (by simp only [w126598, e, mul_add])
end w322504

end w357961

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
