import Vendor.Whole.Dec29.DrumWalls.ShearTurns
import Vendor.Whole.Dec24.PlaneJoins.CascadeSpins

/-!
# The shears out through the shells: what they leave in place on 12, 42 and 92 points, and the 147 nodes as the 144 pairs and three

**Status: speculative and exploratory** (Tom, 2026-12-29: "I don't know i don't think we know what the fuck we are doing here and all the alpah work should be marked speculative explortoryr"). The theorems below are proved mathematics; every reading of them as `α`, light, a share of the coupling or the electromagnetic force is a guess, not a result.

Tom, 2026-12-29: "Up the shells. Follow the shears out through the close packing's shells, 12, 42, 92, and count what each fixes".

**What the tree had**, used here by name: the cuboctahedra of the close packing, `RH.PlaneJoins.inCuboct`, with `1, 13, 55, 147` sites and so shells of `1, 12, 42, 92`
(`origin_shells`, the origin document's `147 = 144 + 3`); the billiard's shears as the cube's quarter turns and the 24 turns as their words (`shears_turn`, `words`,
`RH.DrumWalls`); the patterns on the 144 pairs of contacts that the shears leave in place, `7` (`shears_fix_seven`).

**On each shell.** The shears turn the whole close packing and keep every cuboctahedron, so every shell (`shell_move`). A pattern on a shell, or on the pairs of a shell, is
left in place by both shears exactly when every one of the 24 turns leaves it (`fix_iff`); those patterns are the part of no turning (`fix_iff_kind`), and their number is a
trace (`finrank_kindA`).
* **`shells_fixed`**: on the shells of 12, 42 and 92 points the shears leave `1`, `3` and `5` patterns in place, and on their pairs `7`, `76` and `355`.
* **`balls_fixed`**: on the 13, 55 and 147 sites within one, two and three steps, `2`, `5` and `10`.

**The 147 nodes are the 144 pairs and three.** **`nodes_are_pairs`**: for every turn of the cube, the sites it keeps among the 147 are the pairs of contacts it keeps, plus
three. So the 24 turns move the patterns on the 147 sites exactly as they move the patterns on the 144 pairs, kind for kind (`same_kinds`: the five kinds of the turns have
`10, 5, 24, 51, 57` dimensions on the sites and `7, 5, 24, 51, 57` on the pairs), and the only difference is three more patterns left in place. **`moved_137`**: the
shears move `147 − 10 = 137` dimensions of patterns on the sites and `144 − 7 = 137` on the pairs, and these are the same motion.

**What it teaches.** The origin document's count, "147 nodes, 10 forbidden, 137 windows" (`docs/DERIVATION_CHAIN_CLEAN.md`, with `147 = 144 + 3` and `10 = 7 + 3`), comes out
of the shears exactly: 147 is the sites within three steps, 10 the patterns on them no turn moves, and as motions of the cube's turns the 147 sites are the 144 pairs of
contacts with three still patterns added. The two `137`s are one. It holds for the turns only: with the mirrors added the sites would keep `9` and the pairs `5`. Further out
nothing is `137`: the shells' pairs keep `7, 76, 355`, so `137` belongs to the first shell's pairs and to the three steps' sites.

**Triviality check.** The counts are traces, checked by `decide` over the 48 moves and the sites; that they count the patterns is proved (projections and their ranks), as is
`fix_iff`. `nodes_are_pairs` is a finite check of fixed points; it says the two permutation representations of the rotation group differ by three trivial ones. The origin
document's `10 = 7 + 3` splits as `7` blocked and `3` colour modes; here the `10` are `1 + 1 + 3 + 5` from the origin and the three shells, and the three extra are three
still patterns, not named colours.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.DrumWalls

open Finset RH.TwelveRound

/- The grh-compact port makes the classical instances global; keep the computable ones for the kernel. -/
attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ### Moves acting on a finite set -/

section Action

variable {Y : Type*} [Fintype Y] [DecidableEq Y] (a : Move → Y → Y)

/-- The moves act: one after the other, and the move that does nothing. -/
def IsAct : Prop := (∀ h g y, a (mul h g) y = a h (a g y)) ∧ ∀ y, a one y = y

variable (K : Type*) [Field K]

/-- A pattern read after the move `g`. -/
def Ra (g : Move) : (Y → K) →ₗ[K] (Y → K) := LinearMap.funLeft K K (a g)

/-- The part of a pattern of the kind with character `χ`. -/
def Pa (χ : Move → ℤ) : (Y → K) →ₗ[K] (Y → K) := ∑ g, (χ g : K) • Ra a K g

/-- The patterns of that kind. -/
def kindA (χ : Move → ℤ) : Submodule K (Y → K) := LinearMap.range (Pa a K χ)

theorem Ra_apply (g : Move) (F : Y → K) (y : Y) : Ra a K g F y = F (a g y) := rfl

theorem Pa_apply (χ : Move → ℤ) (F : Y → K) (y : Y) : Pa a K χ F y = ∑ g, (χ g : K) * F (a g y) := by
  simp only [Pa, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, Ra_apply, smul_eq_mul]

theorem Pa_sq (hA : IsAct a) (χ : Move → ℤ) (m : ℤ) (h : ∀ k, ∑ g, χ g * χ (mul k (inv g)) = m * χ k) (F : Y → K) :
    Pa a K χ (Pa a K χ F) = (m : K) • Pa a K χ F := by
  funext y
  have h' : ∀ k, ∑ g, (χ g : K) * χ (mul k (inv g)) = (m : K) * χ k := fun k => by
    have := congrArg (Int.cast : ℤ → K) (h k); push_cast at this; exact this
  have e : ∀ g, ∑ h, (χ g : K) * ((χ h : K) * F (a (mul h g) y)) = ∑ k, (χ g : K) * ((χ (mul k (inv g)) : K) * F (a k y)) := fun g => by
    have := reindex g (fun k => (χ g : K) * ((χ (mul k (inv g)) : K) * F (a k y)))
    simp only [mul_mul_inv] at this
    exact this
  simp only [Pa_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← hA.1]
  rw [Finset.sum_congr rfl fun g _ => e g, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : ∑ g, (χ g : K) * ((χ (mul k (inv g)) : K) * F (a k y)) = (∑ g, (χ g : K) * χ (mul k (inv g))) * F (a k y) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun g _ => by ring
  rw [this, h']; ring

theorem trace_Ra (g : Move) : LinearMap.trace K _ (Ra a K g) = ((univ.filter fun y => a g y = y).card : K) := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K Y), Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr, Ra_apply, Pi.single_apply]
  rw [Finset.sum_boole]

theorem trace_Pa (χ : Move → ℤ) : LinearMap.trace K _ (Pa a K χ) = ((∑ g, χ g * ((univ.filter fun y => a g y = y).card : ℤ) : ℤ) : K) := by
  rw [Pa, map_sum]; push_cast
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, trace_Ra, smul_eq_mul]

/-- **The dimension of a kind is its trace over `48/d`.** -/
theorem finrank_kindA [CharZero K] (hA : IsAct a) (χ : Move → ℤ) (m : ℤ) (hm : m ≠ 0) (h : ∀ k, ∑ g, χ g * χ (mul k (inv g)) = m * χ k) (n : ℕ)
    (ht : ∑ g, χ g * ((univ.filter fun y => a g y = y).card : ℤ) = m * n) : Module.finrank K (kindA a K χ) = n := by
  have hm' : (m : K) ≠ 0 := by exact_mod_cast hm
  set Q := (m : K)⁻¹ • Pa a K χ with hQ
  have hid : IsIdempotentElem Q := by
    refine LinearMap.ext fun F => ?_
    simp only [hQ, Module.End.mul_apply, LinearMap.smul_apply, map_smul, Pa_sq a K hA χ m h F, smul_smul]
    congr 1; field_simp
  have hr : LinearMap.range Q = kindA a K χ := LinearMap.range_smul _ _ (inv_ne_zero hm')
  have htr := (LinearMap.IsIdempotentElem.isProj_range Q hid).trace
  rw [hr] at htr
  rw [hQ, map_smul, trace_Pa, ht, smul_eq_mul] at htr
  push_cast at htr
  rw [← mul_assoc, inv_mul_cancel₀ hm', one_mul] at htr
  exact_mod_cast htr.symm

theorem Ra_comp (hA : IsAct a) (h g : Move) (F : Y → K) : Ra a K (mul h g) F = Ra a K g (Ra a K h F) := by
  funext y; simp only [Ra_apply, hA.1]

theorem Ra_one (hA : IsAct a) (F : Y → K) : Ra a K one F = F := by
  funext y; simp only [Ra_apply, hA.2]

theorem fixA_pow (hA : IsAct a) {q : Move} {F : Y → K} (hq : Ra a K q F = F) : ∀ n, Ra a K (mpow q n) F = F
  | 0 => Ra_one a K hA F
  | n + 1 => by rw [mpow, Ra_comp a K hA, hq, fixA_pow hA hq n]

/-- **Left in place by both shears is left in place by all 24 turns.** -/
theorem fix_iff (hA : IsAct a) (F : Y → K) :
    (Ra a K (turnOf RH.DedekindSum.shT) F = F ∧ Ra a K (turnOf RH.DedekindSum.shR) F = F) ↔ ∀ g, chi 3 g = 1 → Ra a K g F = F := by
  rw [shears_turn.1, shears_turn.2]
  constructor
  · rintro ⟨hT, hR⟩ g hg
    obtain ⟨x, y, z, rfl⟩ := words g hg
    rw [Ra_comp a K hA, Ra_comp a K hA, fixA_pow a K hA hT, fixA_pow a K hA hR, fixA_pow a K hA hT]
  · intro h; exact ⟨h qT chi3_qT, h qR chi3_qR⟩

/-- The character of no turning: `2` on the turns, `0` on the rest. -/
def rot (g : Move) : ℤ := 1 + chi 3 g

/-- **Left in place by every turn is the kind of no turning.** -/
theorem fix_iff_kind [CharZero K] (hA : IsAct a) (F : Y → K) : (∀ g, chi 3 g = 1 → Ra a K g F = F) ↔ F ∈ kindA a K rot := by
  obtain ⟨m3, i3, -⟩ := signs 3 (by decide)
  constructor
  · intro h
    have e : Pa a K rot F = (48 : K) • F := by
      funext y
      simp only [Pa_apply, Pi.smul_apply, smul_eq_mul, rot]
      have hg : ∀ g, ((1 + chi 3 g : ℤ) : K) * F (a g y) = ((1 + chi 3 g : ℤ) : K) * F y := fun g => by
        rcases one_or_neg g with h1 | h1
        · have := congrFun (h g h1) y; rw [Ra_apply] at this; rw [this]
        · rw [h1]; push_cast; ring
      rw [Finset.sum_congr rfl fun g _ => hg g, ← Finset.sum_mul]
      have := congrArg (Int.cast : ℤ → K) det_total; push_cast at this ⊢; rw [this]
    have hF : F = (48 : K)⁻¹ • Pa a K rot F := by rw [e, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    rw [hF]; exact Submodule.smul_mem _ _ (LinearMap.mem_range_self _ F)
  · rintro ⟨G, rfl⟩ h hh
    funext y
    simp only [Ra_apply, Pa_apply, ← hA.1]
    have := reindex h (fun k => ((rot (mul k (inv h)) : ℤ) : K) * G (a k y))
    simp only [mul_mul_inv] at this
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rot, rot, m3, i3, hh, mul_one]

/-- The parts of a pattern add up to it, when the characters add up to the move that does nothing. -/
theorem partsA_sum [CharZero K] (hA : IsAct a) {ι : Type*} (s : Finset ι) (ψ : ι → Move → ℤ) (d : ι → ℕ)
    (hc : ∀ g, ∑ k ∈ s, (d k : ℤ) * ψ k g = if g = one then 48 else 0) (F : Y → K) : ∑ k ∈ s, ((d k : K) / 48) • Pa a K (ψ k) F = F := by
  funext y
  have hc' : ∀ g, ∑ k ∈ s, ((d k : K) / 48) * (ψ k g : K) = if g = one then 1 else 0 := fun g => by
    have h' : ∑ k ∈ s, (d k : K) * (ψ k g : K) = if g = one then 48 else 0 := by
      have e := congrArg (Int.cast : ℤ → K) (hc g); push_cast at e; rw [e]
    simp only [div_mul_eq_mul_div, ← Finset.sum_div, h']
    split_ifs <;> norm_num
  simp only [Finset.sum_apply, Pi.smul_apply, Pa_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ g, ∑ k ∈ s, (d k : K) / 48 * ((ψ k g : K) * F (a g y)) = (if g = one then 1 else 0) * F (a g y) := fun g => by
    rw [← hc' g, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun g _ => this g]
  simp [hA.2]

end Action

/-! ### Points and pairs of a set the moves keep -/

theorem inv_mul (g : Move) : mul (inv g) g = one := by
  refine Prod.ext (Equiv.ext fun i => by simp [mul, inv, one]) (funext fun i => ?_)
  simp [mul, inv, one, Int.units_mul_self]

theorem move_one (v : Fin 3 → ℤ) : move one v = v := by funext i; simp [move, one]

section Sets

variable (S : Finset (Fin 3 → ℤ)) (hS : ∀ g : Move, ∀ v ∈ S, move g v ∈ S)

/-- The moves on the points of `S`. -/
def ptA (g : Move) (x : {v // v ∈ S}) : {v // v ∈ S} := ⟨move g x, hS g x x.2⟩

/-- The moves on the pairs of points of `S`. -/
def prA (g : Move) (p : {v // v ∈ S} × {v // v ∈ S}) : {v // v ∈ S} × {v // v ∈ S} := (ptA S hS g p.1, ptA S hS g p.2)

theorem ptA_isAct : IsAct (ptA S hS) :=
  ⟨fun h g x => Subtype.ext (move_mul h g x), fun x => Subtype.ext (move_one x)⟩

theorem prA_isAct : IsAct (prA S hS) :=
  ⟨fun h g p => by simp only [prA, (ptA_isAct S hS).1], fun p => by simp only [prA, (ptA_isAct S hS).2]⟩

theorem card_fix_pt (g : Move) : (univ.filter fun x => ptA S hS g x = x).card = (S.filter fun v => move g v = v).card := by
  rw [← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1; ext v
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coe_subtype, ptA, Subtype.ext_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
  · rintro ⟨hv, h⟩; exact ⟨⟨v, hv⟩, h, rfl⟩

theorem card_fix_pr (g : Move) : (univ.filter fun p => prA S hS g p = p).card = (S.filter fun v => move g v = v).card ^ 2 := by
  have e : (univ.filter fun p => prA S hS g p = p) = (univ.filter fun x => ptA S hS g x = x) ×ˢ (univ.filter fun x => ptA S hS g x = x) := by
    ext ⟨x, y⟩; simp [prA, Prod.ext_iff]
  rw [e, card_product, card_fix_pt, sq]

end Sets

/-! ### The shells -/

/-- **The tree's cuboctahedron of size `n`** (`RH.PlaneJoins.inCuboct`), as a finite set of vectors. -/
def ballF (n : ℕ) : Finset (Fin 3 → ℤ) := (Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n).filter fun v => RH.PlaneJoins.inCuboct n (v 0, v 1, v 2)

/-- Its outer shell: in the cuboctahedron of size `n` and not in the one of size `n − 1`. -/
def shellF (n : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n).filter fun v => RH.PlaneJoins.inCuboct n (v 0, v 1, v 2) ∧ ¬ RH.PlaneJoins.inCuboct ((n : ℤ) - 1) (v 0, v 1, v 2)

theorem mem_ballF {n : ℕ} {v : Fin 3 → ℤ} : v ∈ ballF n ↔ (∀ i, -(n : ℤ) ≤ v i ∧ v i ≤ n) ∧ RH.PlaneJoins.inCuboct n (v 0, v 1, v 2) := by
  simp [ballF, Fintype.mem_piFinset, Finset.mem_Icc]

theorem mem_shellF {n : ℕ} {v : Fin 3 → ℤ} : v ∈ shellF n ↔ (∀ i, -(n : ℤ) ≤ v i ∧ v i ≤ n) ∧ RH.PlaneJoins.inCuboct n (v 0, v 1, v 2) ∧
    ¬ RH.PlaneJoins.inCuboct ((n : ℤ) - 1) (v 0, v 1, v 2) := by
  simp [shellF, Fintype.mem_piFinset, Finset.mem_Icc]

/-- **1, 12, 42, 92**, and the balls of 13, 55, 147 (`RH.PlaneJoins.origin_shells`); the first shell is the twelve contacts. -/
theorem shells_count : (shellF 0).card = 1 ∧ (shellF 1).card = 12 ∧ (shellF 2).card = 42 ∧ (shellF 3).card = 92 ∧ (ballF 1).card = 13 ∧ (ballF 2).card = 55 ∧
    (ballF 3).card = 147 ∧ shellF 1 = contacts 2 := by decide +kernel

theorem ball_move' : ∀ n ∈ range 4, ∀ g : Move, ∀ v ∈ ballF n,
    (∀ i, -(n : ℤ) ≤ move g v i ∧ move g v i ≤ n) ∧ RH.PlaneJoins.inCuboct n (move g v 0, move g v 1, move g v 2) := by decide +kernel

theorem shell_move' : ∀ n ∈ range 4, ∀ g : Move, ∀ v ∈ shellF n, (∀ i, -(n : ℤ) ≤ move g v i ∧ move g v i ≤ n) ∧
    RH.PlaneJoins.inCuboct n (move g v 0, move g v 1, move g v 2) ∧ ¬ RH.PlaneJoins.inCuboct ((n : ℤ) - 1) (move g v 0, move g v 1, move g v 2) := by
  decide +kernel

theorem ball_move {n : ℕ} (hn : n < 4) (g : Move) (v : Fin 3 → ℤ) (hv : v ∈ ballF n) : move g v ∈ ballF n :=
  mem_ballF.2 (ball_move' n (by simpa using hn) g v hv)

/-- **The shears keep every shell.** -/
theorem shell_move {n : ℕ} (hn : n < 4) (g : Move) (v : Fin 3 → ℤ) (hv : v ∈ shellF n) : move g v ∈ shellF n :=
  mem_shellF.2 (shell_move' n (by simpa using hn) g v hv)

/-! ### What the shears leave in place -/

theorem det_conv : ∀ k : Move, ∑ g, rot g * rot (mul k (inv g)) = 48 * rot k := by decide +kernel

theorem fixed_traces :
    (∑ g, rot g * ((shellF 1).filter fun v => move g v = v).card = 48 * 1 ∧ ∑ g, rot g * ((shellF 2).filter fun v => move g v = v).card = 48 * 3 ∧
      ∑ g, rot g * ((shellF 3).filter fun v => move g v = v).card = 48 * 5) ∧
    (∑ g, rot g * (((shellF 1).filter fun v => move g v = v).card : ℤ) ^ 2 = 48 * 7 ∧ ∑ g, rot g * (((shellF 2).filter fun v => move g v = v).card : ℤ) ^ 2 = 48 * 76 ∧
      ∑ g, rot g * (((shellF 3).filter fun v => move g v = v).card : ℤ) ^ 2 = 48 * 355) ∧
    (∑ g, rot g * ((ballF 1).filter fun v => move g v = v).card = 48 * 2 ∧ ∑ g, rot g * ((ballF 2).filter fun v => move g v = v).card = 48 * 5 ∧
      ∑ g, rot g * ((ballF 3).filter fun v => move g v = v).card = 48 * 10) := by
  decide +kernel

variable (K : Type*) [Field K]

/-- The patterns on the points of a kept set that both shears leave in place: the kind of no turning, and how many. -/
theorem fixed_points [CharZero K] (S : Finset (Fin 3 → ℤ)) (hS : ∀ g : Move, ∀ v ∈ S, move g v ∈ S) (n : ℕ)
    (ht : ∑ g, rot g * ((S.filter fun v => move g v = v).card : ℤ) = 48 * n) :
    (∀ F, (Ra (ptA S hS) K (turnOf RH.DedekindSum.shT) F = F ∧ Ra (ptA S hS) K (turnOf RH.DedekindSum.shR) F = F) ↔ F ∈ kindA (ptA S hS) K rot) ∧
      Module.finrank K (kindA (ptA S hS) K rot) = n :=
  ⟨fun F => (fix_iff _ K (ptA_isAct S hS) F).trans (fix_iff_kind _ K (ptA_isAct S hS) F),
    finrank_kindA _ K (ptA_isAct S hS) rot 48 (by norm_num) det_conv n (by simpa only [card_fix_pt] using ht)⟩

/-- The same on the pairs. -/
theorem fixed_pairs' [CharZero K] (S : Finset (Fin 3 → ℤ)) (hS : ∀ g : Move, ∀ v ∈ S, move g v ∈ S) (n : ℕ)
    (ht : ∑ g, rot g * ((S.filter fun v => move g v = v).card : ℤ) ^ 2 = 48 * n) :
    (∀ F, (Ra (prA S hS) K (turnOf RH.DedekindSum.shT) F = F ∧ Ra (prA S hS) K (turnOf RH.DedekindSum.shR) F = F) ↔ F ∈ kindA (prA S hS) K rot) ∧
      Module.finrank K (kindA (prA S hS) K rot) = n := by
  refine ⟨fun F => (fix_iff _ K (prA_isAct S hS) F).trans (fix_iff_kind _ K (prA_isAct S hS) F), ?_⟩
  refine finrank_kindA _ K (prA_isAct S hS) rot 48 (by norm_num) det_conv n ?_
  simp only [card_fix_pr]; push_cast; exact ht

/-- **On the shells of 12, 42 and 92 points the shears leave 1, 3 and 5 patterns in place, and on their pairs 7, 76 and 355.** -/
theorem shells_fixed [CharZero K] :
    Module.finrank K (kindA (ptA (shellF 1) (shell_move (by norm_num))) K rot) = 1 ∧
      Module.finrank K (kindA (ptA (shellF 2) (shell_move (by norm_num))) K rot) = 3 ∧
      Module.finrank K (kindA (ptA (shellF 3) (shell_move (by norm_num))) K rot) = 5 ∧
      Module.finrank K (kindA (prA (shellF 1) (shell_move (by norm_num))) K rot) = 7 ∧
      Module.finrank K (kindA (prA (shellF 2) (shell_move (by norm_num))) K rot) = 76 ∧
      Module.finrank K (kindA (prA (shellF 3) (shell_move (by norm_num))) K rot) = 355 := by
  obtain ⟨⟨p1, p2, p3⟩, ⟨q1, q2, q3⟩, -⟩ := fixed_traces
  exact ⟨(fixed_points K _ _ 1 (by exact_mod_cast p1)).2, (fixed_points K _ _ 3 (by exact_mod_cast p2)).2, (fixed_points K _ _ 5 (by exact_mod_cast p3)).2,
    (fixed_pairs' K _ _ 7 q1).2, (fixed_pairs' K _ _ 76 q2).2, (fixed_pairs' K _ _ 355 q3).2⟩

/-- **On the 13, 55 and 147 sites within one, two and three steps: 2, 5 and 10.** -/
theorem balls_fixed [CharZero K] :
    Module.finrank K (kindA (ptA (ballF 1) (ball_move (by norm_num))) K rot) = 2 ∧
      Module.finrank K (kindA (ptA (ballF 2) (ball_move (by norm_num))) K rot) = 5 ∧
      Module.finrank K (kindA (ptA (ballF 3) (ball_move (by norm_num))) K rot) = 10 := by
  obtain ⟨-, -, b1, b2, b3⟩ := fixed_traces
  exact ⟨(fixed_points K _ _ 2 (by exact_mod_cast b1)).2, (fixed_points K _ _ 5 (by exact_mod_cast b2)).2, (fixed_points K _ _ 10 (by exact_mod_cast b3)).2⟩

/-! ### The 147 sites are the 144 pairs and three -/

/-- **For every turn, the sites it keeps among the 147 are the pairs of contacts it keeps, plus three.** With the mirrors it fails: the move through the centre keeps one
site and no pair. -/
theorem nodes_are_pairs : (∀ g : Move, chi 3 g = 1 → ((ballF 3).filter fun v => move g v = v).card = ((contacts 2).filter fun v => move g v = v).card ^ 2 + 3) ∧
    ((ballF 3).filter fun v => move centre v = v).card = 1 ∧ ((contacts 2).filter fun v => move centre v = v).card = 0 := by decide +kernel

/-- The five kinds of the turns, by their characters doubled on the turns: none, the sign of the axes, two-fold, three-fold as space, three-fold the other way. -/
def rchi : Fin 5 → Move → ℤ := ![rot, fun g => chi 1 g * rot g, fun g => chi 4 g * rot g, fun g => chi 8 g * rot g, fun g => chi 6 g * rot g]

/-- Their dimensions. -/
def rdim : Fin 5 → ℕ := ![1, 1, 2, 3, 3]

theorem rconv : ∀ k : Fin 5, ∀ h : Move, ∑ g, rchi k g * rchi k (mul h (inv g)) = (48 / rdim k : ℕ) * rchi k h := by decide +kernel

theorem rcolumns : ∀ g : Move, ∑ k, (rdim k : ℤ) * rchi k g = if g = one then 48 else 0 := by decide +kernel

theorem rtraces : (∀ k : Fin 5, ∑ g, rchi k g * ((ballF 3).filter fun v => move g v = v).card = (48 / rdim k : ℕ) * (![10, 5, 24, 51, 57] k : ℕ)) ∧
    ∀ k : Fin 5, ∑ g, rchi k g * (((contacts 2).filter fun v => move g v = v).card : ℤ) ^ 2 = (48 / rdim k : ℕ) * (![7, 5, 24, 51, 57] k : ℕ) := by
  decide +kernel

/-- **Kind for kind**: the five kinds of the turns have `10, 5, 24, 51, 57` dimensions on the 147 sites and `7, 5, 24, 51, 57` on the 144 pairs of contacts, and every
pattern is the sum of its five parts, on both. -/
theorem same_kinds [CharZero K] :
    (∀ k : Fin 5, Module.finrank K (kindA (ptA (ballF 3) (ball_move (by norm_num))) K (rchi k)) = (![10, 5, 24, 51, 57] k : ℕ)) ∧
      (∀ k : Fin 5, Module.finrank K (kindA (prA (contacts 2) move_mem) K (rchi k)) = (![7, 5, 24, 51, 57] k : ℕ)) ∧
      (∀ F, ∑ k, ((rdim k : K) / 48) • Pa (ptA (ballF 3) (ball_move (by norm_num))) K (rchi k) F = F) ∧
      (∀ F, ∑ k, ((rdim k : K) / 48) • Pa (prA (contacts 2) move_mem) K (rchi k) F = F) := by
  have hd : ∀ k : Fin 5, ((48 / rdim k : ℕ) : ℤ) ≠ 0 := by decide
  refine ⟨fun k => ?_, fun k => ?_, partsA_sum _ K (ptA_isAct _ _) univ rchi rdim rcolumns, partsA_sum _ K (prA_isAct _ _) univ rchi rdim rcolumns⟩
  · exact finrank_kindA _ K (ptA_isAct _ _) (rchi k) _ (hd k) (rconv k) _ (by rw [← rtraces.1 k]; simp only [card_fix_pt])
  · exact finrank_kindA _ K (prA_isAct _ _) (rchi k) _ (hd k) (rconv k) _ (by rw [← rtraces.2 k]; simp only [card_fix_pr]; push_cast; rfl)

/-- **137, twice and the same**: the shears leave 10 patterns on the 147 sites in place and move the rest, `137` dimensions in four kinds; on the 144 pairs they leave 7
and move `137`, in the same four kinds with the same dimensions. -/
theorem moved_137 [CharZero K] :
    Module.finrank K (kindA (ptA (ballF 3) (ball_move (by norm_num))) K (rchi 0)) = 10 ∧
      ∑ k ∈ ({1, 2, 3, 4} : Finset (Fin 5)), Module.finrank K (kindA (ptA (ballF 3) (ball_move (by norm_num))) K (rchi k)) = 137 ∧
      Module.finrank K (kindA (prA (contacts 2) move_mem) K (rchi 0)) = 7 ∧
      ∑ k ∈ ({1, 2, 3, 4} : Finset (Fin 5)), Module.finrank K (kindA (prA (contacts 2) move_mem) K (rchi k)) = 137 ∧
      ∀ k ∈ ({1, 2, 3, 4} : Finset (Fin 5)), Module.finrank K (kindA (ptA (ballF 3) (ball_move (by norm_num))) K (rchi k)) =
        Module.finrank K (kindA (prA (contacts 2) move_mem) K (rchi k)) := by
  obtain ⟨h1, h2, -, -⟩ := same_kinds K
  simp only [h1, h2]
  decide

end RH.DrumWalls

end
