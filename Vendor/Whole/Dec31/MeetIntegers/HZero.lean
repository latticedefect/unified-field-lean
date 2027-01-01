import Vendor.Whole.Dec31.MeetIntegers.Semistable
import Formalism.HarderNarasimhan.HarderNarasimhanProofs.HNExtreme

/-!
# constantterm/gln's `h⁰` is the Legendre transform of Alpöge's Harder–Narasimhan polygon, for every lattice

Tom, 2027-01-01: "keep chasing arakelov", "Redo via hnPoly".

On their `HarderNarasimhanLattice` (`Challenge.lean` line 12298, joined in `HNAllRanks.lean`) constantterm/gln define (line 12316)
`h0 a b w = sup {d x − d a + w (r x − r a) : a ≤ x ≤ b}` and (line 12318) `h1 = h0 − (d b − d a + w (r b − r a))`, so that
`h0 − h1 = deg + w · rank` is Riemann–Roch by definition. They prove nothing about either. The two definitions are copied here
word for word.

**The result.** For every lattice `L` (`Formalism.HN.IsLat ρ L`), on the sublattices of every rank (`allSubHN`), with Alpöge's
Harder–Narasimhan slopes `s_0 ≥ s_1 ≥ … ≥ s_{n−1}` (`slopeList ρ L`, `n = rk L`):

* **`h0_eq`**: gln's `h⁰` is the Legendre transform of Alpöge's polygon `hnPoly`: `h⁰(w) = Σ_j max(0, s_j + w)`. The supremum is
  attained at the Harder–Narasimhan step `hnStep(−w)`, the part of `L` of slopes `≥ −w`; every other sublattice lies under the
  polygon, `deg N ≤ hnPoly (rk N)`.
* **`h1_eq`**: `h¹(w) = Σ_j max(0, −(s_j + w))`, by Riemann–Roch and `Σ_j s_j = deg L`.
* **`slopeList_of_semistable`**: if no nonzero sublattice is steeper than `μ = slope L`, every Harder–Narasimhan slope is `μ`.
* **`h0_selfDual`**, **`h1_selfDual`**, **`rung_h0`**, **`rung_h1`**: the rung is the case where every slope is `−½ log 2`: for an
  even lattice containing its dual in dimension `n` (`Semistable.lean`), and so for both ends of the tree's shtuka, `E8^{k+1}` and
  the lattice with any legs on, at `n = 8(k + 1)`: `h⁰(w) = max 0 ((w − ½ log 2) n)`, `h¹(w) = max 0 ((½ log 2 − w) n)`.

Credit: Levent Alpöge's row0b Harder–Narasimhan Lean (`Ports/AlpogeRow0b/Formalism/HarderNarasimhan`): the polygon and its slopes
are `HNSlopes` (`polygon_slopes_characterization`), the extreme slopes `HNExtreme` (`polygon_extreme_slopes`).

This `h⁰` is the supremum over sublattices, gln's, not the theta `h⁰` of van der Geer–Schoof (`arakelov_rr`, `h0Ar = log θ`),
which is a different function: that one is smooth in `w`, this one is piecewise linear with its corners at the slopes.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers.HNLattice.HarderNarasimhanLattice

variable {α : Type*} [Lattice α] {P : α → Prop} {r d : α → ℝ}

/-- constantterm/gln's `h0` (`Challenge.lean` line 12316), word for word. -/
def h0 (_ : HarderNarasimhanLattice P r d) (a b : α) (w : ℝ) : ℝ := sSup ((fun x => d x - d a + w * (r x - r a)) '' {x | P x ∧ a ≤ x ∧ x ≤ b})

/-- constantterm/gln's `h1` (line 12318), word for word. -/
def h1 (S : HarderNarasimhanLattice P r d) (a b : α) (w : ℝ) : ℝ := S.h0 a b w - (d b - d a + w * (r b - r a))

end RH.MeetIntegers.HNLattice.HarderNarasimhanLattice

namespace RH.MeetIntegers.HZero

open Formalism.HN RH.MeetIntegers.HNLattice RH.MeetIntegers.HNAllRanks RH.MeetIntegers.Semistable

section Polygon

variable {R V E : Type*} [Ring R] [AddCommGroup V] [Module R V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The Harder–Narasimhan step lies in `L`. -/
theorem hnStep_le (ρ : V →+ E) (L : Submodule R V) (θ : ℝ) : hnStep ρ L θ ≤ L :=
  sSup_le fun _ h => h.1

/-- The slopes `≥ θ` are the first `rk (hnStep θ)`: Alpöge's count and antitonicity. -/
theorem le_slopeList_iff (ρ : V →+ E) {L : Submodule R V} (hL : IsLat ρ L) (θ : ℝ) (j : Fin (rk ρ L)) :
    θ ≤ slopeList ρ L j ↔ (j : ℕ) < rk ρ (hnStep ρ L θ) := by
  obtain ⟨hanti, hcard, -⟩ := polygon_slopes_characterization R V E ρ L hL
  rw [← hcard θ]
  exact hnExtreme_mem_iff _ hanti θ j

/-- The polygon at `k ≤ rk L`, shifted by `w k`, as one sum. -/
theorem hnPoly_add_mul (ρ : V →+ E) (L : Submodule R V) {k : ℕ} (hk : k ≤ rk ρ L) (w : ℝ) :
    hnPoly ρ L k + w * k = ∑ j : Fin (rk ρ L), if (j : ℕ) < k then slopeList ρ L j + w else 0 := by
  rw [hnPoly, ← sum_ite_val_lt_one _ _ hk, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-- **gln's `h⁰` is the Legendre transform of Alpöge's Harder–Narasimhan polygon**, for every lattice:
`h⁰(w) = Σ_j max(0, s_j + w)`, attained at `hnStep (−w)`. -/
theorem h0_eq (ρ : V →+ E) (L : Submodule R V) (hL : IsLat ρ L) (w : ℝ) :
    (allSubHN ρ L hL).h0 ⊥ L w = ∑ j, max 0 (slopeList ρ L j + w) := by
  obtain ⟨-, -, -, hpoly, hstep⟩ := polygon_slopes_characterization R V E ρ L hL
  have sb := saturation_basic_properties R V E ρ L hL
  have hd0 : deg ρ (⊥ : Submodule R V) = 0 := sb.2.2.2.2.1
  have hr0 : rk ρ (⊥ : Submodule R V) = 0 := (sb.2.2.2.1 ⊥ bot_le).2 rfl
  unfold HarderNarasimhanLattice.h0
  refine IsGreatest.csSup_eq ⟨⟨hnStep ρ L (-w), ⟨hnStep_le ρ L _, bot_le, hnStep_le ρ L _⟩, ?_⟩, ?_⟩
  · simp only [hd0, hr0, Nat.cast_zero, sub_zero]
    rw [hstep (-w), hnPoly_add_mul ρ L (sb.2.1 _ L (hnStep_le ρ L _) le_rfl).1 w]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := le_slopeList_iff ρ hL (-w) j
    by_cases h : (j : ℕ) < rk ρ (hnStep ρ L (-w))
    · rw [if_pos h, max_eq_right (by linarith [hj.2 h])]
    · rw [if_neg h, max_eq_left (by linarith [not_le.1 (mt hj.1 h)])]
  · rintro _ ⟨x, ⟨hx, -, -⟩, rfl⟩
    simp only [hd0, hr0, Nat.cast_zero, sub_zero]
    calc deg ρ x + w * rk ρ x ≤ hnPoly ρ L (rk ρ x) + w * rk ρ x := by linarith [hpoly x hx]
      _ = _ := hnPoly_add_mul ρ L (sb.2.1 x L hx le_rfl).1 w
      _ ≤ _ := Finset.sum_le_sum fun j _ => by
          split_ifs
          exacts [le_max_right _ _, le_max_left _ _]

/-- **gln's `h¹`**, by Riemann–Roch: `h¹(w) = Σ_j max(0, −(s_j + w))`. -/
theorem h1_eq (ρ : V →+ E) (L : Submodule R V) (hL : IsLat ρ L) (w : ℝ) :
    (allSubHN ρ L hL).h1 ⊥ L w = ∑ j, max 0 (-(slopeList ρ L j + w)) := by
  obtain ⟨-, -, hsum, -⟩ := polygon_slopes_characterization R V E ρ L hL
  have sb := saturation_basic_properties R V E ρ L hL
  have hd0 : deg ρ (⊥ : Submodule R V) = 0 := sb.2.2.2.2.1
  have hr0 : rk ρ (⊥ : Submodule R V) = 0 := (sb.2.2.2.1 ⊥ bot_le).2 rfl
  have hn : (rk ρ L : ℝ) = ∑ _j : Fin (rk ρ L), (1 : ℝ) := by simp
  unfold HarderNarasimhanLattice.h1
  beta_reduce
  rw [h0_eq ρ L hL w, hd0, hr0, Nat.cast_zero, sub_zero, sub_zero, ← hsum, hn, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases le_total 0 (slopeList ρ L j + w) with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

/-- **A semistable lattice has one Harder–Narasimhan slope.** If no nonzero sublattice is steeper than `μ = slope L`, every
`s_j` is `μ`. -/
theorem slopeList_of_semistable (ρ : V →+ E) {L : Submodule R V} (hL : IsLat ρ L) (hL0 : L ≠ ⊥) {μ : ℝ}
    (hN : ∀ N : Submodule R V, N ≤ L → N ≠ ⊥ → slope ρ N ≤ μ) (hμ : slope ρ L = μ) (j : Fin (rk ρ L)) :
    slopeList ρ L j = μ := by
  have sb := saturation_basic_properties R V E ρ L hL
  obtain ⟨-, -, hsum, -⟩ := polygon_slopes_characterization R V E ρ L hL
  have hmax : muMax ρ L ≤ μ :=
    csSup_le ⟨_, L, le_rfl, hL0, rfl⟩ (by rintro _ ⟨N, h1, h2, rfl⟩; exact hN N h1 h2)
  have hle : ∀ i, slopeList ρ L i ≤ μ := fun i =>
    ((polygon_extreme_slopes R V E ρ L hL hL0).1 i).2.trans hmax
  have hr : (rk ρ L : ℝ) ≠ 0 := by exact_mod_cast fun h => hL0 ((sb.2.2.2.1 L le_rfl).1 h)
  have hdeg : deg ρ L = μ * rk ρ L := by
    have : slope ρ L = deg ρ L / rk ρ L := rfl
    rw [← hμ, this, div_mul_cancel₀ _ hr]
  have h0 : ∑ i, (μ - slopeList ρ L i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, hdeg]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.2 (hle i))).1 h0 j (Finset.mem_univ _)
  linarith

/-- The sum of a constant `max 0 a` over `n` slopes. -/
theorem sum_const_max (n : ℕ) (a : ℝ) : ∑ _j : Fin n, max 0 a = max 0 (a * n) := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm, max_mul_of_nonneg _ _ (Nat.cast_nonneg n), zero_mul]

end Polygon

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem zl_id (N : Submodule ℤ E) : zl (AddMonoidHom.id E) N = N := by
  ext x; simp [zl]

omit [FiniteDimensional ℝ E] in
theorem isLat_id {Λ : Submodule ℤ E} (hΛ : IsEvenSub Λ) : IsLat (AddMonoidHom.id E) Λ := by
  refine ⟨fun a _ b _ h => h, ?_⟩
  rw [zl_id]
  exact discrete_of_even hΛ

theorem deg_id (N : Submodule ℤ E) : deg (AddMonoidHom.id E) N = Formalism.F.deg N := by
  rw [deg, zl_id]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem rk_id (N : Submodule ℤ E) : rk (AddMonoidHom.id E) N = Formalism.F.rk N := by
  rw [rk, zl_id]

theorem deg_bot : Formalism.F.deg (⊥ : Submodule ℤ E) = 0 := by
  rw [Formalism.F.deg, (Formalism.F.covolBasic E).1, Real.log_one, neg_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem rk_bot : Formalism.F.rk (⊥ : Submodule ℤ E) = 0 := by
  rw [Formalism.F.rk, finrank_bot]

/-- **The Harder–Narasimhan slopes of an even lattice containing its dual** are all `−½ log 2`. -/
theorem slopeList_selfDual {Λ : Submodule ℤ E} (hΛ : IsEvenSub Λ) (hd : IsSelfDualHalf Λ) (hE : 0 < Module.finrank ℝ E)
    (j : Fin (rk (AddMonoidHom.id E) Λ)) : slopeList (AddMonoidHom.id E) Λ j = -(1 / 2) * Real.log 2 := by
  obtain ⟨hup, hs, -⟩ := semistable_selfDual hΛ hd hE
  have hne : Λ ≠ ⊥ := by
    intro h
    have := rk_eq_selfDual hΛ hd
    rw [h, rk_bot] at this
    omega
  refine slopeList_of_semistable (AddMonoidHom.id E) (isLat_id hΛ) hne (fun N hN h => ?_) ?_ j
  · show Formalism.F.slope (zl _ N) ≤ _
    rw [zl_id, ← hs]; exact hup N hN h
  · show Formalism.F.slope (zl _ Λ) = _
    rw [zl_id, hs]

/-- **gln's `h⁰` for an even lattice containing its dual**: every slope is `−½ log 2`, so `h⁰(w) = max 0 ((w − ½ log 2) n)`. -/
theorem h0_selfDual {Λ : Submodule ℤ E} (hΛ : IsEvenSub Λ) (hd : IsSelfDualHalf Λ) (hE : 0 < Module.finrank ℝ E) (w : ℝ) :
    (allSubHN (AddMonoidHom.id E) Λ (isLat_id hΛ)).h0 ⊥ Λ w = max 0 ((w - (1 / 2) * Real.log 2) * Module.finrank ℝ E) := by
  rw [h0_eq, Finset.sum_congr rfl fun j _ => by rw [slopeList_selfDual hΛ hd hE j], sum_const_max, rk_id,
    rk_eq_selfDual hΛ hd]
  ring_nf

/-- **gln's `h¹` for an even lattice containing its dual**: `h¹(w) = max 0 ((½ log 2 − w) n)`. -/
theorem h1_selfDual {Λ : Submodule ℤ E} (hΛ : IsEvenSub Λ) (hd : IsSelfDualHalf Λ) (hE : 0 < Module.finrank ℝ E) (w : ℝ) :
    (allSubHN (AddMonoidHom.id E) Λ (isLat_id hΛ)).h1 ⊥ Λ w = max 0 (((1 / 2) * Real.log 2 - w) * Module.finrank ℝ E) := by
  rw [h1_eq, Finset.sum_congr rfl fun j _ => by rw [slopeList_selfDual hΛ hd hE j], sum_const_max, rk_id,
    rk_eq_selfDual hΛ hd]
  ring_nf

end General

section Rung

open RH.EveryLeg RH.GlobalShtuka

variable (k : ℕ) {S : Finset ℕ}

/-- The legged lattice, in Euclidean space. -/
abbrev rungLat (S : Finset ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin (8 * (k + 1)))) :=
  zl (euc (Fin (8 * (k + 1)))) (realMany k S).toIntSubmodule

theorem rung_even (hS : ∀ p ∈ S, p.Prime) : IsEvenSub (rungLat k S) :=
  isEvenSub_euc _ (even_of_evenUnimodular (real_evenUnimodular k hS))

theorem rung_dual (hS : ∀ p ∈ S, p.Prime) : IsSelfDualHalf (rungLat k S) :=
  isSelfDualHalf_euc (real_evenUnimodular k hS)

theorem rung_dim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin (8 * (k + 1)))) := by
  rw [finrank_euclideanSpace_fin]; omega

/-- **gln's `h⁰` at both ends of the tree's shtuka**: for every set of legs `S`, `S = ∅` included. Every Harder–Narasimhan
slope is `−½ log 2`. -/
theorem rung_h0 (hS : ∀ p ∈ S, p.Prime) (w : ℝ) :
    (allSubHN (AddMonoidHom.id _) (rungLat k S) (isLat_id (rung_even k hS))).h0 ⊥ (rungLat k S) w =
      max 0 ((w - (1 / 2) * Real.log 2) * (8 * (k + 1) : ℕ)) := by
  rw [h0_selfDual (rung_even k hS) (rung_dual k hS) (rung_dim k) w, finrank_euclideanSpace_fin]

/-- **gln's `h¹` at both ends of the tree's shtuka.** -/
theorem rung_h1 (hS : ∀ p ∈ S, p.Prime) (w : ℝ) :
    (allSubHN (AddMonoidHom.id _) (rungLat k S) (isLat_id (rung_even k hS))).h1 ⊥ (rungLat k S) w =
      max 0 (((1 / 2) * Real.log 2 - w) * (8 * (k + 1) : ℕ)) := by
  rw [h1_selfDual (rung_even k hS) (rung_dual k hS) (rung_dim k) w, finrank_euclideanSpace_fin]

end Rung

end RH.MeetIntegers.HZero
