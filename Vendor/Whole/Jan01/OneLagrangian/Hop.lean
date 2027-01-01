import Vendor.Whole.Jan01.OneLagrangian.Unit
import Vendor.Whole.Jan01.CavityPrimes.Alpha
import Vendor.Whole.Jan01.CavityPrimes.Level431
import Vendor.Whole.Dec31.ThesisCh6.InterlaceAlpha

/-!
# The hop: the network at 167 is not among the ways of a cell, it is inside

Tom, 2027-01-01: "Go after it", of the hop by the network at 167 in the equation for `α`.

**In plain words.** `Alpha.lean`, `Cell.lean` and `Unit.lean` read the equation as 137 ways of which 122 stand still and fifteen hop by the network at 167. That reading was wrong, and here is why, and what the equation says instead.

* **The fifteen are not among the ways.** A hop on the patterns of a cell that treats the twelve contacts alike has at most twelve values that come once (**`twelve_at_most`**): the wave of such a value is known from what it is at one contact. The network at 167 has fifteen values, each once. So no such hop has them (**`not_among_the_ways`**).
* **The network is inside.** The same equation, with all 137 ways whole: a photon goes out by one of the ways, each with the chance `1/β`, or it walks inside on the network and is back where it was, with the chance `1/β` and `1/β` more for each step; together that is one (**`out_or_inside`**). So `1/α` is the number of ways out and the mean number of steps inside (**`ways_and_steps`**), `137 + δ + 0.0319`. This is how chapter 10 has its light, one field on the network with the kernel `1 − uB`, and how `RH.ThesisDirac.oneWilson` has the network, at every site of the lattice and not between them.
* **The ways share alike.** For what goes out, in all `137/β`, the state with the most room gives each way `1/β` (**`ways_share`**). There is no hop in that, so the contacts are treated alike.
* **Which network.** The cell has 144 patterns, of which seven are dark. The network at 167 has the trace 144 for the step at 64, chapter 6's count of its walks of six steps, and 7 for its golden pair (**`cell_and_network`**): the `144 − 7` of chapter 6 and the `144 − 7` of the cell are the same numbers. And among the networks of all primes from 5 on only 167 and 431 have that 144, and of the two only 167 has the golden pair (**`which_network`**, from `RH.CavityPrimes.golden_decides`).

**What it teaches.** `1/α` is a little more than 137 because the photon does not always leave at once: in two or three of ten thousand passes (`2.3 · 10⁻⁴`) it goes round inside first.

**What is not proved.** Why a site should have a network inside at all, and why its walks should be as many as the patterns of the cell: the numbers agree, and no map from the one to the other is known, so that the cell picks 167 is a fit of two numbers. That each step inside costs `α`, as a way out does. And `δ`. With the fifteen places as further ways beside the 137 the equation would have `1/α = 152.03` (computed), which is excluded.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLagrangian

open Finset RH.TwelveRound RH.DrumWalls
open RH.GapSurvival (spec167)
open RH.AlphaDigits (sigma NB6 bFrust)
open scoped ComplexOrder Matrix

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ## 1. The fifteen are not among the ways -/

/-- **A hop that treats the contacts alike.** -/
def Alike (H : (Ct × Ct → ℝ) →ₗ[ℝ] (Ct × Ct → ℝ)) : Prop := ∀ g F, H (R ℝ g F) = R ℝ g (H F)

/-- A move carries the pairs onto the pairs, so it keeps the size of a pattern. -/
theorem R_size (g : Move) (F : Ct × Ct → ℝ) : ∑ q, R ℝ g F q ^ 2 = ∑ q, F q ^ 2 := by
  let e : Ct × Ct ≃ Ct × Ct := ⟨fun q => (act g q.1, act g q.2), fun q => (act (inv g) q.1, act (inv g) q.2), fun q => by simp only [act_forth], fun q => by simp only [act_back]⟩
  exact Equiv.sum_comp e fun q => F q ^ 2

/-- **A value that comes once**: its wave goes to itself or to its negative in every move, and two times the same move leave it alone. -/
theorem once_fixed {H : (Ct × Ct → ℝ) →ₗ[ℝ] (Ct × Ct → ℝ)} (hH : Alike H) {l : ℝ} {v : Ct × Ct → ℝ} (h0 : v ≠ 0) (hv : H v = l • v) (one : ∀ w, H w = l • w → ∃ c : ℝ, w = c • v) (g : Move) :
    R ℝ (mul g g) v = v := by
  obtain ⟨c, hc⟩ := one (R ℝ g v) (by rw [hH, hv, map_smul])
  have s := R_size g v
  rw [hc] at s
  have p : 0 < ∑ q, v q ^ 2 := by
    obtain ⟨q, hq⟩ := Function.ne_iff.1 h0
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨q, Finset.mem_univ q, by have : v q ≠ 0 := hq; positivity⟩
  have c2 : c * c = 1 := by
    have : ∑ q, (c • v) q ^ 2 = c * c * ∑ q, v q ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
    rw [this] at s
    exact mul_right_cancel₀ p.ne' (by rw [s, one_mul])
  rw [R_mul, hc, map_smul, hc, smul_smul, c2, one_smul]

/-- Every contact is reached from one by two doubled moves. -/
theorem doubled_reach : ∀ c : Ct, ∃ g h : Move, act (mul g g) (act (mul h h) c₀) = c := by decide +kernel

/-- So such a wave is known from what it is for light that comes in at one contact: twelve numbers. -/
theorem once_row {v : Ct × Ct → ℝ} (h : ∀ g, R ℝ (mul g g) v = v) (h0 : ∀ c, v (c₀, c) = 0) : v = 0 := by
  funext q
  obtain ⟨g, k, e⟩ := doubled_reach q.1
  have a := congrFun (h g) (act (mul k k) c₀, act (inv (mul g g)) q.2)
  have b := congrFun (h k) (c₀, act (inv (mul k k)) (act (inv (mul g g)) q.2))
  rw [R_apply] at a b
  simp only [act_back] at a b
  rw [e] at a
  show v (q.1, q.2) = 0
  rw [a, b, h0]

/-- **A hop that treats the contacts alike has at most twelve values that come once.** -/
theorem twelve_at_most {N : ℕ} {H : (Ct × Ct → ℝ) →ₗ[ℝ] (Ct × Ct → ℝ)} (hH : Alike H) {l : Fin N → ℝ} (hl : Function.Injective l) {v : Fin N → Ct × Ct → ℝ} (h0 : ∀ i, v i ≠ 0)
    (hv : ∀ i, H (v i) = l i • v i) (one : ∀ i w, H w = l i • w → ∃ c : ℝ, w = c • v i) : N ≤ 12 := by
  have li : LinearIndependent ℝ v := Module.End.eigenvectors_linearIndependent' H l hl v fun i => ⟨Module.End.mem_eigenspace_iff.2 (hv i), h0 i⟩
  let row : (Ct × Ct → ℝ) →ₗ[ℝ] (Ct → ℝ) := ⟨⟨fun F c => F (c₀, c), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have lr : LinearIndependent ℝ fun i => row (v i) := by
    rw [Fintype.linearIndependent_iff] at li ⊢
    intro c hc
    refine li c (once_row (fun g => ?_) fun k => ?_)
    · rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smul, once_fixed hH (h0 i) (hv i) (one i) g]
    · have := congrFun hc k
      simpa [row, Finset.sum_apply] using this
  have := lr.fintype_card_le_finrank
  rwa [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, ringing_seven.1] at this

/-- **The fifteen values of the network at 167 are not those of a hop among the ways of a cell**, if it treats the contacts alike. -/
theorem not_among_the_ways {H : (Ct × Ct → ℝ) →ₗ[ℝ] (Ct × Ct → ℝ)} (hH : Alike H) :
    ¬ ∃ v : Fin 15 → Ct × Ct → ℝ, (∀ i, v i ≠ 0) ∧ (∀ i, H (v i) = spec167 i • v i) ∧ ∀ i w, H w = spec167 i • w → ∃ c : ℝ, w = c • v i := by
  rintro ⟨v, h0, hv, one⟩
  have := twelve_at_most hH RH.ThesisCh6.InterlaceAlpha.spec_injective h0 hv one
  omega

/-! ## 2. The network is inside -/

/-- **The mean number of steps inside**: over the closed walks of the network, each step at the cost `1/β`. -/
def walksInside (β : ℝ) : ℝ := ∑' k : ℕ, (sigma (k + 1) : ℝ) * (1 / β) ^ (k + 1)

theorem walks_are_steps {β : ℝ} (h : 3 < β) : walksInside β = RH.DressedLight.steps β := by
  rw [walksInside, RH.DressedLight.steps, ← (RH.AlphaDigits.resolvent_hasSum h).tsum_eq]
  exact tsum_congr fun k => by rw [one_div, inv_pow, div_eq_mul_inv]

/-- **Out or inside: the equation for `α`.** The photon goes out by one of the ways that light can carry, each with the chance `1/β`, or it walks inside on the network and is back where it was, with the chance `1/β` and `1/β` for each step; and together that is one. All 137 ways are whole. -/
theorem out_or_inside {δ β : ℝ} : CellHoldsOne δ β ↔ 3 < β ∧ (Module.finrank ℝ ((Ct × Ct → ℝ) ⧸ dark ℝ) : ℝ) * (1 / β) + δ * (1 / β) + 1 / β * walksInside β = 1 := by
  rw [cell_is_alpha, RH.DressedLight.Dressed]
  refine and_congr_right fun h => ?_
  have b : β ≠ 0 := by linarith
  rw [light_137, walks_are_steps h]
  have e : ((137 : ℕ) : ℝ) * (1 / β) + δ * (1 / β) + 1 / β * RH.DressedLight.steps β = (137 + δ + RH.DressedLight.steps β) / β := by push_cast; ring
  rw [e, div_eq_one_iff_eq b]
  exact eq_comm

/-- **`1/α` is the number of ways out and the mean number of steps inside.** -/
theorem ways_and_steps {δ β : ℝ} (h : CellHoldsOne δ β) : β = Module.finrank ℝ ((Ct × Ct → ℝ) ⧸ dark ℝ) + δ + walksInside β := by
  obtain ⟨h3, e⟩ := cell_is_alpha.1 h
  rw [light_137, walks_are_steps h3]; push_cast; exact e

/-- **The ways share alike.** Of what goes out by the 137 ways, in all `137/β`, the state with the most room gives each way `1/β`, and no other state has as much. No hop is in it, so it treats the contacts alike. -/
theorem ways_share {β : ℝ} (hβ : 0 < β) {ρ : Matrix (Fin 137) (Fin 137) ℂ} (hρ : ρ.PosDef) (ht : ρ.trace.re = 137 / β) :
    room ρ ≤ room (priced (fun _ : Fin 137 => 0) β) ∧ (room ρ = room (priced (fun _ : Fin 137 => 0) β) ↔ ρ = priced (fun _ => 0) β) := by
  have g : ∀ σ : Matrix (Fin 137) (Fin 137) ℂ, gain (fun _ => 0) σ = 0 := fun σ => by simp [gain]
  have h := most_room (l := fun _ : Fin 137 => 0) (β := β) (fun _ => hβ) hρ (by rw [ht, priced_total, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero]; push_cast; ring)
  simpa only [g, add_zero] using h

/-! ## 3. Which network -/

/-- **The numbers of the cell are the numbers of the network.** The 144 patterns of a cell are as many as the trace of the step at 64 on the network at 167, which is chapter 6's count of its walks of six steps; the seven that are dark are the 7 of its golden pair; so what light can carry is chapter 6's `144 − 7`. -/
theorem cell_and_network : (NB6 = Module.finrank ℝ (Ct × Ct → ℝ)) ∧ bFrust = Module.finrank ℝ (dark ℝ) ∧ NB6 - bFrust = Module.finrank ℝ ((Ct × Ct → ℝ) ⧸ dark ℝ) := by
  have a : Module.finrank ℝ (Ct × Ct → ℝ) = 144 := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, ringing_seven.1]
  rw [a, dark_seven, light_137, RH.AlphaDigits.NB6_eq, RH.AlphaDigits.bFrust_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- **The cell picks the network.** Among the networks of all primes from 5 on, two have as many walks of six steps as a cell has patterns, 167 and 431; and of the two only 167 has the golden pair, whose 7 is the number of dark patterns. -/
theorem which_network : (∀ p : ℕ, p.Prime → 5 ≤ p → (RH.EichlerTrace.eichlerSumP p 64 = Module.finrank ℝ (Ct × Ct → ℝ) ↔ p = 167 ∨ p = 431)) ∧
    RH.LevelJoin.Phi4Cert.GoldenSectorSpan RH.FillM8.c167.B RH.LevelJoin.Phi4Cert.V167 ∧
    (∀ t : ℝ, t ^ 2 + t - 1 = 0 → ∀ v : Fin 37 → ℝ, (Int.castRingHom ℝ).mapMatrix (RH.ThesisCh4.Cascade.Bm RH.CavityPrimes.c431) *ᵥ v = t • v → v = 0) := by
  obtain ⟨h1, h2, h3⟩ := RH.CavityPrimes.golden_decides
  refine ⟨fun p hp h5 => ?_, h2, h3⟩
  rw [← h1 p hp h5, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, ringing_seven.1]
  norm_num

end RH.OneLagrangian

#print axioms RH.OneLagrangian.twelve_at_most
#print axioms RH.OneLagrangian.not_among_the_ways
#print axioms RH.OneLagrangian.out_or_inside
#print axioms RH.OneLagrangian.ways_and_steps
#print axioms RH.OneLagrangian.ways_share
#print axioms RH.OneLagrangian.cell_and_network
#print axioms RH.OneLagrangian.which_network
