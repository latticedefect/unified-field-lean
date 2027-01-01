import Vendor.Whole.Dec31.UnfoldedOnly.Only
import Vendor.Whole.Dec31.UnfoldedLimit.Examples

/-!
# Root II on the lattice relabelled together, both halves, and a universe that crosses a wall

* `EveryFollowedU`, `everyFollowedU`: every Gowdy vacuum metric that no relabelling fixes as a whole at any time is followed by unit states of bounded energy.
* **`RootIIUnfolded`**, **`rootIIUnfolded`**: observables, evolutions and numbers of points for which every such metric is followed, and what is followed solves Einstein's field equations. No hypothesis.
* `offWalls_of_inTable`: a metric in one copy of the table is off the walls, so the second half has the old case in it.
* `line_wall`, `wavy_offWalls`, **`wavy_both`**: the vacuum metric that crosses the wall `|z| = 1` is followed by states of bounded energy and meets the hypothesis of the second half. So both halves speak of it, and the table's theorem `rootIIJoint` does not.

**What it teaches.** On the table Root II was a theorem about universes that stay in one room. Here the rooms are gone: the lattice forgets the labels of the whole of space, and what it follows, and only what it follows, moves by Einstein's equations, through the walls.

**What it is not.** Metrics on a wall over an open piece of space and time; the momentum constraint and the equations for `λ`; a statement at a fixed `ħ`. In the first half the bounded energy is for the evolution that the tree constructs (`exists_falling_flow`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow
open RH.GravityLaw.UnfoldedLimit (FollowsU Moves exists_follow wavy_moves wavy_not_inTable wavyPt wavyPt_re wavyPt_im three_lt_mode)
open RH.GravityLaw.EinsteinLimit (ptsN ptsN_ge obsO obsO_separating)
open RH.GravityLaw.Gowdy (late mode wavyP wavyL)
open RH.GravityLaw.HoleTable (noCopy)
open RH.GravityLaw.WallCrossing (noCopy_iff_swap)

open scoped Topology ContDiff MatrixGroups

/-- **Every solution that no relabelling fixes is followed by unit states of bounded energy.** -/
def EveryFollowedU (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (N : ℝ → ℕ) : Prop := ∀ (P P' lam : Coord 2 → ℝ) (T0 τ₀ τ₁ : ℝ),
  (∀ r ∈ late T0, ContDiffAt ℝ 3 P r) → (∀ r ∈ late T0, ContDiffAt ℝ 3 P' r) → (∀ r ∈ late T0, ContDiffAt ℝ 2 lam r) →
  (∀ t x, T0 < t → P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) → (∀ t x, T0 < t → P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) →
  IsVacuum (Gowdy.gowdy P P' lam) (Gowdy.base ⁻¹' late T0) → T0 < τ₀ → τ₀ ≤ τ₁ → Moves (fun r => gowdyPt P P' (Gowdy.pt r.1 r.2)) τ₀ τ₁ →
  ∃ x, FollowsU L f V N x P P' τ₀ τ₁

theorem everyFollowedU {L : ℝ} (hL : 0 < L) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n)
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) (hF : ∀ ħ, 0 < ħ → ∀ n, Falls ħ n (V ħ n)) : EveryFollowedU L f V ptsN := by
  intro P P' lam T0 τ₀ τ₁ hP hP' hl pP pP' hvac h0 h01 hmov
  obtain ⟨x, h1, h2, h3⟩ := exists_follow hL f V hV hP hP' hl pP pP' hvac h0 h01 hmov
  exact ⟨x, h1, h2 hF, h3⟩

/-- **Root II on the lattice relabelled together, with the two limits taken together**: for every length of the circle there are observables that separate the points of the table, evolutions of all the lattices, and at least `ħ^(−α)` points, such that as `ħ → 0` every Gowdy vacuum metric that no relabelling fixes is
followed by unit states of bounded energy, and what such states follow, off the walls up to limits, solves Einstein's field equations for `P` and `P'`. -/
def RootIIUnfolded : Prop := ∀ L : ℝ, 0 < L → ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n) (N : ℝ → ℕ),
  Separating f ∧ (∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧
  (∃ α : ℝ, 0 < α ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ (-α) ≤ N ħ) ∧ EveryFollowedU L f V N ∧ OnlySolutionsU L f V N

/-- The evolutions. -/
theorem exists_falling {L : ℝ} (hL : 0 < L) : ∃ V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n,
    (∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧ ∀ ħ, 0 < ħ → ∀ n, Falls ħ n (V ħ n) := by
  classical
  have key : ∀ ħ n, ∃ V, 0 < ħ → IsUnfoldedFlow L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V ∧ Falls ħ n V := fun ħ n => by
    by_cases hħ : 0 < ħ
    · obtain ⟨V, hV⟩ := exists_falling_flow hL hħ n
      exact ⟨V, fun _ => hV⟩
    · exact ⟨fun _ _ => 1, fun h => absurd h hħ⟩
  choose V hV using key
  exact ⟨V, fun ħ h n => (hV ħ n h).1, fun ħ h n => (hV ħ n h).2⟩

/-- **Root II on the lattice relabelled together.** No hypothesis. -/
theorem rootIIUnfolded : RootIIUnfolded := fun L hL => by
  obtain ⟨V, hV, hF⟩ := exists_falling hL
  exact ⟨obsO, V, ptsN, obsO_separating, hV, ⟨1 / 49, by norm_num, .of_forall ptsN_ge⟩, everyFollowedU hL obsO V hV hF, onlySolutionsU hL V hV⟩

/-! ## The hypothesis of the second half -/

/-- A metric in one copy of the table is off the walls. -/
theorem offWalls_of_inTable {P P' : Coord 2 → ℝ} {τ₀ τ₁ : ℝ} (h : EinsteinLimit.InTable P P' τ₀ τ₁) : OffWalls P P' τ₀ τ₁ := fun r hr => by
  obtain ⟨g, hg⟩ := h
  exact subset_closure ⟨g, hg r.1 (Ioo_subset_Icc_self hr) r.2⟩

/-- **On the line `x = 1/4` a swap fixes at most one height**: that line lies on no wall, and crosses each wall once. -/
theorem line_wall {g : W} (hg : chi g = -1) {z w : ℍ} (hz : z.re = 1 / 4) (hw : w.re = 1 / 4) (fz : g • z = z) (fw : g • w = w) : z.im = w.im := by
  obtain ⟨s, h | h⟩ := W_cases g
  · rw [h.1] at hg; norm_num at hg
  obtain ⟨a, b, c, d, ha, hb, hc, hd⟩ : ∃ a b c d : ℤ, a = s 0 0 ∧ b = s 0 1 ∧ c = s 1 0 ∧ d = s 1 1 := ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
  have hdet : a * d - b * c = 1 := by
    have := s.2
    rw [Matrix.det_fin_two] at this
    rw [ha, hb, hc, hd]; exact this
  have key : ∀ v : ℍ, v.re = 1 / 4 → g • v = v → (a : ℝ) = d ∧ (a : ℝ) / 2 + b + c * (1 / 16 + v.im ^ 2) = 0 := fun v hv hf => by
    have h1 : ((s • v : ℍ) : ℂ) = ((a : ℝ) * v + (b : ℝ)) / ((c : ℝ) * v + (d : ℝ)) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, ha, hb, hc, hd]; simp
    have h2 : (v : ℂ) = -(starRingEnd ℂ) ((s • v : ℍ) : ℂ) := by
      conv_lhs => rw [← hf, h.2, UpperHalfPlane.coe_J_smul]
    have hden : ((c : ℝ) : ℂ) * v + ((d : ℝ) : ℂ) ≠ 0 := EinsteinLimit.moebius_ne (α := a) (β := b) (by exact_mod_cast hdet) v.im_pos
    have h3 : (starRingEnd ℂ) (v : ℂ) * (((c : ℝ) : ℂ) * v + ((d : ℝ) : ℂ)) = -(((a : ℝ) : ℂ) * v + ((b : ℝ) : ℂ)) := by
      have h4 : (starRingEnd ℂ) (v : ℂ) = -((((a : ℝ) : ℂ) * v + ((b : ℝ) : ℂ)) / (((c : ℝ) : ℂ) * v + ((d : ℝ) : ℂ))) := by
        rw [← h1, h2, map_neg, Complex.conj_conj]
      rw [h4, neg_mul, div_mul_cancel₀ _ hden]
    have hr : (v : ℂ).re = 1 / 4 := hv
    have hi : (v : ℂ).im = v.im := rfl
    have e1 := congrArg Complex.re h3
    have e2 := congrArg Complex.im h3
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, hr, hi] at e1 e2
    have hy := v.im_pos
    have e3 : (a : ℝ) = d := mul_right_cancel₀ hy.ne' (by linarith)
    exact ⟨e3, by rw [← e3] at e1; linarith⟩
  obtain ⟨k1, k2⟩ := key z hz fz
  obtain ⟨-, k3⟩ := key w hw fw
  have hc0 : (c : ℝ) ≠ 0 := fun e => by
    rw [e, zero_mul, add_zero] at k2
    have i1 : a = d := by exact_mod_cast k1
    have i2 : c = 0 := by exact_mod_cast e
    have i3 : a + 2 * b = 0 := by
      have : (a : ℝ) + 2 * b = 0 := by linarith
      exact_mod_cast this
    have i4 : a * a = 1 := by rw [i2, mul_zero, sub_zero, ← i1] at hdet; exact hdet
    have i5 : 4 * (b * b) = 1 := by rw [show a = -(2 * b) by linarith] at i4; linarith
    omega
  have k4 : z.im ^ 2 = w.im ^ 2 := by
    have := mul_left_cancel₀ hc0 (show (c : ℝ) * (1 / 16 + z.im ^ 2) = c * (1 / 16 + w.im ^ 2) by linarith)
    linarith
  exact (pow_left_inj₀ z.im_pos.le w.im_pos.le two_ne_zero).1 k4

theorem countable_cos (c : ℝ) : {θ : ℝ | Real.cos θ = c}.Countable := by
  rcases Set.eq_empty_or_nonempty {θ : ℝ | Real.cos θ = c} with h | ⟨θ₀, h⟩
  · rw [h]; exact countable_empty
  have h : Real.cos θ₀ = c := h
  refine ((countable_range fun k : ℤ => 2 * (k : ℝ) * Real.pi + θ₀).union (countable_range fun k : ℤ => 2 * (k : ℝ) * Real.pi - θ₀)).mono fun θ hθ => ?_
  have hθ : Real.cos θ = c := hθ
  obtain ⟨k, hk⟩ := Real.cos_eq_cos_iff.1 (h.trans hθ.symm)
  rcases hk with hk | hk
  · exact Or.inl ⟨k, hk.symm⟩
  · exact Or.inr ⟨k, hk.symm⟩

/-- **The vacuum metric that crosses the wall has no open piece on the walls.** -/
theorem wavy_offWalls {τ₀ τ₁ : ℝ} (h0 : 0 ≤ τ₀) : OffWalls (wavyP (-1)) (fun _ => 1 / 4) τ₀ τ₁ := by
  rintro ⟨t, θ⟩ ht
  have hm := three_lt_mode (h0.trans ht.1.le)
  have hc : {θ : ℝ | wavyPt t θ ∈ noCopy}.Countable := by
    refine (countable_iUnion fun g : {g : W // chi g = -1} => (?_ : {θ : ℝ | g.1 • wavyPt t θ = wavyPt t θ}.Countable)).mono fun θ hθ => ?_
    · rcases Set.eq_empty_or_nonempty {θ : ℝ | g.1 • wavyPt t θ = wavyPt t θ} with h | ⟨θ₀, h⟩
      · rw [h]; exact countable_empty
      refine (countable_cos (Real.cos θ₀)).mono fun θ hθ => ?_
      have h1 := line_wall g.2 (wavyPt_re t θ) (wavyPt_re t θ₀) hθ h
      rw [wavyPt_im, wavyPt_im] at h1
      have h2 := Real.exp_injective h1
      exact mul_left_cancel₀ (show mode t ≠ 0 by linarith) (by linarith)
    · obtain ⟨g, hg, hf⟩ := (noCopy_iff_swap _).1 hθ
      exact mem_iUnion.2 ⟨⟨g, hg⟩, hf⟩
  refine map_mem_closure (f := fun y : ℝ => (t, y)) (by fun_prop) ((hc.dense_compl ℝ) θ) fun y hy => ?_
  have hy : ¬ ∀ g : W, g • wavyPt t y ∉ tile := hy
  push Not at hy
  exact hy

/-- **A vacuum universe across a wall is in both halves**: from any time of `[0, 1]` to any later time it is in no single copy of the table, unit states of bounded energy follow it, and it meets the hypothesis on the walls of the second half. -/
theorem wavy_both (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HU n ≃ₗᵢ[ℂ] HU n)
    (hV : ∀ ħ, 0 < ħ → ∀ n, IsUnfoldedFlow (2 * Real.pi) (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) (hF : ∀ ħ, 0 < ħ → ∀ n, Falls ħ n (V ħ n)) {τ₀ τ₁ : ℝ} (h0 : τ₀ ∈ Icc (0 : ℝ) 1) (h1 : τ₀ ≤ τ₁) :
    ¬EinsteinLimit.InTable (wavyP (-1)) (fun _ => 1 / 4) τ₀ τ₁ ∧ OffWalls (wavyP (-1)) (fun _ => 1 / 4) τ₀ τ₁ ∧ ∃ x, FollowsU (2 * Real.pi) f V ptsN x (wavyP (-1)) (fun _ => 1 / 4) τ₀ τ₁ := by
  obtain ⟨a1, a2, a3, a4, -, a6, -⟩ := wavy_vacuum_in_table (-1) (2 * Real.pi + 1) (2 * Real.pi + 1) (by linarith)
  exact ⟨wavy_not_inTable h0 h1, wavy_offWalls h0.1, everyFollowedU Real.two_pi_pos f V hV hF (wavyP (-1)) (fun _ => 1 / 4) (wavyL (-1)) (-1) τ₀ τ₁ a1 a2 a3 a4 (fun _ _ _ => rfl) a6
    (by linarith [h0.1]) h1 (wavy_moves h0.1)⟩

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.rootIIUnfolded
#print axioms RH.GravityLaw.UnfoldedOnly.wavy_offWalls
#print axioms RH.GravityLaw.UnfoldedOnly.wavy_both
