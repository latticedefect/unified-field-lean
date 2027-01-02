import Mathlib
import Vendor.Whole.Dec31.ThesisCh6.Interlace
import Vendor.Whole.Dec31.ThesisCh6.Algebraic
import Vendor.Whole.Dec31.ThesisCh6.Sectors
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 6 (September text, α from the 167 network): the roots of the α polynomial interlace the spectrum (item 171)

The α equation `β = 137 + δ + Tr[B(βI − B)⁻¹]` clears to `F(β) = (β − c)P(β) − βP′(β) = 0` with `c = 122 + δ` and `P` the
characteristic polynomial of `B₂(167)` (`Algebraic.root_of_fixed`). Off the poles `S = {0} ∪ spec B₂(167)`,
`F(β) = −βP(β)·g(β)` with `g(β) = c/β + Σ_i 1/(β − λ_i) − 1` (`F_eval`), the function of the level-free
`Interlace` lemma with weight `c` at `0` and `1` at each eigenvalue. So, for every `c > 0`:

* between any two consecutive poles `F` has exactly one root, and above the largest pole `3` exactly one, the α⁻¹ root
  (`alpha_interlace`, `alpha_root_above`);
* the spectrum is simple — `Q_b ≡ 16 − 64x mod x² + x − 1` and `Q_b(3) = 8217`, so the fifteen eigenvalues are distinct
  (`spec_injective`) — and `0` is not an eigenvalue (`spec_ne_zero`), so the poles are sixteen; and `F` has no root below
  the lowest pole (`no_root_below`). (That `F` does not vanish at the poles themselves is not proved here.)

With the 16 poles this is the chapter's "the other fifteen roots interlace the spectrum": 16 real roots, one in each of the
15 gaps of `{0} ∪ spec` and one above `3`, for the degree-16 `F` (`Algebraic.F0Z_natDegree` at `δ = 0`).

**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹; the table was chosen with the value of 2018 in view, so its agreement with that value is no test.
-/

namespace RH.ThesisCh6.InterlaceAlpha

open Polynomial Real Set RH.GapSurvival RH.ThesisCh4 RH.ThesisCh6.Interlace RH.ThesisCh6.Algebraic

/-! ## The spectrum is simple and avoids 0 -/

theorem qb_golden_rem (t : ℝ) : qb.eval t = (t ^ 10 - 3 * t ^ 9 - 13 * t ^ 8 + 43 * t ^ 7 + 47 * t ^ 6 - 193 * t ^ 5 -
    37 * t ^ 4 + 291 * t ^ 3 + 35 * t ^ 2 - 177 * t + 7) * (t ^ 2 + t - 1) + (16 - 64 * t) := by
  rw [qb_eval]; ring

/-- `Q_b` has no golden root: modulo `x² + x − 1` it is `16 − 64x`, which vanishes only at `1/4`. -/
theorem qb_ne_at_golden {t : ℝ} (ht : t ^ 2 + t - 1 = 0) : qb.eval t ≠ 0 := by
  rw [qb_golden_rem, ht, mul_zero, zero_add]
  intro h
  have : t = 1 / 4 := by linarith
  subst this; norm_num at ht

theorem qb_ne_at_three : qb.eval 3 ≠ 0 := by rw [qb_eval]; norm_num

theorem qb_ne_at_zero : qb.eval 0 ≠ 0 := by rw [qb_eval]; norm_num

theorem gp_golden : gp ^ 2 + gp - 1 = 0 := by have := RH.ThesisCh6.Sectors.gp_sq; linarith
theorem gm_golden : gm ^ 2 + gm - 1 = 0 := by have := RH.ThesisCh6.Sectors.gm_sq; linarith

/-- **The spectrum is simple**: the fifteen eigenvalues `3, 1/φ, −φ` and the twelve roots of `Q_b` are distinct. -/
theorem spec_nodup : (Finset.univ.val.map spec167).Nodup := by
  rw [← RH.ThesisCh6.Sectors.roots_eq_spec, charpoly_roots]
  obtain ⟨x, hx, hroots, -⟩ := qb_roots_eq
  have hq : qb.roots.Nodup := by rw [hroots]; exact Multiset.Nodup.map hx.injective Finset.univ.nodup
  have hnot : ∀ t, qb.eval t ≠ 0 → t ∉ qb.roots := fun t h ht => h ((mem_roots qb_ne_zero).1 ht)
  have h3 := hnot 3 qb_ne_at_three
  have hp := hnot gp (qb_ne_at_golden gp_golden)
  have hm := hnot gm (qb_ne_at_golden gm_golden)
  have hgp := gp_pos
  have hgm := gm_neg
  have hgp3 : gp < 3 := RH.ThesisCh6.Sectors.gp_lt_three
  rw [Multiset.nodup_add]
  refine ⟨?_, hq, ?_⟩
  · simp only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Multiset.nodup_singleton, and_true, not_or]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · refine Multiset.disjoint_left.2 fun {t} ht => ?_
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact h3
    · exact hp
    · exact hm

theorem spec_injective : Function.Injective spec167 := by
  intro i j h
  by_contra hne
  have := spec_nodup
  rw [Multiset.nodup_map_iff_inj_on Finset.univ.nodup] at this
  exact hne (this i (by simp) j (by simp) h)

theorem spec_ne_zero (i : Fin 15) : spec167 i ≠ 0 := by
  intro h
  have hm : spec167 i ∈ RH.ThesisCh4.BR.charpoly.roots := by
    rw [RH.ThesisCh6.Sectors.roots_eq_spec]; exact Multiset.mem_map.2 ⟨i, by simp, rfl⟩
  rw [charpoly_roots, h, Multiset.mem_add] at hm
  rcases hm with hm | hm
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
    have h1 := gp_pos
    have h2 := gm_neg
    rcases hm with hm | hm | hm <;> linarith
  · exact qb_ne_at_zero ((mem_roots qb_ne_zero).1 hm)

/-! ## The α polynomial as `−βP(β)g(β)` -/

/-- The poles `{0} ∪ spec B₂(167)`. -/
noncomputable def S : Finset ℝ := insert 0 (Finset.univ.image spec167)

/-- The weights: `c` at `0`, `1` at each eigenvalue. -/
noncomputable def w (c : ℝ) (p : ℝ) : ℝ := if p = 0 then c else 1

theorem zero_not_mem_image : (0 : ℝ) ∉ Finset.univ.image spec167 := by
  simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  exact fun i h => spec_ne_zero i h

theorem w_pos {c : ℝ} (hc : 0 < c) : ∀ p ∈ S, 0 < w c p := by
  intro p _; unfold w; split_ifs <;> linarith

theorem S_le_three : ∀ p ∈ S, p ≤ 3 := by
  intro p hp
  simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hp
  rcases hp with rfl | ⟨i, rfl⟩
  · norm_num
  · exact spec167_le i

theorem three_mem_S : (3 : ℝ) ∈ S := by
  have hm : (3 : ℝ) ∈ RH.ThesisCh4.BR.charpoly.roots := by rw [charpoly_roots]; simp
  rw [RH.ThesisCh6.Sectors.roots_eq_spec] at hm
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hm
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)

theorem zero_mem_S : (0 : ℝ) ∈ S := Finset.mem_insert_self _ _

theorem spec_mem_S (i : Fin 15) : spec167 i ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem g_eq {c β : ℝ} (hβ : β ∉ S) :
    g S (w c) β = c / β + ∑ i, 1 / (β - spec167 i) - 1 := by
  unfold g S
  rw [Finset.sum_insert zero_not_mem_image, Finset.sum_image (fun i _ j _ h => spec_injective h)]
  have : ∀ i, w c (spec167 i) / (β - spec167 i) = 1 / (β - spec167 i) := fun i => by
    unfold w; rw [if_neg (spec_ne_zero i)]
  rw [Finset.sum_congr rfl fun i _ => this i]
  simp only [w, if_pos rfl, sub_zero, ite_true]

theorem F_eval_gen (Q : ℝ[X]) (hQ : ((Finset.univ.val.map spec167).map fun a => X - C a).prod = Q) {c β : ℝ}
    (hβ : β ∉ S) : ((X - C c) * Q - X * Q.derivative).eval β = -β * Q.eval β * g S (w c) β := by
  have hβ0 : β ≠ 0 := by rintro rfl; exact hβ zero_mem_S
  have hspec : ∀ t ∈ Finset.univ.val.map spec167, t ≠ β := by
    intro t ht h
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ht
    exact hβ (by rw [← h]; exact spec_mem_S i)
  have hsum := RH.ThesisCh6.Sectors.sum_inv_sub_roots _ hspec
  rw [hQ, Multiset.map_map] at hsum
  have hsum' : ∑ i, 1 / (β - spec167 i) = Q.derivative.eval β / Q.eval β := by
    rw [← hsum]; simp [Finset.sum_eq_multiset_sum, Function.comp]
  have hP : Q.eval β ≠ 0 := by
    rw [← hQ, eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨t, ht, h0⟩ := Multiset.mem_map.1 h
    simp only [Function.comp, Multiset.mem_map] at ht h0
    obtain ⟨i, -, rfl⟩ := ht
    simp only [eval_sub, eval_X, eval_C] at h0
    exact hspec _ (Multiset.mem_map.2 ⟨i, by simp, rfl⟩) (by linarith)
  have hF : ((X - C c) * Q - X * Q.derivative).eval β = (β - c) * Q.eval β - β * Q.derivative.eval β := by
    rw [eval_sub, eval_mul, eval_mul, eval_sub, eval_X, eval_C]
  rw [g_eq hβ, hsum', hF]
  generalize Q.eval β = p at hP ⊢
  generalize Q.derivative.eval β = d
  field_simp
  ring

/-- **Off the poles, `F(β) = −βP(β)g(β)`.** -/
theorem F_eval {c β : ℝ} (hβ : β ∉ S) :
    ((X - C c) * P - X * P.derivative).eval β = -β * P.eval β * g S (w c) β :=
  F_eval_gen P charpoly_prod hβ

/-! ## Interlacing -/

theorem F_root_off_poles {c β : ℝ} (hβ : β ∉ S) : ((X - C c) * P - X * P.derivative).eval β = 0 ↔ g S (w c) β = 0 := by
  have hβ0 : β ≠ 0 := by rintro rfl; exact hβ zero_mem_S
  have hP : P.eval β ≠ 0 := by
    intro h
    have : β ∈ P.roots := (mem_roots (RH.ThesisCh6.Algebraic.P_eq_map ▸
      (RH.ThesisCh4.cpZ_monic.map _).ne_zero)).2 h
    rw [show P = RH.ThesisCh4.BR.charpoly from rfl, RH.ThesisCh6.Sectors.roots_eq_spec] at this
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 this
    exact hβ (spec_mem_S i)
  rw [F_eval hβ]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd (neg_eq_zero.1 h) hβ0
      · exact absurd h hP
    · exact h
  · intro h; rw [h, mul_zero]

/-- **Between consecutive poles, exactly one root of the α polynomial.** -/
theorem alpha_interlace {c : ℝ} (hc : 0 < c) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hab' : a < b)
    (hab : ∀ p ∈ S, p ∉ Ioo a b) : ∃! β, β ∈ Ioo a b ∧ ((X - C c) * P - X * P.derivative).eval β = 0 := by
  obtain ⟨β, ⟨hβ, hg⟩, huniq⟩ := root_between (w_pos hc) ha hb hab' hab
  have hoff : ∀ γ ∈ Ioo a b, γ ∉ S := fun γ hγ hS => hab γ hS hγ
  refine ⟨β, ⟨hβ, (F_root_off_poles (hoff β hβ)).2 hg⟩, fun γ ⟨hγ, hF⟩ => ?_⟩
  exact huniq γ ⟨hγ, (F_root_off_poles (hoff γ hγ)).1 hF⟩

/-- **Above the photon pole `3`, exactly one root: the α⁻¹ root.** -/
theorem alpha_root_above {c : ℝ} (hc : 0 < c) : ∃! β, 3 < β ∧ ((X - C c) * P - X * P.derivative).eval β = 0 := by
  obtain ⟨β, ⟨hβ, hg⟩, huniq⟩ := root_above (w_pos hc) three_mem_S S_le_three
  have hoff : ∀ γ, 3 < γ → γ ∉ S := fun γ hγ hS => by linarith [S_le_three γ hS]
  refine ⟨β, ⟨hβ, (F_root_off_poles (hoff β hβ)).2 hg⟩, fun γ ⟨hγ, hF⟩ => ?_⟩
  exact huniq γ ⟨hγ, (F_root_off_poles (hoff γ hγ)).1 hF⟩

/-- **No root below the lowest pole**: there every term of `g` is negative, so `g < −1`. -/
theorem no_root_below {c : ℝ} (hc : 0 < c) {β : ℝ} (hβ : ∀ p ∈ S, β < p) : ((X - C c) * P - X * P.derivative).eval β ≠ 0 := by
  have hoff : β ∉ S := fun h => lt_irrefl _ (hβ β h)
  rw [Ne, F_root_off_poles hoff]
  unfold g
  have : ∑ p ∈ S, w c p / (β - p) < 1 := by
    have : ∑ p ∈ S, w c p / (β - p) ≤ 0 :=
      Finset.sum_nonpos fun p hp => div_nonpos_of_nonneg_of_nonpos (w_pos hc p hp).le (by linarith [hβ p hp])
    linarith
  linarith

end RH.ThesisCh6.InterlaceAlpha
