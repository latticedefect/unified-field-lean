import Vendor.Whole.Jan01.SchrodingerJoin.Current
import Vendor.Whole.Jan01.ClosedSums.Closed

/-!
# The hopping particle's probability is a current of the lattice: Schrödinger's law under Gauss's

`RH.ClosedSums.current_iff` is the one law behind what a closed space cannot hold: charge, colour, the momentum of a Gowdy universe, the degree of a shtuka with infinity. Here quantum mechanics is put on it.

* `hopFlux`: what goes over the link from `x` to its neighbour `x + v`: `Im(ψ̄(x) ψ(x + v))/(8 m a²)`.
* **`hop_current`**: on the face-centred lattice closed on itself, in any real potential, `|ψ(x)|²` changes at each place by what flows in less what flows out over the twelve links.
* **`hop_balanced`**: so the rate of change of `|ψ|²` is a source that sums to zero over each joined piece. That the total is kept, `RH.SchrodingerJoin.hop_keeps`, is its sum over the whole.

**What it teaches.** That nothing is lost is a law at each place and not only of the whole, and it is the same theorem that says a closed universe has no charge.

**Triviality check.** One line of algebra at each place, `∂_t |ψ|² = 2 Im(ψ̄ Hψ)`, and the tree's `balanced_div`. `RH.SchrodingerJoin.current` is the same for the equation in space.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.HopCurrent

open Finset RH.SchrodingerJoin RH.ClosedSums

variable {n : ℕ} [NeZero n]

/-- The links: a place and one of its twelve neighbours. -/
abbrev Link (n : ℕ) := Site n × Fin 12

/-- **The flow of probability over a link.** -/
def hopFlux (m a : ℝ) (w : Site n → ℂ) (e : Link n) : ℝ := (star (w e.1) * w (e.1 + hz n e.2)).im / (8 * m * a ^ 2)

omit [NeZero n] in
theorem flux_back (m a : ℝ) (w : Site n → ℂ) (x : Site n) (v : Fin 12) : hopFlux m a w (x + hz n v, opp v) = -hopFlux m a w (x, v) := by
  simp only [hopFlux, hz_opp, add_neg_cancel_right]
  rw [← neg_div]
  congr 1
  simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- What flows out of a place less what flows in is twice what goes over its twelve links. -/
theorem div_hop (m a : ℝ) (w : Site n → ℂ) (x : Site n) :
    div (fun e : Link n => e.1) (fun e => e.1 + hz n e.2) (hopFlux m a w) x = 2 * ∑ v, hopFlux m a w (x, v) := by
  simp only [div, Fintype.sum_prod_type, sum_sub_distrib]
  have h1 : ∑ y : Site n, ∑ v, (if y = x then hopFlux m a w (y, v) else 0) = ∑ v, hopFlux m a w (x, v) := by
    rw [sum_comm]; simp only [sum_ite_eq', mem_univ, if_true]
  have h2 : ∑ y : Site n, ∑ v, (if y + hz n v = x then hopFlux m a w (y, v) else 0) = -∑ v, hopFlux m a w (x, v) := by
    rw [sum_comm, ← sum_neg_distrib, ← sum_opp]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_eq_single (x - hz n (opp v)) (fun y _ hy => if_neg fun h => hy (eq_sub_of_add_eq h)) (by simp), if_pos (sub_add_cancel _ _)]
    have := flux_back m a w x v
    rwa [show x - hz n (opp v) = x + hz n v by rw [hz_opp, sub_neg_eq_add]]
  have k : (∑ y : Site n, ∑ v, if y = x then hopFlux m a w (y, v) else 0) - (∑ y : Site n, ∑ v, if y + hz n v = x then hopFlux m a w (y, v) else 0) = 2 * ∑ v, hopFlux m a w (x, v) := by
    rw [h1, h2]; ring
  convert k

/-- **At each place `|ψ|²` changes by what flows in less what flows out.** -/
theorem hop_current (m a : ℝ) {V : Site n → ℝ} {u : ℝ → Site n → ℂ} {t : ℝ} (hu : ∀ x, HasDerivAt (fun s => u s x) (-Complex.I * en m a V (u t) x) t) (x : Site n) :
    HasDerivAt (fun s => ‖u s x‖ ^ 2) (-div (fun e : Link n => e.1) (fun e => e.1 + hz n e.2) (hopFlux m a (u t)) x) t := by
  refine (hu x).norm_sq.congr_deriv ?_
  rw [div_hop, Complex.inner]
  have h3 : star (u t x) * u t x = ((‖u t x‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
  have e : star (u t x) * en m a V (u t) x = ((-(1 / (2 * m)) * (1 / (4 * a ^ 2)) : ℝ) : ℂ) * (∑ v, star (u t x) * u t (x + hz n v)) +
      (((12 * (1 / (2 * m) * (1 / (4 * a ^ 2))) + V x) * ‖u t x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul (12 * (1 / (2 * m) * (1 / (4 * a ^ 2))) + V x), ← h3, en, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    push_cast; ring
  have i : (star (u t x) * en m a V (u t) x).im = -(1 / (2 * m)) * (1 / (4 * a ^ 2)) * ∑ v, (star (u t x) * u t (x + hz n v)).im := by
    rw [e, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.im_sum, add_zero]
  have k : (starRingEnd ℂ (u t x) * (-Complex.I * en m a V (u t) x)).re = (star (u t x) * en m a V (u t) x).im := by
    rw [← Complex.star_def, show star (u t x) * (-Complex.I * en m a V (u t) x) = -Complex.I * (star (u t x) * en m a V (u t) x) by ring]
    simp
  rw [mul_comm (-Complex.I * en m a V (u t) x), k, i]
  simp only [hopFlux]
  rw [← sum_div]
  by_cases hm : m = 0
  · subst hm; simp
  by_cases h0 : a = 0
  · subst h0; simp
  field_simp
  ring

/-- **The rate of change of `|ψ|²` is a source that Gauss's law allows**: it sums to zero over each joined piece. -/
theorem hop_balanced (m a : ℝ) (w : Site n → ℂ) :
    Balanced (fun e : Link n => e.1) (fun e => e.1 + hz n e.2) Set.univ (fun x => -div (fun e : Link n => e.1) (fun e => e.1 + hz n e.2) (hopFlux m a w) x) := by
  have h := balanced_div (src := fun e : Link n => e.1) (tgt := fun e => e.1 + hz n e.2) (on := Set.univ) (j := -hopFlux m a w) fun e he => absurd (Set.mem_univ e) he
  rw [RH.ClosedSums.div_neg] at h
  exact h

/-- So the whole of it is kept: `RH.SchrodingerJoin.hop_keeps`, from the law at each place. -/
theorem total_kept (m a : ℝ) {V : Site n → ℝ} {u : ℝ → Site n → ℂ} {t : ℝ} (hu : ∀ x, HasDerivAt (fun s => u s x) (-Complex.I * en m a V (u t) x) t) :
    HasDerivAt (fun s => ∑ x, ‖u s x‖ ^ 2) 0 t := by
  refine (HasDerivAt.fun_sum fun x _ => hop_current m a hu x).congr_deriv ?_
  have h := sum_mul_div (src := fun e : Link n => e.1) (tgt := fun e => e.1 + hz n e.2) (fun _ => (1 : ℝ)) (hopFlux m a (u t))
  simp only [one_mul, sub_self, zero_mul, sum_const_zero] at h
  rw [sum_neg_distrib, h, neg_zero]

end RH.NightSpace.HopCurrent

#print axioms RH.NightSpace.HopCurrent.div_hop
#print axioms RH.NightSpace.HopCurrent.hop_current
#print axioms RH.NightSpace.HopCurrent.hop_balanced
#print axioms RH.NightSpace.HopCurrent.total_kept
