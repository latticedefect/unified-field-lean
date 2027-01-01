import Vendor.Whole.Jan01.SchrodingerJoin.Clock

/-!
# Where the probability goes: the current of Schrödinger's equation, and the count that hopping keeps

**In plain words.** `|ψ|²` at a place changes only by what flows in and out: `∂_t |ψ|² + Σ ∂_i jᵢ = 0` with the flow `jᵢ = Im(ψ* ∂_i ψ)/m`, for every solution and every real potential. The hopping particle keeps the total `Σ |u|²` exactly.

* **`current`**: for the solutions that the lattice follows (`lattice_follows`). It is items §2.9.8b and T.9a of `docs/DERIVATION_CHAIN_CLEAN.md` (`dag/plans/2027-01-01_derivation_chain_work_list.md`, item 10), for the equation with a potential.
* **`two_pictures`**: in every world Heisenberg's picture, where the observable moves, and Schrödinger's, where the state moves, give one mean.
* **`hop_keeps`**: the same on the lattice, for the total, with any potential that may change in time.

**What it teaches.** A real potential moves the particle and makes none. Both statements are that one fact: the mean of the energy is real.

**What it is not.** No field of light: the current here has no vector potential in it. Classical.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SchrodingerJoin

open Finset

/-- **The flow of probability** along the axis `i`: `Im(ψ* ∂_i ψ)/m`. -/
def flux (m : ℝ) (i : Fin 3) (ψ : Event → ℂ) (p : Event) : ℝ := (star (ψ p) * along (ax i) ψ p).im / m

/-- **Nothing is made and nothing is lost**: `∂_t |ψ|² + Σ ∂_i jᵢ = 0` at every event where `ψ` solves Schrödinger's equation with a real potential. -/
theorem current {m : ℝ} {ψ : Event → ℂ} {V : Event → ℝ} (smooth : ContDiff ℝ 2 ψ) {p : Event}
    (sol : Complex.I * along (1, 0) ψ p = -(1 / (2 * m) : ℝ) * lap ψ p + V p * ψ p) :
    deriv (fun s : ℝ => ‖ψ (p + s • ((1, 0) : Event))‖ ^ 2) 0 + ∑ i, deriv (fun s : ℝ => flux m i ψ (p + s • ax i)) 0 = 0 := by
  have s1 : ContDiff ℝ 1 ψ := smooth.of_le (by norm_num)
  have h0 : deriv (fun s : ℝ => ‖ψ (p + s • ((1, 0) : Event))‖ ^ 2) 0 = 2 * (star (ψ p) * along (1, 0) ψ p).re := by
    rw [(along_line s1 p (1, 0) 0).norm_sq.deriv, zero_smul, add_zero, Complex.inner, Complex.star_def, mul_comm (along _ _ _)]
  have h1 : ∀ i, deriv (fun s : ℝ => flux m i ψ (p + s • ax i)) 0 = (star (ψ p) * along (ax i) (along (ax i) ψ) p).im / m := fun i => by
    have a := along_line s1 p (ax i) 0
    have b := along_line (along_smooth (k := 1) (by exact_mod_cast smooth) (ax i)) p (ax i) 0
    have c := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (a.star.mul b)).div_const m
    refine c.deriv.trans ?_
    simp only [zero_smul, add_zero, Complex.imCLM_apply, Complex.add_im]
    congr 1
    have z : (star (along (ax i) ψ p) * along (ax i) ψ p).im = 0 := by rw [Complex.star_def, Complex.conj_mul']; norm_cast
    rw [z, zero_add]
  have h2 : along (1, 0) ψ p = -Complex.I * (-(1 / (2 * m) : ℝ) * lap ψ p + V p * ψ p) := by
    rw [← sol, ← mul_assoc, neg_mul, Complex.I_mul_I]; ring
  have h3 : star (ψ p) * along (1, 0) ψ p = ((1 / (2 * m) : ℝ) : ℂ) * (Complex.I * (star (ψ p) * lap ψ p)) - ((V p * ‖ψ p‖ ^ 2 : ℝ) : ℂ) * Complex.I := by
    have e : ((‖ψ p‖ ^ 2 : ℝ) : ℂ) = star (ψ p) * ψ p := by rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    rw [h2, Complex.ofReal_mul, e]; ring
  have h4 : ∑ i, (star (ψ p) * along (ax i) (along (ax i) ψ) p).im / m = (star (ψ p) * lap ψ p).im / m := by
    rw [← Finset.sum_div, ← Complex.im_sum, ← Finset.mul_sum]; rfl
  rw [h0, Finset.sum_congr rfl fun i _ => h1 i, h4, h3, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.I_re]
  ring

/-- **Hopping keeps the total** `Σ |u|²`, in any potential, also one that changes in time. -/
theorem hop_keeps {n : ℕ} [NeZero n] (m a : ℝ) {V : Site n → ℝ} {u : ℝ → Site n → ℂ} {t : ℝ} (hu : ∀ x, HasDerivAt (fun s => u s x) (-Complex.I * en m a V (u t) x) t) :
    HasDerivAt (fun s => ∑ x, ‖u s x‖ ^ 2) 0 t := by
  refine (HasDerivAt.fun_sum fun x _ => (hu x).norm_sq).congr_deriv ?_
  have h := en_real m a V (u t)
  rw [Complex.im_sum] at h
  rw [← Finset.mul_sum, ← h, mul_eq_mul_left_iff.2 (Or.inl (Finset.sum_congr rfl fun x _ => ?_)), h, mul_zero]
  rw [Complex.inner, mul_comm, ← Complex.star_def, show star (u t x) * (-Complex.I * en m a V (u t) x) = -Complex.I * (star (u t x) * en m a V (u t) x) by ring]
  simp

open RH.FrontPage in
open scoped InnerProductSpace in
/-- **Two pictures, one mean.** Move the observable with the clock and keep the state, or move the state back with the clock and keep the observable: every mean is the same, in every world. -/
theorem two_pictures (W : World) (x : W.Space) (b : W.Observable) (t : ℝ) : ⟪x, W.later t b x⟫_ℂ = ⟪W.clock (-t) x, b (W.clock (-t) x)⟫_ℂ := by
  have z : W.clock 0 x = x := by have := W.turns.add 0 0 x; rw [add_zero] at this; exact ((W.clock 0).injective this).symm
  have h : (W.clock t).symm x = W.clock (-t) x := by rw [LinearIsometryEquiv.symm_apply_eq, ← W.turns.add, add_neg_cancel, z]
  show ⟪x, W.clock t (b ((W.clock t).symm x))⟫_ℂ = _
  rw [h, ← LinearIsometryEquiv.inner_map_map (W.clock t) (W.clock (-t) x), ← h, LinearIsometryEquiv.apply_symm_apply]

end RH.SchrodingerJoin

#print axioms RH.SchrodingerJoin.current
#print axioms RH.SchrodingerJoin.hop_keeps
#print axioms RH.SchrodingerJoin.two_pictures
