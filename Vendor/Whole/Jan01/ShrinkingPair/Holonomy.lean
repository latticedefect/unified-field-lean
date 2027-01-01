import Vendor.Whole.Jan01.ShrinkingPair.SideBySide
import Vendor.Whole.Jan01.PairWaves.Interference
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Convex.Combination

/-!
# The holonomy of the bodies' force: it reads their energy, what cancels, and the gravitational wave

Tom, 2027-01-01: "the wave interfence we have that directed from the body and it holomoprhic holomony". `SideBySide.lean` has the force of `N` bodies as a holomorphic function with one pole for each, `Σ m_j/(ζ − a_j)` (`pole`). The integral of `ζⁿ` times it round a circle is its holonomy of order `n`.

* **`holonomy`**: round any circle it is `2πi Σ m_j a_jⁿ`, over the bodies inside (`turn`). What is outside does not count.
* **`loop_reads_energy`**: order `0`. In the exact field of `bodies_empty` the force round a loop is `−16πi` times the energy inside: the field carries the bodies' energies, and nothing else has to be put in.
* **`pair_turns`**: for two bodies on Kepler's circle the order `1` is zero, which is `RH.PairWaves.first_cancels`, and the order `2` is `m₀m₁/(m₀ + m₁) r² e^{2iΩt}`.
* **`strain_is_holonomy`**: for any number of bodies on any smooth paths, the gravitational wave seen from above, both polarisations as one complex number, is the second change of the holonomy of order `2`, over the distance. So the interference of the waves is one contour integral of one holomorphic function.
* **`ring_turn`**: `N` equal bodies in a ring: every order from `1` to `N − 1` cancels, and the order `N` adds up to `N m ρᴺ`, which turns `N` times as fast as the ring. **`ring_silent`**: so three or more equal bodies in a ring send no wave of this kind in any direction; two do.
* **Where the force is dark.** `dark_inside`: the places where the bodies' waves cancel lie inside the hull of the bodies. `dark_count`: there are at most `N − 1`. `dark_two`: for two bodies it is one point, nearer to the lighter. **`rest_iff_dark`**: in the exact field these are the places where a body at rest stays at rest.

**What it teaches.** The cancelling at the orbit's rate, the wave at twice the rate and the energy of the bodies are the orders `1`, `2` and `0` of one holonomy.

**Triviality check.** `holonomy` is Cauchy's formula, and `ring_turn` the sum of the powers of a root of one. `strain_is_holonomy` is that `(x + iy)²` is the part of `x x` across the line of sight with its trace taken out. New is that the three facts of the tree are one integral, and that the exact field has it.

**Not here.** The factor in front of the wave is Einstein's quadrupole formula, which is put in in `RH.PairWaves.sourceWave`. The higher orders are the source of finer waves; no such wave is built in the tree. Nothing here says that the field of slow bodies is holomorphic: for them the holomorphic function is that of their places seen from above.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.Holonomy

open Filter Topology Metric RH.GravityLaw RH.GravityLaw.KerrGeodesic RH.GravityLaw.Linearised RH.PairWaves RH.ShrinkingPair.SideBySide
open scoped ContDiff Real

/-! ## 1. The holonomy -/

section poles
variable {ι : Type*} (s : Finset ι) (m : ι → ℝ) (a : ι → ℂ)

/-- One pole for each body, with its mass: the force of `RH.ShrinkingPair.SideBySide.bodies_force`. -/
def pole (ζ : ℂ) : ℂ := ∑ j ∈ s, (m j : ℂ) / (ζ - a j)

/-- The sum of the `n`-th powers of the places, each with its mass. -/
def turn (n : ℕ) : ℂ := ∑ j ∈ s, (m j : ℂ) * a j ^ n

variable {s m a}

open Classical in
/-- **The holonomy of order `n`** counts the bodies inside the circle, each with its mass and the `n`-th power of its place. -/
theorem holonomy (n : ℕ) {c : ℂ} {R : ℝ} (hR : 0 < R) (h : ∀ j ∈ s, a j ∉ sphere c R) :
    (∮ ζ in C(c, R), ζ ^ n * pole s m a ζ) = 2 * π * Complex.I * turn (s.filter fun j => a j ∈ ball c R) m a n := by
  have hne : ∀ j ∈ s, ∀ ζ ∈ sphere c R, ζ - a j ≠ 0 := fun j hj ζ hζ => sub_ne_zero.2 fun e => h j hj (e ▸ hζ)
  have e : (fun ζ : ℂ => ζ ^ n * pole s m a ζ) = fun ζ => ∑ j ∈ s, (ζ - a j)⁻¹ • ((m j : ℂ) * ζ ^ n) := funext fun ζ => by
    rw [pole, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_eq_mul]; ring
  have hd : ∀ j, Differentiable ℂ fun ζ : ℂ => (m j : ℂ) * ζ ^ n := fun j => by fun_prop
  have hi : ∀ j ∈ s, CircleIntegrable (fun ζ : ℂ => (ζ - a j)⁻¹ • ((m j : ℂ) * ζ ^ n)) c R := fun j hj =>
    ContinuousOn.circleIntegrable hR.le (ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) (hne j hj)) (hd j).continuous.continuousOn)
  rw [e, circleIntegral.integral_fun_sum hi, turn, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j hj => ?_
  split_ifs with hb
  · rw [(hd j).diffContOnCl.circleIntegral_sub_inv_smul hb, smul_eq_mul]
  · have hc : a j ∉ closedBall c R := fun hc => by
      rcases (mem_closedBall.1 hc).lt_or_eq with h1 | h1
      · exact hb h1
      · exact h j hj h1
    refine DiffContOnCl.circleIntegral_eq_zero hR.le (DifferentiableOn.diffContOnCl fun ζ hζ => ?_)
    have hζ' : ζ - a j ≠ 0 := sub_ne_zero.2 fun e => hc (e ▸ closure_ball_subset_closedBall hζ)
    have hs : DifferentiableAt ℂ (fun ζ : ℂ => ζ - a j) ζ := by fun_prop
    exact ((hs.fun_inv hζ').fun_smul (hd j ζ)).differentiableWithinAt

/-- With all the bodies inside. -/
theorem holonomy_all (n : ℕ) {c : ℂ} {R : ℝ} (h : ∀ j ∈ s, a j ∈ ball c R) (hR : 0 < R) : (∮ ζ in C(c, R), ζ ^ n * pole s m a ζ) = 2 * π * Complex.I * turn s m a n := by
  classical
  rw [holonomy n hR fun j hj hs => (mem_ball.1 (h j hj)).ne (mem_sphere.1 hs), Finset.filter_true_of_mem h]

open Classical in
/-- **The force round a loop is `−16πi` times the energy inside it**, in the exact field. -/
theorem loop_reads_energy {μ : ι → ℝ → ℝ} (hμ : ∀ j ∈ s, ContDiff ℝ 2 (μ j)) (u : ℝ) {c : ℂ} {R : ℝ} (hR : 0 < R) (h : ∀ j ∈ s, a j ∉ sphere c R) :
    (∮ ζ in C(c, R), force (bodies s μ a) (u, ζ)) = -(16 * π * Complex.I) * ((∑ j ∈ s.filter fun j => a j ∈ ball c R, μ j u : ℝ) : ℂ) := by
  have e : Set.EqOn (fun ζ => force (bodies s μ a) (u, ζ)) (fun ζ => -8 * (ζ ^ 0 * pole s (fun j => μ j u) a ζ)) (sphere c R) := fun ζ hζ => by
    have := bodies_force hμ (w := (u, ζ)) fun j hj e => h j hj (by rw [← show ζ = a j from e]; exact hζ)
    simp only [this, pole, pow_zero, one_mul]
  rw [circleIntegral.integral_congr hR.le e, circleIntegral.integral_const_mul, holonomy 0 hR h, turn]
  push_cast
  simp only [pow_zero, mul_one]
  ring

/-! ## 2. Where the force is dark -/

/-- **The places where the waves cancel are inside the hull of the bodies.** -/
theorem dark_inside (hm : ∀ j ∈ s, 0 < m j) (hs : s.Nonempty) {ζ : ℂ} (hz : ∀ j ∈ s, ζ ≠ a j) (h : pole s m a ζ = 0) : ζ ∈ convexHull ℝ (a '' s) := by
  have hn : ∀ j ∈ s, 0 < Complex.normSq (ζ - a j) := fun j hj => Complex.normSq_pos.2 (sub_ne_zero.2 (hz j hj))
  set w : ι → ℝ := fun j => m j / Complex.normSq (ζ - a j)
  have hw : ∀ j ∈ s, 0 < w j := fun j hj => div_pos (hm j hj) (hn j hj)
  have hW : 0 < ∑ j ∈ s, w j := Finset.sum_pos hw hs
  have h1 : ∑ j ∈ s, (w j : ℂ) * (ζ - a j) = 0 := by
    have h2 := congrArg (starRingEnd ℂ) h
    rw [pole, map_sum, map_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h0 : ζ - a j ≠ 0 := sub_ne_zero.2 (hz j hj)
    have h3 : (starRingEnd ℂ) (ζ - a j) ≠ 0 := (map_ne_zero _).2 h0
    rw [map_div₀, Complex.conj_ofReal]
    simp only [w]
    push_cast
    rw [← Complex.mul_conj]
    field_simp
  have h2 : ((∑ j ∈ s, w j : ℝ) : ℂ) * ζ = ∑ j ∈ s, (w j : ℂ) * a j := by
    rw [← sub_eq_zero, ← h1]; push_cast
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : ζ = s.centerMass w a := by
    have h0 : ((∑ j ∈ s, w j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hW.ne'
    rw [Finset.centerMass]
    simp only [Complex.real_smul]
    rw [← h2, Complex.ofReal_inv, inv_mul_cancel_left₀ h0]
  rw [h3]
  exact s.centerMass_mem_convexHull (fun j hj => (hw j hj).le) hW fun j hj => ⟨j, hj, rfl⟩

open Polynomial in
/-- **`N` bodies at different places have at most `N − 1` dark places.** -/
theorem dark_count (hm : ∀ j ∈ s, m j ≠ 0) (ha : Set.InjOn a s) (hs : s.Nonempty) :
    {ζ | (∀ j ∈ s, ζ ≠ a j) ∧ pole s m a ζ = 0}.Finite ∧ {ζ | (∀ j ∈ s, ζ ≠ a j) ∧ pole s m a ζ = 0}.ncard ≤ s.card - 1 := by
  classical
  let P : ℂ[X] := ∑ j ∈ s, C (m j : ℂ) * ∏ i ∈ s.erase j, (X - C (a i))
  have hP : ∀ ζ, P.eval ζ = ∑ j ∈ s, (m j : ℂ) * ∏ i ∈ s.erase j, (ζ - a i) := fun ζ => by simp [P, eval_finsetSum, eval_prod]
  have hP0 : P ≠ 0 := fun h0 => by
    obtain ⟨k, hk⟩ := hs
    have h1 : P.eval (a k) = (m k : ℂ) * ∏ i ∈ s.erase k, (a k - a i) := by
      rw [hP]
      refine Finset.sum_eq_single_of_mem k hk fun j hj hjk => ?_
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hjk.symm, hk⟩) (sub_self _), mul_zero]
    rw [h0, eval_zero] at h1
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (hm k hk)) (Finset.prod_ne_zero_iff.2 fun i hi => sub_ne_zero.2 fun e => ?_) h1.symm
    exact Finset.ne_of_mem_erase hi (ha (Finset.mem_of_mem_erase hi) hk e.symm)
  have hdeg : P.natDegree ≤ s.card - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp [Finset.card_erase_of_mem hj]
  have hsub : {ζ | (∀ j ∈ s, ζ ≠ a j) ∧ pole s m a ζ = 0} ⊆ (P.roots.toFinset : Set ℂ) := fun ζ ⟨hz, h⟩ => by
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, hP]
    have h1 : ∀ j ∈ s, (m j : ℂ) * ∏ i ∈ s.erase j, (ζ - a i) = (m j : ℂ) / (ζ - a j) * ∏ i ∈ s, (ζ - a i) := fun j hj => by
      rw [← Finset.mul_prod_erase s _ hj]
      have := sub_ne_zero.2 (hz j hj)
      field_simp
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, show ∑ j ∈ s, (m j : ℂ) / (ζ - a j) = pole s m a ζ from rfl, h, zero_mul]
  refine ⟨(Finset.finite_toSet _).subset hsub, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' P).trans hdeg)

end poles

/-- For two bodies the dark place is one point on the line between them, nearer to the lighter. -/
theorem dark_two {m : Fin 2 → ℝ} {a : Fin 2 → ℂ} {ζ : ℂ} (hz : ∀ j, ζ ≠ a j) : pole Finset.univ m a ζ = 0 ↔ ((m 0 + m 1 : ℝ) : ℂ) * ζ = m 1 * a 0 + m 0 * a 1 := by
  have h0 := sub_ne_zero.2 (hz 0)
  have h1 := sub_ne_zero.2 (hz 1)
  rw [pole, Fin.sum_univ_two, div_add_div _ _ h0 h1, div_eq_zero_iff, or_iff_left (mul_ne_zero h0 h1)]
  push_cast
  constructor <;> intro h <;> linear_combination h

section rest
variable {ι : Type*} {s : Finset ι} {m : ι → ℝ} {a : ι → ℂ}

/-- The line of a body at rest at the place `b` across. -/
def still (b : ℂ) (t : ℝ) : Coord 4 := ![t, 0, b.re, b.im]

theorem see_still (b : ℂ) (t : ℝ) : see (still b t) = (t, b) := by rw [see_apply]; simp [still]

theorem vel_still (b : ℂ) (t : ℝ) : vel (still b) t = ![1, 0, 0, 0] := by
  funext i
  fin_cases i
  · exact (hasDerivAt_id t).deriv
  · exact (hasDerivAt_const t (0 : ℝ)).deriv
  · exact (hasDerivAt_const t b.re).deriv
  · exact (hasDerivAt_const t b.im).deriv

theorem twice_still (b : ℂ) (t : ℝ) : TwiceDiffAt (still b) t := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · exact differentiableAt_id
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
  · simp only [vel_still]; exact differentiableAt_const _

/-- **A body at rest beside steady beams stays at rest exactly at a dark place** of their force. -/
theorem rest_iff_dark {b : ℂ} (hb : ∀ j ∈ s, b ≠ a j) : IsGeodesic (beam (bodies s (fun j _ => m j) a)) (still b) ↔ pole s m a b = 0 := by
  have hμ : ∀ j ∈ s, ContDiff ℝ 2 (fun _ : ℝ => m j) := fun j _ => contDiff_const
  set Φ := bodies s (fun j _ => m j) a
  have hd : ∀ t, DifferentiableAt ℝ Φ (t, b) := fun t => (smooth_bodies hμ (t, b) hb).differentiableAt (by norm_num)
  have hc : ∀ t, Φ (t, b) = Φ (0, b) := fun t => rfl
  have h1 : ∀ t, fderiv ℝ Φ (t, b) (1, 0) = 0 := fun t => by
    have h2 : HasDerivAt (fun r : ℝ => (r, b)) ((1 : ℝ), (0 : ℂ)) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t b)
    have h3 : HasDerivAt (Φ ∘ fun r : ℝ => (r, b)) (fderiv ℝ Φ (t, b) (1, 0)) t := (hd t).hasFDerivAt.comp_hasDerivAt t h2
    have h4 : (Φ ∘ fun r : ℝ => (r, b)) = fun _ => Φ (0, b) := funext hc
    rw [h4] at h3
    exact h3.unique (hasDerivAt_const t _)
  have hf : ∀ t, force Φ (t, b) = -8 * pole s m a b := fun t => bodies_force hμ (w := (t, b)) hb
  have hg : against (![1, 0, 0, 0] : Coord 4) = 1 := by simp [against]
  have key : IsGeodesic (beam Φ) (still b) ↔ ∀ t, ∀ l, 1 / 2 * (fderiv ℝ Φ (t, b) (see (Pi.single l 1))) = 0 := by
    refine forall_congr' fun t => ?_
    have h' : DifferentiableAt ℝ Φ (see (still b t)) := by rw [see_still]; exact hd t
    refine (fall_iff h' (twice_still b t)).trans (forall_congr' fun l => ?_)
    simp only [see_still, vel_still, hg, hc, one_pow, mul_one]
    exact ⟨fun h => h.unique (hasDerivAt_const t _), fun h => by rw [h]; exact hasDerivAt_const t _⟩
  have e : ((-1, 0) : ℝ × ℂ) = -(1, 0) := by simp
  rw [key]
  constructor
  · intro h
    have h2 := h 0 2
    have h3 := h 0 3
    rw [see_2] at h2
    rw [see_3] at h3
    have h4 := hf 0
    rw [force, show fderiv ℝ Φ (0, b) (0, 1) = 0 by linarith, show fderiv ℝ Φ (0, b) (0, Complex.I) = 0 by linarith] at h4
    simpa using h4
  · intro h t l
    have h4 := hf t
    rw [h, mul_zero, force, Complex.ext_iff] at h4
    simp at h4
    have h5 := h1 t
    fin_cases l
    · show 1 / 2 * fderiv ℝ Φ (t, b) (see (Pi.single 0 1)) = 0
      rw [see_0, h5, mul_zero]
    · show 1 / 2 * fderiv ℝ Φ (t, b) (see (Pi.single 1 1)) = 0
      rw [see_1, e, map_neg, h5, neg_zero, mul_zero]
    · show 1 / 2 * fderiv ℝ Φ (t, b) (see (Pi.single 2 1)) = 0
      rw [see_2, h4.1, mul_zero]
    · show 1 / 2 * fderiv ℝ Φ (t, b) (see (Pi.single 3 1)) = 0
      rw [see_3, h4.2, mul_zero]

end rest

/-! ## 3. The gravitational wave is the holonomy of order two -/

section wave
variable {ι : Type*} {s : Finset ι} {m : ι → ℝ} {X : ι → ℝ → Fin 3 → ℝ}

/-- The second moment of bodies on the paths `X`. -/
def second (s : Finset ι) (m : ι → ℝ) (X : ι → ℝ → Fin 3 → ℝ) (j k : Fin 3) (t : ℝ) : ℝ := ∑ i ∈ s, m i * (X i t j * X i t k)

/-- The place of a body as it is seen from above, along the third axis. -/
def above (X : ι → ℝ → Fin 3 → ℝ) (t : ℝ) (i : ι) : ℂ := ⟨X i t 0, X i t 1⟩

/-- Both polarisations of a wave seen from above, as one complex number. -/
def strain (H : MetricField 4) (p : Coord 4) : ℂ := (((H p 1 1 - H p 2 2) / 2 : ℝ) : ℂ) + Complex.I * (H p 1 2 : ℂ)

theorem turn_two (t : ℝ) : turn s m (above X t) 2 = ((second s m X 0 0 t - second s m X 1 1 t : ℝ) : ℂ) + Complex.I * ((2 * second s m X 0 1 t : ℝ) : ℂ) := by
  simp only [turn, second, Finset.mul_sum, ← Finset.sum_sub_distrib]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : above X t i = (X i t 0 : ℂ) + Complex.I * (X i t 1 : ℂ) := by rw [above, Complex.ext_iff]; simp
  rw [e]
  linear_combination (m i : ℂ) * (X i t 1 : ℂ) ^ 2 * Complex.I_sq

theorem smooth_second (hX : ∀ i ∈ s, ∀ j, ContDiff ℝ ∞ fun t => X i t j) (j k : Fin 3) : ContDiff ℝ ∞ (second s m X j k) :=
  ContDiff.sum fun i hi => contDiff_const.mul ((hX i hi j).mul (hX i hi k))

theorem second_symm (j k : Fin 3) : second s m X j k = second s m X k j := funext fun t => Finset.sum_congr rfl fun i _ => by ring

theorem deriv_pair {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) : (deriv fun t => (f t : ℂ) + Complex.I * (g t : ℂ)) = fun t => ((deriv f t : ℝ) : ℂ) + Complex.I * ((deriv g t : ℝ) : ℂ) :=
  funext fun t => ((hf t).hasDerivAt.ofReal_comp.add ((hg t).hasDerivAt.ofReal_comp.const_mul Complex.I)).deriv

/-- The wave from above is the second change of `Σ m (x + iy)²`, over the distance. -/
theorem strain_is_turn (hX : ∀ i ∈ s, ∀ j, ContDiff ℝ ∞ fun t => X i t j) {p : Coord 4} (hp : space p ≠ 0) :
    strain (sourceWave (second s m X)) p = ((radius (space p) : ℝ) : ℂ)⁻¹ * deriv (deriv fun t => turn s m (above X t) 2) (p 0 - radius (space p)) := by
  have hQ := fun j k => smooth_second (m := m) hX j k
  have hR := radius_ne hp
  have h00 := sourceWave_space hQ hp 0 0
  have h11 := sourceWave_space hQ hp 1 1
  have h01 := sourceWave_space hQ hp 0 1
  rw [show (Fin.succ 0 : Fin 4) = 1 from rfl] at h00 h01
  rw [show (Fin.succ 1 : Fin 4) = 2 from rfl] at h11 h01
  have d1 : ∀ j k, Differentiable ℝ (second s m X j k) := fun j k => (hQ j k).differentiable (by simp)
  have hQ' : ∀ j k, ContDiff ℝ ∞ (deriv (second s m X j k)) := fun j k => (hQ j k).deriv'
  have d2 : ∀ j k, Differentiable ℝ (deriv (second s m X j k)) := fun j k => (hQ' j k).differentiable (by simp)
  have e1 : deriv (fun t => second s m X 0 0 t - second s m X 1 1 t) = fun t => deriv (second s m X 0 0) t - deriv (second s m X 1 1) t := funext fun t => deriv_fun_sub (d1 0 0 t) (d1 1 1 t)
  have e2 : deriv (fun t => 2 * second s m X 0 1 t) = fun t => 2 * deriv (second s m X 0 1) t := funext fun t => deriv_const_mul _ (d1 0 1 t)
  have e : (deriv (deriv fun t => turn s m (above X t) 2)) (p 0 - radius (space p)) =
      ((deriv (deriv (second s m X 0 0)) (p 0 - radius (space p)) - deriv (deriv (second s m X 1 1)) (p 0 - radius (space p)) : ℝ) : ℂ) + Complex.I * ((2 * deriv (deriv (second s m X 0 1)) (p 0 - radius (space p)) : ℝ) : ℂ) := by
    simp only [turn_two]
    rw [deriv_pair ((d1 0 0).fun_sub (d1 1 1)) ((d1 0 1).const_mul 2), e1, e2, deriv_pair ((d2 0 0).fun_sub (d2 1 1)) ((d2 0 1).const_mul 2)]
    simp only [deriv_fun_sub (d2 0 0 _) (d2 1 1 _), deriv_const_mul _ (d2 0 1 _)]
  rw [strain, h00, h11, h01, e]
  push_cast
  have hR' : ((radius (space p) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR
  field_simp

/-- **The gravitational wave of any number of bodies, seen from above, is the second change of the holonomy of order two of their force**, over the distance: both polarisations at once. The circle holds the bodies at the time when they sent it. -/
theorem strain_is_holonomy (hX : ∀ i ∈ s, ∀ j, ContDiff ℝ ∞ fun t => X i t j) {p : Coord 4} (hp : space p ≠ 0) {c : ℂ} {R : ℝ} (hR : 0 < R) (h : ∀ i ∈ s, above X (p 0 - radius (space p)) i ∈ ball c R) :
    strain (sourceWave (second s m X)) p = ((radius (space p) : ℝ) : ℂ)⁻¹ * deriv (deriv fun t => (2 * π * Complex.I)⁻¹ * ∮ ζ in C(c, R), ζ ^ 2 * pole s m (above X t) ζ) (p 0 - radius (space p)) := by
  rw [strain_is_turn hX hp]
  congr 1
  have hc : ∀ i ∈ s, Continuous fun t => above X t i := fun i hi => by
    have : (fun t => above X t i) = fun t => (X i t 0 : ℂ) + Complex.I * (X i t 1 : ℂ) := funext fun t => by rw [above, Complex.ext_iff]; simp
    rw [this]
    exact (Complex.continuous_ofReal.comp (hX i hi 0).continuous).add (continuous_const.mul (Complex.continuous_ofReal.comp (hX i hi 1).continuous))
  have he : (fun t => turn s m (above X t) 2) =ᶠ[𝓝 (p 0 - radius (space p))] fun t => (2 * π * Complex.I)⁻¹ * ∮ ζ in C(c, R), ζ ^ 2 * pole s m (above X t) ζ := by
    have h1 : ∀ᶠ t in 𝓝 (p 0 - radius (space p)), ∀ i ∈ s, above X t i ∈ ball c R := (Filter.eventually_all_finset s).2 fun i hi => (hc i hi).continuousAt.eventually (isOpen_ball.mem_nhds (h i hi))
    filter_upwards [h1] with t ht
    rw [holonomy_all 2 ht hR, inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]
  exact he.deriv.deriv_eq

end wave

/-! ## 4. Two bodies, and rings -/

/-- **The pair on Kepler's circle**: the order one is zero (`RH.PairWaves.first_cancels`), and the order two turns at twice the rate (`RH.PairWaves.second_adds`). -/
theorem pair_turns {m : Fin 2 → ℝ} (hm : ∀ i, 0 < m i) {r : ℝ} (hr : 0 < r) (Ω t : ℝ) :
    turn Finset.univ m (above (fun i t => body m r Ω t i) t) 1 = 0 ∧
      turn Finset.univ m (above (fun i t => body m r Ω t i) t) 2 = ((m 0 * m 1 / (m 0 + m 1) * r ^ 2 : ℝ) : ℂ) * Complex.exp ((2 * Ω * t : ℝ) * Complex.I) := by
  constructor
  · have h := first_cancels hm hr Ω t
    have h0 := congrArg (fun x : RH.ColeyProblems.E3 => x 0) h
    have h1 := congrArg (fun x : RH.ColeyProblems.E3 => x 1) h
    simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
    rw [turn, Fin.sum_univ_two, Complex.ext_iff]
    simp only [above, pow_one]
    constructor <;> simp <;> assumption
  · rw [turn_two]
    have hs : ∀ j k, second Finset.univ m (fun i t => body m r Ω t i) j k t = pairMoment m r Ω j k t := fun j k => rfl
    rw [hs, hs, hs, moment_double hm, moment_double hm, moment_double hm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [double, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
    push_cast; ring

/-- **`N` equal bodies in a ring**: every order that `N` does not divide cancels, and the others add up. -/
theorem ring_turn {N : ℕ} {ξ : ℂ} (hξ : IsPrimitiveRoot ξ N) (M : ℝ) (ρ : ℂ) (n : ℕ) : turn Finset.univ (fun _ : Fin N => M) (fun j => ρ * ξ ^ (j : ℕ)) n = if N ∣ n then N * M * ρ ^ n else 0 := by
  have e : turn Finset.univ (fun _ : Fin N => M) (fun j => ρ * ξ ^ (j : ℕ)) n = M * ρ ^ n * ∑ j ∈ Finset.range N, (ξ ^ n) ^ j := by
    rw [turn, ← Fin.sum_univ_eq_sum_range fun j => (ξ ^ n) ^ j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (j : ℕ) n]; ring
  rw [e]
  split_ifs with h
  · rw [(hξ.pow_eq_one_iff_dvd n).2 h]; simp; ring
  · have h1 : ξ ^ n - 1 ≠ 0 := sub_ne_zero.2 fun h1 => h ((hξ.pow_eq_one_iff_dvd n).1 h1)
    have h2 := mul_geom_sum (ξ ^ n) N
    rw [← pow_mul, mul_comm n N, pow_mul, hξ.pow_eq_one, one_pow, sub_self] at h2
    rw [(mul_eq_zero.1 h2).resolve_left h1, mul_zero]

/-- The paths of a ring in the plane of the first two axes: `ρ(t)` is the place of the first body. -/
def ring (N : ℕ) (ξ : ℂ) (ρ : ℝ → ℂ) (j : Fin N) (t : ℝ) : Fin 3 → ℝ := ![(ρ t * ξ ^ (j : ℕ)).re, (ρ t * ξ ^ (j : ℕ)).im, 0]

theorem above_ring {N : ℕ} (ξ : ℂ) (ρ : ℝ → ℂ) (t : ℝ) : above (ring N ξ ρ) t = fun j : Fin N => ρ t * ξ ^ (j : ℕ) := rfl

/-- The second moment of a ring of three or more equal bodies that keeps its size never changes, however it turns. -/
theorem ring_second {N : ℕ} (hN : 3 ≤ N) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ N) (M : ℝ) {ρ : ℝ → ℂ} {r : ℝ} (hρ : ∀ t, ‖ρ t‖ = r) (j k : Fin 3) :
    second Finset.univ (fun _ => M) (ring N ξ ρ) j k = fun _ => if j = k ∧ j ≠ 2 then N * M * r ^ 2 / 2 else 0 := by
  funext t
  have h2 := turn_two (s := Finset.univ) (m := fun _ : Fin N => M) (X := ring N ξ ρ) t
  rw [above_ring, ring_turn hξ, if_neg fun h => by have := Nat.le_of_dvd two_pos h; omega, Complex.ext_iff] at h2
  simp only [Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add] at h2
  have hs : second Finset.univ (fun _ => M) (ring N ξ ρ) 0 0 t + second Finset.univ (fun _ => M) (ring N ξ ρ) 1 1 t = N * M * r ^ 2 := by
    rw [second, second, ← Finset.sum_add_distrib]
    have e : ∀ i : Fin N, M * (ring N ξ ρ i t 0 * ring N ξ ρ i t 0) + M * (ring N ξ ρ i t 1 * ring N ξ ρ i t 1) = M * r ^ 2 := fun i => by
      have h1 : ‖ρ t * ξ ^ (i : ℕ)‖ ^ 2 = r ^ 2 := by rw [norm_mul, norm_pow, hξ.norm'_eq_one (by omega), one_pow, mul_one, hρ]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
      rw [← mul_add, ← h1]; rfl
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hz : ∀ j k : Fin 3, j = 2 ∨ k = 2 → second Finset.univ (fun _ => M) (ring N ξ ρ) j k t = 0 := fun j k h => Finset.sum_eq_zero fun i _ => by
    rcases h with rfl | rfl <;> simp [ring]
  have h01 : second Finset.univ (fun _ => M) (ring N ξ ρ) 0 1 t = 0 := by linarith [h2.2]
  have h10 : second Finset.univ (fun _ => M) (ring N ξ ρ) 1 0 t = 0 := by rw [second_symm]; exact h01
  fin_cases j <;> fin_cases k
  · show second Finset.univ (fun _ => M) (ring N ξ ρ) 0 0 t = if (0 : Fin 3) = 0 ∧ (0 : Fin 3) ≠ 2 then _ else _
    rw [if_pos (by decide)]; linarith [h2.1]
  · exact h01
  · exact hz 0 2 (Or.inr rfl)
  · exact h10
  · show second Finset.univ (fun _ => M) (ring N ξ ρ) 1 1 t = if (1 : Fin 3) = 1 ∧ (1 : Fin 3) ≠ 2 then _ else _
    rw [if_pos (by decide)]; linarith [h2.1]
  · exact hz 1 2 (Or.inr rfl)
  · exact hz 2 0 (Or.inl rfl)
  · exact hz 2 1 (Or.inl rfl)
  · exact hz 2 2 (Or.inl rfl)

/-- **Three or more equal bodies in a ring of constant size send no wave of this kind, in any direction**: the space part of it is zero everywhere, however fast the ring turns. -/
theorem ring_silent {N : ℕ} (hN : 3 ≤ N) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ N) (M : ℝ) {ρ : ℝ → ℂ} {r : ℝ} (hρ : ∀ t, ‖ρ t‖ = r) {p : Coord 4} (hp : space p ≠ 0) (j k : Fin 3) :
    sourceWave (second Finset.univ (fun _ => M) (ring N ξ ρ)) p j.succ k.succ = 0 := by
  rw [sourceWave_space (fun j k => by rw [ring_second hN hξ M hρ]; exact contDiff_const) hp, ring_second hN hξ M hρ]
  simp

/-- Seen from above a ring of three or more equal bodies is silent also while it grows or shrinks. -/
theorem ring_silent_above {N : ℕ} (hN : 3 ≤ N) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ N) (M : ℝ) {ρ : ℝ → ℂ} (hX : ∀ i j, ContDiff ℝ ∞ fun t => ring N ξ ρ i t j) {p : Coord 4} (hp : space p ≠ 0) :
    strain (sourceWave (second Finset.univ (fun _ => M) (ring N ξ ρ))) p = 0 := by
  rw [strain_is_turn (fun i _ => hX i) hp]
  have e : (fun t => turn Finset.univ (fun _ : Fin N => M) (above (ring N ξ ρ) t) 2) = fun _ => 0 := funext fun t => by
    rw [above_ring, ring_turn hξ, if_neg fun h => by have := Nat.le_of_dvd two_pos h; omega]
  rw [e]; simp

end RH.ShrinkingPair.Holonomy

end

#print axioms RH.ShrinkingPair.Holonomy.holonomy
#print axioms RH.ShrinkingPair.Holonomy.loop_reads_energy
#print axioms RH.ShrinkingPair.Holonomy.dark_inside
#print axioms RH.ShrinkingPair.Holonomy.dark_count
#print axioms RH.ShrinkingPair.Holonomy.dark_two
#print axioms RH.ShrinkingPair.Holonomy.rest_iff_dark
#print axioms RH.ShrinkingPair.Holonomy.strain_is_holonomy
#print axioms RH.ShrinkingPair.Holonomy.pair_turns
#print axioms RH.ShrinkingPair.Holonomy.ring_turn
#print axioms RH.ShrinkingPair.Holonomy.ring_silent
#print axioms RH.ShrinkingPair.Holonomy.ring_silent_above
