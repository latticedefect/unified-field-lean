import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum.KerrSchild
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# What one observer cannot know

Tom, 2026-12-31: "Go after them". The box is from Emad Mostaque's CASCADE (`Derivations/VacuumWave.lean`, `branching`). The wave is a Kerr–Schild metric of the tree.

**In plain words.** An observer sits still in empty space. A gravitational wave may or may not be on its way. Until it arrives nothing in the observer's past, and nothing in the past of anything they have met, is different: the two empty universes are the same there, metric and all. After it arrives they are not. So the past of one observer does not fix the future, though both universes obey Einstein's equations everywhere.

* `waveM`: `−dt² + dx² + dy² + dz² + (A(t − z)(x² − y²) + 2B(t − z)xy)(dt − dz)²`. **`wave_vacuum`**: it solves Einstein's vacuum equations on all of `ℝ⁴`, for every `A`, `B` of class `C²`.
* `wave_tide`: the tide `R¹₀₁₀` is `−A(t − z)`.
* `Forward`: a direction to the future of light or slower. `past_stays`: a curve that runs forward and ends where the wave has not arrived was never where it has.
* `rest_line`: the observer at `x = y = z = 0` falls freely in both, with the same clock.
* **`one_observer`**: flat space and a wave that arrives at the phase `0`: the same metric on all events of phase at most `0`, with the past of each of them in this set; both vacuum everywhere; the tides differ at every event of positive phase.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CascadeBoxes

open Filter RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.MyersPerryVacuum

open scoped BigOperators Topology Matrix ContDiff

/-- The signs of space-time. -/
def eta4 : Fin 4 → ℝ := ![-1, 1, 1, 1]

/-- The direction of the wave: `dt − dz`. -/
def ray4 : Fin 4 → Coord 4 → ℝ := fun a _ => ![1, 0, 0, -1] a

/-- The phase `t − z`. -/
def phase4 (q : Coord 4) : ℝ := q 0 - q 3

/-- The height of the wave, with its two polarisations. -/
def waveH (A B : ℝ → ℝ) (q : Coord 4) : ℝ := A (phase4 q) * (q 1 ^ 2 - q 2 ^ 2) + 2 * B (phase4 q) * (q 1 * q 2)

/-- **A plane gravitational wave.** -/
def waveM (A B : ℝ → ℝ) : MetricField 4 := ksMetric eta4 (waveH A B) ray4

variable {A B : ℝ → ℝ}

theorem waveH_smooth (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) : ContDiff ℝ 2 (waveH A B) := by
  unfold waveH phase4
  exact ((hA.comp (by fun_prop)).mul (by fun_prop)).add ((contDiff_const.mul (hB.comp (by fun_prop))).mul (by fun_prop))

theorem wave_isKS (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) : IsKS eta4 (waveH A B) ray4 Set.univ where
  isOpen := isOpen_univ
  sq a := by fin_cases a <;> norm_num [eta4]
  smoothH q _ := (waveH_smooth hA hB).contDiffAt
  smoothk a q _ := contDiffAt_const
  null q _ := by simp [Fin.sum_univ_four, eta4, ray4]
  geod q _ b := Finset.sum_eq_zero fun a _ => by
    have : coordPartial a (ray4 b) q = 0 := coordPartial_const _ _ _
    rw [this]; ring

/-- The first derivatives of the height. -/
theorem waveH_deriv (hA : Differentiable ℝ A) (hB : Differentiable ℝ B) (q : Coord 4) (i : Fin 4) :
    coordPartial i (waveH A B) q = ![1, 0, 0, -1] i * (deriv A (phase4 q) * (q 1 ^ 2 - q 2 ^ 2) + 2 * deriv B (phase4 q) * (q 1 * q 2)) +
      A (phase4 q) * (2 * q 1 * (if i = 1 then 1 else 0) - 2 * q 2 * (if i = 2 then 1 else 0)) + 2 * B (phase4 q) * (q 1 * (if i = 2 then 1 else 0) + q 2 * (if i = 1 then 1 else 0)) := by
  have hc : ∀ j : Fin 4, HasFDerivAt (fun q : Coord 4 => q j) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j) q := fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).hasFDerivAt
  have hp : HasFDerivAt phase4 _ q := (hc 0).sub (hc 3)
  have h1 := ((hA (phase4 q)).hasDerivAt.comp_hasFDerivAt q hp).mul (((hc 1).pow 2).sub ((hc 2).pow 2))
  have h2 := (((hB (phase4 q)).hasDerivAt.comp_hasFDerivAt q hp).const_mul 2).mul ((hc 1).mul (hc 2))
  have h3 := (h1.add h2).fderiv
  have e : fderiv ℝ (waveH A B) q (Pi.single i 1) = _ := congrArg (fun L : Coord 4 →L[ℝ] ℝ => L (Pi.single i 1)) h3
  rw [coordPartial, e]
  fin_cases i <;> simp [Pi.single_apply] <;> ring

/-- **The wave solves Einstein's vacuum equations everywhere.** -/
theorem wave_vacuum (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) : IsVacuum (waveM A B) Set.univ := by
  intro p _ c j
  have dA := hA.differentiable two_ne_zero
  have dB := hB.differentiable two_ne_zero
  have dA' : Differentiable ℝ (deriv A) := ((contDiff_succ_iff_deriv (n := 1)).1 hA).2.2.differentiable one_ne_zero
  have dB' : Differentiable ℝ (deriv B) := ((contDiff_succ_iff_deriv (n := 1)).1 hB).2.2.differentiable one_ne_zero
  have k0 : ∀ (l a : Fin 4) (q : Coord 4), coordPartial l (ray4 a) q = 0 := fun l a q => coordPartial_const _ _ _
  have k00 : ∀ (l m a : Fin 4) (q : Coord 4), coordPartial l (coordPartial m (ray4 a)) q = 0 := fun l m a q => by
    rw [show coordPartial m (ray4 a) = fun _ => 0 from funext (k0 m a)]; exact coordPartial_const _ _ _
  refine ricci_ks_eq_zero (wave_isKS hA hB) (Set.mem_univ p) (Q := fun _ => 0) (fun q _ => ?_) ?_ (fun a => ?_) (fun a b => ?_) c j
  · have e1 : expan eta4 ray4 q = 0 := Finset.sum_eq_zero fun a _ => by rw [k0]; ring
    rw [e1, mul_zero, add_zero, Hdot, Fin.sum_univ_four]
    simp only [waveH_deriv dA dB]
    simp [eta4, ray4]
  · -- the flat wave operator
    have e0 : ∀ l, coordPartial l (coordPartial l (waveH A B)) p = coordPartial l (fun q => ![1, 0, 0, -1] l * waveH (deriv A) (deriv B) q +
        (2 * (if l = 1 then 1 else 0)) * (A (phase4 q) * q 1 + B (phase4 q) * q 2) + (2 * (if l = 2 then 1 else 0)) * (B (phase4 q) * q 1 - A (phase4 q) * q 2)) p := fun l => by
      congr 1; funext q; rw [waveH_deriv dA dB]; simp only [waveH]; ring
    have hc : ∀ j : Fin 4, HasFDerivAt (fun q : Coord 4 => q j) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j) p := fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).hasFDerivAt
    have hp : HasFDerivAt phase4 _ p := (hc 0).sub (hc 3)
    have a1 := (dA (phase4 p)).hasDerivAt.comp_hasFDerivAt p hp
    have b1 := (dB (phase4 p)).hasDerivAt.comp_hasFDerivAt p hp
    have a2 := (dA' (phase4 p)).hasDerivAt.comp_hasFDerivAt p hp
    have b2 := (dB' (phase4 p)).hasDerivAt.comp_hasFDerivAt p hp
    have w1 := (a2.mul (((hc 1).pow 2).sub ((hc 2).pow 2))).add ((b2.const_mul 2).mul ((hc 1).mul (hc 2)))
    have val : ∀ l, coordPartial l (coordPartial l (waveH A B)) p = (![1, 0, 0, -1] l * ![1, 0, 0, -1] l) * waveH (deriv (deriv A)) (deriv (deriv B)) p + (if l = 1 then 2 * A (phase4 p) else 0) - (if l = 2 then 2 * A (phase4 p) else 0) := fun l => by
      rw [e0, coordPartial]
      have h3 := ((w1.const_mul (![1, 0, 0, -1] l)).add (((a1.mul (hc 1)).add (b1.mul (hc 2))).const_mul (2 * (if l = 1 then 1 else 0)))).add (((b1.mul (hc 1)).sub (a1.mul (hc 2))).const_mul (2 * (if l = 2 then 1 else 0)))
      have e := congrArg (fun L : Coord 4 →L[ℝ] ℝ => L (Pi.single l 1)) h3.fderiv
      refine (Eq.trans ?_ e).trans ?_
      · rfl
      · fin_cases l <;> simp [Pi.single_apply, waveH] <;> ring
    simp only [val, Fin.sum_univ_four]
    simp [eta4]
  · simp only [k0, k00, mul_zero, Finset.sum_const_zero, add_zero]
    exact (coordPartial_const _ _ _).symm
  · simp only [k0, mul_zero, Finset.sum_const_zero, add_zero]

/-! ## The tides of the wave, and the observer at rest -/

/-- The Christoffel symbols of the wave. -/
theorem wave_gamma (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (l i j : Fin 4) (q : Coord 4) :
    christoffel (waveM A B) l i j q = eta4 l / 2 * (ray4 j q * ray4 l q * coordPartial i (waveH A B) q + ray4 i q * ray4 l q * coordPartial j (waveH A B) q - ray4 i q * ray4 j q * coordPartial l (waveH A B) q) := by
  have dA := hA.differentiable two_ne_zero
  have dB := hB.differentiable two_ne_zero
  have hp : ∀ i a b, coordPartial i (MyersPerryVacuum.pert (waveH A B) ray4 a b) q = ray4 a q * ray4 b q * coordPartial i (waveH A B) q := fun i a b => by
    have e : MyersPerryVacuum.pert (waveH A B) ray4 a b = fun q => (![1, 0, 0, -1] a * ![1, 0, 0, -1] b : ℝ) * waveH A B q := funext fun q => by simp only [MyersPerryVacuum.pert, ray4]; ring
    rw [e, coordPartial_const_mul]; rfl
  have h0 : Hdot eta4 (waveH A B) ray4 q = 0 := by
    rw [Hdot, Fin.sum_univ_four]; simp only [waveH_deriv dA dB]; simp [eta4, ray4]
  rw [waveM, christoffel_ks (wave_isKS hA hB) (Set.mem_univ q), ksGamma, hp, hp, hp, h0]; ring

/-- **The tide of the wave** on the first axis. -/
theorem wave_tide (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) (p : Coord 4) : riemann (waveM A B) 1 0 1 0 p = -A (phase4 p) := by
  have dA := hA.differentiable two_ne_zero
  have dB := hB.differentiable two_ne_zero
  have g1 : christoffel (waveM A B) 1 0 0 = fun q => -(A (phase4 q) * q 1 + B (phase4 q) * q 2) := funext fun q => by
    rw [wave_gamma hA hB, waveH_deriv dA dB, waveH_deriv dA dB]; simp [eta4, ray4]; ring
  have g2 : christoffel (waveM A B) 1 1 0 = fun _ => 0 := funext fun q => by
    rw [wave_gamma hA hB]; simp [eta4, ray4]
  have hc : ∀ j : Fin 4, HasFDerivAt (fun q : Coord 4 => q j) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j) p := fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).hasFDerivAt
  have hp : HasFDerivAt phase4 _ p := (hc 0).sub (hc 3)
  have h3 := ((((dA (phase4 p)).hasDerivAt.comp_hasFDerivAt p hp).mul (hc 1)).add (((dB (phase4 p)).hasDerivAt.comp_hasFDerivAt p hp).mul (hc 2))).neg
  have e1 : coordPartial 1 (fun q => -(A (phase4 q) * q 1 + B (phase4 q) * q 2)) p = -A (phase4 p) := by
    rw [coordPartial]
    refine (congrArg (fun L : Coord 4 →L[ℝ] ℝ => L (Pi.single 1 1)) h3.fderiv).trans ?_
    simp [Pi.single_apply]
  rw [riemann, g1, g2, e1, coordPartial_const, sub_zero]
  have e3 : ∑ m, (christoffel (waveM A B) m 0 0 p * christoffel (waveM A B) 1 1 m p - christoffel (waveM A B) m 1 0 p * christoffel (waveM A B) 1 0 m p) = 0 := by
    simp only [wave_gamma hA hB, Fin.sum_univ_four]; simp [eta4, ray4]; ring
  rw [e3, add_zero]

/-- **A direction to the future**, of light or slower: its square is not positive, and its product with the light ray `(1, 0, 0, 1)`, which runs to the future, is not positive. -/
def Forward (g : MetricField 4) (q v : Coord 4) : Prop := quad g q v ≤ 0 ∧ ![1, 0, 0, 1] ⬝ᵥ (g q *ᵥ v) ≤ 0

theorem waveM_apply (q : Coord 4) (i j : Fin 4) : waveM A B q i j = (if i = j then eta4 i else 0) + waveH A B q * ray4 i q * ray4 j q := rfl

/-- Forward, the phase does not fall. -/
theorem forward_phase {q v : Coord 4} (h : Forward (waveM A B) q v) : 0 ≤ v 0 - v 3 := by
  have h1 := h.2
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, waveM_apply, eta4, ray4] at h1
  linarith

/-- **The past stays where the wave has not been**: a curve that runs forward and ends at a phase `≤ 0` has phase `≤ 0` all along. -/
theorem past_stays {γ v : ℝ → Coord 4} {T : ℝ} (hγ : ∀ t, HasDerivAt γ (v t) t) (hf : ∀ t, Forward (waveM A B) (γ t) (v t)) (hT : phase4 (γ T) ≤ 0) {t : ℝ} (ht : t ≤ T) : phase4 (γ t) ≤ 0 := by
  have hd : ∀ t, HasDerivAt (fun t => phase4 (γ t)) (v t 0 - v t 3) t := fun t => ((hasDerivAt_pi.1 (hγ t)) 0).sub ((hasDerivAt_pi.1 (hγ t)) 3)
  have hm : Monotone fun t => phase4 (γ t) := monotone_of_deriv_nonneg (fun t => (hd t).differentiableAt) fun t => by rw [(hd t).deriv]; exact forward_phase (hf t)
  exact (hm ht).trans hT

/-- The observer at rest at the origin. -/
def restLine (t : ℝ) : Coord 4 := ![t, 0, 0, 0]

/-- **The observer falls freely, with the clock `t`, whatever the wave.** -/
theorem rest_line (hA : ContDiff ℝ 2 A) (hB : ContDiff ℝ 2 B) : IsGeodesic (waveM A B) restLine ∧ ∀ t, quad (waveM A B) (restLine t) ![1, 0, 0, 0] = -1 := by
  have dA := hA.differentiable two_ne_zero
  have dB := hB.differentiable two_ne_zero
  have hv : ∀ i : Fin 4, (fun u => deriv (fun v => restLine v i) u) = fun _ => ![1, 0, 0, 0] i := fun i => funext fun u => by
    fin_cases i <;> simp [restLine]
  refine ⟨fun t k => ?_, fun t => ?_⟩
  · have hv' : ∀ i : Fin 4, deriv (fun v => restLine v i) t = ![1, 0, 0, 0] i := fun i => congrFun (hv i) t
    rw [hv k, deriv_const, zero_add]
    simp only [hv', Fin.sum_univ_four]
    have h0 : christoffel (waveM A B) k 0 0 (restLine t) = 0 := by
      rw [wave_gamma hA hB, waveH_deriv dA dB, waveH_deriv dA dB]; simp [restLine]
    simp [h0]
  · simp [quad, dotProduct, Matrix.mulVec, Fin.sum_univ_four, waveM_apply, eta4, waveH, restLine]

/-! ## The theorem -/

/-- The strength of a wave that arrives at the phase `0`. -/
def arrive : ℝ → ℝ := expNegInvGlue

/-- **What one observer cannot know.** Flat space and a gravitational wave are two solutions of Einstein's vacuum equations on all of `ℝ⁴` with the same metric at every event of phase at most `0`; the past of each such event, along curves of light or slower, lies among them in both; an observer at rest falls freely in both with the same clock; and at every event of positive phase the tides of the two are different. -/
theorem one_observer :
    IsVacuum (waveM 0 0) Set.univ ∧ IsVacuum (waveM arrive 0) Set.univ ∧
    (∀ q, phase4 q ≤ 0 → waveM 0 0 q = waveM arrive 0 q) ∧
    (∀ A ∈ ({0, arrive} : Set (ℝ → ℝ)), (∀ (γ v : ℝ → Coord 4) (T : ℝ), (∀ t, HasDerivAt γ (v t) t) → (∀ t, Forward (waveM A 0) (γ t) (v t)) → phase4 (γ T) ≤ 0 → ∀ t ≤ T, phase4 (γ t) ≤ 0) ∧
      IsGeodesic (waveM A 0) restLine ∧ ∀ t, quad (waveM A 0) (restLine t) ![1, 0, 0, 0] = -1) ∧
    ∀ q, 0 < phase4 q → riemann (waveM 0 0) 1 0 1 0 q = 0 ∧ riemann (waveM arrive 0) 1 0 1 0 q < 0 := by
  have c0 : ContDiff ℝ 2 (0 : ℝ → ℝ) := contDiff_const
  have c1 : ContDiff ℝ 2 arrive := expNegInvGlue.contDiff
  refine ⟨wave_vacuum c0 c0, wave_vacuum c1 c0, fun q hq => ?_, fun A hA => ?_, fun q hq => ?_⟩
  · have h : arrive (phase4 q) = 0 := expNegInvGlue.zero_of_nonpos hq
    ext i j; simp [waveM_apply, waveH, h]
  · have cA : ContDiff ℝ 2 A := by rcases hA with rfl | rfl; exacts [c0, c1]
    exact ⟨fun γ v T h1 h2 h3 t ht => past_stays h1 h2 h3 ht, rest_line cA c0⟩
  · refine ⟨by rw [wave_tide c0 c0]; simp, ?_⟩
    rw [wave_tide c1 c0, neg_lt_zero]; exact expNegInvGlue.pos_of_pos hq

end RH.CascadeBoxes

#print axioms RH.CascadeBoxes.wave_vacuum
#print axioms RH.CascadeBoxes.one_observer
