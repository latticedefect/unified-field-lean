import Vendor.Whole.Jan02.NightSpace.ZeroField
import Theorems.Thm_RH_riemann_hypothesis
import Theorems.Thm_RH_LineCount_N_eq_rectIntegral
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Theorems.Thm_RH_Thesis_Xi_xi_differentiable
import Theorems.Thm_RH_Thesis_xiZero_im_ne_zero
import Theorems.Thm_RH_Thesis_Reflection_xi_one_sub
import Theorems.Thm_deriv_xi_one_sub
import Theorems.Thm_re_logDeriv_xi_poisson
import Theorems.Thm_xiZeros_summable_shift
import Theorems.Thm_rh_iff_re_logDeriv_xi_nonneg
import Theorems.Thm_xiDivisor_pos
import Theorems.Thm_RH_LineCount_xi_hardySeq

/-!
# The zeros of zeta as bodies: a loop of the force counts them, and they pull everything to the critical line

`ξ` is the completed zeta function; its zeros are the zeros of `ζ` in the strip. `ZeroField.lean` gives every entire function its gravitational field. Here the function is `ξ`.

* **`xi_empty`**: with a body at every zero of `ζ` in the strip, side by side at the speed of light, space is empty everywhere else, in Einstein's exact equations.
* **`loop_reads_count`**: the force round the box of height `T` adds up to `−16πi N(T)`, `N(T)` the number of zeros in it with their multiplicities. It is Gauss's law: what comes through the edge is what is inside.
* **`pull_law`**: the part of the force across the critical line is `−8 (σ − ½) Σ_ρ m_ρ/|ζ − ρ|²`, `σ` the real part: towards the line from both sides, and zero on it and nowhere else.
* **`falls_to_line`**: so everything that falls freely in this field, and does not go with the light, is pushed towards the critical line wherever it is off it. **`rh_iff_pull`**: that the force on the right of the line is never away from it is the same as the Riemann hypothesis (Lagarias's criterion).
* **`still_on_line`**: **every zero of `ξ′` is on the critical line**: the places where the pulls of all the zeros cancel, and a body at rest stays at rest (`still_xi_iff`), lie on the same line as the zeros. `centre_still`: the point `½` is one. `still_in_strip`: that they lie inside the strip needs no Riemann hypothesis, as the dark places of finitely many bodies lie inside their hull (`RH.ShrinkingPair.Holonomy.dark_inside`).

**What it teaches.** The zeros hold the critical line as a line of rest: off it there is no place where their pulls cancel.

**Triviality check.** `xi_empty` and `loop_reads_count` are the tree's two theorems put together, the field's force `−8 ξ′/ξ` and the count `N(T) = (2πi)⁻¹ ∮ ξ′/ξ`. `pull_law` is the tree's Poisson formula `re_logDeriv_xi_poisson` with every zero at `½`. That the zeros of `ξ′` are on the line if those of `ξ` are is classical.
That all the bodies stand in one plane is the Riemann hypothesis in other words (`one_plane`), no more.

**What it is not.** A statement that the zeros are bodies in nature. The field is that of bodies at the speed of light; nothing here is said of slow ones.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.ZetaBodies

open RH.GravityLaw RH.GravityLaw.KerrGeodesic RH.ShrinkingPair.SideBySide RH.ShrinkingPair.Holonomy RH.NightSpace.ZeroField
open RH.Thesis.Xi RH.ArgumentPrinciple RH.LineCount

/-- **Space is empty off the zeros of zeta**, in the field of a body at each of them. -/
theorem xi_empty : IsVacuum (beam (zeroField xi)) (see ⁻¹' offZeros xi) := empty_off_zeros xi_differentiable

/-- **A loop of the force counts the zeros**: round the box `[−1, 2] × [−T, T]` it adds up to `−16πi N(T)`. -/
theorem loop_reads_count (u : ℝ) {T : ℝ} (hT : 0 ≤ T) (hbd : ∀ s ∈ bdry (boxLo T) (boxHi T), xi s ≠ 0) :
    rectIntegral (fun ζ => force (zeroField xi) (u, ζ)) (boxLo T) (boxHi T) = -(16 * Real.pi * Complex.I) * N T := by
  have hre : (boxLo T).re = -1 ∧ (boxLo T).im = -T ∧ (boxHi T).re = 2 ∧ (boxHi T).im = T := by simp [boxLo, boxHi]
  obtain ⟨a1, a2, a3, a4⟩ := hre
  have hb : ∀ x y : ℝ, x ∈ Set.uIcc (-1 : ℝ) 2 → y ∈ Set.uIcc (-T) T → (x = -1 ∨ x = 2 ∨ y = -T ∨ y = T) → xi (x + y * Complex.I) ≠ 0 := fun x y hx hy h => by
    refine hbd _ ⟨?_, fun ho => ?_⟩
    · simp only [rect, a1, a2, a3, a4, Complex.mem_reProdIm]
      exact ⟨by simpa using hx, by simpa using hy⟩
    · simp only [openRect, a1, a2, a3, a4, Complex.mem_reProdIm] at ho
      have h1 : min (-1 : ℝ) 2 = -1 := by norm_num
      have h2 : max (-1 : ℝ) 2 = 2 := by norm_num
      have h3 : min (-T) T = -T := min_eq_left (by linarith)
      have h4 : max (-T) T = T := max_eq_right (by linarith)
      rw [h1, h2, h3, h4] at ho
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := ho
      simp at b1 b2 b3 b4
      rcases h with h | h | h | h <;> linarith
  have F : ∀ x y : ℝ, x ∈ Set.uIcc (-1 : ℝ) 2 → y ∈ Set.uIcc (-T) T → (x = -1 ∨ x = 2 ∨ y = -T ∨ y = T) →
      force (zeroField xi) (u, x + y * Complex.I) = -8 * (1 * logDeriv xi (x + y * Complex.I)) := fun x y hx hy h => by
    rw [force_zeroField (xi_differentiable _) (hb x y hx hy h), one_mul]
  have e : rectIntegral (fun ζ => force (zeroField xi) (u, ζ)) (boxLo T) (boxHi T) = -8 * rectIntegral (fun s => 1 * logDeriv xi s) (boxLo T) (boxHi T) := by
    have l1 : (-1 : ℝ) ∈ Set.uIcc (-1 : ℝ) 2 := Set.left_mem_uIcc
    have l2 : (2 : ℝ) ∈ Set.uIcc (-1 : ℝ) 2 := Set.right_mem_uIcc
    have l3 : -T ∈ Set.uIcc (-T) T := Set.left_mem_uIcc
    have l4 : T ∈ Set.uIcc (-T) T := Set.right_mem_uIcc
    simp only [rectIntegral, a1, a2, a3, a4]
    rw [intervalIntegral.integral_congr (g := fun x : ℝ => -8 * (1 * logDeriv xi (x + (-T : ℝ) * Complex.I))) fun x hx => F x (-T) hx l3 (by simp),
      intervalIntegral.integral_congr (g := fun x : ℝ => -8 * (1 * logDeriv xi (x + (T : ℝ) * Complex.I))) fun x hx => F x T hx l4 (by simp),
      intervalIntegral.integral_congr (g := fun y : ℝ => -8 * (1 * logDeriv xi ((2 : ℝ) + y * Complex.I))) fun y hy => F 2 y l2 hy (by simp),
      intervalIntegral.integral_congr (g := fun y : ℝ => -8 * (1 * logDeriv xi ((-1 : ℝ) + y * Complex.I))) fun y hy => F (-1) y l1 hy (by simp)]
    simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
    ring
  have hp : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have h := N_eq_rectIntegral T hT hbd
  rw [e, h]
  field_simp
  ring

/-! ## The pull to the line -/

/-- Every zero of `ξ` has real part `½`. -/
theorem zero_half {ρ : ℂ} (h : xi ρ = 0) : ρ.re = 1 / 2 := by
  obtain ⟨hz, h0, h1⟩ := (xi_zero_iff ρ).1 h
  refine RH.riemann_hypothesis ρ hz ?_ ?_
  · rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    have := n.cast_nonneg (α := ℝ)
    linarith
  · rintro rfl; norm_num at h1

/-- **The bodies stand in one plane**: the Riemann hypothesis in other words. -/
theorem one_plane (w : ℝ × ℂ) (h : w ∉ offZeros xi) : w.2.re = 1 / 2 := zero_half (not_not.1 h)

/-- How strongly the zeros pull at the place `ζ`: `Σ_ρ m_ρ/|ζ − ρ|²`. -/
def grip (ζ : ℂ) : ℝ := ∑' ρ : XiZeros, (xiDivisor ρ.val : ℝ) / ‖ζ - ρ.val‖ ^ 2

theorem div_pos' (ρ : XiZeros) : (0 : ℝ) < xiDivisor ρ.val := by exact_mod_cast zero_lt_one.trans_le (xiDivisor_pos ρ.2)

/-- There is a zero. -/
def someZero : XiZeros := ⟨_, xi_hardySeq 0⟩

theorem grip_pos {ζ : ℂ} (h : xi ζ ≠ 0) : 0 < grip ζ := by
  refine (xiZeros_summable_shift ζ).tsum_pos (fun ρ => div_nonneg (div_pos' ρ).le (sq_nonneg _)) someZero (div_pos (div_pos' _) (pow_pos (norm_pos_iff.2 fun e => h ?_) 2))
  rw [sub_eq_zero.1 e]; exact someZero.2

theorem re_logDeriv {ζ : ℂ} (h : xi ζ ≠ 0) : (logDeriv xi ζ).re = (ζ.re - 1 / 2) * grip ζ := by
  rw [re_logDeriv_xi_poisson h, grip, ← tsum_mul_left]
  refine tsum_congr fun ρ => ?_
  rw [zero_half ρ.2]; ring

/-- **The law of the pull**: the force across the critical line is `−8 (σ − ½)` times a number that is positive everywhere. -/
theorem pull_law (u : ℝ) {ζ : ℂ} (h : xi ζ ≠ 0) : (force (zeroField xi) (u, ζ)).re = -8 * ((ζ.re - 1 / 2) * grip ζ) ∧ 0 < grip ζ := by
  refine ⟨?_, grip_pos h⟩
  rw [force_zeroField (xi_differentiable _) h, ← re_logDeriv h]
  simp

/-- **Everything that falls in the field of the zeros is pushed to the critical line**: its acceleration across the line is `−4 (σ − ½)`, times the grip of the zeros, times the square of its speed against the light. -/
theorem falls_to_line {γ : ℝ → Coord 4} {t : ℝ} (h : xi (see (γ t)).2 ≠ 0) (hγ : TwiceDiffAt γ t) (hg : IsGeodesicAt (beam (zeroField xi)) γ t) :
    acc γ t 2 = -4 * (((see (γ t)).2.re - 1 / 2) * grip (see (γ t)).2) * against (vel γ t) ^ 2 := by
  have h1 := congrArg Complex.re (push (Φ := zeroField xi) (hasFDerivAt_zeroField (u := (see (γ t)).1) (xi_differentiable _) h).1 hγ hg)
  have h2 := (pull_law (see (γ t)).1 h).1
  have e : (1 / 2 * force (zeroField xi) (see (γ t)) * ((against (vel γ t) ^ 2 : ℝ) : ℂ)).re = 1 / 2 * (force (zeroField xi) (see (γ t))).re * against (vel γ t) ^ 2 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    congr 1
    simp [Complex.mul_re]
  rw [e, h2] at h1
  simp at h1
  linarith

/-- **The Riemann hypothesis is that the pull is never away from the line**, on its right (and so, by the mirror, on its left). Lagarias's criterion, as a force. -/
theorem rh_iff_pull : RiemannHypothesis ↔ ∀ (u : ℝ) (ζ : ℂ), 1 / 2 < ζ.re → xi ζ ≠ 0 → (force (zeroField xi) (u, ζ)).re ≤ 0 := by
  rw [rh_iff_re_logDeriv_xi_nonneg]
  have e : ∀ (u : ℝ) (ζ : ℂ), xi ζ ≠ 0 → (force (zeroField xi) (u, ζ)).re = -8 * (logDeriv xi ζ).re := fun u ζ h => by
    rw [force_zeroField (xi_differentiable _) h]; simp
  exact ⟨fun h u ζ h1 h2 => by rw [e u ζ h2]; linarith [h ζ h1 h2], fun h ζ h1 h2 => by have := h 0 ζ h1 h2; rw [e 0 ζ h2] at this; linarith⟩

/-! ## The places of rest -/

/-- **A body at rest in the field of the zeros stays at rest exactly at the zeros of `ξ′`.** -/
theorem still_xi_iff {b : ℂ} (h : xi b ≠ 0) : IsGeodesic (beam (zeroField xi)) (still b) ↔ deriv xi b = 0 := still_iff xi_differentiable h

/-- **Every zero of `ξ′` is on the critical line.** -/
theorem still_on_line {b : ℂ} (h : deriv xi b = 0) : b.re = 1 / 2 := by
  by_cases h0 : xi b = 0
  · exact zero_half h0
  · have h1 := re_logDeriv h0
    rw [logDeriv_apply, h, zero_div, Complex.zero_re] at h1
    have := (mul_eq_zero.1 h1.symm).resolve_right (grip_pos h0).ne'
    linarith

/-- **Without the Riemann hypothesis**: the zeros of `ξ′` lie strictly inside the strip. -/
theorem still_in_strip {b : ℂ} (h : deriv xi b = 0) : 0 < b.re ∧ b.re < 1 := by
  have key : ∀ b : ℂ, deriv xi b = 0 → b.re < 1 := fun b h => by
    by_cases h0 : xi b = 0
    · exact ((xi_zero_iff b).1 h0).2.2
    · by_contra hb
      rw [not_lt] at hb
      have bd : ∀ ρ : XiZeros, 0 < b.re - ρ.val.re ∧ b.re - ρ.val.re ≤ b.re := fun ρ => by
        obtain ⟨-, r0, r1⟩ := (xi_zero_iff ρ.val).1 ρ.2
        constructor <;> linarith
      have nz : ∀ ρ : XiZeros, 0 < ‖b - ρ.val‖ ^ 2 := fun ρ => pow_pos (norm_pos_iff.2 fun e => h0 (by rw [sub_eq_zero.1 e]; exact ρ.2)) 2
      have sm : Summable fun ρ : XiZeros => (xiDivisor ρ.val : ℝ) * ((b.re - ρ.val.re) / ‖b - ρ.val‖ ^ 2) := by
        refine Summable.of_nonneg_of_le (fun ρ => (mul_pos (div_pos' ρ) (div_pos (bd ρ).1 (nz ρ))).le) (fun ρ => ?_) ((xiZeros_summable_shift b).mul_left b.re)
        rw [mul_div_assoc', mul_div_assoc', mul_comm b.re]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (bd ρ).2 (div_pos' ρ).le) (nz ρ).le
      have h1 := sm.tsum_pos (fun ρ => (mul_pos (div_pos' ρ) (div_pos (bd ρ).1 (nz ρ))).le) someZero (mul_pos (div_pos' _) (div_pos (bd _).1 (nz _)))
      rw [← re_logDeriv_xi_poisson h0, logDeriv_apply, h, zero_div, Complex.zero_re] at h1
      exact lt_irrefl _ h1
  refine ⟨?_, key b h⟩
  have := key (1 - b) (by rw [deriv_xi_one_sub, h, neg_zero])
  simp at this
  exact this

/-- **The point `½` is a place of rest.** -/
theorem centre_still : IsGeodesic (beam (zeroField xi)) (still (1 / 2)) := by
  refine (still_xi_iff fun h => RH.Thesis.xiZero_im_ne_zero h (by norm_num)).2 ?_
  have h := deriv_xi_one_sub (1 / 2)
  rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num] at h
  exact self_eq_neg.1 h

end RH.NightSpace.ZetaBodies

#print axioms RH.NightSpace.ZetaBodies.xi_empty
#print axioms RH.NightSpace.ZetaBodies.loop_reads_count
#print axioms RH.NightSpace.ZetaBodies.pull_law
#print axioms RH.NightSpace.ZetaBodies.falls_to_line
#print axioms RH.NightSpace.ZetaBodies.rh_iff_pull
#print axioms RH.NightSpace.ZetaBodies.still_on_line
#print axioms RH.NightSpace.ZetaBodies.still_in_strip
#print axioms RH.NightSpace.ZetaBodies.centre_still
#print axioms RH.NightSpace.ZetaBodies.zero_half
#print axioms RH.NightSpace.ZetaBodies.one_plane
#print axioms RH.NightSpace.ZetaBodies.still_xi_iff
