import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Vendor.Whole.Dec26.ScratchAlpha.Selects

/-!
# A corner of a bare lattice of light selects a strength only for each unit of charge

**Read with `CellCorner.lean`, which corrects what was first concluded here.** This file is about light alone on any lattice. The tree has a corner of its own, the cell at rest (`rest_selected`, `hard_six`, `Dec26/JitterbugPhase/ThreeCopies.lean`), which was not looked at when this was written; Tom, 2026-12-29: "we have the corner please look serach". On the
tree's cells the unit of charge and the count of the copies are given, the freedom of `near_any` is not there, and a corner selects one strength (`cell_corner`).

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics.

Tom, 2026-12-29: "Phases meeting", "Test whether light's lattice has a corner that singles out one strength; no value promised".

**What the tree had**, used here by name: the test of what can select a coupling, `RH.RunningElectron.Answers`, `smooth_selects_nothing` (a smooth free energy selects none) and `meeting_selects` (a corner, where two phases meet, selects one).

**Is there a corner?** Not on a finite lattice: **`finite_selects_nothing`**. In four dimensions, with the lattice without end, there is one, from outside the tree: for Wilson's weight it is measured, at `β = 1.0111331(21)` with a jump of `0.026721(59)` in the mean plaquette
(Arnold, Bunk, Lippert, Schilling, arXiv:hep-lat/0210010); for sharper weights a first-order transition is proved (van Enter, Shlosman, arXiv:cond-mat/0306362, read in abstract only). That Wilson's own is of first order has been disputed (Lang, Neuhaus, arXiv:hep-lat/9311030). Nothing of this is proved here.

**Does it select one strength?** Let `n` be the charge that Wilson's weight looks at, `e^{β Σ cos nθ}`, `θ` the angle round a plaquette.
* **`same_sum`**: on every lattice the partition function is the same for every `n ≠ 0`: turning each link `n` times as far keeps the measure. So the free energy is the same function of `β`, and so is any corner of it (`same_limit`, **`same_corner`**).
* **`stiffness`**: but the strength is not. For small angles the weight is `β n² θ²/2`, so `1/e² = n² β`.
* **`corner_strengths`**: so one corner `βc` gives the strengths `n² βc`, all of them different.
* **`near_any`**: and if the electron has `k` units of the lattice's charge, `1/α` at the corner is `4π (n/k)² βc`; with whole `n` and `k` that comes as near to any positive number as one likes.

**What it teaches.** On a bare lattice the corner fixes the strength of one unit of charge, and does not say which charge is one unit. That has to come from what the lattice is made of, and the tree's cells do give it (`least_waves` in `CellCorner.lean`).

**In numbers, outside Lean.** With `n = k = 1` the corner has `1/α = 4π · 1.0111 = 12.7` for the lattice's own strength, and about `5` as it is seen from afar (`α = 0.20 ± 0.015`, measured on the lattice, as Bennett and Nielsen quote it). What is needed at Planck's energy is about `105` (`Selects.lean`: one loop, the known particles). Light is far inside its free phase, not at the corner. `n = 2` gives `51`, `n = 3` gives `114`.
Bennett and Nielsen (arXiv:hep-ph/9607278) get near `137` with several copies of light and other groups; the number of copies is what replaces `n/k` there.

**Triviality check.** `same_sum` is the invariance of Haar measure under `θ ↦ nθ`; the content is that it moves the strength and not the corner. `near_any` is that the rational numbers are dense.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real MeasureTheory Filter Topology ProbabilityTheory RH.RunningElectron

/-- The angles of a link. -/
abbrev Ang := AddCircle (2 * π)

instance : Fact (0 < 2 * π) := ⟨by positivity⟩

/-- The cosine of an angle. -/
def cosA : Ang → ℝ := Real.Angle.cos

theorem cosA_cont : Continuous cosA := Real.Angle.continuous_cos

theorem cosA_le (x : Ang) : |cosA x| ≤ 1 := by
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact abs_cos_le_one θ

section Lattice

variable {E P : Type*} [Fintype E] [Fintype P] (D : P → E → ℤ)

/-- The angle round a plaquette: the links' angles, with the signs and numbers `D`. -/
def round (A : E → Ang) (p : P) : Ang := ∑ e, D p e • A e

/-- Wilson's sum for the charge `n`. -/
def wilsonSum (n : ℤ) (A : E → Ang) : ℝ := ∑ p, cosA (n • round D A p)

/-- The partition function of light's lattice for the charge `n`. -/
def lightZ (n : ℤ) (β : ℝ) : ℝ := ∫ A : E → Ang, exp (β * wilsonSum D n A)

theorem wilsonSum_turn (n : ℤ) (A : E → Ang) : wilsonSum D n A = wilsonSum D 1 (fun e => n • A e) := by
  unfold wilsonSum round
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [one_smul, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun e _ => smul_comm _ _ _

/-- Turning every link `n` times as far keeps the measure. -/
theorem turn_links {n : ℤ} (hn : n ≠ 0) : MeasurePreserving (fun (A : E → Ang) e => n • A e) :=
  measurePreserving_pi _ _ fun _ => Measure.measurePreserving_zsmul volume hn

theorem wilsonSum_cont (n : ℤ) : Continuous (wilsonSum D n) := by
  unfold wilsonSum round
  exact continuous_finset_sum _ fun p _ => cosA_cont.comp ((continuous_finset_sum _ fun e _ => (continuous_apply e).zsmul _).zsmul _)

/-- **On every lattice the partition function is the same for every charge.** -/
theorem same_sum {n : ℤ} (hn : n ≠ 0) (β : ℝ) : lightZ D n β = lightZ D 1 β := by
  have h := (turn_links (E := E) hn).map_eq
  have hm : AEStronglyMeasurable (fun A : E → Ang => exp (β * wilsonSum D 1 A)) (Measure.map (fun (A : E → Ang) e => n • A e) volume) :=
    (Real.continuous_exp.comp (continuous_const.mul (wilsonSum_cont D 1))).aestronglyMeasurable
  have h2 := integral_map (turn_links (E := E) hn).measurable.aemeasurable hm
  rw [h] at h2
  rw [lightZ, lightZ, h2]
  simp only [wilsonSum_turn D n]

theorem wilsonSum_le (n : ℤ) (A : E → Ang) : |wilsonSum D n A| ≤ Fintype.card P := by
  unfold wilsonSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => cosA_le _).trans ?_)
  simp

theorem lightZ_cgf (n : ℤ) (β : ℝ) : log (lightZ D n β) = cgf (wilsonSum D n) volume β := rfl

/-- The free energy of a finite lattice is smooth. -/
theorem finite_smooth (n : ℤ) (β : ℝ) : DifferentiableAt ℝ (fun β => log (lightZ D n β)) β := by
  have h : integrableExpSet (wilsonSum D n) (volume : Measure (E → Ang)) = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    have hc : Continuous fun A : E → Ang => exp (t * wilsonSum D n A) := Real.continuous_exp.comp (continuous_const.mul (wilsonSum_cont D n))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : β ∈ interior (integrableExpSet (wilsonSum D n) (volume : Measure (E → Ang))) := by rw [h, interior_univ]; exact Set.mem_univ β
  exact (analyticAt_cgf h2).differentiableAt

/-- **A finite lattice has no corner and selects nothing.** -/
theorem finite_selects_nothing (n : ℤ) {β T T' : ℝ} (h : Answers (fun β => log (lightZ D n β)) T β) (h' : Answers (fun β => log (lightZ D n β)) T' β) : T = T' :=
  smooth_selects_nothing (finite_smooth D n β).hasDerivAt h h'

end Lattice

/-! ## The lattice without end -/

/-- **The free energy without end is the same for every charge**: lattices `L = 0, 1, 2, …`, the free energy for each unit of `v L`. -/
theorem same_limit {E P : ℕ → Type*} [∀ L, Fintype (E L)] [∀ L, Fintype (P L)] (D : ∀ L, P L → E L → ℤ) (v : ℕ → ℝ) {F : ℝ → ℝ}
    (hF : ∀ β, Tendsto (fun L => log (lightZ (D L) 1 β) / v L) atTop (𝓝 (F β))) {n : ℤ} (hn : n ≠ 0) (β : ℝ) : Tendsto (fun L => log (lightZ (D L) n β) / v L) atTop (𝓝 (F β)) := by
  simp only [fun L => same_sum (D L) hn β]; exact hF β

/-- **The strength** for the charge `n`: the weight against small angles is `n² β θ²/2`. -/
def strengthOf (n : ℤ) (β : ℝ) : ℝ := (n : ℝ) ^ 2 * β

theorem stiffness (n : ℤ) (β : ℝ) : Tendsto (fun θ : ℝ => β * (1 - cosA (n • (θ : Ang))) / θ ^ 2) (𝓝[≠] 0) (𝓝 (strengthOf n β / 2)) := by
  have h1 : Tendsto (fun θ : ℝ => sinc ((n : ℝ) * θ / 2)) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous fun θ : ℝ => sinc ((n : ℝ) * θ / 2) := continuous_sinc.comp (by fun_prop)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)); simpa using this
  have h2 := (h1.pow 2).const_mul ((n : ℝ) ^ 2 * β / 2)
  rw [one_pow, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ : θ ≠ 0 := hθ
  have e1 : cosA (n • (θ : Ang)) = cos ((n : ℝ) * θ) := by
    have : n • (θ : Ang) = ((n • θ : ℝ) : Ang) := (QuotientAddGroup.mk_zsmul _ θ n).symm
    rw [this, zsmul_eq_mul]; exact Real.Angle.cos_coe _
  have e2 : 1 - cos ((n : ℝ) * θ) = 2 * sin ((n : ℝ) * θ / 2) ^ 2 := by
    have := cos_sq' ((n : ℝ) * θ / 2); have h3 := cos_two_mul ((n : ℝ) * θ / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h3; rw [h3, this]; ring
  rw [e1, e2]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [sinc_of_ne_zero (by positivity)]; field_simp

/-- **One corner, many strengths**: the strengths at one corner `βc` differ from charge to charge. -/
theorem corner_strengths {βc : ℝ} (hβ : 0 < βc) {n k : ℕ} (h : n ≠ k) : strengthOf n βc ≠ strengthOf k βc := by
  intro h1
  have h2 := mul_right_cancel₀ hβ.ne' h1
  have h3 : ((n : ℤ) : ℝ) = ((k : ℤ) : ℝ) := (sq_eq_sq₀ (by positivity) (by positivity)).1 h2
  exact h (by exact_mod_cast h3)

/-- **The same corner for every charge, and so no one strength.** If one coupling `βc` answers to two totals `T < T'` of the free energy without end, so that it is not smooth there, the same holds for every charge `n ≥ 1`, with the strength `n² βc`. -/
theorem same_corner {E P : ℕ → Type*} [∀ L, Fintype (E L)] [∀ L, Fintype (P L)] (D : ∀ L, P L → E L → ℤ) (v : ℕ → ℝ) {F : ℝ → ℝ}
    (hF : ∀ β, Tendsto (fun L => log (lightZ (D L) 1 β) / v L) atTop (𝓝 (F β))) {βc T T' : ℝ} (hβ : 0 < βc) (hT : T < T') (h : Answers F T βc) (h' : Answers F T' βc) :
    (∀ n : ℕ, 1 ≤ n → ∃ G : ℝ → ℝ, (∀ β, Tendsto (fun L => log (lightZ (D L) n β) / v L) atTop (𝓝 (G β))) ∧ Answers G T βc ∧ Answers G T' βc ∧ ¬DifferentiableAt ℝ G βc) ∧
      ¬∃ s : ℝ, ∀ n : ℕ, 1 ≤ n → strengthOf n βc = s := by
  refine ⟨fun n hn => ⟨F, fun β => same_limit D v hF (by exact_mod_cast (by omega : n ≠ 0)) β, h, h', fun hd => hT.ne (smooth_selects_nothing hd.hasDerivAt h h')⟩, ?_⟩
  rintro ⟨s, hs⟩
  exact corner_strengths hβ (show (1 : ℕ) ≠ 2 by norm_num) ((hs 1 le_rfl).trans (hs 2 (by norm_num)).symm)

/-- **As near to any value as one likes.** If the electron has `k` units of the lattice's charge and the weight looks at `n`, the corner gives `1/α = 4π (n/k)² βc`; some whole `n` and `k` bring that within `ε` of any positive `a`. -/
theorem near_any {βc a ε : ℝ} (hβ : 0 < βc) (ha : 0 < a) (hε : 0 < ε) : ∃ n k : ℕ, 1 ≤ n ∧ 1 ≤ k ∧ |4 * π * ((n : ℝ) / k) ^ 2 * βc - a| < ε := by
  have hc : 0 < 4 * π * βc := by positivity
  have h1 : √(a / (4 * π * βc)) < √((a + ε) / (4 * π * βc)) := sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by linarith) hc)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn h1
  have hr0 : (0 : ℝ) < r := (sqrt_nonneg _).trans_lt hr1
  have hrq : 0 < r := by exact_mod_cast hr0
  have e : ((r.num.toNat : ℝ) / (r.den : ℝ)) = r := by
    have h3 : ((r.num.toNat : ℤ) : ℝ) = (r.num : ℝ) := by rw [Int.toNat_of_nonneg (Rat.num_pos.2 hrq).le]
    rw [← Int.cast_natCast, h3]; exact_mod_cast (Rat.num_div_den r)
  refine ⟨r.num.toNat, r.den, ?_, r.den_pos, ?_⟩
  · have := Rat.num_pos.2 hrq; omega
  · rw [e]
    have l1 : a < 4 * π * (r : ℝ) ^ 2 * βc := by
      have := (sqrt_lt' hr0).1 hr1
      rw [div_lt_iff₀ hc] at this; linarith
    have l2 : 4 * π * (r : ℝ) ^ 2 * βc < a + ε := by
      have := (lt_sqrt hr0.le).1 hr2
      rw [lt_div_iff₀ hc] at this; linarith
    rw [abs_lt]; constructor <;> linarith

end RH.SpinSlip

end
