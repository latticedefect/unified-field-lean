import Vendor.Whole.Jan01.ShrinkingPair.SmallMoves
import Vendor.Whole.Jan01.ShrinkingPair.ChargedHoles
import Vendor.Whole.Dec23.ChemicalPotential.ChargedGas

/-!
# Making a pair: the positron is the electron run backward in time, and what a pair costs near charged bodies

Tom, 2027-01-01: "this is like pair production in positron", of two charged bodies that come together or part. In `docs/DERIVATION_CHAIN_CLEAN.md` §2.3.9 he says what the pair is: the electron goes with time and the positron against it, the charges add to zero, the light must bring two rest masses, 1.022 MeV, and a nucleus must take the momentum. Each of these is proved here, for the exact motion of a small charged body in the exact fields of `Balanced.lean` and `ChargedHoles.lean`. All energies are for one unit of the body's mass, measured far away.

* **`backward_is_anti`**: in every metric and every field, a path of a body with charge `e`, run backward, is a path of a body with charge `−e`, and only so. **`energy_back`**: with minus the energy.
* **`never_turns`**: no path of a body turns round in time by itself. **`two_bands`**: those that go with time have at least the energy `e(1 − 1/V) + 1/V`, those that go against it at most `e(1 − 1/V) − 1/V`. Between is a gap of `2/V`.
* **`pair_cost`**: so a pair made at one place costs at least `2/V`: two rest masses far away, and less near the bodies, by the rate of the clock there. **`pair_mass`**, **`light_needs_a_partner`**: what makes a pair has at least the mass 2, so one ray of light never does, at any place; something must take the momentum.
* **`free_pair_iff`**: a pair from nothing, one far away and its partner near the bodies, costs nothing exactly if `e > 1` and `V ≥ (e + 1)/(e − 1)`. **`partner_stays`**, **`partner_near`**: the partner can then never leave; round one body of mass `M` it stays within `M(e − 1)/2`.
* **`edge_potential`**, **`edge_tanh`**: the potential at the edge of a charged hole is `K/(C + 1) = tanh (α/2)`, half the boost. **`free_somewhere_iff`**: pairs are free somewhere outside it exactly if the charge times this is more than one.
* **`gas_rests_iff`**, **`gas_or_pairs`**: and exactly to there the gas of pairs of `ChargedGas.lean` exists: where pairs are free, it does not.

**What it teaches.** Charge equal to mass is the border again. Bodies with no more charge than mass are never made in pairs by the field (`no_own_kind`), and they are the ones that can hang at rest or fall together. An electron has `2 · 10²¹` times more charge than mass in these units, so what rules it is the field's work, and that must pay two rest masses.

**Triviality check.** Stueckelberg and Feynman for the backward path, Klein and Sauter for the crossing of the bands, Denardo and Ruffini for the places of negative energy near a charged hole. The proof of the first is that the force of a field is odd in the velocity and that of the metric even. New in the tree: the potential in the gas of pairs, which was a free number, is that of the hole.

**Elsewhere.** What light must bring: `LightPays.lean`. How often pairs are made: the turn in time that `never_turns` forbids to a path is a wave's passage through the gap, `OneWave.lean`, `ElectronWave.lean`, `HowOften.lean`.

**Not here.** That an electron is such a small body, or has the cells of §2.3.9. And two holes that part are not a pair: their charges are equal, not opposite.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.PairMaking

open Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.KerrGeodesic RH.GravityLaw.Linearised RH.ColeyProblems RH.ShrinkingPair.Weyl RH.ShrinkingPair.StaticLight RH.ShrinkingPair.Balanced RH.ShrinkingPair.SmallMoves

local notation "pd" => coordPartial

/-! ## 1. Backward in time -/

/-- The same path, run backward. -/
def back {n : ℕ} (γ : ℝ → Coord n) (t : ℝ) : Coord n := γ (-t)

theorem back_back {n : ℕ} (γ : ℝ → Coord n) : back (back γ) = γ := funext fun t => by simp only [back, neg_neg]

theorem vel_back {n : ℕ} (γ : ℝ → Coord n) (t : ℝ) : vel (back γ) t = -vel γ (-t) := funext fun i => deriv_comp_neg (f := fun u => γ u i) (x := t)

theorem mom_back {n : ℕ} (g : MetricField n) (γ : ℝ → Coord n) (t : ℝ) : mom g (back γ) t = -mom g γ (-t) := by
  simp only [mom, vel_back, Matrix.mulVec_neg, back]

theorem quad_neg {n : ℕ} (g : MetricField n) (q v : Coord n) : quad g q (-v) = quad g q v := by
  simp only [quad, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

theorem anti_of_back {g : MetricField 4} {Φ : Coord 4 → ℝ} {e : ℝ} {γ : ℝ → Coord 4} (h : ChargedFall g Φ e γ) : ChargedFall g Φ (-e) (back γ) := fun t l => by
  have h1 := ((h (-t) l).comp t (hasDerivAt_neg t)).neg
  have e1 : (fun u => mom g (back γ) u l) = fun u => -((fun u => mom g γ u l) ∘ fun u => -u) u := funext fun u => by rw [mom_back]; rfl
  rw [e1]
  refine h1.congr_deriv ?_
  simp only [vel_back, quad_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  rw [show back γ t = γ (-t) from rfl]
  ring

/-- **A path with charge `e`, run backward in time, is a path with charge `−e`**, in every metric and every field. -/
theorem backward_is_anti (g : MetricField 4) (Φ : Coord 4 → ℝ) (e : ℝ) (γ : ℝ → Coord 4) : ChargedFall g Φ e γ ↔ ChargedFall g Φ (-e) (back γ) :=
  ⟨anti_of_back, fun h => by have := anti_of_back h; rwa [neg_neg, back_back] at this⟩

/-! ## 2. The energy of a small body of any charge -/

/-- The energy for each unit of mass: that of the clock, and that of the charge in the potential. -/
def energy (V : Coord 3 → ℝ) (e : ℝ) (γ : ℝ → Coord 4) (t : ℝ) : ℝ := vel γ t 0 / V (space (γ t)) ^ 2 + e * (1 - (V (space (γ t)))⁻¹)

/-- **Backward it has minus the energy**, as the charge `−e`. -/
theorem energy_back (V : Coord 3 → ℝ) (e : ℝ) (γ : ℝ → Coord 4) (t : ℝ) : energy V (-e) (back γ) t = -energy V e γ (-t) := by
  simp only [energy, vel_back, Pi.neg_apply, back]; ring

/-- A small body with the charge `e` for each unit of its mass, by its own clock, in the places `W`. -/
structure Body (V : Coord 3 → ℝ) (W : Set (Coord 3)) (e : ℝ) (γ : ℝ → Coord 4) : Prop where
  inside : ∀ t, space (γ t) ∈ W
  twice : ∀ t, TwiceDiffAt γ t
  law : ChargedFall (rest V) (volt V) e γ
  clock : ∀ t, quad (rest V) (γ t) (vel γ t) = -1

theorem quad_eq {V : Coord 3 → ℝ} {q : Coord 4} (h0 : 0 < V (space q)) (v : Coord 4) : quad (rest V) q v = -(v 0 / V (space q)) ^ 2 + ∑ l : Fin 3, (V (space q) * v l.succ) ^ 2 := by
  obtain ⟨e0, e1⟩ := exp_bal (V := V) (q := q) h0
  rw [quad_rest, e0]
  simp only [e1]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun l _ => by ring

section body
variable {V : Coord 3 → ℝ} {W : Set (Coord 3)} {e : ℝ} {γ : ℝ → Coord 4}

/-- Run backward, it is a body with the charge `−e`. -/
theorem Body.reverse (h : Body V W e γ) : Body V W (-e) (back γ) := by
  refine ⟨fun t => h.inside (-t), fun t => ⟨fun i => ?_, fun i => ?_⟩, anti_of_back h.law, fun t => ?_⟩
  · exact ((h.twice (-t)).1 i).comp t differentiableAt_id.neg
  · have e1 : (fun u => vel (back γ) u i) = fun u => -vel γ (-u) i := funext fun u => by rw [vel_back]; rfl
    rw [e1]
    exact (((h.twice (-t)).2 i).comp t differentiableAt_id.neg).neg
  · rw [vel_back, quad_neg]; exact h.clock (-t)

theorem energy_deriv (hV : ∀ y ∈ W, ContDiffAt ℝ 2 V y) (h0 : ∀ y ∈ W, 0 < V y) (h : Body V W e γ) (t : ℝ) : HasDerivAt (energy V e γ) 0 t := by
  have hp := h0 _ (h.inside t)
  have v2 := hV _ (h.inside t)
  have l0 := h.law t 0
  have hs : Static fun q => quad (rest V) q (vel γ t) := fun q s => by simp only [quad_rest, bal, static_static _ q s]
  rw [hs.pd_zero, (slope_sum v2 hp _).1] at l0
  have dy : ∀ i : Fin 3, HasDerivAt (fun t => space (γ t) i) (vel γ t i.succ) t := fun i => ((h.twice t).1 i.succ).hasDerivAt
  have dV : HasDerivAt (fun t => V (space (γ t))) (∑ i, pd i V (space (γ t)) * vel γ t i.succ) t := by
    refine (hasDerivAt_along (γ := fun t => space (γ t)) (v2.differentiableAt (by norm_num)) fun i => (dy i).differentiableAt).congr_deriv ?_
    exact Finset.sum_congr rfl fun i _ => by rw [vel, (dy i).deriv]
  have hi := ((dV.inv hp.ne').const_sub 1).const_mul e
  have e1 : energy V e γ = fun u => -mom (rest V) γ u 0 + e * (1 - (V (space (γ u)))⁻¹) := funext fun u => by rw [(mom_rest u (h0 _ (h.inside u))).1, energy, neg_neg]
  rw [e1]
  refine (l0.neg.add hi).congr_deriv ?_
  have e2 : ∑ i : Fin 3, pd i V (space (γ t)) / V (space (γ t)) ^ 2 * vel γ t i.succ = (∑ i : Fin 3, pd i V (space (γ t)) * vel γ t i.succ) / V (space (γ t)) ^ 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e2]; ring

/-- **The energy does not change.** -/
theorem energy_kept (hV : ∀ y ∈ W, ContDiffAt ℝ 2 V y) (h0 : ∀ y ∈ W, 0 < V y) (h : Body V W e γ) (s t : ℝ) : energy V e γ s = energy V e γ t :=
  is_const_of_deriv_eq_zero (fun t => (energy_deriv hV h0 h t).differentiableAt) (fun t => (energy_deriv hV h0 h t).deriv) s t

/-- The far clock runs at least at the rate `V`, one way or the other. -/
theorem rate_ge (h0 : ∀ y ∈ W, 0 < V y) (h : Body V W e γ) (t : ℝ) : V (space (γ t)) ≤ |vel γ t 0| := by
  have hp := h0 _ (h.inside t)
  have c := h.clock t
  rw [quad_eq hp] at c
  have s0 : 0 ≤ ∑ l : Fin 3, (V (space (γ t)) * vel γ t l.succ) ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  have h1 : 1 ≤ (vel γ t 0 / V (space (γ t))) ^ 2 := by linarith
  have h2 : 1 ≤ |vel γ t 0 / V (space (γ t))| := by
    by_contra hc
    push Not at hc
    have h3 := abs_nonneg (vel γ t 0 / V (space (γ t)))
    rw [← sq_abs] at h1
    nlinarith
  rwa [abs_div, abs_of_pos hp, le_div_iff₀ hp, one_mul] at h2

/-- **No path turns round in time**: one that goes with time once goes with it always. -/
theorem never_turns (h0 : ∀ y ∈ W, 0 < V y) (h : Body V W e γ) {s : ℝ} (hs : 0 < vel γ s 0) (t : ℝ) : 0 < vel γ t 0 := by
  by_contra hc
  push Not at hc
  have hct : Continuous fun t => vel γ t 0 := continuous_iff_continuousAt.2 fun t => ((h.twice t).2 0).continuousAt
  obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge hct ⟨t, hc⟩ ⟨s, hs.le⟩
  have h1 := rate_ge h0 h u
  have hu' : vel γ u 0 = 0 := hu
  rw [hu', abs_zero] at h1
  exact absurd (h0 _ (h.inside u)) (not_lt.2 h1)

/-- **Two bands of energy, with a gap of `2/V` between**: above it the paths that go with time, below it those that go against it. -/
theorem two_bands (h0 : ∀ y ∈ W, 0 < V y) (h : Body V W e γ) (t : ℝ) :
    (0 < vel γ t 0 ∧ e * (1 - (V (space (γ t)))⁻¹) + (V (space (γ t)))⁻¹ ≤ energy V e γ t) ∨ (vel γ t 0 < 0 ∧ energy V e γ t ≤ e * (1 - (V (space (γ t)))⁻¹) - (V (space (γ t)))⁻¹) := by
  have hp := h0 _ (h.inside t)
  have h1 := rate_ge h0 h t
  have h2 : 0 < V (space (γ t)) ^ 2 := pow_pos hp 2
  have e1 : (V (space (γ t)))⁻¹ = V (space (γ t)) / V (space (γ t)) ^ 2 := by field_simp
  have e2 : vel γ t 0 / V (space (γ t)) ^ 2 = energy V e γ t - e * (1 - (V (space (γ t)))⁻¹) := by rw [energy]; ring
  rcases lt_or_ge 0 (vel γ t 0) with hv | hv
  · rw [abs_of_pos hv] at h1
    have h3 := div_le_div_of_nonneg_right h1 h2.le
    rw [← e1, e2] at h3
    exact Or.inl ⟨hv, by linarith⟩
  · rw [abs_of_nonpos hv] at h1
    have h3 := div_le_div_of_nonneg_right h1 h2.le
    rw [← e1, neg_div, e2] at h3
    exact Or.inr ⟨by linarith, by linarith⟩

/-- **What a pair costs at one place**: at least `2/V`, two rest masses by the clock there. -/
theorem pair_cost (h0 : ∀ y ∈ W, 0 < V y) {δ : ℝ → Coord 4} (h : Body V W e γ) (h' : Body V W (-e) δ) {s t : ℝ} (hγ : 0 < vel γ s 0) (hδ : 0 < vel δ t 0) (hy : space (δ t) = space (γ s)) :
    2 / V (space (γ s)) ≤ energy V e γ s + energy V (-e) δ t := by
  have a := (two_bands h0 h s).resolve_right fun k => absurd k.1 (not_lt.2 hγ.le)
  have b := (two_bands h0 h' t).resolve_right fun k => absurd k.1 (not_lt.2 hδ.le)
  rw [hy] at b
  have e1 : 2 / V (space (γ s)) = (V (space (γ s)))⁻¹ + (V (space (γ s)))⁻¹ := by ring
  rw [e1]; linarith [a.2, b.2]

end body

/-! ## 3. Light alone makes no pair -/

/-- **What makes a pair has at least the mass of two bodies at rest**, near any bodies. -/
theorem pair_mass {V : Coord 3 → ℝ} {q : Coord 4} (h0 : 0 < V (space q)) {u v : Coord 4} (hu : quad (rest V) q u = -1) (hv : quad (rest V) q v = -1) (u0 : 0 < u 0) (v0 : 0 < v 0) : quad (rest V) q (u + v) ≤ -(2 ^ 2) := by
  rw [quad_eq h0] at hu hv ⊢
  have a0 : 0 < u 0 / V (space q) := div_pos u0 h0
  have b0 : 0 < v 0 / V (space q) := div_pos v0 h0
  simp only [Pi.add_apply, add_div, mul_add, Fin.sum_univ_three] at hu hv ⊢
  generalize u 0 / V (space q) = a at hu a0 ⊢
  generalize v 0 / V (space q) = b at hv b0 ⊢
  generalize V (space q) * u (Fin.succ 0) = x at hu ⊢
  generalize V (space q) * u (Fin.succ 1) = y at hu ⊢
  generalize V (space q) * u (Fin.succ 2) = z at hu ⊢
  generalize V (space q) * v (Fin.succ 0) = x' at hv ⊢
  generalize V (space q) * v (Fin.succ 1) = y' at hv ⊢
  generalize V (space q) * v (Fin.succ 2) = z' at hv ⊢
  have key : 1 + (x * x' + y * y' + z * z') ≤ a * b := by
    refine le_of_sq_le_sq ?_ (mul_pos a0 b0).le
    have e1 : (a * b) ^ 2 = (1 + (x ^ 2 + y ^ 2 + z ^ 2)) * (1 + (x' ^ 2 + y' ^ 2 + z' ^ 2)) := by
      rw [mul_pow, show a ^ 2 = 1 + (x ^ 2 + y ^ 2 + z ^ 2) by linarith, show b ^ 2 = 1 + (x' ^ 2 + y' ^ 2 + z' ^ 2) by linarith]
    rw [e1]
    nlinarith [sq_nonneg (x - x'), sq_nonneg (y - y'), sq_nonneg (z - z'), sq_nonneg (x * y' - y * x'), sq_nonneg (x * z' - z * x'), sq_nonneg (y * z' - z * y')]
  nlinarith

/-- **One ray of light never turns into a pair**, at any place: something else must take the momentum. -/
theorem light_needs_a_partner {V : Coord 3 → ℝ} {q : Coord 4} (h0 : 0 < V (space q)) {k u v : Coord 4} (hk : quad (rest V) q k = 0) (hu : quad (rest V) q u = -1) (hv : quad (rest V) q v = -1) (u0 : 0 < u 0) (v0 : 0 < v 0) : k ≠ u + v := fun h => by
  have := pair_mass h0 hu hv u0 v0
  rw [← h, hk] at this; norm_num at this

/-! ## 4. A pair from nothing -/

/-- **When the field pays for the pair**: one far away at rest, the energy 1, and its partner of the other charge at rest where the function of the bodies is `V`. -/
theorem free_pair_iff {e V : ℝ} (he : 0 ≤ e) (hV : 0 < V) : 1 + (-e * (1 - V⁻¹) + V⁻¹) ≤ 0 ↔ 1 < e ∧ (e + 1) / (e - 1) ≤ V := by
  have e1 : 1 + (-e * (1 - V⁻¹) + V⁻¹) = ((e + 1) - (e - 1) * V) / V := by field_simp; ring
  rw [e1, div_nonpos_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact absurd hV (not_lt.2 h)
    · have h1 : 0 < (e - 1) * V := by linarith
      have h2 : 0 < e - 1 := by
        by_contra hc
        exact absurd h1 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hV.le))
      exact ⟨by linarith, by rw [div_le_iff₀ h2]; linarith⟩
  · rintro ⟨h1, h2⟩
    rw [div_le_iff₀ (by linarith)] at h2
    exact Or.inr ⟨by linarith, hV.le⟩

/-- **The partner never leaves**: with the energy `−1` or less it stays, for all time, where the pair costs nothing. -/
theorem partner_stays {V : Coord 3 → ℝ} {W : Set (Coord 3)} {e : ℝ} {γ : ℝ → Coord 4} (hV : ∀ y ∈ W, ContDiffAt ℝ 2 V y) (h0 : ∀ y ∈ W, 0 < V y) (he : 0 ≤ e) (h : Body V W (-e) γ) {s : ℝ} (hs : 0 < vel γ s 0) (hE : energy V (-e) γ s ≤ -1) (t : ℝ) :
    1 < e ∧ (e + 1) / (e - 1) ≤ V (space (γ t)) := by
  have a := (two_bands h0 h t).resolve_right fun k => absurd k.1 (not_lt.2 (never_turns h0 h hs t).le)
  have b := energy_kept hV h0 h s t
  exact (free_pair_iff he (h0 _ (h.inside t))).1 (by linarith [a.2])

/-- In the field of one body of mass `M` that is the distance `M(e − 1)/2` from it. -/
theorem within_iff {M r e : ℝ} (hr : 0 < r) (he : 1 < e) : (e + 1) / (e - 1) ≤ 1 + M / r ↔ r ≤ M * (e - 1) / 2 := by
  have h1 : 0 < e - 1 := by linarith
  rw [div_le_iff₀ h1, show (1 + M / r) * (e - 1) = (e - 1) + M * (e - 1) / r by ring, show (e + 1 ≤ e - 1 + M * (e - 1) / r) ↔ 2 ≤ M * (e - 1) / r from ⟨fun h => by linarith, fun h => by linarith⟩, le_div_iff₀ hr, le_div_iff₀ two_pos, mul_comm]

/-- **Round one body the partner stays within `M(e − 1)/2`.** -/
theorem partner_near {M e : ℝ} (hM : 0 < M) {x : Fin 1 → E3} {γ : ℝ → Coord 4} (he : 0 ≤ e) (h : Body (well (fun _ => M) x) (clear x) (-e) γ) {s : ℝ} (hs : 0 < vel γ s 0) (hE : energy (well (fun _ => M) x) (-e) γ s ≤ -1) (t : ℝ) :
    1 < e ∧ radius (space (γ t) - place (x 0)) ≤ M * (e - 1) / 2 := by
  obtain ⟨h1, h2⟩ := partner_stays (fun _ hy => smooth_well hy) (fun y _ => well_pos (fun _ => hM.le) y) he h hs hE t
  have hr : 0 < radius (space (γ t) - place (x 0)) := Real.sqrt_pos.2 (radius_sq_pos (h.inside t 0))
  refine ⟨h1, (within_iff hr h1).1 (h2.trans_eq ?_)⟩
  rw [well, Fin.sum_univ_one, pointMass]
  ring

/-! ## 5. The edge of a charged hole, and the gas of pairs -/

open RH.ShrinkingPair.ChargedHoles (hub hub_pos)
open RH.ChemicalPotential (pair_summable_iff)
open RH.FabricEntropy (gas)

section edge
variable {C K e : ℝ}

/-- **The potential at the edge of a charged hole**: `K/(C + 1)`, the charge over the radius. -/
theorem edge_potential (hC : 0 ≤ C) : Tendsto (fun x => -(K * Real.sinh x / hub C x)) atBot (𝓝 (K / (C + 1))) := by
  have e1 : (fun x => -(K * Real.sinh x / hub C x)) = fun x => K * (1 - Real.exp x ^ 2) / ((1 + Real.exp x ^ 2) + C * (1 - Real.exp x ^ 2)) := funext fun x => by
    have hy := (Real.exp_pos x).ne'
    have n1 : hub C x = ((1 + Real.exp x ^ 2) + C * (1 - Real.exp x ^ 2)) / (2 * Real.exp x) := by
      rw [hub, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]; field_simp; ring
    have n2 : K * Real.sinh x = -(K * (1 - Real.exp x ^ 2)) / (2 * Real.exp x) := by rw [Real.sinh_eq, Real.exp_neg]; field_simp; ring
    rw [n1, n2, div_div_div_cancel_right₀ (mul_ne_zero two_ne_zero hy), neg_div, neg_neg]
  rw [e1]
  have hc : ContinuousAt (fun y : ℝ => K * (1 - y ^ 2) / ((1 + y ^ 2) + C * (1 - y ^ 2))) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    have : (1 + (0 : ℝ) ^ 2) + C * (1 - (0 : ℝ) ^ 2) = 1 + C := by ring
    rw [this]; positivity
  have h1 := hc.tendsto.comp Real.tendsto_exp_atBot
  have e2 : K * (1 - (0 : ℝ) ^ 2) / ((1 + (0 : ℝ) ^ 2) + C * (1 - (0 : ℝ) ^ 2)) = K / (C + 1) := by ring_nf
  rw [e2] at h1; exact h1

/-- For the mass `m = Cσ`, the charge `q = Kσ` and the radius `m + σ` it is `q/r₊`. -/
theorem edge_charge {σ : ℝ} (hσ : 0 < σ) : K / (C + 1) = K * σ / (C * σ + σ) := by
  rw [show C * σ + σ = (C + 1) * σ by ring, mul_div_mul_right _ _ hσ.ne']

/-- **It is the speed of half the boost.** -/
theorem edge_tanh (α : ℝ) : Real.sinh α / (Real.cosh α + 1) = Real.tanh (α / 2) := by
  have h1 : Real.sinh α = 2 * Real.sinh (α / 2) * Real.cosh (α / 2) := by rw [← Real.sinh_two_mul]; congr 1; ring
  have h2 : Real.cosh α + 1 = 2 * Real.cosh (α / 2) * Real.cosh (α / 2) := by
    have h3 : Real.cosh α = Real.cosh (α / 2) ^ 2 + Real.sinh (α / 2) ^ 2 := by rw [← Real.cosh_two_mul]; congr 1; ring
    rw [h3]; linear_combination -Real.cosh_sq (α / 2)
  have hp := (Real.cosh_pos (α / 2)).ne'
  rw [h1, h2, Real.tanh_eq_sinh_div_cosh, mul_div_mul_right _ _ hp, mul_div_mul_left _ _ two_ne_zero]

/-- **Where outside a charged hole a pair costs nothing**: the clock there, `exp x` without the charge, is slow enough. -/
theorem free_there_iff {x : ℝ} (hC : 0 ≤ C) (hx : x < 0) : 1 + (-e * -(K * Real.sinh x / hub C x) + 1 / hub C x) < 0 ↔ Real.exp x * (e * K - C + 1) < e * K - C - 1 := by
  have hp := hub_pos hC hx.le
  have hy : 0 < Real.exp x := Real.exp_pos x
  have hy1 : Real.exp x < 1 := Real.exp_lt_one_iff.2 hx
  have e1 : 1 + (-e * -(K * Real.sinh x / hub C x) + 1 / hub C x) = (1 + Real.exp x) * (Real.exp x * (e * K - C + 1) - (e * K - C - 1)) / (2 * Real.exp x * hub C x) := by
    have n1 : hub C x + 1 + e * K * Real.sinh x = (1 + Real.exp x) * (Real.exp x * (e * K - C + 1) - (e * K - C - 1)) / (2 * Real.exp x) := by
      rw [hub, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]; field_simp; ring
    have n2 : 1 + (-e * -(K * Real.sinh x / hub C x) + 1 / hub C x) = (hub C x + 1 + e * K * Real.sinh x) / hub C x := by field_simp; ring
    rw [n2, n1, div_div]
  have hd : 0 < 2 * Real.exp x * hub C x := by positivity
  rw [e1, div_neg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · exact absurd hd (not_lt.2 h.le)
    · have := (pos_iff_neg_of_mul_neg h).1 (by linarith); linarith
  · intro h
    exact Or.inr ⟨mul_neg_of_pos_of_neg (by linarith) (by linarith), hd⟩

/-- **Pairs are free somewhere outside a charged hole exactly if the charge times the potential of its edge is more than one rest mass.** -/
theorem free_somewhere_iff (hC : 0 ≤ C) : (∃ x < 0, 1 + (-e * -(K * Real.sinh x / hub C x) + 1 / hub C x) < 0) ↔ 1 < e * (K / (C + 1)) := by
  have hC1 : 0 < C + 1 := by linarith
  rw [show e * (K / (C + 1)) = e * K / (C + 1) by ring, lt_div_iff₀ hC1, one_mul]
  constructor
  · rintro ⟨x, hx, h⟩
    rw [free_there_iff hC hx] at h
    have hy : 0 < Real.exp x := Real.exp_pos x
    have hy1 : Real.exp x < 1 := Real.exp_lt_one_iff.2 hx
    by_contra hc
    push Not at hc
    rcases le_or_gt 0 (e * K - C + 1) with h1 | h1
    · have := mul_nonneg hy.le h1; linarith
    · nlinarith
  · intro h
    have k1 : 0 < e * K - C - 1 := by linarith
    have k2 : 0 < e * K - C + 1 := by linarith
    have hy : 0 < (e * K - C - 1) / (2 * (e * K - C + 1)) := by positivity
    have hlt : (e * K - C - 1) / (2 * (e * K - C + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    refine ⟨Real.log ((e * K - C - 1) / (2 * (e * K - C + 1))), Real.log_neg hy hlt, (free_there_iff hC (Real.log_neg hy hlt)).2 ?_⟩
    rw [Real.exp_log hy]
    have : (e * K - C - 1) / (2 * (e * K - C + 1)) * (e * K - C + 1) = (e * K - C - 1) / 2 := by field_simp
    rw [this]; linarith

/-- **Bodies with no more charge than mass are never made by a hole**: for them pairs are free nowhere. -/
theorem no_own_kind (hC : 0 ≤ C) (hCK : C ^ 2 - K ^ 2 = 1) (hK : 0 ≤ K) (he : e ≤ 1) : ¬∃ x < 0, 1 + (-e * -(K * Real.sinh x / hub C x) + 1 / hub C x) < 0 := by
  rw [free_somewhere_iff hC, not_lt]
  have h1 : K / (C + 1) ≤ 1 := by rw [div_le_one (by linarith)]; nlinarith
  have h2 : 0 ≤ K / (C + 1) := by positivity
  nlinarith

/-- **The gas of pairs at the hole's potential**, with the energy 1 for each: at every temperature it exists exactly while the charge times the potential of the edge is less than one rest mass. -/
theorem gas_rests_iff {t : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (hK : 0 ≤ K) (he : 0 ≤ e) :
    Summable (gas (Real.exp (e * (K / (C + 1)) / t)) (Real.exp (-(e * (K / (C + 1)) / t))) (Real.exp (-(1 / t)))) ↔ e * (K / (C + 1)) < 1 := by
  rw [pair_summable_iff ht, abs_of_nonneg (by positivity)]

/-- **Where pairs are free there is no gas of pairs at rest.** -/
theorem gas_or_pairs {t : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (hK : 0 ≤ K) (he : 0 ≤ e) (h : ∃ x < 0, 1 + (-e * -(K * Real.sinh x / hub C x) + 1 / hub C x) < 0) :
    ¬Summable (gas (Real.exp (e * (K / (C + 1)) / t)) (Real.exp (-(e * (K / (C + 1)) / t))) (Real.exp (-(1 / t)))) := by
  rw [gas_rests_iff ht hC hK he, not_lt]
  exact ((free_somewhere_iff hC).1 h).le

end edge

end RH.ShrinkingPair.PairMaking

end

#print axioms RH.ShrinkingPair.PairMaking.backward_is_anti
#print axioms RH.ShrinkingPair.PairMaking.energy_back
#print axioms RH.ShrinkingPair.PairMaking.energy_kept
#print axioms RH.ShrinkingPair.PairMaking.never_turns
#print axioms RH.ShrinkingPair.PairMaking.two_bands
#print axioms RH.ShrinkingPair.PairMaking.pair_cost
#print axioms RH.ShrinkingPair.PairMaking.pair_mass
#print axioms RH.ShrinkingPair.PairMaking.light_needs_a_partner
#print axioms RH.ShrinkingPair.PairMaking.free_pair_iff
#print axioms RH.ShrinkingPair.PairMaking.partner_stays
#print axioms RH.ShrinkingPair.PairMaking.partner_near
#print axioms RH.ShrinkingPair.PairMaking.edge_potential
#print axioms RH.ShrinkingPair.PairMaking.edge_tanh
#print axioms RH.ShrinkingPair.PairMaking.free_somewhere_iff
#print axioms RH.ShrinkingPair.PairMaking.no_own_kind
#print axioms RH.ShrinkingPair.PairMaking.gas_rests_iff
#print axioms RH.ShrinkingPair.PairMaking.gas_or_pairs
