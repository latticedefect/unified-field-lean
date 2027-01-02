import Vendor.Whole.Jan01.PairWaves.SpinTurns
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The spin of each of two bodies turns in the field of the other

Tom, 2027-01-02: "Derive it".

* `farK_space2`, **`body_pull`**, **`body_curl`**, **`spin_curl`**: the pull of a mass, and the curls of the drag of a mass that moves and of a spin. The last is the field of a magnet, `(3 (S·n) n − S)/r³`.
* **`body_rate`**, **`two_spins_turn`**: the spin of each of two bodies turns at the rate `ε² [(m/r³) d × (3/2 v − 2 v') + (3 (J·n) n − J)/r³]`, with `m`, `v'` and `J` the mass, the velocity and the spin of the other and `d` the way from it.
* **`one_lap`**: on a circle round a mass at rest that is `3π M/r` in one lap, forward: one half of what the closest point of an ellipse with `p = r` moves on (`bodies_drift`).
* `polar_mean`: on a circle through the poles of the other's spin its drag turns the gyroscope by `J/(2r³)` in the mean.
* **`gravity_probe`**: for a gyroscope 642 km above the Earth the first part is between `6.60″` and `6.61″` in a year.

**What it teaches.** The `3/2` is from the potential and the `2` from the drag, and both are of one field. That `3/2 v − 2 v'` is not a multiple of the difference of the two velocities comes from the axes: they are lined up with those of one who is at rest, and who that is turns them.

**What it is not.** The Earth here is a round mass on its own: its flattening and the Sun are left out. The satellite Gravity Probe B measured `6.602″ ± 0.018″` in a year (Everitt and others, 2011); that number is not used.
**Triviality check.** Barker and O'Connell (1975) have the rate for two bodies. The number is one line from `one_lap`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology Set RH.ColeyProblems RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus
open scoped ContDiff

theorem round3 : (0 : Fin 3) + 1 = 1 ∧ (0 : Fin 3) + 2 = 2 ∧ (1 : Fin 3) + 1 = 2 ∧ (1 : Fin 3) + 2 = 0 ∧ (2 : Fin 3) + 1 = 0 ∧ (2 : Fin 3) + 2 = 1 ∧ (0 : Fin 3).succ = 1 ∧ (1 : Fin 3).succ = 2 ∧ (2 : Fin 3).succ = 3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 1. The pull and the curl of one body -/

section body
variable {z S : ℝ → Coord 3} {m : ℝ} {p : Coord 4}

/-- From the body to the place, `d = x − z`. -/
def sep (z : ℝ → Coord 3) (p : Coord 4) (i : Fin 3) : ℝ := off z i p

/-- One over the distance changes in space along the line to the body. -/
theorem farK_space (hz : ContDiff ℝ ∞ z) (h : far2 z p ≠ 0) (i : Fin 3) : coordPartial i.succ (farK z) p = -(farK z p ^ 3 * sep z p i) := by
  obtain ⟨e1, e2, e3, -⟩ := far2_half hz p
  rw [(far_d hz h i.succ).2]
  congr 2
  fin_cases i
  · exact e1
  · exact e2
  · exact e3

/-- And once more. -/
theorem farK_space2 (hz : ContDiff ℝ ∞ z) (h : far2 z p ≠ 0) (j i : Fin 3) : coordPartial j.succ (coordPartial i.succ (farK z)) p = 3 * farK z p ^ 5 * sep z p i * sep z p j - farK z p ^ 3 * (if i = j then 1 else 0) := by
  have K := (farK_smooth hz h).differentiableAt (by simp)
  have O := (off_smooth hz i).contDiffAt (x := p) |>.differentiableAt (by simp)
  have ev : coordPartial i.succ (farK z) =ᶠ[𝓝 p] fun q => -1 * (farK z q * (farK z q * farK z q) * off z i q) := by
    filter_upwards [far_open hz h] with q hq; rw [farK_space hz hq, sep]; ring
  rw [Covariance.coordPartial_congr _ ev, coordPartial_const_mul, Covariance.coordPartial_mul _ (K.fun_mul (K.fun_mul K)) O, Covariance.coordPartial_mul _ K (K.fun_mul K), Covariance.coordPartial_mul _ K K, farK_space hz h, off_d hz, if_neg (Fin.succ_ne_zero j), sub_zero]
  simp only [Fin.succ_inj, sep, eq_comm (a := j)]; split_ifs <;> ring

/-- **The pull of a mass**: `−m d/r³`. -/
theorem body_pull (hz : ContDiff ℝ ∞ z) (h : far2 z p ≠ 0) (i : Fin 3) : pullU (bodyU m z) p i = -(m * farK z p ^ 3 * sep z p i) := by
  change coordPartial i.succ (fun q => m * farK z q) p = _
  rw [coordPartial_const_mul, farK_space hz h]; ring

/-- **The curl of the drag of a mass that moves**: `−m d × v/r³`. -/
theorem body_curl (hz : ContDiff ℝ ∞ z) (h : far2 z p ≠ 0) (i : Fin 3) : curlV (bodyV m z) p i = -(m * farK z p ^ 3 * cross3 (sep z p) (fun j => velV z j.succ (p 0)) i) := by
  have K := (farK_smooth hz h).differentiableAt (by simp)
  have d : ∀ a c : Fin 3, coordPartial a.succ (bodyV m z c.succ) p = -(m * farK z p ^ 3 * (velV z c.succ (p 0) * sep z p a)) := fun a c => by
    change coordPartial a.succ (fun q => m * (velV z c.succ (q 0) * farK z q)) p = _
    rw [coordPartial_const_mul, clocked_mul (velV_smooth hz c.succ) K (Fin.succ_ne_zero a), farK_space hz h]; ring
  rw [curlV, d, d, cross3]; ring

/-- **The curl of the drag of a spin**, twice: `(3 (S·n) n − S)/r³`, the field of a magnet. -/
theorem spin_curl (hz : ContDiff ℝ ∞ z) (hS : ContDiff ℝ ∞ S) (h : far2 z p ≠ 0) (i : Fin 3) :
    2 * curlV (spinV S z) p i = 3 * farK z p ^ 5 * (S (p 0) 0 * sep z p 0 + S (p 0) 1 * sep z p 1 + S (p 0) 2 * sep z p 2) * sep z p i - farK z p ^ 3 * S (p 0) i := by
  have K := (farK_smooth hz h).of_le two_inf
  have d : ∀ a c : Fin 3, coordPartial a.succ (spinV S z c.succ) p = -(1 / 4) * (2 * (S (p 0) (c + 1) * coordPartial a.succ (coordPartial (c + 2).succ (farK z)) p - S (p 0) (c + 2) * coordPartial a.succ (coordPartial (c + 1).succ (farK z)) p)) := fun a c => by
    change coordPartial a.succ (fun q => -(1 / 4) * whirl (S (q 0)) (farK z) c q) p = _
    rw [coordPartial_const_mul, whirl_d (comp_smooth hS) K c (Fin.succ_ne_zero a)]
  have k := K_sq h
  have f : far2 z p = sep z p 0 ^ 2 + sep z p 1 ^ 2 + sep z p 2 ^ 2 := rfl
  rw [f] at k
  rw [curlV, d, d]
  simp only [farK_space2 hz h]
  obtain ⟨r1, r2, r3, r4, r5, r6, -, -, -⟩ := round3
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · simp only [r1, r2, r3, r4, r5, r6, Fin.reduceEq, if_true, if_false]; linear_combination (-(3 * farK z p ^ 3 * S (p 0) 0)) * k
  · simp only [r1, r2, r3, r4, r5, r6, Fin.reduceEq, if_true, if_false]; linear_combination (-(3 * farK z p ^ 3 * S (p 0) 1)) * k
  · simp only [r1, r2, r3, r4, r5, r6, Fin.reduceEq, if_true, if_false]; linear_combination (-(3 * farK z p ^ 3 * S (p 0) 2)) * k

/-- The drag of a body with a mass and a spin. -/
def dragOf (m : ℝ) (S z : ℝ → Coord 3) (j : Fin 4) (q : Coord 4) : ℝ := bodyV m z j q + spinV S z j q

theorem spinV_smooth (hz : ContDiff ℝ ∞ z) (hS : ContDiff ℝ ∞ S) (h : far2 z p ≠ 0) (j : Fin 4) : ContDiffAt ℝ ∞ (spinV S z j) p := by
  have K := farK_smooth hz h
  have d : ∀ b, ContDiffAt ℝ ∞ (coordPartial b (farK z)) p := fun b => contDiffAt_coordPartial K (by simp) b
  have c : ∀ i, ContDiffAt ℝ ∞ (fun q : Coord 4 => S (q 0) i) p := fun i => (clocked_smooth (comp_smooth hS i)).contDiffAt
  refine Fin.cases contDiffAt_const (fun i => ?_) j
  exact contDiffAt_const.mul (contDiffAt_const.mul (((c _).mul (d _)).sub ((c _).mul (d _))))

theorem curl_add (hz : ContDiff ℝ ∞ z) (hS : ContDiff ℝ ∞ S) (h : far2 z p ≠ 0) (i : Fin 3) : curlV (dragOf m S z) p i = curlV (bodyV m z) p i + curlV (spinV S z) p i := by
  have a := fun j => ((body_smooth (m := m) (μ := fun _ => 0) hz contDiff_const h).2.2 j).differentiableAt (by simp)
  have b := fun j => (spinV_smooth hz hS h j).differentiableAt (by simp)
  have e : ∀ c j, coordPartial c (dragOf m S z j) p = coordPartial c (bodyV m z j) p + coordPartial c (spinV S z j) p := fun c j => coordPartial_add (a j) (b j) c
  simp only [curlV, e]; ring

/-- **The rate at which a body turns the spin of one that falls in its field**: `(m/r³) d × (3/2 v − 2 v')` from its mass and its motion `v'`, and `(3 (S·n) n − S)/r³` from its own spin `S`. -/
theorem body_rate (hz : ContDiff ℝ ∞ z) (hS : ContDiff ℝ ∞ S) (h : far2 z p ≠ 0) (v : Coord 3) (i : Fin 3) :
    turnRate (bodyU m z) (dragOf m S z) p v (pullU (bodyU m z) p) i = m * farK z p ^ 3 * cross3 (sep z p) (fun j => 3 / 2 * v j - 2 * velV z j.succ (p 0)) i +
      (3 * farK z p ^ 5 * (S (p 0) 0 * sep z p 0 + S (p 0) 1 * sep z p 1 + S (p 0) 2 * sep z p 2) * sep z p i - farK z p ^ 3 * S (p 0) i) := by
  rw [← spin_curl hz hS h i, turnRate, curl_add hz hS h, body_curl hz h]
  simp only [cross3, body_pull hz h]; ring
end body

/-! ## 2. Two bodies -/

/-- **The spin of each of two bodies turns in the field of the other.** Let two bodies go on two smooth paths that never meet, and let the other one have the mass `m l` and any spin `J`. For each small `ε` let a body with a spin fall through the place of the first at the time `t` with its velocity, outside which Einstein's vacuum equations hold, in metrics `G ε` that are there the field of the other up to what this order does not see; and let its acceleration go to Newton's. Then the arrow of its spin turns at the rate
`ε² [(m/r³) d × (3/2 v − 2 v') + (3 (J·n) n − J)/r³]`. The next term `ψ` of the rate of clocks has no part in it. -/
theorem two_spins_turn {q v a : Fin 2 → ℝ → E3} {m : Fin 2 → ℝ} {J : ℝ → Coord 3} (h : TwoPaths q v a) (hJ : ContDiff ℝ ∞ J) {k l : Fin 2} (hkl : l ≠ k) (t : ℝ) {σ : Coord 3} {ψ : Coord 4 → ℝ} (hψ : ContDiffAt ℝ 2 ψ (at' t (q k t)))
    {G : ℝ → MetricField 4} (near : Follows G (bodyU (m l) (paths q l)) ψ (dragOf (m l) J (paths q l)) (at' t (q k t))) (rul : Rules G (bodyU (m l) (paths q l)) ψ (dragOf (m l) J (paths q l)) (at' t (q k t)))
    {X X' : ℝ → ℝ → E3} {A : ℝ → E3} {B : ℝ → ℝ → Coord 4} (dX : ∀ ε s, HasDerivAt (X ε) (X' ε s) s) (ddX : ∀ ε, HasDerivAt (X' ε) (A ε) t) (X0 : ∀ ε, X ε t = q k t) (X1 : ∀ ε, X' ε t = v k t)
    (hA : ∀ j : Fin 3, Tendsto (fun ε => A ε j) (𝓝[≠] 0) (𝓝 (-(m l * ‖q k t - q l t‖⁻¹ ^ 3 * (q k t j - q l t j))))) (hB : ∀ j : Fin 3, Tendsto (fun ε => B ε t j.succ) (𝓝[≠] 0) (𝓝 (σ j)))
    (sp : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ T, Spins (G ε) (slowPath ε fun s => at' s (X ε s)) (fun s => B ε (ε * s)) T) (i : Fin 3) :
    Tendsto (fun ε => deriv (fun s => arrow ε (bodyU (m l) (paths q l) (at' s (X ε s))) (X' ε s) (B ε s) i) t / ε ^ 2) (𝓝[≠] 0)
      (𝓝 (cross3 (fun i => m l * ‖q k t - q l t‖⁻¹ ^ 3 * cross3 (fun j => q k t j - q l t j) (fun j => 3 / 2 * v k t j - 2 * v l t j) i +
        (3 * ‖q k t - q l t‖⁻¹ ^ 5 * (J t 0 * (q k t 0 - q l t 0) + J t 1 * (q k t 1 - q l t 1) + J t 2 * (q k t 2 - q l t 2)) * (q k t i - q l t i) - ‖q k t - q l t‖⁻¹ ^ 3 * J t i)) σ i)) := by
  have hz : ContDiff ℝ ∞ (paths q l) := h.smooth l
  have fn : far2 (paths q l) (at' t (q k t)) ≠ 0 := by
    rw [show far2 (paths q l) (at' t (q k t)) = _ from (far_at (q l) t (q k t)).1]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 (h.apart' t hkl.symm)))
  have K : farK (paths q l) (at' t (q k t)) = ‖q k t - q l t‖⁻¹ := (far_at (q l) t (q k t)).2
  have sm := body_smooth (m := m l) (μ := fun _ => 0) hz contDiff_const fn
  have se : sep (paths q l) (at' t (q k t)) = fun j => q k t j - q l t j := funext fun j => off_at (paths q l) t (q k t) j
  have T0 : at' t (q k t) 0 = t := rfl
  have vl : ∀ j : Fin 3, velV (paths q l) j.succ t = v l t j := fun j => by
    have := fun j => (e3_d (h.dq l t) j).deriv
    fin_cases j
    · exact this 0
    · exact this 1
    · exact this 2
  have pu : ∀ j, pullU (bodyU (m l) (paths q l)) (at' t (q k t)) j = -(m l * ‖q k t - q l t‖⁻¹ ^ 3 * (q k t j - q l t j)) := fun j => by rw [body_pull hz fn, K, se]
  obtain ⟨a', ha'⟩ : ∃ a' : E3, a' = WithLp.toLp 2 fun j => -(m l * ‖q k t - q l t‖⁻¹ ^ 3 * (q k t j - q l t j)) := ⟨_, rfl⟩
  have main := spin_turns (a := a') near rul (sm.1.of_le two_top) hψ (fun j => ((sm.2.2 j).add (spinV_smooth hz hJ fn j)).of_le two_top) dX ddX X0 X1 (fun j => by rw [ha']; exact hA j) hB sp i
  refine main.trans (le_of_eq ?_)
  have r : turnRate (bodyU (m l) (paths q l)) (dragOf (m l) J (paths q l)) (at' t (q k t)) (v k t) a' = fun i => m l * ‖q k t - q l t‖⁻¹ ^ 3 * cross3 (fun j => q k t j - q l t j) (fun j => 3 / 2 * v k t j - 2 * v l t j) i +
        (3 * ‖q k t - q l t‖⁻¹ ^ 5 * (J t 0 * (q k t 0 - q l t 0) + J t 1 * (q k t 1 - q l t 1) + J t 2 * (q k t 2 - q l t 2)) * (q k t i - q l t i) - ‖q k t - q l t‖⁻¹ ^ 3 * J t i) := funext fun i => by
    have e : (a' : Coord 3) = pullU (bodyU (m l) (paths q l)) (at' t (q k t)) := funext fun j => by rw [pu, ha']
    rw [e, body_rate hz hJ fn, K, se, T0]; simp only [vl]
  rw [r]

/-! ## 3. One lap round a body at rest -/

/-- The place on a circle in the plane of the first two axes, and its velocity. -/
def ringAt (r w t : ℝ) : Coord 3 := ![r * Real.cos (w * t), r * Real.sin (w * t), 0]
def ringGo (r w t : ℝ) : Coord 3 := ![-(r * w * Real.sin (w * t)), r * w * Real.cos (w * t), 0]

/-- **On a circle round a mass at rest the spin turns evenly about the axis of the circle, forward**, at `3/2 (M/r)` times the rate `w` of the motion. So in one lap it is turned by `3π M/r`, one half of what the closest point of an ellipse moves on, `6π M/p` (`bodies_drift`), for `p = r`. -/
theorem one_lap {M r w : ℝ} (hr : 0 < r) (hw : 0 < w) (t : ℝ) :
    (∀ i, M * r⁻¹ ^ 3 * cross3 (ringAt r w t) (fun j => 3 / 2 * ringGo r w t j - 2 * (0 : ℝ)) i = (![0, 0, 3 / 2 * (M / r) * w] : Coord 3) i) ∧ 3 / 2 * (M / r) * w * (2 * Real.pi / w) = 3 * Real.pi * M / r ∧ 3 * Real.pi * M / r = 1 / 2 * (6 * Real.pi * M / r) := by
  have s := Real.sin_sq_add_cos_sq (w * t)
  refine ⟨fun i => ?_, by field_simp, by ring⟩
  fin_cases i
  · simp [cross3, ringAt, ringGo]
  · simp [cross3, ringAt, ringGo]
  · simp [cross3, ringAt, ringGo]; field_simp; linear_combination M * s

/-- **On a circle through the poles of a spin `j`** its drag turns the other's spin in the mean by `j/(2r³)` about its own axis. -/
theorem polar_mean (j : ℝ) : (∫ θ in (0 : ℝ)..2 * Real.pi, (3 * (j * Real.sin θ) * Real.cos θ)) / (2 * Real.pi) = 0 ∧ (∫ θ in (0 : ℝ)..2 * Real.pi, (3 * (j * Real.sin θ) * Real.sin θ - j)) / (2 * Real.pi) = j / 2 := by
  have p := Real.pi_pos
  constructor
  · rw [show (fun θ => 3 * (j * Real.sin θ) * Real.cos θ) = fun θ => 3 * j * (Real.sin θ * Real.cos θ) from funext fun θ => by ring, intervalIntegral.integral_const_mul, integral_sin_mul_cos₁]; simp
  · rw [show (fun θ => 3 * (j * Real.sin θ) * Real.sin θ - j) = fun θ => 3 * j * Real.sin θ ^ 2 - j from funext fun θ => by ring, intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _), intervalIntegral.integral_const_mul, integral_sin_sq, intervalIntegral.integral_const]
    simp; field_simp; ring

/-! ## 4. The gyroscope that was measured -/

/-- **A gyroscope in orbit round the Earth**, 642 km up: with the Earth's `GM = 3.986004418·10¹⁴ m³/s²`, the speed of light and the distance `r = 7027.4 km` from the centre, its axis turns by `3/2 (GM/c²r) √(GM/r³)` in a second: between `6.60″` and `6.61″` in a year of `365¼` days. -/
theorem gravity_probe : (6.60 : ℝ) < 3 / 2 * (3.986004418e14 / (299792458 ^ 2 * 7.0274e6)) * √(3.986004418e14 / 7.0274e6 ^ 3) * 31557600 * (180 * 3600 / Real.pi) ∧
    3 / 2 * (3.986004418e14 / (299792458 ^ 2 * 7.0274e6)) * √(3.986004418e14 / 7.0274e6 ^ 3) * 31557600 * (180 * 3600 / Real.pi) < (6.61 : ℝ) := by
  have p := Real.pi_pos
  have p1 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have p2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have s1 : (1.0717e-3 : ℝ) < √(3.986004418e14 / 7.0274e6 ^ 3) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have s2 : √(3.986004418e14 / 7.0274e6 ^ 3) < (1.07175e-3 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have c : (3 : ℝ) / 2 * (3.986004418e14 / (299792458 ^ 2 * 7.0274e6)) * √(3.986004418e14 / 7.0274e6 ^ 3) * 31557600 * (180 * 3600 / Real.pi) = (3 / 2 * (3.986004418e14 / (299792458 ^ 2 * 7.0274e6)) * 31557600 * (180 * 3600)) * √(3.986004418e14 / 7.0274e6 ^ 3) / Real.pi := by ring
  rw [c]
  generalize √(3.986004418e14 / 7.0274e6 ^ 3) = s at *
  constructor
  · rw [lt_div_iff₀ p]; nlinarith
  · rw [div_lt_iff₀ p]; nlinarith

end RH.PairWaves

end

#print axioms RH.PairWaves.farK_space2
#print axioms RH.PairWaves.body_pull
#print axioms RH.PairWaves.body_curl
#print axioms RH.PairWaves.spin_curl
#print axioms RH.PairWaves.body_rate
#print axioms RH.PairWaves.two_spins_turn
#print axioms RH.PairWaves.one_lap
#print axioms RH.PairWaves.polar_mean
#print axioms RH.PairWaves.gravity_probe
