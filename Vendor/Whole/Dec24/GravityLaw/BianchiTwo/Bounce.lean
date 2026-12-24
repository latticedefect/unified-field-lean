import Vendor.Whole.Dec24.GravityLaw.BianchiTwo.Ricci
import Vendor.Whole.Dec24.GravityLaw.Kasner
import Vendor.Whole.Dec22.HartnollAdelic.AE3Walls
import Vendor.Whole.Dec22.HartnollAdelic.CMEpochs

/-!
# The bounce law of the billiard from Einstein's equations

* `wallSystem_iff_dewitt`: the vacuum equations of the Bianchi II metric are the motion of a particle with the DeWitt form as
  its kinetic term in the wall `½ e^(2 w(b))`, `w = RH.WallLattice.wall3 0` the curvature wall.
* `reflect3_eq_dewitt`: `RH.WallLattice.reflect3 w` is the reflection `v ↦ v − 2 (G(v, n)/G(n, n)) n` of the DeWitt form `G`,
  `n = G⁻¹ w` the normal of the wall.
* `bounce_law`, `bounce_epochs`: a vacuum solution for all times has a velocity at each end, both null, and the outgoing one is
  the reflection `reflect3 (wall3 0)` of the incoming one; at each end it approaches a vacuum Bianchi I solution.
* `bounce_kasner`: if its incoming Kasner exponents are `RH.BilliardBound.kasner u`, its outgoing ones are those of `u − 1`
  with the first two exchanged. `bounce_bkl`, `bounce_of_two_le`, `bounce_of_lt_two`: for `u > 1` they are a permutation of
  `kasner (bkl u)`, that is of `kasner (u − 1)` for `u ≥ 2` and of `kasner (1/(u − 1))` for `u < 2`.
* `exists_bounce`: for every `u > 0` there is such a solution, and it contracts at all times.

On the proof path: the record's wall reflection and its epoch map `bkl` are here the transition between two Kasner epochs of
one solution of Einstein's vacuum equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiTwo

open RH.GravityLaw RH.GravityLaw.Calculus
open RH.GravityLaw.Kasner (slab bianchiOne bianchiOne_gauge_free_iff)
open RH.GravityLaw.DeWittWave (dewitt dewittMetric)
open RH.WallLattice (wall3 on3 reflect3 pairD wall3_norm)
open RH.BilliardBound (kasner kasner_den_pos bkl bkl_kasner bkl_of_two_le bkl_of_lt_two)
open scoped BigOperators Topology Matrix
open Filter

/-! ## 1. The wall and its reflection -/

/-- The DeWitt form as a bilinear form. -/
def dewittForm (u v : Fin 3 → ℝ) : ℝ := u ⬝ᵥ (dewittMetric 0 *ᵥ v)

/-- The normal vector `G⁻¹ w` of a wall `w`. -/
def normal (w : Fin 3 → ℚ) : Fin 3 → ℝ := inverseMetric dewittMetric 0 *ᵥ fun i => (w i : ℝ)

theorem normal_apply (w : Fin 3 → ℚ) (i : Fin 3) : normal w i = (w i : ℝ) - (∑ j, (w j : ℝ)) / 2 := by
  rw [normal, RH.GravityLaw.DeWittWave.inverse_dewitt]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- A wall is its normal, read by the DeWitt form. -/
theorem dewittForm_normal (w : Fin 3 → ℚ) (v : Fin 3 → ℝ) : dewittForm v (normal w) = on3 w v := by
  simp only [dewittForm, dewittMetric, Matrix.mulVec, dotProduct, normal_apply, on3, Fin.sum_univ_three, Matrix.of_apply]
  simp
  ring

/-- The norm of the normal is the pairing of the wall with itself. -/
theorem dewittForm_normal_normal (w : Fin 3 → ℚ) : dewittForm (normal w) (normal w) = (pairD 3 w w : ℝ) := by
  rw [dewittForm_normal]
  simp only [on3, normal_apply, pairD, Fin.sum_univ_three]
  push_cast
  ring

/-- **The record's wall reflection is the reflection of the DeWitt form**: `v ↦ v − 2 (G(v, n)/G(n, n)) n`. -/
theorem reflect3_eq_dewitt (w : Fin 3 → ℚ) (v : Fin 3 → ℝ) :
    reflect3 w v = v - (2 * (dewittForm v (normal w) / dewittForm (normal w) (normal w))) • normal w := by
  funext i
  rw [dewittForm_normal, dewittForm_normal_normal]
  simp only [reflect3, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, normal_apply]
  ring

theorem on3_wall (v : Fin 3 → ℝ) : on3 (wall3 0) v = 2 * v 0 := by
  simp [on3, wall3, Fin.sum_univ_three]

theorem normal_wall : normal (wall3 0) = ![1, -1, -1] := by
  funext i
  rw [normal_apply]
  fin_cases i <;> simp [wall3, Fin.sum_univ_three] <;> norm_num

/-- The reflection in the curvature wall: `(v₀, v₁, v₂) ↦ (−v₀, v₁ + 2 v₀, v₂ + 2 v₀)`. -/
theorem reflect_wall (v : Fin 3 → ℝ) : reflect3 (wall3 0) v = ![-v 0, v 1 + 2 * v 0, v 2 + 2 * v 0] := by
  have hn : (pairD 3 (wall3 0) (wall3 0) : ℝ) = 2 := by rw [wall3_norm]; norm_num
  funext i
  simp only [reflect3, hn, on3_wall]
  fin_cases i <;> simp [wall3, Fin.sum_univ_three] <;> ring

/-- **One exponential wall.** The vacuum system is `b'' = −½ e^(2 w(b)) n` with the constraint
`dewitt(b') = −½ e^(2 w(b))`, for the curvature wall `w` and its normal `n`. -/
theorem wallSystem_iff_dewitt (b : Fin 3 → ℝ → ℝ) (I : Set ℝ) :
    WallSystem b I ↔ ∀ t ∈ I,
      dewitt (fun i => deriv (b i) t) = -(1 / 2) * Real.exp (2 * on3 (wall3 0) fun i => b i t) ∧
        ∀ j, deriv (deriv (b j)) t =
          -(1 / 2) * Real.exp (2 * on3 (wall3 0) fun i => b i t) * normal (wall3 0) j := by
  refine forall₂_congr fun t _ => ?_
  have e : 2 * (2 * b 0 t) = 4 * b 0 t := by ring
  rw [on3_wall, e, RH.GravityLaw.DeWittWave.dewitt_eq, normal_wall, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h3, h0, h1, h2⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ## 2. The vacuum solutions -/

/-- The Bianchi II metric in the gauge `N = e^(∑ b)`. -/
def gauged (b : Fin 3 → ℝ → ℝ) : MetricField 4 := bianchiTwo (fun t => Real.exp (∑ i, b i t)) b

theorem slab_univ : slab Set.univ = Set.univ := by ext; simp [slab]

theorem isVacuum_univ_iff {b : Fin 3 → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ 2 (b i)) :
    IsVacuum (gauged b) Set.univ ↔ WallSystem b Set.univ := by
  rw [← slab_univ]
  exact bianchiTwo_gauge_isVacuum_iff isOpen_univ fun i => (hb i).contDiffOn

/-- **Every vacuum Bianchi II metric of this gauge on an interval of times is a Taub solution.** -/
theorem isVacuum_iff_taub {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I)
    (hne : I.Nonempty) (hb : ∀ i, ContDiffOn ℝ 2 (b i) I) :
    IsVacuum (gauged b) (slab I) ↔ ∃ (k s : ℝ) (c v : Fin 2 → ℝ), 0 < k ∧ v 0 * v 1 = k ^ 2 ∧
      ∀ i, ∀ t ∈ I, b i t = taub k s c v i t :=
  (bianchiTwo_gauge_isVacuum_iff hI hb).trans (wallSystem_iff_taub hI hI' hne hb)

/-- **The Taub metrics are vacuum solutions of Einstein's equations on all of `ℝ⁴`**, Lorentzian at every point. -/
theorem taub_isVacuum {k : ℝ} (hk : 0 < k) (s : ℝ) (c v : Fin 2 → ℝ) (hv : v 0 * v 1 = k ^ 2) :
    IsVacuum (gauged (taub k s c v)) Set.univ ∧ ∀ q, IsLorentzianAt (gauged (taub k s c v)) q :=
  ⟨(isVacuum_univ_iff fun i => contDiff_taub hk s c v i).2 (taub_wallSystem hk s c v hv),
    fun _ => bianchiTwo_isLorentzianAt (Real.exp_ne_zero _)⟩

theorem exists_taub {b : Fin 3 → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ 2 (b i)) (hV : IsVacuum (gauged b) Set.univ) :
    ∃ (k s : ℝ) (c v : Fin 2 → ℝ), 0 < k ∧ v 0 * v 1 = k ^ 2 ∧ b = taub k s c v := by
  rw [← slab_univ, isVacuum_iff_taub isOpen_univ isPreconnected_univ Set.univ_nonempty fun i => (hb i).contDiffOn] at hV
  obtain ⟨k, s, c, v, hk, hv, h⟩ := hV
  exact ⟨k, s, c, v, hk, hv, funext fun i => funext fun t => h i t (Set.mem_univ t)⟩

/-! ## 3. The bounce law -/

/-- **The bounce law.** A vacuum solution `b` of the Bianchi II metric for all times has a velocity `vm` as `t → −∞` and a
velocity `vp` as `t → +∞`; both are null for the DeWitt form, `vm` runs into the wall, and `vp` is the reflection of `vm` in
the wall. -/
theorem bounce_law {b : Fin 3 → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ 2 (b i)) (hV : IsVacuum (gauged b) Set.univ) :
    ∃ vm vp : Fin 3 → ℝ, Tendsto (fun t i => deriv (b i) t) atBot (𝓝 vm) ∧
      Tendsto (fun t i => deriv (b i) t) atTop (𝓝 vp) ∧ vp = reflect3 (wall3 0) vm ∧
      dewitt vm = 0 ∧ dewitt vp = 0 ∧ 0 < on3 (wall3 0) vm ∧ on3 (wall3 0) vp < 0 := by
  obtain ⟨k, s, c, v, hk, hv, rfl⟩ := exists_taub hb hV
  refine ⟨_, _, tendsto_deriv_taub_atBot hk s c v, tendsto_deriv_taub_atTop hk s c v, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reflect_wall]
    funext i
    fin_cases i <;> simp <;> ring
  · rw [RH.GravityLaw.DeWittWave.dewitt_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -2 * hv
  · rw [RH.GravityLaw.DeWittWave.dewitt_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -2 * hv
  · rw [on3_wall]
    simpa using hk
  · rw [on3_wall]
    simpa using hk

/-- **The bounce law for given velocities at the two ends**: `vp = vm − 2 (G(vm, n)/G(n, n)) n`, `n` the normal of the wall. -/
theorem bounce_of_tendsto {b : Fin 3 → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ 2 (b i)) (hV : IsVacuum (gauged b) Set.univ)
    {vm vp : Fin 3 → ℝ} (hm : Tendsto (fun t i => deriv (b i) t) atBot (𝓝 vm))
    (hp : Tendsto (fun t i => deriv (b i) t) atTop (𝓝 vp)) :
    vp = reflect3 (wall3 0) vm ∧ vp = vm - (2 * (dewittForm vm (normal (wall3 0)) /
      dewittForm (normal (wall3 0)) (normal (wall3 0)))) • normal (wall3 0) := by
  obtain ⟨wm, wp, h1, h2, h3, -⟩ := bounce_law hb hV
  rw [tendsto_nhds_unique hm h1, tendsto_nhds_unique hp h2]
  exact ⟨h3, h3.trans (reflect3_eq_dewitt _ _)⟩

/-- **The two epochs.** At each end the vacuum Bianchi II solution approaches a vacuum Bianchi I solution, a straight line
`a + t v` on the null cone, and the two directions are exchanged by the reflection in the wall. -/
theorem bounce_epochs {b : Fin 3 → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ 2 (b i)) (hV : IsVacuum (gauged b) Set.univ) :
    ∃ am vm ap vp : Fin 3 → ℝ, vp = reflect3 (wall3 0) vm ∧
      (Tendsto (fun t i => b i t - (am i + t * vm i)) atBot (𝓝 0) ∧
        IsVacuum (bianchiOne (fun t => Real.exp (∑ i, (am i + t * vm i))) fun i t => am i + t * vm i) Set.univ) ∧
      Tendsto (fun t i => b i t - (ap i + t * vp i)) atTop (𝓝 0) ∧
        IsVacuum (bianchiOne (fun t => Real.exp (∑ i, (ap i + t * vp i))) fun i t => ap i + t * vp i) Set.univ := by
  have line : ∀ a w : Fin 3 → ℝ, dewitt w = 0 →
      IsVacuum (bianchiOne (fun t => Real.exp (∑ i, (a i + t * w i))) fun i t => a i + t * w i) Set.univ := by
    intro a w hw
    have hc : ∀ i, ContDiffOn ℝ 2 (fun t : ℝ => a i + t * w i) Set.univ := fun i =>
      (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn
    have := (bianchiOne_gauge_free_iff (b := fun i t => a i + t * w i) isOpen_univ isPreconnected_univ hc).2
      ⟨a, w, hw, fun _ _ _ => rfl⟩
    rwa [slab_univ] at this
  obtain ⟨vm, vp, h1, h2, h3, h4, h5, -⟩ := bounce_law hb hV
  obtain ⟨k, s, c, v, hk, hv, rfl⟩ := exists_taub hb hV
  obtain rfl := tendsto_nhds_unique h1 (tendsto_deriv_taub_atBot hk s c v)
  obtain rfl := tendsto_nhds_unique h2 (tendsto_deriv_taub_atTop hk s c v)
  obtain ⟨am, ham⟩ := tendsto_taub_sub_atBot hk s c v
  obtain ⟨ap, hap⟩ := tendsto_taub_sub_atTop hk s c v
  exact ⟨am, _, ap, _, h3, ⟨ham, line _ _ h4⟩, hap, line _ _ h5⟩

/-! ## 4. The Kasner exponents -/

/-- The Kasner exponents `pᵢ = bᵢ'/∑ b'` of the scale factors at the time `t`: the logarithmic rates of the lengths against
that of the volume. They do not depend on the choice of the time coordinate. -/
def exponents (b : Fin 3 → ℝ → ℝ) (t : ℝ) (i : Fin 3) : ℝ := deriv (b i) t / ∑ j, deriv (b j) t

/-- The volume of a vacuum Bianchi II solution has no stationary time, so its exponents are defined at all times. -/
theorem sum_deriv_ne_zero {b : Fin 3 → ℝ → ℝ} {I : Set ℝ} (h : WallSystem b I) {t : ℝ} (ht : t ∈ I) :
    ∑ j, deriv (b j) t ≠ 0 := by
  intro h0
  have h1 := (h t ht).2.2.2
  have h2 := Real.exp_pos (4 * b 0 t)
  rw [Fin.sum_univ_three] at h0
  have h3 : (deriv (b 0) t + deriv (b 1) t + deriv (b 2) t) ^ 2 = 0 := by rw [h0]; norm_num
  nlinarith [sq_nonneg (deriv (b 0) t), sq_nonneg (deriv (b 1) t), sq_nonneg (deriv (b 2) t)]

theorem tendsto_exponents {b : Fin 3 → ℝ → ℝ} {l : Filter ℝ} {v : Fin 3 → ℝ}
    (h : Tendsto (fun t i => deriv (b i) t) l (𝓝 v)) (hv : ∑ j, v j ≠ 0) :
    Tendsto (exponents b) l (𝓝 fun i => v i / ∑ j, v j) := by
  rw [tendsto_pi_nhds] at h ⊢
  exact fun i => (h i).div (tendsto_finsetSum _ fun j _ => h j) hv

/-- The reflection of the exponents of `u` is a multiple of the exponents of `u − 1` with the first two exchanged. -/
theorem reflect_kasner (u : ℝ) (i : Fin 3) : reflect3 (wall3 0) (kasner u) i =
    (1 - u + u ^ 2) / (1 + u + u ^ 2) * kasner (u - 1) (Equiv.swap 0 1 i) := by
  have h := (kasner_den_pos u).ne'
  have h' : 1 - u + u ^ 2 ≠ 0 := by nlinarith [sq_nonneg (u - 1)]
  obtain ⟨-, h1, h2, h0⟩ := RH.BilliardBound.hz_bounce u
  have e : u ^ 2 - u + 1 = 1 - u + u ^ 2 := by ring
  rw [e] at h0 h1 h2
  have s2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  rw [reflect_wall]
  fin_cases i <;> simp [s2, ← h0, ← h1, ← h2] <;> simp [kasner] <;> field_simp <;> ring

theorem sum_ends_ne_zero {k : ℝ} (hk : 0 < k) {v : Fin 2 → ℝ} (hv : v 0 * v 1 = k ^ 2) :
    ∑ j, (![k, v 0 - k, v 1 - k] : Fin 3 → ℝ) j ≠ 0 ∧ ∑ j, (![-k, v 0 + k, v 1 + k] : Fin 3 → ℝ) j ≠ 0 := by
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor <;> intro h
  · have : v 0 + v 1 = k := by linarith
    nlinarith [sq_nonneg (v 0 - v 1), congrArg (· ^ 2) this]
  · have : v 0 + v 1 = -k := by linarith
    nlinarith [sq_nonneg (v 0 - v 1), congrArg (· ^ 2) this]

/-- **The Taub transition on the Kasner circle.** If the exponents of a vacuum Bianchi II solution tend to `kasner u` as
`t → −∞`, they tend to the exponents of `u − 1`, the first two exchanged, as `t → +∞`. -/
theorem bounce_kasner {b : Fin 3 → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ 2 (b i)) (hV : IsVacuum (gauged b) Set.univ) {u : ℝ}
    (hu : Tendsto (exponents b) atBot (𝓝 (kasner u))) :
    Tendsto (exponents b) atTop (𝓝 fun i => kasner (u - 1) (Equiv.swap 0 1 i)) := by
  obtain ⟨vm, vp, h1, h2, h3, -⟩ := bounce_law hb hV
  obtain ⟨k, s, c, v, hk, hv, rfl⟩ := exists_taub hb hV
  obtain ⟨hs, hs'⟩ := sum_ends_ne_zero hk hv
  rw [← tendsto_nhds_unique h1 (tendsto_deriv_taub_atBot hk s c v)] at hs
  rw [← tendsto_nhds_unique h2 (tendsto_deriv_taub_atTop hk s c v)] at hs'
  have e := tendsto_nhds_unique hu (tendsto_exponents h1 hs)
  have h := tendsto_exponents h2 hs'
  set S := ∑ j, vm j
  have ev : vm = fun i => S * kasner u i := by
    funext i
    rw [e]
    field_simp
  set r := (1 - u + u ^ 2) / (1 + u + u ^ 2)
  have ew : ∀ i, vp i = S * r * kasner (u - 1) (Equiv.swap 0 1 i) := by
    intro i
    have h5 := reflect_kasner u i
    rw [mul_assoc, ← h5, h3, reflect_wall, reflect_wall, ev]
    fin_cases i <;> simp <;> ring
  have hsum : ∑ j, vp j = S * r := by
    simp only [ew, ← Finset.mul_sum]
    rw [Equiv.sum_comp (Equiv.swap 0 1) (kasner (u - 1)), RH.BilliardBound.kasner_sum, mul_one]
  have hf : (fun i => vp i / ∑ j, vp j) = fun i => kasner (u - 1) (Equiv.swap 0 1 i) := by
    funext i
    rw [hsum, ew]
    rw [hsum] at hs'
    exact mul_div_cancel_left₀ _ hs'
  rwa [hf] at h

/-- **BKL's epoch map is the Taub transition of Einstein's equations.** For `u > 1`, a vacuum Bianchi II solution whose
exponents come in as `kasner u` goes out with the exponents of the record's next epoch `kasner (bkl u)`, permuted. -/
theorem bounce_bkl {b : Fin 3 → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ 2 (b i)) (hV : IsVacuum (gauged b) Set.univ) {u : ℝ}
    (hu1 : 1 < u) (hu : Tendsto (exponents b) atBot (𝓝 (kasner u))) :
    ∃ σ : Equiv.Perm (Fin 3), Tendsto (exponents b) atTop (𝓝 fun i => kasner (bkl u) (σ i)) := by
  obtain ⟨σ, hσ⟩ := bkl_kasner hu1
  refine ⟨(Equiv.swap 0 1).trans σ.symm, ?_⟩
  have h := bounce_kasner hb hV hu
  convert h using 2
  funext i
  simp [hσ]

/-- For `u ≥ 2` the outgoing exponents are a permutation of `kasner (u − 1)`. -/
theorem bounce_of_two_le {b : Fin 3 → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ 2 (b i)) (hV : IsVacuum (gauged b) Set.univ) {u : ℝ}
    (hu2 : 2 ≤ u) (hu : Tendsto (exponents b) atBot (𝓝 (kasner u))) :
    ∃ σ : Equiv.Perm (Fin 3), Tendsto (exponents b) atTop (𝓝 fun i => kasner (u - 1) (σ i)) := by
  rw [← bkl_of_two_le hu2]
  exact bounce_bkl hb hV (by linarith) hu

/-- For `1 < u < 2` the outgoing exponents are a permutation of `kasner (1/(u − 1))`. -/
theorem bounce_of_lt_two {b : Fin 3 → ℝ → ℝ} (hb : ∀ i, ContDiff ℝ 2 (b i)) (hV : IsVacuum (gauged b) Set.univ) {u : ℝ}
    (hu1 : 1 < u) (hu2 : u < 2) (hu : Tendsto (exponents b) atBot (𝓝 (kasner u))) :
    ∃ σ : Equiv.Perm (Fin 3), Tendsto (exponents b) atTop (𝓝 fun i => kasner (1 / (u - 1)) (σ i)) := by
  rw [one_div, ← bkl_of_lt_two hu2]
  exact bounce_bkl hb hV hu1 hu

/-- **Every epoch bounces**: for every `u > 0` there is a vacuum Bianchi II solution for all times, contracting at all times,
whose exponents come in as `kasner u`. -/
theorem exists_bounce {u : ℝ} (hu : 0 < u) :
    ∃ b : Fin 3 → ℝ → ℝ, (∀ i, ContDiff ℝ 2 (b i)) ∧ IsVacuum (gauged b) Set.univ ∧
      (∀ t, ∑ i, deriv (b i) t < 0) ∧ Tendsto (exponents b) atBot (𝓝 (kasner u)) := by
  have hv : (![-1 / u, -u] : Fin 2 → ℝ) 0 * (![-1 / u, -u] : Fin 2 → ℝ) 1 = 1 ^ 2 := by
    simp; field_simp
  have hD := kasner_den_pos u
  refine ⟨taub 1 0 0 ![-1 / u, -u], fun i => contDiff_taub one_pos 0 0 _ i, (taub_isVacuum one_pos 0 0 _ hv).1, ?_, ?_⟩
  · intro t
    simp only [deriv_taub one_pos, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h1 := hit_energy one_pos 0 t
    have h2 := Real.exp_pos (4 * hit 1 0 t)
    have h3 : -1 < deriv (hit 1 0) t := by nlinarith
    have h4 : 1 ≤ 1 / u + u := by
      rw [div_add' _ _ _ hu.ne', le_div_iff₀ hu]
      nlinarith [sq_nonneg (u - 1)]
    have h5 : -1 / u = -(1 / u) := by ring
    rw [h5]
    linarith
  · have h := tendsto_exponents (tendsto_deriv_taub_atBot one_pos 0 0 ![-1 / u, -u]) (sum_ends_ne_zero one_pos hv).1
    convert h using 2
    funext i
    have hS : ∑ j, (![1, (![-1 / u, -u] : Fin 2 → ℝ) 0 - 1, (![-1 / u, -u] : Fin 2 → ℝ) 1 - 1] : Fin 3 → ℝ) j =
        -((1 + u + u ^ 2) / u) := by
      simp [Fin.sum_univ_three]; field_simp; ring
    rw [hS]
    have hu' := hu.ne'
    fin_cases i <;> simp [kasner] <;> field_simp <;> ring

end RH.GravityLaw.BianchiTwo
