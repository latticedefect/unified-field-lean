import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Kruskal
import Vendor.Whole.Dec24.GravityLaw.Bogoliubov.Rindler
import Vendor.Whole.Dec24.GravityLaw.Horizon
import Vendor.Whole.Dec23.ChemicalPotential.HawkingPotential

/-!
# Hawking's radiation from the metric

The parts, in the files of the folder `Bogoliubov/`: the wave equation of `kerrBL M a` and its modes at the horizon (`KerrWave`, `Modes`),
the Kruskal coordinate and its rate (`Kruskal`), the transform of the mode (`Gamma`), the change of modes for wave packets and its
normalisation (`Packets`, `Spectral`), the Planck law (`Planck`), the field in the vacuum of the Kruskal frequencies (`Fock`), and the
accelerated observer (`Rindler`).

Here they are joined to the record: the mean number of particles in the outgoing mode of frequency `ω` and angular momentum `m` is
`1/(e^{(ω − mΩ₊)/T} − 1)` with `T = κ₊/2π`, for the `Ω₊`, `κ₊` of the metric (`hawking_metric`), for the tree's `kp`, `omp`
(`hawking_kerr`), for Schwarzschild `T = 1/8πM` (`hawking_schwarzschild`), and for the rung `D` the tree's `hawkT D`
(`hawking_rung`).

On the proof path: `RH.HawkingRungs.planck_of_bogoliubov` and `RH.ChemicalPotential.hawkT`, with their inputs derived.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Bogoliubov

open Filter Topology
open RH.GravityLaw.Horizon (IsHorizonData)
open RH.KerrComplexTime (rp rm kp omp)
open RH.HawkingRungs (kap omg)
open RH.ChemicalPotential (hawkT)

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- **Hawking's radiation of a Kerr hole**: for `0 ≤ a < M` and a mode with `ω − mΩ₊ > 0`, the mean number of particles in the outgoing
packets of the horizon frequency `ω − mΩ₊`, in the vacuum of the Kruskal frequencies, tends to `1/(e^{(ω − mΩ₊)/T} − 1)`,
`T = κ₊/2π`. -/
theorem hawking_kerr {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {om m : ℝ} (hp : 0 < om - m * omp M a) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    Tendsto (fun δ => occupation (toU (kp M a) (packet φ (om - m * omp M a) δ))) (𝓝[>] 0)
      (𝓝 ((1 / (Real.exp ((om - m * omp M a) / (kp M a / (2 * Real.pi))) - 1) : ℝ) : ℂ)) := by
  have h1 := hawking_number (kp_pos ha h) hp hφ hc h0
  have e : 2 * Real.pi * ((om - m * omp M a) / kp M a) = (om - m * omp M a) / (kp M a / (2 * Real.pi)) := by field_simp
  rwa [e] at h1

/-- **The same with the angular velocity and the surface gravity read off the metric**: for any `Ω`, `κ` for which `∂_v + Ω∂_φ̃` is the null
generator of the horizon and `κ` its surface gravity (`RH.GravityLaw.Horizon.IsHorizonData`, at one point off the axis). -/
theorem hawking_metric {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {Ω κ : ℝ} {p : Coord 4} (hr : p 1 = rp M a) (hs : Real.sin (p 2) ≠ 0)
    (hd : IsHorizonData M a Ω κ p) {om m : ℝ} (hp : 0 < om - m * Ω) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    Tendsto (fun δ => occupation (toU κ (packet φ (om - m * Ω) δ))) (𝓝[>] 0)
      (𝓝 ((1 / (Real.exp ((om - m * Ω) / (κ / (2 * Real.pi))) - 1) : ℝ) : ℂ)) := by
  obtain ⟨rfl, rfl⟩ := (RH.GravityLaw.Horizon.horizon_data_iff (ha.trans_lt h) (by nlinarith) hr hs _ _).1 hd
  exact hawking_kerr ha h hp hφ hc h0

/-- **Schwarzschild**: `κ₊ = 1/4M` and the temperature is `1/8πM`. -/
theorem hawking_schwarzschild {M : ℝ} (hM : 0 < M) {om : ℝ} (hom : 0 < om) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    Tendsto (fun δ => occupation (toU (1 / (4 * M)) (packet φ om δ))) (𝓝[>] 0)
      (𝓝 ((1 / (Real.exp (om / (1 / (8 * Real.pi * M))) - 1) : ℝ) : ℂ)) := by
  have h1 := hawking_number (κ := 1 / (4 * M)) (by positivity) hom hφ hc h0
  have e : 2 * Real.pi * (om / (1 / (4 * M))) = om / (1 / (8 * Real.pi * M)) := by field_simp; norm_num
  rwa [e] at h1

/-- **The rung `D`**: for the Kerr hole `M = D/4`, `a = √(D − 1)/2` of the record, `D > 2`, the temperature is the tree's `hawkT D` and
the angular velocity the tree's `omg D`, so the derived number is the record's `1/(e^{2π(ω − mΩ)/κ(D)} − 1)`. -/
theorem hawking_rung {D : ℝ} (hD : 2 < D) {om m : ℝ} (hp : 0 < om - m * omg D) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    kp (D / 4) (Real.sqrt (D - 1) / 2) / (2 * Real.pi) = hawkT D ∧ omp (D / 4) (Real.sqrt (D - 1) / 2) = omg D ∧
    Tendsto (fun δ => occupation (toU (kp (D / 4) (Real.sqrt (D - 1) / 2)) (packet φ (om - m * omg D) δ))) (𝓝[>] 0)
      (𝓝 ((1 / (Real.exp ((om - m * omg D) / hawkT D) - 1) : ℝ) : ℂ)) ∧
    1 / (Real.exp ((om - m * omg D) / hawkT D) - 1) = 1 / (Real.exp (2 * Real.pi * (om - m * omg D) / kap D) - 1) := by
  have h1 := (RH.HawkingRungs.kap_eq_kp hD).1
  have h2 : omp (D / 4) (Real.sqrt (D - 1) / 2) = omg D := RH.HawkingRungs.omg_eq_kerr hD
  have hk : 0 < kap D := RH.ChemicalPotential.kap_pos hD
  refine ⟨by rw [h1, hawkT], h2, ?_, by rw [RH.ChemicalPotential.div_hawkT]⟩
  rw [h1]
  have h3 := hawking_number hk hp hφ hc h0
  have e : 2 * Real.pi * ((om - m * omg D) / kap D) = (om - m * omg D) / hawkT D := by
    rw [RH.ChemicalPotential.div_hawkT]; ring
  rwa [e] at h3

/-- **The number does not depend on when the packet leaves**: moving a packet by `s` in `u = t − r*`, at a fixed time as close to the horizon
(`r* → −∞`) as one likes, where the wave equation is that of `horizon_outgoing`, does not change its occupation. -/
theorem occupation_late {κ : ℝ} (hκ : 0 < κ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (s : ℝ) :
    occupation (toU κ fun u => f (u - s)) = occupation (toU κ f) := by
  have g1 : ContDiff ℝ ∞ (fun u => f (u - s)) := hf.comp (contDiff_id.sub contDiff_const)
  have g2 : HasCompactSupport (fun u => f (u - s)) := hc.comp_homeomorph (Homeomorph.subRight s)
  have hft : ∀ w, ‖ft (fun u => f (u - s)) w‖ = ‖ft f w‖ := by
    intro w
    have h1 : ft (fun u => f (u - s)) w = Complex.exp (Complex.I * w * s) * ft f w := by
      rw [ft, ft, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_sub_right_eq_self (fun U : ℝ => Complex.exp (Complex.I * w * s) * (f U * Complex.exp (Complex.I * w * U))) s]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only
      rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [h1, norm_mul, Complex.norm_exp]; simp
  rw [occupation_eq hκ g1 g2, occupation_eq hκ hf hc, meanNumber, meanNumber, negPart_toU hκ g1 g2, negPart_toU hκ hf hc,
    kg_spectral g1 g2, kg_spectral hf hc]
  simp only [hft]

/-- **Hawking's radiation, from the wave equation to the Planck law.** For the Kerr hole `0 ≤ a < M` and a mode `ω`, `m` of horizon frequency
`q = ω − mΩ₊ > 0`:
1. the radial operator of `□` on `kerrBL M a` (`kerr_mode`), on the outgoing profile `e^{iq r*}`, tends to zero at the horizon;
2. that mode is the power `(−U)^{iq/κ₊}` of `U = −e^{−κ₊(t − r*)}`, and `κ₊` is the rate at which the metric is regular in `U`;
3. its Fourier transform in `U` at `−k` is `−e^{−πq/κ₊}` times the one at `k`, as the convergence factor is removed;
4. for wave packets the normalised weights of the positive and negative frequencies of `U` tend to `A`, `B` with `A − B = 1` and
   `A = e^{2πq/κ₊} B`;
5. `B` is the limit of the mean number of particles and is `1/(e^{q/T} − 1)`, `T = κ₊/2π`. -/
theorem hawking_radiation {M a : ℝ} (ha : 0 ≤ a) (h : a < M) {om m : ℝ} (lam : ℝ) (hp : 0 < om - m * omp M a) {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (h0 : φ ≠ 0) :
    Tendsto (fun r => deriv (deriv (outProfile (om - m * omp M a))) (tort M a r) +
        (((om - m * a / (r ^ 2 + a ^ 2)) ^ 2 - pot M a lam r : ℝ) : ℂ) * outProfile (om - m * omp M a) (tort M a r))
      (𝓝[>] rp M a) (𝓝 0) ∧
    (∀ t r : ℝ, outMode (om - m * omp M a) (t - tort M a r) =
      ((-kruskalU (kp M a) (t - tort M a r) : ℝ) : ℂ) ^ ((((om - m * omp M a) / kp M a : ℝ) : ℂ) * Complex.I)) ∧
    (∃ c : ℝ, 0 < c ∧
      Tendsto (fun r => RH.GravityLaw.Horizon.Del M a r / (r ^ 2 + a ^ 2) / Real.exp (2 * kp M a * tort M a r)) (𝓝[>] rp M a) (𝓝 c)) ∧
    (∀ k : ℝ, 0 < k → Tendsto (fun ε : ℝ => modeFT ((om - m * omp M a) / kp M a) ε (-k) /
      modeFT ((om - m * omp M a) / kp M a) ε k) (𝓝[>] 0) (𝓝 (-(Real.exp (-(Real.pi * ((om - m * omp M a) / kp M a))) : ℂ)))) ∧
    ∃ A B : ℝ,
      Tendsto (fun δ => posPart (toU (kp M a) (packet φ (om - m * omp M a) δ)) /
        (kgForm (packet φ (om - m * omp M a) δ) (packet φ (om - m * omp M a) δ)).re) (𝓝[>] 0) (𝓝 A) ∧
      Tendsto (fun δ => occupation (toU (kp M a) (packet φ (om - m * omp M a) δ))) (𝓝[>] 0) (𝓝 (B : ℂ)) ∧
      A - B = 1 ∧ A = Real.exp (2 * Real.pi * ((om - m * omp M a) / kp M a)) * B ∧
      B = 1 / (Real.exp ((om - m * omp M a) / (kp M a / (2 * Real.pi))) - 1) := by
  have hk := kp_pos ha h
  refine ⟨horizon_outgoing ha h om m lam, fun t r => outMode_kruskal hk.ne' _ _, lapse_kruskal ha h,
    fun k hk' => modeFT_ratio hk' _, ?_⟩
  obtain ⟨A, B, hA, -, h1, h2, h3⟩ := hawking_limit hk hp hφ hc h0
  have e : 2 * Real.pi * ((om - m * omp M a) / kp M a) = (om - m * omp M a) / (kp M a / (2 * Real.pi)) := by field_simp
  have h4 := hawking_kerr ha h hp hφ hc h0
  rw [← e, ← h3] at h4
  exact ⟨A, B, hA, h4, h1, h2, by rw [h3, e]⟩

/-- The hypotheses on the profile and on the angular functions are met: a smooth bump, the constant function on the sphere
(`lam = 0`) and `cos θ` (`lam = 2`). -/
theorem hypotheses_nonempty :
    (∃ φ : ℝ → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ φ ≠ 0) ∧
    (∀ θ : ℝ, deriv (deriv fun _ : ℝ => (1 : ℂ)) θ + (Real.cos θ / Real.sin θ : ℝ) * deriv (fun _ : ℝ => (1 : ℂ)) θ = -((0 : ℝ) * 1)) ∧
    (∀ θ : ℝ, Real.sin θ ≠ 0 → deriv (deriv fun s : ℝ => ((Real.cos s : ℝ) : ℂ)) θ +
      (Real.cos θ / Real.sin θ : ℝ) * deriv (fun s : ℝ => ((Real.cos s : ℝ) : ℂ)) θ = -((2 : ℝ) * ((Real.cos θ : ℝ) : ℂ))) := by
  refine ⟨?_, fun θ => by simp, fun θ hθ => ?_⟩
  · let f : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
    refine ⟨fun x => ((f x : ℝ) : ℂ), Complex.ofRealCLM.contDiff.comp f.contDiff,
      f.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp), fun h => ?_⟩
    have := congrFun h 0
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at this
    rw [f.one_of_mem_closedBall (by simp [f])] at this
    exact one_ne_zero this
  · have d1 : deriv (fun s : ℝ => ((Real.cos s : ℝ) : ℂ)) = fun s => ((-Real.sin s : ℝ) : ℂ) :=
      funext fun s => (Real.hasDerivAt_cos s).ofReal_comp.deriv
    have d2 : deriv (fun s : ℝ => ((-Real.sin s : ℝ) : ℂ)) θ = ((-Real.cos θ : ℝ) : ℂ) :=
      (Real.hasDerivAt_sin θ).fun_neg.ofReal_comp.deriv
    rw [d1, d2, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
    congr 1; field_simp; ring

end RH.GravityLaw.Bogoliubov
