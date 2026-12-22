import Vendor.Whole.Dec22.YangMillsTheta.LatticeZeta

/-!
# The Hecke-matched gauge theory at `q → 1` is the continuum torus

`RH.ClassGaugeBridge.couplingStar q` is the one coupling at which the fundamental Wilson weight is `2√q/(q + 1)`, the
Ramanujan bound over the trivial eigenvalue of a Hecke operator of degree `q + 1`. `matchedCoupling q` is the same coupling in the
lattice's normalisation.

* `matched_weight`, `hecke_ratio_le_weight`: a Hecke eigenvalue `λ` within Ramanujan's bound has `|λ|/(q + 1)` at most the
  fundamental Wilson weight at that coupling, with equality at the edge `|λ| = 2√q`.
* `tendsto_matchedCoupling_mul_sq`: `matchedCoupling q · (½ log q)² → 3` as `q → 1⁺`.
* `tendsto_hecke_torus`: when `q → 1⁺` and the number of plaquettes `A` has `A (½ log q)²/6 → t > 0`, the lattice torus at the
  matched coupling converges to `ymTorus t`.
* `tendsto_prime_torus`: for every real `p > 1`, so every prime, the `(N + 1) × (N + 1)` torus matched to the degree
  `p^{1/(N + 1)}` converges to the continuum torus of area `(log p)²/24`.
* `hecke_gauge_zeta`: the Hecke-matched tori have a limit `Z(t)` as `q → 1⁺` at every area, and its area transform is
  `Γ(s) ζ(2s)`, vanishing in `0 < Re s < 1/2` only on `Re s = 1/4`.

On the proof path: it joins the Hecke side of the class–gauge bridge to the door
`RH.YangMillsTheta.riemannHypothesis_iff_ymTorus` through one limit.
-/

set_option autoImplicit false

noncomputable section

namespace RH.YangMillsTheta

open Real Filter Topology RH.BoostRotation RH.ClassGaugeBridge RH.WilsonBessel RH.WilsonTorus

/-- The lattice coupling matched to degree `q`: twice the record's `β*(q)`. -/
def matchedCoupling (q : ℝ) : ℝ := 2 * couplingStar q

theorem matchedCoupling_pos {q : ℝ} (hq : 1 < q) : 0 < matchedCoupling q := by
  have := couplingStar_pos hq
  unfold matchedCoupling
  linarith

/-- At the matched coupling the fundamental Wilson weight is Ramanujan's bound over the trivial eigenvalue. -/
theorem matched_weight {q : ℝ} (hq : 1 < q) : weight 1 (matchedCoupling q) = 2 * √q / (q + 1) := by
  unfold weight matchedCoupling
  rw [show 2 * couplingStar q / 2 = couplingStar q by ring]
  exact (r1_couplingStar hq).2

/-- **Ramanujan's bound is the fundamental Wilson weight**: a Hecke eigenvalue `|λ| ≤ 2√q` of degree `q + 1` decays per step at
least as fast as the fundamental representation per plaquette at the matched coupling. -/
theorem hecke_ratio_le_weight {q lam : ℝ} (hq : 1 < q) (h : |lam| ≤ 2 * √q) :
    |lam| / (q + 1) ≤ weight 1 (matchedCoupling q) := by
  rw [matched_weight hq]
  exact div_le_div_of_nonneg_right h (by linarith)

theorem mR_matched {q : ℝ} (hq : 1 < q) : mR (matchedCoupling q) = 1 / cosh (rapidity q) := by
  rw [← weight_one (matchedCoupling_pos hq), matched_weight hq]
  have h := (r1_couplingStar hq).2
  obtain ⟨-, hc⟩ := couplingStar_spec hq
  rw [← h, hc]

/-! ## The rapidity at `q → 1` -/

theorem tendsto_sinh_div : Tendsto (fun u : ℝ => sinh u / u) (𝓝[≠] 0) (𝓝 1) := by
  have h := (hasDerivAt_sinh 0).tendsto_slope_zero
  simp only [zero_add, sinh_zero, sub_zero, cosh_zero, smul_eq_mul] at h
  exact h.congr fun u => by rw [div_eq_inv_mul]

/-- `(1 − sech u)/u² → 1/2`. -/
theorem tendsto_one_sub_sech : Tendsto (fun u : ℝ => (1 - 1 / cosh u) / u ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
  have h2 : Tendsto (fun u : ℝ => u / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun u : ℝ => u / 2) (𝓝 0) (𝓝 (0 / 2)) := (continuous_id.div_const 2).tendsto 0
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact div_ne_zero hu two_ne_zero
  have hs := (tendsto_sinh_div.comp h2).pow 2
  have hc : Tendsto (fun u : ℝ => cosh u) (𝓝[≠] 0) (𝓝 1) := by
    have := continuous_cosh.tendsto 0
    rw [cosh_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h := (hs.div hc one_ne_zero).div_const 2
  rw [show ((1 : ℝ) ^ 2 / 1 / 2) = 1 / 2 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u ≠ 0 := hu
  have hcu := (cosh_pos u).ne'
  have e : cosh u = 1 + 2 * sinh (u / 2) ^ 2 := by
    have h1 := cosh_two_mul (u / 2)
    have h2 := cosh_sq (u / 2)
    rw [show 2 * (u / 2) = u by ring] at h1
    linarith
  simp only [Function.comp, Pi.div_apply]
  field_simp
  rw [e]
  ring

theorem rapidity_pos' {q : ℝ} (hq : 1 < q) : 0 < rapidity q := by
  unfold rapidity
  have := log_pos hq
  linarith

section Limit

variable {ι : Type*} {l : Filter ι} {q : ι → ℝ}

theorem tendsto_rapidity (hq : Tendsto q l (𝓝[>] 1)) : Tendsto (fun i => rapidity (q i)) l (𝓝[≠] 0) := by
  have h1 : Tendsto q l (𝓝 1) := hq.mono_right nhdsWithin_le_nhds
  have hgt : ∀ᶠ i in l, 1 < q i := hq.eventually self_mem_nhdsWithin
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hgt.mono fun i hi => (rapidity_pos' hi).ne'⟩
  have h := ((continuousAt_log one_ne_zero).tendsto.comp h1).const_mul (1 / 2 : ℝ)
  rw [log_one, mul_zero] at h
  refine h.congr fun i => ?_
  simp only [Function.comp]
  unfold rapidity
  ring

/-- **The matched coupling goes to weak coupling as the degree goes to 1.** -/
theorem tendsto_matchedCoupling (hq : Tendsto q l (𝓝[>] 1)) : Tendsto (fun i => matchedCoupling (q i)) l atTop := by
  have hr := tendsto_rapidity hq
  have hgt : ∀ᶠ i in l, 1 < q i := hq.eventually self_mem_nhdsWithin
  have hs := tendsto_one_sub_sech.comp hr
  have hr0 : Tendsto (fun i => rapidity (q i) ^ 2) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hgt.mono fun i hi => pow_pos (rapidity_pos' hi) 2⟩
    have := (hr.mono_right nhdsWithin_le_nhds).pow 2
    simpa using this
  have h1 : Tendsto (fun i => 1 - 1 / cosh (rapidity (q i))) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hgt.mono fun i hi => ?_⟩
    · have h := hs.mul (hr0.mono_right nhdsWithin_le_nhds)
      rw [mul_zero] at h
      refine h.congr' (hgt.mono fun i hi => ?_)
      simp only [Function.comp]
      have := (rapidity_pos' hi).ne'
      field_simp
    · have := one_lt_cosh.2 (rapidity_pos' hi).ne'
      have h2 : 1 / cosh (rapidity (q i)) < 1 := by rw [div_lt_one (by linarith)]; exact this
      show 0 < 1 - 1 / cosh (rapidity (q i))
      linarith
  have hinv := tendsto_inv_nhdsGT_zero.comp h1
  have hsech : Tendsto (fun i => 1 / cosh (rapidity (q i))) l (𝓝 1) := by
    have := (h1.mono_right nhdsWithin_le_nhds).const_sub 1
    simpa using this
  refine tendsto_atTop_mono' l ?_ hinv
  filter_upwards [hgt, hsech.eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num)] with i hi hm
  have hx := matchedCoupling_pos hi
  have h := le_gap hx
  rw [mR_matched hi] at h
  set m := 1 / cosh (rapidity (q i)) with hmdef
  have hm1 : 0 < 1 - m := by
    have := one_lt_cosh.2 (rapidity_pos' hi).ne'
    have h2 : m < 1 := by rw [hmdef, div_lt_one (by linarith)]; exact this
    linarith
  simp only [Function.comp]
  rw [inv_le_iff_one_le_mul₀ hm1]
  refine le_trans ?_ h
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- **The rate of the matched coupling**: `matchedCoupling q · (½ log q)² → 3` as `q → 1⁺`. -/
theorem tendsto_matchedCoupling_mul_sq (hq : Tendsto q l (𝓝[>] 1)) :
    Tendsto (fun i => matchedCoupling (q i) * rapidity (q i) ^ 2) l (𝓝 3) := by
  have hgt : ∀ᶠ i in l, 1 < q i := hq.eventually self_mem_nhdsWithin
  have h1 := tendsto_gap.comp (tendsto_matchedCoupling hq)
  have h2 := tendsto_one_sub_sech.comp (tendsto_rapidity hq)
  have h := h1.div h2 (by norm_num)
  rw [show (3 / 2 / (1 / 2) : ℝ) = 3 by norm_num] at h
  refine h.congr' (hgt.mono fun i hi => ?_)
  simp only [Function.comp, Pi.div_apply]
  rw [mR_matched hi]
  have hr := (rapidity_pos' hi).ne'
  have hc := one_lt_cosh.2 hr
  have hne : 1 - 1 / cosh (rapidity (q i)) ≠ 0 := by
    have h2 : 1 / cosh (rapidity (q i)) < 1 := by rw [div_lt_one (by linarith)]; exact hc
    linarith
  generalize 1 - 1 / cosh (rapidity (q i)) = u at hne ⊢
  field_simp

/-- **The Hecke-matched gauge theory at `q → 1` is the continuum torus.** The lattice torus with `A = (m + 1)(n + 1)`
plaquettes, at the coupling whose fundamental weight is `2√q/(q + 1)`, converges to `ymTorus t` when `q → 1⁺` and
`A (½ log q)²/6 → t`. -/
theorem tendsto_hecke_torus {m n : ι → ℕ} {t : ℝ} (ht : 0 < t) (hq : Tendsto q l (𝓝[>] 1))
    (hA : Tendsto (fun i => (((m i + 1) * (n i + 1) : ℕ) : ℝ) * rapidity (q i) ^ 2 / 6) l (𝓝 t)) :
    Tendsto (fun i => YMCentre.Toy2D.torusZ (m i) (n i) (matchedCoupling (q i)) 0 /
      YMCentre.Toy2D.Zβ (matchedCoupling (q i)) ^ ((m i + 1) * (n i + 1))) l (𝓝 (ymTorus t)) := by
  have hgt : ∀ᶠ i in l, 1 < q i := hq.eventually self_mem_nhdsWithin
  refine tendsto_torus ht (tendsto_matchedCoupling hq) ?_
  have h := (hA.mul_const 3).div (tendsto_matchedCoupling_mul_sq hq) (by norm_num)
  rw [show t * 3 / 3 = t by ring] at h
  refine h.congr' (hgt.mono fun i hi => ?_)
  have h1 := (matchedCoupling_pos hi).ne'
  have h2 := (rapidity_pos' hi).ne'
  simp only [Pi.div_apply]
  field_simp
  ring

end Limit

/-! ## Every prime, and the chain to `ζ` -/

/-- The normalised `(N + 1) × (N + 1)` lattice torus at the coupling matched to degree `q`. -/
def heckeSquare (q : ℝ) (N : ℕ) : ℝ :=
  YMCentre.Toy2D.torusZ N N (matchedCoupling q) 0 / YMCentre.Toy2D.Zβ (matchedCoupling q) ^ ((N + 1) * (N + 1))

/-- **Every prime has a continuum torus, of area `(log p)²/24`.** The `(N + 1) × (N + 1)` torus matched to the degree
`p^{1/(N + 1)}`, so that `N + 1` links in a row carry the degree `p`, converges to `ymTorus ((log p)²/24)`. -/
theorem tendsto_prime_torus {p : ℝ} (hp : 1 < p) :
    Tendsto (fun N : ℕ => heckeSquare (p ^ (1 / ((N : ℝ) + 1))) N) atTop (𝓝 (ymTorus (log p ^ 2 / 24))) := by
  have hlog := log_pos hp
  have hp0 : 0 < p := by linarith
  have h1 : Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hq : Tendsto (fun N : ℕ => p ^ (1 / ((N : ℝ) + 1))) atTop (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => one_lt_rpow hp (by positivity)⟩
    have h := (continuousAt_const_rpow hp0.ne').tendsto.comp h1
    rw [rpow_zero] at h
    exact h
  refine tendsto_hecke_torus (m := fun N => N) (n := fun N => N) (by positivity) hq ?_
  refine tendsto_const_nhds.congr fun N => ?_
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  unfold rapidity
  rw [log_rpow hp0]
  push_cast
  field_simp
  ring

/-- The side of the square lattice of area `t` at degree `q`. -/
def heckeSide (t q : ℝ) : ℕ := ⌊√(6 * t) * (rapidity q)⁻¹⌋₊

/-- As `q → 1⁺` the Hecke-matched square lattices of area `t` converge to the continuum torus. -/
theorem tendsto_heckeSquare {t : ℝ} (ht : 0 < t) :
    Tendsto (fun q => heckeSquare q (heckeSide t q)) (𝓝[>] 1) (𝓝 (ymTorus t)) := by
  have hr := tendsto_rapidity (tendsto_id (x := 𝓝[>] (1 : ℝ)))
  have hgt : ∀ᶠ q : ℝ in 𝓝[>] 1, 1 < q := self_mem_nhdsWithin
  have hr0 : Tendsto (fun q : ℝ => rapidity q) (𝓝[>] 1) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hr.mono_right nhdsWithin_le_nhds, hgt.mono fun q hq => rapidity_pos' hq⟩
  have hx := tendsto_inv_nhdsGT_zero.comp hr0
  have hf := (tendsto_nat_floor_mul_div_atTop (sqrt_nonneg (6 * t))).comp hx
  have hs : Tendsto (fun q : ℝ => ((heckeSide t q : ℝ) + 1) * rapidity q) (𝓝[>] 1) (𝓝 √(6 * t)) := by
    have h := hf.add (hr0.mono_right nhdsWithin_le_nhds)
    rw [add_zero] at h
    refine h.congr fun q => ?_
    simp only [Function.comp, div_inv_eq_mul]
    unfold heckeSide
    ring
  refine tendsto_hecke_torus (m := fun q => heckeSide t q) (n := fun q => heckeSide t q) ht tendsto_id ?_
  have h := (hs.pow 2).div_const 6
  rw [sq_sqrt (by positivity), show 6 * t / 6 = t by ring] at h
  refine h.congr fun q => ?_
  push_cast
  ring

/-- **From Hecke's degree to `ζ`, through the gauge theory.** Match SU(2) lattice Yang–Mills on the torus to a Hecke operator of
degree `q + 1` by `W_1 = 2√q/(q + 1)`. As `q → 1⁺` the partition function at area `t` has a limit `Z(t)`; the area transform of
`e^{−t} Z(t)` is `Γ(s) ζ(2s)` for `Re s > 1/2`, and with `√(π/t)/2` subtracted for `0 < Re s < 1/2`, where it vanishes only on
`Re s = 1/4`; and at every `p > 1`, `Z((log p)²/24)` is the limit of the lattices matched to `p^{1/(N + 1)}`. -/
theorem hecke_gauge_zeta : ∃ Z : ℝ → ℝ,
    (∀ q : ℝ, 1 < q → weight 1 (matchedCoupling q) = 2 * √q / (q + 1)) ∧
    (∀ t : ℝ, 0 < t → Tendsto (fun q => heckeSquare q (heckeSide t q)) (𝓝[>] 1) (𝓝 (Z t))) ∧
    (∀ p : ℝ, 1 < p →
      Tendsto (fun N : ℕ => heckeSquare (p ^ (1 / ((N : ℝ) + 1))) N) atTop (𝓝 (Z (log p ^ 2 / 24)))) ∧
    (∀ s : ℂ, 1 / 2 < s.re →
      mellin (fun t => ((rexp (-t) * Z t : ℝ) : ℂ)) s = Complex.Gamma s * riemannZeta (2 * s)) ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 / 2 →
      mellin (fun t => ((rexp (-t) * Z t - √(π / t) / 2 : ℝ) : ℂ)) s = Complex.Gamma s * riemannZeta (2 * s)) ∧
    ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 →
      mellin (fun t => ((rexp (-t) * Z t - √(π / t) / 2 : ℝ) : ℂ)) s = 0 → s.re = 1 / 4 :=
  ⟨ymTorus, fun _ hq => matched_weight hq, fun _ ht => tendsto_heckeSquare ht, fun _ hp => tendsto_prime_torus hp,
    fun _ hs => mellin_ymTorus hs, fun _ h0 h1 => mellin_ymRenorm h0 h1, fun _ h0 h1 hz => ymTorus_zeros_on_line h0 h1 hz⟩

end RH.YangMillsTheta
