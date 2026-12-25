import Vendor.Whole.Dec25.RootIILimit.ThermoHorizon
import Vendor.Whole.Dec24.GravityLaw.Horizon
import Vendor.Whole.Nov08.FlipTemperature

/-!
# The first law of the rotating hole as the balance of its Gowdy metric

**Used by name.** `Horizon.first_law`, `first_law_mass`, `smarr`, `D_spin`, `disc_quartic`, `spin`, `subExtremal`
(`Vendor/Whole/Dec24/GravityLaw/Horizon/AreaLaw.lean`); `kp`, `km`, `omp`, `omm`, `rp`, `rm`, `D` (`Vendor/Whole/Nov07/KerrComplexTime.lean`);
`area`, `innerArea`, `angMom` (`Vendor/Whole/Dec14/FabricEntropy/FabricEntropy.lean`); `FlipTemperature.temp`
(`Vendor/Whole/Nov08/FlipTemperature.lean`); the limits and charges of `ThermoHorizon.lean`.

**New here.**
* `GowdyReading`: six numbers read off the fields `P`, `Q`, `λ` at a horizon and nothing else: the surface gravity (the limit of
  `e^((λ+τ−2P)/4)`), the angular velocity (minus the limit of `Q`), the energy `∫ λ_τ dZ`, the area `2π ∫ √(g_ZZ g_σσ) dZ`, the angular momentum
  (`⅛ ∫ e^(2P) Q_τ dZ`) and the mass (`¼ ∫ (1 + P_τ − e^(2P) Q Q_τ) dZ`).
* **`outer_reading_iff`**: at the outer horizon they are `κ₊`, `Ω₊`, `2√(M² − a²)`, `A₊`, `J`, `M` and no other numbers.
  **`inner_reading`**: at the inner horizon `κ₋`, `Ω₋`, `2√(M² − a²)`, `A₋`, `−J`, `−M`.
* **`hole_gowdy_first_law`**: the variation over `(M, J)` of the numbers read off the metric:
  `dM = (κ/8π) dA + Ω dJ`, with the heat term `(κ/8π) dA = (E/4) dA/A`; `E = κA/2π = 4TS`; `M = E/2 + 2ΩJ`; `dE = 4(T dS + S dT)`.
* **`energy_is_not_the_mass`**: for `J ≠ 0` the variation of `E` is no multiple of the variation of the mass. The energy `∫ λ_τ` is
  `4TS`, so the first law is not the statement "`dE` = heat + work": the mass is another charge of the metric.
* `first_law_inner`: `dA₋ = −(8π/κ₋)(dM − Ω₋ dJ)`.
* `smarr_density`: Smarr's formula is, point by point on the horizon, "mass density = 2 × energy density + Ω × spin density", for every
  Gowdy metric of velocity `1`.
* `energy_unbounded`: the energy density is not bounded on the wedge.

**Triviality check.** `hole_gowdy_first_law` uses `Horizon.first_law` for the derivative of the area; the new content is that every number in it
is a limit or an integral of the Gowdy fields (`GowdyReading`), with `IsHorizonCharge.unique` making them well defined. The lines
`E = κA/2π` and `(κ/8π) dA = (E/4) dA/A` are algebra once the readings are known. `hole_gowdy_first_law` varies within the Kerr family only.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Real Filter Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior
open RH.GravityLaw.Horizon (spin subExtremal subExtremal_isOpen first_law first_law_mass smarr D_spin disc_quartic
  spin_sq_lt)
open RH.KerrComplexTime (rp rm kp km omp omm)
open RH.FabricEntropy (area innerArea angMom)
open RH.FlipTemperature (temp)
open scoped Topology

variable {m a k Z₀ : ℝ} {q : Coord 2}

/-! ## 1. The numbers read off a Gowdy metric at a horizon -/

/-- **The reading**: the surface gravity `κ`, the angular velocity `Ω`, the energy `E`, the area `A`, the angular momentum `J` and the
mass `μ` of a Gowdy metric whose horizon is `|Z| < k`, `τ = ∞`. -/
structure GowdyReading (P Q lam : Coord 2 → ℝ) (k κ Ω E A J μ : ℝ) : Prop where
  kappa : ∀ Z, |Z| < k → Tendsto (fun t => gowdyKappa P lam (pt t Z)) atTop (𝓝 κ)
  omega : ∀ Z, |Z| < k → Tendsto (fun t => Q (pt t Z)) atTop (𝓝 (-Ω))
  energy : IsHorizonCharge k (coordPartial 0 lam) E
  area : IsHorizonCharge k (fun q => 1 / gowdyKappa P lam q) (A / (2 * π))
  spin : IsHorizonCharge k (spinDensity P Q) (8 * J)
  mass : IsHorizonCharge k (massDensity P Q) (4 * μ)

/-- A Gowdy metric has at most one reading. -/
theorem GowdyReading.unique {P Q lam : Coord 2 → ℝ} {κ Ω E A J μ κ' Ω' E' A' J' μ' : ℝ} (hk : 0 < k)
    (h : GowdyReading P Q lam k κ Ω E A J μ) (h' : GowdyReading P Q lam k κ' Ω' E' A' J' μ') :
    κ = κ' ∧ Ω = Ω' ∧ E = E' ∧ A = A' ∧ J = J' ∧ μ = μ' := by
  have h0 : |(0 : ℝ)| < k := by rwa [abs_zero]
  have e1 := tendsto_nhds_unique (h.kappa 0 h0) (h'.kappa 0 h0)
  have e2 := tendsto_nhds_unique (h.omega 0 h0) (h'.omega 0 h0)
  have e3 := h.area.unique hk h'.area
  have e4 := h.spin.unique hk h'.spin
  have e5 := h.mass.unique hk h'.mass
  have hp : (2 * π) ≠ 0 := by positivity
  exact ⟨e1, by linarith, h.energy.unique hk h'.energy, by rwa [div_left_inj' hp] at e3, by linarith, by linarith⟩

/-- **`Q` at a horizon** is minus `a/((m + k)² + a²)`. -/
theorem HoleEnd.Q_tendsto (h : HoleEnd m a k) (hZ : |Z₀| < k) :
    Tendsto (fun p : ℝ × ℝ => kerrQ m a k (pt p.1 p.2)) (atTop ×ˢ 𝓝 Z₀) (𝓝 (-(a / ((m + k) ^ 2 + a ^ 2)))) := by
  obtain ⟨hw, -, hc⟩ := end_lim h.hk hZ
  have hr := end_lim_r m h.hk hZ
  have hR : (m + k) ^ 2 + a ^ 2 ≠ 0 := by have := h.hr; positivity
  have hB : Tendsto (fun p : ℝ × ℝ => bigB m a (rK m k (pt p.1 p.2)) (cK k (pt p.1 p.2))) (atTop ×ˢ 𝓝 Z₀)
      (𝓝 (bigB m a (m + k) (Z₀ / k))) := by
    unfold bigB
    exact (((hr.pow 2).add_const (a ^ 2)).mul ((hr.pow 2).add ((hc.pow 2).const_mul (a ^ 2)))).add
      ((hr.const_mul (2 * m * a ^ 2)).mul ((hc.pow 2).const_sub 1))
  rw [h.bigB_end] at hB
  have t := ((hr.const_mul (2 * m * a)).neg).div hB (pow_ne_zero 2 hR)
  have e : -(2 * m * a * (m + k)) / ((m + k) ^ 2 + a ^ 2) ^ 2 = -(a / ((m + k) ^ 2 + a ^ 2)) := by
    have : 2 * m * (m + k) = (m + k) ^ 2 + a ^ 2 := by linear_combination -h.hkm
    rw [show 2 * m * a * (m + k) = a * (2 * m * (m + k)) by ring, this]
    field_simp
  rw [e] at t
  exact t.congr' (hw.mono fun p hp => (h.kerrQ_bigB hp).symm)

theorem tendsto_path (Z : ℝ) : Tendsto (fun t : ℝ => (t, Z)) atTop (atTop ×ˢ 𝓝 Z) := tendsto_id.prodMk tendsto_const_nhds

theorem along_path {f : Coord 2 → ℝ} {Z v : ℝ} (h : Tendsto (fun p : ℝ × ℝ => f (pt p.1 p.2)) (atTop ×ˢ 𝓝 Z) (𝓝 v)) :
    Tendsto (fun t => f (pt t Z)) atTop (𝓝 v) := h.comp (tendsto_path Z)

/-- **The reading at either end of the hole.** -/
theorem HoleEnd.reading (h : HoleEnd m a k) :
    GowdyReading (kerrP m a k) (kerrQ m a k) (kerrLam m a k) k (endKappa m a k) (a / ((m + k) ^ 2 + a ^ 2)) (2 * k)
      (4 * π * ((m + k) ^ 2 + a ^ 2)) (m * a) m where
  kappa Z hZ := along_path (f := gowdyKappa (kerrP m a k) (kerrLam m a k)) (h.kappa_tendsto hZ)
  omega Z hZ := along_path (f := kerrQ m a k) (h.Q_tendsto hZ)
  energy := h.energy_charge
  area := by
    have hR : (m + k) ^ 2 + a ^ 2 ≠ 0 := by have := h.hr; positivity
    have := h.hk.ne'
    have e : 2 * k * (1 / endKappa m a k) = 4 * π * ((m + k) ^ 2 + a ^ 2) / (2 * π) := by
      unfold endKappa; field_simp; ring
    rw [← e]
    exact h.area_charge
  spin := h.spin_charge.2
  mass := h.mass_charge.2

/-- The numbers of the outer end are the tree's. -/
theorem outer_numbers {M : ℝ} (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    RH.KerrComplexTime.D M a = k ∧ endKappa M a k = kp M a ∧ a / ((M + k) ^ 2 + a ^ 2) = omp M a ∧
      4 * π * ((M + k) ^ 2 + a ^ 2) = area M a := by
  have hD : RH.KerrComplexTime.D M a = k := by unfold RH.KerrComplexTime.D; rw [← hkM, Real.sqrt_sq hk.le]
  refine ⟨hD, ?_, ?_, ?_⟩
  · unfold endKappa kp rp rm; rw [hD, show M + k - (M - k) = 2 * k by ring, mul_div_mul_left _ _ two_ne_zero]
  · unfold omp rp; rw [hD]
  · unfold area rp; rw [hD]

/-- The numbers of the inner end are the tree's. -/
theorem inner_numbers {M : ℝ} (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    endKappa (-M) a k = km M a ∧ a / ((-M + k) ^ 2 + a ^ 2) = omm M a ∧ 4 * π * ((-M + k) ^ 2 + a ^ 2) = innerArea M a := by
  have hD : RH.KerrComplexTime.D M a = k := by unfold RH.KerrComplexTime.D; rw [← hkM, Real.sqrt_sq hk.le]
  have e : (-M + k) ^ 2 = (M - k) ^ 2 := by ring
  rw [e]
  refine ⟨?_, ?_, ?_⟩
  · unfold endKappa km rp rm; rw [e, hD, show M + k - (M - k) = 2 * k by ring, mul_div_mul_left _ _ two_ne_zero]
  · unfold omm rm; rw [hD]
  · unfold innerArea rm; rw [hD]

/-- **The reading at the outer horizon**: the six numbers read off the Gowdy metric of the hole of mass `M` and spin `a` are its surface
gravity, its angular velocity, `2√(M² − a²)`, its area, its angular momentum and its mass, and no others. -/
theorem outer_reading_iff {M : ℝ} (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) {κ Ω E A J μ : ℝ} :
    GowdyReading (kerrP M a k) (kerrQ M a k) (kerrLam M a k) k κ Ω E A J μ ↔
      κ = kp M a ∧ Ω = omp M a ∧ E = 2 * k ∧ A = area M a ∧ J = angMom M a ∧ μ = M := by
  obtain ⟨-, e1, e2, e3⟩ := outer_numbers hk hkM
  have h := (HoleEnd.outer hM hk hkM).reading
  rw [e1, e2, e3] at h
  constructor
  · exact fun h' => h'.unique hk h
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact h

open RH.GravityLaw.KerrMirror in
/-- **The reading at the inner horizon**: `κ₋`, `Ω₋`, the same energy `2√(M² − a²)`, `A₋`, and the charges `−J`, `−M`. -/
theorem inner_reading {M : ℝ} (hM : 0 < M) (ha : a ≠ 0) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) :
    GowdyReading (kerrPin M a k) (kerrQin M a k) (kerrLamIn M a k) k (km M a) (omm M a) (2 * k) (innerArea M a)
      (-angMom M a) (-M) := by
  obtain ⟨e1, e2, e3⟩ := inner_numbers hk hkM
  have h := (HoleEnd.inner hM ha hk hkM).reading
  rw [e1, e2, e3, neg_mul] at h
  rw [kerrPin_eq, kerrQin_eq, kerrLamIn_eq]
  exact h

/-! ## 2. The first law -/

/-- `√(M² − a²)` of the hole `(M, J)`. -/
def holeK (x : ℝ × ℝ) : ℝ := RH.KerrComplexTime.D x.1 (spin x)

theorem holeK_facts {x : ℝ × ℝ} (hx : x ∈ subExtremal) : 0 < holeK x ∧ holeK x ^ 2 = x.1 ^ 2 - spin x ^ 2 := by
  have h := spin_sq_lt hx
  unfold holeK RH.KerrComplexTime.D
  exact ⟨Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩

theorem holeK_eq {x : ℝ × ℝ} (hx : x ∈ subExtremal) : holeK x = √(x.1 ^ 4 - x.2 ^ 2) / x.1 := D_spin hx

/-- The derivative of `2√(M² − a²)` in `(M, J)`, `w = √(M⁴ − J²)`. -/
theorem energy_deriv {x : ℝ × ℝ} (hx : x ∈ subExtremal) :
    HasFDerivAt (fun y => 2 * holeK y)
      ((2 * (x.1 ^ 4 + x.2 ^ 2) / (x.1 ^ 2 * √(x.1 ^ 4 - x.2 ^ 2))) • ContinuousLinearMap.fst ℝ ℝ ℝ
        - (2 * x.2 / (x.1 * √(x.1 ^ 4 - x.2 ^ 2))) • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have hM : 0 < x.1 := hx.1
  have hd := disc_quartic hx
  have hw := Real.sqrt_pos.2 hd
  have hw2 := Real.sq_sqrt hd.le
  have hf : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  have hs : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  have h1 := (((hf.pow 4).sub (hs.pow 2)).sqrt hd.ne')
  have h2 := (h1.mul ((hasDerivAt_inv hM.ne').comp_hasFDerivAt x hf)).const_mul 2
  refine (h2.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [subExtremal_isOpen.mem_nhds hx] with y hy
    show 2 * holeK y = 2 * (√(y.1 ^ 4 - y.2 ^ 2) * y.1⁻¹)
    rw [holeK_eq hy, div_eq_mul_inv]
  · have e : x.2 ^ 2 = x.1 ^ 4 - √(x.1 ^ 4 - x.2 ^ 2) ^ 2 := by rw [hw2]; ring
    generalize √(x.1 ^ 4 - x.2 ^ 2) = w at *
    ext
    · simp
      field_simp
      rw [e]
      ring
    · simp
      field_simp

/-- **The first law read off the Gowdy metric.** Let `κ`, `Ω`, `E`, `A`, `J`, `μ` be functions of the parameters `(M, J)` of the hole which at
every sub-extremal hole are the reading of its Gowdy metric. Then at every such hole and in every direction `v`, with `T = κ/2π`, `S = A/4`:
* `dμ = (κ/8π) dA + Ω dJ`: the mass charge splits into heat and work;
* the heat is the energy of the metric times the relative change of the area, `(κ/8π) dA = (E/4) dA/A`;
* `E = 4 T S`, and `μ = E/2 + 2 Ω J`;
* `dE = 4 (T dS + S dT)`. -/
theorem hole_gowdy_first_law {κ Ω E A J μ : ℝ × ℝ → ℝ}
    (hR : ∀ y ∈ subExtremal, GowdyReading (kerrP y.1 (spin y) (holeK y)) (kerrQ y.1 (spin y) (holeK y))
      (kerrLam y.1 (spin y) (holeK y)) (holeK y) (κ y) (Ω y) (E y) (A y) (J y) (μ y))
    {x : ℝ × ℝ} (hx : x ∈ subExtremal) (v : ℝ × ℝ) :
    fderiv ℝ μ x v = κ x / (8 * π) * fderiv ℝ A x v + Ω x * fderiv ℝ J x v ∧
      κ x / (8 * π) * fderiv ℝ A x v = E x / 4 * (fderiv ℝ A x v / A x) ∧
      E x = 4 * (temp (κ x) * (A x / 4)) ∧ μ x = E x / 2 + 2 * Ω x * J x ∧
      fderiv ℝ E x v = 4 * (temp (κ x) * (fderiv ℝ A x v / 4) + A x / 4 * fderiv ℝ (fun y => temp (κ y)) x v) := by
  have key : ∀ y ∈ subExtremal, κ y = kp y.1 (spin y) ∧ Ω y = omp y.1 (spin y) ∧ E y = 2 * holeK y ∧ A y = area y.1 (spin y) ∧
      J y = y.2 ∧ μ y = y.1 := fun y hy => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      (outer_reading_iff hy.1 (holeK_facts hy).1 (holeK_facts hy).2).1 (hR y hy)
    exact ⟨h1, h2, h3, h4, by rw [h5, RH.GravityLaw.Horizon.angMom_spin (ne_of_gt hy.1)], h6⟩
  have nb := subExtremal_isOpen.mem_nhds hx
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key x hx
  have dA : HasFDerivAt A (fderiv ℝ (fun y : ℝ × ℝ => area y.1 (spin y)) x) x := by
    have := (first_law hx).congr_of_eventuallyEq (f₁ := A) (by filter_upwards [nb] with y hy using (key y hy).2.2.2.1)
    rwa [← (first_law hx).fderiv] at this
  have dJ : fderiv ℝ J x v = v.2 := by
    have : J =ᶠ[𝓝 x] fun y => y.2 := by filter_upwards [nb] with y hy using (key y hy).2.2.2.2.1
    rw [this.fderiv_eq, (hasFDerivAt_snd (𝕜 := ℝ) (p := x)).fderiv]; rfl
  have dμ : fderiv ℝ μ x v = v.1 := by
    have : μ =ᶠ[𝓝 x] fun y => y.1 := by filter_upwards [nb] with y hy using (key y hy).2.2.2.2.2
    rw [this.fderiv_eq, (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).fderiv]; rfl
  have dE : DifferentiableAt ℝ E x :=
    ((energy_deriv hx).congr_of_eventuallyEq (f₁ := E)
      (by filter_upwards [nb] with y hy using (key y hy).2.2.1)).differentiableAt
  -- `E = κ A/2π` at every hole
  have ETS : ∀ y ∈ subExtremal, 0 < A y ∧ E y = 4 * (temp (κ y) * (A y / 4)) := fun y hy => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := key y hy
    obtain ⟨hk, hkM⟩ := holeK_facts hy
    obtain ⟨-, e1, -, e3⟩ := outer_numbers hk hkM
    have hR : 0 < (y.1 + holeK y) ^ 2 + spin y ^ 2 := by have : 0 < y.1 := hy.1; positivity
    rw [h1, h3, h4, ← e1, ← e3]
    refine ⟨by positivity, ?_⟩
    unfold temp endKappa
    field_simp
    try ring
  obtain ⟨hA, hE⟩ := ETS x hx
  have hpi := pi_pos.ne'
  have dT : DifferentiableAt ℝ (fun y => temp (κ y)) x := by
    have e : (fun y => temp (κ y)) =ᶠ[𝓝 x] fun y => E y * (A y)⁻¹ := by
      filter_upwards [nb] with y hy
      obtain ⟨h1, h2⟩ := ETS y hy
      rw [h2]; field_simp
    exact (dE.fun_mul (dA.differentiableAt.fun_inv hA.ne')).congr_of_eventuallyEq e
  refine ⟨?_, ?_, hE, ?_, ?_⟩
  · rw [dμ, dJ, dA.fderiv, k1, k2]
    exact first_law_mass hx v
  · rw [hE]; unfold temp; field_simp; ring
  · have hs := smarr hx
    rw [hE, k1, k2, k4, k5, k6]
    unfold temp
    linear_combination hs
  · have e : E =ᶠ[𝓝 x] fun y => temp (κ y) * A y := by
      filter_upwards [nb] with y hy
      rw [(ETS y hy).2]; ring
    rw [e.fderiv_eq, (dT.hasFDerivAt.fun_mul dA).fderiv, dA.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring

/-- The hypothesis of `hole_gowdy_first_law` is met. -/
theorem hole_gowdy_first_law_hyp : ∀ y ∈ subExtremal,
    GowdyReading (kerrP y.1 (spin y) (holeK y)) (kerrQ y.1 (spin y) (holeK y)) (kerrLam y.1 (spin y) (holeK y)) (holeK y)
      (kp y.1 (spin y)) (omp y.1 (spin y)) (2 * holeK y) (area y.1 (spin y)) (angMom y.1 (spin y)) y.1 := fun _ hy =>
  (outer_reading_iff hy.1 (holeK_facts hy).1 (holeK_facts hy).2).2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The energy of the Gowdy metric is not the mass**: for `J ≠ 0` no number `c` gives `dE = c dM` in every direction of `(M, J)`; the energy
changes when only `J` does. For `J = 0`, `dE = 2 dM`. -/
theorem energy_is_not_the_mass {x : ℝ × ℝ} (hx : x ∈ subExtremal) :
    (x.2 ≠ 0 → ¬ ∃ c : ℝ, ∀ v : ℝ × ℝ, fderiv ℝ (fun y => 2 * holeK y) x v = c * v.1) ∧
      (x.2 = 0 → ∀ v : ℝ × ℝ, fderiv ℝ (fun y => 2 * holeK y) x v = 2 * v.1) := by
  have hM : 0 < x.1 := hx.1
  have hw := Real.sqrt_pos.2 (disc_quartic hx)
  rw [(energy_deriv hx).fderiv]
  constructor
  · rintro hJ ⟨c, hc⟩
    have h := hc (0, 1)
    simp at h
    rcases h with h | h | h
    · exact hJ h
    · exact hM.ne' h
    · exact hw.ne' h
  · intro hJ v
    have e : √(x.1 ^ 4 - x.2 ^ 2) = x.1 ^ 2 := by
      rw [hJ, show x.1 ^ 4 - 0 ^ 2 = (x.1 ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [e, hJ]
    simp
    left
    field_simp

/-- **The first law of the inner horizon**: `dA₋ = −(8π/κ₋)(dM − Ω₋ dJ)`, for `J ≠ 0`. -/
theorem first_law_inner {x : ℝ × ℝ} (hx : x ∈ subExtremal) (hJ : x.2 ≠ 0) :
    HasFDerivAt (fun y : ℝ × ℝ => innerArea y.1 (spin y))
      (-((8 * π / km x.1 (spin x)) • ContinuousLinearMap.fst ℝ ℝ ℝ
        - (8 * π * omm x.1 (spin x) / km x.1 (spin x)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
  have hM : 0 < x.1 := hx.1
  have hd := disc_quartic hx
  have hw := Real.sqrt_pos.2 hd
  have hw2 := Real.sq_sqrt hd.le
  have hsq : ∀ y ∈ subExtremal, rm y.1 (spin y) ^ 2 + spin y ^ 2 = 2 * (y.1 ^ 2 - √(y.1 ^ 4 - y.2 ^ 2)) := fun y hy => by
    have hM : 0 < y.1 := hy.1
    have hw := Real.sq_sqrt (disc_quartic hy).le
    unfold rm
    rw [D_spin hy, spin]
    generalize √(y.1 ^ 4 - y.2 ^ 2) = w at *
    field_simp
    linear_combination hw
  have hpos : 0 < x.1 ^ 2 - √(x.1 ^ 4 - x.2 ^ 2) := by
    have h1 : √(x.1 ^ 4 - x.2 ^ 2) < x.1 ^ 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      have : 0 < x.2 ^ 2 := by positivity
      nlinarith
    linarith
  have ek : km x.1 (spin x) = √(x.1 ^ 4 - x.2 ^ 2) / (2 * x.1 * (x.1 ^ 2 - √(x.1 ^ 4 - x.2 ^ 2))) := by
    rw [km, hsq x hx, show rp x.1 (spin x) - rm x.1 (spin x) = 2 * RH.KerrComplexTime.D x.1 (spin x) by unfold rp rm; ring, D_spin hx]
    field_simp
  have eo : omm x.1 (spin x) = x.2 / (2 * x.1 * (x.1 ^ 2 - √(x.1 ^ 4 - x.2 ^ 2))) := by
    rw [omm, hsq x hx, spin]
    field_simp
  have hf : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  have hs : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  have h1 := (((hf.pow 4).sub (hs.pow 2)).sqrt hd.ne')
  have h2 := ((hf.pow 2).sub h1).const_mul (8 * π)
  refine (h2.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [subExtremal_isOpen.mem_nhds hx] with y hy
    show innerArea y.1 (spin y) = 8 * π * (y.1 ^ 2 - √(y.1 ^ 4 - y.2 ^ 2))
    rw [innerArea, hsq y hy]; ring
  · rw [ek, eo]
    have hpos' := hpos.ne'
    generalize √(x.1 ^ 4 - x.2 ^ 2) = w at *
    ext <;> (simp; field_simp; try ring)

/-! ## 3. Smarr's formula as an identity of densities -/

/-- **Smarr's formula point by point**: where the velocity is `1`, `Q → −Ω` and the energy density tends to `1`, the mass density less
`Ω` times the spin density tends to twice the energy density. For any fields and any filter. -/
theorem smarr_density {P Q lam : Coord 2 → ℝ} {Ω π₀ : ℝ} {l : Filter (Coord 2)} (h1 : Tendsto (coordPartial 0 P) l (𝓝 1))
    (h2 : Tendsto Q l (𝓝 (-Ω))) (h3 : Tendsto (coordPartial 0 lam) l (𝓝 1)) (h4 : Tendsto (spinDensity P Q) l (𝓝 π₀)) :
    Tendsto (fun r => massDensity P Q r - (2 * coordPartial 0 lam r + Ω * spinDensity P Q r)) l (𝓝 0) := by
  have h := ((h1.const_add 1).sub (h2.mul h4)).sub ((h3.const_mul 2).add (h4.const_mul Ω))
  rw [show (1 + 1 - -Ω * π₀ - (2 * 1 + Ω * π₀) : ℝ) = 0 by ring] at h
  refine h.congr fun r => ?_
  unfold massDensity spinDensity
  ring

/-! ## 4. The energy density is not bounded on the wedge -/

/-- For every `C` there is a point of the outer wedge, on the equator, where `λ_τ > C`. -/
theorem energy_unbounded {M : ℝ} (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) (C : ℝ) :
    ∃ q ∈ wedge k, C < coordPartial 0 (kerrLam M a k) q := by
  have h := HoleEnd.outer hM hk hkM
  set N : ℝ := |C| + 1 with hN
  have hN1 : 1 ≤ N := by rw [hN]; linarith [abs_nonneg C]
  set ε : ℝ := 1 / (2 * N * ((M + k) / M)) with hε
  have hMk : 1 < (M + k) / M := by rw [lt_div_iff₀ hM]; linarith
  have hd : 2 < 2 * N * ((M + k) / M) := by nlinarith
  have h0 : 0 < ε := by rw [hε]; positivity
  have h1 : ε < 1 / 2 := by rw [hε]; exact one_div_lt_one_div_of_lt two_pos hd
  have hcu : cos (arccos ε) = ε := cos_arccos (by linarith) (by linarith)
  obtain ⟨q, hq, hu, ht, hr, hc, -⟩ := chart_covers M hk (u := arccos ε) (θ := π / 2) (arccos_pos.2 (by linarith))
    (arccos_lt_pi_div_two.2 h0) (by have := arccos_lt_pi_div_two.2 h0; linarith)
  refine ⟨q, hq, ?_⟩
  rw [cos_pi_div_two] at hc
  have e := h.energy_equator hq hc
  have hx : xK k q = ε := by unfold xK; rw [hu, hcu]
  obtain ⟨-, -, -, -, hR⟩ := chart_range h.hk hq
  rw [Gowdy.exp_neg_two, hR, hc, hx, rK_xK, hx] at e
  have hpos : 0 < M + k * ε := by positivity
  have e' : coordPartial 0 (kerrLam M a k) q = 1 + 4 * M * (1 - ε ^ 2) / ((M + k * ε) * ε ^ 2) := by
    rw [eq_add_of_sub_eq' e]
    congr 1
    field_simp
    ring
  rw [e']
  have h2 : M / ((M + k) * ε ^ 2) ≤ 4 * M * (1 - ε ^ 2) / ((M + k * ε) * ε ^ 2) := by
    have h5 : ε ^ 2 < 1 / 4 := by nlinarith
    have h6 : M * ε ^ 2 < M * (1 / 4) := mul_lt_mul_of_pos_left h5 hM
    refine div_le_div₀ (by linarith) (by linarith) (by positivity) ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have h3 : M / ((M + k) * ε ^ 2) = 4 * N ^ 2 * ((M + k) / M) := by
    rw [hε]; field_simp; try ring
  have h4 : C ≤ N := by rw [hN]; linarith [le_abs_self C]
  nlinarith

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.GowdyReading.unique
#print axioms RH.GravityLaw.RootIILimit.outer_reading_iff
#print axioms RH.GravityLaw.RootIILimit.inner_reading
#print axioms RH.GravityLaw.RootIILimit.hole_gowdy_first_law
#print axioms RH.GravityLaw.RootIILimit.hole_gowdy_first_law_hyp
#print axioms RH.GravityLaw.RootIILimit.energy_is_not_the_mass
#print axioms RH.GravityLaw.RootIILimit.first_law_inner
#print axioms RH.GravityLaw.RootIILimit.smarr_density
#print axioms RH.GravityLaw.RootIILimit.energy_unbounded
