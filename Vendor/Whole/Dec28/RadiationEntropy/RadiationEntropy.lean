import Vendor.Whole.Dec28.RadiationEntropy.SphereGas
import Vendor.Whole.Dec28.RadiationEntropy.Lemniscate

/-!
# The entropy of the radiation, and what it says about the universe

Tom, 2026-12-28: "Prove the radiation's entropy".

Turok and Boyle (arXiv:2201.07279) compare the gravitational entropy `S_g` of a universe with the total entropy `S_r` of its radiation, `S_g ≈ D S_r S_Λ^{1/4}` (their eq. 5), with the entropy density
"approximated by `ρ^{3/4}`, neglecting numerical factors" (note 26). Here the numerical factors are in. `g` counts the kinds of radiation: `1` for each polarisation of a boson, `⅞` for each of a fermion;
`2` for light.

* **`stefan_boltzmann`**: for the gas of `SphereGas.lean` on the closed universe of curvature `κ`, volume `V = 2π²/κ^{3/2}`, as `√κ/T → 0`: `S/(V T³) → (2π²/45) g`, `U/(V T⁴) → (π²/30) g`, and
  `S/lightEntropy → 1`. `stefan_boltzmann_hot`, `stefan_boltzmann_flat`: as `T → ∞`, and as `κ → 0`.
* `lightEntropy g V ρ`: the law `(4/3)(π²g/30)^{1/4} V ρ^{3/4}` (`lightEntropy_fourth`); `light_first_law`: its derivative in the energy is `1/T`.
* `adiabatic`: the entropy of the gas is the same at every size of the universe.
* **`radEntropy_curv`**: on a closed universe `S_r⁴ K⁶ = (4π⁴g/45) S_Λ³`, `K = 3κ/√(λr)`. So the radiation's entropy alone fixes the shape of the universe.
* **`never_turns_iff_radiation`**: a closed universe never turns back exactly when `S_r⁴ > (π⁴g/720) S_Λ³`.
* **`entropy_lt_iff`**, `total_lt_iff`: the gravitational entropy is a strictly rising function of the radiation's, and the larger the total the smaller `K`: their Fig. 4.
* **`entropy_flat_radiation`**: for flat space `S_g = (180/(π⁴g))^{1/4} K(½) S_r S_Λ^{1/4}`, exactly; `turok_D`: with `S_r` replaced by `V ρ^{3/4}` the constant is their `D = 2^{1/4} Γ(¼)²/(3^{3/4} π)`.
* **`entropy_per_radiation`**, `entropy_ratio_flat`: `dS_g/dS_r` is the radiation's temperature times the loop of imaginary time, and for flat space `S_g/S_r` is that product.

What is not here: interactions between the kinds of radiation, the changes of `g` as the universe cools; that `S_g` counts states.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RadiationEntropy

open Set Filter Topology RH.TwistedTime RH.SheetSwap
open RH.TwistedTime.IsAeon (life)
open RH.GravityLaw.RootIILimit.Planck RH.GravityLaw.RootIILimit.Heat
open RH.GravityLaw.Friedmann (IsUniverse radConst)

theorem fourthRoot_pow {x : ℝ} (hx : 0 ≤ x) : √√x ^ 4 = x := by
  rw [show √√x ^ 4 = (√√x ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg x), Real.sq_sqrt hx]

/-! ## 1. The law of light -/

/-- The temperature of radiation of energy density `ρ`. -/
def lightTemp (g ρ : ℝ) : ℝ := √√(30 * ρ / (Real.pi ^ 2 * g))

/-- The entropy of radiation of energy density `ρ` in the volume `V`: `(2π²/45) g V T³`. -/
def lightEntropy (g V ρ : ℝ) : ℝ := 2 * Real.pi ^ 2 / 45 * g * V * lightTemp g ρ ^ 3

variable {g V ρ : ℝ}

theorem lightTemp_pos (hg : 0 < g) (hρ : 0 < ρ) : 0 < lightTemp g ρ := by
  have := Real.pi_pos
  exact Real.sqrt_pos.2 (Real.sqrt_pos.2 (by positivity))

theorem lightTemp_pow (hg : 0 < g) (hρ : 0 ≤ ρ) : lightTemp g ρ ^ 4 = 30 * ρ / (Real.pi ^ 2 * g) := by
  have := Real.pi_pos
  exact fourthRoot_pow (by positivity)

theorem lightEntropy_pos (hg : 0 < g) (hV : 0 < V) (hρ : 0 < ρ) : 0 < lightEntropy g V ρ := by
  have := Real.pi_pos
  have := lightTemp_pos hg hρ
  unfold lightEntropy; positivity

/-- `T S = (4/3) U`. -/
theorem temp_mul_entropy (hg : 0 < g) (hρ : 0 ≤ ρ) : lightTemp g ρ * lightEntropy g V ρ = 4 / 3 * (V * ρ) := by
  have h := lightTemp_pow hg hρ
  have hp := Real.pi_pos.ne'
  rw [lightEntropy, show lightTemp g ρ * (2 * Real.pi ^ 2 / 45 * g * V * lightTemp g ρ ^ 3) = 2 * Real.pi ^ 2 / 45 * g * V * lightTemp g ρ ^ 4 by ring, h]
  field_simp
  ring

/-- **`S = (4/3)(π²g/30)^{1/4} V ρ^{3/4}`**, to the fourth power. -/
theorem lightEntropy_fourth (hg : 0 < g) (hρ : 0 < ρ) : lightEntropy g V ρ ^ 4 = 256 / 81 * (Real.pi ^ 2 * g / 30) * V ^ 4 * ρ ^ 3 := by
  have h := lightTemp_pow hg hρ.le
  have hp := Real.pi_pos.ne'
  rw [lightEntropy, show (2 * Real.pi ^ 2 / 45 * g * V * lightTemp g ρ ^ 3) ^ 4 = (2 * Real.pi ^ 2 / 45 * g * V) ^ 4 * (lightTemp g ρ ^ 4) ^ 3 by ring, h]
  field_simp
  ring

/-- **The first law**: the derivative of the entropy in the energy, at a fixed volume, is `1/T`. -/
theorem light_first_law (hg : 0 < g) (hV : 0 < V) {U : ℝ} (hU : 0 < U) : HasDerivAt (fun U => lightEntropy g V (U / V)) (1 / lightTemp g (U / V)) U := by
  have hp := Real.pi_pos
  have hT := lightTemp_pos hg (div_pos hU hV)
  have h4 := lightTemp_pow hg (div_pos hU hV).le
  set k : ℝ := 30 / (Real.pi ^ 2 * g * V) with hk
  have hk0 : 0 < k := by positivity
  have e : ∀ U : ℝ, 30 * (U / V) / (Real.pi ^ 2 * g) = k * U := fun U => by rw [hk]; field_simp
  have h1 : HasDerivAt (fun U : ℝ => k * U) k U := by simpa using (hasDerivAt_id U).const_mul k
  have hkU : 0 < k * U := by positivity
  have h2 := (h1.sqrt hkU.ne').sqrt (Real.sqrt_pos.2 hkU).ne'
  have h3 : HasDerivAt (fun U => lightTemp g (U / V)) (k / (2 * √(k * U)) / (2 * √√(k * U))) U := by
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun W => ?_)
    simp only [lightTemp, e]
  have eT : lightTemp g (U / V) = √√(k * U) := by rw [lightTemp, e]
  have e2 : √(k * U) = lightTemp g (U / V) ^ 2 := by rw [eT, Real.sq_sqrt (Real.sqrt_nonneg _)]
  rw [← eT, e2] at h3
  refine ((h3.fun_pow 3).const_mul (2 * Real.pi ^ 2 / 45 * g * V)).congr_deriv ?_
  rw [hk]
  field_simp
  ring

/-! ## 2. The gas on a closed universe obeys it -/

section limit

variable {ι : Type*} {l : Filter ι} {κ T : ι → ℝ} (hκ : ∀ᶠ i in l, 0 < κ i) (hT : ∀ᶠ i in l, 0 < T i) (h : Tendsto (fun i => √(κ i) / T i) l (𝓝[>] 0)) (g c f : ℝ)
include hκ hT h

/-- **The law of Stefan and Boltzmann, from the modes of the three-sphere.** As the radiation's wavelength becomes small against the radius of space, the entropy is `(2π²/45)(g + ⅞f) V T³`, the energy
`(π²/30)(g + ⅞f) V T⁴`, and the entropy is `lightEntropy` of the energy. -/
theorem stefan_boltzmann :
    Tendsto (fun i => gasEntropy g c f (κ i) (T i) / (sphereVolume (κ i) * T i ^ 3)) l (𝓝 (2 * Real.pi ^ 2 / 45 * (g + 7 / 8 * f))) ∧
    Tendsto (fun i => gasEnergy g c f (κ i) (T i) / (sphereVolume (κ i) * T i ^ 4)) l (𝓝 (Real.pi ^ 2 / 30 * (g + 7 / 8 * f))) ∧
    (0 < g + 7 / 8 * f → Tendsto (fun i => gasEntropy g c f (κ i) (T i) / lightEntropy (g + 7 / 8 * f) (sphereVolume (κ i)) (gasEnergy g c f (κ i) (T i) / sphereVolume (κ i))) l (𝓝 1)) := by
  have hp := Real.pi_pos
  obtain ⟨l1, l2⟩ := gas_limits g c f
  have k1 := (l1.comp h).div_const (2 * Real.pi ^ 2)
  have k2 := (l2.comp h).div_const (2 * Real.pi ^ 2)
  have S1 : Tendsto (fun i => gasEntropy g c f (κ i) (T i) / (sphereVolume (κ i) * T i ^ 3)) l (𝓝 (2 * Real.pi ^ 2 / 45 * (g + 7 / 8 * f))) := by
    rw [show 4 * Real.pi ^ 4 / 45 * (g + 7 / 8 * f) / (2 * Real.pi ^ 2) = 2 * Real.pi ^ 2 / 45 * (g + 7 / 8 * f) by field_simp; ring] at k1
    refine k1.congr' ?_
    filter_upwards [hκ, hT] with i h1 h2
    have hs := Real.sqrt_pos.2 h1
    have hs2 : κ i = √(κ i) ^ 2 := (Real.sq_sqrt h1.le).symm
    simp only [Function.comp, gasEntropy, sphereVolume]
    generalize modeSum entF g c 1 (√(κ i) / T i) + modeSum (fermiOf entF) f (f / 4) (1 / 2) (√(κ i) / T i) = X
    set q := √(κ i) with hq
    rw [hs2]; field_simp
  have S2 : Tendsto (fun i => gasEnergy g c f (κ i) (T i) / (sphereVolume (κ i) * T i ^ 4)) l (𝓝 (Real.pi ^ 2 / 30 * (g + 7 / 8 * f))) := by
    rw [show Real.pi ^ 4 / 15 * (g + 7 / 8 * f) / (2 * Real.pi ^ 2) = Real.pi ^ 2 / 30 * (g + 7 / 8 * f) by field_simp; ring] at k2
    refine k2.congr' ?_
    filter_upwards [hκ, hT] with i h1 h2
    have hs := Real.sqrt_pos.2 h1
    have hs2 : κ i = √(κ i) ^ 2 := (Real.sq_sqrt h1.le).symm
    simp only [Function.comp, gasEnergy, sphereVolume]
    generalize modeSum heatF g c 1 (√(κ i) / T i) + modeSum (fermiOf heatF) f (f / 4) (1 / 2) (√(κ i) / T i) = X
    set q := √(κ i) with hq
    rw [hs2]; field_simp
  refine ⟨S1, S2, fun hG => ?_⟩
  set G := g + 7 / 8 * f with hGd
  have r1 : Tendsto (fun i => √√(30 / (Real.pi ^ 2 * G) * (gasEnergy g c f (κ i) (T i) / (sphereVolume (κ i) * T i ^ 4)))) l (𝓝 1) := by
    have := (S2.const_mul (30 / (Real.pi ^ 2 * G))).sqrt.sqrt
    rwa [show 30 / (Real.pi ^ 2 * G) * (Real.pi ^ 2 / 30 * G) = 1 by field_simp, Real.sqrt_one, Real.sqrt_one] at this
  have r2 := S1.div ((r1.pow 3).const_mul (2 * Real.pi ^ 2 / 45 * G)) (by positivity)
  rw [one_pow, mul_one, div_self (by positivity)] at r2
  refine r2.congr' ?_
  filter_upwards [hκ, hT] with i h1 h2
  have hs := Real.sqrt_pos.2 h1
  have hV : 0 < sphereVolume (κ i) := by unfold sphereVolume; positivity
  have e : lightTemp G (gasEnergy g c f (κ i) (T i) / sphereVolume (κ i)) = T i * √√(30 / (Real.pi ^ 2 * G) * (gasEnergy g c f (κ i) (T i) / (sphereVolume (κ i) * T i ^ 4))) := by
    have e1 : 30 * (gasEnergy g c f (κ i) (T i) / sphereVolume (κ i)) / (Real.pi ^ 2 * G) =
        (T i ^ 2) ^ 2 * (30 / (Real.pi ^ 2 * G) * (gasEnergy g c f (κ i) (T i) / (sphereVolume (κ i) * T i ^ 4))) := by field_simp
    rw [lightTemp, e1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg _), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2.le]
  simp only [Pi.div_apply]
  rw [lightEntropy, e, div_div]
  congr 1; ring

end limit

/-- As the temperature grows. -/
theorem stefan_boltzmann_hot (g c f : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun T => gasEntropy g c f κ T / (sphereVolume κ * T ^ 3)) atTop (𝓝 (2 * Real.pi ^ 2 / 45 * (g + 7 / 8 * f))) ∧
    Tendsto (fun T => gasEnergy g c f κ T / (sphereVolume κ * T ^ 4)) atTop (𝓝 (Real.pi ^ 2 / 30 * (g + 7 / 8 * f))) ∧
    (0 < g + 7 / 8 * f → Tendsto (fun T => gasEntropy g c f κ T / lightEntropy (g + 7 / 8 * f) (sphereVolume κ) (gasEnergy g c f κ T / sphereVolume κ)) atTop (𝓝 1)) := by
  refine stefan_boltzmann (κ := fun _ => κ) (T := fun T => T) (Eventually.of_forall fun _ => hκ) (eventually_gt_atTop 0) ?_ g c f
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with T hT using div_pos (Real.sqrt_pos.2 hκ) hT

/-- As space becomes flat, at a fixed temperature: the entropy per volume of flat space. -/
theorem stefan_boltzmann_flat (g c f : ℝ) {T : ℝ} (hT : 0 < T) :
    Tendsto (fun κ => gasEntropy g c f κ T / (sphereVolume κ * T ^ 3)) (𝓝[>] 0) (𝓝 (2 * Real.pi ^ 2 / 45 * (g + 7 / 8 * f))) ∧
    Tendsto (fun κ => gasEnergy g c f κ T / (sphereVolume κ * T ^ 4)) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 30 * (g + 7 / 8 * f))) := by
  have h := stefan_boltzmann (κ := fun κ => κ) (T := fun _ => T) (l := 𝓝[>] 0) (self_mem_nhdsWithin) (Eventually.of_forall fun _ => hT) ?_ g c f
  · exact ⟨h.1, h.2.1⟩
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun κ : ℝ => √κ / T) (𝓝 0) (𝓝 (√0 / T)) := (Real.continuous_sqrt.div_const T).tendsto 0
      rw [Real.sqrt_zero, zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with κ hκ using div_pos (Real.sqrt_pos.2 hκ) hT

/-- **The entropy does not change as the universe grows.** When the universe has the size `a`, its curvature is `κ/a²` and the radiation's temperature `T/a`; the entropy is the same and the energy has
fallen by `a`. -/
theorem adiabatic (g c f κ T : ℝ) {a : ℝ} (ha : 0 < a) : gasEntropy g c f (κ / a ^ 2) (T / a) = gasEntropy g c f κ T ∧ gasEnergy g c f (κ / a ^ 2) (T / a) = gasEnergy g c f κ T / a := by
  have e : √(κ / a ^ 2) / (T / a) = √κ / T := by rw [Real.sqrt_div' _ (sq_nonneg a), Real.sqrt_sq ha.le]; field_simp
  constructor
  · rw [gasEntropy, gasEntropy, e]
  · rw [gasEnergy, gasEnergy, e]; ring

/-! ## 3. The radiation of a universe -/

/-- The entropy of the radiation of Turok and Boyle's universe: volume `V`, conformal energy density `r/L²`. -/
def radEntropy (g V L r : ℝ) : ℝ := lightEntropy g V (r / L ^ 2)

variable {L lam κ r : ℝ}

theorem radEntropy_pos (hg : 0 < g) (hV : 0 < V) (hL : L ≠ 0) (hr : 0 < r) : 0 < radEntropy g V L r := lightEntropy_pos hg hV (by positivity)

theorem sphereVolume_pos (hκ : 0 < κ) : 0 < sphereVolume κ := by
  have := Real.pi_pos
  have := Real.sqrt_pos.2 hκ
  unfold sphereVolume; positivity

/-- **The radiation's entropy fixes the shape of a closed universe**: `S_r⁴ K⁶ = (4π⁴g/45) S_Λ³`, `K = 3κ/√(λr)`. -/
theorem radEntropy_curv (hg : 0 < g) (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) (hκ : 0 < κ) :
    radEntropy g (sphereVolume κ) L r ^ 4 * curv lam κ r ^ 6 = 4 * Real.pi ^ 4 * g / 45 * deSitter L lam ^ 3 := by
  have hp := Real.pi_pos.ne'
  have hs := Real.sqrt_pos.2 hκ
  have hs2 : √κ ^ 2 = κ := Real.sq_sqrt hκ.le
  have hV : sphereVolume κ ^ 4 = 16 * Real.pi ^ 8 / κ ^ 6 := by
    rw [sphereVolume, div_pow, show (κ * √κ) ^ 4 = κ ^ 4 * (√κ ^ 2) ^ 2 by ring, hs2]; ring
  have hc : curv lam κ r ^ 6 = 729 * κ ^ 6 / (lam * r) ^ 3 := by
    rw [show curv lam κ r ^ 6 = (curv lam κ r ^ 2) ^ 3 by ring, curv_sq hl hr]; field_simp; ring
  rw [radEntropy, lightEntropy_fourth hg (by positivity), hV, hc, deSitter]
  field_simp
  ring

theorem curv_pos (hl : 0 < lam) (hr : 0 < r) (hκ : 0 < κ) : 0 < curv lam κ r := div_pos (mul_pos (by norm_num) hκ) (Real.sqrt_pos.2 (mul_pos hl hr))

theorem deSitter_pos (hL : L ≠ 0) (hl : 0 < lam) : 0 < deSitter L lam := by
  have := Real.pi_pos
  unfold deSitter; positivity

/-- **More radiation entropy means flatter**: for two closed universes with the same dark energy, `S_r < S_r'` exactly when `K' < K`. -/
theorem radEntropy_lt_iff {κ' r' : ℝ} (hg : 0 < g) (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) (hκ : 0 < κ) (hr' : 0 < r') (hκ' : 0 < κ') :
    radEntropy g (sphereVolume κ) L r < radEntropy g (sphereVolume κ') L r' ↔ curv lam κ' r' < curv lam κ r := by
  have h1 := radEntropy_curv hg hL hl hr hκ
  have h2 := radEntropy_curv hg hL hl hr' hκ'
  have s1 := radEntropy_pos hg (sphereVolume_pos hκ) hL hr
  have s2 := radEntropy_pos hg (sphereVolume_pos hκ') hL hr'
  have c1 := curv_pos hl hr hκ
  have c2 := curv_pos hl hr' hκ'
  rw [← h2] at h1
  set a := radEntropy g (sphereVolume κ) L r
  set b := radEntropy g (sphereVolume κ') L r'
  set p := curv lam κ r
  set q := curv lam κ' r'
  constructor
  · intro h
    by_contra hn
    have h3 : p ^ 6 ≤ q ^ 6 := pow_le_pow_left₀ c1.le (not_lt.1 hn) 6
    have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ h s1.le (by norm_num)
    have := mul_lt_mul h4 h3 (by positivity) (by positivity)
    linarith
  · intro h
    by_contra hn
    have h3 : q ^ 6 < p ^ 6 := pow_lt_pow_left₀ h c2.le (by norm_num)
    have h4 : b ^ 4 ≤ a ^ 4 := pow_le_pow_left₀ s2.le (not_lt.1 hn) 4
    have := mul_lt_mul' h4 h3 (by positivity) (by positivity)
    linarith

/-- **The gravitational entropy of a closed universe is a strictly rising function of the entropy of its radiation** (Turok and Boyle's Fig. 4). -/
theorem entropy_lt_iff {κ' r' : ℝ} (hg : 0 < g) (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) (hκ : 0 < κ) (hr' : 0 < r') (hκ' : 0 < κ') :
    entropy (sphereVolume κ) L lam κ r < entropy (sphereVolume κ') L lam κ' r' ↔ radEntropy g (sphereVolume κ) L r < radEntropy g (sphereVolume κ') L r' := by
  rw [radEntropy_lt_iff hg hL hl hr hκ hr' hκ', entropy_eq_rel hL hl hr hκ, entropy_eq_rel hL hl hr' hκ', mul_lt_mul_iff_right₀ (deSitter_pos hL hl)]
  exact rel_strictAnti.lt_iff_gt (curv_pos hl hr hκ) (curv_pos hl hr' hκ')

/-- **The larger the total entropy, the flatter the universe.** -/
theorem total_lt_iff {κ' r' : ℝ} (hg : 0 < g) (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) (hκ : 0 < κ) (hr' : 0 < r') (hκ' : 0 < κ') :
    entropy (sphereVolume κ) L lam κ r + radEntropy g (sphereVolume κ) L r < entropy (sphereVolume κ') L lam κ' r' + radEntropy g (sphereVolume κ') L r' ↔ curv lam κ' r' < curv lam κ r := by
  have a1 := entropy_lt_iff hg hL hl hr hκ hr' hκ'
  have a2 := entropy_lt_iff hg hL hl hr' hκ' hr hκ
  rw [← radEntropy_lt_iff hg hL hl hr hκ hr' hκ']
  constructor
  · intro h
    by_contra hn
    rcases (not_lt.1 hn).lt_or_eq with h1 | h1
    · linarith [a2.2 h1]
    · have := not_lt.1 (fun h2 => hn (a1.1 h2)); linarith
  · intro h; linarith [a1.2 h]

/-- **A closed universe never turns back exactly when its radiation has enough entropy**: `S_r⁴ > (π⁴g/720) S_Λ³`. -/
theorem never_turns_iff_radiation {Λ K G ρ₀ : ℝ} (hg : 0 < g) (hL : L ≠ 0) (hl : 0 < Λ) (hK : 0 < K) (hr : 0 < radConst G ρ₀) :
    (∀ (u : ℝ → ℝ) (J : Set ℝ), IsUniverse Λ K G ρ₀ u J → ∀ t ∈ J, deriv u t ≠ 0) ↔
      Real.pi ^ 4 * g / 720 * deSitter L Λ ^ 3 < radEntropy g (sphereVolume K) L (radConst G ρ₀) ^ 4 := by
  rw [← RH.GravityLaw.Friedmann.close_to_flat_universe_iff hl hK, ← curv_sq_lt hl hr]
  have h := radEntropy_curv hg hL hl hr hK
  have s := radEntropy_pos hg (sphereVolume_pos hK) hL hr
  have c := curv_pos hl hr hK
  set a := radEntropy g (sphereVolume K) L (radConst G ρ₀)
  set p := curv Λ K (radConst G ρ₀)
  have e : Real.pi ^ 4 * g / 720 * deSitter L Λ ^ 3 = a ^ 4 * p ^ 6 / 64 := by rw [h]; ring
  have ha : 0 < a ^ 4 := by positivity
  rw [e, div_lt_iff₀ (by norm_num), mul_lt_mul_iff_right₀ ha]
  constructor
  · intro h1
    calc p ^ 6 = (p ^ 2) ^ 3 := by ring
      _ < 4 ^ 3 := pow_lt_pow_left₀ h1 (sq_nonneg p) (by norm_num)
      _ = 64 := by norm_num
  · intro h1
    by_contra hn
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) (not_lt.1 hn) 3
    have e6 : (p ^ 2) ^ 3 = p ^ 6 := by ring
    rw [e6] at this
    norm_num at this; linarith

/-! ## 4. Flat space, and the two entropies against each other -/

theorem eq_of_fourth {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 4 = y ^ 4) : x = y := (pow_left_inj₀ hx hy (by norm_num)).1 h

theorem entropy_flat_fourth (V L : ℝ) (hl : 0 < lam) (hr : 0 < r) : entropy V L lam 0 r ^ 4 = 4096 / 9 * ellK ^ 4 * (V ^ 4 * r ^ 3 / (lam * L ^ 8)) := by
  have h1 : √r ^ 4 = r ^ 2 := by rw [show √r ^ 4 = (√r ^ 2) ^ 2 by ring, Real.sq_sqrt hr.le]
  have h2 : √√r ^ 4 = r := fourthRoot_pow hr.le
  have h3 : √√lam ^ 4 = lam := fourthRoot_pow hl.le
  have h4 : √(3 : ℝ) ^ 4 = 9 := by rw [show √(3 : ℝ) ^ 4 = (√3 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]; norm_num
  rw [entropy_flat V L hl hr, show (8 / √3 * ellK * (V * (√r * √√r) / √√lam / L ^ 2)) ^ 4 = 8 ^ 4 / √3 ^ 4 * ellK ^ 4 * (V ^ 4 * (√r ^ 4 * √√r ^ 4) / √√lam ^ 4 / L ^ 8) by
    simp only [mul_pow, div_pow]; ring, h1, h2, h3, h4, div_div]
  ring

theorem entropy_flat_nonneg (hV : 0 < V) (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) : 0 ≤ entropy V L lam 0 r :=
  (entropy_pos hV hL hl hr (by have := Real.sqrt_pos.2 (mul_pos hl hr); linarith) (by have := Real.sqrt_pos.2 (mul_pos hl hr); linarith)).le

/-- **For flat space the gravitational entropy is `(180/(π⁴g))^{1/4} K(½) · S_r · S_Λ^{1/4}`**, exactly. -/
theorem entropy_flat_radiation (hg : 0 < g) (hV : 0 < V) (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) :
    entropy V L lam 0 r = √√(180 / (Real.pi ^ 4 * g)) * ellK * radEntropy g V L r * √√(deSitter L lam) := by
  have hp := Real.pi_pos
  have hS := radEntropy_pos hg hV hL hr
  have hD := deSitter_pos hL hl
  have hE := ellK_pos
  refine eq_of_fourth (entropy_flat_nonneg hV hL hl hr) (by positivity) ?_
  rw [entropy_flat_fourth V L hl hr, mul_pow, mul_pow, mul_pow, fourthRoot_pow (by positivity), fourthRoot_pow hD.le, radEntropy, lightEntropy_fourth hg (by positivity), deSitter]
  field_simp
  ring

/-- **Turok and Boyle's constant `D`**: with their approximation `V ρ^{3/4}` in the place of the radiation's entropy, `S_g = D · V ρ^{3/4} · S_Λ^{1/4}`, `D = 2^{1/4} Γ(¼)²/(3^{3/4} π)`. -/
theorem turok_D (hV : 0 < V) (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) :
    entropy V L lam 0 r = 2 ^ (1 / 4 : ℝ) * Real.Gamma (1 / 4) ^ 2 / (3 ^ (3 / 4 : ℝ) * Real.pi) * (V * (r / L ^ 2) ^ (3 / 4 : ℝ)) * deSitter L lam ^ (1 / 4 : ℝ) := by
  have hp := Real.pi_pos
  have hD := deSitter_pos hL hl
  have hG := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
  have q : ∀ x : ℝ, 0 < x → (x ^ (1 / 4 : ℝ)) ^ 4 = x := fun x hx => by rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  have q3 : ∀ x : ℝ, 0 < x → (x ^ (3 / 4 : ℝ)) ^ 4 = x ^ 3 := fun x hx => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, show (3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hsp : √Real.pi ^ 4 = Real.pi ^ 2 := by rw [show √Real.pi ^ 4 = (√Real.pi ^ 2) ^ 2 by ring, Real.sq_sqrt hp.le]
  have hρ : 0 < r / L ^ 2 := by positivity
  refine eq_of_fourth (entropy_flat_nonneg hV hL hl hr) (by positivity) ?_
  rw [entropy_flat_fourth V L hl hr, ellK_eq, div_pow, mul_pow 4 (√Real.pi) 4, hsp]
  simp only [mul_pow, div_pow]
  rw [q 2 two_pos, q3 3 (by norm_num), q _ hD, q3 _ hρ, deSitter]
  field_simp
  ring

/-- **The gravitational entropy gained per unit of the radiation's entropy is the radiation's temperature times the loop of imaginary time.** Adding radiation at a fixed volume, curvature and dark energy. -/
theorem entropy_per_radiation (hg : 0 < g) (hV : 0 < V) (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) (h : -(2 * √(lam * r)) < 3 * κ) :
    ∃ dS : ℝ, 0 < dS ∧ HasDerivAt (radEntropy g V L) dS r ∧ HasDerivAt (fun r => entropy V L lam κ r) (lightTemp g (r / L ^ 2) * (2 * conformalLength lam (-κ) r) * dS) r := by
  have hT := lightTemp_pos hg (show 0 < r / L ^ 2 by positivity)
  have hU : 0 < V / L ^ 2 * r := by positivity
  have e : V / L ^ 2 * r / V = r / L ^ 2 := by field_simp
  have h1 := light_first_law hg hV hU
  have h2 : HasDerivAt (fun r : ℝ => V / L ^ 2 * r) (V / L ^ 2) r := by simpa using (hasDerivAt_id r).const_mul (V / L ^ 2)
  have h3 := h1.comp r h2
  rw [e] at h3
  refine ⟨1 / lightTemp g (r / L ^ 2) * (V / L ^ 2), by positivity, h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_), (first_law V L hl hr h).congr_deriv ?_⟩
  · simp only [Function.comp, radEntropy]; congr 1; field_simp
  · field_simp

/-- **For flat space the ratio of the two entropies is the radiation's temperature times the loop.** -/
theorem entropy_ratio_flat (hg : 0 < g) (hV : 0 < V) (hL : L ≠ 0) (hl : 0 < lam) (hr : 0 < r) :
    entropy V L lam 0 r / radEntropy g V L r = lightTemp g (r / L ^ 2) * (2 * conformalLength lam 0 r) := by
  have hS := radEntropy_pos hg hV hL hr
  have hA := unitA_pos hl hr
  have hs : 0 < √(r / 3) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(r / 3) ^ 2 = r / 3 := Real.sq_sqrt (by positivity)
  have h1 := temp_mul_entropy (g := g) (V := V) hg (show 0 ≤ r / L ^ 2 by positivity)
  have h2 := loopE_eq (K := 0) (by norm_num)
  have h3 : loopE 0 = 4 / 3 * ellK := by rw [← J₀_zero]; linarith
  have h4 : life 0 = ellK := by rw [← J₀_zero, J₀_eq_life (by norm_num), neg_zero]
  have hc : curv lam 0 r = 0 := by simp [curv]
  rw [div_eq_iff hS.ne', show lightTemp g (r / L ^ 2) * (2 * conformalLength lam 0 r) * radEntropy g V L r = 2 * conformalLength lam 0 r * (lightTemp g (r / L ^ 2) * lightEntropy g V (r / L ^ 2)) by
    rw [radEntropy]; ring, h1, entropy, conformalLength, hc, h3, h4, unitT]
  have h5 : r = 3 * √(r / 3) ^ 2 := by rw [hs2]; ring
  set q := √(r / 3) with hq
  set A := unitA lam r with hAd
  clear_value A
  field_simp
  rw [h5]
  ring

end RH.RadiationEntropy
