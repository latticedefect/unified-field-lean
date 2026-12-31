import Vendor.Whole.Dec30.EinsteinLimit.EnergyStart
import Vendor.Whole.Dec30.EinsteinLimit.Target

/-!
# A bound of the energy at one time holds at all later times

* `energyN_smul`, `lamN_nonneg`: the energy is a square of the state, and the lowest energy is not negative.
* **`energyLe_of_start`**: if at the time `t₀` the state is a multiple of a function of the core of energy at most `E`, in the units of the classical lattice, then `EnergyLe` holds with this `E` at every time `t ≥ t₀`. The total energy does not
  increase with the time (`gowdy_energy_antitone`), since the coupling of the points falls.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology InnerProductSpace

theorem energyN_smul {N : ℕ} (ε : ℝ) (a : ℂ) (q : QN N) : energyN N ε (a • q) = ‖a‖ ^ 2 * energyN N ε q := by
  have e : ∀ q : QN N, energyN N ε q = ∑ i, (‖(q : GS N) (some (i, true))‖ ^ 2 + ‖(q : GS N) (some (i, false))‖ ^ 2) + ε * meanV (embN N q) := fun _ => rfl
  have h : ∀ c : Comp N, ‖((a • q : QN N) : GS N) c‖ ^ 2 = ‖a‖ ^ 2 * ‖(q : GS N) c‖ ^ 2 := fun c => by
    rw [show ((a • q : QN N) : GS N) c = a • (q : GS N) c from rfl, norm_smul, mul_pow]
  rw [e, e, map_smul, meanV_smul, mul_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [h, h, mul_add]
  · ring

theorem lamN_nonneg {κ : Type*} (T : WaveSystem κ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ lamN T (n + 1) 0 ε := by
  obtain ⟨q, h1, h2⟩ := enN_vac T n hε
  have h3 := energyN_lower_bound (n + 1) hε q
  rw [enN, h1, norm_vac, one_pow, mul_one] at h2
  have : 0 ≤ 4 * Real.pi ^ 2 * ((n + 1 : ℕ) : ℝ) * ‖embN (n + 1) q‖ ^ 2 := by positivity
  linarith

/-- **The energy at the start bounds the energy at all later times.** -/
theorem energyLe_of_start {n : ℕ} {L ħ t₀ E : ℝ} (hL : 0 < L) (hħ : 0 < ħ) {κ : Type*} (T : WaveSystem κ) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n V) {x : HN (n + 1)} (hx : ‖x‖ = 1) {F : Core (n + 1)} (hF : 0 < ‖cv none F‖)
    (hxF : V t₀ 0 x = ((‖cv none F‖⁻¹ : ℝ) : ℂ) • cv none F)
    (hE : ((n : ℝ) + 1) / (2 * L) * (ħ ^ 2 * energyN (n + 1) (Real.exp (-2 * t₀) / ħ ^ 2) (toQ F)) ≤ E * ‖cv none F‖ ^ 2) {t : ℝ} (ht : t₀ ≤ t) :
    EnergyLe T L ħ n t E (V t 0 x) := by
  have hn : 0 < ħ * (fun _ _ => (1 : ℝ)) ħ n := by simpa using hħ
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : QN (n + 1), q₀ = ((‖cv none F‖⁻¹ : ℝ) : ℂ) • toQ F := ⟨_, rfl⟩
  have e0 : embN (n + 1) q₀ = V t₀ 0 x := by rw [hq₀, map_smul, hxF]; rfl
  obtain ⟨q, hq⟩ := gowdy_path T (Z := fun _ _ => 1) hn hL hV t₀ q₀
  rw [e0] at hq
  have hanti := gowdy_energy_antitone T (Z := fun _ _ => 1) hn hL hV (σ := t₀) (x := V t₀ 0 x) (by rw [LinearIsometryEquiv.norm_map, hx]) hq ht
  have e1 : q t₀ = q₀ := embN_injective (by rw [hq, e0, hV.refl]; rfl)
  have hpath : embN (n + 1) (q t) = V t 0 x := by
    rw [hq]
    exact congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S x) (hV.comp 0 t₀ t)
  have h1 : energyN (n + 1) (Real.exp (-2 * t₀) / ħ ^ 2) q₀ = (‖cv none F‖ ^ 2)⁻¹ * energyN (n + 1) (Real.exp (-2 * t₀) / ħ ^ 2) (toQ F) := by
    rw [hq₀, energyN_smul, Complex.norm_real, norm_inv, norm_norm, inv_pow]
  refine ⟨q t, hpath, ?_⟩
  have hε : eps (gRen (fun _ _ => 1) ħ) n t = Real.exp (-2 * t) / ħ ^ 2 := by rw [gRen_eps n (by simpa using hħ.le), mul_one]
  have hρ : rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n t = ħ * (((n : ℝ) + 1) / (2 * L)) := by rw [gRen_rate n (by simpa using hħ) hL]; ring
  have h2 : enN T n (Real.exp (-2 * t) / ħ ^ 2) (q t) ≤ energyN (n + 1) (Real.exp (-2 * t) / ħ ^ 2) (q t) := by
    rw [enN]
    have := mul_nonneg (lamN_nonneg T n (show 0 ≤ Real.exp (-2 * t) / ħ ^ 2 by positivity)) (sq_nonneg ‖embN (n + 1) (q t)‖)
    linarith
  simp only [mul_one, e1] at hanti
  rw [h1] at hanti
  have hF2 : 0 < ‖cv none F‖ ^ 2 := by positivity
  rw [hε, hρ]
  calc ħ * (ħ * (((n : ℝ) + 1) / (2 * L))) * enN T n (Real.exp (-2 * t) / ħ ^ 2) (q t)
      ≤ ħ * (ħ * (((n : ℝ) + 1) / (2 * L))) * energyN (n + 1) (Real.exp (-2 * t) / ħ ^ 2) (q t) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = ħ * (ħ * ((n : ℝ) + 1) / (2 * L) * energyN (n + 1) (Real.exp (-2 * t) / ħ ^ 2) (q t)) := by ring
    _ ≤ ħ * (ħ * ((n : ℝ) + 1) / (2 * L) * ((‖cv none F‖ ^ 2)⁻¹ * energyN (n + 1) (Real.exp (-2 * t₀) / ħ ^ 2) (toQ F))) := mul_le_mul_of_nonneg_left hanti hħ.le
    _ = (‖cv none F‖ ^ 2)⁻¹ * (((n : ℝ) + 1) / (2 * L) * (ħ ^ 2 * energyN (n + 1) (Real.exp (-2 * t₀) / ħ ^ 2) (toQ F))) := by ring
    _ ≤ (‖cv none F‖ ^ 2)⁻¹ * (E * ‖cv none F‖ ^ 2) := mul_le_mul_of_nonneg_left hE (by positivity)
    _ = E := by field_simp

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.energyLe_of_start
