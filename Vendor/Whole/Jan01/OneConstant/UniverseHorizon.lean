import Vendor.Whole.Dec31.DeSitterHole.Horizons
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Which entropy goes with which energy at the edge of the universe

**In plain words.** Empty space that expands at the rate `H` is warm, `T = H/2π` (`RH.DeSitterHole.deSitter_temperature`, `RH.CascadeBoxes.temperature`). A temperature says how entropy changes with energy. Which entropy, and which energy? The entropy is a quarter of the area of the
universe's horizon. The energy is the one **lost from inside**: minus the mass, and minus the volume inside times the change of the vacuum's own energy density. The hole's horizon obeys the same law with the other sign of its slope, and that is the only difference between the two.

The family is the tree's hole in an expanding universe, `F = 1 − 2M/r − H² r²` (`RH.DeSitterHole.F4`, `isEinstein_four`). It is labelled by the radius `r` of a horizon and by `H`, so `2M = r − H² r³` (`mass`). `ρ = Λ/8π = 3H²/8π` is the vacuum's energy density (`rho`), `V = 4πr³/3` (`vol`), `A/4 = π r²` (`quarter`).

* **`first_law`**: at every horizon, `dM = (F′(r)/4π) d(A/4) − V dρ`. Where `F` rises, the hole's, `F′/4π` is its temperature; where `F` falls, the universe's, it is minus the temperature (`edge_temperature`).
* **`entropy_forced`**: on the universe's horizons, `T dS = −dM − V dρ` exactly if `S = A/4 + C`. **`entropy_quarter`**: with the scaling of an area `C = 0`.
* **`empty_is_inside`**: empty space (`M = 0`, `r = 1/H`) is one of these, with `T = H/2π` and `A/4 = π/H²`.
* **`deSitter_law`**: for empty space alone, `T dS = −V dρ = d(1/H)`. It is **twice** the change of the vacuum's energy inside, `ρV = 1/2H`, so that energy is not the one. **`deSitter_forced`**: this law gives `S = π/H² + C`.
* **`two_entropies`**: with a hole in it, the two horizons of one universe have `S₁ + S₂ + π r₁ r₂ = π/H²`. **`empty_is_most`**: so empty space has more entropy than any space with a hole. **`hole_costs`**: and at a fixed `H` the sum falls as the hole grows. So if a hole loses its mass at a
  fixed `H`, the whole entropy rises.

Used by name: `F4`, `radii`, `outer_temperature`, `deriv_lapseC`. The plan is that of `RH.LeadJoins.entropy_forced` (the spinning hole). The question is from `Musings.md` of github.com/emad-ii/physics; at a fixed `H` the law is Gibbons and Hawking's (1977), and the term `V dρ` is known too.

**Triviality check.** `first_law` is one derivative; what is found is which energy stands in it. In `entropy_forced` the temperature and `dM + V dρ` are put in, and no count of states is made. Labels of negative mass are allowed, so that empty space lies inside the set and not on its edge. `hole_costs` compares
spaces; no hole evaporates here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneConstant

open Set Real RH.GravityLaw RH.GravityLaw.AdsHole RH.DeSitterHole

open scoped Topology

/-- The mass of the space at the expansion rate `H = x.2` with a horizon at `r = x.1`. -/
def mass (x : ℝ × ℝ) : ℝ := (x.1 - x.2 ^ 2 * x.1 ^ 3) / 2
/-- The energy density of the vacuum, `Λ/8π` with `Λ = 3H²`. -/
def rho (x : ℝ × ℝ) : ℝ := 3 * x.2 ^ 2 / (8 * π)
/-- The volume `4πr³/3`. -/
def vol (x : ℝ × ℝ) : ℝ := 4 * π * x.1 ^ 3 / 3
/-- A quarter of the area `4πr²`. -/
def quarter (x : ℝ × ℝ) : ℝ := π * x.1 ^ 2
/-- `F′(r)/4π` at the horizon. -/
def slope (x : ℝ × ℝ) : ℝ := deriv (F4 (mass x) x.2) x.1 / (4 * π)

theorem on_horizon {x : ℝ × ℝ} (h : 0 < x.1) : F4 (mass x) x.2 x.1 = 0 := by rw [F4_zero_iff _ _ h.ne']; unfold mass; ring

theorem slope_eq {x : ℝ × ℝ} (h : 0 < x.1) : slope x = (1 - 3 * x.2 ^ 2 * x.1 ^ 2) / (4 * π * x.1) := by
  have := pi_pos
  rw [slope, deriv_lapseC _ _ _ h.ne', mass]; field_simp; push_cast; ring

/-- The change of the mass. -/
def dMass (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ := ((1 - 3 * x.2 ^ 2 * x.1 ^ 2) / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ - (x.2 * x.1 ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ
/-- The change of the vacuum's energy density. -/
def dRho (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ := (3 * x.2 / (4 * π)) • ContinuousLinearMap.snd ℝ ℝ ℝ
/-- The change of the quarter of the area. -/
def dQuarter (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ := (2 * π * x.1) • ContinuousLinearMap.fst ℝ ℝ ℝ

theorem mass_hasFDerivAt (x : ℝ × ℝ) : HasFDerivAt mass (dMass x) x := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  have h := (h1.sub ((h2.pow 2).mul (h1.pow 3))).mul_const (1 / 2 : ℝ)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
  · show (y.1 - y.2 ^ 2 * y.1 ^ 3) / 2 = (y.1 - y.2 ^ 2 * y.1 ^ 3) * (1 / 2); ring
  · ext <;> (simp [dMass]; try ring)

theorem rho_hasFDerivAt (x : ℝ × ℝ) : HasFDerivAt rho (dRho x) x := by
  have h2 : HasFDerivAt (fun y : ℝ × ℝ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) x := hasFDerivAt_snd
  have := pi_pos
  refine (((h2.pow 2).mul_const (3 / (8 * π))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_fderiv ?_
  · show 3 * y.2 ^ 2 / (8 * π) = y.2 ^ 2 * (3 / (8 * π)); ring
  · ext <;> (simp [dRho]; try (field_simp; try ring))

theorem quarter_hasFDerivAt (x : ℝ × ℝ) : HasFDerivAt quarter (dQuarter x) x := by
  have h1 : HasFDerivAt (fun y : ℝ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) x := hasFDerivAt_fst
  refine ((h1.pow 2).const_mul π).congr_fderiv ?_
  ext <;> (simp [dQuarter]; try ring)

/-- **The first law of either horizon**: `dM = (F′/4π) d(A/4) − V dρ`. -/
theorem first_law {x : ℝ × ℝ} (h : 0 < x.1) : dMass x = slope x • dQuarter x - vol x • dRho x := by
  have := pi_pos
  rw [slope_eq h]
  ext <;> (simp [dMass, dQuarter, dRho, vol]; try field_simp) <;> try ring

/-- The horizons of a universe: those where `F` falls. Empty space is one of them. -/
def edge : Set (ℝ × ℝ) := {x | 0 < x.1 ∧ 0 < x.2 ∧ 1 < 3 * x.2 ^ 2 * x.1 ^ 2}

theorem slope_neg {x : ℝ × ℝ} (hx : x ∈ edge) : slope x < 0 := by
  have := pi_pos; have := hx.1
  rw [slope_eq hx.1]; exact div_neg_of_neg_of_pos (by linarith [hx.2.2]) (by positivity)

/-- **The temperature of the universe's horizon, for those inside, is `−F′/4π`.** -/
theorem edge_temperature {x : ℝ × ℝ} (hx : x ∈ edge) (T : ℝ) : IsInnerTemperature (stat (n := 1) 1 1 (F4 (mass x) x.2)) 1 x.1 T ↔ T = -slope x := by
  have hs := slope_neg hx
  have hp := pi_pos
  rw [slope, div_neg_iff] at hs
  have hd : deriv (F4 (mass x) x.2) x.1 < 0 := by rcases hs with h | h <;> [(exfalso; linarith [h.2]); exact h.1]
  rw [outer_temperature (contDiffAt_lapseC _ _ _ hx.1.ne') (on_horizon hx.1) hd, slope, neg_div]

theorem edge_open : IsOpen edge := by
  have h1 : IsOpen {x : ℝ × ℝ | 0 < x.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {x : ℝ × ℝ | 0 < x.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {x : ℝ × ℝ | 1 < 3 * x.2 ^ 2 * x.1 ^ 2} := isOpen_lt continuous_const (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem edge_preconnected : IsPreconnected edge := by
  have h1 : IsPreconnected (Ioi (0 : ℝ) ×ˢ Ioi (1 / 3 : ℝ)) := isPreconnected_Ioi.prod isPreconnected_Ioi
  have h2 : edge = (fun p : ℝ × ℝ => (p.1, √p.2 / p.1)) '' (Ioi (0 : ℝ) ×ˢ Ioi (1 / 3 : ℝ)) := by
    ext x
    constructor
    · rintro ⟨h, h', h3⟩
      refine ⟨(x.1, (x.2 * x.1) ^ 2), ⟨h, ?_⟩, Prod.ext rfl ?_⟩
      · show 1 / 3 < (x.2 * x.1) ^ 2; rw [mul_pow]; linarith
      · show √((x.2 * x.1) ^ 2) / x.1 = x.2
        rw [Real.sqrt_sq (by positivity), mul_div_cancel_right₀ _ h.ne']
    · rintro ⟨p, ⟨h, h3⟩, rfl⟩
      have h : 0 < p.1 := h
      have h3 : 1 / 3 < p.2 := h3
      have h4 : 0 < p.2 := by linarith
      refine ⟨h, div_pos (Real.sqrt_pos.2 h4) h, ?_⟩
      show 1 < 3 * (√p.2 / p.1) ^ 2 * p.1 ^ 2
      rw [div_pow, Real.sq_sqrt h4.le, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 h.ne')]; linarith
  rw [h2]
  refine h1.image _ (ContinuousOn.prodMk continuousOn_fst (ContinuousOn.div (by fun_prop) continuousOn_fst fun p hp => (show 0 < p.1 from hp.1).ne'))

/-- The change of an entropy that is fed by what is lost inside, `T dS = −dM − V dρ`, `T = −F′/4π`. -/
def lost (x : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ := (-slope x)⁻¹ • (-dMass x - vol x • dRho x)

theorem lost_eq {x : ℝ × ℝ} (hx : x ∈ edge) : lost x = dQuarter x := by
  have hs := (slope_neg hx).ne
  rw [lost, first_law hx.1, show -(slope x • dQuarter x - vol x • dRho x) - vol x • dRho x = (-slope x) • dQuarter x by module, smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 hs), one_smul]

/-- **The entropy of the universe's horizon is forced**: `T dS = −dM − V dρ` exactly if `S` is a quarter of the area and one number. -/
theorem entropy_forced (S : ℝ × ℝ → ℝ) : (∀ x ∈ edge, HasFDerivAt S (lost x) x) ↔ ∃ C : ℝ, ∀ x ∈ edge, S x = quarter x + C := by
  constructor
  · intro h
    have hd : ∀ x ∈ edge, HasFDerivAt (fun y => S y - quarter y) (0 : ℝ × ℝ →L[ℝ] ℝ) x := fun x hx => by
      have := (h x hx).sub (quarter_hasFDerivAt x)
      rwa [lost_eq hx, sub_self] at this
    obtain ⟨C, hC⟩ := edge_open.exists_is_const_of_fderiv_eq_zero edge_preconnected (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) fun x hx => (hd x hx).fderiv
    exact ⟨C, fun x hx => by have := hC x hx; linarith⟩
  · rintro ⟨C, hC⟩ x hx
    rw [lost_eq hx]
    refine ((quarter_hasFDerivAt x).add_const C).congr_of_eventuallyEq ?_
    filter_upwards [edge_open.mem_nhds hx] with y hy using hC y hy

/-- **With the scaling of an area it is a quarter of the area.** -/
theorem entropy_quarter {S : ℝ × ℝ → ℝ} (h : ∀ x ∈ edge, HasFDerivAt S (lost x) x) {c : ℝ} (hc : 1 < c) (hs : ∀ x ∈ edge, S (c * x.1, x.2 / c) = c ^ 2 * S x) : ∀ x ∈ edge, S x = quarter x := by
  obtain ⟨C, hC⟩ := (entropy_forced S).1 h
  intro x hx
  have c0 : 0 < c := by linarith
  have hy : ((c * x.1, x.2 / c) : ℝ × ℝ) ∈ edge := by
    refine ⟨mul_pos c0 hx.1, div_pos hx.2.1 c0, ?_⟩
    have e : 3 * (x.2 / c) ^ 2 * (c * x.1) ^ 2 = 3 * x.2 ^ 2 * x.1 ^ 2 := by field_simp
    show 1 < 3 * (x.2 / c) ^ 2 * (c * x.1) ^ 2
    rw [e]; exact hx.2.2
  have h1 := hs x hx
  rw [hC x hx, hC _ hy] at h1
  simp only [quarter] at h1
  have h2 : (c ^ 2 - 1) * C = 0 := by linear_combination -h1
  have h3 : c ^ 2 - 1 ≠ 0 := by nlinarith
  rw [hC x hx, (mul_eq_zero.1 h2).resolve_left h3, add_zero]

/-! ## Empty space -/

/-- **Empty space is one of these**: no mass, `T = H/2π`, `A/4 = π/H²`. -/
theorem empty_is_inside {H : ℝ} (hH : 0 < H) : ((1 / H, H) : ℝ × ℝ) ∈ edge ∧ mass (1 / H, H) = 0 ∧ -slope (1 / H, H) = H / (2 * π) ∧ quarter (1 / H, H) = π / H ^ 2 := by
  have hp := pi_pos
  have h0 : 0 < 1 / H := by positivity
  refine ⟨⟨h0, hH, ?_⟩, ?_, ?_, ?_⟩
  · show 1 < 3 * H ^ 2 * (1 / H) ^ 2
    have : 3 * H ^ 2 * (1 / H) ^ 2 = 3 := by field_simp
    rw [this]; norm_num
  · simp only [mass]; field_simp; ring
  · rw [slope_eq h0]; field_simp; ring
  · simp only [quarter]; field_simp

/-- **The law of empty space**: as `H` changes, `T dS = −V dρ`, and this is twice the change of the vacuum's energy inside, `ρV = 1/2H`. -/
theorem deSitter_law {H : ℝ} (hH : 0 < H) : HasDerivAt (fun h => π / h ^ 2) (-2 * π / H ^ 3) H ∧ HasDerivAt (fun h => rho (1 / h, h)) (3 * H / (4 * π)) H ∧ HasDerivAt (fun h => rho (1 / h, h) * vol (1 / h, h)) (-1 / (2 * H ^ 2)) H ∧
    H / (2 * π) * (-2 * π / H ^ 3) = -(vol (1 / H, H) * (3 * H / (4 * π))) ∧ H / (2 * π) * (-2 * π / H ^ 3) = 2 * (-1 / (2 * H ^ 2)) := by
  have hp := pi_pos
  have h0 := hH.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ((hasDerivAt_const H π).fun_div (hasDerivAt_pow 2 H) (pow_ne_zero 2 h0)).congr_deriv ?_
    push_cast; field_simp; ring
  · refine (((hasDerivAt_pow 2 H).const_mul 3).div_const (8 * π)).congr_deriv ?_
    push_cast; field_simp; ring
  · have e : (fun h => rho (1 / h, h) * vol (1 / h, h)) =ᶠ[𝓝 H] fun h => 1 / (2 * h) := by
      filter_upwards [lt_mem_nhds hH] with h hh
      simp only [rho, vol]; field_simp; try ring
    refine (((hasDerivAt_const H (1 : ℝ)).fun_div ((hasDerivAt_id' H).const_mul 2) (by positivity)).congr_of_eventuallyEq e).congr_deriv ?_
    field_simp; try ring
  · simp only [vol]; field_simp; try ring
  · field_simp

/-- **The law of empty space fixes its entropy**: `T dS = −V dρ` for all `H > 0` exactly if `S = π/H² + C`. -/
theorem deSitter_forced (S : ℝ → ℝ) : (∀ H > 0, ∃ S', HasDerivAt S S' H ∧ H / (2 * π) * S' = -(vol (1 / H, H) * (3 * H / (4 * π)))) ↔ ∃ C, ∀ H > 0, S H = π / H ^ 2 + C := by
  have hp := pi_pos
  constructor
  · intro h
    have hd : ∀ H ∈ Ioi (0 : ℝ), HasDerivAt (fun h => S h - π / h ^ 2) 0 H := fun H hH => by
      have hH : 0 < H := hH
      obtain ⟨S', d, e⟩ := h H hH
      obtain ⟨d', -, -, e', -⟩ := deSitter_law hH
      have : S' = -2 * π / H ^ 3 := mul_left_cancel₀ (by positivity : H / (2 * π) ≠ 0) (e.trans e'.symm)
      exact (d.sub d').congr_deriv (by rw [this, sub_self])
    refine ⟨S 1 - π / 1 ^ 2, fun H hH => ?_⟩
    have := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (fun H hH => (hd H hH).differentiableAt.differentiableWithinAt) (fun H hH => (hd H hH).deriv) (show H ∈ Ioi (0 : ℝ) from hH) (show (1 : ℝ) ∈ Ioi (0 : ℝ) from Set.mem_Ioi.2 one_pos)
    linarith
  · rintro ⟨C, hC⟩ H hH
    obtain ⟨d', -, -, e', -⟩ := deSitter_law hH
    refine ⟨_, (d'.add_const C).congr_of_eventuallyEq ?_, e'⟩
    filter_upwards [lt_mem_nhds hH] with h hh using hC h hh

/-! ## A hole in the universe -/

section
variable {M H r₁ r₂ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) (e1 : F4 M H r₁ = 0) (e2 : F4 M H r₂ = 0) (hH : 0 < H)
include h1 h12 e1 e2 hH

/-- **The two entropies and what is missing**: `S₁ + S₂ + π r₁ r₂ = π/H²`. -/
theorem two_entropies : quarter (r₁, H) + quarter (r₂, H) + π * (r₁ * r₂) = π / H ^ 2 := by
  obtain ⟨a, -⟩ := radii h1 h12 e1 e2
  rw [eq_div_iff (by positivity)]
  simp only [quarter]; linear_combination π * a

/-- **Empty space has the most.** -/
theorem empty_is_most : quarter (r₁, H) + quarter (r₂, H) < π / H ^ 2 := by
  have := two_entropies h1 h12 e1 e2 hH
  have := mul_pos pi_pos (mul_pos h1 (h1.trans h12))
  linarith

/-- **A larger hole costs more**: at a fixed `H` the sum of the two entropies falls as the mass grows. -/
theorem hole_costs {M' s₁ s₂ : ℝ} (k1 : 0 < s₁) (k12 : s₁ < s₂) (f1 : F4 M' H s₁ = 0) (f2 : F4 M' H s₂ = 0) (hM : M < M') :
    quarter (s₁, H) + quarter (s₂, H) < quarter (r₁, H) + quarter (r₂, H) := by
  have a := two_entropies h1 h12 e1 e2 hH
  have b := two_entropies k1 k12 f1 f2 hH
  obtain ⟨a1, a2⟩ := radii h1 h12 e1 e2
  obtain ⟨b1, b2⟩ := radii k1 k12 f1 f2
  have h2 := h1.trans h12
  have k2 := k1.trans k12
  have hh : 0 < H ^ 2 := by positivity
  suffices r₁ * r₂ < s₁ * s₂ by have := mul_lt_mul_of_pos_left this pi_pos; linarith
  by_contra hle
  have hle := not_lt.1 hle
  have sq : (s₁ + s₂) ^ 2 ≤ (r₁ + r₂) ^ 2 := by
    have : H ^ 2 * (s₁ + s₂) ^ 2 ≤ H ^ 2 * (r₁ + r₂) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hle hh.le]
    exact le_of_mul_le_mul_left this hh
  have hs : s₁ + s₂ ≤ r₁ + r₂ := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 sq
  have := mul_le_mul_of_nonneg_left (mul_le_mul hle hs (by positivity) (by positivity)) hh.le
  linarith

end

end RH.OneConstant

#print axioms RH.OneConstant.mass_hasFDerivAt
#print axioms RH.OneConstant.rho_hasFDerivAt
#print axioms RH.OneConstant.first_law
#print axioms RH.OneConstant.edge_temperature
#print axioms RH.OneConstant.entropy_forced
#print axioms RH.OneConstant.entropy_quarter
#print axioms RH.OneConstant.empty_is_inside
#print axioms RH.OneConstant.deSitter_law
#print axioms RH.OneConstant.deSitter_forced
#print axioms RH.OneConstant.two_entropies
#print axioms RH.OneConstant.empty_is_most
#print axioms RH.OneConstant.hole_costs
