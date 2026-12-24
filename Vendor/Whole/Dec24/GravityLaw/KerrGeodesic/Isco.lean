import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.Schwarzschild
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The innermost stable circular orbit of Schwarzschild is at `6M`

`StableOrbit M r₀ L`: every equatorial geodesic of a body of unit mass that at one parameter is close to the circle of radius `r₀`, in
radius, radial velocity and angular momentum, stays close to it in radius at every parameter of its interval. The circular orbit at `r₀`
is stable exactly when `r₀ > 6M` (`stable_iff`). For `r₀ > 6M` the potential has a strict minimum there and `ṙ² + V = E²` keeps the body
near; for `3M < r₀ ≤ 6M` a geodesic that starts at `r₀` with radial velocity as small as wanted and falls through a fixed distance is
constructed (`exists_plunge`). The set of radii of stable circular orbits is `(6M, ∞)` (`stable_radii`), so its infimum is `6M`
(`isco`).

On the proof path: a radius of the record's orbit list derived from the geodesic equation of the metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrGeodesic

open Real Matrix Filter Topology RH.QueensKerr RH.GravityLaw.Horizon Set

variable {M : ℝ}

/-- The circle of radius `r₀` and angular momentum `L` is stable: equatorial geodesics of a body of unit mass that start near it, in
radius, radial velocity and angular momentum, stay near it in radius. -/
def StableOrbit (M r₀ L : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (γ : ℝ → Coord 4) (S : Set ℝ), EqMotion M γ S → ∀ t₀ ∈ S,
    |γ t₀ 1 - r₀| < δ → |vel γ t₀ 1| < δ → |angMomZ M 0 γ t₀ - L| < δ → ∀ t ∈ S, |γ t 1 - r₀| < ε

theorem continuousAt_Veff {r : ℝ} (hr : r ≠ 0) (L : ℝ) :
    ContinuousAt (fun x : ℝ × ℝ × ℝ => Veff M x.2.2 x.1) (r, 0, L) := by
  unfold Veff
  have h1 : ContinuousAt (fun x : ℝ × ℝ × ℝ => x.1) (r, 0, L) := by fun_prop
  have h2 : ContinuousAt (fun x : ℝ × ℝ × ℝ => x.2.2) (r, 0, L) := by fun_prop
  exact (continuousAt_const.sub (continuousAt_const.div h1 hr)).mul
    (continuousAt_const.add ((h2.pow 2).div (h1.pow 2) (pow_ne_zero 2 hr)))

/-- **Above `6M` the potential of the circular orbit has its strict minimum on `(6M, ∞)` at `r₀`.** -/
theorem Veff_lt (hM : 0 < M) {L r₀ r : ℝ} (h6 : 6 * M < r₀) (hr : 6 * M < r) (hne : r ≠ r₀)
    (hL : L ^ 2 * (r₀ - 3 * M) = M * r₀ ^ 2) : Veff M L r₀ < Veff M L r := by
  have h0 : 0 < r₀ := by linarith
  have h1 : 0 < r := by linarith
  have h2 : 0 < L ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg _) fun h => ?_
    rw [← h] at hL
    have : 0 < M * r₀ ^ 2 := by positivity
    linarith
  have h3 : 0 < (r - r₀) ^ 2 := by have := sub_ne_zero.2 hne; positivity
  have h4 : 0 < r * r₀ - 4 * M * r - 2 * M * r₀ := by nlinarith [mul_pos (sub_pos.2 h6) (sub_pos.2 hr)]
  have h5 := Veff_sub h0.ne' h1.ne' hL
  have h6 : 0 < Veff M L r - Veff M L r₀ := by rw [h5]; positivity
  linarith

/-- **At and below `6M` the potential of the circular orbit is no higher at any smaller radius.** -/
theorem Veff_le (hM : 0 < M) {L r₀ r : ℝ} (h0 : 0 < r₀) (h6 : r₀ ≤ 6 * M) (hr : 0 < r) (hle : r ≤ r₀)
    (hL : L ^ 2 * (r₀ - 3 * M) = M * r₀ ^ 2) : Veff M L r ≤ Veff M L r₀ := by
  have h4 : r * r₀ - 4 * M * r - 2 * M * r₀ ≤ 0 := by
    rcases le_total r₀ (4 * M) with h | h
    · nlinarith [mul_nonneg hr.le (sub_nonneg.2 h), mul_pos hM h0]
    · nlinarith [mul_le_mul_of_nonneg_right hle (sub_nonneg.2 h), mul_nonneg h0.le (sub_nonneg.2 h6)]
  have h5 := Veff_sub h0.ne' hr.ne' hL
  have h7 : Veff M L r - Veff M L r₀ ≤ 0 := by
    rw [h5]; exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h4) (by positivity)
  linarith

/-! ## Stability above `6M` -/

theorem stable_of_gt (hM : 0 < M) {r₀ L : ℝ} (h6 : 6 * M < r₀) (hL : L ^ 2 * (r₀ - 3 * M) = M * r₀ ^ 2) :
    StableOrbit M r₀ L := by
  intro ε hε
  have h0 : 0 < r₀ := by linarith
  set e := min (ε / 2) ((r₀ - 6 * M) / 2) with he
  have he0 : 0 < e := lt_min (by linarith) (by linarith)
  have he1 : e < ε := (min_le_left _ _).trans_lt (by linarith)
  have he2 : e < r₀ - 6 * M := (min_le_right _ _).trans_lt (by linarith)
  have wall : ∀ x : ℝ, 6 * M < x → x ≠ r₀ →
      ∀ᶠ y : ℝ × ℝ × ℝ in 𝓝 (r₀, 0, L), y.2.1 ^ 2 + Veff M y.2.2 y.1 < Veff M y.2.2 x := by
    intro x hx hne
    have hx0 : x ≠ 0 := by intro h; linarith
    have c1 : ContinuousAt (fun y : ℝ × ℝ × ℝ => y.2.1 ^ 2 + Veff M y.2.2 y.1) (r₀, 0, L) :=
      ContinuousAt.add (by fun_prop) (continuousAt_Veff h0.ne' L)
    have c2 : ContinuousAt (fun y : ℝ × ℝ × ℝ => Veff M y.2.2 x) (r₀, 0, L) := by unfold Veff; fun_prop
    exact c1.eventually_lt c2 (by simpa using Veff_lt hM h6 hx hne hL)
  have hw := (wall (r₀ + e) (by linarith) (by intro h; linarith)).and (wall (r₀ - e) (by linarith) (by intro h; linarith))
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 hw
  refine ⟨min δ e, lt_min hδ he0, fun γ S hγ t₀ ht₀ h1 h2 h3 t ht => ?_⟩
  have hd : dist (γ t₀ 1, vel γ t₀ 1, angMomZ M 0 γ t₀) (r₀, 0, L) < δ := by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨h1.trans_le (min_le_left _ _), h2.trans_le (min_le_left _ _), h3.trans_le (min_le_left _ _)⟩
  obtain ⟨w1, w2⟩ := H hd
  simp only at w1 w2
  have h1e : |γ t₀ 1 - r₀| < e := h1.trans_le (min_le_right _ _)
  have hcont : ContinuousOn (fun u => γ u 1) S := fun u hu => ((hγ.twice u hu).1 1).continuousAt.continuousWithinAt
  have hdom : ∀ u ∈ S, γ u ∈ kerrDomain M 0 := fun u hu => hγ.mem_domain hM hu
  have E0 := hγ.energy_equation hM ht₀
  have never : ∀ u ∈ S, ∀ x, γ u 1 = x →
      ¬ vel γ t₀ 1 ^ 2 + Veff M (angMomZ M 0 γ t₀) (γ t₀ 1) < Veff M (angMomZ M 0 γ t₀) x := by
    intro u hu x hx hlt
    have E1 := hγ.energy_equation hM hu
    rw [angMomZ_const hγ.isOpen hγ.conn hdom hγ.twice hγ.geod hu ht₀,
      energy_const hγ.isOpen hγ.conn hdom hγ.twice hγ.geod hu ht₀, hx] at E1
    nlinarith [sq_nonneg (vel γ u 1)]
  by_contra hn
  push Not at hn
  have h1e' := abs_lt.1 h1e
  rcases le_abs.1 hn with h | h
  · obtain ⟨u, hu, hux⟩ := hγ.conn.intermediate_value ht₀ ht hcont
      (show r₀ + e ∈ Icc (γ t₀ 1) (γ t 1) from ⟨by linarith, by linarith⟩)
    exact never u hu _ hux w1
  · obtain ⟨u, hu, hux⟩ := hγ.conn.intermediate_value ht ht₀ hcont
      (show r₀ - e ∈ Icc (γ t 1) (γ t₀ 1) from ⟨by linarith, by linarith⟩)
    exact never u hu _ hux w2

/-! ## The plunging geodesic at and below `6M` -/

/-- A continuous function on an open interval has a primitive there. -/
theorem exists_primitive {f : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hc : J.OrdConnected) (hf : ContinuousOn f J) {x₀ : ℝ}
    (hx₀ : x₀ ∈ J) : ∃ F : ℝ → ℝ, F x₀ = 0 ∧ ∀ x ∈ J, HasStrictDerivAt F (f x) x :=
  ⟨fun x => ∫ u in x₀..x, f u, by simp, fun x hx => intervalIntegral.integral_hasStrictDerivAt_right
    ((hf.mono (hc.uIcc_subset hx₀ hx)).intervalIntegrable) (hf.stronglyMeasurableAtFilter hJ x hx)
    (hf.continuousAt (hJ.mem_nhds hx))⟩

/-- **Motion along a line with a prescribed positive speed**: for `v > 0` continuous on an open interval `J` there are an open interval of
parameters `S ∋ 0` and `ρ : S → J` onto `J` with `ρ(0) = x₀` and `ρ̇ = −v(ρ)`. -/
theorem exists_flow {v : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J) (hc : J.OrdConnected) (hv : ContinuousOn v J)
    (hpos : ∀ x ∈ J, 0 < v x) {x₀ : ℝ} (hx₀ : x₀ ∈ J) :
    ∃ (S : Set ℝ) (ρ : ℝ → ℝ), IsOpen S ∧ IsPreconnected S ∧ (0 : ℝ) ∈ S ∧ ρ 0 = x₀ ∧ (∀ s ∈ S, ρ s ∈ J) ∧
      (∀ x ∈ J, ∃ s ∈ S, ρ s = x) ∧ ∀ s ∈ S, HasDerivAt ρ (-v (ρ s)) s := by
  have hf : ContinuousOn (fun x => -(v x)⁻¹) J := (hv.inv₀ fun x hx => (hpos x hx).ne').neg
  obtain ⟨T, hT0, hT⟩ := exists_primitive hJ hc hf hx₀
  have hcv : Convex ℝ J := hc.convex
  have hTc : ContinuousOn T J := fun x hx => (hT x hx).hasDerivAt.continuousAt.continuousWithinAt
  have hanti : StrictAntiOn T J := by
    refine strictAntiOn_of_deriv_neg hcv hTc fun x hx => ?_
    rw [hJ.interior_eq] at hx
    rw [(hT x hx).hasDerivAt.deriv]
    exact neg_neg_of_pos (inv_pos.2 (hpos x hx))
  have hne : ∀ x ∈ J, -(v x)⁻¹ ≠ 0 := fun x hx => neg_ne_zero.2 (inv_ne_zero (hpos x hx).ne')
  have hleft : ∀ x ∈ J, Function.invFunOn T J (T x) = x := fun x hx => hanti.injOn.leftInvOn_invFunOn hx
  refine ⟨T '' J, Function.invFunOn T J, ?_, hc.isPreconnected.image T hTc, ⟨x₀, hx₀, hT0⟩, by rw [← hT0]; exact hleft x₀ hx₀,
    ?_, fun x hx => ⟨T x, mem_image_of_mem T hx, hleft x hx⟩, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    rw [← (hT x hx).map_nhds_eq (hne x hx)]
    exact image_mem_map (hJ.mem_nhds hx)
  · rintro _ ⟨x, hx, rfl⟩
    rw [hleft x hx]; exact hx
  · rintro _ ⟨x, hx, rfl⟩
    have h := (hT x hx).to_local_left_inverse (hne x hx) (eventually_of_mem (hJ.mem_nhds hx) hleft)
    rw [hleft x hx]
    refine h.hasDerivAt.congr_deriv ?_
    rw [inv_neg, inv_inv]

theorem hasDerivAt_Veff (M L : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (Veff M L) (2 * M / r ^ 2 * (1 + L ^ 2 / r ^ 2) - (1 - 2 * M / r) * (2 * L ^ 2 / r ^ 3)) r := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - 2 * M / x) (2 * M / r ^ 2) r :=
    (((hasDerivAt_const r (2 * M)).div (hasDerivAt_id r) hr).const_sub 1).congr_deriv (by simp; ring)
  have h2 : HasDerivAt (fun x : ℝ => 1 + L ^ 2 / x ^ 2) (-(2 * L ^ 2 / r ^ 3)) r :=
    (((hasDerivAt_const r (L ^ 2)).div ((hasDerivAt_id r).pow 2) (pow_ne_zero 2 hr)).const_add 1).congr_deriv
      (by simp; field_simp)
  exact (h1.mul h2).congr_deriv (by ring)

/-- **The infalling geodesics**: if `V_L < E²` on an open interval `J` outside `r = 2M`, `x₀ ∈ J` and `E`, `L` are given, there is an
equatorial geodesic of a body of unit mass with angular momentum `L` that starts at `x₀` with radial velocity `−√(E² − V_L(x₀))` and
passes through every radius of `J`. -/
theorem exists_infall (hM : 0 < M) (E L : ℝ) {J : Set ℝ} (hJ : IsOpen J) (hc : J.OrdConnected) (hout : ∀ x ∈ J, 2 * M < x)
    (hV : ∀ x ∈ J, Veff M L x < E ^ 2) {x₀ : ℝ} (hx₀ : x₀ ∈ J) :
    ∃ (γ : ℝ → Coord 4) (S : Set ℝ), EqMotion M γ S ∧ (0 : ℝ) ∈ S ∧ γ 0 1 = x₀ ∧ vel γ 0 1 = -√(E ^ 2 - Veff M L x₀) ∧
      (∀ s ∈ S, angMomZ M 0 γ s = L) ∧ ∀ x ∈ J, ∃ s ∈ S, γ s 1 = x := by
  set v : ℝ → ℝ := fun x => √(E ^ 2 - Veff M L x) with hvd
  have h0 : ∀ x ∈ J, 0 < x := fun x hx => by linarith [hout x hx]
  have hpos : ∀ x ∈ J, 0 < v x := fun x hx => Real.sqrt_pos.2 (by linarith [hV x hx])
  have hv2 : ∀ x ∈ J, v x ^ 2 = E ^ 2 - Veff M L x := fun x hx => Real.sq_sqrt (by linarith [hV x hx])
  have hvd' : ∀ x ∈ J, HasDerivAt v (-(2 * M / x ^ 2 * (1 + L ^ 2 / x ^ 2) - (1 - 2 * M / x) * (2 * L ^ 2 / x ^ 3)) /
      (2 * v x)) x := fun x hx =>
    ((hasDerivAt_Veff M L (h0 x hx).ne').const_sub (E ^ 2)).sqrt (by linarith [hV x hx] : 0 < E ^ 2 - Veff M L x).ne'
  have hvc : ContinuousOn v J := fun x hx => (hvd' x hx).continuousAt.continuousWithinAt
  obtain ⟨S, ρ, hSo, hSc, hS0, hρ0, hρJ, hρs, hρ⟩ := exists_flow hJ hc hvc hpos hx₀
  have hfne : ∀ x ∈ J, 1 - 2 * M / x ≠ 0 := fun x hx => by
    have : 2 * M / x < 1 := by rw [div_lt_one (h0 x hx)]; exact hout x hx
    intro h; linarith
  have hfd : ∀ x ∈ J, HasDerivAt (fun x : ℝ => 1 - 2 * M / x) (2 * M / x ^ 2) x := fun x hx =>
    (((hasDerivAt_const x (2 * M)).div (hasDerivAt_id x) (h0 x hx).ne').const_sub 1).congr_deriv (by simp; ring)
  have cA : ContinuousOn (fun x => -(E / (1 - 2 * M / x) / v x)) J := fun x hx =>
    ((((continuousAt_const.div (hfd x hx).continuousAt (hfne x hx)).div (hvd' x hx).continuousAt
      (hpos x hx).ne')).neg).continuousWithinAt
  have cB : ContinuousOn (fun x => -(L / x ^ 2 / v x)) J := fun x hx =>
    ((((continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 (h0 x hx).ne')).div (hvd' x hx).continuousAt
      (hpos x hx).ne')).neg).continuousWithinAt
  obtain ⟨A, -, hA⟩ := exists_primitive hJ hc cA hx₀
  obtain ⟨B, -, hB⟩ := exists_primitive hJ hc cB hx₀
  set γ : ℝ → Coord 4 := fun s => ![A (ρ s), ρ s, π / 2, B (ρ s)] with hγ
  set u : ℝ → Coord 4 := fun x => ![E / (1 - 2 * M / x), -v x, 0, L / x ^ 2] with hu
  have hd : ∀ s ∈ S, ∀ i, HasDerivAt (fun w => γ w i) (u (ρ s) i) s := by
    intro s hs i
    have hx := hρJ s hs
    have hvp := (hpos _ hx).ne'
    fin_cases i
    · exact ((hA _ hx).hasDerivAt.comp s (hρ s hs)).congr_deriv (by simp only [hu]; simp; field_simp)
    · exact hρ s hs
    · exact hasDerivAt_const s (π / 2)
    · exact ((hB _ hx).hasDerivAt.comp s (hρ s hs)).congr_deriv (by simp only [hu]; simp; field_simp)
  have hvel : ∀ s ∈ S, vel γ s = u (ρ s) := fun s hs => funext fun i => (hd s hs i).deriv
  have hvelE : ∀ s ∈ S, ∀ᶠ w in 𝓝 s, vel γ w = u (ρ w) := fun s hs => eventually_of_mem (hSo.mem_nhds hs) hvel
  have hdv : ∀ s ∈ S, HasDerivAt (fun w => v (ρ w)) _ s := fun s hs => (hvd' _ (hρJ s hs)).comp s (hρ s hs)
  have hdf : ∀ s ∈ S, HasDerivAt (fun w => 1 - 2 * M / ρ w) _ s := fun s hs => (hfd _ (hρJ s hs)).comp s (hρ s hs)
  have hT : ∀ s ∈ S, TwiceDiffAt γ s := by
    intro s hs
    have hx := hρJ s hs
    refine ⟨fun i => (hd s hs i).differentiableAt, fun i => ?_⟩
    have e : (fun w => vel γ w i) =ᶠ[𝓝 s] fun w => u (ρ w) i := (hvelE s hs).mono fun w hw => congrFun hw i
    refine DifferentiableAt.congr_of_eventuallyEq ?_ e
    fin_cases i
    · exact ((hasDerivAt_const s E).div (hdf s hs) (hfne _ hx)).differentiableAt
    · exact (hdv s hs).neg.differentiableAt
    · exact differentiableAt_const _
    · exact ((hasDerivAt_const s L).div ((hρ s hs).pow 2) (pow_ne_zero 2 (h0 _ hx).ne')).differentiableAt
  have hs1 : ∀ s, sin (γ s 2) = 1 := fun s => by simp [hγ]
  have hdom : ∀ s ∈ S, γ s ∈ kerrDomain M 0 := fun s hs =>
    mem_domain_zero hM (hout _ (hρJ s hs)) (by rw [hs1]; exact one_ne_zero)
  have hmom : ∀ s ∈ S, mom (kerrBL M 0) γ s = ![-E, -v (ρ s) / (1 - 2 * M / ρ s), 0, L] := by
    intro s hs
    have hx := hρJ s hs
    have h1 := (h0 _ hx).ne'
    have h2 : ρ s - 2 * M ≠ 0 := by have := hout _ hx; intro h; linarith
    have h3 : 1 - 2 * M / ρ s = (ρ s - 2 * M) / ρ s := by field_simp
    have e1 : γ s 1 = ρ s := rfl
    rw [mom, hvel s hs, mom_BL (hdom s hs).1, hs1, e1, Sig_zero, Del_zero, fW_zero, fX_zero]
    simp only [hu, h3]
    ext i
    fin_cases i <;> simp <;> field_simp
  refine ⟨γ, S, ⟨hSo, hSc, hT, fun s hs => ?_, fun s _ => rfl, fun s hs => hout _ (hρJ s hs), fun s hs => ?_⟩, hS0, hρ0, ?_,
    fun s hs => ?_, hρs⟩
  · rw [isGeodesicAt_iff_momentum (regular_BL (hdom s hs)) (hT s hs)]
    have hx := hρJ s hs
    have hme : ∀ l, (fun w => mom (kerrBL M 0) γ w l) =ᶠ[𝓝 s]
        fun w => (![-E, -v (ρ w) / (1 - 2 * M / ρ w), 0, L] : Coord 4) l := fun l =>
      eventually_of_mem (hSo.mem_nhds hs) fun w hw => congrFun (hmom w hw) l
    intro l
    refine HasDerivAt.congr_of_eventuallyEq ?_ (hme l)
    fin_cases l
    · exact (hasDerivAt_const s (-E)).congr_deriv (by simp only [Fin.zero_eta]; rw [force_BL_t, mul_zero])
    · refine ((hdv s hs).neg.div (hdf s hs) (hfne _ hx)).congr_deriv ?_
      simp only [Fin.mk_one]
      have e1 : γ s 1 = ρ s := rfl
      rw [force_zero hM (hout _ hx) (by rw [hs1]; exact one_ne_zero), hvel s hs, hs1, e1]
      simp only [hu, Pi.neg_apply]
      have h1 := (h0 _ hx).ne'
      have h2 : ρ s - 2 * M ≠ 0 := by have := hout _ hx; intro h; linarith
      have h3 : 1 - 2 * M / ρ s = (ρ s - 2 * M) / ρ s := by field_simp
      have h4 := (hpos _ hx).ne'
      have h5 := hv2 _ hx
      unfold Veff at h5
      rw [h3] at h5 ⊢
      simp
      generalize v (ρ s) = w at *
      generalize ρ s = r at *
      have h6 : E ^ 2 = w ^ 2 + (r - 2 * M) / r * (1 + L ^ 2 / r ^ 2) := by linarith
      field_simp
      field_simp at h6
      linear_combination M * h6
    · refine (hasDerivAt_const s (0 : ℝ)).congr_deriv ?_
      simp only [Fin.reduceFinMk]
      have e2 : γ s 2 = π / 2 := rfl
      rw [force_BL_θ (hdom s hs), e2, fBθ_equator]; simp
    · exact (hasDerivAt_const s L).congr_deriv (by simp only [Fin.reduceFinMk]; rw [force_BL_φ, mul_zero])
  · have hx := hρJ s hs
    have e1 : γ s 1 = ρ s := rfl
    rw [massSq, quad_zero hM (hout _ hx), hvel s hs, hs1, e1]
    have h1 := (h0 _ hx).ne'
    have h5 := hv2 _ hx
    unfold Veff at h5
    simp only [hu]
    have h3 := hfne _ hx
    generalize 1 - 2 * M / ρ s = f at *
    simp
    rw [h5]
    field_simp
    ring
  · rw [hvel 0 hS0, hρ0]; rfl
  · rw [angMomZ_eq_mom, hmom s hs]; rfl

/-- **The plunge**: at a circular orbit with `r₀ ≤ 6M`, for every `δ > 0` there is an equatorial geodesic of a body of unit mass with the
same angular momentum that starts at `r₀` with radial velocity below `δ` and passes through every radius between `2M` and `r₀`. -/
theorem exists_plunge (hM : 0 < M) {r₀ L : ℝ} (hr : 2 * M < r₀) (h6 : r₀ ≤ 6 * M)
    (hL : L ^ 2 * (r₀ - 3 * M) = M * r₀ ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (γ : ℝ → Coord 4) (S : Set ℝ), EqMotion M γ S ∧ (0 : ℝ) ∈ S ∧ γ 0 1 = r₀ ∧ |vel γ 0 1| < δ ∧
      angMomZ M 0 γ 0 = L ∧ ∀ x, 2 * M < x → x ≤ r₀ → ∃ s ∈ S, γ s 1 = x := by
  have h0 : 0 < r₀ := by linarith
  have hV0 : 0 ≤ Veff M L r₀ := by
    have : 2 * M / r₀ < 1 := by rw [div_lt_one h0]; exact hr
    exact mul_nonneg (by linarith) (by positivity)
  set η := (δ / 2) ^ 2 with hη
  have hη0 : 0 < η := by positivity
  have hE : √(Veff M L r₀ + η) ^ 2 = Veff M L r₀ + η := Real.sq_sqrt (by positivity)
  have hnear : ∀ᶠ x in 𝓝 r₀, Veff M L x < Veff M L r₀ + η :=
    (hasDerivAt_Veff M L h0.ne').continuousAt.eventually_lt continuousAt_const (by linarith)
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 (nhdsWithin_le_nhds hnear)
  have hV : ∀ x ∈ Ioo (2 * M) b, Veff M L x < √(Veff M L r₀ + η) ^ 2 := by
    intro x hx
    rw [hE]
    rcases le_total x r₀ with h | h
    · linarith [Veff_le hM h0 h6 (by linarith [hx.1]) h hL]
    · exact hb' ⟨h, hx.2⟩
  obtain ⟨γ, S, h1, h2, h3, h4, h5, h7⟩ := exists_infall hM (√(Veff M L r₀ + η)) L isOpen_Ioo ordConnected_Ioo
    (fun x hx => hx.1) hV (show r₀ ∈ Ioo (2 * M) b from ⟨hr, hb⟩)
  refine ⟨γ, S, h1, h2, h3, ?_, h5 0 h2, fun x hx hx' => h7 x ⟨hx, hx'.trans_lt hb⟩⟩
  rw [h4, hE, add_sub_cancel_left, hη, Real.sqrt_sq (by positivity), abs_neg, abs_of_pos (by positivity)]
  linarith

theorem not_stable_of_le (hM : 0 < M) {r₀ L : ℝ} (hr : 2 * M < r₀) (h6 : r₀ ≤ 6 * M)
    (hL : L ^ 2 * (r₀ - 3 * M) = M * r₀ ^ 2) : ¬ StableOrbit M r₀ L := by
  intro H
  obtain ⟨δ, hδ, h⟩ := H ((r₀ - 2 * M) / 2) (by linarith)
  obtain ⟨γ, S, h1, h2, h3, h4, h5, h7⟩ := exists_plunge hM hr h6 hL hδ
  obtain ⟨s, hs, hx⟩ := h7 ((r₀ + 2 * M) / 2) (by linarith) (by linarith)
  have := h γ S h1 0 h2 (by rw [h3]; simpa using hδ) h4 (by rw [h5]; simpa using hδ) s hs
  rw [hx, abs_lt] at this
  linarith [this.1]

/-! ## The innermost stable circular orbit -/

/-- **A circular orbit of matter outside `r = 2M` is stable exactly when `r₀ > 6M`.** -/
theorem stable_iff (hM : 0 < M) {r₀ L : ℝ} (hr : 2 * M < r₀) (hc : IsCircularOrbit M r₀ L) :
    StableOrbit M r₀ L ↔ 6 * M < r₀ := by
  have hL := ((circular_iff hM hr).1 hc).2
  refine ⟨fun h => ?_, fun h => stable_of_gt hM h hL⟩
  by_contra hn
  exact not_stable_of_le hM hr (not_lt.1 hn) hL h

/-- **The radii of the stable circular orbits of matter are `(6M, ∞)`.** -/
theorem stable_radii (hM : 0 < M) :
    {r₀ | 2 * M < r₀ ∧ ∃ L, IsCircularOrbit M r₀ L ∧ StableOrbit M r₀ L} = Ioi (6 * M) := by
  ext r₀
  constructor
  · rintro ⟨h1, L, h2, h3⟩; exact (stable_iff hM h1 h2).1 h3
  · intro h
    have h' : 6 * M < r₀ := h
    obtain ⟨L, hL⟩ := exists_circular hM (show 3 * M < r₀ by linarith)
    exact ⟨by linarith, L, hL, (stable_iff hM (by linarith) hL).2 h'⟩

/-- **The innermost stable circular orbit is at `6M`**: `6M` is the infimum of the radii of stable circular orbits; the circular orbit at
`6M` itself exists, with `L² = 12 M²`, and is not stable. -/
theorem isco (hM : 0 < M) :
    IsGLB {r₀ | 2 * M < r₀ ∧ ∃ L, IsCircularOrbit M r₀ L ∧ StableOrbit M r₀ L} (6 * M) ∧
      ∀ L, (IsCircularOrbit M (6 * M) L ↔ L ^ 2 = 12 * M ^ 2) ∧ (IsCircularOrbit M (6 * M) L → ¬ StableOrbit M (6 * M) L) := by
  refine ⟨by rw [stable_radii hM]; exact isGLB_Ioi, fun L => ⟨?_, fun h h1 => ?_⟩⟩
  · rw [circular_iff hM (by linarith)]
    refine ⟨fun h => ?_, fun h => ⟨by linarith, by linear_combination 3 * M * h⟩⟩
    apply mul_right_cancel₀ (show 3 * M ≠ 0 by positivity)
    linear_combination h.2
  · exact lt_irrefl _ ((stable_iff hM (by linarith) h).1 h1)

end RH.GravityLaw.KerrGeodesic
