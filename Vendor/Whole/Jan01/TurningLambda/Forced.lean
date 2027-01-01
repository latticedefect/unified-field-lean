import Vendor.Whole.Jan01.TurningLambda.Hole

/-!
# Nothing else turns with `Λ`

**In plain words.** Leave the two functions of the turning metric free and ask for Einstein's equation. Then the radius cannot know about the angle, so the equation splits, and what is left is a handful of numbers.

* **`forced`**: on any stretch of radii `r > 0` and any stretch of angles, `R_kj = 3k g_kj` holds exactly when `Q = −kr⁴ + εr² − 2Mr + a²f` and `P = −ka²c⁴ − εc² + nc + f` for four numbers `ε, M, n, f`.
* **`forced_closed`**: if the sphere closes at both poles (`P → 0` as `c → ±1`) then `n = 0` and `ε = f − ka²`: `P = (1 − c²)(f + ka²c²)`, `Q = (r² + a²)(f − kr²) − 2Mr`. With `f = 1` that is `turning M a k` (`forced_is_hole`).

**What it teaches.** The mass is a constant of integration, and so is the twist `n` (the number `N` of the tree's `kerrNUT`, here up to a factor); `Λ` is not, it is in the equation. This is `RH.DeSitterHole.lapse_forced` with spin.

**Triviality check.** It is a theorem inside one family of metrics, those of the form `turn a Q P`. It does not say that every turning hole has this form; that would be a uniqueness theorem for holes, and with `Λ > 0` none is in the tree. The number `f > 0` is a change of units; that is not proved here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TurningLambda

open RH.GravityLaw RH.GravityLaw.KerrVacuum Filter
open scoped Topology

/-- A function whose second derivative is zero on an interval is a line. -/
theorem line_of_second {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I) {F F1 : ℝ → ℝ} (h1 : ∀ x ∈ I, HasDerivAt F (F1 x) x) (h2 : ∀ x ∈ I, HasDerivAt F1 0 x) : ∃ m b : ℝ, ∀ x ∈ I, F x = m * x + b := by
  obtain ⟨m, hm⟩ := hI.exists_is_const_of_deriv_eq_zero hc (fun x hx => (h2 x hx).differentiableAt.differentiableWithinAt) fun x hx => (h2 x hx).deriv
  have h3 : ∀ x ∈ I, HasDerivAt (fun y => F y - m * y) 0 x := fun x hx => by
    refine ((h1 x hx).fun_sub ((hasDerivAt_id' x).const_mul m)).congr_deriv ?_
    rw [hm x hx]; ring
  obtain ⟨b, hb⟩ := hI.exists_is_const_of_deriv_eq_zero hc (fun x hx => (h3 x hx).differentiableAt.differentiableWithinAt) fun x hx => (h3 x hx).deriv
  exact ⟨m, b, fun x hx => by have := hb x hx; linarith⟩

variable {a k : ℝ} {Q P : ℝ → ℝ} {I J : Set ℝ}

/-- The derivatives of a quartic near a point where a function equals it. -/
theorem quartic {h : ℝ → ℝ} {p4 p2 p1 p0 x : ℝ} (he : h =ᶠ[𝓝 x] fun y => p4 * y ^ 4 + p2 * y ^ 2 + p1 * y + p0) :
    ContDiffAt ℝ 2 h x ∧ deriv h x = 4 * p4 * x ^ 3 + 2 * p2 * x + p1 ∧ deriv (deriv h) x = 12 * p4 * x ^ 2 + 2 * p2 := by
  have d1 : ∀ y, HasDerivAt (fun y => p4 * y ^ 4 + p2 * y ^ 2 + p1 * y + p0) (4 * p4 * y ^ 3 + 2 * p2 * y + p1) y := fun y => by
    refine ((((hasDerivAt_pow 4 y).const_mul p4).fun_add ((hasDerivAt_pow 2 y).const_mul p2)).fun_add ((hasDerivAt_id' y).const_mul p1)).add_const p0 |>.congr_deriv ?_
    norm_num; ring
  have d2 : HasDerivAt (fun y => 4 * p4 * y ^ 3 + 2 * p2 * y + p1) (12 * p4 * x ^ 2 + 2 * p2) x := by
    refine ((((hasDerivAt_pow 3 x).const_mul (4 * p4)).fun_add ((hasDerivAt_id' x).const_mul (2 * p2))).add_const p1).congr_deriv ?_
    norm_num; ring
  refine ⟨ContDiffAt.congr_of_eventuallyEq (by fun_prop) he, by rw [he.deriv_eq]; exact (d1 x).deriv, ?_⟩
  have e : deriv h =ᶠ[𝓝 x] fun y => 4 * p4 * y ^ 3 + 2 * p2 * y + p1 := he.deriv.trans (Eventually.of_forall fun y => (d1 y).deriv)
  rw [e.deriv_eq]; exact d2.deriv

/-- **Einstein's equation fixes both functions**, up to four numbers. -/
theorem forced (hI : IsOpen I) (cI : IsPreconnected I) (nI : I.Nonempty) (hJ : IsOpen J) (cJ : IsPreconnected J) (nJ : J.Nonempty) (pos : ∀ r ∈ I, 0 < r) (sQ : ∀ r ∈ I, ContDiffAt ℝ 2 Q r) (sP : ∀ c ∈ J, ContDiffAt ℝ 2 P c)
    (Q0 : ∀ r ∈ I, Q r ≠ 0) (P0 : ∀ c ∈ J, P c ≠ 0) :
    IsEinstein (turn a Q P) (3 * k) {q | q 1 ∈ I ∧ q 2 ∈ J} ↔
      ∃ ε M n f : ℝ, (∀ r ∈ I, Q r = -k * r ^ 4 + ε * r ^ 2 - 2 * M * r + a ^ 2 * f) ∧ ∀ c ∈ J, P c = -k * a ^ 2 * c ^ 4 - ε * c ^ 2 + n * c + f := by
  have dom : ∀ q : Coord 4, q 1 ∈ I → q 2 ∈ J → q ∈ turnDomain a Q P := fun q h1 h2 => ⟨by have := pos _ h1; unfold Sg; positivity, Q0 _ h1, P0 _ h2⟩
  constructor
  · intro h
    have key : ∀ r ∈ I, ∀ c ∈ J, (r * deriv Q r - a ^ 2 * c * deriv P c - (Q r - a ^ 2 * P c) - (r ^ 2 + a ^ 2 * c ^ 2) * deriv (deriv Q) r / 2 = 3 * k * (r ^ 2 + a ^ 2 * c ^ 2) ^ 2) ∧
        deriv (deriv Q) r + deriv (deriv P) c = -(12 * k) * (r ^ 2 + a ^ 2 * c ^ 2) := fun r hr c hc => by
      have hq := dom ![0, r, c, 0] hr hc
      obtain ⟨e1, e2⟩ := (einstein_at_iff hq (sQ r hr) (sP c hc) (3 * k)).1 fun i j => h _ ⟨hr, hc⟩ i j
      have S0 : Sg a ![0, r, c, 0] ≠ 0 := hq.1
      rw [alpha, div_eq_iff (pow_ne_zero 2 S0)] at e1
      rw [beta, div_eq_iff (pow_ne_zero 2 S0)] at e2
      have hS : Sg a ![0, r, c, 0] = r ^ 2 + a ^ 2 * c ^ 2 := rfl
      rw [hS] at e1 e2 S0
      simp only [Matrix.cons_val_one, Matrix.cons_val] at e1 e2
      refine ⟨e1, mul_left_cancel₀ S0 ?_⟩
      linear_combination -2 * e1 - 2 * e2
    obtain ⟨r₀, hr₀⟩ := nI
    obtain ⟨c₀, hc₀⟩ := nJ
    obtain ⟨ε, hε⟩ : ∃ ε, 2 * ε = deriv (deriv Q) r₀ + 12 * k * r₀ ^ 2 := ⟨(deriv (deriv Q) r₀ + 12 * k * r₀ ^ 2) / 2, by ring⟩
    have hP2 : ∀ c ∈ J, deriv (deriv P) c = -(12 * k * a ^ 2) * c ^ 2 - 2 * ε := fun c hc => by have := (key r₀ hr₀ c hc).2; linear_combination this + hε
    have hQ2 : ∀ r ∈ I, deriv (deriv Q) r = -(12 * k) * r ^ 2 + 2 * ε := fun r hr => by have := (key r hr c₀ hc₀).2; linear_combination this - hP2 c₀ hc₀
    obtain ⟨m, e, hm⟩ := line_of_second hI cI (F := fun r => Q r + k * r ^ 4 - ε * r ^ 2) (F1 := fun r => deriv Q r + 4 * k * r ^ 3 - 2 * ε * r)
      (fun r hr => (((second (sQ r hr)).1.fun_add ((hasDerivAt_pow 4 r).const_mul k)).fun_sub ((hasDerivAt_pow 2 r).const_mul ε)).congr_deriv (by norm_num; ring))
      (fun r hr => (((second (sQ r hr)).2.fun_add ((hasDerivAt_pow 3 r).const_mul (4 * k))).fun_sub ((hasDerivAt_id' r).const_mul (2 * ε))).congr_deriv (by rw [hQ2 r hr]; norm_num; ring))
    obtain ⟨n, f, hn⟩ := line_of_second hJ cJ (F := fun c => P c + k * a ^ 2 * c ^ 4 + ε * c ^ 2) (F1 := fun c => deriv P c + 4 * (k * a ^ 2) * c ^ 3 + 2 * ε * c)
      (fun c hc => (((second (sP c hc)).1.fun_add ((hasDerivAt_pow 4 c).const_mul (k * a ^ 2))).fun_add ((hasDerivAt_pow 2 c).const_mul ε)).congr_deriv (by norm_num; ring))
      (fun c hc => (((second (sP c hc)).2.fun_add ((hasDerivAt_pow 3 c).const_mul (4 * (k * a ^ 2)))).fun_add ((hasDerivAt_id' c).const_mul (2 * ε))).congr_deriv (by rw [hP2 c hc]; norm_num; ring))
    have eQ : ∀ r ∈ I, Q r = -k * r ^ 4 + ε * r ^ 2 + m * r + e := fun r hr => by have := hm r hr; linarith
    have eP : ∀ c ∈ J, P c = -(k * a ^ 2) * c ^ 4 + -ε * c ^ 2 + n * c + f := fun c hc => by have := hn c hc; linarith
    have hef : e = a ^ 2 * f := by
      have h1 := (key r₀ hr₀ c₀ hc₀).1
      obtain ⟨-, q1, q2⟩ := quartic (h := Q) (x := r₀) (mem_of_superset (hI.mem_nhds hr₀) eQ)
      obtain ⟨-, p1, -⟩ := quartic (h := P) (x := c₀) (mem_of_superset (hJ.mem_nhds hc₀) eP)
      rw [q1, q2, p1, eQ r₀ hr₀, eP c₀ hc₀] at h1
      linear_combination -h1
    exact ⟨ε, -m / 2, n, f, fun r hr => by rw [eQ r hr, hef]; ring, fun c hc => by rw [eP c hc]; ring⟩
  · rintro ⟨ε, M, n, f, hQ, hP⟩ q ⟨h1, h2⟩
    have hq := dom q h1 h2
    obtain ⟨s, q1, q2⟩ := quartic (h := Q) (x := q 1) (p4 := -k) (p2 := ε) (p1 := -2 * M) (p0 := a ^ 2 * f) (mem_of_superset (hI.mem_nhds h1) fun r hr => by show Q r = _; rw [hQ r hr]; ring)
    obtain ⟨t, p1, p2⟩ := quartic (h := P) (x := q 2) (p4 := -k * a ^ 2) (p2 := -ε) (p1 := n) (p0 := f) (mem_of_superset (hJ.mem_nhds h2) fun r hr => by show P r = _; rw [hP r hr]; ring)
    have S0 : Sg a q ≠ 0 := hq.1
    refine (einstein_at_iff hq s t _).2 ⟨?_, ?_⟩
    · rw [alpha, q1, q2, p1, hQ _ h1, hP _ h2, div_eq_iff (pow_ne_zero 2 S0), Sg]; ring
    · rw [beta, q1, p2, p1, hQ _ h1, hP _ h2, div_eq_iff (pow_ne_zero 2 S0), Sg]; ring

/-- **If the sphere closes at both poles, only the mass is left**, and a change of units `f`. -/
theorem forced_closed (hI : IsOpen I) (cI : IsPreconnected I) (nI : I.Nonempty) (pos : ∀ r ∈ I, 0 < r) (sQ : ∀ r ∈ I, ContDiffAt ℝ 2 Q r) (sP : ∀ c ∈ Set.Ioo (-1 : ℝ) 1, ContDiffAt ℝ 2 P c)
    (Q0 : ∀ r ∈ I, Q r ≠ 0) (P0 : ∀ c ∈ Set.Ioo (-1 : ℝ) 1, P c ≠ 0) (north : Tendsto P (𝓝[<] 1) (𝓝 0)) (south : Tendsto P (𝓝[>] (-1)) (𝓝 0))
    (h : IsEinstein (turn a Q P) (3 * k) {q | q 1 ∈ I ∧ q 2 ∈ Set.Ioo (-1 : ℝ) 1}) :
    ∃ M f : ℝ, (∀ r ∈ I, Q r = (r ^ 2 + a ^ 2) * (f - k * r ^ 2) - 2 * M * r) ∧ ∀ c ∈ Set.Ioo (-1 : ℝ) 1, P c = (1 - c ^ 2) * (f + k * a ^ 2 * c ^ 2) := by
  obtain ⟨ε, M, n, f, hQ, hP⟩ := (forced hI cI nI isOpen_Ioo isPreconnected_Ioo ⟨0, by norm_num, by norm_num⟩ pos sQ sP Q0 P0).1 h
  have cont : Continuous fun c : ℝ => -k * a ^ 2 * c ^ 4 - ε * c ^ 2 + n * c + f := by fun_prop
  have e1 : -k * a ^ 2 * (1 : ℝ) ^ 4 - ε * 1 ^ 2 + n * 1 + f = 0 := by
    refine tendsto_nhds_unique ((cont.tendsto 1).mono_left nhdsWithin_le_nhds) (north.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with c hc using hP c hc
  have e2 : -k * a ^ 2 * (-1 : ℝ) ^ 4 - ε * (-1) ^ 2 + n * (-1) + f = 0 := by
    refine tendsto_nhds_unique ((cont.tendsto (-1)).mono_left nhdsWithin_le_nhds) (south.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (-1 : ℝ) < 1 by norm_num)] with c hc using hP c hc
  have hn : n = 0 := by linear_combination (e1 - e2) / 2
  have hε : ε = f - k * a ^ 2 := by linear_combination -(e1 + e2) / 2
  exact ⟨M, f, fun r hr => by rw [hQ r hr, hε]; ring, fun c hc => by rw [hP c hc, hε, hn]; ring⟩

/-- With `f = 1` these are the functions of the turning hole. -/
theorem forced_is_hole (M a k : ℝ) : (fun r => (r ^ 2 + a ^ 2) * (1 - k * r ^ 2) - 2 * M * r) = QL M a k ∧ (fun c => (1 - c ^ 2) * (1 + k * a ^ 2 * c ^ 2)) = PL a k := ⟨rfl, rfl⟩

end RH.TurningLambda
