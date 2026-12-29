import Mathlib

/-!
# The scale factor over complex time, and when gluing it by `a ↦ −a` is twisted

Tom, 2026-12-28: "where is the twisting ?", then "Prove it" (the torus glued by the sheet swap is twisted exactly for `|3κ| < 2`).

In the units `λ = r = 1`, up to a real rescaling of time, Boyle and Turok's Friedmann equation is `a'² = a⁴ − K a² + 1`
(`RH.AeonCurve.Epoch`). Here `a` is a meromorphic function of complex conformal time with the bang at `0`:
`a(0) = 0`, `a'(0) = 1` (`IsAeon K a`).

* `Shift a ε ω`: moving time by `ω` multiplies `a` by `ε`. `ε = 1` is a period, `ε = −1` performs the sheet swap `a ↦ −a`.
* `glued a`: the `ω` that do one or the other. `ℂ/glued a` is the time torus with its two sheets made one.
* `Twisted a`: some `ω` in it has a real part that is not in it. Then `ℂ/glued a` is not a rectangle with opposite sides glued
  straight: the gluing carries half a turn of the other circle (`glued_eq_add_of_not_twisted` is the untwisted case).

**The argument.** It uses the equation and nothing about elliptic functions.
* `IsAeon.same`: there is one solution. So a zero of `a` is a shift (`shift_of_zero`), and a pole `x` is a crossover,
  `a(z + x) a(z) = ±1` (`inv_of_pole`).
* `two_le_of_swap`: if a real `2ρ` performs the swap, `a` is even about `ρ`, so `a'(ρ) = 0` and `v⁴ − K v² + 1 = 0` for the real number
  `v = a(ρ)`: `K ≥ 2`.
* `le_two_of_pole`: if `a` has a pole at a real `ρ`, then half way there `a(ρ/2)² = 1`, and `a'(ρ/2)² = 2 − K` is the square of a real number: `K ≤ 2`.
* `IsAeon.rot`: `−i a(iz)` solves the equation of `−K`. So imaginary time says the same with `−K`.
* **`twisted_iff`**: if some shift performs the swap and `K² ≠ 4`, then `Twisted a ↔ K² < 4`.
* **`swap_real_iff`**, **`swap_imag_iff`**: ordinary time alone performs the swap exactly for `K > 2` (the universe that recollapses), imaginary time
  alone exactly for `K < −2`, and for `K² < 4` neither does.
* **`half_loops`**: for `K² < 4` the swap is half a period along time and half a period along imaginary time, both at once.

That a solution exists, that its periods are a lattice and that some shift performs the swap is `Existence.lean`; the theorem for `λ, κ, r` and for
Einstein's equations is `TwistedTime.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwistedTime

open Complex Filter Topology
open scoped ComplexConjugate

/-! ## 1. Functions up to isolated points -/

/-- `f` and `g` agree off isolated points. -/
def Same (f g : ℂ → ℂ) : Prop := ∀ x, f =ᶠ[𝓝[≠] x] g

theorem Same.refl (f : ℂ → ℂ) : Same f f := fun _ => EventuallyEq.rfl
theorem Same.symm {f g : ℂ → ℂ} (h : Same f g) : Same g f := fun x => (h x).symm
theorem Same.trans {f g k : ℂ → ℂ} (h : Same f g) (h' : Same g k) : Same f k := fun x => (h x).trans (h' x)

theorem Same.map {f g : ℂ → ℂ} (h : Same f g) (φ : ℂ → ℂ) : Same (fun z => φ (f z)) fun z => φ (g z) :=
  fun x => (h x).mono fun _ hz => congrArg φ hz

theorem tendsto_punctured {φ : ℂ → ℂ} (hc : Continuous φ) (hi : Function.Injective φ) (x : ℂ) :
    Tendsto φ (𝓝[≠] x) (𝓝[≠] (φ x)) :=
  tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto x).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun _ hz => hi.ne hz⟩

theorem Same.comp {f g : ℂ → ℂ} (h : Same f g) {φ : ℂ → ℂ} (hc : Continuous φ) (hi : Function.Injective φ) :
    Same (fun z => f (φ z)) fun z => g (φ z) :=
  fun x => (tendsto_punctured hc hi x).eventually (h (φ x))

theorem Same.add {f g : ℂ → ℂ} (h : Same f g) (c : ℂ) : Same (fun z => f (z + c)) fun z => g (z + c) :=
  h.comp (continuous_id.add continuous_const) (add_left_injective c)

theorem Same.neg {f g : ℂ → ℂ} (h : Same f g) : Same (fun z => f (-z)) fun z => g (-z) :=
  h.comp continuous_neg neg_injective

theorem Same.deriv {f g : ℂ → ℂ} (h : Same f g) : Same (deriv f) (deriv g) := fun x => (h x).nhdsNE_deriv

theorem Same.tendsto {f g : ℂ → ℂ} (h : Same f g) {x : ℂ} {l : Filter ℂ} (hf : Tendsto f (𝓝[≠] x) l) :
    Tendsto g (𝓝[≠] x) l := hf.congr' (h x)

theorem ne_punctured (x c : ℂ) : ∀ᶠ z in 𝓝[≠] x, z ≠ c := by
  by_cases h : x = c
  · subst h; exact eventually_mem_nhdsWithin
  · exact eventually_nhdsWithin_of_eventually_nhds (isOpen_ne.mem_nhds h)

theorem lim_add {f : ℂ → ℂ} {x : ℂ} {l : Filter ℂ} (c : ℂ) (hf : Tendsto f (𝓝[≠] x) l) :
    Tendsto (fun z => f (z + c)) (𝓝[≠] (x - c)) l := by
  have h := tendsto_punctured (φ := fun z => z + c) (by fun_prop) (add_left_injective c) (x - c)
  rw [sub_add_cancel] at h
  exact hf.comp h

theorem lim_neg {f : ℂ → ℂ} {x : ℂ} {l : Filter ℂ} (hf : Tendsto f (𝓝[≠] x) l) :
    Tendsto (fun z => f (-z)) (𝓝[≠] (-x)) l := by
  have := tendsto_punctured continuous_neg neg_injective (-x)
  rw [neg_neg] at this
  exact hf.comp this

/-- A meromorphic function with a finite limit at `x` is an analytic function near `x`, off `x`. -/
theorem exists_patch {f : ℂ → ℂ} {x v : ℂ} (hm : MeromorphicAt f x) (hv : Tendsto f (𝓝[≠] x) (𝓝 v)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ g x = v ∧ f =ᶠ[𝓝[≠] x] g := by
  have h : f =ᶠ[𝓝[≠] x] Function.update f x v :=
    eventually_nhdsWithin_of_forall fun z hz => (Function.update_of_ne hz v f).symm
  exact ⟨_, (hm.congr h).analyticAt (continuousAt_update_same.2 hv), Function.update_self x v f, h⟩

/-- A meromorphic function has a finite limit at `x`, or its reciprocal tends to `0`. -/
theorem limit_or_pole {f : ℂ → ℂ} {x : ℂ} (hm : MeromorphicAt f x) :
    (∃ v, Tendsto f (𝓝[≠] x) (𝓝 v)) ∨ Tendsto (fun z => (f z)⁻¹) (𝓝[≠] x) (𝓝 0) := by
  rcases lt_or_ge (meromorphicOrderAt f x) 0 with h | h
  · exact Or.inr (tendsto_inv₀_cobounded.comp ((tendsto_cobounded_iff_meromorphicOrderAt_neg hm).2 h))
  · exact Or.inl ((tendsto_nhds_iff_meromorphicOrderAt_nonneg hm).2 h)

/-! ## 2. The scale factor over complex time -/

/-- `f` solves Friedmann's equation `f'² = f⁴ − K f² + 1` off isolated points. -/
def Friedmann (K : ℂ) (f : ℂ → ℂ) : Prop := ∀ x, ∀ᶠ z in 𝓝[≠] x, deriv f z ^ 2 = f z ^ 4 - K * f z ^ 2 + 1

/-- **The scale factor of the universe of curvature `K` over complex conformal time**: a meromorphic function with the bang at `0`,
`a(0) = 0`, `a'(0) = 1`, solving `a'² = a⁴ − K a² + 1`. -/
structure IsAeon (K : ℂ) (a : ℂ → ℂ) : Prop where
  mero : ∀ x, MeromorphicAt a x
  analytic : AnalyticAt ℂ a 0
  bang : a 0 = 0
  rate : deriv a 0 = 1
  friedmann : Friedmann K a

variable {K : ℂ} {a b f : ℂ → ℂ}

theorem Friedmann.congr (h : Friedmann K f) {g : ℂ → ℂ} (hg : Same f g) : Friedmann K g := fun x => by
  filter_upwards [h x, hg x, hg.deriv x] with z h1 h2 h3
  rw [← h2, ← h3, h1]

theorem Friedmann.add (h : Friedmann K f) (c : ℂ) : Friedmann K fun z => f (z + c) := fun x => by
  filter_upwards [(tendsto_punctured (continuous_id.add (continuous_const (y := c))) (add_left_injective c) x).eventually (h (x + c))]
    with z hz
  rw [deriv_comp_add_const]
  exact hz

theorem Friedmann.neg (h : Friedmann K f) : Friedmann K fun z => f (-z) := fun x => by
  filter_upwards [(tendsto_punctured continuous_neg neg_injective x).eventually (h (-x))] with z hz
  rw [deriv_comp_neg, neg_sq]
  exact hz

theorem Friedmann.smul (h : Friedmann K f) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) : Friedmann K fun z => ε * f z := fun x => by
  filter_upwards [h x] with z hz
  rw [deriv_const_mul_field]
  rcases hε with rfl | rfl
  · simpa using hz
  · linear_combination hz

/-- Friedmann's equation at a point where the solution has a finite limit. -/
theorem Friedmann.at_limit (h : Friedmann K f) {x v : ℂ} (hm : MeromorphicAt f x) (hv : Tendsto f (𝓝[≠] x) (𝓝 v)) :
    ∃ d, Tendsto (deriv f) (𝓝[≠] x) (𝓝 d) ∧ d ^ 2 = v ^ 4 - K * v ^ 2 + 1 := by
  obtain ⟨g, hg, hgx, hfg⟩ := exists_patch hm hv
  have h1 : Tendsto (deriv f) (𝓝[≠] x) (𝓝 (deriv g x)) :=
    (hg.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hfg.nhdsNE_deriv.symm
  refine ⟨_, h1, tendsto_nhds_unique ((h1.pow 2).congr' (h x)) ?_⟩
  exact ((hv.pow 4).sub ((hv.pow 2).const_mul K)).add_const 1

namespace IsAeon

/-! ### One solution -/

theorem same_near (ha : IsAeon K a) (hb : IsAeon K b) : (fun z => a z - b z) =ᶠ[𝓝 0] fun _ => 0 := by
  set h : ℂ → ℂ := fun z => a z - b z with hh
  have han : AnalyticAt ℂ h 0 := ha.analytic.sub hb.analytic
  set s : ℂ → ℂ := fun z => deriv a z + deriv b z with hs
  set q : ℂ → ℂ := fun z => (a z + b z) * (a z ^ 2 + b z ^ 2 - K) with hq
  have hsan : AnalyticAt ℂ s 0 := ha.analytic.deriv.add hb.analytic.deriv
  have hqan : AnalyticAt ℂ q 0 :=
    (ha.analytic.add hb.analytic).mul (((ha.analytic.pow 2).add (hb.analytic.pow 2)).sub analyticAt_const)
  have key : (deriv h * s) =ᶠ[𝓝[≠] 0] (h * q) := by
    filter_upwards [ha.friedmann 0, hb.friedmann 0, ha.analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      hb.analytic.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with z h1 h2 h3 h4
    have hd : deriv h z = deriv a z - deriv b z := deriv_sub h3.differentiableAt h4.differentiableAt
    show deriv h z * s z = h z * q z
    rw [hd]
    simp only [hs, hq, hh]
    linear_combination h1 - h2
  have key' : (deriv h * s) =ᶠ[𝓝 0] (h * q) :=
    ((han.deriv.mul hsan).frequently_eq_iff_eventually_eq (han.mul hqan)).1 key.frequently
  have h0 : h 0 = 0 := by simp [hh, ha.bang, hb.bang]
  have hs0 : s 0 ≠ 0 := by simp only [hs, ha.rate, hb.rate]; norm_num
  have o1 : analyticOrderAt (deriv h) 0 + 1 = analyticOrderAt h 0 := by
    have := han.analyticOrderAt_deriv_add_one
    simpa [h0] using this
  have o2 := analyticOrderAt_congr key'
  rw [analyticOrderAt_mul han.deriv hsan, analyticOrderAt_mul han hqan, hsan.analyticOrderAt_eq_zero.2 hs0, add_zero] at o2
  refine analyticOrderAt_eq_top.1 ?_
  by_contra hne
  have hd : analyticOrderAt (deriv h) 0 ≠ ⊤ := by
    intro hd; rw [hd, top_add] at o1; exact hne o1.symm
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hd
  have hle : analyticOrderAt h 0 ≤ analyticOrderAt (deriv h) 0 := o2 ▸ le_self_add
  rw [← o1, ← hn] at hle
  have : n + 1 ≤ n := by exact_mod_cast hle
  omega

/-- A meromorphic function that vanishes near `0` vanishes off isolated points. -/
theorem _root_.RH.TwistedTime.same_zero {g : ℂ → ℂ} (hg : ∀ x, MeromorphicAt g x) (h : g =ᶠ[𝓝[≠] 0] fun _ => 0) :
    Same g fun _ => 0 := by
  intro x
  by_contra hx
  have hx' : meromorphicOrderAt g x ≠ ⊤ := fun h' => hx (meromorphicOrderAt_eq_top_iff.1 h')
  exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (U := Set.univ) (fun y _ => hg y) isPreconnected_univ
    (Set.mem_univ x) (Set.mem_univ 0) hx' (meromorphicOrderAt_eq_top_iff.2 h)

/-- **There is one scale factor**: two solutions agree off isolated points. -/
theorem same (ha : IsAeon K a) (hb : IsAeon K b) : Same a b := fun x => by
  filter_upwards [same_zero (g := fun z => a z - b z) (fun y => (ha.mero y).sub (hb.mero y))
    ((ha.same_near hb).filter_mono nhdsWithin_le_nhds) x] with z hz
  exact sub_eq_zero.1 hz

/-- The scale factor is not zero off isolated points. -/
theorem ne_zero (ha : IsAeon K a) (x : ℂ) : ∀ᶠ z in 𝓝[≠] x, a z ≠ 0 := by
  refine (ha.mero x).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h => ?_
  have h1 : Same (fun z => a (z + x)) fun _ => 0 := by
    refine same_zero (fun y => (ha.mero (y + x)).comp_analyticAt (f := a) (g := fun z => z + x) (by fun_prop)) ?_
    have := lim_add (l := 𝓝[≠] x) x (tendsto_id (x := 𝓝[≠] x))
    rw [sub_self] at this
    exact this.eventually h
  have h2 : a =ᶠ[𝓝[≠] 0] fun _ => 0 := by
    have h3 := h1.add (-x) 0
    simpa using h3
  have h3 : a =ᶠ[𝓝 0] fun _ => 0 := (ha.analytic.frequently_eq_iff_eventually_eq analyticAt_const).1 h2.frequently
  have h4 := h3.deriv_eq
  rw [ha.rate, deriv_const] at h4
  exact one_ne_zero h4

/-- A finite limit and a pole exclude each other. -/
theorem not_both (ha : IsAeon K a) {x v : ℂ} (h1 : Tendsto a (𝓝[≠] x) (𝓝 v))
    (h2 : Tendsto (fun z => (a z)⁻¹) (𝓝[≠] x) (𝓝 0)) : False := by
  have h3 := h1.mul h2
  rw [mul_zero] at h3
  have h4 : (fun z => a z * (a z)⁻¹) =ᶠ[𝓝[≠] x] fun _ => 1 := by
    filter_upwards [ha.ne_zero x] with z hz using mul_inv_cancel₀ hz
  exact zero_ne_one (tendsto_nhds_unique (h3.congr' h4) tendsto_const_nhds)

/-! ### A zero is a shift, a pole is a crossover -/

/-- **A solution of the equation that vanishes at `0` is `a` or `−a`**, with the sign of its derivative there. -/
theorem exists_sign (ha : IsAeon K a) (hm : ∀ x, MeromorphicAt f x) (ho : Friedmann K f)
    (h0 : Tendsto f (𝓝[≠] 0) (𝓝 0)) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ Tendsto (deriv f) (𝓝[≠] 0) (𝓝 ε) ∧ Same f fun z => ε * a z := by
  obtain ⟨ε, hd, hε⟩ := ho.at_limit (hm 0) h0
  have hε' : ε = 1 ∨ ε = -1 := by
    have h1 : (ε - 1) * (ε + 1) = 0 := by linear_combination hε
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (sub_eq_zero.1 h2)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  have hεε : ε * ε = 1 := by rcases hε' with rfl | rfl <;> norm_num
  refine ⟨ε, hε', hd, ?_⟩
  obtain ⟨g, hg, hg0, hfg⟩ := exists_patch (hm 0) h0
  -- the solution `ε f` with its value at `0` filled in
  set b : ℂ → ℂ := Function.update (fun z => ε * f z) 0 0 with hb
  have hbf : Same (fun z => ε * f z) b := fun x => by
    filter_upwards [ne_punctured x 0] with z hz
    rw [hb, Function.update_of_ne hz]
  have hbg : b =ᶠ[𝓝 0] fun z => ε * g z := by
    have h1 : b =ᶠ[𝓝[≠] 0] fun z => ε * g z := (hbf 0).symm.trans (hfg.mono fun z hz => congrArg (ε * ·) hz)
    have h2 := eventually_nhdsWithin_iff.1 h1
    filter_upwards [h2] with z hz
    by_cases h : z = 0
    · subst h; simp [hb, hg0]
    · exact hz h
  have hB : IsAeon K b :=
    { mero := fun x => ((MeromorphicAt.const ε x).mul (hm x)).congr (hbf x)
      analytic := (analyticAt_const.mul hg).congr hbg.symm
      bang := by simp [hb]
      rate := by
        rw [hbg.deriv_eq, deriv_const_mul_field]
        have h1 : Tendsto (deriv f) (𝓝[≠] 0) (𝓝 (deriv g 0)) :=
          (hg.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hfg.nhdsNE_deriv.symm
        rw [tendsto_nhds_unique h1 hd, hεε]
      friedmann := (ho.smul hε').congr hbf }
  refine ((Same.refl f).trans ?_).trans (((hbf.trans (hB.same ha)).map (ε * ·)))
  intro x
  exact Eventually.of_forall fun z => by
    show f z = ε * (ε * f z)
    rw [← mul_assoc, hεε, one_mul]

/-- The scale factor is odd. -/
theorem odd (ha : IsAeon K a) : Same (fun z => a (-z)) fun z => -a z := by
  have h0 : Tendsto (fun z => a (-z)) (𝓝[≠] 0) (𝓝 0) := by
    have h := lim_neg (x := 0) (l := 𝓝 0) (f := a) (by
      have := ha.analytic.continuousAt.tendsto
      rw [ha.bang] at this
      exact this.mono_left nhdsWithin_le_nhds)
    rwa [neg_zero] at h
  obtain ⟨ε, -, hd, hs⟩ := ha.exists_sign (f := fun z => a (-z))
    (fun x => (ha.mero (-x)).comp_analyticAt (f := a) (g := fun z => -z) (by fun_prop)) ha.friedmann.neg h0
  have h1 : Tendsto (deriv fun z => a (-z)) (𝓝[≠] 0) (𝓝 (-1)) := by
    have h2 : Tendsto (fun z => -deriv a (-z)) (𝓝[≠] (-0)) (𝓝 (-1)) := by
      refine (lim_neg (x := 0) ?_).neg
      have := ha.analytic.deriv.continuousAt.tendsto
      rw [ha.rate] at this
      exact this.mono_left nhdsWithin_le_nhds
    rw [neg_zero] at h2
    refine h2.congr fun z => ?_
    rw [deriv_comp_neg]
  rw [tendsto_nhds_unique hd h1] at hs
  exact hs.trans fun x => Eventually.of_forall fun z => by simp

end IsAeon

/-- Moving time by `ω` multiplies `a` by `ε`. For `ε = 1` the number `ω` is a period, for `ε = −1` it performs the sheet swap. -/
def Shift (a : ℂ → ℂ) (ε ω : ℂ) : Prop := Same (fun z => a (z + ω)) fun z => ε * a z

/-- **The times that bring `a` back up to sign.** `ℂ` modulo the shifts with `ε = 1` is the time torus; `ℂ` modulo `glued a` is the torus with its two
sheets `a` and `−a` made one. -/
def glued (a : ℂ → ℂ) : Set ℂ := {ω | Shift a 1 ω ∨ Shift a (-1) ω}

/-- **The gluing is twisted**: some shift has a real part that is not a shift. -/
def Twisted (a : ℂ → ℂ) : Prop := ∃ ω ∈ glued a, ((ω.re : ℝ) : ℂ) ∉ glued a

theorem Shift.add {ε δ ω ν : ℂ} (h : Shift a ε ω) (h' : Shift a δ ν) : Shift a (ε * δ) (ω + ν) := by
  have h1 := Same.add h ν
  have h2 := h1.trans (h'.map (ε * ·))
  intro x
  filter_upwards [h2 x] with z hz
  rw [show z + (ω + ν) = z + ν + ω by ring, hz, mul_assoc]

theorem Shift.neg {ε ω : ℂ} (hε : ε * ε = 1) (h : Shift a ε ω) : Shift a ε (-ω) := by
  have h1 := Same.add h (-ω)
  intro x
  filter_upwards [h1 x] with z hz
  rw [neg_add_cancel_right] at hz
  rw [hz, ← mul_assoc, hε, one_mul]

theorem mem_glued_iff {ω : ℂ} : ω ∈ glued a ↔ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ Shift a ε ω :=
  ⟨fun h => h.elim (fun h => ⟨1, Or.inl rfl, h⟩) fun h => ⟨-1, Or.inr rfl, h⟩, fun ⟨_, hε, h⟩ => by
    rcases hε with rfl | rfl
    · exact Or.inl h
    · exact Or.inr h⟩

theorem sign_mul {ε δ : ℂ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1) : ε * δ = 1 ∨ ε * δ = -1 := by
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> simp

theorem glued_add {ω ν : ℂ} (h : ω ∈ glued a) (h' : ν ∈ glued a) : ω + ν ∈ glued a := by
  obtain ⟨ε, hε, h⟩ := mem_glued_iff.1 h
  obtain ⟨δ, hδ, h'⟩ := mem_glued_iff.1 h'
  exact mem_glued_iff.2 ⟨_, sign_mul hε hδ, h.add h'⟩

theorem glued_neg {ω : ℂ} (h : ω ∈ glued a) : -ω ∈ glued a := by
  obtain ⟨ε, hε, h⟩ := mem_glued_iff.1 h
  exact mem_glued_iff.2 ⟨ε, hε, h.neg (by rcases hε with rfl | rfl <;> norm_num)⟩

/-- When the gluing is not twisted, every shift is a real shift followed by an imaginary one: the glued torus is a rectangle with opposite sides glued
straight. -/
theorem glued_eq_add_of_not_twisted (h : ¬ Twisted a) {ω : ℂ} (hω : ω ∈ glued a) :
    ((ω.re : ℝ) : ℂ) ∈ glued a ∧ (ω.im : ℂ) * I ∈ glued a ∧ ((ω.re : ℝ) : ℂ) + (ω.im : ℂ) * I = ω := by
  have h1 : ((ω.re : ℝ) : ℂ) ∈ glued a := by
    by_contra h2; exact h ⟨ω, hω, h2⟩
  refine ⟨h1, ?_, re_add_im ω⟩
  have h2 := glued_add hω (glued_neg h1)
  rwa [show ω + -((ω.re : ℝ) : ℂ) = (ω.im : ℂ) * I by linear_combination -(re_add_im ω)] at h2

namespace IsAeon

theorem meroAdd (ha : IsAeon K a) (c x : ℂ) : MeromorphicAt (fun z => a (z + c)) x :=
  (ha.mero (x + c)).comp_analyticAt (f := a) (g := fun z => z + c) (by fun_prop)

/-- The sign of a shift is determined. -/
theorem not_one_and_neg (ha : IsAeon K a) {ω : ℂ} (h1 : Shift a 1 ω) (h2 : Shift a (-1) ω) : False := by
  have h3 := h1.symm.trans h2
  have h4 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), False := by
    filter_upwards [h3 0, ha.ne_zero 0] with z hz hz'
    exact hz' (self_eq_neg.1 (by simpa using hz))
  exact (h4.exists).elim fun _ h => h

/-- **A zero of the scale factor is a shift**, with the sign of the derivative there. -/
theorem shift_of_zero' (ha : IsAeon K a) {x : ℂ} (hx : Tendsto a (𝓝[≠] x) (𝓝 0)) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ Tendsto (deriv a) (𝓝[≠] x) (𝓝 ε) ∧ Shift a ε x := by
  have h0 : Tendsto (fun z => a (z + x)) (𝓝[≠] 0) (𝓝 0) := by
    have := lim_add x hx
    rwa [sub_self] at this
  obtain ⟨ε, hε, hd, hs⟩ := ha.exists_sign (f := fun z => a (z + x)) (ha.meroAdd x) (ha.friedmann.add x) h0
  refine ⟨ε, hε, ?_, hs⟩
  have h1 : (deriv fun z => a (z + x)) = fun z => deriv a (z + x) := by
    funext z; rw [deriv_comp_add_const]
  rw [h1] at hd
  have h2 := lim_add (-x) hd
  rw [zero_sub, neg_neg] at h2
  exact h2.congr fun z => by rw [neg_add_cancel_right]

theorem mem_glued_of_zero (ha : IsAeon K a) {x : ℂ} (hx : Tendsto a (𝓝[≠] x) (𝓝 0)) : x ∈ glued a := by
  obtain ⟨ε, hε, -, h⟩ := ha.shift_of_zero' hx
  exact mem_glued_iff.2 ⟨ε, hε, h⟩

/-- A shift is a zero of the scale factor. -/
theorem zero_of_shift (ha : IsAeon K a) {ε x : ℂ} (h : Shift a ε x) : Tendsto a (𝓝[≠] x) (𝓝 0) := by
  have h0 : Tendsto a (𝓝[≠] 0) (𝓝 0) := by
    have := ha.analytic.continuousAt.tendsto
    rw [ha.bang] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun z => ε * a z) (𝓝[≠] 0) (𝓝 0) := by simpa using h0.const_mul ε
  have h2 := lim_add (-x) (h.symm.tendsto h1)
  rw [zero_sub, neg_neg] at h2
  exact h2.congr fun z => by rw [neg_add_cancel_right]

/-- **A pole of the scale factor is a crossover**: `1/a(z + x) = ± a(z)`. -/
theorem inv_of_pole (ha : IsAeon K a) {x : ℂ} (hx : Tendsto (fun z => (a z)⁻¹) (𝓝[≠] x) (𝓝 0)) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ Same (fun z => (a (z + x))⁻¹) fun z => ε * a z := by
  have h0 : Tendsto (fun z => (a (z + x))⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    have := lim_add (f := fun z => (a z)⁻¹) x hx
    rwa [sub_self] at this
  have hF : Friedmann K fun z => (a (z + x))⁻¹ := by
    refine Friedmann.add (f := fun z => (a z)⁻¹) (fun y => ?_) x
    filter_upwards [ha.friedmann y, ha.ne_zero y, (ha.mero y).eventually_analyticAt] with z h1 h2 h3
    rw [deriv_fun_inv'' h3.differentiableAt h2, div_pow, neg_sq, h1]
    field_simp
    ring
  obtain ⟨ε, hε, -, hs⟩ := ha.exists_sign (fun y => (ha.meroAdd x y).inv) hF h0
  exact ⟨ε, hε, hs⟩

/-! ### Complex conjugation and imaginary time -/

/-- The conjugate of the scale factor of a real curvature is the scale factor. -/
theorem conj_same {K : ℝ} (ha : IsAeon K a) : Same (fun z => conj (a (conj z))) a := by
  have hd : (deriv fun z => conj (a (conj z))) = fun z => conj (deriv a (conj z)) :=
    deriv_conj_conj (f := a)
  have hc : ∀ x, Tendsto (fun z : ℂ => conj z) (𝓝[≠] x) (𝓝[≠] (conj x)) :=
    tendsto_punctured continuous_conj (starRingEnd ℂ).injective
  have key : ∀ {F : ℂ → ℂ} {x : ℂ}, AnalyticAt ℂ F (conj x) → AnalyticAt ℂ (fun z => conj (F (conj z))) x := by
    intro F x hF
    rw [analyticAt_iff_eventually_differentiableAt] at hF ⊢
    filter_upwards [(continuous_conj.tendsto x).eventually hF] with z hz
    exact differentiableAt_conj_conj_iff.2 hz
  refine IsAeon.same (K := K) ?_ ha
  refine ⟨fun x => ?_, key (by simpa using ha.analytic), by simp [ha.bang], by rw [hd]; simp [ha.rate], fun x => ?_⟩
  · obtain ⟨n, hn⟩ := ha.mero (conj x)
    refine ⟨n, (key hn).congr (Eventually.of_forall fun z => ?_)⟩
    simp
  · filter_upwards [(hc x).eventually (ha.friedmann (conj x))] with z hz
    rw [hd]
    have := congrArg conj hz
    simpa using this

/-- A finite value at a real time is real. -/
theorem real_of_real {K : ℝ} (ha : IsAeon K a) {x : ℝ} {v : ℂ} (hv : Tendsto a (𝓝[≠] (x : ℂ)) (𝓝 v)) : conj v = v := by
  have hc := tendsto_punctured (φ := fun z : ℂ => conj z) continuous_conj (starRingEnd ℂ).injective (x : ℂ)
  rw [conj_ofReal] at hc
  exact tendsto_nhds_unique (ha.conj_same.tendsto ((continuous_conj.tendsto v).comp (hv.comp hc))) hv

/-- So is a finite speed at a real time. -/
theorem real_deriv_of_real {K : ℝ} (ha : IsAeon K a) {x : ℝ} {d : ℂ} (hd : Tendsto (deriv a) (𝓝[≠] (x : ℂ)) (𝓝 d)) : conj d = d := by
  have hc := tendsto_punctured (φ := fun z : ℂ => conj z) continuous_conj (starRingEnd ℂ).injective (x : ℂ)
  rw [conj_ofReal] at hc
  have h := ha.conj_same.deriv
  rw [show (deriv fun z => conj (a (conj z))) = fun z => conj (deriv a (conj z)) from deriv_conj_conj (f := a)] at h
  exact tendsto_nhds_unique (h.tendsto ((continuous_conj.tendsto d).comp (hd.comp hc))) hd

/-- The conjugate of a shift is a shift with the same sign. -/
theorem shift_conj {K : ℝ} (ha : IsAeon K a) {ε ω : ℂ} (hε : ε = 1 ∨ ε = -1) (h : Shift a ε ω) : Shift a ε (conj ω) := by
  have h1 : Same (fun z => conj (a (conj z + ω))) fun z => conj (ε * a (conj z)) :=
    (h.comp continuous_conj (starRingEnd ℂ).injective).map conj
  have h2 := ha.conj_same.add (conj ω)
  intro x
  filter_upwards [h1 x, h2 x, ha.conj_same x] with z h3 h4 h5
  have hc : conj ε = ε := by rcases hε with rfl | rfl <;> simp
  rw [← h4, map_add, conj_conj, h3, map_mul, hc, h5]

/-- **Imaginary time**: `−i a(iz)` is the scale factor of the opposite curvature. -/
theorem rot (ha : IsAeon K a) : IsAeon (-K) fun z => -I * a (I * z) := by
  have hc : ∀ x, Tendsto (fun z : ℂ => I * z) (𝓝[≠] x) (𝓝[≠] (I * x)) :=
    tendsto_punctured (continuous_const.mul continuous_id) (mul_right_injective₀ I_ne_zero)
  have hd : ∀ z, deriv (fun z => -I * a (I * z)) z = deriv a (I * z) := fun z => by
    rw [deriv_const_mul_field, deriv_comp_mul_left, smul_eq_mul, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  refine ⟨fun x => ?_, ?_, by simp [ha.bang], by rw [hd]; simp [ha.rate], fun x => ?_⟩
  · exact (MeromorphicAt.const _ x).mul ((ha.mero (I * x)).comp_analyticAt (f := a) (g := fun z => I * z) (by fun_prop))
  · refine analyticAt_const.mul (AnalyticAt.comp (g := a) (f := fun z => I * z) ?_ (by fun_prop))
    simpa using ha.analytic
  · filter_upwards [(hc x).eventually (ha.friedmann (I * x))] with z hz
    rw [hd, hz, mul_pow, mul_pow, neg_pow, neg_pow I, I_sq, I_pow_four]
    ring

theorem shift_rot {ε : ℂ} {t : ℝ} (h : Shift a ε ((t : ℂ) * I)) : Shift (fun z => -I * a (I * z)) ε t := by
  have h1 := h.comp (φ := fun z => I * z) (continuous_const.mul continuous_id) (mul_right_injective₀ I_ne_zero)
  intro x
  filter_upwards [h1 x] with z hz
  rw [show I * (z + (t : ℂ)) = I * z + (t : ℂ) * I by ring, hz]
  ring

/-! ### Half way -/

/-- About half of a shift the scale factor is even or odd. -/
theorem reflect (ha : IsAeon K a) {ε ρ : ℂ} (h : Shift a ε (2 * ρ)) : Same (fun w => a (w + ρ)) fun w => -ε * a (-w + ρ) := by
  have h1 := Same.add h (-ρ)
  have h2 := (ha.odd.comp (φ := fun w => -w + ρ) (continuous_neg.add continuous_const) (by
    intro x y hxy; simpa using hxy))
  intro x
  filter_upwards [h1 x, h2 x] with w hw hw'
  have e1 : w + -ρ + 2 * ρ = w + ρ := by ring
  have e2 : -(-w + ρ) = w + -ρ := by ring
  rw [e1] at hw
  rw [e2] at hw'
  rw [hw, hw']; ring

/-- The two sides of a real point. -/
theorem lim_reflect {f : ℂ → ℂ} {ρ : ℂ} {l : Filter ℂ} (h : Tendsto f (𝓝[≠] ρ) l) :
    Tendsto (fun w => f (w + ρ)) (𝓝[≠] 0) l ∧ Tendsto (fun w => f (-w + ρ)) (𝓝[≠] 0) l := by
  have h1 := lim_add ρ h
  rw [sub_self] at h1
  have h2 := lim_neg h1
  rw [neg_zero] at h2
  exact ⟨h1, h2⟩

/-- **If a real time `2ρ` performs the sheet swap then `K ≥ 2`**: at `ρ` the universe turns. -/
theorem two_le_of_swap {K : ℝ} (ha : IsAeon K a) {ρ : ℝ} (h : Shift a (-1) (2 * (ρ : ℂ))) : 2 ≤ K := by
  have hr := ha.reflect h
  rcases limit_or_pole (ha.mero ρ) with ⟨v, hv⟩ | hp
  · obtain ⟨g, hg, hgv, hag⟩ := exists_patch (ha.mero ρ) hv
    -- the derivative vanishes at `ρ`
    have hev : (fun w => g (w + ρ)) =ᶠ[𝓝 0] fun w => g (-w + ρ) := by
      have h1 : (fun w => g (w + ρ)) =ᶠ[𝓝[≠] 0] fun w => g (-w + ρ) := by
        have h2 := (lim_reflect (f := fun z => z) (ρ := ρ) (l := 𝓝[≠] (ρ : ℂ)) tendsto_id)
        filter_upwards [hr 0, h2.1.eventually hag, h2.2.eventually hag] with w h3 h4 h5
        rw [← h4, ← h5, h3]; ring
      have h2 := eventually_nhdsWithin_iff.1 h1
      filter_upwards [h2] with w hw
      by_cases h : w = 0
      · subst h; simp
      · exact hw h
    have hd0 : deriv g ρ = 0 := by
      have h1 := hev.deriv_eq
      have h2 : deriv (fun w => g (-w + ρ)) 0 = -deriv g (-0 + ρ) := by
        have h3 := deriv_comp_neg (f := fun u => g (u + (ρ : ℂ))) (x := (0 : ℂ))
        rw [deriv_comp_add_const] at h3
        exact h3
      rw [deriv_comp_add_const, h2, neg_zero, zero_add] at h1
      exact self_eq_neg.1 h1
    obtain ⟨d, hd, hdv⟩ := ha.friedmann.at_limit (ha.mero ρ) hv
    have hd' : d = 0 := by
      have h1 : Tendsto (deriv a) (𝓝[≠] (ρ : ℂ)) (𝓝 (deriv g ρ)) :=
        (hg.deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hag.nhdsNE_deriv.symm
      rw [tendsto_nhds_unique hd h1, hd0]
    obtain ⟨r, rfl⟩ := conj_eq_iff_real.1 (ha.real_of_real hv)
    rw [hd'] at hdv
    have h1 : (0 : ℝ) = r ^ 4 - K * r ^ 2 + 1 := by
      have h2 : ((0 : ℝ) : ℂ) = ((r ^ 4 - K * r ^ 2 + 1 : ℝ) : ℂ) := by push_cast; linear_combination hdv
      exact_mod_cast h2
    by_contra hK
    push Not at hK
    have hr2 : 0 < r ^ 2 := by
      rcases (sq_nonneg r).lt_or_eq with h2 | h2
      · exact h2
      · exfalso
        have : r ^ 4 = (r ^ 2) ^ 2 := by ring
        rw [this, ← h2] at h1
        norm_num at h1
    nlinarith [sq_nonneg (r ^ 2 - 1)]
  · -- a pole cannot sit at a point about which `a` is even
    exfalso
    obtain ⟨ε, hε, hs⟩ := ha.inv_of_pole hp
    have h1 := hs.neg
    have h4 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [hr 0, hs 0, h1 0, ha.odd 0, ha.ne_zero 0] with w h2 h3 h5 h6 h7
      rw [h2, neg_neg, one_mul, h5, h6] at h3
      have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
      have h8 : ε * a w = 0 := by linear_combination (-1 / 2 : ℂ) * h3
      exact (mul_ne_zero hε0 h7) h8
    exact h4.exists.elim fun _ h => h

/-- **If the scale factor has a pole at a real time then `K ≤ 2`**: half way there its size is `1` and the square of its speed is `2 − K`. -/
theorem le_two_of_pole {K : ℝ} (ha : IsAeon K a) {ρ : ℝ} (hp : Tendsto (fun z => (a z)⁻¹) (𝓝[≠] (ρ : ℂ)) (𝓝 0)) : K ≤ 2 := by
  obtain ⟨ε, hε, hs⟩ := ha.inv_of_pole hp
  have hh : (((ρ / 2 : ℝ) : ℂ)) - ρ = -((ρ / 2 : ℝ) : ℂ) := by push_cast; ring
  rcases limit_or_pole (ha.mero ((ρ / 2 : ℝ) : ℂ)) with ⟨w, hw⟩ | hq
  · -- the value at `−ρ/2` is `−w`
    have h1 : Tendsto a (𝓝[≠] (-((ρ / 2 : ℝ) : ℂ))) (𝓝 (-w)) := by
      have h2 := (lim_neg hw).neg
      refine h2.congr' ?_
      filter_upwards [ha.odd (-((ρ / 2 : ℝ) : ℂ))] with z hz
      rw [hz, neg_neg]
    have h2 : Tendsto (fun z => a (z + ρ)) (𝓝[≠] (-((ρ / 2 : ℝ) : ℂ))) (𝓝 w) := by
      have := lim_add (ρ : ℂ) hw
      rwa [hh] at this
    have h3 : ε * (-w) * w = 1 := by
      refine tendsto_nhds_unique (((h1.const_mul ε).mul h2).congr' ?_) (tendsto_const_nhds (x := (1 : ℂ)))
      have hne : ∀ᶠ z in 𝓝[≠] (-((ρ / 2 : ℝ) : ℂ)), a (z + ρ) ≠ 0 :=
        (tendsto_punctured (φ := fun z => z + (ρ : ℂ)) (by fun_prop) (add_left_injective _) _).eventually (ha.ne_zero _)
      filter_upwards [hs (-((ρ / 2 : ℝ) : ℂ)), hne] with z hz hz'
      rw [← hz, inv_mul_cancel₀ hz']
    obtain ⟨r, rfl⟩ := conj_eq_iff_real.1 (ha.real_of_real hw)
    have hr : r ^ 2 = 1 := by
      rcases hε with rfl | rfl
      · exfalso
        have h4 : ((-(r ^ 2) : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; linear_combination h3
        have h5 : -(r ^ 2) = 1 := by exact_mod_cast h4
        nlinarith [sq_nonneg r]
      · have h4 : ((r ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by push_cast; linear_combination h3
        exact_mod_cast h4
    obtain ⟨d, hd, hdv⟩ := ha.friedmann.at_limit (ha.mero _) hw
    obtain ⟨s, rfl⟩ := conj_eq_iff_real.1 (ha.real_deriv_of_real hd)
    have h4 : ((s ^ 2 : ℝ) : ℂ) = ((r ^ 4 - K * r ^ 2 + 1 : ℝ) : ℂ) := by push_cast; exact hdv
    have h5 : s ^ 2 = r ^ 4 - K * r ^ 2 + 1 := by exact_mod_cast h4
    have h6 : r ^ 4 = 1 := by
      calc r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hr, one_pow]
    rw [h6, hr] at h5
    nlinarith [sq_nonneg s]
  · -- `ρ/2` and `−ρ/2` cannot both be poles
    exfalso
    have h1 : Tendsto (fun z => (a z)⁻¹) (𝓝[≠] (-((ρ / 2 : ℝ) : ℂ))) (𝓝 0) := by
      have h2 := (lim_neg hq).neg
      rw [neg_zero] at h2
      refine h2.congr' ?_
      filter_upwards [ha.odd (-((ρ / 2 : ℝ) : ℂ))] with z hz
      rw [hz, inv_neg, neg_neg]
    have h2 : Tendsto (fun z => (a (z + ρ))⁻¹) (𝓝[≠] (-((ρ / 2 : ℝ) : ℂ))) (𝓝 0) := by
      have := lim_add (ρ : ℂ) hq
      rwa [hh] at this
    have h3 := (hs.tendsto h2).const_mul ε
    rw [mul_zero] at h3
    refine ha.not_both (h3.congr fun z => ?_) h1
    rw [← mul_assoc]
    rcases hε with rfl | rfl <;> norm_num

/-- A half of a period that is not a shift is a pole. -/
theorem pole_of_half (ha : IsAeon K a) {ρ : ℂ} (h : Shift a 1 (2 * ρ)) (hρ : ρ ∉ glued a) :
    Tendsto (fun z => (a z)⁻¹) (𝓝[≠] ρ) (𝓝 0) := by
  refine (limit_or_pole (ha.mero ρ)).resolve_left fun ⟨v, hv⟩ => hρ ?_
  have h1 := lim_reflect hv
  have h2 : v = -1 * v := tendsto_nhds_unique ((ha.reflect h).tendsto h1.1) (h1.2.const_mul (-1))
  have h3 : v = 0 := self_eq_neg.1 (by simpa using h2)
  rw [h3] at hv
  exact ha.mem_glued_of_zero hv

/-! ### The theorem -/

/-- If the gluing is twisted then `−2 ≤ K ≤ 2`. -/
theorem abs_le_of_twisted {K : ℝ} (ha : IsAeon K a) (h : Twisted a) : -2 ≤ K ∧ K ≤ 2 := by
  obtain ⟨ω, hω, hρ⟩ := h
  obtain ⟨ε, hε, hs⟩ := mem_glued_iff.1 hω
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hc := ha.shift_conj hε hs
  have hι : (ω.im : ℂ) * I ∉ glued a := fun h1 => hρ (by
    have h2 := glued_add hω (glued_neg h1)
    rwa [show ω + -((ω.im : ℂ) * I) = ((ω.re : ℝ) : ℂ) by linear_combination -(re_add_im ω)] at h2)
  constructor
  · have h1 : Shift a 1 (2 * ((ω.im : ℂ) * I)) := by
      have h2 := hs.add (hc.neg hεε)
      rwa [hεε, show ω + -(conj ω) = 2 * ((ω.im : ℂ) * I) by
        apply Complex.ext <;> simp [two_mul]] at h2
    have h3 := ha.pole_of_half h1 hι
    have h4 : Tendsto (fun z => ((fun z => -I * a (I * z)) z)⁻¹) (𝓝[≠] ((ω.im : ℝ) : ℂ)) (𝓝 0) := by
      have hc' := tendsto_punctured (φ := fun z : ℂ => I * z) (continuous_const.mul continuous_id)
        (mul_right_injective₀ I_ne_zero) ((ω.im : ℝ) : ℂ)
      rw [mul_comm I] at hc'
      have h5 := (h3.comp hc').const_mul (-I)⁻¹
      rw [mul_zero] at h5
      exact h5.congr fun z => (mul_inv (-I) (a (I * z))).symm
    have h5 : IsAeon ((-K : ℝ) : ℂ) fun z => -I * a (I * z) := by
      push_cast; exact ha.rot
    linarith [h5.le_two_of_pole h4]
  · have h1 : Shift a 1 (2 * ((ω.re : ℝ) : ℂ)) := by
      have h2 := hs.add hc
      rwa [hεε, show ω + conj ω = 2 * ((ω.re : ℝ) : ℂ) by apply Complex.ext <;> simp [two_mul]] at h2
    exact ha.le_two_of_pole (ha.pole_of_half h1 hρ)

/-- Ordinary time performs the swap only for `K ≥ 2`. -/
theorem two_le_of_real_swap {K : ℝ} (ha : IsAeon K a) {t : ℝ} (h : Shift a (-1) t) : 2 ≤ K := by
  refine ha.two_le_of_swap (ρ := t / 2) ?_
  rwa [show 2 * ((t / 2 : ℝ) : ℂ) = t by push_cast; ring]

/-- Imaginary time performs the swap only for `K ≤ −2`. -/
theorem le_neg_two_of_imag_swap {K : ℝ} (ha : IsAeon K a) {t : ℝ} (h : Shift a (-1) ((t : ℂ) * I)) : K ≤ -2 := by
  have h5 : IsAeon ((-K : ℝ) : ℂ) fun z => -I * a (I * z) := by
    push_cast; exact ha.rot
  linarith [h5.two_le_of_real_swap (shift_rot h)]

/-- When the gluing is not twisted, ordinary time or imaginary time performs the swap alone. -/
theorem swap_of_not_twisted (ha : IsAeon K a) (hs : ∃ s, Shift a (-1) s) (h : ¬ Twisted a) :
    (∃ t : ℝ, Shift a (-1) t) ∨ ∃ t : ℝ, Shift a (-1) ((t : ℂ) * I) := by
  obtain ⟨s, hs⟩ := hs
  obtain ⟨h1, h2, h3⟩ := glued_eq_add_of_not_twisted h (Or.inr hs)
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · have h4 := h1.add h2
      rw [h3, one_mul] at h4
      exact (ha.not_one_and_neg h4 hs).elim
    · exact Or.inr ⟨_, h2⟩
  · exact Or.inl ⟨_, h1⟩

/-- **The torus glued by the sheet swap is twisted exactly for `|K| < 2`.** -/
theorem twisted_iff {K : ℝ} (ha : IsAeon K a) (hs : ∃ s, Shift a (-1) s) (hK : K ^ 2 ≠ 4) : Twisted a ↔ K ^ 2 < 4 := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := ha.abs_le_of_twisted h
    exact lt_of_le_of_ne (by nlinarith) hK
  · intro h
    by_contra h1
    rcases ha.swap_of_not_twisted hs h1 with ⟨t, ht⟩ | ⟨t, ht⟩
    · nlinarith [ha.two_le_of_real_swap ht]
    · nlinarith [ha.le_neg_two_of_imag_swap ht]

/-- **Ordinary time alone performs the sheet swap exactly for `K > 2`**, the universe that recollapses. -/
theorem swap_real_iff {K : ℝ} (ha : IsAeon K a) (hs : ∃ s, Shift a (-1) s) (hK : K ^ 2 ≠ 4) :
    (∃ t : ℝ, Shift a (-1) t) ↔ 2 < K := by
  constructor
  · rintro ⟨t, ht⟩
    refine lt_of_le_of_ne (ha.two_le_of_real_swap ht) fun h => hK (by rw [← h]; norm_num)
  · intro h
    refine (ha.swap_of_not_twisted hs fun h1 => ?_).resolve_right fun ⟨t, ht⟩ => ?_
    · linarith [(ha.abs_le_of_twisted h1).2]
    · linarith [ha.le_neg_two_of_imag_swap ht]

/-- **Imaginary time alone performs the sheet swap exactly for `K < −2`.** -/
theorem swap_imag_iff {K : ℝ} (ha : IsAeon K a) (hs : ∃ s, Shift a (-1) s) (hK : K ^ 2 ≠ 4) :
    (∃ t : ℝ, Shift a (-1) ((t : ℂ) * I)) ↔ K < -2 := by
  constructor
  · rintro ⟨t, ht⟩
    refine lt_of_le_of_ne (ha.le_neg_two_of_imag_swap ht) fun h => hK (by rw [h]; norm_num)
  · intro h
    refine (ha.swap_of_not_twisted hs fun h1 => ?_).resolve_left fun ⟨t, ht⟩ => ?_
    · linarith [(ha.abs_le_of_twisted h1).1]
    · linarith [ha.two_le_of_real_swap ht]

/-- **The swap is half a loop along time and half a loop along imaginary time, both at once**, for `|K| < 2`: twice the real part and twice the imaginary
part are periods, and neither part is a shift by itself. -/
theorem half_loops {K : ℝ} (ha : IsAeon K a) (hs : ∃ s, Shift a (-1) s) (hK : K ^ 2 < 4) :
    ∃ ρ τ : ℝ, Shift a (-1) ((ρ : ℂ) + (τ : ℂ) * I) ∧ Shift a 1 (2 * (ρ : ℂ)) ∧ Shift a 1 (2 * ((τ : ℂ) * I)) ∧
      (ρ : ℂ) ∉ glued a ∧ (τ : ℂ) * I ∉ glued a := by
  obtain ⟨s, hs⟩ := hs
  have hc := ha.shift_conj (Or.inr rfl) hs
  have hre : ((s.re : ℝ) : ℂ) ∉ glued a := by
    intro h1
    have h2 := glued_add (Or.inr hs) (glued_neg h1)
    rw [show s + -((s.re : ℝ) : ℂ) = (s.im : ℂ) * I by linear_combination -(re_add_im s)] at h2
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · have h3 := h1.add h2
        rw [re_add_im, one_mul] at h3
        exact ha.not_one_and_neg h3 hs
      · nlinarith [ha.le_neg_two_of_imag_swap h2]
    · nlinarith [ha.two_le_of_real_swap h1]
  refine ⟨s.re, s.im, by rwa [re_add_im], ?_, ?_, hre, fun h1 => hre ?_⟩
  · have h1 := hs.add hc
    rwa [show (-1 : ℂ) * -1 = 1 by norm_num, show s + conj s = 2 * ((s.re : ℝ) : ℂ) by apply Complex.ext <;> simp [two_mul]] at h1
  · have h1 := hs.add (hc.neg (by norm_num))
    rwa [show (-1 : ℂ) * -1 = 1 by norm_num, show s + -(conj s) = 2 * ((s.im : ℂ) * I) by apply Complex.ext <;> simp [two_mul]] at h1
  · have h2 := glued_add (Or.inr hs) (glued_neg h1)
    rwa [show s + -((s.im : ℂ) * I) = ((s.re : ℝ) : ℂ) by linear_combination -(re_add_im s)] at h2

end IsAeon

end RH.TwistedTime
