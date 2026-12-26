import Vendor.Whole.Dec25.RootIILimit.SpeedExact
import Vendor.Whole.Dec25.RootIILimit.SplitFloor

/-!
# The speed of an insertion sees only the gradient of the state along that insertion: a necessary condition sharper in form than the heat floor

Notation: the insertion of the field `v` with the test function `h` is `e^{is}`, `s = ∑_i c_i a(z_i)`, `c = wgt L n h`; `g_k = gphi a c k` are the components of its hyperbolic gradient, `∇_k q` those of the state `q` in the form
domain. `IsDir a c β q b` says `b = ∑_k g_k ∇_k q + β q`: the derivative of the state along the insertion, shifted by a real function `β`. The *directional quantity* is `|rate| · ‖b‖`. The heat is `|rate| · enN`.

**1. The condition and what it gives, for any couplings.**
* `DirQuiet P … r v h`: there are functions that represent the observables and one real `β` for each lattice and time, the same for all words with letters in `P`, such that along the lattices `r` the directional quantity
  tends to `0` for all made states, uniformly on bounded intervals of times.
* **`still_of_dirQuiet`**: then that insertion stands still in the limit. This is the conclusion of `still_of_quiet` (`WindowStill.lean`); there is no energy in the hypothesis, no cost of the smearing, no condition on
  `rate/(n + 1)`, and the slopes need no bound uniform in `n`.
* **`W_const_of_dirQuiet`**, **`no_field_of_dirQuiet`**: a limit field with dense states does not depend on the time for that `(v, h)`; if every `(v, h)` is quiet no limit has the clauses.
* `made_mem`: the made states are in the form domain at each number of points and each time, so the quantity is defined. `exists_of_not_dirQuiet`: the failure of the condition spelled out. `dirQuiet_zero`: the test function `0` is always quiet
  (the condition can hold; in `core_dir_floor` and `split_dir_along`, given slopes, the pair that is not quiet has `h ≠ 0`. The positive forms `core_dir_moves`, `split_dir_moves` do not say so: for `β = 1` their conclusion holds
  with `h = 0` and the empty word wherever the rate stays above a positive constant, so they have force only for a `β` that makes the quantity small on the lowest state).

**2. The necessary conditions for the Gowdy couplings.**
* **`core_dir_floor`**: under `CoreInputs'`, along no sequence of lattices are all `(v, h)` quiet. **`core_dir_moves`**, the same in positive form: a limit field needs, for some field, some test function and some made state, that
  the gradient of the state along that field, times the rate, does not vanish: it is above one `η > 0` at infinitely many lattices of any given sequence, at times of a bounded interval, for each bounded continuous `β` that is subtracted (the word, the interval and `η` may depend on `β`).
* `even_static_of_dirQuiet`, **`split_dir_along`**, **`split_dir_moves`**: the same for the split statement. Along every sequence of lattices, at every small `ħ` (how small depends on the sequence, as in `split_heat_along`), not all
  even `(2j, h)` are quiet; only admissible words are asked. As there, this is not a floor at one `ħ` for all large `n`.

**3. The components of `e^{is} q`.** **`form_mem`**: a `C¹` function with finite form is in the closure of the core with its own gradient as components (`mem_form_of_weak` gives a vector and a bound of its norm, `form_of_weak_inner`
its pairings). The defect stays orthogonal to the form domain after multiplication by any admissible phase (`defect_twist`); testing with bumps kills its derivative along every phase (`defect_grad`); the two phases `log y` and `log |z|²` have
independent gradients on the table. **`phase_comp`**: so `∇_k (e^{is} q) = e^{is} (∇_k q + i g_k q)` on the whole form domain. `SpeedExact.lean` says that this was missing there.

**4. One more insertion at the same instant.** **`dir_kick`**: the vector of `e^{is'} q` is `e^{is'} (b + i (∇s · ∇s') q)`, with the same `β`. **`dir_kick_gowdy`**: so `|rate| · ‖b‖` changes by at most `ħZ · C C' L B B'` (`C, C'` the slopes, `B, B'` bounds of
the test functions), of the size `ħZ` for two bounded slopes and `√(ħZ)` if one is of the size `1/√(ħZ)`. This is at the moment of the insertion; what the later evolution makes of the difference is not proved.

**What this does not say.**
* `DirQuiet` is a hypothesis that nobody has verified or refuted on the table, for any `h ≠ 0` and `Z` in the window. Everything about limit fields is a necessary condition on data not known to exist. No input of Root II is discharged, and
  nothing here proves or refutes `RootIISplit`.
* **The new condition is not shown here to imply the old one** (`core_heat_floor`, `split_heat_along`). With `β = −∇s · ∇ log φ₀`, `φ₀` the lowest state, `‖b‖²` should be at most a multiple of `enN/(n + 1)`: that is the ground-state
  representation of the form, and it is not proved in the tree. So "sharper" is about the form of the condition, not a proved implication.
* `β = 0` is a poor choice when the test function has a mean. Computed, not proved, on a one-dimensional toy and not on the table (independent points on the interval `[0, 1]`, each in the state `√2 sin(πx)`, observable `2 sin(πx)`): `‖∇s · ∇φ₀‖²` is 84.1, 71.1, 70.2 at 16, 256, 4096 points for `h = 1`, and 13.9, 0.87, 0.054
  when `∫ h = 0`. That is why `β` is left free.
* The linear lattice, computed and not a theorem (mode equations, not an instance of this framework; `L = 1`, time 1, `h = cos 2πx`; 16, 64, 256, 1024 points): the square of the directional quantity divided by `ħZ` is 0.00765, 0.00784, 0.00785,
  0.00785 with the ground-state `β` and 0.1647 to 0.1657 with `β = 0`, while the weighted heat `rate² · γ · enN` divided by `ħZ`, `γ` the price of the insertion, is 0.0558, 0.0685, 0.0897, 0.1119 and grows like `log n`. There a smeared field of bounded slope
  would stand still for every `Z → 0`, also where the heat floor `ħZ · log n ≥ c` is met.
* The commutator pairs the gradient of the phase with the gradient of the state. It is not the Poisson bracket of two functions of the positions, which is `0`.

**How thin it is.** Part 1 is `latU_sub_sq_le_current` (`SpeedExact.lean`) put in place of `speed_le` in the proof of `still_of_quiet`; the content is in `comm_current`. Part 2 is part 1 with `exists_field_all` and `static_frequently`. Part 3 is
the one with a proof of its own. The condition is not empty through the freedom of `β`: for a single real state without zeros one can choose `β` so that `b = 0`, but one `β` has to serve all words at a time, and a made state is in general complex.

Used by name: `latU_sub_sq_le_current` (and through it `comm_current`, `comm_exact`), `form_of_weak_inner`, `phase_inner`, `gradM`, `gradM_ae`, `gradM_symm`, `sum_gradM_ae`, `smear_eq_phi`, `continuous_compQ` (`SpeedExact.lean`),
`not_clauses_of_const` (`WindowStill.lean`), `exists_field_all`, `CoreInputs'` (`Existence.lean`), `gRen_data`, `flow_translation` (`FlowUnique.lean`), `gRen_rate` (`Root/LatticeFlow.lean`), `ext_denseOn` (`SplitHeat.lean`),
`SplitFields`, `static_frequently` (`SplitFloor.lean`), `Adm`, `AdmWord`, `isLimitOn_true`, `clausesOn_true` (`SplitStatement.lean`), `exists_path` (`FlipLaw.lean`), `mulOp`, `mulOp_ae` (`CausalLocal.lean`), `Slope`, `phi`, `expF`, `gphi`, `gbd`,
`comp_expF`, `abs_gphi_le`, `exp_form`, `phase_form`, `wgt` (`TimesPhase.lean`), `laws_of_flow`, `latState_eq_act`, `norm_act` (`Words.lean`), `isGround_vac`, `norm_vac`, `phaseOp_ae`, `phaseOp_adjoint`, `IsForm`, `green_two_core`,
`isCore_of_compact`, `tc`, `ae_mem_tile`, `dense_toQ`, `embN_injective`, `inner_QN` (`ManyPoints/`). `made_mem` is `act_form` of `ConeSignal.lean` for the lowest state, by `exists_path`; that name has three different types in this folder, so
it is not imported. `zero_of_bump` follows `ae_zero_of_test` (`UnfoldedLattice.lean`), which is for the unfolded lattice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal ComplexConjugate BoundedContinuousFunction

/-! ## 1. The condition -/

/-- `a` represents the observable `A`: of class `C¹` on the upper half plane, equal to `A` on the table, with a bounded hyperbolic gradient. The bound is not named. -/
def GradRep (A : Obs) (a : ℂ → ℝ) : Prop := ContDiffOn ℝ 1 a upper ∧ (∀ z ∈ tile, a z = A.1 z) ∧
  ∃ C : ℝ, ∀ z : ℍ, |z.im * fderiv ℝ a z 1| ≤ C ∧ |z.im * fderiv ℝ a z Complex.I| ≤ C

theorem Slope.gradRep {C : ℝ} {A : Obs} (h : Slope C A) : ∃ a, GradRep A a := by
  obtain ⟨a, h1, h2, h3⟩ := h
  exact ⟨a, h1, h2, C, h3⟩

theorem GradRep.slope {A : Obs} {a : ℂ → ℝ} (h : GradRep A a) : ∃ C, Slope C A := by
  obtain ⟨h1, h2, C, h3⟩ := h
  exact ⟨C, a, h1, h2, h3⟩

variable {N : ℕ}

/-- **`b` is the derivative of the state `q` along the phase** `∑_i c_i a(z_i)`, shifted by the real function `β`: `b = ∑_k g_k ∇_k q + β q`, `g` the gradient of the phase. -/
def IsDir (a : ℂ → ℝ) (c : Fin N → ℝ) (β : (Fin N → ℍ) → ℝ) (q : QN N) (b : HN N) : Prop :=
  (b : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∑ k, (gphi a c k z : ℂ) * (q : GS N) k z + (β z : ℂ) * embN N q z

theorem IsDir.unique {a : ℂ → ℝ} {c : Fin N → ℝ} {β : (Fin N → ℍ) → ℝ} {q : QN N} {b b' : HN N} (h : IsDir a c β q b) (h' : IsDir a c β q b') : b = b' :=
  Lp.ext (EventuallyEq.trans h (EventuallyEq.symm h'))

/-- For a bounded continuous `β` every state of the form domain has such a vector. -/
theorem exists_isDir {A : Obs} {a : ℂ → ℝ} (h : GradRep A a) (c : Fin N → ℝ) (β : (Fin N → ℍ) →ᵇ ℝ) (q : QN N) : ∃ b, IsDir a c β q b := by
  obtain ⟨ha, -, C, hC⟩ := h
  let W : (Fin N → ℍ) →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup (fun z => (β z : ℂ)) (Complex.continuous_ofReal.comp β.continuous) ‖β‖ fun z => by
    rw [Complex.norm_real]; exact β.norm_coe_le_norm z
  refine ⟨∑ k, gradM ha hC c k ((q : GS N) k) + mulOp W (embN N q), ?_⟩
  filter_upwards [sum_gradM_ae ha hC c (fun k => (q : GS N) k) Finset.univ, mulOp_ae W (embN N q),
    Lp.coeFn_add (∑ k, gradM ha hC c k ((q : GS N) k)) (mulOp W (embN N q))] with z h1 h2 h3
  rw [h3, Pi.add_apply, h1, h2]
  rfl

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

/-- **The insertion of the field `v` with the test function `h` sees no gradient along the lattices `r`**: there are functions `a n` that represent the observables and ONE real function `β n t` for each
lattice and time, such that for every word `w` with letters in `P` the made state, carried to the time `t`, has `|rate| · ‖∑_k g_k ∇_k q + β q‖ → 0`, uniformly on bounded intervals of times. A hypothesis; not verified
and not refuted for the table. -/
def DirQuiet (P : ℕ → Test L → Prop) (g c : ℕ → ℝ → ℝ) (B : ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (r : ℕ → ℕ) (v : ℕ) (h : Test L) : Prop :=
  ∃ (a : ℕ → ℂ → ℝ) (β : ∀ n, ℝ → (Fin (n + 1) → ℍ) → ℝ), (∀ n, GradRep (B n v) (a n)) ∧
    ∀ (w : List (Insertion L)) (R η : ℝ), AdmWord P w → 0 < η → ∀ᶠ k in atTop, ∀ t ∈ Icc (-R) R, ∃ (q : QN (r k + 1)) (b : HN (r k + 1)),
      embN (r k + 1) q = V (r k) t 0 (act (r k) (fun _ => B) (V (r k)) (vac0 T g (r k) ()) w) ∧ IsDir (a (r k)) (wgt L (r k) h) (β (r k) t) q b ∧
        |rate L g c (r k) t| * ‖b‖ ≤ η

section general

variable {T} {P : ℕ → Test L → Prop} {g c : ℕ → ℝ → ℝ} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {B : ℕ → ℕ → Obs} {r : ℕ → ℕ} {v : ℕ} {h : Test L}

/-- Along a further sequence the condition stays. -/
theorem DirQuiet.comp (hq : DirQuiet T P g c B V r v h) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) : DirQuiet T P g c B V (r ∘ s) v h := by
  obtain ⟨a, β, h1, h2⟩ := hq
  exact ⟨a, β, h1, fun w R η hw hη => hs.eventually (h2 w R η hw hη)⟩

/-- **What the failure of the condition says**: for all representing functions and every `β` there are a word, an interval of times and an `η > 0` such that at infinitely many lattices, at some time of the interval, the
quantity is above `η`. -/
theorem exists_of_not_dirQuiet (hq : ¬ DirQuiet T P g c B V r v h) {a : ℕ → ℂ → ℝ} (ha : ∀ n, GradRep (B n v) (a n)) (β : ∀ n, ℝ → (Fin (n + 1) → ℍ) → ℝ) :
    ∃ (w : List (Insertion L)) (R η : ℝ), AdmWord P w ∧ 0 < η ∧ ∃ᶠ k in atTop, ∃ t ∈ Icc (-R) R, ∀ (q : QN (r k + 1)) (b : HN (r k + 1)),
      embN (r k + 1) q = V (r k) t 0 (act (r k) (fun _ => B) (V (r k)) (vac0 T g (r k) ()) w) → IsDir (a (r k)) (wgt L (r k) h) (β (r k) t) q b →
        η < |rate L g c (r k) t| * ‖b‖ := by
  by_contra hcon
  refine hq ⟨a, β, ha, fun w R η hw hη => ?_⟩
  by_contra h1
  refine hcon ⟨w, R, η, hw, hη, (not_eventually.1 h1).mono fun k hk => ?_⟩
  push Not at hk
  exact hk

variable (hd : ∀ n, ∃ ε' : ℝ → ℝ, (∀ τ, HasDerivAt (eps g n) (ε' τ) τ) ∧ Continuous ε') (hr : ∀ n, Continuous (rate L g c n))
  (hV : ∀ n, IsLatticeFlow T L g c n (V n))
include hd hr hV

/-- **The states made by insertions with bounded gradients are in the form domain at every time**, at each number of points. -/
theorem made_mem (hB : ∀ n v, ∃ C, Slope C (B n v)) (n : ℕ) (w : List (Insertion L)) (t : ℝ) :
    ∃ q, embN (n + 1) q = V n t 0 (act n (fun _ => B) (V n) (vac0 T g n ()) w) := by
  obtain ⟨ε', d1, d2⟩ := hd n
  have key : ∃ q, embN (n + 1) q = act n (fun _ => B) (V n) (vac0 T g n ()) w := by
    induction w with
    | nil =>
      obtain ⟨q, h1, -⟩ := isGround_vac T (n + 1) (eps_nonneg g n 0)
      exact ⟨q, h1⟩
    | cons l w ih =>
      obtain ⟨τ, u, k⟩ := l
      obtain ⟨q, hq⟩ := ih
      obtain ⟨C, hC⟩ := hB n u
      obtain ⟨m, m', hm, -, -⟩ := phase_form T hC (wgt L n k) (smear L B n u k) fun z => smear_apply L B n u k z
      obtain ⟨p, hp⟩ := exists_path T d1 d2 (hV n) (hr n) 0 q
      obtain ⟨p', hp'⟩ := exists_path T d1 d2 (hV n) (hr n) τ (m (p τ))
      exact ⟨p' 0, by rw [hp', hm, hp, hq]; rfl⟩
  obtain ⟨q, hq⟩ := key
  obtain ⟨p, hp⟩ := exists_path T d1 d2 (hV n) (hr n) 0 q
  exact ⟨p t, by rw [hp, hq]⟩

omit hd hr hV in
/-- For the test function `0` and `β = 0` the vector is `0`. -/
theorem isDir_zero {a : ℂ → ℝ} {n : ℕ} (q : QN (n + 1)) : IsDir a (wgt L n 0) (fun _ => 0) q 0 := by
  have h0 : ∀ i, wgt L n (0 : Test L) i = 0 := fun i => by
    show L / (n + 1) * (0 : ℝ) = 0
    exact mul_zero _
  have hg : ∀ k z, gphi a (wgt L n (0 : Test L)) k z = 0 := by rintro (_ | ⟨i, _ | _⟩) z <;> simp [gphi, h0]
  filter_upwards [Lp.coeFn_zero ℂ 2 (muN (n + 1))] with z hz
  refine hz.trans ?_
  simp [hg]

/-- The test function `0` is always quiet. -/
theorem dirQuiet_zero (hB : ∀ n v, ∃ C, Slope C (B n v)) : DirQuiet T P g c B V r v (0 : Test L) := by
  choose a ha using fun n => (hB n v).elim fun _ hC => hC.gradRep
  refine ⟨a, fun _ _ _ => 0, ha, fun w R η _ hη => Eventually.of_forall fun k t _ => ?_⟩
  obtain ⟨q, hq⟩ := made_mem hd hr hV hB (r k) w t
  exact ⟨q, 0, hq, isDir_zero q, by rw [norm_zero, mul_zero]; exact hη.le⟩

/-- **An insertion that sees no gradient stands still.** The conclusion is that of `still_of_quiet`; no energy, no cost of the smearing, no condition on `rate/(n + 1)`, and the slopes need no bound uniform in `n`. -/
theorem still_of_dirQuiet (hq : DirQuiet T P g c B V r v h) (hP : P v h) {w : List (Insertion L)} (hw : AdmWord P w) (τ τ' : ℝ) :
    Tendsto (fun k => ‖latU (r k) (fun _ => B) (V (r k)) (τ', v, h) (act (r k) (fun _ => B) (V (r k)) (vac0 T g (r k) ()) w) -
      latU (r k) (fun _ => B) (V (r k)) (τ, v, h) (act (r k) (fun _ => B) (V (r k)) (vac0 T g (r k) ()) w)‖) atTop (𝓝 0) := by
  obtain ⟨a, β, ha, hq⟩ := hq
  set R := max |τ| |τ'| with hR
  have ms : τ ∈ Icc (-R) R := abs_le.1 (le_max_left _ _)
  have mt : τ' ∈ Icc (-R) R := abs_le.1 (le_max_right _ _)
  have hw' : AdmWord P ((τ, v, h) :: w) := fun l hl => by
    rcases List.mem_cons.1 hl with rfl | hl
    · exact hP
    · exact hw l hl
  rw [Metric.tendsto_nhds]
  intro η hη
  set δ := η ^ 2 / (4 * (|τ' - τ| + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [hq w R δ hw hδ0, hq ((τ, v, h) :: w) R δ hw' hδ0] with k h1 h2
  obtain ⟨ε', hd', hc'⟩ := hd (r k)
  obtain ⟨ha1, ha2, C, hC⟩ := ha (r k)
  have key := latU_sub_sq_le_current T hd' hc' (hr (r k)) (hV (r k)) ha1 ha2 hC h (x := act (r k) (fun _ => B) (V (r k)) (vac0 T g (r k) ()) w) (τ := τ) (τ' := τ')
    (K := 2 * δ) fun t ht => by
      have htR := uIcc_subset_Icc ms mt ht
      obtain ⟨q, bq, e1, e2, e3⟩ := h1 t htR
      obtain ⟨p, bp, f1, f2, f3⟩ := h2 t htR
      refine ⟨p, q, β (r k) t, bp, bq, f1, e1, e2, f2, ?_⟩
      have np : ‖embN (r k + 1) p‖ = 1 := by rw [f1, LinearIsometryEquiv.norm_map, norm_act]; exact norm_vac _ _ _
      have nq : ‖embN (r k + 1) q‖ = 1 := by rw [e1, LinearIsometryEquiv.norm_map, norm_act]; exact norm_vac _ _ _
      rw [np, nq, one_mul, one_mul, mul_add]
      linarith
  rw [dist_zero_right, norm_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hη.le (key.trans_lt ?_)
  have e : 2 * (2 * δ * |τ' - τ|) = η ^ 2 * (|τ' - τ| / (|τ' - τ| + 1)) := by rw [hδ]; field_simp; ring
  rw [e]
  exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).2 (by linarith [abs_nonneg (τ' - τ)]))

/-- **So in a limit whose admissible words make a dense set of states the field does not depend on the time.** -/
theorem W_const_of_dirQuiet (hq : DirQuiet T P g c B V r v h) (hP : P v h) {Q : GowdyField L} (hQ : Q.IsLimitOn P T g (fun _ => B) V r)
    (hc : Dense (Submodule.span ℂ (Q.state '' {w | AdmWord P w}) : Set (Q.H 0))) (τ σ : ℝ) : Q.W τ v h = Q.W σ v h := by
  refine ext_denseOn hc fun w' hw' w hw => ?_
  have h1 := still_of_dirQuiet hd hr hV hq hP hw' σ τ
  have ad : ∀ t : ℝ, AdmWord P ((t, v, h) :: w') := fun t l hl => by
    rcases List.mem_cons.1 hl with rfl | hl
    · exact hP
    · exact hw' l hl
  have h2 := (hQ w ((τ, v, h) :: w') hw (ad τ)).sub (hQ w ((σ, v, h) :: w') hw (ad σ))
  refine sub_eq_zero.1 (tendsto_nhds_unique h2 (squeeze_zero_norm (fun k => ?_) h1))
  rw [← inner_sub_right]
  refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
  simp only [latState_eq_act]
  rw [norm_act, norm_vac, one_mul]
  rfl

/-- **If no field sees a gradient, no limit has the clauses.** -/
theorem no_field_of_dirQuiet (hq : ∀ (v : ℕ) (h : Test L), DirQuiet T (fun _ _ => True) g c B V r v h) {Q : GowdyField L} (hQ : Q.IsLimit T g (fun _ => B) V r) : ¬ Q.Clauses := fun H =>
  not_clauses_of_const T (laws_of_flow hV) hQ (fun v h τ σ => W_const_of_dirQuiet hd hr hV (hq v h) trivial (isLimitOn_true.2 hQ) (clausesOn_true.2 H).cyclic τ σ) H

end general

/-! ## 2. The necessary conditions for the Gowdy couplings -/

section core

variable {T} {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs}
  {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
  {ρ : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} (I : CoreInputs' T L (gRen Z ħ) (fun _ => A) V ρ θ)
include hħ hZ hL hV I

/-- **Under `CoreInputs'`, along no sequence of lattices are all fields and test functions quiet.** -/
theorem core_dir_floor {p : ℕ → ℕ} (hp : StrictMono p) : ¬ ∀ (v : ℕ) (h : Test L), DirQuiet T (fun _ _ => True) (gRen Z ħ) (cCl ħ) A V p v h := fun hq => by
  have d := fun n => gRen_data (Z := Z) (ħ := ħ) (L := L) n (mul_pos hħ (hZ n)) hL
  obtain ⟨q, hq', Q, h2, h3, -⟩ := exists_field_all hL (laws_of_flow hV) (fun n => flow_translation T (d n).1 (d n).2.1 (d n).2.2 (hV n)) I hp
  exact no_field_of_dirQuiet (fun n => ⟨_, (d n).1, (d n).2.1⟩) (fun n => (d n).2.2) hV (fun v h => (hq v h).comp hq'.tendsto_atTop) h2 h3

/-- **What a limit field needs, in positive form.** Fix functions `a v n` that represent the observables and any bounded continuous real `β`, which may depend on the field, the test function, the lattice and the time.
Along every sequence of lattices there are a field `v`, a test function `h`, a word `w`, an interval of times and an `η > 0` such that at infinitely many of the lattices, at some time of the interval, the derivative of the
made state along that insertion, times the rate, is above `η`. -/
theorem core_dir_moves {a : ℕ → ℕ → ℂ → ℝ} (ha : ∀ v n, GradRep (A n v) (a v n)) (β : ∀ (_ : ℕ) (_ : Test L) (n : ℕ), ℝ → (Fin (n + 1) → ℍ) →ᵇ ℝ) {p : ℕ → ℕ} (hp : StrictMono p) :
    ∃ (v : ℕ) (h : Test L) (w : List (Insertion L)) (R η : ℝ), 0 < η ∧ ∃ᶠ k in atTop, ∃ t ∈ Icc (-R) R, ∃ (q : QN (p k + 1)) (b : HN (p k + 1)),
      embN (p k + 1) q = V (p k) t 0 (act (p k) (fun _ => A) (V (p k)) (vac0 T (gRen Z ħ) (p k) ()) w) ∧ IsDir (a v (p k)) (wgt L (p k) h) (β v h (p k) t) q b ∧
        η < |rate L (gRen Z ħ) (cCl ħ) (p k) t| * ‖b‖ := by
  have d := fun n => gRen_data (Z := Z) (ħ := ħ) (L := L) n (mul_pos hħ (hZ n)) hL
  have h0 := core_dir_floor hħ hZ hL hV I hp
  push Not at h0
  obtain ⟨v, h, hvh⟩ := h0
  obtain ⟨w, R, η, -, hη, hf⟩ := exists_of_not_dirQuiet hvh (ha v) fun n t => β v h n t
  refine ⟨v, h, w, R, η, hη, hf.mono fun k ⟨t, ht, hk⟩ => ⟨t, ht, ?_⟩⟩
  obtain ⟨q, hq⟩ := made_mem (T := T) (fun n => ⟨_, (d n).1, (d n).2.1⟩) (fun n => (d n).2.2) hV (fun n v => (ha v n).slope) (p k) w t
  obtain ⟨b, hb⟩ := exists_isDir (ha v (p k)) (wgt L (p k) h) (β v h (p k) t) q
  exact ⟨q, b, hq, hb, hk q b hq hb⟩

end core

section split

variable {T} (hL : 0 < L) {f : ℕ → Obs} (hf : Separating f) {Z : ℝ → ℕ → ℝ} {A : ℝ → ℕ → ℕ → Obs}
  {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hZ : ∀ ħ, 0 < ħ → ∀ n, 0 < Z ħ n)
  (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) (H : SplitFields L T f Z A V)

omit hL in
/-- **An even field that is quiet along the lattices does not depend on the time in a limit of the split statement.** `even_static` with the gradient in place of the heat; only words the split statement admits are asked. -/
theorem even_static_of_dirQuiet (hL : 0 < L) {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) {r : ℕ → ℕ} {j : ℕ} {h : Test L}
    (hq : DirQuiet T Adm (gRen Z ħ) (cCl ħ) (A ħ) (V ħ) r (2 * j) h) {Q : GowdyField L} (hQ : Q.IsLimitOn Adm T (gRen Z ħ) (fun _ => A ħ) (V ħ) r)
    (hc : Q.ClausesOn Adm) (τ σ : ℝ) : Q.W τ (2 * j) h = Q.W σ (2 * j) h := by
  have d := fun n => gRen_data (Z := Z) (ħ := ħ) (L := L) n (mul_pos hħ (hZ n)) hL
  exact W_const_of_dirQuiet (fun n => ⟨_, (d n).1, (d n).2.1⟩) (fun n => (d n).2.2) hV hq (Or.inl (even_two_mul j)) hQ hc.cyclic τ σ

include hL hf hZ hV H

/-- **Along every sequence of lattices, at every small `ħ`, not all even fields are quiet.** How small `ħ` has to be depends on the sequence, as in `split_heat_along`. -/
theorem split_dir_along {p : ℕ → ℕ} (hp : StrictMono p) : ∃ δ : ℝ, 0 < δ ∧ ∀ ħ, 0 < ħ → ħ < δ →
    ¬ ∀ (j : ℕ) (h : Test L), DirQuiet T Adm (gRen Z ħ) (cCl ħ) (A ħ) (V ħ) p (2 * j) h := by
  by_contra hc
  push Not at hc
  obtain ⟨Q, h1, h2⟩ := H p hp
  refine static_frequently hL hf (fun δ hδ => ?_) h2
  obtain ⟨ħ, hħ, hd, hq⟩ := hc δ hδ
  obtain ⟨q, hq', a, b, -, -⟩ := h1 ħ hħ
  exact ⟨ħ, hħ, hd, fun k h => even_static_of_dirQuiet hL hħ (hZ ħ hħ) (hV ħ hħ) ((hq k h).comp hq'.tendsto_atTop) a b 1 2⟩

/-- **The same in positive form**: at every small `ħ` some even field, some test function and some admissible word have a derivative of the made state along the insertion which, times the rate, stays above an `η > 0` at
infinitely many lattices of the sequence, at a time of a bounded interval, for each bounded continuous `β` given beforehand (the field, the test function, the word, the interval and `η` may depend on it). -/
theorem split_dir_moves {a : ℝ → ℕ → ℕ → ℂ → ℝ} (ha : ∀ ħ, 0 < ħ → ∀ v n, GradRep (A ħ n v) (a ħ v n)) {p : ℕ → ℕ} (hp : StrictMono p) : ∃ δ : ℝ, 0 < δ ∧ ∀ ħ, 0 < ħ → ħ < δ →
    ∀ β : ∀ (_ : ℕ) (_ : Test L) (n : ℕ), ℝ → (Fin (n + 1) → ℍ) →ᵇ ℝ, ∃ (j : ℕ) (h : Test L) (w : List (Insertion L)) (R η : ℝ), AdmWord Adm w ∧ 0 < η ∧
      ∃ᶠ k in atTop, ∃ t ∈ Icc (-R) R, ∃ (q : QN (p k + 1)) (b : HN (p k + 1)),
        embN (p k + 1) q = V ħ (p k) t 0 (act (p k) (fun _ => A ħ) (V ħ (p k)) (vac0 T (gRen Z ħ) (p k) ()) w) ∧
          IsDir (a ħ (2 * j) (p k)) (wgt L (p k) h) (β (2 * j) h (p k) t) q b ∧ η < |rate L (gRen Z ħ) (cCl ħ) (p k) t| * ‖b‖ := by
  obtain ⟨δ, hδ, h1⟩ := split_dir_along hL hf hZ hV H hp
  refine ⟨δ, hδ, fun ħ hħ hd β => ?_⟩
  have d := fun n => gRen_data (Z := Z) (ħ := ħ) (L := L) n (mul_pos hħ (hZ ħ hħ n)) hL
  have h0 := h1 ħ hħ hd
  push Not at h0
  obtain ⟨j, h, hvh⟩ := h0
  obtain ⟨w, R, η, hw, hη, hf⟩ := exists_of_not_dirQuiet hvh (ha ħ hħ (2 * j)) fun n t => β (2 * j) h n t
  refine ⟨j, h, w, R, η, hw, hη, hf.mono fun k ⟨t, ht, hk⟩ => ⟨t, ht, ?_⟩⟩
  obtain ⟨q, hq⟩ := made_mem (T := T) (fun n => ⟨_, (d n).1, (d n).2.1⟩) (fun n => (d n).2.2) (hV ħ hħ) (fun n v => (ha ħ hħ v n).slope) (p k) w t
  obtain ⟨b, hb⟩ := exists_isDir (ha ħ hħ (2 * j) (p k)) (wgt L (p k) h) (β (2 * j) h (p k) t) q
  exact ⟨q, b, hq, hb, hk q b hq hb⟩

end split

/-! ## 3. The gradient of a function of the form domain is its own gradient -/

/-- The components of a function of class `C¹` with finite form, as vectors of the state space. -/
def fvec {F : (Fin N → ℂ) → ℂ} (hF : IsForm F) (k : Comp N) : HN N := (hF.memc k).toLp _

theorem fvec_ae {F : (Fin N → ℂ) → ℂ} (hF : IsForm F) (k : Comp N) : (fvec hF k : (Fin N → ℍ) → ℂ) =ᵐ[muN N] comp F k := (hF.memc k).coeFn_toLp

include T in
/-- `form_of_weak_inner` for such a function. -/
theorem form_vec {F : (Fin N → ℂ) → ℂ} (hF : IsForm F) : ∃ v : QN N, embN N v = fvec hF none ∧ ∀ y : QN N, ⟪v, y⟫_ℂ = ∑ k, ⟪fvec hF k, (y : GS N) k⟫_ℂ := by
  obtain ⟨v, h1, h2⟩ := form_of_weak_inner T (WithLp.toLp 2 fun k => fvec hF k) fun J i => green_two_core i hF (T.waveC J)
  exact ⟨v, h1, fun y => (h2 y).trans (PiLp.inner_apply _ _)⟩

section phase

variable {a : ℂ → ℝ} (ha : ContDiffOn ℝ 1 a upper) {C : ℝ}
  (hC : ∀ z : ℍ, |z.im * fderiv ℝ a z 1| ≤ C ∧ |z.im * fderiv ℝ a z Complex.I| ≤ C)

/-- The phase `∑_i c_i a(z_i)` as a continuous function. -/
def phiC (c : Fin N → ℝ) : C(Fin N → ℍ, ℝ) := ⟨fun z => phi a c (cz z), (phi_contDiffOn c ha).continuousOn.comp_continuous continuous_cz cz_mem⟩

theorem phiC_neg (c : Fin N → ℝ) : phiC ha (fun i => -c i) = -phiC ha c :=
  ContinuousMap.ext fun z => by simp [phiC, phi, Finset.sum_neg_distrib]

theorem gradM_none (c : Fin N → ℝ) (F : HN N) : gradM ha hC c none F = 0 := by
  refine Lp.ext ?_
  filter_upwards [gradM_ae ha hC c none F, Lp.coeFn_zero ℂ 2 (muN N)] with z h1 h2
  rw [h1, h2]; simp [gphi]

theorem expF_ae (c : Fin N → ℝ) {F : (Fin N → ℂ) → ℂ} (hF : IsForm F) (k : Comp N) :
    (phaseOp (phiC ha c) (fvec hF k + Complex.I • gradM ha hC c k (fvec hF none)) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] comp (expF a c F) k := by
  filter_upwards [phaseOp_ae (phiC ha c) (fvec hF k + Complex.I • gradM ha hC c k (fvec hF none)), Lp.coeFn_add (fvec hF k) (Complex.I • gradM ha hC c k (fvec hF none)),
    Lp.coeFn_smul Complex.I (gradM ha hC c k (fvec hF none)), gradM_ae ha hC c k (fvec hF none), fvec_ae hF k, fvec_ae hF none] with z h1 h2 h3 h4 h5 h6
  rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, h6, comp_expF c ha hF.smooth, smul_eq_mul]
  rfl

include ha hC in
/-- A phase with a bounded gradient times such a function is such a function. -/
theorem expF_form (c : Fin N → ℝ) {F : (Fin N → ℂ) → ℂ} (hF : IsForm F) : IsForm (expF a c F) where
  smooth := expF_contDiffOn c ha hF.smooth
  walls i z hz x y h1 h2 h3 h4 h5 := by
    show _ * sl F (cz z) i _ = 0
    rw [hF.walls i z hz x y h1 h2 h3 h4 h5, mul_zero]
  memc k := (Lp.memLp _).ae_eq (expF_ae ha hC c hF k)

theorem fvec_expF (c : Fin N → ℝ) {F : (Fin N → ℂ) → ℂ} (hF : IsForm F) (k : Comp N) :
    fvec (expF_form ha hC c hF) k = phaseOp (phiC ha c) (fvec hF k + Complex.I • gradM ha hC c k (fvec hF none)) :=
  Lp.ext ((fvec_ae _ k).trans (expF_ae ha hC c hF k).symm)

include T hC in
/-- The defect between the gradient of `F` and the components of its vector stays orthogonal to the form domain after multiplication by a phase. -/
theorem defect_twist (c : Fin N → ℝ) {F : (Fin N → ℂ) → ℂ} (hF : IsForm F) {v : QN N} (hv : embN N v = fvec hF none) (y : QN N) :
    ∑ k, ⟪phaseOp (phiC ha c) (fvec hF k - (v : GS N) k), (y : GS N) k⟫_ℂ = 0 := by
  obtain ⟨u, h1, h2⟩ := form_vec T (expF_form ha hC c hF)
  have h3 : embN N u = phaseOp (phiC ha c) (embN N v) := by rw [h1, fvec_expF ha hC c hF, gradM_none, smul_zero, add_zero, hv]
  have h4 := phase_inner ha hC T c (phiC ha c) (ae_of_all _ fun _ => rfl) h3 y
  rw [h2 y] at h4
  rw [← sub_eq_zero.2 h4, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fvec_expF ha hC c hF, hv, ← inner_sub_left, ← map_sub, add_sub_add_right_eq_sub]

end phase

/-- **A vector of the state space orthogonal to all `C²` functions with compact support in the open table is `0`.** -/
theorem zero_of_bump {Y : HN N} (h : ∀ (F : (Fin N → ℂ) → ℂ) (hF : ContDiff ℝ 2 F) (hc : HasCompactSupport F) (hs : tsupport F ⊆ tc N),
    ⟪Y, cv none (⟨F, isCore_of_compact hF hc hs⟩ : Core N)⟫_ℂ = 0) : Y = 0 := by
  have he : Topology.IsOpenEmbedding (cz : (Fin N → ℍ) → Fin N → ℂ) := Topology.IsOpenEmbedding.piMap fun _ => isOpenEmbedding_coe
  have hm := he.measurableEmbedding
  have hY : ∀ z : Fin N → ℍ, Y (fun k => ofComplex (cz z k)) = Y z := fun z => congrArg Y (funext fun k => ofComplex_apply (z k))
  have h1 : Integrable (fun ζ : Fin N → ℂ => conj (Y fun k => ofComplex (ζ k))) ((muN N).map cz) := by
    rw [hm.integrable_map_iff]
    refine ((Lp.memLp Y).star.integrable one_le_two).congr (ae_of_all _ fun z => ?_)
    show conj (Y z) = conj (Y fun k => ofComplex (cz z k))
    rw [hY]
  have h2 := isOpen_tc.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h1.locallyIntegrable.locallyIntegrableOn (tc N)) fun g hg hgc hgO => by
    have hsub : tsupport (fun ζ => ((g ζ : ℝ) : ℂ)) ⊆ tsupport g := closure_mono fun ζ hζ hz => hζ (by simp only [hz, Complex.ofReal_zero])
    have g1 : ContDiff ℝ 2 (fun ζ => ((g ζ : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp (contDiff_infty.1 hg 2)
    have g2 : HasCompactSupport (fun ζ => ((g ζ : ℝ) : ℂ)) := hgc.of_isClosed_subset (isClosed_tsupport _) hsub
    have k := h _ g1 g2 (hsub.trans hgO)
    rw [hm.integral_map, ← k, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [cv_ae none (⟨_, isCore_of_compact g1 g2 (hsub.trans hgO)⟩ : Core N)] with z hz
    rw [hz, RCLike.inner_apply, hY, Complex.real_smul]
    rfl
  rw [hm.ae_map_iff] at h2
  refine Lp.ext ?_
  filter_upwards [h2, ae_mem_tile N, Lp.coeFn_zero ℂ 2 (muN N)] with z a b c
  have k := a (cz_mem_tc.2 b)
  rw [hY, map_eq_zero] at k
  rw [k, c]; rfl

/-- **The step that kills the defect**: if `W`, and `W` times a phase, are orthogonal to the form domain, the derivative of the phase along `W` is `0`. Here the phase is of class `C²` and depends on one point. -/
theorem defect_grad {a : ℂ → ℝ} (ha : ContDiffOn ℝ 2 a upper) {C : ℝ} (hC : ∀ z : ℍ, |z.im * fderiv ℝ a z 1| ≤ C ∧ |z.im * fderiv ℝ a z Complex.I| ≤ C)
    {W : Comp N → HN N} (h1 : ∀ y : QN N, ∑ k, ⟪W k, (y : GS N) k⟫_ℂ = 0)
    (h2 : ∀ (c : Fin N → ℝ) (y : QN N), ∑ k, ⟪phaseOp (phiC (ha.of_le (by norm_num)) c) (W k), (y : GS N) k⟫_ℂ = 0) (i : Fin N) :
    ∀ᵐ z ∂muN N, (((z i).im * fderiv ℝ a (z i) 1 : ℝ) : ℂ) * W (some (i, true)) z + (((z i).im * fderiv ℝ a (z i) Complex.I : ℝ) : ℂ) * W (some (i, false)) z = 0 := by
  have ha1 : ContDiffOn ℝ 1 a upper := ha.of_le (by norm_num)
  set c : Fin N → ℝ := Pi.single i 1 with hc
  set s := phiC ha1 c with hs
  have key : ∑ k, gradM ha1 hC c k (phaseOp (-s) (W k)) = 0 := zero_of_bump fun B hB hBc hBs => by
    set K₀ : Core N := ⟨B, isCore_of_compact hB hBc hBs⟩ with hK₀
    have hphi : ContDiffOn ℝ 2 (expF a c B) (upN N) := by
      have : ContDiffOn ℝ 2 (phi a c) (upN N) := ContDiffOn.sum fun j _ => contDiffOn_const.mul (ha.comp (contDiff_apply ℝ ℂ j).contDiffOn fun ζ hζ => hζ j)
      exact (((Complex.ofRealCLM.contDiff.comp_contDiffOn this).mul contDiffOn_const).cexp).mul hB.contDiffOn
    have hsup : tsupport (expF a c B) ⊆ tsupport B := tsupport_mul_subset_right
    have hG : ContDiff ℝ 2 (expF a c B) := contDiff_iff_contDiffAt.2 fun ζ => by
      by_cases hζ : ζ ∈ tsupport B
      · exact hphi.contDiffAt (isOpen_upN.mem_nhds (tc_subset (hBs hζ)))
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport B).isOpen_compl.mem_nhds hζ] with ξ hξ
        rw [expF, image_eq_zero_of_notMem_tsupport hξ, mul_zero]
    set K : Core N := ⟨expF a c B, isCore_of_compact hG (hBc.of_isClosed_subset (isClosed_tsupport _) hsup) (hsup.trans hBs)⟩ with hK
    have hcv : ∀ k, cv k K = phaseOp s (cv k K₀ + Complex.I • gradM ha1 hC c k (cv none K₀)) := fun k => fvec_expF ha1 hC c (IsCore.isForm K₀.2) k
    have e1 := h1 (toQ K)
    have e2 := h2 (fun j => -c j) (toQ K₀)
    simp only [toQ_apply, hcv, map_add, inner_add_right, Finset.sum_add_distrib] at e1
    simp only [toQ_apply, phiC_neg, phaseOp_adjoint, neg_neg] at e2
    rw [e2, zero_add] at e1
    simp only [map_smul, inner_smul_right, ← Finset.mul_sum] at e1
    have e3 := (mul_eq_zero.1 e1).resolve_left Complex.I_ne_zero
    rw [sum_inner, ← e3]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gradM_symm, phaseOp_adjoint, neg_neg]
  have h3 := sum_gradM_ae ha1 hC c (fun k => phaseOp (-s) (W k)) Finset.univ
  rw [key] at h3
  filter_upwards [h3, Lp.coeFn_zero ℂ 2 (muN N), ae_all_iff.2 fun k => phaseOp_ae (-s) (W k)] with z k1 k2 k3
  rw [k2] at k1
  simp only [k3, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, gphi, hc, Pi.single_apply, ite_mul, one_mul, zero_mul, Complex.ofReal_zero, zero_add, Pi.zero_apply] at k1
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (fun hj => absurd (Finset.mem_univ i) hj)] at k1
  simp only [if_true] at k1
  refine (mul_eq_zero.1 (?_ : Complex.exp (((-s) z : ℂ) * Complex.I) * _ = 0)).resolve_left (Complex.exp_ne_zero _)
  rw [k1]; ring

/-- `log y` has the hyperbolic gradient `(0, 1)`. -/
theorem fderiv_logIm (z : ℍ) (v : ℂ) : z.im * fderiv ℝ (fun w : ℂ => Real.log w.im) z v = v.im := by
  have h : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM (z : ℂ) := Complex.imCLM.hasFDerivAt
  have h0 : ((z : ℂ)).im ≠ 0 := z.im_pos.ne'
  rw [(h.log h0).fderiv]
  show z.im * ((z : ℂ).im⁻¹ * v.im) = v.im
  rw [← mul_assoc]
  exact (congrArg (· * v.im) (mul_inv_cancel₀ h0)).trans (one_mul _)

/-- `log |z|²` has the hyperbolic gradient `(2xy, 2y²)/(x² + y²)`. -/
theorem fderiv_logAbs (z : ℍ) (v : ℂ) : z.im * fderiv ℝ (fun w : ℂ => Real.log (w.re ^ 2 + w.im ^ 2)) z v = z.im * (2 * z.re * v.re + 2 * z.im * v.im) / (z.re ^ 2 + z.im ^ 2) := by
  have h1 : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM (z : ℂ) := Complex.reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM (z : ℂ) := Complex.imCLM.hasFDerivAt
  have hy := z.im_pos
  have h0 : ((z : ℂ)).re ^ 2 + ((z : ℂ)).im ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hy 2)).ne'
  have h3 : HasFDerivAt (fun w : ℂ => Real.log (w.re ^ 2 + w.im ^ 2)) _ (z : ℂ) := ((h1.pow 2).add (h2.pow 2)).log h0
  rw [h3.fderiv]
  simp only [smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, coe_re, coe_im]
  have h4 : z.re ^ 2 + z.im ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hy 2)).ne'
  field_simp
  norm_num
  rw [mul_div_assoc, div_self h4]
  ring

include T in
/-- **The components of a `C¹` function with finite form that vanishes on the walls (`IsForm`) are, in the form domain, its gradient**: there is a vector of the closure of the core whose components are `(F, ∇F)`. (`mem_form_of_weak` gives the vector and a bound
of its norm.) -/
theorem form_mem {F : (Fin N → ℂ) → ℂ} (hF : IsForm F) : ∃ v : QN N, ∀ k, (v : GS N) k = fvec hF k := by
  obtain ⟨v, h1, h2⟩ := form_vec T hF
  refine ⟨v, ?_⟩
  set W : Comp N → HN N := fun k => fvec hF k - (v : GS N) k with hW
  have o1 : ∀ y : QN N, ∑ k, ⟪W k, (y : GS N) k⟫_ℂ = 0 := fun y => by
    simp only [hW, inner_sub_left, Finset.sum_sub_distrib]
    rw [← h2, inner_QN, sub_self]
  have hup : ∀ w ∈ upper, 0 < w.im := fun w hw => hw
  have c1 : ContDiffOn ℝ 2 (fun w : ℂ => Real.log w.im) upper := Complex.imCLM.contDiff.contDiffOn.log fun w hw => (hup w hw).ne'
  have c2 : ContDiffOn ℝ 2 (fun w : ℂ => Real.log (w.re ^ 2 + w.im ^ 2)) upper :=
    ((Complex.reCLM.contDiff.contDiffOn.pow 2).add (Complex.imCLM.contDiff.contDiffOn.pow 2)).log fun w hw =>
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (hup w hw) 2)).ne'
  have b1 : ∀ z : ℍ, |z.im * fderiv ℝ (fun w : ℂ => Real.log w.im) z 1| ≤ 1 ∧ |z.im * fderiv ℝ (fun w : ℂ => Real.log w.im) z Complex.I| ≤ 1 := fun z => by
    rw [fderiv_logIm, fderiv_logIm]; simp
  have b2 : ∀ z : ℍ, |z.im * fderiv ℝ (fun w : ℂ => Real.log (w.re ^ 2 + w.im ^ 2)) z 1| ≤ 2 ∧
      |z.im * fderiv ℝ (fun w : ℂ => Real.log (w.re ^ 2 + w.im ^ 2)) z Complex.I| ≤ 2 := fun z => by
    have hy := z.im_pos
    have h0 : 0 < z.re ^ 2 + z.im ^ 2 := by positivity
    rw [fderiv_logAbs, fderiv_logAbs, abs_div, abs_div, abs_of_pos h0, div_le_iff₀ h0, div_le_iff₀ h0]
    simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
    constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg (z.re - z.im), sq_nonneg (z.re + z.im), sq_nonneg z.re, sq_nonneg z.im]
  have hF' : ∀ i, W (some (i, false)) = 0 ∧ W (some (i, true)) = 0 := fun i => by
    have d1 := defect_grad c1 b1 o1 (fun c y => defect_twist T (c1.of_le (by norm_num)) b1 c hF h1 y) i
    have d2 := defect_grad c2 b2 o1 (fun c y => defect_twist T (c2.of_le (by norm_num)) b2 c hF h1 y) i
    simp only [fderiv_logIm, fderiv_logAbs] at d1 d2
    have k : ∀ᵐ z ∂muN N, W (some (i, false)) z = 0 ∧ W (some (i, true)) z = 0 := by
      filter_upwards [d1, d2, ae_mem_tile N] with z e1 e2 hz
      have e3 : W (some (i, false)) z = 0 := by simpa using e1
      refine ⟨e3, ?_⟩
      rw [e3, mul_zero, add_zero] at e2
      refine (mul_eq_zero.1 e2).resolve_left (Complex.ofReal_ne_zero.2 ?_)
      have hx : 0 < (z i).re := (hz i).1
      have hy := (z i).im_pos
      simp only [Complex.one_re, Complex.one_im]
      positivity
    exact ⟨Lp.ext (by filter_upwards [k, Lp.coeFn_zero ℂ 2 (muN N)] with z a b; rw [a.1, b]; rfl),
      Lp.ext (by filter_upwards [k, Lp.coeFn_zero ℂ 2 (muN N)] with z a b; rw [a.2, b]; rfl)⟩
  rintro (_ | ⟨i, _ | _⟩)
  · exact h1
  · exact (sub_eq_zero.1 (hF' i).1).symm
  · exact (sub_eq_zero.1 (hF' i).2).symm

/-! ## 4. One more insertion at the same instant -/

section kick

variable {a : ℂ → ℝ} (ha : ContDiffOn ℝ 1 a upper) {C : ℝ}
  (hC : ∀ z : ℍ, |z.im * fderiv ℝ a z 1| ≤ C ∧ |z.im * fderiv ℝ a z Complex.I| ≤ C)

include T in
/-- **The components of `e^{is} u` in the form domain**: `∇_k (e^{is} u) = e^{is} (∇_k u + i g_k u)`, for every state `u` of the form domain and every phase of class `C¹` with bounded gradient. `phase_inner` gives the
pairings only. -/
theorem phase_comp (c : Fin N → ℝ) (s : C(Fin N → ℍ, ℝ)) (hs : ∀ᵐ z ∂muN N, s z = phi a c (cz z)) {q q' : QN N} (hq' : embN N q' = phaseOp s (embN N q)) (k : Comp N) :
    (q' : GS N) k = phaseOp s ((q : GS N) k + Complex.I • gradM ha hC c k (embN N q)) := by
  obtain ⟨m, -, hm, -, -⟩ := exp_form T ha hC c s hs
  obtain rfl : q' = m q := embN_injective (hq'.trans (hm q).symm)
  clear hq'
  have hop : ∀ F : HN N, phaseOp s F = phaseOp (phiC ha c) F := fun F => by
    refine Lp.ext ?_
    filter_upwards [hs, phaseOp_ae s F, phaseOp_ae (phiC ha c) F] with z h1 h2 h3
    rw [h2, h3, h1]; rfl
  refine (dense_toQ (N := N)).induction_on (p := fun q => (m q : GS N) k = phaseOp s ((q : GS N) k + Complex.I • gradM ha hC c k (embN N q))) q ?_ fun F => ?_
  · refine isClosed_eq ((continuous_compQ k).comp m.continuous) ?_
    exact (phaseOp s).continuous.comp ((continuous_compQ k).add (((gradM ha hC c k).continuous.comp (embN N).continuous).const_smul Complex.I))
  · obtain ⟨v, hv⟩ := form_mem T (expF_form ha hC c (IsCore.isForm F.2))
    have e : ∀ k, (v : GS N) k = phaseOp s (cv k F + Complex.I • gradM ha hC c k (cv none F)) := fun k => by
      rw [hv, fvec_expF ha hC c (IsCore.isForm F.2), hop]; rfl
    obtain rfl : v = m (toQ F) := embN_injective (by
      rw [hm, embN_apply, e, gradM_none, smul_zero, add_zero]; rfl)
    exact e k

include hC in
/-- The product of two gradients, pointwise. -/
theorem gphi_dot_le {a' : ℂ → ℝ} {C' : ℝ} (hC' : ∀ z : ℍ, |z.im * fderiv ℝ a' z 1| ≤ C' ∧ |z.im * fderiv ℝ a' z Complex.I| ≤ C') (c c' : Fin N → ℝ) (z : Fin N → ℍ) :
    |∑ k, gphi a c k z * gphi a' c' k z| ≤ 2 * C * C' * ∑ i, |c i| * |c' i| := by
  have h1 : ∀ k, |gphi a c k z * gphi a' c' k z| ≤ gbd C c k * gbd C' c' k := fun k => by
    rw [abs_mul]
    exact mul_le_mul (abs_gphi_le hC c k z) (abs_gphi_le hC' c' k z) (abs_nonneg _) ((abs_nonneg _).trans (abs_gphi_le hC c k z))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_))
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, gbd, zero_mul, zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

include T ha hC in
/-- **One more insertion changes the derivative along an insertion by the product of the two gradients**: with `q' = e^{is'} q` the vector of `q'` is `e^{is'} (b + i (∇s · ∇s') q)` (this formula is in the proof; the statement keeps the existence of the vector and the bound), so its norm differs from `‖b‖` by at most
`2 C C' ∑ |c_i| |c'_i| ‖q‖`. The same `β` for the two states. -/
theorem dir_kick {a' : ℂ → ℝ} (hb : ContDiffOn ℝ 1 a' upper) {C' : ℝ} (hC' : ∀ z : ℍ, |z.im * fderiv ℝ a' z 1| ≤ C' ∧ |z.im * fderiv ℝ a' z Complex.I| ≤ C')
    (c c' : Fin N → ℝ) (β : (Fin N → ℍ) → ℝ) (s' : C(Fin N → ℍ, ℝ)) (hs' : ∀ᵐ z ∂muN N, s' z = phi a' c' (cz z)) {q q' : QN N} (hq' : embN N q' = phaseU s' (embN N q))
    {b : HN N} (hbq : IsDir a c β q b) : ∃ b', IsDir a c β q' b' ∧ |‖b'‖ - ‖b‖| ≤ 2 * C * C' * (∑ i, |c i| * |c' i|) * ‖embN N q‖ := by
  have hq1 : embN N q' = phaseOp s' (embN N q) := hq'
  set D : HN N := ∑ k, gradM ha hC c k (gradM hb hC' c' k (embN N q)) with hD
  have hDae : (D : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ((∑ k, gphi a c k z * gphi a' c' k z : ℝ) : ℂ) * embN N q z := by
    filter_upwards [sum_gradM_ae ha hC c (fun k => gradM hb hC' c' k (embN N q)) Finset.univ, ae_all_iff.2 fun k => gradM_ae hb hC' c' k (embN N q)] with z h1 h2
    rw [h1]
    simp only [h2]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨phaseU s' (b + Complex.I • D), ?_, ?_⟩
  · have e : ∀ k, (q' : GS N) k = phaseOp s' ((q : GS N) k + Complex.I • gradM hb hC' c' k (embN N q)) := phase_comp T hb hC' c' s' hs' hq1
    show (phaseOp s' (b + Complex.I • D) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] _
    filter_upwards [phaseOp_ae s' (b + Complex.I • D), Lp.coeFn_add b (Complex.I • D), Lp.coeFn_smul Complex.I D, hDae, hbq, phaseOp_ae s' (embN N q),
      ae_all_iff.2 fun k => phaseOp_ae s' ((q : GS N) k + Complex.I • gradM hb hC' c' k (embN N q)),
      ae_all_iff.2 fun k => Lp.coeFn_add ((q : GS N) k) (Complex.I • gradM hb hC' c' k (embN N q)),
      ae_all_iff.2 fun k => Lp.coeFn_smul Complex.I (gradM hb hC' c' k (embN N q)), ae_all_iff.2 fun k => gradM_ae hb hC' c' k (embN N q)] with z k1 k2 k3 k4 k5 k6 k7 k8 k9 k10
    simp only [e, k7, k8, Pi.add_apply, k9, Pi.smul_apply, k10, smul_eq_mul]
    rw [k1, k2, Pi.add_apply, k3, Pi.smul_apply, k4, k5, hq1, k6, smul_eq_mul]
    have : ∑ k, (gphi a c k z : ℂ) * (Complex.exp ((s' z : ℂ) * Complex.I) * ((q : GS N) k z + Complex.I * ((gphi a' c' k z : ℂ) * embN N q z))) =
        Complex.exp ((s' z : ℂ) * Complex.I) * (∑ k, (gphi a c k z : ℂ) * (q : GS N) k z + Complex.I * ((∑ k, (gphi a c k z : ℂ) * (gphi a' c' k z : ℂ)) * embN N q z)) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [this]
    push_cast
    ring
  · rw [LinearIsometryEquiv.norm_map]
    have h1 : ‖D‖ ≤ 2 * C * C' * (∑ i, |c i| * |c' i|) * ‖embN N q‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [hDae] with z hz
      rw [hz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (gphi_dot_le hC hC' c c' z) (norm_nonneg _)
    have h2 := abs_norm_sub_norm_le (b + Complex.I • D) b
    rw [add_sub_cancel_left, norm_smul, Complex.norm_I, one_mul] at h2
    exact h2.trans h1

end kick

include T in
/-- **In the Gowdy units**: one more insertion, of slope `C'` with a test function bounded by `B'`, at the same instant, changes `|rate| · ‖b‖` by at most `ħZ · C C' L B B'` on a state of norm at most `1`. For `C, C'` bounded that is of the
size `ħZ`; for `C'` of the size `1/√(ħZ)` it is of the size `√(ħZ)`. -/
theorem dir_kick_gowdy {Z : ℝ → ℕ → ℝ} {ħ : ℝ} {n : ℕ} (hn : 0 < ħ * Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs} {a a' : ℂ → ℝ} (ha : ContDiffOn ℝ 1 a upper) {C C' : ℝ}
    (hC : ∀ z : ℍ, |z.im * fderiv ℝ a z 1| ≤ C ∧ |z.im * fderiv ℝ a z Complex.I| ≤ C) {u : ℕ} (ha' : ContDiffOn ℝ 1 a' upper) (hta : ∀ z ∈ tile, a' z = (A n u).1 z)
    (hC' : ∀ z : ℍ, |z.im * fderiv ℝ a' z 1| ≤ C' ∧ |z.im * fderiv ℝ a' z Complex.I| ≤ C') (h h' : Test L) {b₀ b₀' : ℝ} (hb : ∀ x, |h.1 x| ≤ b₀) (hb' : ∀ x, |h'.1 x| ≤ b₀')
    (β : (Fin (n + 1) → ℍ) → ℝ) (t : ℝ) {q q' : QN (n + 1)} (nq : ‖embN (n + 1) q‖ ≤ 1) (hq' : embN (n + 1) q' = phaseU (smear L A n u h') (embN (n + 1) q)) {b : HN (n + 1)}
    (hbq : IsDir a (wgt L n h) β q b) : ∃ b', IsDir a (wgt L n h) β q' b' ∧
      |(|rate L (gRen Z ħ) (cCl ħ) n t| * ‖b'‖ - |rate L (gRen Z ħ) (cCl ħ) n t| * ‖b‖)| ≤ ħ * Z ħ n * (C * C' * L * b₀ * b₀') := by
  obtain ⟨b', h1, h2⟩ := dir_kick T ha hC ha' hC' (wgt L n h) (wgt L n h') β (smear L A n u h') (smear_eq_phi hta h') hq' hbq
  refine ⟨b', h1, ?_⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC UpperHalfPlane.I).1
  have hC0' : 0 ≤ C' := (abs_nonneg _).trans (hC' UpperHalfPlane.I).1
  have hb0 : 0 ≤ b₀ := (abs_nonneg _).trans (hb 0)
  have hb0' : 0 ≤ b₀' := (abs_nonneg _).trans (hb' 0)
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h3 : ∑ i, |wgt L n h i| * |wgt L n h' i| ≤ ((n : ℝ) + 1) * ((L / (n + 1)) ^ 2 * (b₀ * b₀')) := by
    refine (Finset.sum_le_sum (g := fun _ => (L / ((n : ℝ) + 1)) ^ 2 * (b₀ * b₀')) fun i _ => ?_).trans (le_of_eq ?_)
    · rw [wgt, wgt, abs_mul, abs_mul, abs_of_pos (div_pos hL hm)]
      calc _ = (L / ((n : ℝ) + 1)) ^ 2 * (|h.1 (i * (L / (n + 1)))| * |h'.1 (i * (L / (n + 1)))|) := by ring
        _ ≤ _ := by have := hb (i * (L / (n + 1))); have := hb' (i * (L / (n + 1))); gcongr
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
  have h4 : 0 ≤ ∑ i, |wgt L n h i| * |wgt L n h' i| := Finset.sum_nonneg fun _ _ => by positivity
  rw [← mul_sub, abs_mul, abs_abs, gRen_rate n hn hL, abs_of_nonneg (by positivity)]
  calc _ ≤ ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * (2 * C * C' * (((n : ℝ) + 1) * ((L / (n + 1)) ^ 2 * (b₀ * b₀'))) * 1) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
        gcongr
    _ = _ := by field_simp

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.still_of_dirQuiet
#print axioms RH.GravityLaw.RootIILimit.W_const_of_dirQuiet
#print axioms RH.GravityLaw.RootIILimit.no_field_of_dirQuiet
#print axioms RH.GravityLaw.RootIILimit.exists_of_not_dirQuiet
#print axioms RH.GravityLaw.RootIILimit.dirQuiet_zero
#print axioms RH.GravityLaw.RootIILimit.made_mem
#print axioms RH.GravityLaw.RootIILimit.core_dir_floor
#print axioms RH.GravityLaw.RootIILimit.core_dir_moves
#print axioms RH.GravityLaw.RootIILimit.even_static_of_dirQuiet
#print axioms RH.GravityLaw.RootIILimit.split_dir_along
#print axioms RH.GravityLaw.RootIILimit.split_dir_moves
#print axioms RH.GravityLaw.RootIILimit.form_mem
#print axioms RH.GravityLaw.RootIILimit.phase_comp
#print axioms RH.GravityLaw.RootIILimit.dir_kick
#print axioms RH.GravityLaw.RootIILimit.dir_kick_gowdy
