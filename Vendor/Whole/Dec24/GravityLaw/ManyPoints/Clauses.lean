import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Vacuum

/-!
# The clauses of the continuum theory

Exact statements about a kernel `K` of correlations on words, on a circle of length `L`.

* `TimeContinuous`, `SpaceContinuous`, `TranslationInvariant`, `Clustering`.
* `RealTime K w w' Φ`: `Φ` is the correlation `⟪w, e^{−ζH} w'⟫` as a function of complex time `ζ`, `Re ζ ≥ 0`; its values at
  `ζ = iτ` are the correlations in real time. `RealTime.unique`: there is at most one.
* `SpeedOne`: the vacuum expectation of the commutator of two fields vanishes when their separation in real time is less than
  their distance along the circle, and this fails for every speed below one. `SpeedOne.rescale`: a theory and the same theory
  with its time rescaled by `c` both satisfy it only if `c = 1`.
* `FreeTwoPoint`: the two-point functions of all observables are power series in finitely many free massive propagators on the
  circle; it holds for functions of free fields. `Interacting` is its negation. `Interacting.moves`: then some two-point function
  depends on time.
* `lat_time_continuous`, `lat_clustering`, `exists_realTime`: the lattice theories satisfy the clauses `TimeContinuous` and
  `Clustering`, and have correlations in real time, at every number of points; the bounds behind them are not uniform in
  it.

On the proof path: what a limit of the lattice theories has to satisfy to be the quantum wave map with speed one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace NNReal

/-! ## 1. Continuity, translations, vacuum -/

/-- The Euclidean evolution is strongly continuous at time `0`: the Hamiltonian of the limit exists. -/
def TimeContinuous (K : List Letter → List Letter → ℂ) : Prop :=
  ∀ w, Tendsto (fun t : ℝ≥0 => K w (Letter.evolve t :: w)) (𝓝 0) (𝓝 (K w w))

/-- The fields after a positive time are continuous along the circle. -/
def SpaceContinuous (K : List Letter → List Letter → ℂ) : Prop :=
  ∀ (t : ℝ≥0) (f : Obs) (w w' : List Letter), 0 < t →
    Continuous fun x : ℝ => K w (Letter.evolve t :: Letter.field x f :: Letter.evolve t :: w')

/-- The correlations are invariant under every rotation of the circle. -/
def TranslationInvariant (K : List Letter → List Letter → ℂ) : Prop :=
  ∀ (a : ℝ) (w w' : List Letter), K (w.map (Letter.shift a)) (w'.map (Letter.shift a)) = K w w'

/-- The vacuum is the only state of lowest energy: correlations factorise at large times. -/
def Clustering (K : List Letter → List Letter → ℂ) : Prop :=
  ∀ w w', Tendsto (fun t : ℝ≥0 => K w (Letter.evolve t :: w')) atTop (𝓝 (K w [] * K [] w'))

/-- The connected two-point function of the observable `f` at time separation `t` and space separation `x`. -/
def connTwo (K : List Letter → List Letter → ℂ) (f : Obs) (t : ℝ≥0) (x : ℝ) : ℝ :=
  (K [Letter.field 0 f] [Letter.evolve t, Letter.field x f]).re - (K [] [Letter.field 0 f] * K [] [Letter.field x f]).re

/-- An observable that is not constant on the half plane. -/
def Obs.Nonconstant (f : Obs) : Prop := ∃ z w : ℍ, f.1 z ≠ f.1 w

/-! ## 2. Real time and the speed of signals -/

/-- `Φ` is the correlation `⟪w, e^{−ζH} w'⟫` in complex time: holomorphic for `Re ζ > 0`, continuous for `Re ζ ≥ 0`, and equal to
the Euclidean correlation at real `ζ = t ≥ 0`. Its values at `ζ = iτ` are the correlations at real time `τ`. -/
structure RealTime (K : List Letter → List Letter → ℂ) (w w' : List Letter) (Φ : ℂ → ℂ) : Prop where
  holo : DiffContOnCl ℂ Φ {ζ : ℂ | 0 < ζ.re}
  euclid : ∀ t : ℝ≥0, Φ ((t : ℝ) : ℂ) = K w (Letter.evolve t :: w')

/-- **The correlation in real time is determined by the Euclidean one.** -/
theorem RealTime.unique {K : List Letter → List Letter → ℂ} {w w' : List Letter} {Φ Ψ : ℂ → ℂ} (h1 : RealTime K w w' Φ)
    (h2 : RealTime K w w' Ψ) (τ : ℝ) : Φ (τ * Complex.I) = Ψ (τ * Complex.I) := by
  have hO : IsOpen {ζ : ℂ | 0 < ζ.re} := isOpen_lt continuous_const Complex.continuous_re
  have hP : IsPreconnected {ζ : ℂ | 0 < ζ.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hmem : (1 : ℂ) ∈ {ζ : ℂ | 0 < ζ.re} := by simp
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (1 : ℂ), Φ ζ = Ψ ζ := by
    have hc : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have : (1 : ℝ) < t := ht
        exact fun h => this.ne' (by exact_mod_cast (show (t : ℂ) = 1 from h))
    refine hc.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h0 : (0 : ℝ) ≤ t := le_trans zero_le_one (le_of_lt ht)
    exact (h1.euclid ⟨t, h0⟩).trans (h2.euclid ⟨t, h0⟩).symm
  have hin : EqOn Φ Ψ {ζ : ℂ | 0 < ζ.re} :=
    (h1.holo.differentiableOn.analyticOnNhd hO).eqOn_of_preconnected_of_frequently_eq
      (h2.holo.differentiableOn.analyticOnNhd hO) hP hmem hfreq
  refine hin.of_subset_closure h1.holo.continuousOn h2.holo.continuousOn subset_closure Subset.rfl ?_
  rw [Complex.closure_setOfPred_lt_re]
  simp

/-- The distance of two points along the circle of length `L`. -/
def circDist (L x y : ℝ) : ℝ := ‖((x - y : ℝ) : AddCircle L)‖

/-- **Signals travel with speed one.** For two observables of the fields at `x` and `y`, `Im Φ(iτ)` is, up to a factor
`2i`, the vacuum expectation of the commutator of the field at `x` and the field at `y` at the real time `τ` later. It vanishes
when `|τ|` is less than the distance of `x` and `y` along the circle; and for every `c < 1` there are fields for which it does
not vanish although `c |τ|` is less than the distance, so that the speed is not smaller than one. -/
def SpeedOne (L : ℝ) (K : List Letter → List Letter → ℂ) : Prop :=
  (∀ (f h : Obs) (x y : ℝ), ∃ Φ, RealTime K [Letter.field x f] [Letter.field y h] Φ ∧
    ∀ τ : ℝ, |τ| < circDist L x y → (Φ (τ * Complex.I)).im = 0) ∧
  ∀ c : ℝ, 0 < c → c < 1 → ∃ (f h : Obs) (x y τ : ℝ) (Φ : ℂ → ℂ), RealTime K [Letter.field x f] [Letter.field y h] Φ ∧
    c * |τ| < circDist L x y ∧ (Φ (τ * Complex.I)).im ≠ 0

/-- A letter with the time multiplied by `c`. -/
def Letter.speed (c : ℝ≥0) : Letter → Letter
  | Letter.evolve t => Letter.evolve (c * t)
  | Letter.field x f => Letter.field x f

/-- The theory with the Hamiltonian multiplied by `c`: signals travel `c` times as fast. -/
def rescale (c : ℝ≥0) (K : List Letter → List Letter → ℂ) (w w' : List Letter) : ℂ :=
  K (w.map (Letter.speed c)) (w'.map (Letter.speed c))

theorem RealTime.rescale {K : List Letter → List Letter → ℂ} {f h : Obs} {x y : ℝ} {Φ : ℂ → ℂ} {c : ℝ≥0} (hc : 0 < c)
    (H : RealTime K [Letter.field x f] [Letter.field y h] Φ) :
    RealTime (rescale c K) [Letter.field x f] [Letter.field y h] fun ζ => Φ (((c : ℝ) : ℂ) * ζ) where
  holo := by
    have hm : MapsTo (fun ζ : ℂ => ((c : ℝ) : ℂ) * ζ) {ζ : ℂ | 0 < ζ.re} {ζ : ℂ | 0 < ζ.re} := fun ζ hζ => by
      show 0 < (((c : ℝ) : ℂ) * ζ).re
      rw [Complex.re_ofReal_mul]
      exact mul_pos hc hζ
    exact H.holo.comp ((differentiable_id.const_mul _).diffContOnCl) hm
  euclid t := by
    have := H.euclid (c * t)
    rw [NNReal.coe_mul, Complex.ofReal_mul] at this
    exact this

/-- **The clause fixes the speed**: if a theory satisfies it, the theory with the Hamiltonian multiplied by `c > 0` satisfies
it only for `c = 1`. -/
theorem SpeedOne.rescale {L : ℝ} {K : List Letter → List Letter → ℂ} (H : SpeedOne L K) {c : ℝ≥0} (hc : 0 < c)
    (H' : SpeedOne L (rescale c K)) : c = 1 := by
  have hc' : (0 : ℝ) < c := hc
  have e : ∀ τ : ℝ, ((c : ℝ) : ℂ) * ((τ : ℂ) * Complex.I) = ((c * τ : ℝ) : ℂ) * Complex.I := fun τ => by push_cast; ring
  rcases lt_trichotomy (c : ℝ) 1 with h | h | h
  · -- slower: the clause for the rescaled theory asks for a signal faster than `c`
    exfalso
    obtain ⟨f, g, x, y, τ, Φ, h1, h2, h3⟩ := H'.2 c hc' h
    obtain ⟨Ψ, k1, k2⟩ := H.1 f g x y
    rw [h1.unique (k1.rescale hc) τ, e, k2 _ (by rwa [abs_mul, abs_of_pos hc'])] at h3
    exact h3 rfl
  · exact_mod_cast h
  · -- faster: a signal of the first theory outruns speed one in the second
    exfalso
    obtain ⟨f, g, x, y, τ, Φ, h1, h2, h3⟩ := H.2 (c : ℝ)⁻¹ (inv_pos.2 hc') (inv_lt_one_of_one_lt₀ h)
    obtain ⟨Ψ, k1, k2⟩ := H'.1 f g x y
    have h4 := k2 ((c : ℝ)⁻¹ * τ) (by rwa [abs_mul, abs_of_pos (inv_pos.2 hc')])
    rw [k1.unique (h1.rescale hc), e, mul_inv_cancel_left₀ hc'.ne'] at h4
    exact h3 h4

/-! ## 3. Free fields -/

/-- The propagator of a free field of mass `m` on the circle of length `L`, at one point of space and Euclidean time `t`:
`∑_k e^{−ω_k t}/(2 L ω_k)`, `ω_k² = m² + (2πk/L)²`. -/
def freeProp (L m t : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-(√(m ^ 2 + (2 * π * k / L) ^ 2) * t)) / (2 * L * √(m ^ 2 + (2 * π * k / L) ^ 2))

/-- **The two-point functions are those of functions of free fields**: there are finitely many masses such that the connected
two-point function in time of every observable is a power series in the free propagators of these masses. For a normal-ordered
function of Gaussian fields this is the expansion in contractions; it is the form that the list `wickProfile` of the
Yang–Mills target has for polynomials. -/
def FreeTwoPoint (L : ℝ) (K : List Letter → List Letter → ℂ) : Prop :=
  ∃ (r : ℕ) (m : Fin r → ℝ), (∀ j, 0 < m j) ∧ ∀ f : Obs, ∃ a : (Fin r → ℕ) → ℝ, ∀ t : ℝ≥0, 0 < t →
    HasSum (fun n : Fin r → ℕ => a n * ∏ j, freeProp L (m j) t ^ n j) (connTwo K f t 0)

/-- **The limit is not a theory of functions of free fields.** -/
def Interacting (L : ℝ) (K : List Letter → List Letter → ℂ) : Prop := ¬ FreeTwoPoint L K

/-- In particular the fields move: some connected two-point function depends on time. -/
theorem Interacting.moves {L : ℝ} {K : List Letter → List Letter → ℂ} (H : Interacting L K) :
    ∃ (f : Obs) (r t : ℝ≥0), 0 < r ∧ r < t ∧ connTwo K f r 0 ≠ connTwo K f t 0 := by
  by_contra hc
  push Not at hc
  refine H ⟨0, Fin.elim0, fun j => j.elim0, fun f => ⟨fun _ => connTwo K f 1 0, fun t ht => ?_⟩⟩
  have e : connTwo K f t 0 = connTwo K f 1 0 := by
    rcases lt_trichotomy t 1 with h | h | h
    · exact hc f t 1 ht h
    · rw [h]
    · exact (hc f 1 t one_pos h).symm
  rw [e]
  have h1 := hasSum_unique fun _ : Fin 0 → ℕ => connTwo K f 1 0
  simpa only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] using h1

/-! ## 4. The lattice theories -/

section lattice

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ} (g : ℕ → ℝ)

/-- At every number of points the evolution is continuous at time `0`. -/
theorem lat_time_continuous (n : ℕ) : TimeContinuous (latK T L g n) := fun w => latK_time_continuous T g n w w

/-- At every number of points correlations factorise at large times. -/
theorem lat_clustering (hL : 0 < L) (n : ℕ) (hg : 0 < g n) : Clustering (latK T L g n) := latK_clusters T g hL n hg

/-- **At every number of points the correlations continue to real time.** -/
theorem exists_realTime (n : ℕ) (w w' : List Letter) : ∃ Φ, RealTime (latK T L g n) w w' Φ := by
  set hε := epsL_nonneg g n
  set b := eigB T (n + 1) hε with hb
  let E : ℕ → ℝ := fun k => scaleL L g n * (lamN T (n + 1) k (epsL g n) - lamN T (n + 1) 0 (epsL g n))
  have hE : ∀ k, 0 ≤ E k := fun k => mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (lamN_mono T (n + 1) hε (Nat.zero_le k)))
  let A := b.repr (word T L g n w)
  let B := b.repr (word T L g n w')
  let F : ℕ → ℂ → ℂ := fun k ζ => conj (A k) * (Complex.exp (-(ζ * (E k : ℂ))) * B k)
  have hs : Summable fun k => ‖A k‖ * ‖B k‖ := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((Evolution.memL2_iff.1 (lp.memℓp A)).add (Evolution.memL2_iff.1 (lp.memℓp B)))
    nlinarith [sq_nonneg (‖A k‖ - ‖B k‖), sq_nonneg ‖A k‖, sq_nonneg ‖B k‖]
  have hF : ∀ k ζ, 0 ≤ ζ.re → ‖F k ζ‖ ≤ ‖A k‖ * ‖B k‖ := fun k ζ hζ => by
    simp only [F]
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ?_) (norm_nonneg _)
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hζ (hE k)))
  have hd : ∀ k, Differentiable ℂ (F k) := fun k => by simp only [F]; fun_prop
  refine ⟨fun ζ => ∑' k, F k ζ, ⟨⟨?_, ?_⟩, fun t => ?_⟩⟩
  · exact Complex.differentiableOn_tsum_of_summable_norm hs (fun k => (hd k).differentiableOn)
      (isOpen_lt continuous_const Complex.continuous_re) fun k ζ hζ => hF k ζ (le_of_lt hζ)
  · refine (continuousOn_tsum (fun k => (hd k).continuous.continuousOn) hs fun k ζ hζ => hF k ζ ?_)
    have : closure {ζ : ℂ | 0 < ζ.re} ⊆ {ζ : ℂ | 0 ≤ ζ.re} :=
      closure_minimal (fun ζ (h : 0 < ζ.re) => h.le) (isClosed_le continuous_const Complex.continuous_re)
    exact this hζ
  · show _ = ⟪word T L g n w, heat T (n + 1) hε (scaleL L g n) t (word T L g n w')⟫_ℂ
    rw [← b.repr.inner_map_map, lp.inner_eq_tsum]
    refine tsum_congr fun k => ?_
    rw [RCLike.inner_apply, heat, ← hb, Evolution.repr_diag, decay, mul_comm]
    simp only [F, A, B, E]
    congr 2
    push_cast
    congr 1
    ring

end lattice

end RH.GravityLaw.ManyPoints
