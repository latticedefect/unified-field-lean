import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Vacuum

/-!
# The clauses of the continuum theory

Exact statements about a kernel `K` of correlations on words, on a circle of length `L`.

* `TimeContinuous`, `FieldContinuous`, `TranslationInvariant`, `Clustering`. `FieldContinuous`: the exponentials
  `e^{iΦ_v(h)}` tend to the identity when finitely many derivatives of `h` tend uniformly to `0`; this is what makes `Φ_v` a
  distribution on the circle with values in the self-adjoint operators.
* `RealTime K w w' Φ`: `Φ` is the correlation `⟪w, e^{−ζH} w'⟫` as a function of complex time `ζ`, `Re ζ ≥ 0`; its values at
  `ζ = iτ` are the correlations in real time. `RealTime.unique`: there is at most one.
* `VacCommute`: the vacuum expectation of the commutator of `e^{iΦ_v(h)}` with `e^{iΦ_u(k)}` moved by the real time `τ` is `0`.
* `SpeedOne`: it is `0` when `|τ|` is less than the distance of the supports of `h` and `k` along the circle, and this fails for
  every speed below one. `SpeedOne.rescale`: a theory and the same theory with its time rescaled by `c` both satisfy it only
  if `c = 1`.
* `FreeSpectrum`: the energies in all the correlations are those of finitely many free fields on the circle, massive or massless,
  with the zero modes of massless fields valued in a flat torus. `Interacting` is its negation. `Interacting.moves`: then
  some correlation depends on time.
* `lat_time_continuous`, `lat_field_continuous`, `lat_clustering`, `exists_realTime`: the lattice theories satisfy the clauses
  `TimeContinuous`, `FieldContinuous` and `Clustering`, and have correlations in real time, at every number of points; the
  bounds behind the first and the third are not uniform in it, and the bound behind the second grows with the insertion.

The fields are smeared and enter through exponentials, and their insertions may be rescaled with the number of points. Bounded
functions of the value at one sharp point would not do: `RH.GravityLaw.ManyPoints.FreeModel` shows that for smeared fields
the clauses other than `Interacting` hold together.

On the proof path: what a limit of the lattice theories has to satisfy to be the quantum wave map with speed one.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace NNReal

/-! ## 1. Continuity, translations, vacuum -/

variable {L : ℝ}

/-- The Euclidean evolution is strongly continuous at time `0`: the Hamiltonian of the limit exists. -/
def TimeContinuous (K : List (Letter L) → List (Letter L) → ℂ) : Prop :=
  ∀ w, Tendsto (fun t : ℝ≥0 => K w (Letter.evolve t :: w)) (𝓝 0) (𝓝 (K w w))

/-- The derivatives of `h` of order at most `r` are bounded by `δ`. -/
def Test.Small (r : ℕ) (δ : ℝ) (h : Test L) : Prop := ∀ j ≤ r, ∀ x, |iteratedDeriv j h.1 x| ≤ δ

/-- **The smeared fields are continuous in the test function**: `e^{iΦ_v(h)}` tends strongly to the identity when finitely many
derivatives of `h` tend uniformly to `0`. -/
def FieldContinuous (K : List (Letter L) → List (Letter L) → ℂ) : Prop :=
  ∀ (v : ℕ) (w : List (Letter L)) (η : ℝ), 0 < η → ∃ (r : ℕ) (δ : ℝ), 0 < δ ∧
    ∀ h : Test L, Test.Small r δ h → ‖K w (Letter.weyl v h :: w) - K w w‖ ≤ η

/-- The correlations are invariant under every rotation of the circle. -/
def TranslationInvariant (K : List (Letter L) → List (Letter L) → ℂ) : Prop :=
  ∀ (a : ℝ) (w w' : List (Letter L)), K (w.map (Letter.shift a)) (w'.map (Letter.shift a)) = K w w'

/-- The vacuum is the only state of lowest energy: correlations factorise at large times. -/
def Clustering (K : List (Letter L) → List (Letter L) → ℂ) : Prop :=
  ∀ w w', Tendsto (fun t : ℝ≥0 => K w (Letter.evolve t :: w')) atTop (𝓝 (K w [] * K [] w'))

/-! ## 2. Real time and the speed of signals -/

/-- `Φ` is the correlation `⟪w, e^{−ζH} w'⟫` in complex time: holomorphic for `Re ζ > 0`, continuous for `Re ζ ≥ 0`, and equal to
the Euclidean correlation at real `ζ = t ≥ 0`. Its values at `ζ = iτ` are the correlations at real time `τ`. -/
structure RealTime (K : List (Letter L) → List (Letter L) → ℂ) (w w' : List (Letter L)) (Φ : ℂ → ℂ) : Prop where
  holo : DiffContOnCl ℂ Φ {ζ : ℂ | 0 < ζ.re}
  euclid : ∀ t : ℝ≥0, Φ ((t : ℝ) : ℂ) = K w (Letter.evolve t :: w')

/-- **The correlation in real time is determined by the Euclidean one.** -/
theorem RealTime.unique {K : List (Letter L) → List (Letter L) → ℂ} {w w' : List (Letter L)} {Φ Ψ : ℂ → ℂ} (h1 : RealTime K w w' Φ)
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

/-- **The vacuum expectation of the commutator vanishes at real time separation `τ`.** With `W_v(h) = e^{iΦ_v(h)}` and
`W_u(k)(τ) = e^{iτH} W_u(k) e^{−iτH}`, `Φ(−iτ) = ⟪W_v(−h)Ω, e^{iτH} W_u(k)Ω⟫ = ⟪Ω, W_v(h) W_u(k)(τ) Ω⟫` and
`Ψ(iτ) = ⟪W_u(−k)Ω, e^{−iτH} W_v(h)Ω⟫ = ⟪Ω, W_u(k)(τ) W_v(h) Ω⟫`; the clause is their equality. -/
def VacCommute (K : List (Letter L) → List (Letter L) → ℂ) (v u : ℕ) (h k : Test L) (τ : ℝ) : Prop :=
  ∃ Φ Ψ, RealTime K [Letter.weyl v (-h)] [Letter.weyl u k] Φ ∧ RealTime K [Letter.weyl u (-k)] [Letter.weyl v h] Ψ ∧
    Φ ((-τ : ℝ) * Complex.I) = Ψ (τ * Complex.I)

/-- It does not vanish: the real-time correlations exist and differ. -/
def VacNotCommute (K : List (Letter L) → List (Letter L) → ℂ) (v u : ℕ) (h k : Test L) (τ : ℝ) : Prop :=
  ∃ Φ Ψ, RealTime K [Letter.weyl v (-h)] [Letter.weyl u k] Φ ∧ RealTime K [Letter.weyl u (-k)] [Letter.weyl v h] Ψ ∧
    Φ ((-τ : ℝ) * Complex.I) ≠ Ψ (τ * Complex.I)

theorem VacNotCommute.not {K : List (Letter L) → List (Letter L) → ℂ} {v u : ℕ} {h k : Test L} {τ : ℝ}
    (H : VacNotCommute K v u h k τ) : ¬ VacCommute K v u h k τ := by
  rintro ⟨Φ', Ψ', a, b, c⟩
  obtain ⟨Φ, Ψ, a', b', c'⟩ := H
  exact c' (by rw [a'.unique a, b'.unique b, c])

/-- The supports of `h` and `k` are farther apart along the circle than `d`. -/
def Apart (h k : Test L) (d : ℝ) : Prop := ∀ x y, h.1 x ≠ 0 → k.1 y ≠ 0 → d < circDist L x y

/-- **Signals travel with speed one.** The commutator of the exponentials of two smeared fields, one of them moved by the real
time `τ`, has vacuum expectation `0` when `|τ|` is less than the distance of the supports along the circle; and for every
`c < 1` there are smeared fields for which it does not vanish although `c |τ|` is less than the distance, so that the speed is
not smaller than one. -/
def SpeedOne (K : List (Letter L) → List (Letter L) → ℂ) : Prop :=
  (∀ (v u : ℕ) (h k : Test L) (τ : ℝ), Apart h k |τ| → VacCommute K v u h k τ) ∧
  ∀ c : ℝ, 0 < c → c < 1 → ∃ (v u : ℕ) (h k : Test L) (τ : ℝ), Apart h k (c * |τ|) ∧ VacNotCommute K v u h k τ

/-- A letter with the time multiplied by `c`. -/
def Letter.speed (c : ℝ≥0) : Letter L → Letter L
  | Letter.evolve t => Letter.evolve (c * t)
  | Letter.weyl v h => Letter.weyl v h

/-- The theory with the Hamiltonian multiplied by `c`: signals travel `c` times as fast. -/
def rescale (c : ℝ≥0) (K : List (Letter L) → List (Letter L) → ℂ) (w w' : List (Letter L)) : ℂ :=
  K (w.map (Letter.speed c)) (w'.map (Letter.speed c))

theorem RealTime.rescale {K : List (Letter L) → List (Letter L) → ℂ} {v u : ℕ} {h k : Test L} {Φ : ℂ → ℂ} {c : ℝ≥0}
    (hc : 0 < c) (H : RealTime K [Letter.weyl v h] [Letter.weyl u k] Φ) :
    RealTime (rescale c K) [Letter.weyl v h] [Letter.weyl u k] fun ζ => Φ (((c : ℝ) : ℂ) * ζ) where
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

/-- In the rescaled theory the commutator at time `τ` is that of the theory at time `c τ`. -/
theorem VacNotCommute.rescale {K : List (Letter L) → List (Letter L) → ℂ} {v u : ℕ} {h k : Test L} {τ : ℝ} {c : ℝ≥0}
    (hc : 0 < c) (H : VacNotCommute K v u h k (c * τ)) : VacNotCommute (rescale c K) v u h k τ := by
  obtain ⟨Φ, Ψ, a, b, d⟩ := H
  refine ⟨_, _, a.rescale hc, b.rescale hc, ?_⟩
  have e : ∀ τ : ℝ, ((c : ℝ) : ℂ) * ((τ : ℂ) * Complex.I) = ((c * τ : ℝ) : ℂ) * Complex.I := fun τ => by push_cast; ring
  simp only [e]
  rwa [mul_neg]

theorem VacCommute.rescale {K : List (Letter L) → List (Letter L) → ℂ} {v u : ℕ} {h k : Test L} {τ : ℝ} {c : ℝ≥0}
    (hc : 0 < c) (H : VacCommute K v u h k (c * τ)) : VacCommute (rescale c K) v u h k τ := by
  obtain ⟨Φ, Ψ, a, b, d⟩ := H
  refine ⟨_, _, a.rescale hc, b.rescale hc, ?_⟩
  have e : ∀ τ : ℝ, ((c : ℝ) : ℂ) * ((τ : ℂ) * Complex.I) = ((c * τ : ℝ) : ℂ) * Complex.I := fun τ => by push_cast; ring
  simp only [e]
  rwa [mul_neg]

/-- **The clause fixes the speed**: if a theory satisfies it, the theory with the Hamiltonian multiplied by `c > 0` satisfies
it only for `c = 1`. -/
theorem SpeedOne.rescale {K : List (Letter L) → List (Letter L) → ℂ} (H : SpeedOne K) {c : ℝ≥0} (hc : 0 < c)
    (H' : SpeedOne (rescale c K)) : c = 1 := by
  have hc' : (0 : ℝ) < c := hc
  rcases lt_trichotomy (c : ℝ) 1 with h | h | h
  · -- slower: the clause for the rescaled theory asks for a signal faster than `c`
    exfalso
    obtain ⟨v, u, f, k, τ, h1, h2⟩ := H'.2 c hc' h
    exact h2.not ((H.1 v u f k (c * τ) (by rwa [abs_mul, abs_of_pos hc'])).rescale hc)
  · exact_mod_cast h
  · -- faster: a signal of the first theory outruns speed one in the second
    exfalso
    obtain ⟨v, u, f, k, τ, h1, h2⟩ := H.2 (c : ℝ)⁻¹ (inv_pos.2 hc') (inv_lt_one_of_one_lt₀ h)
    have h3 := H'.1 v u f k ((c : ℝ)⁻¹ * τ) (by rwa [abs_mul, abs_of_pos (inv_pos.2 hc')])
    refine VacNotCommute.not (VacNotCommute.rescale hc ?_) h3
    rwa [mul_inv_cancel_left₀ hc'.ne']

/-! ## 3. Free fields -/

/-- The energy of a quantum of momentum `2πk/L` of a free field of mass `m`. -/
def quantum (L m : ℝ) (k : ℤ) : ℝ := √(m ^ 2 + (2 * π * k / L) ^ 2)

/-- **The energies of finitely many free fields on the circle**: sums of the energies `√(m_j² + (2πk/L)²)` of quanta, plus the
energy `∑ n_a Q_ab n_b` of the zero modes, momenta and windings, of massless fields valued in a flat torus. -/
def freeEnergies (L : ℝ) {r q : ℕ} (m : Fin r → ℝ) (Q : Matrix (Fin q) (Fin q) ℝ) : Set ℝ :=
  {E | ∃ n : Fin q → ℤ, ∃ e ∈ AddSubmonoid.closure (range fun p : Fin r × ℤ => quantum L (m p.1) p.2),
    E = (∑ a, ∑ b, (n a : ℝ) * Q a b * n b) + e}

/-- **The theory has the spectrum of free fields**: there are finitely many free fields on the circle such that every correlation
is, as a function of the Euclidean time between the two words, a sum of exponentials `e^{−tE}` with `E` among their energies.
Every function of free fields, smeared or not, has correlations of this form. -/
def FreeSpectrum (K : List (Letter L) → List (Letter L) → ℂ) : Prop :=
  ∃ (r q : ℕ) (m : Fin r → ℝ) (Q : Matrix (Fin q) (Fin q) ℝ), (∀ j, 0 ≤ m j) ∧ Q.PosDef ∧ ∀ w w', ∃ (ι : Type)
    (E : ι → ℝ) (c : ι → ℂ), (∀ i, E i ∈ freeEnergies L m Q) ∧ ∀ t : ℝ≥0, 0 < t →
      HasSum (fun i => c i * ((Real.exp (-(t * E i)) : ℝ) : ℂ)) (K w (Letter.evolve t :: w'))

/-- **The spectrum is not that of finitely many free fields.** -/
def Interacting (K : List (Letter L) → List (Letter L) → ℂ) : Prop := ¬ FreeSpectrum K

theorem posDef_empty : (0 : Matrix (Fin 0) (Fin 0) ℝ).PosDef :=
  ⟨Subsingleton.elim _ _, fun x hx => absurd (Subsingleton.elim x 0) hx⟩

/-- In particular the fields move: some correlation depends on time. -/
theorem Interacting.moves {K : List (Letter L) → List (Letter L) → ℂ} (H : Interacting K) :
    ∃ (w w' : List (Letter L)) (r t : ℝ≥0), 0 < r ∧ r < t ∧ K w (Letter.evolve r :: w') ≠ K w (Letter.evolve t :: w') := by
  by_contra hc
  push Not at hc
  refine H ⟨0, 0, Fin.elim0, 0, fun j => j.elim0, posDef_empty, fun w w' => ⟨Unit, fun _ => 0,
    fun _ => K w (Letter.evolve 1 :: w'), fun _ => ⟨Fin.elim0, 0, zero_mem _, by simp⟩, fun t ht => ?_⟩⟩
  have e : K w (Letter.evolve t :: w') = K w (Letter.evolve 1 :: w') := by
    rcases lt_trichotomy t 1 with h | h | h
    · exact hc w w' t 1 ht h
    · rw [h]
    · exact (hc w w' 1 t one_pos h).symm
  rw [e]
  simp

/-! ## 4. Sums of exponentials -/

/-- A sum of exponentials `∑ A_k e^{−ζE_k}` with `∑ |A_k| < ∞` and `E_k ≥ 0` is holomorphic for `Re ζ > 0` and continuous for
`Re ζ ≥ 0`. -/
theorem diffContOnCl_tsum_exp {ι : Type*} {A : ι → ℂ} (hs : Summable fun k => ‖A k‖) {E : ι → ℝ} (hE : ∀ k, 0 ≤ E k) :
    DiffContOnCl ℂ (fun ζ : ℂ => ∑' k, A k * Complex.exp (-(ζ * (E k : ℂ)))) {ζ : ℂ | 0 < ζ.re} := by
  have hF : ∀ k (ζ : ℂ), 0 ≤ ζ.re → ‖A k * Complex.exp (-(ζ * (E k : ℂ)))‖ ≤ ‖A k‖ := fun k ζ hζ => by
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.re_mul_ofReal]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hζ (hE k))))
  have hd : ∀ k, Differentiable ℂ fun ζ : ℂ => A k * Complex.exp (-(ζ * (E k : ℂ))) := fun k => by fun_prop
  refine ⟨?_, ?_⟩
  · exact Complex.differentiableOn_tsum_of_summable_norm hs (fun k => (hd k).differentiableOn)
      (isOpen_lt continuous_const Complex.continuous_re) fun k ζ hζ => hF k ζ (le_of_lt hζ)
  · refine (continuousOn_tsum (fun k => (hd k).continuous.continuousOn) hs fun k ζ hζ => hF k ζ ?_)
    have : closure {ζ : ℂ | 0 < ζ.re} ⊆ {ζ : ℂ | 0 ≤ ζ.re} :=
      closure_minimal (fun ζ (h : 0 < ζ.re) => h.le) (isClosed_le continuous_const Complex.continuous_re)
    exact this hζ

/-! ## 5. The lattice theories -/

section lattice

variable {κ : Type*} (T : WaveSystem κ) (g : ℕ → ℝ) (A : ℕ → ℕ → Obs)

/-- At every number of points the evolution is continuous at time `0`. -/
theorem lat_time_continuous (n : ℕ) : TimeContinuous (latK T L g A n) := fun w => latK_time_continuous T g A n w w

/-- **At every number of points the fields are continuous in the test function.** -/
theorem lat_field_continuous (hL : 0 < L) (n : ℕ) : FieldContinuous (latK T L g A n) := fun v w η hη => by
  have hp : 0 < L * (‖(A n v).1‖ + 1) := by positivity
  refine ⟨0, η / (L * (‖(A n v).1‖ + 1)), by positivity, fun h hh => ?_⟩
  refine (latK_field_sub_le T g A hL.le n v h (fun x => by simpa using hh 0 le_rfl x) w w).trans ?_
  have h1 : L * (η / (L * (‖(A n v).1‖ + 1))) * ‖(A n v).1‖ = η * (‖(A n v).1‖ / (‖(A n v).1‖ + 1)) := by field_simp
  rw [h1]
  exact mul_le_of_le_one_right hη.le (div_le_one_of_le₀ (by linarith) (by positivity))

/-- At every number of points correlations factorise at large times. -/
theorem lat_clustering (hL : 0 < L) (n : ℕ) (hg : 0 < g n) : Clustering (latK T L g A n) := latK_clusters T g A hL n hg

/-- **At every number of points the correlations continue to real time.** -/
theorem exists_realTime (n : ℕ) (w w' : List (Letter L)) : ∃ Φ, RealTime (latK T L g A n) w w' Φ := by
  set hε := epsL_nonneg g n
  set b := eigB T (n + 1) hε with hb
  let E : ℕ → ℝ := fun k => scaleL L g n * (lamN T (n + 1) k (epsL g n) - lamN T (n + 1) 0 (epsL g n))
  have hE : ∀ k, 0 ≤ E k := fun k => mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (lamN_mono T (n + 1) hε (Nat.zero_le k)))
  let X := b.repr (word T L g A n w)
  let Y := b.repr (word T L g A n w')
  have hs : Summable fun k => ‖conj (X k) * Y k‖ := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
      ((Evolution.memL2_iff.1 (lp.memℓp X)).add (Evolution.memL2_iff.1 (lp.memℓp Y)))
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖X k‖ - ‖Y k‖), sq_nonneg ‖X k‖, sq_nonneg ‖Y k‖]
  refine ⟨_, ⟨diffContOnCl_tsum_exp hs hE, fun t => ?_⟩⟩
  show _ = ⟪word T L g A n w, heat T (n + 1) hε (scaleL L g n) t (word T L g A n w')⟫_ℂ
  rw [← b.repr.inner_map_map, lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  rw [RCLike.inner_apply, heat, ← hb, Evolution.repr_diag, decay]
  simp only [X, Y, E]
  push_cast
  rw [show ((t : ℝ) : ℂ) * (((scaleL L g n : ℝ≥0) : ℝ) * (lamN T (n + 1) k (epsL g n) - lamN T (n + 1) 0 (epsL g n))) =
    ((t : ℝ) : ℂ) * ((scaleL L g n : ℝ≥0) : ℝ) * (lamN T (n + 1) k (epsL g n) - lamN T (n + 1) 0 (epsL g n)) by ring]
  ring

end lattice

end RH.GravityLaw.ManyPoints
