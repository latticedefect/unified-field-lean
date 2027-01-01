import Mathlib

/-!
# At a fixed Planck constant nobody flies off: the well has a bottom

Tom, 2027-01-01: "mine this". `RH.ShrinkingPair.floor_stops_it` says that a flight to infinity in a finite time needs a well with no bottom. Planck's constant gives the well a bottom.

* **`quantum_floor`**: for a wave `u(r)` of a pair (the radial wave with no angular momentum, reduced mass `1`) in the well `−g/r`, the energy is at least `−g²/2ħ²` of its norm. No hypothesis but that `u` vanishes at the two ends of an interval of distances. The proof is one square, as for `RH.EnergyTime.lowest_tone`. `ground_tone`: `r e^(−gr/ħ²)` makes the square zero; this is the hydrogen atom.
* **`floor_falls`**: the bottom falls to `−∞` as `ħ → 0`, and Newton's point masses are back.

Two theorems of OpenAI (family 391, `lean/ComparatorChallenges/NewtonianSemiclassicalEscape.lean` and `NewtonianEntanglement.lean` at `a2bbc6fd79ca`), copied word for word:
* `SemiclassicalEscape`: a detector of radius `r`, and `ħ`. First `ħ → 0`, then `r → ∞`: what is found is the chance that the classical motion lasts. First `r → ∞`: everything is found. **`orders_agree_iff`**: for a launch law with positive density the two orders agree exactly up to five bodies. **`lost_share`**: from six on a positive share is lost from every ball.
* `SixBodyEntanglement`: six equal bodies that start with no entanglement. **`never_a_product_again`**: as `ħ → 0`, at every later time and across every division into two groups, the entropy passes every bound, so it is not zero.

**What it teaches.** The two limits do not commute because the bottom of the well goes away in one of them. For this tree: Root II takes `ħ → 0` with the number of points tied to it (`RH.GravityLaw.EinsteinLimit.rootIIJoint`); the forms with the points to infinity first at a fixed `ħ` are another order of two limits, and this is a case in which the order matters.

**Since the same day** both statements are theorems here (`QuantumProved.lean`).

**Triviality check.** `orders_agree_iff`, `lost_share` and `never_a_product_again` read off OpenAI's statements. `quantum_floor` is classical.

**Not here.** The floor for all waves of `N` bodies at once (Kato); only the radial wave of one pair is treated.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.Quantum

open Set Filter Topology MeasureTheory

/-! ## 1. The bottom of the well -/

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u u' : ℝ → E} {a b : ℝ}

open scoped InnerProductSpace in
/-- One square: `∫ (2κ/r)|u|² ≤ ∫ |u'|² + κ² ∫ |u|²`. -/
theorem square_floor (ha : 0 < a) (hab : a ≤ b) (hu : ∀ r ∈ Icc a b, HasDerivAt u (u' r) r) (hc : ContinuousOn u' (Icc a b)) (h0 : u a = 0) (h1 : u b = 0) (κ : ℝ) :
    ∫ r in a..b, 2 * κ / r * ‖u r‖ ^ 2 ≤ (∫ r in a..b, ‖u' r‖ ^ 2) + κ ^ 2 * ∫ r in a..b, ‖u r‖ ^ 2 := by
  have hI : uIcc a b = Icc a b := uIcc_of_le hab
  have cu : ContinuousOn u (Icc a b) := fun r hr => (hu r hr).continuousAt.continuousWithinAt
  have hne : ∀ r ∈ Icc a b, r ≠ 0 := fun r hr => (ha.trans_le hr.1).ne'
  have cinv : ContinuousOn (fun r : ℝ => r⁻¹) (Icc a b) := continuousOn_id.inv₀ hne
  let w : ℝ → ℝ := fun r => r⁻¹ - κ
  let G' : ℝ → ℝ := fun r => -(r ^ 2)⁻¹ * ‖u r‖ ^ 2 + w r * (2 * ⟪u r, u' r⟫_ℝ)
  have hG : ∀ r ∈ uIcc a b, HasDerivAt (fun r => w r * ‖u r‖ ^ 2) (G' r) r := fun r hr => by
    rw [hI] at hr
    exact ((hasDerivAt_inv (hne r hr)).sub_const κ).mul (hu r hr).norm_sq
  have cw : ContinuousOn w (Icc a b) := cinv.sub continuousOn_const
  have c2 : ContinuousOn (fun r : ℝ => -(r ^ 2)⁻¹) (Icc a b) := ((continuousOn_id.pow 2).inv₀ fun r hr => pow_ne_zero 2 (hne r hr)).neg
  have cG : ContinuousOn G' (Icc a b) := (c2.mul (cu.norm.pow 2)).add (cw.mul (continuousOn_const.mul (cu.inner hc)))
  have iG : IntervalIntegrable G' volume a b := (hI ▸ cG : ContinuousOn G' (uIcc a b)).intervalIntegrable
  have i1 : IntervalIntegrable (fun r => ‖u' r‖ ^ 2) volume a b := (by rw [hI]; exact hc.norm.pow 2 : ContinuousOn (fun r => ‖u' r‖ ^ 2) (uIcc a b)).intervalIntegrable
  have i2 : IntervalIntegrable (fun r => κ ^ 2 * ‖u r‖ ^ 2) volume a b := (by rw [hI]; exact continuousOn_const.mul (cu.norm.pow 2) : ContinuousOn (fun r => κ ^ 2 * ‖u r‖ ^ 2) (uIcc a b)).intervalIntegrable
  have i3 : IntervalIntegrable (fun r => 2 * κ / r * ‖u r‖ ^ 2) volume a b :=
    (by rw [hI]; exact (continuousOn_const.div continuousOn_id hne).mul (cu.norm.pow 2) : ContinuousOn (fun r => 2 * κ / r * ‖u r‖ ^ 2) (uIcc a b)).intervalIntegrable
  have hz : ∫ r in a..b, G' r = 0 := by rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG iG, h0, h1]; simp
  have hsq : ∀ r ∈ Icc a b, 0 ≤ ‖u' r‖ ^ 2 + κ ^ 2 * ‖u r‖ ^ 2 - 2 * κ / r * ‖u r‖ ^ 2 - G' r := fun r hr => by
    have h2 : ‖u' r - w r • u r‖ ^ 2 = ‖u' r‖ ^ 2 - 2 * (w r * ⟪u r, u' r⟫_ℝ) + w r ^ 2 * ‖u r‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_comm]
    have h3 : ‖u' r‖ ^ 2 + κ ^ 2 * ‖u r‖ ^ 2 - 2 * κ / r * ‖u r‖ ^ 2 - G' r = ‖u' r - w r • u r‖ ^ 2 := by
      have := hne r hr
      rw [h2]; simp only [G', w]; field_simp; ring
    rw [h3]; positivity
  have key := intervalIntegral.integral_nonneg (μ := volume) hab hsq
  rw [intervalIntegral.integral_sub ((i1.add i2).sub i3) iG, intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2, hz, intervalIntegral.integral_const_mul] at key
  linarith

/-- **With Planck's constant the well has a bottom**: the energy of a pair in `−g/r` is at least `−g²/2ħ²`. -/
theorem quantum_floor (ha : 0 < a) (hab : a ≤ b) (hu : ∀ r ∈ Icc a b, HasDerivAt u (u' r) r) (hc : ContinuousOn u' (Icc a b)) (h0 : u a = 0) (h1 : u b = 0) {hbar : ℝ} (hh : 0 < hbar) (g : ℝ) :
    -(g ^ 2 / (2 * hbar ^ 2)) * (∫ r in a..b, ‖u r‖ ^ 2) ≤ hbar ^ 2 / 2 * (∫ r in a..b, ‖u' r‖ ^ 2) - ∫ r in a..b, g / r * ‖u r‖ ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (square_floor ha hab hu hc h0 h1 (g / hbar ^ 2)) (show 0 ≤ hbar ^ 2 / 2 by positivity)
  have e : hbar ^ 2 / 2 * ∫ r in a..b, 2 * (g / hbar ^ 2) / r * ‖u r‖ ^ 2 = ∫ r in a..b, g / r * ‖u r‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext r; field_simp
  rw [e] at h
  have e2 : hbar ^ 2 / 2 * ((∫ r in a..b, ‖u' r‖ ^ 2) + (g / hbar ^ 2) ^ 2 * ∫ r in a..b, ‖u r‖ ^ 2) = hbar ^ 2 / 2 * (∫ r in a..b, ‖u' r‖ ^ 2) + g ^ 2 / (2 * hbar ^ 2) * ∫ r in a..b, ‖u r‖ ^ 2 := by field_simp
  rw [e2] at h
  linarith

end

/-- The wave at the bottom: `r e^(−κr)` makes the square zero. -/
theorem ground_tone (κ : ℝ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (fun r => r * Real.exp (-κ * r)) ((r⁻¹ - κ) * (r * Real.exp (-κ * r))) r := by
  have h := (hasDerivAt_id r).mul (((hasDerivAt_id r).const_mul (-κ)).exp)
  refine h.congr_deriv ?_
  simp only [id]; field_simp; ring

/-- **The bottom goes away with `ħ`.** -/
theorem floor_falls {g : ℝ} (hg : g ≠ 0) : Tendsto (fun hbar : ℝ => -(g ^ 2 / (2 * hbar ^ 2))) (𝓝[>] 0) atBot := by
  refine tendsto_neg_atTop_atBot.comp ?_
  have h1 : Tendsto (fun hbar : ℝ => 2 * hbar ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun hbar : ℝ => 2 * hbar ^ 2) (𝓝 0) (𝓝 (2 * (0 : ℝ) ^ 2)) := (by fun_prop : Continuous fun hbar : ℝ => 2 * hbar ^ 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have : 0 < x := hx
      exact (by positivity : 0 < 2 * x ^ 2)
  simpa only [div_eq_mul_inv, Function.comp_def] using (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop (by positivity : 0 < g ^ 2)

/-! ## 2. OpenAI's statements -/

open scoped ENNReal NNReal InnerProductSpace Real SchwartzMap LineDeriv

abbrev Lab (n d : ℕ) := PiLp 2 (fun _ : Fin n => EuclideanSpace ℝ (Fin d))
abbrev Wave (X : Type) [MeasureSpace X] := Lp (α := X) ℂ 2

variable {n d : ℕ}

/-- In mass-weighted coordinates xᵢ = √mᵢ qᵢ, the kinetic energy is Euclidean. -/
def positions (m : Fin n → ℝ) (x : Lab n d) : Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i => (√(m i))⁻¹ • x i

/-- The potential energy is -V, in units with G = 1. -/
def potential (m : Fin n → ℝ) (x : Lab n d) : ℝ :=
  (∑ i, ∑ j, m i * m j / ‖positions m x i - positions m x j‖) / 2

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

abbrev Grad (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :=
  PiLp 2 (fun _ : Fin (Module.finrank ℝ E) => Wave E)

/-- The H¹ graph obtained by closing the gradient on compactly supported tests. -/
def HasGrad (x : Wave E) (dx : Grad E) : Prop :=
  (x, dx) ∈ closure ((fun f : 𝓢(E, ℂ) => (f.toLp 2 volume, WithLp.toLp 2
    (fun i => (∂_{(stdOrthonormalBasis ℝ E) i} f).toLp 2 volume))) ''
    {f | HasCompactSupport f})

/-- The graph of -h²Δ/2 - V, specified by its quadratic form. -/
def Hamiltonian (V : E → ℝ) (h : ℝ) (x y : Wave E) : Prop :=
  ∃ dx, HasGrad x dx ∧ ∀ z dz, HasGrad z dz →
    (h ^ 2 / 2 : ℝ) * ⟪dz, dx⟫_ℂ - (∫ a, V a * ⟪z a, x a⟫_ℂ) = ⟪z, y⟫_ℂ

/-- A strongly continuous unitary group solving Schrödinger's equation. -/
structure Schrodinger (V : E → ℝ) (h : ℝ) (U : ℝ → Wave E ≃ₗᵢ[ℂ] Wave E) : Prop where
  zero (x : Wave E) : U 0 x = x
  add (s t : ℝ) (x : Wave E) : U (s + t) x = U s (U t x)
  continuous (x : Wave E) : Continuous (fun t => U t x)
  comm {x y} : Hamiltonian V h x y → ∀ t, Hamiltonian V h (U t x) (U t y)
  equation {x y} : Hamiltonian V h x y →
    ∀ t, HasDerivAt (fun s => U s x) ((-Complex.I / h) • U t y) t

/-- Gaussian coherent state centered at position x and momentum p. -/
def packet (h : ℝ) (x p y : E) : ℂ :=
  Complex.exp (↑(⟪p, y - x⟫_ℝ / h) * Complex.I) *
    (((π * h) ^ (-(Module.finrank ℝ E : ℝ) / 4) *
      Real.exp (-‖y - x‖ ^ 2 / (2 * h)) : ℝ) : ℂ)

/-- Husimi measure of a possibly mixed state represented by an ensemble.
The mixture weights are the squared norms of its components. -/
def husimi (h : ℝ) (ψ : ℕ → Wave E) : Measure (E × E) :=
  volume.withDensity fun z =>
    ENNReal.ofReal (((2 * π * h) ^ Module.finrank ℝ E)⁻¹ *
      ∑' i, ‖∫ y, ⟪packet h z.1 z.2 y, ψ i y⟫_ℂ‖ ^ 2)

end

def acceleration (m : Fin n → ℝ) (q : Fin n → EuclideanSpace ℝ (Fin d)) : Lab n d :=
  WithLp.toLp 2 fun i =>
    √(m i) • ∑ j, m j • ((‖q j - q i‖ ^ 3)⁻¹ • (q j - q i))

def SolvesAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (v : E) (t s : ℝ) : Prop :=
  HasDerivWithinAt f v (Icc 0 t) s

/-- The classical trajectory survives until t and lands in B. -/
def reaches (m : Fin n → ℝ) (t : ℝ) (B : Set (Lab n d × Lab n d)) :
    Set (Lab n d × Lab n d) :=
  {z | ∃ f : ℝ → Lab n d × Lab n d, f 0 = z ∧ f t ∈ B ∧
    ∀ s ∈ Icc 0 t, let q := positions m (f s).1
      Function.Injective q ∧ SolvesAt f ((f s).2, acceleration m q) t s}

/-- OpenAI's `semiclassicalEscape`: At fixed radius the semiclassical limit counts classical survivors in the ball.
Taking the radius to infinity first gives one. For a launch law equivalent to
volume the two answers differ exactly from six bodies on. -/
def SemiclassicalEscape : Prop := ∀ {n d : ℕ} (_ : 2 ≤ n) (_ : d = 2 ∨ d = 3)
    (m : Fin n → ℝ) (_ : ∀ i, 0 < m i),
    ∃ U : ℝ → ℝ → Wave (Lab n d) ≃ₗᵢ[ℂ] Wave (Lab n d),
      (∀ h > 0, Schrodinger (potential m) h (U h)) ∧
      ∀ (μ : ProbabilityMeasure (Lab n d × Lab n d)), μ.toMeasure ≪ volume →
      ∀ (ψ : ℝ → ℕ → Wave (Lab n d)), (∀ h, HasSum (fun i => ‖ψ h i‖ ^ 2) 1) →
      ∀ μ₀ : ℝ → ProbabilityMeasure (Lab n d × Lab n d),
      (∀ h > 0, (μ₀ h).toMeasure = husimi h (ψ h)) →
      Tendsto μ₀ (𝓝[>] 0) (𝓝 μ) → ∀ t : ℝ, 0 < t →
        let detect := fun r h : ℝ =>
          (husimi h (fun i => U h t (ψ h i)) (Metric.ball 0 r)).toNNReal
        let classical := fun r => μ (reaches m t (Metric.ball 0 r))
        let survival := μ (reaches m t univ)
        (∀ r, Tendsto (detect r) (𝓝[>] 0) (𝓝 (classical r))) ∧
        Tendsto classical atTop (𝓝 survival) ∧
        (∀ h > 0, Tendsto (fun r => detect r h) atTop (𝓝 1)) ∧
        (volume ≪ μ.toMeasure → (survival ≠ 1 ↔ 6 ≤ n))

open Module InnerProductSpace

/-- Von Neumann entropy in nats, counting eigenvalues with their multiplicities. -/
def entropy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : H →L[ℂ] H) : ℝ≥0∞ :=
  ∑' i : Σ z : ℂ, (exists_hilbertBasis ℂ (End.eigenspace ρ.toLinearMap z)).choose,
    ENNReal.ofReal (-(i.1.re * Real.log i.1.re))

open Classical in
/-- Trace out Y by integrating rank-one operators over the complementary positions. -/
def cutEntropy {X Y Z : Type} [MeasureSpace X] [MeasureSpace Y] [MeasureSpace Z]
    (e : Z ≃ᵐ Y × X) (ψ : Wave Z) : ℝ≥0∞ :=
  let slice : Y → Wave X := fun y =>
    if h : MemLp (fun x => ψ (e.symm (y, x))) 2 volume then h.toLp _ else 0
  entropy (∫ y, rankOne ℂ (slice y) (slice y))

open Classical in
def entanglement (S : Set (Fin 6)) (ψ : Wave (Lab 6 3)) : ℝ≥0∞ :=
  let q := (MeasurableEquiv.toLp 2 (Fin 6 → EuclideanSpace ℝ (Fin 3))).symm
  cutEntropy ((q.trans (MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ => EuclideanSpace ℝ (Fin 3)) (· ∈ S))).trans MeasurableEquiv.prodComm) ψ

/-- OpenAI's `sixBodyEntanglement`: Six equal masses in three dimensions admit pure product launches with
zero initial entropy and a standard Gaussian limit in physical positions
and velocities. For the same evolution, every normalized pure family with
this limit has diverging entropy across every nontrivial bipartition as
h tends to zero, uniformly on compact time sets avoiding zero. -/
def SixBodyEntanglement : Prop :=
    let m := fun _ : Fin 6 => (1 / 6 : ℝ)
    let g := Measure.pi fun _ : Fin 6 => ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))
    let scale := fun x : Fin 6 → EuclideanSpace ℝ (Fin 3) =>
      (WithLp.toLp 2 (fun i => √(m i) • x i) : Lab 6 3)
    let gaussianLimit := fun ψ : ℝ → Wave (Lab 6 3) =>
      ∃ (μ : ProbabilityMeasure (Lab 6 3 × Lab 6 3))
          (ρ : ℝ → ProbabilityMeasure (Lab 6 3 × Lab 6 3)),
        μ.toMeasure = (g.prod g).map (Prod.map scale scale) ∧
        (∀ h > 0, (ρ h).toMeasure = husimi h (fun i => if i = 0 then ψ h else 0)) ∧
        Tendsto ρ (𝓝[>] 0) (𝓝 μ)
    ∃ U : ℝ → ℝ → Wave (Lab 6 3) ≃ₗᵢ[ℂ] Wave (Lab 6 3),
      (∀ h > 0, Schrodinger (potential m) h (U h)) ∧
      (∃ (u : ℝ → Fin 6 → Wave (EuclideanSpace ℝ (Fin 3))) (ψ : ℝ → Wave (Lab 6 3)),
        (∀ h i, ‖u h i‖ = 1) ∧
        (∀ h, ‖ψ h‖ = 1 ∧ ψ h =ᵐ[volume] fun x => ∏ i, u h i (x i)) ∧
        gaussianLimit ψ ∧ ∀ S h, entanglement S (ψ h) = 0) ∧
      ∀ ψ : ℝ → Wave (Lab 6 3), (∀ h, ‖ψ h‖ = 1) → gaussianLimit ψ →
        ∀ J : Set ℝ, IsCompact J → 0 ∉ J →
          ∀ M : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ J, ∀ S : Set (Fin 6),
            S.Nonempty → Sᶜ.Nonempty → ENNReal.ofReal M ≤ entanglement S (U h t (ψ h))

/-! ## 3. Read off them -/

/-- **The two orders of the limits agree exactly up to five bodies.** -/
theorem orders_agree_iff (H : SemiclassicalEscape) {n d : ℕ} (hn : 2 ≤ n) (hd : d = 2 ∨ d = 3) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) (μ : ProbabilityMeasure (Lab n d × Lab n d))
    (h1 : μ.toMeasure ≪ volume) (h2 : volume ≪ μ.toMeasure) (ψ : ℝ → ℕ → Wave (Lab n d)) (hψ : ∀ h, HasSum (fun i => ‖ψ h i‖ ^ 2) 1) (μ₀ : ℝ → ProbabilityMeasure (Lab n d × Lab n d))
    (hμ : ∀ h > 0, (μ₀ h).toMeasure = husimi h (ψ h)) (hl : Tendsto μ₀ (𝓝[>] 0) (𝓝 μ)) {t : ℝ} (ht : 0 < t) :
    ∃ U : ℝ → ℝ → Wave (Lab n d) ≃ₗᵢ[ℂ] Wave (Lab n d), (∀ h > 0, Schrodinger (potential m) h (U h)) ∧
      ∃ (found : ℝ → ℝ≥0) (s : ℝ≥0), (∀ r, Tendsto (fun h => (husimi h (fun i => U h t (ψ h i)) (Metric.ball 0 r)).toNNReal) (𝓝[>] 0) (𝓝 (found r))) ∧ Tendsto found atTop (𝓝 s) ∧
        (∀ h > 0, Tendsto (fun r => (husimi h (fun i => U h t (ψ h i)) (Metric.ball 0 r)).toNNReal) atTop (𝓝 1)) ∧ (s = 1 ↔ n ≤ 5) := by
  obtain ⟨U, hU, h⟩ := H hn hd m hm
  obtain ⟨h3, h4, h5, h6⟩ := h μ h1 ψ hψ μ₀ hμ hl t ht
  exact ⟨U, hU, _, _, h3, h4, h5, by have := h6 h2; rw [← not_iff_not]; exact this.trans (by omega)⟩

/-- **From six bodies on a positive share is lost from every ball.** -/
theorem lost_share (H : SemiclassicalEscape) {n d : ℕ} (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) (μ : ProbabilityMeasure (Lab n d × Lab n d))
    (h1 : μ.toMeasure ≪ volume) (h2 : volume ≪ μ.toMeasure) (ψ : ℝ → ℕ → Wave (Lab n d)) (hψ : ∀ h, HasSum (fun i => ‖ψ h i‖ ^ 2) 1) (μ₀ : ℝ → ProbabilityMeasure (Lab n d × Lab n d))
    (hμ : ∀ h > 0, (μ₀ h).toMeasure = husimi h (ψ h)) (hl : Tendsto μ₀ (𝓝[>] 0) (𝓝 μ)) {t : ℝ} (ht : 0 < t) :
    ∃ U : ℝ → ℝ → Wave (Lab n d) ≃ₗᵢ[ℂ] Wave (Lab n d), (∀ h > 0, Schrodinger (potential m) h (U h)) ∧
      ∃ s : ℝ≥0, s < 1 ∧ ∀ r, ∃ c ≤ s, Tendsto (fun h => (husimi h (fun i => U h t (ψ h i)) (Metric.ball 0 r)).toNNReal) (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨U, hU, h⟩ := H (by omega) hd m hm
  obtain ⟨h3, _, _, h6⟩ := h μ h1 ψ hψ μ₀ hμ hl t ht
  refine ⟨U, hU, μ (reaches m t univ), lt_of_le_of_ne (μ.apply_le_one _) ((h6 h2).2 hn), fun r => ⟨_, μ.apply_mono ?_, h3 r⟩⟩
  rintro z ⟨f, hf, _, hs⟩
  exact ⟨f, hf, mem_univ _, hs⟩

/-- **Six bodies that start with no entanglement do not come back to it**: for small `ħ`, at every time in a compact set without `0`, across every division. -/
theorem never_a_product_again (H : SixBodyEntanglement) :
    ∃ (U : ℝ → ℝ → Wave (Lab 6 3) ≃ₗᵢ[ℂ] Wave (Lab 6 3)) (ψ : ℝ → Wave (Lab 6 3)), (∀ h > 0, Schrodinger (potential fun _ : Fin 6 => (1 / 6 : ℝ)) h (U h)) ∧ (∀ S h, entanglement S (ψ h) = 0) ∧
      ∀ J : Set ℝ, IsCompact J → 0 ∉ J → ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ t ∈ J, ∀ S : Set (Fin 6), S.Nonempty → Sᶜ.Nonempty → entanglement S (U h t (ψ h)) ≠ 0 := by
  obtain ⟨U, hU, ⟨u, ψ, _, hψ, hg, h0⟩, h⟩ := H
  refine ⟨U, ψ, hU, h0, fun J hJ hJ0 => (h ψ (fun h => (hψ h).1) hg J hJ hJ0 1).mono fun h hh t ht S hS hS' he => ?_⟩
  have := hh t ht S hS hS'
  rw [he] at this
  simp at this

end RH.ShrinkingPair.Quantum

end

#print axioms RH.ShrinkingPair.Quantum.quantum_floor
#print axioms RH.ShrinkingPair.Quantum.ground_tone
#print axioms RH.ShrinkingPair.Quantum.floor_falls
#print axioms RH.ShrinkingPair.Quantum.orders_agree_iff
#print axioms RH.ShrinkingPair.Quantum.lost_share
#print axioms RH.ShrinkingPair.Quantum.never_a_product_again
