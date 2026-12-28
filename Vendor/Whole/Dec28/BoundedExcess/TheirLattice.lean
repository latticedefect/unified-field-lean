import Vendor.Whole.Dec28.BoundedExcess.BoundedExcess

/-!
# Alpöge and Sussman's `cubeZ` at `SU(N)` is our `boxZ`

Tom, 2026-12-28: "Identify cubeZ with boxZ", "Write the measure identification on our side first; leave their proofs unported".

**What is new here.** `cubeZ_su_eq_boxZ`: the partition function of Alpöge and Sussman's Wilson theory at `SU(N)`, restated
here from their files word for word, is our `boxZ N β L L L L` on every torus `(ℤ/L)⁴` and at every `β`. So their
`CubeBound`, read at `SU(N)`, is our `CubeBoundAt` (`cubeBoundAt_iff_theirs`), and their bound at the passage scale is our
`PassageCubeBound` (`passageCubeBound_of_theirs`): the hypothesis of `RH.CubeExcess.boundedExcess_of_passage` is now a
statement about their lattice, with no translation left.

**Their definitions, restated** (`github.com/ethanwsussman/QFT` at `d4fb85792c77f6ee6948da85433e9ea25e289ece`,
`YM4_general_v1`; Lean v4.37.0, Mathlib `b19a33db`; none of their proofs is brought here):
* from `Challenge.lean`, word for word: `Wilson.GaugeModel`, its Borel σ-algebra, `Site`, `Field`, `Face`, `energy`, `law`;
* from `Solution/WilsonDefinitions.lean`: `Wilson.haar`, `Wilson.action`;
* from `Solution/Response/Flux/Anchor.lean` and `Solution/Ultraviolet/RectangularTori/UVCube.lean`: `haarField`, `bare`,
  `cubeZ`, which there take a `SimpleModel S` and read it through `S.model` (with `S.D.haar` = `Wilson.haar S.model`, their
  `haar_probability`); here they take the `GaugeModel` itself. Their `traceModel_eq_model` (`RigidTransport.lean`) says
  `S.model = S.traceModel`, the model of `Challenge.lean`;
* from `Solution/GaugeGroups/SkewHermitianExponential.lean`, word for word: `specialGroup N`, the kernel of `det` on `U(N)`,
  the group of their `specialUnitaryDatum N`.

`suModel N d c` is `Challenge.lean`'s `traceModel` for that datum: carrier `specialGroup N`, normalised trace
`Re tr U / N`; its two numbers `lieDim` and `adjointCasimir` are left as parameters because neither `law` nor `cubeZ` reads
them.

**The proof.** `toSpecial N`: our `SU(N)` (`StatementsV3.SUN N`, the special unitary matrices) and their `specialGroup N`
are the same matrices, as topological groups; it carries our Haar probability measure to theirs (`map_sunHaar`, both being
the probability Haar measure of one compact group). On links, `fieldEquiv` carries `latticeHaar` to their `haarField`
(`measurePreserving_fieldEquiv`); their plaquette `U x μ · U (x + e_μ) ν · U (x + e_ν) μ⁻¹ · U x ν⁻¹` is our
`plaquetteHolonomy`, and their sum over faces `μ < ν` is our double sum (`sum_face`), so their `bare` weight is our Boltzmann
weight (`bare_fieldEquiv`). Then `cubeZ_eq_wilsonPartitionFunction`, and `RH.OneBox.boxZ_wilson`.

**Triviality check.** The identity is not definitional: the two sides integrate over different types (our
`LatticeSite L → Fin 4 → SUN N` with `sunHaar`, their `Field` over `specialGroup N` with `haarMeasure ⊤`), sum the action in
different orders, and meet only through the uniqueness of Haar measure on a compact group. `law_eq` is definitional, and is
there to show that `cubeZ` is the normaliser of their published `law`.

**Not here.** Their proof of `CubeBound` (the cone of `continuum_and_mirrors`, 794 modules); the passage-scale reading.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CubeExcess.Theirs

open MeasureTheory StatementsV3

/-! ## Their Wilson theory, restated from `Challenge.lean` and `Solution/WilsonDefinitions.lean` -/

namespace Wilson

/-- Their `Wilson.GaugeModel` (`Challenge.lean`), word for word. -/
structure GaugeModel where
  Carrier : Type
  [group : Group Carrier]
  [topology : TopologicalSpace Carrier]
  [topologicalGroup : IsTopologicalGroup Carrier]
  [compact : CompactSpace Carrier]
  [t2 : T2Space Carrier]
  normalizedRealTrace : Carrier → ℝ
  lieDim : ℕ
  adjointCasimir : ℝ

attribute [instance] GaugeModel.group GaugeModel.topology GaugeModel.topologicalGroup
  GaugeModel.compact GaugeModel.t2

instance (G : GaugeModel) : MeasurableSpace G.Carrier := borel G.Carrier
instance (G : GaugeModel) : BorelSpace G.Carrier := ⟨rfl⟩

abbrev Site (N : ℕ) := Fin 4 → ZMod N
abbrev Field (G : GaugeModel) (N : ℕ) := Site N → Fin 4 → G.Carrier
abbrev Face (N : ℕ) := {p : Site N × Fin 4 × Fin 4 // p.2.1 < p.2.2}

variable (G : GaugeModel)

/-- Their `Wilson.energy` (`Challenge.lean`), word for word. -/
def energy {N : ℕ} (U : Field G N) (p : Face N) : ℝ :=
  let (x, μ, ν) := p.val
  1 - G.normalizedRealTrace
    (U x μ * U (x + Pi.single μ 1) ν * (U (x + Pi.single ν 1) μ)⁻¹ * (U x ν)⁻¹)

/-- Their `Wilson.law` (`Challenge.lean`), word for word. -/
def law (N : ℕ) [NeZero N] (β : ℝ) : Measure (Field G N) :=
  let ν : Measure G.Carrier := Measure.haarMeasure ⊤
  let μ := Measure.pi fun _ : Site N => Measure.pi fun _ : Fin 4 => ν
  let w (U : Field G N) := Real.exp (-β * ∑ p : Face N, energy G U p)
  μ.withDensity fun U => ENNReal.ofReal (w U / ∫ V, w V ∂μ)

/-- Their `Wilson.haar` (`Solution/WilsonDefinitions.lean`). -/
def haar : Measure G.Carrier := Measure.haarMeasure ⊤

/-- Their `Wilson.action` (`Solution/WilsonDefinitions.lean`). -/
def action {N : ℕ} [NeZero N] (U : Field G N) : ℝ := ∑ p : Face N, energy G U p

end Wilson

open Wilson

section Model

variable (G : GaugeModel)

/-- Their `haarField` (`Solution/Response/Flux/Anchor.lean`), on the model itself. -/
def haarField (n : ℕ) [NeZero n] : Measure (Field G n) :=
  Measure.pi fun _ : Site n => Measure.pi fun _ : Fin 4 => haar G

/-- Their `bare` (`Solution/Response/Flux/Anchor.lean`), on the model itself. -/
def bare (β : ℝ) {n : ℕ} [NeZero n] (W : Field G n) : ℝ := Real.exp (-β * action G W)

/-- **Their `cubeZ`** (`Solution/Ultraviolet/RectangularTori/UVCube.lean`), on the model itself. -/
def cubeZ (β : ℝ) (n : ℕ) [NeZero n] : ℝ := ∫ V, bare G β V ∂haarField G n

/-- `cubeZ` is the normaliser of their published `law`. -/
theorem law_eq (N : ℕ) [NeZero N] (β : ℝ) :
    law G N β = (haarField G N).withDensity fun U => ENNReal.ofReal (bare G β U / cubeZ G β N) := rfl

instance : IsProbabilityMeasure (haar G) where
  measure_univ := by
    change Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G.Carrier) Set.univ = 1
    rw [← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self

instance : (haar G).IsHaarMeasure := by unfold haar; infer_instance

end Model

/-! ## `SU(N)` -/

/-- Their `specialGroup n` (`Solution/GaugeGroups/SkewHermitianExponential.lean`), word for word. -/
def specialGroup (n : ℕ) : Subgroup (Matrix.unitaryGroup (Fin n) ℂ) :=
  (Matrix.detMonoidHom.comp (Matrix.unitaryGroup (Fin n) ℂ).subtype).ker

/-- An element of our `SU(N)` as an element of their `specialGroup N`. -/
def toSpecialFun (N : ℕ) (U : SUN N) : specialGroup N :=
  ⟨⟨U.1, (Matrix.mem_specialUnitaryGroup_iff.1 U.2).1⟩,
    MonoidHom.mem_ker.2 (Matrix.mem_specialUnitaryGroup_iff.1 U.2).2⟩

/-- An element of their `specialGroup N` as an element of our `SU(N)`. -/
def ofSpecialFun (N : ℕ) (g : specialGroup N) : SUN N :=
  ⟨g.1.1, Matrix.mem_specialUnitaryGroup_iff.2 ⟨g.1.2, MonoidHom.mem_ker.1 g.2⟩⟩

/-- **Our `SU(N)` is their `specialGroup N`**, as topological groups, by the identity on matrices. -/
def toSpecial (N : ℕ) : SUN N ≃ₜ* specialGroup N where
  toFun := toSpecialFun N
  invFun := ofSpecialFun N
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_induced_rng.2 (continuous_induced_rng.2 continuous_subtype_val)
  continuous_invFun := continuous_induced_rng.2
    (show Continuous fun g : specialGroup N => ((g : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) from
      continuous_subtype_val.comp continuous_subtype_val)

theorem toSpecial_val (N : ℕ) (U : SUN N) :
    ((toSpecial N U : Matrix.unitaryGroup (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = U := rfl

/-- **Their trace model at `SU(N)`**: `Challenge.lean`'s `traceModel` for their `specialUnitaryDatum N`, whose group is
`specialGroup N` and whose normalised trace is `Re tr U / N`. `lieDim` and `adjointCasimir` are not read by `law` or
`cubeZ`. -/
def suModel (N : ℕ) (lieDim : ℕ) (casimir : ℝ) : GaugeModel where
  Carrier := specialGroup N
  compact := (toSpecial N).toHomeomorph.compactSpace
  normalizedRealTrace U := (U.val.val.trace).re / N
  lieDim := lieDim
  adjointCasimir := casimir

/-! ## The identification -/

section Identification

variable {N : ℕ} (G : GaugeModel) (e : SUN N ≃ₜ* G.Carrier)

/-- **Their Haar measure is ours**: `e` carries `sunHaar N` to their `haar`. -/
theorem map_sunHaar : Measure.map e (sunHaar N) = haar G := by
  have : IsProbabilityMeasure (Measure.map e (sunHaar N)) :=
    Measure.isProbabilityMeasure_map e.continuous.measurable.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem measurePreserving_e : MeasurePreserving e (sunHaar N) (haar G) :=
  ⟨e.continuous.measurable, map_sunHaar G e⟩

/-- Our link configurations are their fields: `e` on every link. -/
def fieldEquiv (L : ℕ) : LatticeConfig N L ≃ᵐ Field G L :=
  MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.piCongrRight fun _ => e.toHomeomorph.toMeasurableEquiv

theorem fieldEquiv_apply (L : ℕ) (U : LatticeConfig N L) (x : LatticeSite L) (μ : Fin 4) :
    fieldEquiv G e L U x μ = e (U x μ) := rfl

/-- **`latticeHaar` is their `haarField`** under `fieldEquiv`. -/
theorem measurePreserving_fieldEquiv (L : ℕ) [NeZero L] :
    MeasurePreserving (fieldEquiv G e L) (latticeHaar N L) (haarField G L) :=
  measurePreserving_pi _ _ fun _ => measurePreserving_pi _ _ fun _ => measurePreserving_e G e

/-- **Their sum over faces is our double sum over `μ < ν`.** -/
theorem sum_face {L : ℕ} [NeZero L] {M : Type*} [AddCommMonoid M] (f : Site L → Fin 4 → Fin 4 → M) :
    ∑ p : Face L, f p.1.1 p.1.2.1 p.1.2.2 =
      ∑ x : Site L, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), f x μ ν := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Site L × Fin 4 × Fin 4 => p.2.1 < p.2.2) (by simp)
    (fun p => f p.1 p.2.1 p.2.2), Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_filter]

variable {G e}

/-- **Their plaquette is our plaquette holonomy**, so their energy is our plaquette density. -/
theorem energy_fieldEquiv (he : ∀ g : SUN N, G.normalizedRealTrace (e g) =
      (Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ)).re / N)
    {L : ℕ} (U : LatticeConfig N L) (p : Face L) :
    energy G (fieldEquiv G e L U) p =
      1 - (Matrix.trace (plaquetteHolonomy U p.1.1 p.1.2.1 p.1.2.2 : Matrix (Fin N) (Fin N) ℂ)).re / N := by
  obtain ⟨⟨x, μ, ν⟩, h⟩ := p
  show 1 - G.normalizedRealTrace (e (U x μ) * e (U (x + Pi.single μ 1) ν) * (e (U (x + Pi.single ν 1) μ))⁻¹ *
    (e (U x ν))⁻¹) = _
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, he]
  rfl

/-- **Their `bare` weight is our Boltzmann weight.** -/
theorem bare_fieldEquiv (he : ∀ g : SUN N, G.normalizedRealTrace (e g) =
      (Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ)).re / N)
    {L : ℕ} [NeZero L] (β : ℝ) (U : LatticeConfig N L) :
    bare G β (fieldEquiv G e L U) = Real.exp (-wilsonAction N L β U) := by
  unfold bare action wilsonAction localWilsonDensity
  congr 1
  have h := sum_face (L := L) (fun x μ ν =>
    1 - (Matrix.trace (plaquetteHolonomy U x μ ν : Matrix (Fin N) (Fin N) ℂ)).re / N)
  simp only [energy_fieldEquiv he]
  rw [h]
  ring

/-- **Their partition function is ours**, for any model whose group is `SU(N)` with the normalised trace. -/
theorem cubeZ_eq_wilsonPartitionFunction (he : ∀ g : SUN N, G.normalizedRealTrace (e g) =
      (Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ)).re / N)
    (L : ℕ) [NeZero L] (β : ℝ) : cubeZ G β L = wilsonPartitionFunction N L β := by
  unfold cubeZ wilsonPartitionFunction
  rw [← (measurePreserving_fieldEquiv G e L).integral_comp (fieldEquiv G e L).measurableEmbedding]
  simp only [bare_fieldEquiv he]

end Identification

/-- **Alpöge and Sussman's `cubeZ` at `SU(N)` is our `boxZ`**, on every torus `(ℤ/L)⁴` and at every `β`. -/
theorem cubeZ_su_eq_boxZ (N lieDim : ℕ) (casimir : ℝ) (L : ℕ) [NeZero L] (β : ℝ) :
    cubeZ (suModel N lieDim casimir) β L = RH.OneBox.boxZ N β L L L L :=
  (cubeZ_eq_wilsonPartitionFunction (G := suModel N lieDim casimir) (e := toSpecial N) (fun _ => rfl) L β).trans
    (RH.OneBox.boxZ_wilson N L β).symm

theorem log_cubeZ_su (N lieDim : ℕ) (casimir : ℝ) (L : ℕ) [NeZero L] (β : ℝ) :
    Real.log (cubeZ (suModel N lieDim casimir) β L) = logZ N β L := by
  rw [cubeZ_su_eq_boxZ]; rfl

/-! ## Their cube bound is ours -/

/-- **Their `CubeBound`, at one coupling and one block scale, on their `cubeZ` at `SU(N)`** (their `UVCube.lean`, with
`q = p.side`, `n₀ = p.n₀`, `ℓ = p.side^t`, `n₁ = ⌈N₀ (x β t)^{1/100}⌉`, `K = C (1 + log (x β t))`). -/
def TheirCubeBoundAt (N lieDim : ℕ) (casimir : ℝ) (β K : ℝ) (q n₀ n₁ ℓ : ℕ) : Prop :=
  ∀ n m : ℕ, q ∣ n → q ∣ m → q * n₀ ≤ n → q * n₀ ≤ m → n₁ ≤ n → n ≤ m → ∀ (_ : NeZero (n * ℓ)) (_ : NeZero (m * ℓ)),
    Real.log (cubeZ (suModel N lieDim casimir) β (n * ℓ)) * ((m : ℝ) ^ 4 / (n : ℝ) ^ 4) -
      Real.log (cubeZ (suModel N lieDim casimir) β (m * ℓ)) ≤ K * (m : ℝ) ^ 4

/-- **Their cube bound at `SU(N)` is our `CubeBoundAt`**, for a positive floor and block scale (theirs are: `N₀ ≥ 1`,
`x ≥ 1`, `p.side ≥ 2^16`). -/
theorem cubeBoundAt_iff_theirs {N lieDim : ℕ} {casimir β K : ℝ} {q n₀ n₁ ℓ : ℕ} (hn₁ : 0 < n₁) (hℓ : 0 < ℓ) :
    TheirCubeBoundAt N lieDim casimir β K q n₀ n₁ ℓ ↔ CubeBoundAt N β K q n₀ n₁ ℓ := by
  constructor
  · intro h n m hq hm h0 h0' h1 hnm
    have : NeZero (n * ℓ) := ⟨by have := Nat.mul_pos (hn₁.trans_le h1) hℓ; omega⟩
    have : NeZero (m * ℓ) := ⟨by have := Nat.mul_pos ((hn₁.trans_le h1).trans_le hnm) hℓ; omega⟩
    have := h n m hq hm h0 h0' h1 hnm inferInstance inferInstance
    rwa [log_cubeZ_su, log_cubeZ_su] at this
  · intro h n m hq hm h0 h0' h1 hnm _ _
    rw [log_cubeZ_su, log_cubeZ_su]
    exact h n m hq hm h0 h0' h1 hnm

/-- **Their bound at the passage scale is our `PassageCubeBound`**: one `K` at every large `β`, on a torus of side at most
`e^{cβ}`. With `RH.CubeExcess.boundedExcess_of_passage` it bounds our finite-size correction. -/
theorem passageCubeBound_of_theirs {N lieDim : ℕ} {casimir c K : ℝ} {q n₀ n₁ : ℕ} (hn₁ : 0 < n₁)
    (h : ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ∃ ℓ : ℕ, 0 < ℓ ∧ TheirCubeBoundAt N lieDim casimir β K q n₀ n₁ ℓ ∧
      ((coarseSide q n₀ n₁ * ℓ : ℕ) : ℝ) ≤ Real.exp (c * β)) :
    PassageCubeBound N c K q n₀ n₁ := by
  obtain ⟨β₀, h⟩ := h
  refine ⟨β₀, fun β hβ => ?_⟩
  obtain ⟨ℓ, hℓ, hb, hs⟩ := h β hβ
  exact ⟨ℓ, hℓ, (cubeBoundAt_iff_theirs hn₁ hℓ).1 hb, hs⟩

/-- **Their bound at the passage scale bounds our finite-size correction, uniformly in `β`.** -/
theorem boundedExcess_of_theirs {N lieDim : ℕ} {casimir c K : ℝ} {q n₀ n₁ : ℕ} (hq : 0 < q) (hn₁ : 0 < n₁)
    (h : ∃ β₀ : ℝ, ∀ β, β₀ ≤ β → ∃ ℓ : ℕ, 0 < ℓ ∧ TheirCubeBoundAt N lieDim casimir β K q n₀ n₁ ℓ ∧
      ((coarseSide q n₀ n₁ * ℓ : ℕ) : ℝ) ≤ Real.exp (c * β)) :
    BoundedExcess N c (K * (coarseSide q n₀ n₁ : ℝ) ^ 4) :=
  boundedExcess_of_passage hq (passageCubeBound_of_theirs hn₁ h)

end RH.CubeExcess.Theirs

#print axioms RH.CubeExcess.Theirs.map_sunHaar
#print axioms RH.CubeExcess.Theirs.measurePreserving_fieldEquiv
#print axioms RH.CubeExcess.Theirs.sum_face
#print axioms RH.CubeExcess.Theirs.bare_fieldEquiv
#print axioms RH.CubeExcess.Theirs.cubeZ_eq_wilsonPartitionFunction
#print axioms RH.CubeExcess.Theirs.cubeZ_su_eq_boxZ
#print axioms RH.CubeExcess.Theirs.cubeBoundAt_iff_theirs
#print axioms RH.CubeExcess.Theirs.passageCubeBound_of_theirs
#print axioms RH.CubeExcess.Theirs.boundedExcess_of_theirs
