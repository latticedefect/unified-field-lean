import Vendor.Whole.Dec24.FlatConnections.FlatConnections
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Narasimhan–Seshadri as a named assumption, and the flat connections as slope-stable bundles

`RH.FlatConnections` reads `ζ(2g − 2)` on the flat `SU(2)` connections of a surface of genus `g`. Here the flat connections are matched
with slope-stable holomorphic bundles, with the theorem of Narasimhan and Seshadri (Ann. of Math. 82 (1965)) as the one hypothesis.

**The objects.**
* `Surface g`: a compact Riemann surface of genus `g`, given as the quotient of the upper half-plane by the surface group, which acts
  through `SL(2, ℝ)` freely, properly discontinuously and with compact quotient.
* `Bundle X`: a holomorphic bundle of rank 2 on it, given by its factor of automorphy `A γ z`, `A (γδ) z = A γ (δz) A δ z`; `Line X`: rank
  1. `Bundle.Iso`: isomorphism of bundles. (Every holomorphic bundle on such a surface is of this form, since its pullback to the
  half-plane is trivial. That is not proved here and not used.)
* `Line.HasDegree L d`: `L` has a nonzero meromorphic section whose zeros less its poles, one point from each orbit, number `d`.
* **`Bundle.Stable`**: slope stability. Every line `L → E` that is not zero has `2 deg L < deg E`: its slope is below the bundle's.
* `flatBundle X ρ`: the bundle of a unitary representation `ρ` of the surface group, whose factor of automorphy is the constant `ρ γ`.

**The assumption.** `NarasimhanSeshadri X`: a rank 2 bundle on `X` has degree 0 and is stable exactly when it is the flat bundle of an
irreducible unitary representation. It is a `Prop`, taken as a hypothesis by name, not an axiom. It says which bundle belongs to which
representation: a bare bijection between the two sides would say nothing, since both have the cardinality of the continuum.

**Proved with no assumption.**
* `const_of_norm_invariant`: a holomorphic vector function on the half-plane whose norm the surface group preserves is constant (the
  maximum principle on the compact quotient).
* `flat_iso_const`: an isomorphism of flat unitary bundles is a constant matrix.
* `flat_iso_iff`: for irreducible `SU(2)` representations the flat bundles are isomorphic exactly when the representations are conjugate
  in `SU(2)`.
* `trivial_not_stable`: the flat bundle of the trivial representation is not stable.

**Proved from the assumption.**
* **`moduliEquiv`**: the irreducible flat `SU(2)` connections up to gauge are the stable bundles with trivial determinant up to
  isomorphism, the class of a connection going to the class of its flat bundle (`moduliEquiv_mk`).
* **`zeta_and_stable_bundles`**: that, with `ζ(2g − 2)` as the density of the flat connections.

What is not here: a proof of Narasimhan–Seshadri; that a `Surface g` exists for `g ≥ 2` (uniformisation); that every line bundle has a
degree and only one; the reducible flat connections, which the bijection leaves out; and any measure on the stable bundles, so nothing here
says that `ζ(2g − 2)` is a volume of their moduli space.

Why it is here: stability of slopes and the flat connections of the gauge theory meet in one statement, with the theorem that joins them
named.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FlatConnections

open MeasureTheory Filter Topology StatementsV3 UpperHalfPlane Matrix
open scoped MatrixGroups
open YMCentre.Compactified (halfReTr)

variable {g : ℕ}

/-! ## 1. Surfaces, line bundles, degree -/

/-- **A compact Riemann surface of genus `g`**, uniformised by the half-plane. -/
structure Surface (g : ℕ) where
  /-- The surface group as deck transformations. -/
  deck : SurfaceGroup g →* SL(2, ℝ)
  free : ∀ γ, γ ≠ 1 → ∀ z : ℍ, deck γ • z ≠ z
  proper : ∀ K L : Set ℍ, IsCompact K → IsCompact L → {γ | ((fun z => deck γ • z) '' K ∩ L).Nonempty}.Finite
  compact : ∃ K : Set ℍ, IsCompact K ∧ ∀ z, ∃ γ, deck γ • z ∈ K

/-- Holomorphic on the half-plane. -/
def Holo (f : ℍ → ℂ) : Prop := DifferentiableOn ℂ (f ∘ ofComplex) {z : ℂ | 0 < z.im}

namespace Holo

variable {f k : ℍ → ℂ}

theorem const (c : ℂ) : Holo fun _ => c := differentiableOn_const c

theorem add (hf : Holo f) (hk : Holo k) : Holo fun z => f z + k z := DifferentiableOn.add hf hk

theorem sub (hf : Holo f) (hk : Holo k) : Holo fun z => f z - k z := DifferentiableOn.sub hf hk

theorem mul (hf : Holo f) (hk : Holo k) : Holo fun z => f z * k z := DifferentiableOn.mul hf hk

theorem neg (hf : Holo f) : Holo fun z => -f z := DifferentiableOn.neg hf

theorem inv (hf : Holo f) (h0 : ∀ z, f z ≠ 0) : Holo fun z => (f z)⁻¹ := DifferentiableOn.inv hf fun _ _ => h0 _

end Holo

/-- The order of a function at a point of the half-plane. -/
def ordAt (f : ℍ → ℂ) (z : ℍ) : WithTop ℤ := meromorphicOrderAt (f ∘ ofComplex) (z : ℂ)

/-- **A holomorphic line bundle** on `X`, by its factor of automorphy. -/
structure Line (X : Surface g) where
  a : SurfaceGroup g → ℍ → ℂ
  holo : ∀ γ, Holo (a γ)
  ne : ∀ γ z, a γ z ≠ 0
  cocycle : ∀ γ δ z, a (γ * δ) z = a γ (X.deck δ • z) * a δ z

namespace Line

variable {X : Surface g}

/-- **`L` has degree `d`**: it has a meromorphic section, nowhere of infinite order, whose orders over one point from each orbit where it
has a zero or a pole add up to `d`. -/
def HasDegree (L : Line X) (d : ℤ) : Prop :=
  ∃ f : ℍ → ℂ, MeromorphicOn (f ∘ ofComplex) {z : ℂ | 0 < z.im} ∧ (∀ z, ordAt f z ≠ ⊤) ∧
    (∀ γ z, f (X.deck γ • z) = L.a γ z * f z) ∧
    ∃ S : Finset ℍ, (∀ z ∈ S, ∀ w ∈ S, ∀ γ, X.deck γ • z = w → z = w) ∧ (∀ z, ordAt f z ≠ 0 → ∃ γ, X.deck γ • z ∈ S) ∧
      ∑ z ∈ S, ordAt f z = (d : WithTop ℤ)

/-- `L` is isomorphic to the trivial line bundle. -/
def Trivial (L : Line X) : Prop :=
  ∃ k : ℍ → ℂ, Holo k ∧ (∀ z, k z ≠ 0) ∧ ∀ γ z, k (X.deck γ • z) * L.a γ z = k z

/-- A trivial line bundle has degree 0. -/
theorem Trivial.hasDegree {L : Line X} (h : L.Trivial) : L.HasDegree 0 := by
  obtain ⟨k, hk, h0, hγ⟩ := h
  have hi := hk.inv h0
  have hord : ∀ z : ℍ, ordAt (fun w => (k w)⁻¹) z = 0 := fun z => by
    have ha : AnalyticAt ℂ ((fun w => (k w)⁻¹) ∘ ofComplex) (z : ℂ) := hi.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
    have hv : ((fun w => (k w)⁻¹) ∘ ofComplex) (z : ℂ) ≠ 0 := inv_ne_zero (h0 _)
    unfold ordAt
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.2 hv]; rfl
  refine ⟨fun z => (k z)⁻¹, fun z hz => (hi.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).meromorphicAt, fun z => ?_, fun γ z => ?_, ∅, by simp,
    fun z hz => absurd (hord z) hz, by simp⟩
  · rw [hord z]; exact WithTop.zero_ne_top
  · have h1 := hγ γ z
    have h2 := h0 (X.deck γ • z)
    have h4 := L.ne γ z
    show (k (X.deck γ • z))⁻¹ = L.a γ z * (k z)⁻¹
    rw [← h1]
    field_simp

end Line

/-! ## 2. Bundles of rank 2 and slope stability -/

/-- **A holomorphic bundle of rank 2** on `X`, by its factor of automorphy. -/
structure Bundle (X : Surface g) where
  A : SurfaceGroup g → ℍ → Matrix (Fin 2) (Fin 2) ℂ
  holo : ∀ γ i j, Holo fun z => A γ z i j
  ne : ∀ γ z, (A γ z).det ≠ 0
  cocycle : ∀ γ δ z, A (γ * δ) z = A γ (X.deck δ • z) * A δ z

namespace Bundle

variable {X : Surface g}

theorem holo_det {h : ℍ → Matrix (Fin 2) (Fin 2) ℂ} (hh : ∀ i j, Holo fun z => h z i j) : Holo fun z => (h z).det := by
  simp only [Matrix.det_fin_two]
  exact ((hh 0 0).mul (hh 1 1)).sub ((hh 0 1).mul (hh 1 0))

theorem holo_mul {h k : ℍ → Matrix (Fin 2) (Fin 2) ℂ} (hh : ∀ i j, Holo fun z => h z i j) (hk : ∀ i j, Holo fun z => k z i j)
    (i j : Fin 2) : Holo fun z => (h z * k z) i j := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hh i 0).mul (hk 0 j)).add ((hh i 1).mul (hk 1 j))

theorem holo_inv {h : ℍ → Matrix (Fin 2) (Fin 2) ℂ} (hh : ∀ i j, Holo fun z => h z i j) (h0 : ∀ z, (h z).det ≠ 0) (i j : Fin 2) :
    Holo fun z => (h z)⁻¹ i j := by
  have hd := (holo_det hh).inv h0
  have e : ∀ z, (h z)⁻¹ i j = ((h z).det)⁻¹ * (h z).adjugate i j := fun z => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  simp only [e]
  refine hd.mul ?_
  simp only [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact hh 1 1
  · exact (hh 0 1).neg
  · exact (hh 1 0).neg
  · exact hh 0 0

/-- The determinant line bundle. -/
def det (E : Bundle X) : Line X where
  a γ z := (E.A γ z).det
  holo γ := holo_det (E.holo γ)
  ne := E.ne
  cocycle γ δ z := by rw [E.cocycle, Matrix.det_mul]

/-- `v` is a nonzero map of the line bundle `L` into `E`. -/
structure IsLineIn (E : Bundle X) (L : Line X) (v : ℍ → Fin 2 → ℂ) : Prop where
  holo : ∀ i, Holo fun z => v z i
  ne : ∃ z, v z ≠ 0
  map : ∀ γ z, L.a γ z • v (X.deck γ • z) = E.A γ z *ᵥ v z

/-- **Slope stability** in rank 2: every line in `E` has slope below that of `E`, `deg L < deg E / 2`. -/
def Stable (E : Bundle X) : Prop :=
  ∀ (L : Line X) (v : ℍ → Fin 2 → ℂ), E.IsLineIn L v → ∀ d D : ℤ, L.HasDegree d → E.det.HasDegree D → 2 * d < D

/-- Isomorphism of bundles. -/
def Iso (E F : Bundle X) : Prop :=
  ∃ h : ℍ → Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, Holo fun z => h z i j) ∧ (∀ z, (h z).det ≠ 0) ∧
    ∀ γ z, h (X.deck γ • z) * E.A γ z = F.A γ z * h z

theorem Iso.refl (E : Bundle X) : E.Iso E :=
  ⟨fun _ => 1, fun i j => Holo.const _, fun _ => by simp, fun γ z => by simp⟩

theorem Iso.symm {E F : Bundle X} (h : E.Iso F) : F.Iso E := by
  obtain ⟨h, hh, h0, hm⟩ := h
  refine ⟨fun z => (h z)⁻¹, holo_inv hh h0, fun z => ?_, fun γ z => ?_⟩
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero (h0 z)
  · have u1 : IsUnit (h z).det := isUnit_iff_ne_zero.2 (h0 z)
    have u2 : IsUnit (h (X.deck γ • z)).det := isUnit_iff_ne_zero.2 (h0 _)
    calc (h (X.deck γ • z))⁻¹ * F.A γ z = (h (X.deck γ • z))⁻¹ * (F.A γ z * h z) * (h z)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u1, Matrix.mul_one]
      _ = E.A γ z * (h z)⁻¹ := by rw [← hm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ u2, Matrix.one_mul]

theorem Iso.trans {E F G : Bundle X} (h1 : E.Iso F) (h2 : F.Iso G) : E.Iso G := by
  obtain ⟨h, hh, h0, hm⟩ := h1
  obtain ⟨k, hk, k0, km⟩ := h2
  refine ⟨fun z => k z * h z, holo_mul hk hh, fun z => ?_, fun γ z => ?_⟩
  · rw [Matrix.det_mul]; exact mul_ne_zero (k0 z) (h0 z)
  · rw [Matrix.mul_assoc, hm, ← Matrix.mul_assoc, km, Matrix.mul_assoc]

/-- An isomorphic bundle has trivial determinant if the first has. -/
theorem Iso.det_trivial {E F : Bundle X} (h : E.Iso F) (hE : E.det.Trivial) : F.det.Trivial := by
  obtain ⟨h, hh, h0, hm⟩ := h.symm
  obtain ⟨k, hk, k0, km⟩ := hE
  refine ⟨fun z => k z * (h z).det, hk.mul (holo_det hh), fun z => mul_ne_zero (k0 z) (h0 z), fun γ z => ?_⟩
  have h1 := congrArg Matrix.det (hm γ z)
  rw [Matrix.det_mul, Matrix.det_mul] at h1
  have h2 := km γ z
  show k (X.deck γ • z) * (h (X.deck γ • z)).det * (F.A γ z).det = k z * (h z).det
  rw [mul_assoc, h1, ← mul_assoc]
  exact congrArg (· * (h z).det) h2

end Bundle

/-! ## 3. Flat bundles and the named assumption -/

/-- **The flat bundle** of a unitary representation of the surface group: its factor of automorphy is constant. -/
def flatBundle (X : Surface g) (ρ : SurfaceGroup g →* unitaryGroup (Fin 2) ℂ) : Bundle X where
  A γ _ := (ρ γ : Matrix (Fin 2) (Fin 2) ℂ)
  holo γ i j := Holo.const _
  ne γ _ := by
    have h := congrArg Matrix.det (mem_unitaryGroup_iff.1 (ρ γ).2)
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  cocycle γ δ _ := by rw [map_mul]; rfl

/-- **Irreducible**: no line of `ℂ²` is kept by the whole group. -/
def Irreducible (ρ : SurfaceGroup g →* unitaryGroup (Fin 2) ℂ) : Prop :=
  ∀ v : Fin 2 → ℂ, v ≠ 0 → ∃ γ, ∀ c : ℂ, (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ≠ c • v

/-- **The theorem of Narasimhan and Seshadri** on `X`, in rank 2 and degree 0, as a named assumption: a bundle has degree 0 and is stable
exactly when it is the flat bundle of an irreducible unitary representation of the surface group. -/
def NarasimhanSeshadri (X : Surface g) : Prop :=
  ∀ E : Bundle X, (E.det.HasDegree 0 ∧ E.Stable) ↔ ∃ ρ : SurfaceGroup g →* unitaryGroup (Fin 2) ℂ, Irreducible ρ ∧ E.Iso (flatBundle X ρ)

/-! ## 4. Isomorphisms of flat bundles are constant -/

/-- **The maximum principle on the compact surface**: a holomorphic vector function whose norm the surface group preserves is constant. -/
theorem const_of_norm_invariant (X : Surface g) {ι : Type*} [Fintype ι] {F : ℍ → EuclideanSpace ℂ ι} (hF : ∀ i, Holo fun z => F z i)
    (hi : ∀ γ z, ‖F (X.deck γ • z)‖ = ‖F z‖) (z w : ℍ) : F z = F w := by
  have hd : DifferentiableOn ℂ (F ∘ ofComplex) {z : ℂ | 0 < z.im} := differentiableOn_euclidean.2 hF
  have hc : Continuous F := by
    have e : F = (F ∘ ofComplex) ∘ ((↑) : ℍ → ℂ) := by funext z; simp [ofComplex_apply]
    rw [e]
    exact hd.continuousOn.comp_continuous continuous_coe fun z => z.im_pos
  obtain ⟨K, hK, hcov⟩ := X.compact
  obtain ⟨γ₀, h₀⟩ := hcov z
  obtain ⟨m, -, hmax⟩ := hK.exists_isMaxOn ⟨_, h₀⟩ hc.norm.continuousOn
  have hglob : ∀ w, ‖F w‖ ≤ ‖F m‖ := fun w => by
    obtain ⟨γ, hγ⟩ := hcov w
    rw [← hi γ w]; exact hmax hγ
  have hE := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_halfSpace_im_gt 0).isPreconnected isOpen_upperHalfPlaneSet hd
    (c := (m : ℂ)) m.im_pos fun w _ => by
      show ‖F (ofComplex w)‖ ≤ ‖F (ofComplex (m : ℂ))‖
      rw [ofComplex_apply]; exact hglob _
  have h1 : ∀ w : ℍ, F w = F m := fun w => by
    have h := hE (show (w : ℂ) ∈ {z : ℂ | 0 < z.im} from w.im_pos)
    simpa [ofComplex_apply] using h
  rw [h1 z, h1 w]

/-- The sum of the squares of the entries, as a trace. -/
theorem sum_sq_eq_trace (M : Matrix (Fin 2) (Fin 2) ℂ) : ((∑ p : Fin 2 × Fin 2, ‖M p.1 p.2‖ ^ 2 : ℝ) : ℂ) = (star M * M).trace := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.star_apply, RCLike.star_def]
  simp only [Complex.conj_mul']
  push_cast
  ring

/-- **An isomorphism of flat unitary bundles is a constant matrix.** -/
theorem flat_iso_const (X : Surface g) {ρ σ : SurfaceGroup g →* unitaryGroup (Fin 2) ℂ} (h : (flatBundle X ρ).Iso (flatBundle X σ)) :
    ∃ H : Matrix (Fin 2) (Fin 2) ℂ, H.det ≠ 0 ∧ ∀ γ, H * (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) = σ γ * H := by
  obtain ⟨h, hh, h0, hm⟩ := h
  let F : ℍ → EuclideanSpace ℂ (Fin 2 × Fin 2) := fun z => WithLp.toLp 2 fun p => h z p.1 p.2
  have hn : ∀ z, ((‖F z‖ ^ 2 : ℝ) : ℂ) = (star (h z) * h z).trace := fun z => by
    rw [EuclideanSpace.norm_sq_eq, ← sum_sq_eq_trace]
  have hinv : ∀ γ z, ‖F (X.deck γ • z)‖ = ‖F z‖ := fun γ z => by
    have hr := mem_unitaryGroup_iff.1 (ρ γ).2
    have hs := mem_unitaryGroup_iff'.1 (σ γ).2
    have e : h (X.deck γ • z) = (σ γ : Matrix (Fin 2) (Fin 2) ℂ) * h z * star (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) := by
      have h1 : h (X.deck γ • z) * (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) = σ γ * h z := hm γ z
      rw [← h1, Matrix.mul_assoc, hr, Matrix.mul_one]
    have h2 : (star (h (X.deck γ • z)) * h (X.deck γ • z)).trace = (star (h z) * h z).trace := by
      rw [e, star_mul, star_mul, star_star]
      calc ((ρ γ : Matrix (Fin 2) (Fin 2) ℂ) * (star (h z) * star (σ γ : Matrix (Fin 2) (Fin 2) ℂ)) *
            ((σ γ : Matrix (Fin 2) (Fin 2) ℂ) * h z * star (ρ γ : Matrix (Fin 2) (Fin 2) ℂ))).trace
          = ((ρ γ : Matrix (Fin 2) (Fin 2) ℂ) * (star (h z) * (star (σ γ : Matrix (Fin 2) (Fin 2) ℂ) * σ γ) * h z *
              star (ρ γ : Matrix (Fin 2) (Fin 2) ℂ))).trace := by simp only [Matrix.mul_assoc]
        _ = (star (h z) * h z * (star (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) * ρ γ)).trace := by
            rw [hs, Matrix.mul_one, Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = _ := by rw [mem_unitaryGroup_iff'.1 (ρ γ).2, Matrix.mul_one]
    have h3 : ‖F (X.deck γ • z)‖ ^ 2 = ‖F z‖ ^ 2 := by
      have := (hn (X.deck γ • z)).trans (h2.trans (hn z).symm)
      exact_mod_cast this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h3
  have hc := const_of_norm_invariant X (F := F) (fun p => hh p.1 p.2) hinv
  have hc' : ∀ z w, h z = h w := fun z w => by
    ext i j
    exact congrArg (fun v : EuclideanSpace ℂ (Fin 2 × Fin 2) => v (i, j)) (hc z w)
  refine ⟨h I, h0 I, fun γ => ?_⟩
  have h1 : h (X.deck γ • I) * (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) = σ γ * h I := hm γ I
  rwa [hc' (X.deck γ • I) I] at h1

/-- A flat unitary bundle with trivial determinant comes from `SU(2)`. -/
theorem det_eq_one_of_trivial (X : Surface g) {ρ : SurfaceGroup g →* unitaryGroup (Fin 2) ℂ} (h : (flatBundle X ρ).det.Trivial)
    (γ : SurfaceGroup g) : (ρ γ : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
  obtain ⟨k, hk, k0, km⟩ := h
  have hm : ∀ γ z, k (X.deck γ • z) * (ρ γ : Matrix (Fin 2) (Fin 2) ℂ).det = k z := km
  have hu : ∀ γ, ‖(ρ γ : Matrix (Fin 2) (Fin 2) ℂ).det‖ = 1 := fun γ => by
    have h := congrArg Matrix.det (mem_unitaryGroup_iff.1 (ρ γ).2)
    rw [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose] at h
    have h2 := congrArg norm h
    rw [norm_mul, norm_star, norm_one] at h2
    nlinarith [norm_nonneg (ρ γ : Matrix (Fin 2) (Fin 2) ℂ).det]
  let F : ℍ → EuclideanSpace ℂ (Fin 1) := fun z => WithLp.toLp 2 fun _ => k z
  have hn : ∀ z, ‖F z‖ = ‖k z‖ := fun z => by
    rw [EuclideanSpace.norm_eq]; simp [F]
  have hc := const_of_norm_invariant X (F := F) (fun _ => hk) fun γ z => by
    rw [hn, hn, ← hm γ z, norm_mul, hu, mul_one]
  have hk1 : k (X.deck γ • I) = k I := congrArg (fun v : EuclideanSpace ℂ (Fin 1) => v 0) (hc (X.deck γ • I) I)
  have h1 := hm γ I
  rw [hk1] at h1
  exact mul_left_cancel₀ (k0 I) (h1.trans (mul_one _).symm)

/-! ## 5. Irreducible `SU(2)` representations, up to conjugation -/

/-- `SU(2)` inside `U(2)`. -/
def toU : SUN 2 →* unitaryGroup (Fin 2) ℂ := Submonoid.inclusion specialUnitaryGroup_le_unitaryGroup

@[simp] theorem coe_toU (U : SUN 2) : (toU U : Matrix (Fin 2) (Fin 2) ℂ) = U := rfl

/-- **Schur's lemma** in rank 2: a matrix that commutes with an irreducible representation is a scalar. -/
theorem schur {ρ : SurfaceGroup g →* unitaryGroup (Fin 2) ℂ} (hρ : Irreducible ρ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ γ, M * (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) = ρ γ * M) : ∃ c : ℂ, M = c • 1 := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hv1 : M *ᵥ v = c • v := by simpa using hv.apply_eq_smul
  obtain ⟨γ, hγ⟩ := hρ v hv.2
  set w : Fin 2 → ℂ := (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v with hw
  have hw1 : M *ᵥ w = c • w := by
    rw [hw, Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec, hv1, Matrix.mulVec_smul]
  -- `v` and `w` are independent
  have hdet : v 0 * w 1 - v 1 * w 0 ≠ 0 := by
    intro h0
    by_cases h : v 0 = 0
    · have h1 : v 1 ≠ 0 := fun h1 => hv.2 (by ext i; fin_cases i <;> simp [h, h1])
      have hw0 : w 0 = 0 := by
        rw [h, zero_mul, zero_sub, neg_eq_zero] at h0
        exact (mul_eq_zero.1 h0).resolve_left h1
      refine hγ (w 1 / v 1) (funext fun i => ?_)
      fin_cases i
      · show w 0 = w 1 / v 1 * v 0
        rw [hw0, h, mul_zero]
      · show w 1 = w 1 / v 1 * v 1
        rw [div_mul_cancel₀ _ h1]
    · refine hγ (w 0 / v 0) (funext fun i => ?_)
      fin_cases i
      · show w 0 = w 0 / v 0 * v 0
        rw [div_mul_cancel₀ _ h]
      · show w 1 = w 0 / v 0 * v 1
        field_simp
        linear_combination h0
  have a0 := congrFun hv1 0
  have a1 := congrFun hv1 1
  have b0 := congrFun hw1 0
  have b1 := congrFun hw1 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at a0 a1 b0 b1
  refine ⟨c, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · exact mul_right_cancel₀ hdet (by linear_combination w 1 * a0 - v 1 * b0)
  · exact mul_right_cancel₀ hdet (by linear_combination v 0 * b0 - w 0 * a0)
  · exact mul_right_cancel₀ hdet (by linear_combination w 1 * a1 - v 1 * b1)
  · exact mul_right_cancel₀ hdet (by linear_combination v 0 * b1 - w 0 * a1)

/-- **Flat bundles of irreducible `SU(2)` representations are isomorphic exactly when the representations are conjugate** in `SU(2)`. -/
theorem flat_iso_iff (X : Surface g) {ρ σ : SurfaceGroup g →* SUN 2} (hρ : Irreducible (toU.comp ρ)) :
    (flatBundle X (toU.comp ρ)).Iso (flatBundle X (toU.comp σ)) ↔ ∃ U : SUN 2, ∀ γ, σ γ = U * ρ γ * U⁻¹ := by
  constructor
  · intro h
    obtain ⟨H, hH, hm⟩ := flat_iso_const X h
    have hm' : ∀ γ, H * (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) = (σ γ : Matrix (Fin 2) (Fin 2) ℂ) * H := hm
    have hr : ∀ γ, (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) * star (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := fun γ =>
      mem_unitaryGroup_iff.1 (toU (ρ γ)).2
    have hs : ∀ γ, star (σ γ : Matrix (Fin 2) (Fin 2) ℂ) * (σ γ : Matrix (Fin 2) (Fin 2) ℂ) = 1 := fun γ =>
      mem_unitaryGroup_iff'.1 (toU (σ γ)).2
    have h1 : ∀ γ, star H * (σ γ : Matrix (Fin 2) (Fin 2) ℂ) = (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) * star H := fun γ => by
      have h := congrArg star (hm' γ)
      rw [star_mul, star_mul] at h
      calc star H * (σ γ : Matrix (Fin 2) (Fin 2) ℂ)
          = (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) * (star (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) * star H) * (σ γ : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [← Matrix.mul_assoc, hr, Matrix.one_mul]
        _ = (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) * star H := by rw [h, Matrix.mul_assoc, Matrix.mul_assoc, hs, Matrix.mul_one]
    obtain ⟨c, hc⟩ := schur hρ (M := star H * H) fun γ => by
      show star H * H * (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) = (ρ γ : Matrix (Fin 2) (Fin 2) ℂ) * (star H * H)
      rw [Matrix.mul_assoc, hm', ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
    -- `c` is the positive real `|det H|`
    have hc0 : c = ((‖H 0 0‖ ^ 2 + ‖H 1 0‖ ^ 2 : ℝ) : ℂ) := by
      have h := congrFun (congrFun hc 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, RCLike.star_def, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one] at h
      rw [← h, Complex.conj_mul', Complex.conj_mul']
      push_cast
      rfl
    set r : ℝ := ‖H 0 0‖ ^ 2 + ‖H 1 0‖ ^ 2 with hrdef
    have hr0 : 0 ≤ r := by positivity
    have hdet : ‖H.det‖ = r := by
      have h := congrArg Matrix.det hc
      rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_smul, Matrix.det_one, mul_one, hc0] at h
      have h2 := congrArg norm h
      rw [norm_mul, norm_star, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, Fintype.card_fin, ← sq] at h2
      exact (sq_eq_sq₀ (norm_nonneg _) hr0).1 h2
    obtain ⟨s, hs2⟩ := IsAlgClosed.exists_pow_nat_eq H.det (n := 2) (by norm_num)
    have hs0 : s ≠ 0 := fun h => hH (by rw [← hs2, h]; norm_num)
    have hsn : ‖s‖ ^ 2 = r := by rw [← norm_pow, hs2, hdet]
    have hUu : s⁻¹ • H ∈ unitaryGroup (Fin 2) ℂ := by
      rw [mem_unitaryGroup_iff', star_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, hc0, smul_smul]
      have e : star s⁻¹ * s⁻¹ * (r : ℂ) = 1 := by
        have h2 : (r : ℂ) = star s * s := by
          rw [← hsn, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        have h3 : star s ≠ 0 := star_ne_zero.2 hs0
        rw [h2, star_inv₀]; field_simp
      rw [e, one_smul]
    have hUd : (s⁻¹ • H).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow, hs2, inv_mul_cancel₀ hH]
    refine ⟨⟨s⁻¹ • H, mem_specialUnitaryGroup_iff.2 ⟨hUu, hUd⟩⟩, fun γ => ?_⟩
    rw [eq_mul_inv_iff_mul_eq]
    apply Subtype.ext
    show (σ γ : Matrix (Fin 2) (Fin 2) ℂ) * (s⁻¹ • H) = s⁻¹ • H * (ρ γ : Matrix (Fin 2) (Fin 2) ℂ)
    rw [Matrix.mul_smul, Matrix.smul_mul, hm']
  · rintro ⟨U, hU⟩
    refine ⟨fun _ => U, fun i j => Holo.const _, fun _ => ?_, fun γ z => ?_⟩
    · rw [(mem_specialUnitaryGroup_iff.1 U.2).2]; exact one_ne_zero
    · have h : U * ρ γ = σ γ * U := by rw [hU γ]; group
      exact congrArg (Subtype.val : SUN 2 → Matrix (Fin 2) (Fin 2) ℂ) h

/-! ## 6. The match -/

/-- The unitary representation of a flat connection. -/
def rep (x : flat g) : SurfaceGroup g →* unitaryGroup (Fin 2) ℂ := toU.comp (flatEquivHom g x)

/-- The irreducible flat `SU(2)` connections. -/
abbrev IrrFlat (g : ℕ) : Type := {x : flat g // Irreducible (rep x)}

/-- Gauge equivalence: conjugation of all the holonomies by one element of `SU(2)`. -/
def gauge (g : ℕ) : Setoid (IrrFlat g) where
  r x y := ∃ U : SUN 2, ∀ γ, flatEquivHom g y.1 γ = U * flatEquivHom g x.1 γ * U⁻¹
  iseqv :=
    ⟨fun x => ⟨1, fun γ => by simp⟩, fun {x y} ⟨U, h⟩ => ⟨U⁻¹, fun γ => by rw [h γ]; group⟩,
      fun {x y z} ⟨U, h⟩ ⟨V, k⟩ => ⟨V * U, fun γ => by rw [k γ, h γ]; group⟩⟩

/-- The stable bundles of rank 2 with trivial determinant. -/
abbrev StableBundle (X : Surface g) : Type := {E : Bundle X // E.det.Trivial ∧ E.Stable}

/-- Isomorphism of stable bundles. -/
def isoSetoid (X : Surface g) : Setoid (StableBundle X) where
  r E F := E.1.Iso F.1
  iseqv := ⟨fun E => Bundle.Iso.refl E.1, fun h => h.symm, fun h k => h.trans k⟩

theorem rep_det_trivial (X : Surface g) (x : flat g) : (flatBundle X (rep x)).det.Trivial :=
  ⟨fun _ => 1, Holo.const 1, fun _ => one_ne_zero, fun γ z => by
    show 1 * (flatEquivHom g x γ : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    rw [(mem_specialUnitaryGroup_iff.1 (flatEquivHom g x γ).2).2, one_mul]⟩

variable {X : Surface g}

/-- The stable bundle of an irreducible flat connection. -/
def toStable (hNS : NarasimhanSeshadri X) (x : IrrFlat g) : StableBundle X :=
  ⟨flatBundle X (rep x.1), rep_det_trivial X x.1, ((hNS _).2 ⟨rep x.1, x.2, Bundle.Iso.refl _⟩).2⟩

/-- **From Narasimhan–Seshadri: the irreducible flat `SU(2)` connections up to gauge are the stable bundles of rank 2 with trivial
determinant up to isomorphism.** -/
def moduliEquiv (hNS : NarasimhanSeshadri X) : Quotient (gauge g) ≃ Quotient (isoSetoid X) :=
  Equiv.ofBijective
    (Quotient.map' (s₁ := gauge g) (s₂ := isoSetoid X) (toStable hNS) fun x _ h => (flat_iso_iff X x.2).2 h) <| by
    constructor
    · intro a b
      induction a using Quotient.inductionOn'
      induction b using Quotient.inductionOn'
      rename_i x y
      intro h
      have h1 : (flatBundle X (rep x.1)).Iso (flatBundle X (rep y.1)) := Quotient.exact (s := isoSetoid X) h
      exact Quotient.sound (s := gauge g) ((flat_iso_iff X x.2).1 h1)
    · intro b
      induction b using Quotient.inductionOn'
      rename_i E
      obtain ⟨ρ, hρ, hiso⟩ := (hNS E.1).1 ⟨E.2.1.hasDegree, E.2.2⟩
      have hd := det_eq_one_of_trivial X (hiso.det_trivial E.2.1)
      let ρ' : SurfaceGroup g →* SUN 2 :=
        { toFun := fun γ => ⟨ρ γ, mem_specialUnitaryGroup_iff.2 ⟨(ρ γ).2, hd γ⟩⟩
          map_one' := by apply Subtype.ext; simp
          map_mul' := fun a b => by apply Subtype.ext; simp }
      have e : rep ((flatEquivHom g).symm ρ') = ρ := by
        unfold rep
        rw [Equiv.apply_symm_apply]; rfl
      refine ⟨Quotient.mk (gauge g) ⟨(flatEquivHom g).symm ρ', by rw [e]; exact hρ⟩, ?_⟩
      refine Quotient.sound (s := isoSetoid X) ?_
      show (flatBundle X (rep ((flatEquivHom g).symm ρ'))).Iso E.1
      rw [e]; exact hiso.symm

/-- The class of a flat connection goes to the class of its flat bundle. -/
theorem moduliEquiv_mk (hNS : NarasimhanSeshadri X) (x : IrrFlat g) :
    moduliEquiv hNS (Quotient.mk (gauge g) x) = Quotient.mk (isoSetoid X) (toStable hNS x) := rfl

/-- **The trivial connection's bundle is not stable**: the trivial line in it has slope equal to the bundle's, not below. -/
theorem trivial_not_stable (X : Surface g) : ¬ (flatBundle X 1).Stable := by
  intro h
  let L : Line X := ⟨fun _ _ => 1, fun _ => Holo.const 1, fun _ _ => one_ne_zero, fun _ _ _ => (mul_one 1).symm⟩
  have hL : L.Trivial := ⟨fun _ => 1, Holo.const 1, fun _ => one_ne_zero, fun _ _ => mul_one 1⟩
  have hD : (flatBundle X 1).det.Trivial := ⟨fun _ => 1, Holo.const 1, fun _ => one_ne_zero, fun γ z => by
    show 1 * ((1 : SurfaceGroup g →* unitaryGroup (Fin 2) ℂ) γ : Matrix (Fin 2) (Fin 2) ℂ).det = 1
    simp⟩
  have := h L (fun _ => ![1, 0]) ⟨fun i => Holo.const _, ⟨I, fun h0 => by simpa using congrFun h0 0⟩, fun γ z => by
    show (1 : ℂ) • ![(1 : ℂ), 0] = ((1 : SurfaceGroup g →* unitaryGroup (Fin 2) ℂ) γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![1, 0]
    simp⟩ 0 0 hL.hasDegree hD.hasDegree
  omega

/-- **`ζ(2g − 2)` and the stable bundles**, for `g ≥ 2`, with Narasimhan–Seshadri on `X` as the one assumption: the flat `SU(2)`
connections have density `ζ(2g − 2)`, and the irreducible ones up to gauge are the slope-stable bundles of rank 2 with trivial
determinant, each connection matched with its own flat bundle. -/
theorem zeta_and_stable_bundles (hg : 2 ≤ g) (hNS : NarasimhanSeshadri X) :
    Tendsto (fun ε => (((connHaar g).real {x | 1 - ε < halfReTr (hol g x)} / (sunHaar 2).real {U | 1 - ε < halfReTr U} : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (riemannZeta (2 * g - 2))) ∧
      ∃ e : Quotient (gauge g) ≃ Quotient (isoSetoid X),
        ∀ x : IrrFlat g, ∃ E : StableBundle X, E.1 = flatBundle X (rep x.1) ∧ e (Quotient.mk (gauge g) x) = Quotient.mk (isoSetoid X) E :=
  ⟨flat_density hg, moduliEquiv hNS, fun x => ⟨toStable hNS x, rfl, moduliEquiv_mk hNS x⟩⟩

end RH.FlatConnections
