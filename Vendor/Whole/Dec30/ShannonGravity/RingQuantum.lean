import Vendor.Whole.Dec30.ShannonGravity.RingFlux

/-!
# The quantum ring with a flux

Tom, 2026-12-30: "Set up the quantum ring with a flux and prove its energy floor grows with the springs".

`RingFlux.lean` has the energy of the springs of a ring that carries a flux. Here the points of the ring move as quantum particles in the half-plane of shapes, as they do in the tree's lattice
(`ManyPoints`, `UnfoldedLattice`), and the springs carry the links.

**The theory** (§§1–4, for any number `M` of points and any continuous potential `V ≥ 0`).
* `HS M`: the square-integrable functions of `M` points of `ℍ`. `Fun M`: the `C²` functions with compact support, dense in it (`dense_st`).
* `QV V`, `energy V`: the closed form `∑_i ‖∇_i u‖² + ∫ V |u|²`; `emb_injective`: it is closable. **`ham V`**: its operator; **`ham_isSelfAdjoint`**; **`ham_core`**: on `Fun M` it is
  `∑_i −y_i² Δ_i + V`.
* `ground V`: the lowest energy. **`energy_ge`**: every point brings at least `1/4`, and the potential at least its least value.
* **`ground_over`**: for springs of strength `ε`, `ground (ε C)/ε` tends to the greatest lower bound of `C`.

**The ring** (§5). `ringH ℓ ε`: the Hamiltonian of a ring of `N` points with the links `ℓ`.
* **`quantum_floor`**: with the half loop wound `r` times the lowest energy is at least `N/4 + ε (2r log φ)²/N`. `ringH_floor`: the same for the Hamiltonian itself.
* **`quantum_cost`**: divided by `ε` it tends to `(2r log φ)²/N`, so the floor has the right rate. `quantum_rung`: this is `(log(A₊/A₋))²/N` of the golden hole of rung `r`.
* **`quantum_gap`**: with more turns it costs more, without bound: for `s < r` the difference of the two lowest energies goes to infinity with `ε`. With `s = 0` this is the ring with flux against
  the ring without.
* **`quantum_unit`**: for any flux at all, either the lowest energy over `ε` tends to `0`, or it is at least `N/4 + ε (2 log φ)²/N`.

**What it teaches.** In the ring without a flux, with its points kept in the table, the first gap stays bounded however stiff the springs (`RH.StiffLattice.gap_bounded`). The turns of the half loop do the opposite:
the lowest energies of different numbers of turns separate at a rate the springs set, `ε` times the difference of the squares of the turns times `(2 log φ)²/N`.

**Used by name.** `memLp_cpt`, `ibp_set`, `green_point`, `DD_mul`, `lapH_add` and their neighbours (`UnfoldedLattice`), whose §§11–14 are the pattern of §§1–3 here; `FormEmb`, `op`, `op_isSelfAdjoint`,
`op_lower_bound` (`ManyPoints/FormOperator`); `half_loop_cost`, `cost_or_unit` (`RingFlux`).

**Triviality check.** The floor is short: the springs cost at least their least value at every shape, and a point of `ℍ` has energy at least `1/4`. The other half, `quantum_cost`, takes one trial state near the best
shape. The content is that the theory is there (a closed form and a self-adjoint operator), and that the gap between fluxes grows while the gap without flux does not.

What is not here: the division by the relabellings that commute with the flux, which are symmetries of `ringH` (the states here are functions of the ring laid out in the half-plane, so the ring may sit anywhere along
the golden line); whether the lowest energy is reached; the next term, of the order of `√ε`; and the sum over fluxes. The links are fixed by hand, so the number of turns cannot change here, and no theorem says that a hole has one.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.FluxQuantum

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.UnfoldedLattice
open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real

variable {M : ℕ}

/-! ## 1. Functions of `M` points with compact support -/

/-- **The states**: the square-integrable functions of `M` points of the half-plane. -/
abbrev HS (M : ℕ) : Type := Lp ℂ 2 (volN M)

theorem memc {f : (Fin M → ℍ) → ℂ} (hf : Continuous f) {K : Set (Fin M → ℍ)} (hK : IsCompact K) (h0 : ∀ z, z ∉ K → f z = 0) : MemLp f 2 (volN M) ∧ Integrable f (volN M) := by
  have h := memLp_cpt (S := univ) MeasurableSet.univ hf hK fun z _ => h0 z
  rwa [Measure.restrict_univ] at h

theorem DD_off {f : (Fin M → ℍ) → ℂ} {K : Set (Fin M → ℍ)} (hK : IsCompact K) (h0 : ∀ z, z ∉ K → f z = 0) (v : ℂ) (i : Fin M) (z : Fin M → ℍ) (hz : z ∉ K) : DD v i f z = 0 :=
  DD_zero_off isOpen_univ hK (fun z _ => h0 z) v i z trivial hz

theorem lapH_off {G : (Fin M → ℍ) → ℂ} (h : C2N G) {K : Set (Fin M → ℍ)} (hK : IsCompact K) (h0 : ∀ z, z ∉ K → G z = 0) (i : Fin M) (z : Fin M → ℍ) (hz : z ∉ K) : lapH i G z = 0 :=
  lapH_zero_off isOpen_univ h hK (fun z _ => h0 z) i z trivial hz

theorem ibp_all (i : Fin M) {P : (Fin M → ℍ) → ℂ} (hP : C1N P) (v : ℂ) {K : Set (Fin M → ℍ)} (hK : IsCompact K) (h0 : ∀ z, z ∉ K → P z = 0) :
    ∫ z, (DD v i P z - v.im * P z) ∂volN M = 0 := by
  have := ibp_set (A := fun _ : Fin M => univ) (i := i) rfl (fun _ => isOpen_univ) hP v hK fun z _ => h0 z
  rwa [Set.pi_univ, Measure.restrict_univ] at this

/-- A `C²` function with compact support. -/
structure IsFun (G : (Fin M → ℍ) → ℂ) : Prop where
  smooth : C2N G
  cpt : ∃ K : Set (Fin M → ℍ), IsCompact K ∧ ∀ z, z ∉ K → G z = 0

/-- **The core**: the `C²` functions with compact support. -/
def Fun (M : ℕ) : Submodule ℂ ((Fin M → ℍ) → ℂ) where
  carrier := {G | IsFun G}
  zero_mem' := ⟨contDiffOn_const, ∅, isCompact_empty, fun _ _ => rfl⟩
  add_mem' := fun {F G} hF hG => by
    obtain ⟨K, hK, h1⟩ := hF.cpt
    obtain ⟨K', hK', h2⟩ := hG.cpt
    refine ⟨hF.smooth.add' hG.smooth, K ∪ K', hK.union hK', fun z hz => ?_⟩
    show F z + G z = 0
    rw [h1 z fun h => hz (Or.inl h), h2 z fun h => hz (Or.inr h), add_zero]
  smul_mem' := fun c F hF => by
    obtain ⟨K, hK, h1⟩ := hF.cpt
    refine ⟨hF.smooth.const_mul c, K, hK, fun z hz => ?_⟩
    show c * F z = 0
    rw [h1 z hz, mul_zero]

/-- Green's identity. -/
theorem green_all (i : Fin M) {G : (Fin M → ℍ) → ℂ} (h : IsFun G) : ∫ z, conj (G z) * lapH i G z ∂volN M = ∫ z, ((gden i G z : ℝ) : ℂ) ∂volN M := by
  obtain ⟨K, hK, h0⟩ := h.cpt
  have hs := h.smooth
  have hP : ∀ v, C1N fun z => conj (G z) * DD v i G z := fun v => hs.c1.star.mul (c1_DD hs v i)
  have h1 : ∀ v, ∀ z, z ∉ K → conj (G z) * DD v i G z = 0 := fun v z hn => by rw [h0 z hn, map_zero, zero_mul]
  have e : ∀ v, Integrable (fun z => DD v i (fun z => conj (G z) * DD v i G z) z - v.im * (conj (G z) * DD v i G z)) (volN M) := fun v =>
    (memc (f := fun z => DD v i (fun z => conj (G z) * DD v i G z) z - v.im * (conj (G z) * DD v i G z)) (((hP v).continuous_DD v i).sub (continuous_const.mul (hP v).continuous)) hK
      fun z hn => by rw [DD_off hK (h1 v) v i z hn, h1 v z hn, mul_zero, sub_zero]).2
  have h2 := integral_add (e 1) (e Complex.I)
  rw [ibp_all i (hP 1) 1 hK (h1 1), ibp_all i (hP _) Complex.I hK (h1 _), add_zero] at h2
  have i1 := (memc (f := fun z => conj (G z) * lapH i G z) (hs.c1.star.continuous.mul (continuous_lapH hs i)) hK fun z hn => by rw [h0 z hn, map_zero, zero_mul]).2
  have i2 := (memc (f := fun z => ((gden i G z : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (continuous_gden hs.c1 i)) hK
    fun z hn => by rw [gden, DD_off hK h0 _ i z hn, DD_off hK h0 _ i z hn]; simp).2
  rw [← sub_eq_zero, ← integral_sub i1 i2, ← neg_eq_zero, ← integral_neg, ← h2]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [green_point hs i z]
  simp only [Complex.one_im, Complex.I_im, Complex.ofReal_zero, Complex.ofReal_one]
  ring

/-! ## 2. The energy form -/

variable (V : C(Fin M → ℍ, ℝ))

/-- The components of a function: itself, its derivatives at each point in the two directions, and its product with `√V`. -/
abbrev Cmp (M : ℕ) := Option (Fin M × Bool) ⊕ Unit

/-- The components of `(G, ∇G, √V G)`. -/
def cmp (G : (Fin M → ℍ) → ℂ) : Cmp M → (Fin M → ℍ) → ℂ
  | Sum.inl none => G
  | Sum.inl (some (i, b)) => DD (dir b) i G
  | Sum.inr _ => fun z => ((√(V z) : ℝ) : ℂ) * G z

theorem continuous_root : Continuous fun z => ((√(V z) : ℝ) : ℂ) := Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp V.continuous)

theorem IsFun.memc {G : (Fin M → ℍ) → ℂ} (h : IsFun G) (c : Cmp M) : MemLp (cmp V G c) 2 (volN M) := by
  obtain ⟨K, hK, h0⟩ := h.cpt
  rcases c with (_ | ⟨i, b⟩) | i
  · exact (FluxQuantum.memc h.smooth.c1.continuous hK h0).1
  · exact (FluxQuantum.memc (h.smooth.c1.continuous_DD _ _) hK (DD_off hK h0 _ _)).1
  · exact (FluxQuantum.memc (f := fun z => ((√(V z) : ℝ) : ℂ) * G z) ((continuous_root V).mul h.smooth.c1.continuous) hK fun z hn => by rw [h0 z hn, mul_zero]).1

/-- **The differential expression** `∑_i −y_i² Δ_i + V`. -/
def hamV (G : (Fin M → ℍ) → ℂ) (z : Fin M → ℍ) : ℂ := ∑ i, lapH i G z + (V z : ℂ) * G z

theorem IsFun.memL {G : (Fin M → ℍ) → ℂ} (h : IsFun G) (i : Fin M) : MemLp (lapH i G) 2 (volN M) := by
  obtain ⟨K, hK, h0⟩ := h.cpt
  exact (FluxQuantum.memc (continuous_lapH h.smooth i) hK (lapH_off h.smooth hK h0 i)).1

theorem IsFun.memH {G : (Fin M → ℍ) → ℂ} (h : IsFun G) : MemLp (hamV V G) 2 (volN M) := by
  obtain ⟨K, hK, h0⟩ := h.cpt
  refine (FluxQuantum.memc ((continuous_finsetSum _ fun i _ => continuous_lapH h.smooth i).add ((Complex.continuous_ofReal.comp V.continuous).mul h.smooth.c1.continuous)) hK fun z hn => ?_).1
  show ∑ i, lapH i G z + (V z : ℂ) * G z = 0
  rw [h0 z hn, Finset.sum_eq_zero fun i _ => lapH_off h.smooth hK h0 i z hn]
  simp

/-- A component as a state. -/
def cv (c : Cmp M) : Fun M →ₗ[ℂ] HS M where
  toFun F := (IsFun.memc V F.2 c).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
    rcases c with (_ | ⟨i, b⟩) | i
    · rfl
    · exact DD_add (IsFun.smooth F.2).c1 (IsFun.smooth G.2).c1 _ _ _
    · exact mul_add _ _ _
  map_smul' a F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
    rcases c with (_ | ⟨i, b⟩) | i
    · rfl
    · exact DD_smul a (IsFun.smooth F.2).c1 _ _ _
    · show _ * (a * F.1 z) = a * (_ * F.1 z); ring

theorem cv_ae (c : Cmp M) (F : Fun M) : (cv V c F : (Fin M → ℍ) → ℂ) =ᵐ[volN M] cmp V F.1 c := (IsFun.memc V F.2 c).coeFn_toLp

/-- **A function of the core as a state.** -/
def st : Fun M →ₗ[ℂ] HS M := cv 0 (Sum.inl none)

theorem st_ae (F : Fun M) : (st F : (Fin M → ℍ) → ℂ) =ᵐ[volN M] F.1 := cv_ae 0 _ F

/-- `∑_i −y_i² Δ_i + V` on a function of the core, as a state. -/
def hv (F : Fun M) : HS M := (IsFun.memH V F.2).toLp _

theorem hv_ae (F : Fun M) : (hv V F : (Fin M → ℍ) → ℂ) =ᵐ[volN M] hamV V F.1 := (IsFun.memH V F.2).coeFn_toLp

/-- The Laplacian at one point on the core. -/
def lv (i : Fin M) : Fun M →ₗ[ℂ] HS M where
  toFun F := (IsFun.memL F.2 i).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => lapH_add (IsFun.smooth F.2) (IsFun.smooth G.2) i z)
  map_smul' a F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => lapH_const_mul (IsFun.smooth F.2) a i z)

theorem lv_ae (i : Fin M) (F : Fun M) : (lv i F : (Fin M → ℍ) → ℂ) =ᵐ[volN M] lapH i F.1 := (IsFun.memL F.2 i).coeFn_toLp

theorem inner_of_ae {F G : HS M} {f g : (Fin M → ℍ) → ℂ} (hF : (F : (Fin M → ℍ) → ℂ) =ᵐ[volN M] f) (hG : (G : (Fin M → ℍ) → ℂ) =ᵐ[volN M] g) : ⟪F, G⟫_ℂ = ∫ z, conj (f z) * g z ∂volN M := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF, hG] with z a b
  rw [a, b, RCLike.inner_apply, mul_comm]

theorem green_fun (i : Fin M) (F K : Fun M) : ⟪st F, lv i K⟫_ℂ =
    ⟪cv V (Sum.inl (some (i, true))) F, cv V (Sum.inl (some (i, true))) K⟫_ℂ + ⟪cv V (Sum.inl (some (i, false))) F, cv V (Sum.inl (some (i, false))) K⟫_ℂ := by
  refine polarize st (lv i) (cv V (Sum.inl (some (i, true)))) (cv V (Sum.inl (some (i, false)))) (fun F => ?_) F K
  have hF : IsFun F.1 := F.2
  rw [inner_of_ae (st_ae F) (lv_ae i F), inner_of_ae (cv_ae V _ F) (cv_ae V _ F), inner_of_ae (cv_ae V _ F) (cv_ae V _ F), green_all i hF]
  have hi : ∀ b, Integrable (fun z => conj (cmp V F.1 (Sum.inl (some (i, b))) z) * cmp V F.1 (Sum.inl (some (i, b))) z) (volN M) := fun b =>
    (hF.memc V _).star.integrable_mul (hF.memc V _)
  rw [← integral_add (hi true) (hi false)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [cmp, dir, gden, Complex.conj_mul']
  push_cast
  simp

/-- The space of the vectors `(f, ∇f, √V f)`. -/
abbrev GS (M : ℕ) : Type := PiLp 2 fun _ : Cmp M => HS M

/-- `F ↦ (F, ∇F, √V F)` on the core. -/
def gr : Fun M →ₗ[ℂ] GS M where
  toFun F := WithLp.toLp 2 fun c => cv V c F
  map_add' F G := by ext1 c; exact map_add (cv V c) F G
  map_smul' a F := by ext1 c; exact map_smul (cv V c) a F

/-- **The form domain**: the closure of the core for the norm `‖F‖² + ∑_i ‖∇_i F‖² + ∫ V |F|²`. -/
def QV : Submodule ℂ (GS M) := (LinearMap.range (gr V)).topologicalClosure

instance : CompleteSpace (QV V) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- A function of the core in the form domain. -/
def toQV : Fun M →ₗ[ℂ] QV V := (gr V).codRestrict (QV V) fun F => Submodule.le_topologicalClosure _ ⟨F, rfl⟩

variable {V}

theorem QV_induction {P : GS M → Prop} (hc : IsClosed {u | P u}) (h : ∀ F : Fun M, P (gr V F)) (u : QV V) : P u := by
  have h1 : (QV V : Set (GS M)) ⊆ {u | P u} := by
    rw [QV, Submodule.topologicalClosure_coe]
    refine closure_minimal ?_ hc
    rintro _ ⟨F, rfl⟩
    exact h F
  exact h1 u.2

theorem continuous_cmp (c : Cmp M) : Continuous fun u : GS M => u c := (PiLp.proj 2 (fun _ : Cmp M => HS M) c : GS M →L[ℂ] HS M).continuous

variable (V)

/-- The embedding of the form domain in the states. -/
def emb : QV V →L[ℂ] HS M := (PiLp.proj 2 (fun _ : Cmp M => HS M) (Sum.inl none) : GS M →L[ℂ] HS M) ∘L (QV V).subtypeL

variable {V}

theorem emb_toQV (F : Fun M) : emb V (toQV V F) = st F := rfl

/-- **The energy** `∑_i ‖∇_i u‖² + ‖√V u‖²` on the form domain. -/
def energy (u : QV V) : ℝ :=
  ∑ i, (‖(u : GS M) (Sum.inl (some (i, true)))‖ ^ 2 + ‖(u : GS M) (Sum.inl (some (i, false)))‖ ^ 2) + ‖(u : GS M) (Sum.inr ())‖ ^ 2

theorem inner_GS (u v : GS M) : ⟪u, v⟫_ℂ = ⟪u (Sum.inl none), v (Sum.inl none)⟫_ℂ +
    ∑ i, (⟪u (Sum.inl (some (i, true))), v (Sum.inl (some (i, true)))⟫_ℂ + ⟪u (Sum.inl (some (i, false))), v (Sum.inl (some (i, false)))⟫_ℂ) + ⟪u (Sum.inr ()), v (Sum.inr ())⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]

theorem norm_QV (u : QV V) : ‖u‖ ^ 2 = ‖emb V u‖ ^ 2 + energy u := by
  rw [Submodule.coe_norm, PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, energy, ← add_assoc]
  simp only [Fintype.sum_bool, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  rfl

theorem energy_nonneg (u : QV V) : 0 ≤ energy u := by unfold energy; positivity

theorem emb_contr (u : QV V) : ‖emb V u‖ ≤ ‖u‖ := by
  have h := norm_QV u
  exact le_of_sq_le_sq (by linarith [energy_nonneg u]) (norm_nonneg _)

theorem root_sq {V : C(Fin M → ℍ, ℝ)} (hV : ∀ z, 0 ≤ V z) (z : Fin M → ℍ) : ((√(V z) : ℝ) : ℂ) * ((√(V z) : ℝ) : ℂ) = V z := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hV z)]

/-- On the core the form is that of `1 + ∑_i −y_i² Δ_i + V`. -/
theorem inner_gr (hV : ∀ z, 0 ≤ V z) (F K : Fun M) : ⟪gr V F, gr V K⟫_ℂ = ⟪st F, st K + hv V K⟫_ℂ := by
  have hF : IsFun F.1 := F.2
  have hK : IsFun K.1 := K.2
  have e : ∀ z, conj (cmp V F.1 (Sum.inr ()) z) * cmp V K.1 (Sum.inr ()) z = (V z : ℂ) * (conj (F.1 z) * K.1 z) := fun z => by
    simp only [cmp, map_mul, Complex.conj_ofReal]
    linear_combination (conj (F.1 z) * K.1 z) * root_sq hV z
  have h1 : ⟪cv V (Sum.inr ()) F, cv V (Sum.inr ()) K⟫_ℂ = ∫ z, (V z : ℂ) * (conj (F.1 z) * K.1 z) ∂volN M := by
    rw [inner_of_ae (cv_ae V _ F) (cv_ae V _ K)]
    exact integral_congr_ae (ae_of_all _ e)
  have hi1 : Integrable (fun z => (V z : ℂ) * (conj (F.1 z) * K.1 z)) (volN M) :=
    ((hF.memc V (Sum.inr ())).star.integrable_mul (hK.memc V (Sum.inr ()))).congr (ae_of_all _ e)
  have hi2 : ∀ i, Integrable (fun z => conj (F.1 z) * lapH i K.1 z) (volN M) := fun i => (hF.memc 0 (Sum.inl none)).star.integrable_mul (hK.memL i)
  have h2 : ⟪st F, hv V K⟫_ℂ = ∑ i, ⟪st F, lv i K⟫_ℂ + ⟪cv V (Sum.inr ()) F, cv V (Sum.inr ()) K⟫_ℂ := by
    simp only [h1, fun i => inner_of_ae (st_ae F) (lv_ae i K)]
    rw [inner_of_ae (st_ae F) (hv_ae V K), ← integral_finsetSum _ fun i _ => hi2 i, ← integral_add (integrable_finsetSum _ fun i _ => hi2 i) hi1]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hamV]
    rw [← Finset.mul_sum]
    ring
  rw [inner_GS, inner_add_right, h2]
  simp only [fun i => green_fun V i F K]
  rw [← add_assoc]
  rfl

theorem inner_toQV (hV : ∀ z, 0 ≤ V z) (u : QV V) (K : Fun M) : ⟪u, toQV V K⟫_ℂ = ⟪emb V u, st K + hv V K⟫_ℂ := by
  refine QV_induction (P := fun u : GS M => ⟪u, gr V K⟫_ℂ = ⟪u (Sum.inl none), st K + hv V K⟫_ℂ) ?_ (fun F => inner_gr hV F K) u
  exact isClosed_eq (continuous_id.inner continuous_const) ((continuous_cmp _).inner continuous_const)

/-! ## 3. The form is closable, and the Hamiltonian -/

/-- A test function: real, `C²`, with compact support. -/
structure IsTst (K : Set (Fin M → ℍ)) (U : (Fin M → ℍ) → ℂ) : Prop where
  smooth : C2N U
  real : ∀ z, conj (U z) = U z
  cpt : IsCompact K
  off : ∀ z, z ∉ K → U z = 0

/-- A smooth real function on `ℂ^M` with compact support in the points of `ℍ`, read on `ℍ^M`. -/
theorem tst_of {g : (Fin M → ℂ) → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) (hgO : tsupport g ⊆ upN M) :
    IsTst (cz ⁻¹' tsupport g) fun z => ((g (cz z) : ℝ) : ℂ) := by
  refine ⟨C2N_cz (F := fun ζ => ((g ζ : ℝ) : ℂ)) (Complex.ofRealCLM.contDiff.comp hg).contDiffOn, fun z => Complex.conj_ofReal _, ?_, fun z hz => ?_⟩
  · refine ((isOpenEmbedding_cz (M := M)).isInducing.isCompact_preimage_iff fun ζ hζ => ?_).2 hgc
    obtain ⟨w, rfl⟩ := upN_cases (hgO hζ)
    exact ⟨w, rfl⟩
  · show ((g (cz z) : ℝ) : ℂ) = 0
    rw [image_eq_zero_of_notMem_tsupport hz, Complex.ofReal_zero]

theorem zero_of_tst {f : (Fin M → ℍ) → ℂ} (hf : LocallyIntegrable f (volN M)) (h : ∀ K U, IsTst K U → ∫ z, U z * f z ∂volN M = 0) : f =ᵐ[volN M] 0 := by
  have he := isOpenEmbedding_cz (M := M)
  have hm := he.measurableEmbedding
  have hr : range (cz : (Fin M → ℍ) → Fin M → ℂ) = upN M := by
    ext ζ
    exact ⟨by rintro ⟨z, rfl⟩; exact cz_mem z, fun h => by obtain ⟨z, rfl⟩ := upN_cases h; exact ⟨z, rfl⟩⟩
  have hf' : ∀ z, f (fun k => ofComplex (cz z k)) = f z := fun z => congrArg f (funext fun k => ofComplex_apply (z k))
  have h1 : LocallyIntegrableOn (fun ζ : Fin M → ℂ => f fun k => ofComplex (ζ k)) (upN M) ((volN M).map cz) := by
    rw [locallyIntegrableOn_iff isOpen_upN.isLocallyClosed]
    intro K hKO hK
    rw [hm.integrableOn_map_iff]
    exact (hf.integrableOn_isCompact ((he.isInducing.isCompact_preimage_iff (hKO.trans hr.symm.subset)).2 hK)).congr (ae_of_all _ fun z => (hf' z).symm)
  have h2 := isOpen_upN.ae_eq_zero_of_integral_contDiff_smul_eq_zero h1 fun g hg hgc hgO => by
    rw [hm.integral_map, ← h _ _ (tst_of (contDiff_infty.1 hg 2) hgc hgO)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show g (cz z) • f _ = _
    rw [hf', Complex.real_smul]
  rw [hm.ae_map_iff] at h2
  filter_upwards [h2] with z a
  rw [← hf']
  exact a (cz_mem z)

theorem tst_pair {K : Set (Fin M → ℍ)} {U : (Fin M → ℍ) → ℂ} (hU : Continuous U) (hK : IsCompact K) (h0 : ∀ z, z ∉ K → U z = 0) :
    ∃ y : HS M, ∀ x : HS M, ⟪y, x⟫_ℂ = ∫ z, conj (U z) * x z ∂volN M :=
  ⟨(memc hU hK h0).1.toLp _, fun _ => inner_of_ae (memc hU hK h0).1.coeFn_toLp (EventuallyEq.refl _ _)⟩

/-- The derivatives are the weak derivatives. -/
theorem weak_grad (u : QV V) (i : Fin M) (b : Bool) {K : Set (Fin M → ℍ)} {U : (Fin M → ℍ) → ℂ} (hT : IsTst K U) :
    ∫ z, U z * (u : GS M) (Sum.inl (some (i, b))) z ∂volN M = ∫ z, ((dir b).im * U z - DD (dir b) i U z) * emb V u z ∂volN M := by
  have cD : Continuous fun z => ((dir b).im : ℂ) * U z - DD (dir b) i U z := (continuous_const.mul hT.smooth.c1.continuous).sub (hT.smooth.c1.continuous_DD _ _)
  have zD : ∀ z, z ∉ K → ((dir b).im : ℂ) * U z - DD (dir b) i U z = 0 := fun z hz => by rw [hT.off z hz, DD_off hT.cpt hT.off _ i z hz]; simp
  obtain ⟨y1, h1⟩ := tst_pair hT.smooth.c1.continuous hT.cpt hT.off
  obtain ⟨y2, h2⟩ := tst_pair cD hT.cpt zD
  have rD : ∀ z, conj (((dir b).im : ℂ) * U z - DD (dir b) i U z) = ((dir b).im : ℂ) * U z - DD (dir b) i U z := fun z => by
    rw [map_sub, map_mul, Complex.conj_ofReal, hT.real, ← DD_star hT.smooth.c1]
    simp only [hT.real]
  have e1 : ∀ x : HS M, ⟪y1, x⟫_ℂ = ∫ z, U z * x z ∂volN M := fun x => by rw [h1]; simp only [hT.real]
  have e2 : ∀ x : HS M, ⟪y2, x⟫_ℂ = ∫ z, ((dir b).im * U z - DD (dir b) i U z) * x z ∂volN M := fun x => by rw [h2]; simp only [rD]
  rw [← e1, ← e2]
  refine QV_induction (P := fun u : GS M => ⟪y1, u (Sum.inl (some (i, b)))⟫_ℂ = ⟪y2, u (Sum.inl none)⟫_ℂ) ?_ (fun F => ?_) u
  · exact isClosed_eq (continuous_const.inner (continuous_cmp _)) (continuous_const.inner (continuous_cmp _))
  · have hF : IsFun F.1 := F.2
    show ⟪y1, cv V (Sum.inl (some (i, b))) F⟫_ℂ = ⟪y2, cv V (Sum.inl none) F⟫_ℂ
    rw [e1, e2, ← sub_eq_zero]
    have a1 : ∫ z, U z * cv V (Sum.inl (some (i, b))) F z ∂volN M = ∫ z, U z * DD (dir b) i F.1 z ∂volN M :=
      integral_congr_ae (by filter_upwards [cv_ae V (Sum.inl (some (i, b))) F] with z hz; rw [hz]; rfl)
    have a2 : ∫ z, ((dir b).im * U z - DD (dir b) i U z) * cv V (Sum.inl none) F z ∂volN M = ∫ z, ((dir b).im * U z - DD (dir b) i U z) * F.1 z ∂volN M :=
      integral_congr_ae (by filter_upwards [cv_ae V (Sum.inl none) F] with z hz; rw [hz]; rfl)
    rw [a1, a2, ← integral_sub
      (memc (f := fun z => U z * DD (dir b) i F.1 z) (hT.smooth.c1.continuous.mul (hF.smooth.c1.continuous_DD _ _)) hT.cpt fun z hn => by rw [hT.off z hn, zero_mul]).2
      (memc (f := fun z => ((dir b).im * U z - DD (dir b) i U z) * F.1 z) (cD.mul hF.smooth.c1.continuous) hT.cpt fun z hn => by rw [zD z hn, zero_mul]).2,
      ← ibp_all i (hT.smooth.c1.mul hF.smooth.c1) (dir b) hT.cpt fun z hn => by rw [hT.off z hn, zero_mul]]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [DD_mul hT.smooth.c1 hF.smooth.c1]
    ring

/-- The last component is the product with `√V`. -/
theorem weak_pot (u : QV V) : ((u : GS M) (Sum.inr ()) : (Fin M → ℍ) → ℂ) =ᵐ[volN M] fun z => ((√(V z) : ℝ) : ℂ) * emb V u z := by
  have hc := continuous_root V
  have hl : ∀ x : HS M, LocallyIntegrable x (volN M) := fun x => (Lp.memLp x).locallyIntegrable (by norm_num)
  have hg : LocallyIntegrable (fun z => ((√(V z) : ℝ) : ℂ) * emb V u z) (volN M) := by
    rw [locallyIntegrable_iff]
    exact fun K hK => ((hl _).integrableOn_isCompact hK).continuousOn_mul hc.continuousOn hK
  have key := zero_of_tst ((hl ((u : GS M) (Sum.inr ()))).sub hg) fun K U hT => by
    have cD : Continuous fun z => U z * ((√(V z) : ℝ) : ℂ) := hT.smooth.c1.continuous.mul hc
    have zD : ∀ z, z ∉ K → U z * ((√(V z) : ℝ) : ℂ) = 0 := fun z hz => by rw [hT.off z hz, zero_mul]
    obtain ⟨y1, h1⟩ := tst_pair hT.smooth.c1.continuous hT.cpt hT.off
    obtain ⟨y2, h2⟩ := tst_pair cD hT.cpt zD
    have e1 : ∀ x : HS M, ⟪y1, x⟫_ℂ = ∫ z, U z * x z ∂volN M := fun x => by rw [h1]; simp only [hT.real]
    have e2 : ∀ x : HS M, ⟪y2, x⟫_ℂ = ∫ z, U z * ((√(V z) : ℝ) : ℂ) * x z ∂volN M := fun x => by rw [h2]; simp only [map_mul, hT.real, Complex.conj_ofReal]
    have e : ⟪y1, (u : GS M) (Sum.inr ())⟫_ℂ = ⟪y2, emb V u⟫_ℂ := by
      refine QV_induction (P := fun u : GS M => ⟪y1, u (Sum.inr ())⟫_ℂ = ⟪y2, u (Sum.inl none)⟫_ℂ) ?_ (fun F => ?_) u
      · exact isClosed_eq (continuous_const.inner (continuous_cmp _)) (continuous_const.inner (continuous_cmp _))
      · show ⟪y1, cv V (Sum.inr ()) F⟫_ℂ = ⟪y2, cv V (Sum.inl none) F⟫_ℂ
        rw [e1, e2]
        refine integral_congr_ae ?_
        filter_upwards [cv_ae V (Sum.inr ()) F, cv_ae V (Sum.inl none) F] with z a b
        rw [a, b]
        simp only [cmp]
        ring
    rw [e1, e2] at e
    have i1 : ∀ (P : (Fin M → ℍ) → ℂ), Continuous P → (∀ z, z ∉ K → P z = 0) → ∀ x : HS M, Integrable (fun z => P z * x z) (volN M) :=
      fun P hP h0 x => (memc hP hT.cpt h0).1.integrable_mul (Lp.memLp x)
    have e3 := integral_sub (i1 _ hT.smooth.c1.continuous hT.off ((u : GS M) (Sum.inr ()))) (i1 _ cD zD (emb V u))
    rw [e, sub_self] at e3
    rw [← e3]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [Pi.sub_apply]
    ring
  filter_upwards [key] with z hz
  exact sub_eq_zero.1 hz

variable (V)

/-- **The energy form is closable.** -/
theorem emb_injective : Function.Injective (emb V) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h0 : (emb V u : (Fin M → ℍ) → ℂ) =ᵐ[volN M] 0 := by rw [hu]; exact Lp.coeFn_zero _ _ _
  refine Subtype.ext ?_
  ext1 c
  show (u : GS M) c = 0
  rcases c with (_ | ⟨i, b⟩) | i
  · exact hu
  · refine Lp.ext ((zero_of_tst ((Lp.memLp _).locallyIntegrable (by norm_num)) fun K U hT => ?_).trans (Lp.coeFn_zero _ _ _).symm)
    rw [weak_grad u i b hT]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with z hz
    rw [hz]; simp
  · refine Lp.ext ((weak_pot u).trans (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm))
    filter_upwards [h0] with z hz
    rw [hz]; simp

/-- **The core is dense in the states.** -/
theorem dense_st : DenseRange (st : Fun M → HS M) := by
  have h : (LinearMap.range (st (M := M))).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    refine Lp.ext ((zero_of_tst ((Lp.memLp x).locallyIntegrable (by norm_num)) fun K U hT => ?_).trans (Lp.coeFn_zero _ _ _).symm)
    have h3 := hx _ ⟨⟨U, hT.smooth, K, hT.cpt, hT.off⟩, rfl⟩
    rw [inner_of_ae (st_ae _) (EventuallyEq.refl _ _)] at h3
    rw [← h3]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ = conj (U z) * x z
    rw [hT.real]
  exact (Submodule.dense_iff_topologicalClosure_eq_top).2 h

/-- The form domain embedded in the states. -/
def form : FormEmb (QV V) (HS M) where
  emb := emb V
  inj := emb_injective V
  dense := dense_st.mono (by rintro _ ⟨F, rfl⟩; exact ⟨toQV V F, rfl⟩)
  contr := emb_contr

/-- **The Hamiltonian** of `M` points of the half-plane in the potential `V`: the operator of the closed form `energy`. -/
def ham : HS M →ₗ.[ℂ] HS M := op (form V) (le_refl (1 : QV V →L[ℂ] QV V))

/-- **It is self-adjoint.** -/
theorem ham_isSelfAdjoint : IsSelfAdjoint (ham V) := op_isSelfAdjoint _ _

variable {V}

/-- **On the core it is `∑_i −y_i² Δ_i + V`.** -/
theorem ham_core (hV : ∀ z, 0 ≤ V z) (F : Fun M) : ∃ h : st F ∈ (ham V).domain, ham V ⟨st F, h⟩ = hv V F :=
  (mem_op_iff (form V) le_rfl (st F) (hv V F)).2 ⟨toQV V F, rfl, fun v => by
    have h1 : ⟪v, (1 : QV V →L[ℂ] QV V) (toQV V F)⟫_ℂ = _ := inner_toQV hV v F
    have h2 : ⟪(form V).emb v, (form V).emb (toQV V F)⟫_ℂ = ⟪emb V v, st F⟫_ℂ := rfl
    have h3 : ⟪(form V).emb v, hv V F⟫_ℂ = ⟪emb V v, hv V F⟫_ℂ := rfl
    rw [h1, h2, h3, inner_add_right, add_sub_cancel_left]⟩

/-- A bound on the form is a bound on the Hamiltonian. -/
theorem ham_ge {c : ℝ} (h : ∀ u : QV V, c * ‖emb V u‖ ^ 2 ≤ energy u) (x : (ham V).domain) : c * ‖(x : HS M)‖ ^ 2 ≤ (⟪(x : HS M), ham V x⟫_ℂ).re := by
  refine op_lower_bound (form V) le_rfl (fun u => ?_) x
  have h2 : (⟪u, (1 : QV V →L[ℂ] QV V) u⟫_ℂ).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [h2, norm_QV]
  have := h u
  show (1 + c) * ‖emb V u‖ ^ 2 ≤ _
  linarith

/-! ## 4. The lowest energy -/

theorem norm_sq_of_ae {x : HS M} {f : (Fin M → ℍ) → ℂ} (h : (x : (Fin M → ℍ) → ℂ) =ᵐ[volN M] f) : ‖x‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂volN M := by
  have h3 : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [← h3, inner_of_ae h h]
  simp only [Complex.conj_mul', ← Complex.ofReal_pow]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-- A point of the half-plane has energy at least `1/4`, on the core. -/
theorem quarter_fun (i : Fin M) (F : Fun M) : 1 / 4 * ‖st F‖ ^ 2 ≤ ‖cv V (Sum.inl (some (i, false))) F‖ ^ 2 := by
  have hF : IsFun F.1 := F.2
  obtain ⟨K, hK, h0⟩ := hF.cpt
  have hG := hF.smooth.c1
  have h1 := ibp_all i (hG.star.mul hG) Complex.I hK fun z hn => by rw [h0 z hn, mul_zero]
  have a1 := inner_of_ae (st_ae F) (cv_ae V (Sum.inl (some (i, false))) F)
  have a2 := inner_of_ae (cv_ae V (Sum.inl (some (i, false))) F) (st_ae F)
  have a3 := inner_of_ae (st_ae F) (st_ae F)
  have m0 := hF.memc V (Sum.inl none)
  have m1 := hF.memc V (Sum.inl (some (i, false)))
  have key : ⟪st F, cv V (Sum.inl (some (i, false))) F⟫_ℂ + ⟪cv V (Sum.inl (some (i, false))) F, st F⟫_ℂ = ⟪st F, st F⟫_ℂ := by
    have i1 : Integrable (fun z => conj (F.1 z) * cmp V F.1 (Sum.inl (some (i, false))) z) (volN M) := m0.star.integrable_mul m1
    have i2 : Integrable (fun z => conj (cmp V F.1 (Sum.inl (some (i, false))) z) * F.1 z) (volN M) := m1.star.integrable_mul m0
    have i3 : Integrable (fun z => conj (F.1 z) * F.1 z) (volN M) := m0.star.integrable_mul m0
    have i4 := integral_sub (i1.add i2) i3
    have i5 := integral_add i1 i2
    rw [a1, a2, a3, ← i5, ← sub_eq_zero, ← h1]
    refine i4.symm.trans (integral_congr_ae (ae_of_all _ fun z => ?_))
    have e1 : cmp V F.1 (Sum.inl (some (i, false))) z = DD Complex.I i F.1 z := rfl
    simp only [Pi.add_apply, e1, DD_mul hG.star hG, DD_star hG, Complex.I_im, Complex.ofReal_one]
    ring
  have h2 := congrArg Complex.re key
  have h3 : (⟪st F, st F⟫_ℂ).re = ‖st F‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  have h4 : (⟪cv V (Sum.inl (some (i, false))) F, st F⟫_ℂ).re = (⟪st F, cv V (Sum.inl (some (i, false))) F⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
  rw [Complex.add_re, h3, h4] at h2
  have h5 := norm_sub_sq (𝕜 := ℂ) (cv V (Sum.inl (some (i, false))) F) ((1 / 2 : ℂ) • st F)
  have h6 : RCLike.re ⟪cv V (Sum.inl (some (i, false))) F, (1 / 2 : ℂ) • st F⟫_ℂ = 1 / 2 * (⟪st F, cv V (Sum.inl (some (i, false))) F⟫_ℂ).re := by
    rw [inner_smul_right, ← h4]
    show ((1 / 2 : ℂ) * _).re = _
    simp [Complex.mul_re]
  have h7 : ‖(1 / 2 : ℂ) • st F‖ ^ 2 = 1 / 4 * ‖st F‖ ^ 2 := by rw [norm_smul, mul_pow]; norm_num
  rw [h6, h7] at h5
  nlinarith [sq_nonneg ‖cv V (Sum.inl (some (i, false))) F - (1 / 2 : ℂ) • st F‖]

theorem norm_pot (hV : ∀ z, 0 ≤ V z) (F : Fun M) : ‖cv V (Sum.inr ()) F‖ ^ 2 = ∫ z, V z * ‖F.1 z‖ ^ 2 ∂volN M := by
  rw [norm_sq_of_ae (cv_ae V _ F)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  show ‖((√(V z) : ℝ) : ℂ) * F.1 z‖ ^ 2 = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hV z)]

theorem int_pot (F : Fun M) : Integrable (fun z => V z * ‖F.1 z‖ ^ 2) (volN M) ∧ Integrable (fun z => ‖F.1 z‖ ^ 2) (volN M) := by
  have hF : IsFun F.1 := F.2
  obtain ⟨K, hK, h0⟩ := hF.cpt
  have hc := hF.smooth.c1.continuous
  have h1 := (memc (f := fun z => ((V z * ‖F.1 z‖ ^ 2 : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (V.continuous.mul (hc.norm.pow 2))) hK fun z hn => by rw [h0 z hn]; simp).2
  have h2 := (memc (f := fun z => ((‖F.1 z‖ ^ 2 : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (hc.norm.pow 2)) hK fun z hn => by rw [h0 z hn]; simp).2
  exact ⟨h1.re.congr (ae_of_all _ fun z => Complex.ofReal_re _), h2.re.congr (ae_of_all _ fun z => Complex.ofReal_re _)⟩

/-- **Every point brings at least `1/4`, and the potential at least its least value.** -/
theorem energy_ge (hV : ∀ z, 0 ≤ V z) {c : ℝ} (hc : ∀ z, c ≤ V z) (u : QV V) : ((M : ℝ) / 4 + c) * ‖emb V u‖ ^ 2 ≤ energy u := by
  have h1 : ∀ i, 1 / 4 * ‖emb V u‖ ^ 2 ≤ ‖(u : GS M) (Sum.inl (some (i, true)))‖ ^ 2 + ‖(u : GS M) (Sum.inl (some (i, false)))‖ ^ 2 := fun i => by
    refine QV_induction (P := fun u : GS M => 1 / 4 * ‖u (Sum.inl none)‖ ^ 2 ≤ ‖u (Sum.inl (some (i, true)))‖ ^ 2 + ‖u (Sum.inl (some (i, false)))‖ ^ 2) ?_ (fun F => ?_) u
    · exact isClosed_le (continuous_const.mul ((continuous_cmp _).norm.pow 2)) (((continuous_cmp _).norm.pow 2).add ((continuous_cmp _).norm.pow 2))
    · exact (quarter_fun (V := V) i F).trans (le_add_of_nonneg_left (sq_nonneg _))
  have h2 : c * ‖emb V u‖ ^ 2 ≤ ‖(u : GS M) (Sum.inr ())‖ ^ 2 := by
    refine QV_induction (P := fun u : GS M => c * ‖u (Sum.inl none)‖ ^ 2 ≤ ‖u (Sum.inr ())‖ ^ 2) ?_ (fun F => ?_) u
    · exact isClosed_le (continuous_const.mul ((continuous_cmp _).norm.pow 2)) ((continuous_cmp _).norm.pow 2)
    · show c * ‖st F‖ ^ 2 ≤ ‖cv V (Sum.inr ()) F‖ ^ 2
      rw [norm_pot hV, norm_sq_of_ae (st_ae F), ← integral_const_mul]
      exact integral_mono ((int_pot (V := V) F).2.const_mul c) (int_pot F).1 fun z => mul_le_mul_of_nonneg_right (hc z) (sq_nonneg _)
  have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  unfold energy
  linarith

variable (V)

/-- **The lowest energy** of `M` points in the potential `V`: the greatest lower bound of the energies of the unit states. -/
def ground : ℝ := sInf {e | ∃ u : QV V, ‖emb V u‖ = 1 ∧ energy u = e}

variable {V}

theorem energy_smul (c : ℂ) (u : QV V) : energy (c • u) = ‖c‖ ^ 2 * energy u := by
  have h : ∀ k, ‖((c • u : QV V) : GS M) k‖ ^ 2 = ‖c‖ ^ 2 * ‖(u : GS M) k‖ ^ 2 := fun k => by
    show ‖c • (u : GS M) k‖ ^ 2 = _
    rw [norm_smul, mul_pow]
  simp only [energy, h, ← mul_add, ← Finset.mul_sum]

theorem ground_le {u : QV V} (hu : emb V u ≠ 0) : ground V ≤ energy u / ‖emb V u‖ ^ 2 := by
  have hn := norm_pos_iff.2 hu
  refine csInf_le ⟨0, by rintro _ ⟨v, -, rfl⟩; exact energy_nonneg v⟩ ⟨((‖emb V u‖⁻¹ : ℝ) : ℂ) • u, ?_, ?_⟩
  · rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  · rw [energy_smul, Complex.norm_real, norm_inv, norm_norm, inv_pow]
    field_simp

/-- In every open set around a ring lives a function of the core that is not zero. -/
theorem exists_in {O : Set (Fin M → ℍ)} (hO : IsOpen O) {y₀ : Fin M → ℍ} (h₀ : y₀ ∈ O) : ∃ F : Fun M, st F ≠ 0 ∧ ∀ z, F.1 z ≠ 0 → z ∈ O := by
  have hmem : (cz '' O : Set (Fin M → ℂ)) ∈ 𝓝 (cz y₀) := ((isOpenEmbedding_cz (M := M)).isOpenMap _ hO).mem_nhds ⟨y₀, h₀, rfl⟩
  obtain ⟨g, hg1, hg2, hg3, -, hg5⟩ := exists_contDiff_tsupport_subset (n := 2) hmem
  have hgO : tsupport g ⊆ upN M := hg1.trans (by rintro _ ⟨z, -, rfl⟩; exact cz_mem z)
  have hT := tst_of (by exact_mod_cast hg3) hg2 hgO
  refine ⟨⟨_, hT.smooth, _, hT.cpt, hT.off⟩, fun h0 => ?_, fun z hz => ?_⟩
  · have h4 : ((0 : HS M) : (Fin M → ℍ) → ℂ) =ᵐ[volN M] fun _ => (0 : ℂ) := Lp.coeFn_zero _ _ _
    rw [← h0] at h4
    have h1 : (fun z : Fin M → ℍ => ((g (cz z) : ℝ) : ℂ)) =ᵐ[volN M] fun _ => (0 : ℂ) := (st_ae _).symm.trans h4
    have h2 := Continuous.ae_eq_iff_eq (volN M) hT.smooth.c1.continuous continuous_const |>.1 h1
    have h3 := congrFun h2 y₀
    simp [hg5] at h3
  · by_contra hn
    refine hz (hT.off z fun hk => hn ?_)
    obtain ⟨w, hw, e⟩ := hg1 hk
    rwa [(isOpenEmbedding_cz (M := M)).injective e] at hw

/-- **A trial state**: a function of the core that is not zero and lives where a continuous function is close to its value at a given ring. -/
theorem exists_trial (C : C(Fin M → ℍ, ℝ)) (y₀ : Fin M → ℍ) {δ : ℝ} (hδ : 0 < δ) : ∃ F : Fun M, st F ≠ 0 ∧ ∀ z, F.1 z ≠ 0 → C z ≤ C y₀ + δ := by
  obtain ⟨F, h1, h2⟩ := exists_in (isOpen_lt C.continuous continuous_const) (show y₀ ∈ {z | C z < C y₀ + δ} by simpa using hδ)
  exact ⟨F, h1, fun z hz => (h2 z hz).le⟩

/-- The potential `ε C`. -/
def scale (ε : ℝ) (C : C(Fin M → ℍ, ℝ)) : C(Fin M → ℍ, ℝ) := ⟨fun z => ε * C z, continuous_const.mul C.continuous⟩

variable {C : C(Fin M → ℍ, ℝ)}

/-- **The lowest energy is at most `ε` times the potential at any ring, up to a constant**, at every `ε`. -/
theorem ground_scale_le (hC : ∀ z, 0 ≤ C z) (y₀ : Fin M → ℍ) {δ : ℝ} (hδ : 0 < δ) : ∃ K : ℝ, ∀ ε : ℝ, 0 ≤ ε → ground (scale ε C) ≤ ε * (C y₀ + δ) + K := by
  obtain ⟨F, hF, h1⟩ := exists_trial C y₀ hδ
  have hn : 0 < ‖st F‖ ^ 2 := pow_pos (norm_pos_iff.2 hF) 2
  refine ⟨(∑ i, (‖cv 0 (Sum.inl (some (i, true))) F‖ ^ 2 + ‖cv 0 (Sum.inl (some (i, false))) F‖ ^ 2)) / ‖st F‖ ^ 2, fun ε hε => ?_⟩
  have hV : ∀ z, 0 ≤ scale ε C z := fun z => mul_nonneg hε (hC z)
  refine (ground_le (u := toQV (scale ε C) F) hF).trans ?_
  have e : energy (toQV (scale ε C) F) = ∑ i, (‖cv 0 (Sum.inl (some (i, true))) F‖ ^ 2 + ‖cv 0 (Sum.inl (some (i, false))) F‖ ^ 2) + ‖cv (scale ε C) (Sum.inr ()) F‖ ^ 2 := rfl
  have h2 : ‖cv (scale ε C) (Sum.inr ()) F‖ ^ 2 ≤ ε * (C y₀ + δ) * ‖st F‖ ^ 2 := by
    rw [norm_pot hV, norm_sq_of_ae (st_ae F), ← integral_const_mul]
    refine integral_mono (int_pot F).1 ((int_pot (V := C) F).2.const_mul _) fun z => ?_
    by_cases hz : F.1 z = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1 z hz) hε) (sq_nonneg _)
  show energy (toQV (scale ε C) F) / ‖st F‖ ^ 2 ≤ _
  rw [e, div_le_iff₀ hn, add_mul, div_mul_cancel₀ _ hn.ne']
  linarith

theorem exists_unit (V : C(Fin M → ℍ, ℝ)) (y₀ : Fin M → ℍ) : ∃ u : QV V, ‖emb V u‖ = 1 := by
  obtain ⟨F, hF, -⟩ := exists_trial V y₀ one_pos
  have hn := norm_pos_iff.2 hF
  refine ⟨((‖st F‖⁻¹ : ℝ) : ℂ) • toQV V F, ?_⟩
  rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, emb_toQV, inv_mul_cancel₀ hn.ne']

/-- **The lowest energy is at least `M/4 + ε c`** when the potential is at least `c`. -/
theorem ground_scale_ge (hC : ∀ z, 0 ≤ C z) {c : ℝ} (hc : ∀ z, c ≤ C z) {ε : ℝ} (hε : 0 ≤ ε) : (M : ℝ) / 4 + ε * c ≤ ground (scale ε C) := by
  obtain ⟨v, hv⟩ := exists_unit (scale ε C) fun _ => UpperHalfPlane.I
  refine le_csInf ⟨_, v, hv, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  have := energy_ge (V := scale ε C) (fun z => mul_nonneg hε (hC z)) (fun z => mul_le_mul_of_nonneg_left (hc z) hε) u
  rwa [hu, one_pow, mul_one] at this

/-- **The lowest energy over the strength of the springs tends to the greatest lower bound of the potential.** -/
theorem ground_over (hC : ∀ z, 0 ≤ C z) {m : ℝ} (hm : IsGLB {e | ∃ z, C z = e} m) : Tendsto (fun ε => ground (scale ε C) / ε) atTop (𝓝 m) := by
  have hle : ∀ z, m ≤ C z := fun z => hm.1 ⟨z, rfl⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with ε hε
    refine ha.trans_le ?_
    rw [le_div_iff₀ hε]
    have := ground_scale_ge hC hle hε.le
    have h4 : (0 : ℝ) ≤ (M : ℝ) / 4 := by positivity
    linarith
  · obtain ⟨_, ⟨y₀, rfl⟩, -, hy⟩ := hm.exists_between (show m < m + (b - m) / 3 by linarith)
    obtain ⟨K, hK⟩ := ground_scale_le hC y₀ (show 0 < (b - m) / 3 by linarith)
    filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (3 * K / (b - m))] with ε hε hε2
    rw [div_lt_iff₀ hε]
    rw [div_lt_iff₀ (by linarith)] at hε2
    have := hK ε hε.le
    nlinarith

/-! ## 5. The ring with a flux -/

variable {n : ℕ}

theorem continuous_link (ℓ : Fin (n + 1) → W) : Continuous (couplingLink ℓ) :=
  continuous_finsetSum _ fun i _ => ((continuous_apply i).dist ((continuous_const_smul (ℓ i)).comp (continuous_apply _))).pow 2

/-- The energy of the springs of the ring with the links `ℓ`. -/
def springs (ℓ : Fin (n + 1) → W) : C(Fin (n + 1) → ℍ, ℝ) := ⟨couplingLink ℓ, continuous_link ℓ⟩

theorem springs_nonneg (ℓ : Fin (n + 1) → W) (y : Fin (n + 1) → ℍ) : 0 ≤ springs ℓ y := by
  show 0 ≤ couplingLink ℓ y
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **The Hamiltonian of the quantum ring** of `n + 1` points with the links `ℓ` and springs of strength `ε`: `∑_i −y_i² Δ_i + ε ∑_i d(y_i, ℓ_i y_{i+1})²`. -/
def ringH (ℓ : Fin (n + 1) → W) (ε : ℝ) : HS (n + 1) →ₗ.[ℂ] HS (n + 1) := ham (scale ε (springs ℓ))

/-- **It is self-adjoint.** -/
theorem ringH_isSelfAdjoint (ℓ : Fin (n + 1) → W) (ε : ℝ) : IsSelfAdjoint (ringH ℓ ε) := ham_isSelfAdjoint _

/-- **On the core it is `∑_i −y_i² Δ_i + ε ∑_i d(y_i, ℓ_i y_{i+1})²`.** -/
theorem ringH_core (ℓ : Fin (n + 1) → W) {ε : ℝ} (hε : 0 ≤ ε) (F : Fun (n + 1)) :
    ∃ h : st F ∈ (ringH ℓ ε).domain, (ringH ℓ ε ⟨st F, h⟩ : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[volN (n + 1)] fun y => ∑ i, lapH i F.1 y + ((ε * couplingLink ℓ y : ℝ) : ℂ) * F.1 y := by
  obtain ⟨h, e⟩ := ham_core (V := scale ε (springs ℓ)) (fun z => mul_nonneg hε (springs_nonneg ℓ z)) F
  exact ⟨h, by rw [show ringH ℓ ε ⟨st F, h⟩ = _ from e]; exact hv_ae _ F⟩

/-- **The lowest energy of the quantum ring.** -/
def ringE (ℓ : Fin (n + 1) → W) (ε : ℝ) : ℝ := ground (scale ε (springs ℓ))

open RH.RingFlux (flux half half_loop_cost cost_or_unit)

/-- **The quantum floor**: with the half loop wound `r` times the lowest energy of `N = n + 1` points is at least `N/4 + ε (2r log φ)²/N`. -/
theorem quantum_floor {ℓ : Fin (n + 1) → W} {r : ℕ} (hℓ : flux ℓ = half ^ r) {ε : ℝ} (hε : 0 ≤ ε) :
    ((n : ℝ) + 1) / 4 + ε * ((2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1)) ≤ ringE ℓ ε := by
  have h := ground_scale_ge (C := springs ℓ) (springs_nonneg ℓ) (fun z => (half_loop_cost hℓ).2 ⟨z, rfl⟩) hε
  push_cast at h
  exact h

/-- **The same for the Hamiltonian**: `⟨x, H x⟩ ≥ (N/4 + ε (2r log φ)²/N) ‖x‖²`. -/
theorem ringH_floor {ℓ : Fin (n + 1) → W} {r : ℕ} (hℓ : flux ℓ = half ^ r) {ε : ℝ} (hε : 0 ≤ ε) (x : (ringH ℓ ε).domain) :
    (((n : ℝ) + 1) / 4 + ε * ((2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1))) * ‖(x : HS (n + 1))‖ ^ 2 ≤ (⟪(x : HS (n + 1)), ringH ℓ ε x⟫_ℂ).re := by
  refine ham_ge (fun u => ?_) x
  have h := energy_ge (V := scale ε (springs ℓ)) (fun z => mul_nonneg hε (springs_nonneg ℓ z)) (fun z => mul_le_mul_of_nonneg_left ((half_loop_cost hℓ).2 ⟨z, rfl⟩) hε) u
  push_cast at h
  exact h

/-- **The quantum cost of a flux**: the lowest energy over the strength of the springs tends to what the flux costs the springs, `(2r log φ)²/N`. -/
theorem quantum_cost {ℓ : Fin (n + 1) → W} {r : ℕ} (hℓ : flux ℓ = half ^ r) : Tendsto (fun ε => ringE ℓ ε / ε) atTop (𝓝 ((2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1))) :=
  ground_over (C := springs ℓ) (springs_nonneg ℓ) (half_loop_cost hℓ).isGLB

open RH.FabricEntropy RH.StateCount in
/-- **At the golden hole of rung `r`** the limit is the square of the logarithm of the ratio of its two areas, over `N`. -/
theorem quantum_rung {ℓ : Fin (n + 1) → W} {r : ℕ} (hr : 1 ≤ r) (hℓ : flux ℓ = half ^ r) :
    Tendsto (fun ε => ringE ℓ ε / ε) atTop (𝓝 (Real.log (area (goldM r) (goldA r) / innerArea (goldM r) (goldA r)) ^ 2 / (n + 1))) :=
  ground_over (C := springs ℓ) (springs_nonneg ℓ) (RH.RingFlux.every_rung hr hℓ).isGLB

/-- **More turns cost more, without bound**: for `s < r` the lowest energy with `r` half loops is above that with `s` by an amount that goes to infinity with the strength of the springs. -/
theorem quantum_gap {ℓ ℓ' : Fin (n + 1) → W} {r s : ℕ} (hrs : s < r) (hℓ : flux ℓ = half ^ r) (hℓ' : flux ℓ' = half ^ s) : Tendsto (fun ε => ringE ℓ ε - ringE ℓ' ε) atTop atTop := by
  have hφ := Real.log_pos Real.one_lt_goldenRatio
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set a := (2 * s * Real.log Real.goldenRatio) ^ 2 / ((n : ℝ) + 1) with ha
  set b := (2 * r * Real.log Real.goldenRatio) ^ 2 / ((n : ℝ) + 1) with hb
  have hab : a < b := by
    have h1 : (s : ℝ) < r := by exact_mod_cast hrs
    have h0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    refine div_lt_div_of_pos_right (pow_lt_pow_left₀ ?_ (by positivity) two_ne_zero) hn
    nlinarith
  obtain ⟨⟨y₀, hy⟩, -⟩ := half_loop_cost hℓ'
  obtain ⟨K, hK⟩ := ground_scale_le (C := springs ℓ') (springs_nonneg ℓ') y₀ (show 0 < (b - a) / 2 by linarith)
  have hy' : springs ℓ' y₀ = a := hy
  have h1 : Tendsto (fun ε : ℝ => ε * ((b - a) / 2) + (((n : ℝ) + 1) / 4 - K)) atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const (by linarith))
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop 0] with ε hε
  have h2 := quantum_floor hℓ hε
  have h3 := hK ε hε
  rw [hy'] at h3
  rw [← hb] at h2
  show _ ≤ ringE ℓ ε - ringE ℓ' ε
  have h4 : ringE ℓ' ε = ground (scale ε (springs ℓ')) := rfl
  rw [h4]
  nlinarith

/-- **For any flux**: either the lowest energy over the strength of the springs tends to `0`, or it is at least `N/4 + ε (2 log φ)²/N`, the floor of one half loop. -/
theorem quantum_unit (ℓ : Fin (n + 1) → W) :
    Tendsto (fun ε => ringE ℓ ε / ε) atTop (𝓝 0) ∨ ∀ ε : ℝ, 0 ≤ ε → ((n : ℝ) + 1) / 4 + ε * ((2 * Real.log Real.goldenRatio) ^ 2 / (n + 1)) ≤ ringE ℓ ε := by
  refine (cost_or_unit ℓ).imp (fun h => ?_) fun h ε hε => ?_
  · refine ground_over (C := springs ℓ) (springs_nonneg ℓ) ⟨by rintro _ ⟨y, rfl⟩; exact springs_nonneg ℓ y, fun b hb => ?_⟩
    by_contra hn
    obtain ⟨y, hy⟩ := h b (not_le.1 hn)
    exact absurd (hb ⟨y, rfl⟩) (not_le.2 hy)
  · have h1 := ground_scale_ge (C := springs ℓ) (springs_nonneg ℓ) (fun z => h z) hε
    push_cast at h1
    exact h1

end RH.FluxQuantum
