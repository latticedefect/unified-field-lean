import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Coupled

/-!
# Translation along the circle of points

For a permutation `σ` of the `N` points, `RN σ` is `f ↦ f ∘ (z ↦ z ∘ σ)` on the state space, a linear isometry.

* `RQ σ`: the same on the form domain; it preserves the energy, and the coupling when `σ` commutes with the rotation of
  the circle.
* `ham_perm`: for such `σ` the Hamiltonian of `N` coupled points commutes with `RN σ`: it maps the domain to itself and
  `ham (RN σ x) = RN σ (ham x)`. `ham_translation`: in particular for `σ` the rotation `i ↦ i + 1`.

On the proof path: the translation symmetry of space of the coupled theory, at every number of points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace

variable {N : ℕ} (σ : Equiv.Perm (Fin N))

theorem mp_perm : MeasurePreserving (fun z : Fin N → ℍ => z ∘ σ) (muN N) (muN N) := by
  have h := measurePreserving_piCongrLeft (fun _ : Fin N => muT) σ.symm
  have e : (MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℍ) σ.symm : (Fin N → ℍ) → Fin N → ℍ) = fun z => z ∘ σ := by
    funext z k
    obtain ⟨m, rfl⟩ := σ.symm.surjective k
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    simp
  rw [e] at h
  exact h

/-- The points permuted: `(RN σ f)(z) = f(z ∘ σ)`. -/
def RN : HN N →ₗᵢ[ℂ] HN N := Lp.compMeasurePreservingₗᵢ ℂ (fun z : Fin N → ℍ => z ∘ σ) (mp_perm σ)

theorem RN_ae (f : HN N) : (RN σ f : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => f (z ∘ σ) :=
  Lp.coeFn_compMeasurePreserving f (mp_perm σ)

theorem RN_inv (f : HN N) : RN σ (RN σ⁻¹ f) = f := by
  refine Lp.ext ?_
  have h2 := (mp_perm σ).quasiMeasurePreserving.ae (RN_ae σ⁻¹ f)
  filter_upwards [RN_ae σ (RN σ⁻¹ f), h2] with z a b
  rw [a, b]
  congr 1
  funext k
  simp

/-! ## 1. On the core -/

/-- The points of a function permuted. -/
def rF (F : (Fin N → ℂ) → ℂ) (ζ : Fin N → ℂ) : ℂ := F (ζ ∘ σ)

theorem cz_comp (z : Fin N → ℍ) : cz z ∘ σ = cz (z ∘ σ) := rfl

theorem sl_rF (F : (Fin N → ℂ) → ℂ) (z : Fin N → ℍ) (i : Fin N) :
    sl (rF σ F) (cz z) i = sl F (cz (z ∘ σ)) (σ.symm i) := by
  funext w
  rw [sl, rF, sl, ← cz_comp]
  congr 1
  funext k
  by_cases h : k = σ.symm i
  · subst h; simp
  · have h' : σ k ≠ i := fun e => h (by rw [← e]; simp)
    simp [Function.update_of_ne h, Function.update_of_ne h']

theorem at_symm (z : Fin N → ℍ) (i : Fin N) : (z ∘ σ) (σ.symm i) = z i := by simp

theorem Dx_rF (F : (Fin N → ℂ) → ℂ) (i : Fin N) (z : Fin N → ℍ) : Dx i (rF σ F) z = Dx (σ.symm i) F (z ∘ σ) := by
  rw [Dx, Dx, sl_rF, at_symm]

theorem Dy_rF (F : (Fin N → ℂ) → ℂ) (i : Fin N) (z : Fin N → ℍ) : Dy i (rF σ F) z = Dy (σ.symm i) F (z ∘ σ) := by
  rw [Dy, Dy, sl_rF, at_symm]

theorem lapAt_rF (F : (Fin N → ℂ) → ℂ) (i : Fin N) (z : Fin N → ℍ) :
    lapAt i (rF σ F) z = lapAt (σ.symm i) F (z ∘ σ) := by
  rw [lapAt, lapAt, sl_rF, at_symm]

theorem isCore_rF {F : (Fin N → ℂ) → ℂ} (h : IsCore F) : IsCore (rF σ F) where
  smooth := by
    have h1 : ContDiff ℝ 2 fun ζ : Fin N → ℂ => ζ ∘ σ := contDiff_pi.2 fun k => contDiff_apply ℝ ℂ (σ k)
    exact h.smooth.comp h1.contDiffOn fun ζ hζ k => hζ (σ k)
  walls i z hz := by
    rw [sl_rF]
    refine h.walls _ _ fun k hk => hz (σ k) fun e => hk ?_
    rw [← e]; simp
  mem := h.mem.comp_measurePreserving (mp_perm σ)
  memx i := by
    rw [show Dx i (rF σ F) = fun z => Dx (σ.symm i) F (z ∘ σ) from funext (Dx_rF σ F i)]
    exact (h.memx _).comp_measurePreserving (mp_perm σ)
  memy i := by
    rw [show Dy i (rF σ F) = fun z => Dy (σ.symm i) F (z ∘ σ) from funext (Dy_rF σ F i)]
    exact (h.memy _).comp_measurePreserving (mp_perm σ)
  meml i := by
    rw [show lapAt i (rF σ F) = fun z => lapAt (σ.symm i) F (z ∘ σ) from funext (lapAt_rF σ F i)]
    exact (h.meml _).comp_measurePreserving (mp_perm σ)

/-- The relabelling of the components of `(f, ∇f)`. -/
def rel : Comp N ≃ Comp N := Equiv.optionCongr (Equiv.prodCongr σ.symm (Equiv.refl Bool))

theorem comp_rF (F : (Fin N → ℂ) → ℂ) (c : Comp N) (z : Fin N → ℍ) :
    comp (rF σ F) c z = comp F (rel σ c) (z ∘ σ) := by
  rcases c with _ | ⟨i, _ | _⟩
  · rfl
  · exact Dy_rF σ F i z
  · exact Dx_rF σ F i z

theorem cv_rF (F : Core N) (c : Comp N) : cv c ⟨rF σ F.1, isCore_rF σ F.2⟩ = RN σ (cv (rel σ c) F) := by
  refine Lp.ext ?_
  have h2 := (mp_perm σ).quasiMeasurePreserving.ae (cv_ae (rel σ c) F)
  filter_upwards [cv_ae c ⟨rF σ F.1, isCore_rF σ F.2⟩, RN_ae σ (cv (rel σ c) F), h2] with z a b d
  rw [a, b, d]
  exact comp_rF σ F.1 c z

/-! ## 2. On the form domain -/

/-- The points of a vector `(f, ∇f)` permuted. -/
def RG (u : GS N) : GS N := WithLp.toLp 2 fun c => RN σ (u (rel σ c))

theorem RG_apply (u : GS N) (c : Comp N) : RG σ u c = RN σ (u (rel σ c)) := rfl

theorem continuous_RG : Continuous (RG σ) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => ?_)
  exact (RN σ).continuous.comp (PiLp.proj 2 (fun _ : Comp N => HN N) (rel σ c) : GS N →L[ℂ] HN N).continuous

theorem RG_mem (u : QN N) : RG σ u ∈ QN N := by
  refine QN_induction (P := fun u => RG σ u ∈ QN N) ?_ (fun F => ?_) u
  · exact (Submodule.isClosed_topologicalClosure _).preimage (continuous_RG σ)
  · have : RG σ (gr F) = gr ⟨rF σ F.1, isCore_rF σ F.2⟩ := by
      ext1 c
      exact (cv_rF σ F c).symm
    rw [this]
    exact Submodule.le_topologicalClosure _ ⟨_, rfl⟩

/-- The points of a vector of the form domain permuted. -/
def RQ (u : QN N) : QN N := ⟨RG σ u, RG_mem σ u⟩

theorem emb_RQ (u : QN N) : embN N (RQ σ u) = RN σ (embN N u) := rfl

theorem RQ_inv (u : QN N) : RQ σ (RQ σ⁻¹ u) = u := embN_injective (by rw [emb_RQ, emb_RQ, RN_inv])

theorem inner_RQ (u v : QN N) : ⟪RQ σ u, RQ σ v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [inner_QN, inner_QN]
  refine Eq.trans ?_ (Equiv.sum_comp (rel σ) fun c => ⟪(u : GS N) c, (v : GS N) c⟫_ℂ)
  exact Finset.sum_congr rfl fun c _ => (RN σ).inner_map_map _ _

variable {σ} (hσ : ∀ i, σ (finRotate N i) = finRotate N (σ i))
include hσ

theorem coupling_perm (z : Fin N → ℍ) : coupling (z ∘ σ) = coupling z := by
  rw [coupling, coupling]
  refine Eq.trans ?_ (Equiv.sum_comp σ fun i => gap i z ^ 2)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [gap, Function.comp_apply, hσ]

theorem inner_coupOp_RQ (u v : QN N) : ⟪RQ σ u, coupOp N (RQ σ v)⟫_ℂ = ⟪u, coupOp N v⟫_ℂ := by
  rw [inner_coupOp, inner_coupOp, emb_RQ, emb_RQ]
  let G : (Fin N → ℍ) → ℂ := fun z => ((coupling z : ℝ) : ℂ) * (conj (embN N u z) * embN N v z)
  have hG : AEStronglyMeasurable G (muN N) := by
    refine ((Complex.continuous_ofReal.comp ?_).aestronglyMeasurable).mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _))
    exact continuous_finsetSum _ fun i _ => (continuous_gap i).pow 2
  have h1 : ∫ z, G (z ∘ σ) ∂muN N = ∫ z, G z ∂muN N := by
    have h2 := integral_map (mp_perm σ).measurable.aemeasurable (by rw [(mp_perm σ).map_eq]; exact hG)
    rw [(mp_perm σ).map_eq] at h2
    exact h2.symm
  refine Eq.trans (integral_congr_ae ?_) h1
  filter_upwards [RN_ae σ (embN N u), RN_ae σ (embN N v)] with z a b
  rw [a, b]
  simp only [G]
  rw [coupling_perm hσ]

/-- **A permutation of the points that commutes with the rotation of the circle commutes with the Hamiltonian.** -/
theorem ham_perm {κ : Type*} (T : WaveSystem κ) {ε : ℝ} (hε : 0 ≤ ε) (x : (ham T N hε).domain) :
    ∃ h : RN σ (x : HN N) ∈ (ham T N hε).domain, ham T N hε ⟨RN σ x, h⟩ = RN σ (ham T N hε x) := by
  obtain ⟨u, hu, h⟩ := (mem_op_iff (formE T N) (one_le_formM N hε) x (ham T N hε x)).1 ⟨x.2, rfl⟩
  have hu' : embN N u = x := hu
  refine (mem_op_iff (formE T N) (one_le_formM N hε) _ _).2 ⟨RQ σ u, ?_, fun v => ?_⟩
  · show embN N (RQ σ u) = _
    rw [emb_RQ, hu']
  · obtain ⟨w, rfl⟩ : ∃ w, RQ σ w = v := ⟨_, RQ_inv σ v⟩
    have h1 := h w
    have h2 : ∀ w, (formE T N).emb w = embN N w := fun _ => rfl
    rw [h2, h2, inner_pert] at h1 ⊢
    rw [inner_RQ, inner_coupOp_RQ hσ, emb_RQ, emb_RQ, LinearIsometry.inner_map_map, LinearIsometry.inner_map_map]
    exact h1

omit hσ in
/-- **Translation along the circle is a symmetry of the coupled theory.** -/
theorem ham_translation {κ : Type*} (T : WaveSystem κ) {ε : ℝ} (hε : 0 ≤ ε) (x : (ham T N hε).domain) :
    ∃ h : RN (finRotate N) (x : HN N) ∈ (ham T N hε).domain,
      ham T N hε ⟨RN (finRotate N) x, h⟩ = RN (finRotate N) (ham T N hε x) := ham_perm (fun _ => rfl) T hε x

end RH.GravityLaw.ManyPoints
