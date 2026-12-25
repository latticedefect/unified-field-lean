import Vendor.Whole.Dec25.RootIILimit.CausalBound
import Vendor.Whole.Dec25.RootIILimit.CausalLocal
import Vendor.Whole.Dec24.GravityLaw.Root.LatticeFlow

/-!
# The lattices with a cut coupling, and their speed bound at a finite number of points

The coupling of the tree's lattice is `∑_j d(z_j, z_{j+1})²`, which has no bound: the table has a cusp. Here the distance is cut at `κ`:
`cutOp κ = ∑_j min(d(z_j, z_{j+1}), κ)²`, a bounded operator. Everything else is as in `IsLatticeFlow`; in particular the Laplacians of the points stay, unbounded.

* `IsCutFlow T n W r e l V`: the Schrödinger equation of `r(t) (ham_0 + e(t) W − l(t))` on the domain of the uncoupled Hamiltonian `ham_0`, in the words of
  `Root.IsLatticeFlow`, for a bounded `W`.
* `exists_cutFlow`: it has a unitary evolution, for the coupling `∑_{j ∈ β} min(d(z_j, z_{j+1}), κ)²` of any set `β` of bonds (from `Sys.exists_flow`).
* `freeFlow_isCutFlow`: the independent billiards are the case `κ = 0`.
* `freeFlow_conj`: the evolution of independent points acts on operators as a tensor product.
* `evo_of_cutFlow`: in the interaction picture the propagator solves an equation with bounded coefficients, in the strong sense.
* **`cut_speed_site`**: for **every** cut flow `V`, a phase of one point `i` at the time `τ` and a phase of points more than `p − 1` steps from `i` at the time `σ ≤ τ`:
  the norm of the commutator is at most `2 (Λ τ − Λ σ)^p / p!`, `Λ' = 4 κ² r e`. The rate of the Laplacians enters only through the product `r e`, the strength of a bond.

Used by name: `lieb_robinson` (`CausalBound.lean`), `conj_commute`, `gens_commute`, `boundary_card` (`CausalLocal.lean`), `freeFlow`, `freeFlow_waves`, `freeFlow_dom`, `hasDerivAt_freeFlow`,
`hasDerivAt_inner_weak` (`Root/LatticeFlow.lean`), `Sys.exists_flow` (`Root/Propagator.lean`), `ham_dom` (`Root/LatticeDomain.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace ComplexConjugate BoundedContinuousFunction

/-! ## 1. The cut coupling -/

section cut

variable {N : ℕ}

/-- The distance of the values at `j` and at the next point, cut at `κ`. -/
def cutGap (κ : ℝ) (j : Fin N) : (Fin N → ℍ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => ((min (gap j z) |κ| : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp ((continuous_gap j).min continuous_const)) |κ| fun z => by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_min (gap_nonneg j z) (abs_nonneg κ))]
      exact min_le_right _ _

theorem cutGap_apply (κ : ℝ) (j : Fin N) (z : Fin N → ℍ) : cutGap κ j z = ((min (gap j z) |κ| : ℝ) : ℂ) := rfl

theorem norm_cutGap_le (κ : ℝ) (j : Fin N) : ‖cutGap κ j‖ ≤ |κ| := BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (abs_nonneg κ) _

/-- **The coupling of one bond**: multiplication by `min(d(z_j, z_{j+1}), κ)²`. -/
def bondOp (κ : ℝ) (j : Fin N) : HN N →L[ℂ] HN N := mulOp (cutGap κ j * cutGap κ j)

theorem bondOp_eq (κ : ℝ) (j : Fin N) : bondOp κ j = mulOp (cutGap κ j) * mulOp (cutGap κ j) := mulOp_mul _ _

theorem norm_bondOp_le (κ : ℝ) (j : Fin N) : ‖bondOp κ j‖ ≤ κ ^ 2 := by
  refine (norm_mulOp_le _).trans ((norm_mul_le _ _).trans ?_)
  rw [← sq_abs κ, pow_two]
  exact mul_le_mul (norm_cutGap_le κ j) (norm_cutGap_le κ j) (norm_nonneg _) (abs_nonneg κ)

theorem conj_cutGap (κ : ℝ) (j : Fin N) (z : Fin N → ℍ) : conj (cutGap κ j z) = cutGap κ j z := by rw [cutGap_apply, Complex.conj_ofReal]

theorem bondOp_symm (κ : ℝ) (j : Fin N) (F G : HN N) : ⟪bondOp κ j F, G⟫_ℂ = ⟪F, bondOp κ j G⟫_ℂ :=
  mulOp_symm (fun z => by rw [BoundedContinuousFunction.mul_apply, map_mul, conj_cutGap]) F G

/-- A bond is a function of its two points. -/
theorem dependsOn_bond (κ : ℝ) {j : Fin N} {S : Set (Fin N)} (h1 : j ∈ S) (h2 : finRotate N j ∈ S) : DependsOn (cutGap κ j * cutGap κ j) S := fun x y h => by
  rw [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.mul_apply, cutGap_apply, cutGap_apply, gap, gap, h j h1, h _ h2]

/-- The coupling of a set of bonds. -/
def cutSum (κ : ℝ) (β : Finset (Fin N)) : HN N →L[ℂ] HN N := ∑ j ∈ β, bondOp κ j

variable (N) in
/-- **The cut coupling** `∑_j min(d(z_j, z_{j+1}), κ)²`. -/
def cutOp (κ : ℝ) : HN N →L[ℂ] HN N := cutSum κ Finset.univ

/-- It is multiplication by `∑_j min(d(z_j, z_{j+1}), κ)²`; for `κ` above all the distances that is the coupling of the tree's lattice. -/
theorem cutOp_ae (κ : ℝ) (F : HN N) : (cutOp N κ F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ((∑ j, min (gap j z) |κ| ^ 2 : ℝ) : ℂ) * F z := by
  have h1 : ∀ᵐ z ∂muN N, ∀ j : Fin N, (bondOp κ j F : (Fin N → ℍ) → ℂ) z = ((min (gap j z) |κ| ^ 2 : ℝ) : ℂ) * F z := ae_all_iff.2 fun j => by
    filter_upwards [mulOp_ae (cutGap κ j * cutGap κ j) F] with z h
    rw [show (bondOp κ j F : (Fin N → ℍ) → ℂ) z = _ from h, BoundedContinuousFunction.mul_apply, cutGap_apply]
    push_cast
    ring
  have h2 : cutOp N κ F = ∑ j, bondOp κ j F := by rw [cutOp, cutSum, sum_apply]
  rw [h2]
  filter_upwards [h1, Lp.coeFn_finsetSum Finset.univ fun j : Fin N => bondOp κ j F] with z a b
  rw [b, Finset.sum_apply, Finset.sum_congr rfl fun j _ => a j, ← Finset.sum_mul]
  push_cast
  rfl

theorem cutOp_zero : cutOp N 0 = 0 := by
  have h : ∀ j : Fin N, bondOp (0 : ℝ) j = 0 := fun j => norm_le_zero_iff.1 (by simpa using norm_bondOp_le 0 j)
  simp [cutOp, cutSum, h]

end cut

/-! ## 2. The evolution -/

variable (T : WaveSystem ℕ) (n : ℕ)

/-- **A unitary evolution of `n + 1` points with a bounded coupling `W`**: `i d/dt ⟪f, V t σ x⟫ = ⟪r(t) (ham_0 + e(t) W − l(t)) f, V t σ x⟫` for every state `x` and
every `f` in the domain of the uncoupled Hamiltonian, the domain of the Hamiltonian at every time. -/
structure IsCutFlow (W : HN (n + 1) →L[ℂ] HN (n + 1)) (r e l : ℝ → ℝ) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) : Prop where
  refl : ∀ τ, V τ τ = 1
  comp : ∀ ρ σ τ, V τ σ * V σ ρ = V τ ρ
  continuous : ∀ σ x, Continuous fun τ => V τ σ x
  schrodinger : ∀ (σ : ℝ) (x : HN (n + 1)) (f : (ham T (n + 1) le_rfl).domain) (τ : ℝ),
    HasDerivAt (fun t => ⟪(f : HN (n + 1)), V t σ x⟫_ℂ) (-Complex.I * ((r τ : ℝ) *
      (⟪ham T (n + 1) le_rfl f + (e τ : ℂ) • W f, V τ σ x⟫_ℂ - (l τ : ℝ) * ⟪(f : HN (n + 1)), V τ σ x⟫_ℂ))) τ

/-- **It exists**, for the cut coupling of any set of bonds. -/
theorem exists_cutFlow (κ : ℝ) (β : Finset (Fin (n + 1))) {r e e' l : ℝ → ℝ} (hd : ∀ t, HasDerivAt e (e' t) t) (hc : Continuous e') (h0 : ∀ t, 0 ≤ e t)
    (hr : Continuous r) (hl : Continuous l) : ∃ V, IsCutFlow T n (cutSum κ β) r e l V := by
  let C : Fin (n + 1) → (QN (n + 1) →L[ℂ] HN (n + 1)) := fun j => mulOp (cutGap κ j) ∘L (formE T (n + 1)).emb
  let Y : Sys (QN (n + 1)) (HN (n + 1)) :=
    { j := formE T (n + 1), S := spec0 T (n + 1), B := ∑ j ∈ β, ContinuousLinearMap.adjoint (C j) ∘L C j
      posB := ContinuousLinearMap.isPositive_sum _ fun j _ => ContinuousLinearMap.isPositive_adjoint_comp_self (C j)
      ε := e, ε' := e', r := r, l := l, dε := hd, cε' := hc, nε := h0, cr := hr, cl := hl }
  obtain ⟨V, h1, h2, h3, h4⟩ := Y.exists_flow
  refine ⟨V, h1, h2, h3, fun σ x f τ => ?_⟩
  obtain ⟨φ, -, e1, e2, -, -, -⟩ := ham_dom T (n + 1) f
  have e3 : ∀ v, ⟪v, Y.B φ⟫_ℂ = ⟪Y.j.emb v, cutSum κ β f⟫_ℂ := fun v => by
    show ⟪v, (∑ j ∈ β, ContinuousLinearMap.adjoint (C j) ∘L C j) φ⟫_ℂ = ⟪embN (n + 1) v, (∑ j ∈ β, bondOp κ j) f⟫_ℂ
    rw [sum_apply, sum_apply, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, bondOp_eq, ← e1]
    exact mulOp_symm (conj_cutGap κ j) _ _
  have h5 := h4 φ (ham T (n + 1) le_rfl f + f) (cutSum κ β f) e2 e3 σ x τ
  have e5 : Y.j.emb φ = (f : HN (n + 1)) := e1
  rw [e5] at h5
  refine h5.congr_deriv ?_
  have e6 : Y.gv (f : HN (n + 1)) (ham T (n + 1) le_rfl f + f) (cutSum κ β f) τ =
      ham T (n + 1) le_rfl f + (e τ : ℂ) • cutSum κ β f - ((l τ : ℝ) : ℂ) • (f : HN (n + 1)) := by
    show ham T (n + 1) le_rfl f + f + (e τ : ℂ) • cutSum κ β f - ((1 + l τ : ℝ) : ℂ) • (f : HN (n + 1)) = _
    push_cast
    rw [add_smul, one_smul]
    abel
  rw [e6, inner_sub_left, inner_smul_left, Complex.conj_ofReal]
  show -Complex.I * ((r τ : ℝ) : ℂ) * _ = _
  ring

/-- **Independent billiards are the case with no coupling.** -/
theorem freeFlow_isCutFlow (ρ : ℝ) (e : ℝ → ℝ) :
    IsCutFlow T n (cutOp (n + 1) 0) (fun _ => ρ) e (fun _ => lamN T (n + 1) 0 0) fun τ σ => freeFlow T n ρ (τ - σ) where
  refl τ := by rw [sub_self, freeFlow, Evolution.flow_zero]
  comp a σ τ := by rw [freeFlow, freeFlow, freeFlow, ← Evolution.flow_add, sub_add_sub_cancel]
  continuous σ x := (Evolution.continuous_flow _ _ x).comp (continuous_id.sub continuous_const)
  schrodinger σ x f τ := by
    -- the free evolution of the other factor
    have key : ∀ t, ⟪(f : HN (n + 1)), freeFlow T n ρ (t - σ) x⟫_ℂ = ⟪freeFlow T n ρ (σ - t) f, x⟫_ℂ := fun t => by
      have h1 : freeFlow T n ρ (t - σ) (freeFlow T n ρ (σ - t) f) = f := by
        have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S (f : HN (n + 1)))
          (Evolution.flow_add (eigB T (n + 1) le_rfl) (fun j => ρ * (lamN T (n + 1) j 0 - lamN T (n + 1) 0 0)) (t - σ) (σ - t))
        rw [show t - σ + (σ - t) = 0 by ring, Evolution.flow_zero] at this
        exact this.symm
      conv_lhs => rw [← h1]
      exact (freeFlow T n ρ (t - σ)).inner_map_map _ _
    have h2 := (hasDerivAt_freeFlow T n ρ (σ - τ) f).scomp τ ((hasDerivAt_id τ).const_sub σ)
    have h3 := h2.inner ℂ (hasDerivAt_const τ x)
    have h4 := h3.congr_of_eventuallyEq (f₁ := fun t => ⟪(f : HN (n + 1)), freeFlow T n ρ (t - σ) x⟫_ℂ) (Eventually.of_forall fun t => key t)
    refine h4.congr_deriv ?_
    obtain ⟨hd, e0⟩ := freeFlow_dom T n ρ (σ - τ) f
    have k1 : ⟪ham T (n + 1) le_rfl f, freeFlow T n ρ (τ - σ) x⟫_ℂ = ⟪freeFlow T n ρ (σ - τ) (ham T (n + 1) le_rfl f), x⟫_ℂ := by
      have h1 : freeFlow T n ρ (τ - σ) (freeFlow T n ρ (σ - τ) (ham T (n + 1) le_rfl f)) = ham T (n + 1) le_rfl f := by
        have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S (ham T (n + 1) le_rfl f))
          (Evolution.flow_add (eigB T (n + 1) le_rfl) (fun j => ρ * (lamN T (n + 1) j 0 - lamN T (n + 1) 0 0)) (τ - σ) (σ - τ))
        rw [show τ - σ + (σ - τ) = 0 by ring, Evolution.flow_zero] at this
        exact this.symm
      conv_lhs => rw [← h1]
      exact (freeFlow T n ρ (τ - σ)).inner_map_map _ _
    simp only [cutOp_zero, zero_apply, smul_zero, add_zero, inner_zero_right, zero_add]
    rw [key, k1, neg_one_smul, inner_neg_left, inner_smul_left, inner_sub_left, inner_smul_left, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofReal]
    ring

/-! ## 3. Independent points as a tensor product -/

/-- The evolution of one point. -/
def onePt (s : ℝ) : H ≃ₗᵢ[ℂ] H := Evolution.flow T.b T.ev s

theorem onePt_inv (s : ℝ) : (onePt T s)⁻¹ = onePt T (-s) := by
  rw [inv_eq_iff_mul_eq_one, onePt, onePt, ← Evolution.flow_add, add_neg_cancel, Evolution.flow_zero]

/-- The evolution of independent points for the time `s`, as a bounded operator. -/
def freeC (s : ℝ) : HN (n + 1) →L[ℂ] HN (n + 1) := (freeFlow T n 1 s).toContinuousLinearEquiv.toContinuousLinearMap

theorem freeC_apply (s : ℝ) (x : HN (n + 1)) : freeC T n s x = freeFlow T n 1 s x := rfl

theorem freeC_eq (s : ℝ) : freeC T n s = Complex.exp (Complex.I * ((s * lamN T (n + 1) 0 0 : ℝ) : ℂ)) • tU fun _ => onePt T s := by
  have hd : Dense (Submodule.span ℂ (range (T.waveBasis (n + 1))) : Set (HN (n + 1))) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top]; exact (T.waveBasis (n + 1)).dense_span
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ ⟨J, rfl⟩
  rw [freeC_apply, freeFlow_waves, smul_apply, tU_apply, WaveSystem.waveBasis, prodBasis_apply, tensorU_prodVec, ← T.evN_eq]
  have h1 : (fun i => onePt T s (T.b (J i))) = fun i => Evolution.phase T.ev s (J i) • T.b (J i) := funext fun i => Evolution.flow_basis T.b T.ev s (J i)
  have h2 : ∀ c : Fin (n + 1) → ℂ, prodVec (fun i => c i • T.b (J i)) = (∏ i, c i) • prodVec fun i => T.b (J i) := fun c => by
    refine Lp.ext ?_
    filter_upwards [prodVec_ae_of (fun i => c i • T.b (J i)) fun i => Lp.coeFn_smul _ _, prodVec_ae fun i => T.b (J i),
      Lp.coeFn_smul (∏ i, c i) (prodVec fun i => T.b (J i))] with z a b d
    rw [a, d, Pi.smul_apply, b, smul_eq_mul, ← Finset.prod_mul_distrib]
    rfl
  rw [h1, h2, smul_smul]
  congr 1
  simp only [Evolution.phase]
  rw [← Complex.exp_sum, ← Complex.exp_add, WaveSystem.evN]
  congr 1
  push_cast
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

/-- **The evolution of independent points acts on operators as a tensor product.** -/
theorem freeFlow_conj (s : ℝ) (M : HN (n + 1) →L[ℂ] HN (n + 1)) :
    freeC T n (-s) * M * freeC T n s = (tU fun _ => (onePt T s)⁻¹) * M * tU fun _ => onePt T s := by
  rw [freeC_eq, freeC_eq, onePt_inv, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.exp_add]
  have : Complex.I * ((-s * lamN T (n + 1) 0 0 : ℝ) : ℂ) + Complex.I * ((s * lamN T (n + 1) 0 0 : ℝ) : ℂ) = 0 := by push_cast; ring
  rw [this, Complex.exp_zero, one_smul]

theorem freeC_add (s t : ℝ) (x : HN (n + 1)) : freeC T n s (freeC T n t x) = freeC T n (s + t) x := by
  rw [freeC_apply, freeC_apply, freeC_apply]
  exact (congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S x) (Evolution.flow_add (eigB T (n + 1) le_rfl) _ s t)).symm

theorem freeC_zero (x : HN (n + 1)) : freeC T n 0 x = x := by rw [freeC_apply, freeFlow, Evolution.flow_zero]; rfl

theorem freeC_neg (s : ℝ) (x : HN (n + 1)) : freeC T n s (freeC T n (-s) x) = x := by rw [freeC_add, add_neg_cancel, freeC_zero]

theorem freeC_neg' (s : ℝ) (x : HN (n + 1)) : freeC T n (-s) (freeC T n s x) = x := by rw [freeC_add, neg_add_cancel, freeC_zero]

theorem norm_freeC (s : ℝ) (x : HN (n + 1)) : ‖freeC T n s x‖ = ‖x‖ := (freeFlow T n 1 s).norm_map x

theorem freeC_adj (s : ℝ) (x y : HN (n + 1)) : ⟪freeC T n s x, y⟫_ℂ = ⟪x, freeC T n (-s) y⟫_ℂ := by
  conv_lhs => rw [← freeC_neg T n s y]
  exact (freeFlow T n 1 s).inner_map_map _ _

theorem continuous_freeC (x : HN (n + 1)) : Continuous fun s => freeC T n s x := Evolution.continuous_flow _ _ x

/-! ## 4. The interaction picture -/

/-- A weakly differentiable curve with continuous velocity is differentiable. -/
theorem hasDerivAt_of_weak {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {D : Set E} (hD : Dense D) {u g : ℝ → E}
    (hg : Continuous g) (h : ∀ f ∈ D, ∀ t, HasDerivAt (fun t => ⟪f, u t⟫_ℂ) ⟪f, g t⟫_ℂ t) (t : ℝ) : HasDerivAt u (g t) t := by
  have h1 : ∀ s, HasDerivAt (fun t => ∫ r in (0 : ℝ)..t, g r) (g s) s := fun s => (hg.integral_hasStrictDerivAt 0 s).hasDerivAt
  have h2 : ∀ s, u s - ∫ r in (0 : ℝ)..s, g r = u 0 := fun s => by
    have h3 : ∀ f ∈ D, ⟪f, u s - ∫ r in (0 : ℝ)..s, g r⟫_ℂ = ⟪f, u 0⟫_ℂ := fun f hf => by
      have h4 : ∀ t, HasDerivAt (fun t => ⟪f, u t - ∫ r in (0 : ℝ)..t, g r⟫_ℂ) 0 t := fun t => by
        have := (h f hf t).sub ((hasDerivAt_const t f).inner ℂ (h1 t))
        exact (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun s => inner_sub_right _ _ _)
      have := is_const_of_deriv_eq_zero (fun t => (h4 t).differentiableAt) (fun t => (h4 t).deriv) s 0
      simpa using this
    have h5 := congrFun (Continuous.ext_on hD (f := fun f => ⟪f, u s - ∫ r in (0 : ℝ)..s, g r⟫_ℂ) (g := fun f => ⟪f, u 0⟫_ℂ) (by fun_prop) (by fun_prop)
      fun f hf => h3 f hf)
    exact ext_inner_left ℂ h5
  have h6 := (h1 t).const_add (u 0)
  refine h6.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  show u s = u 0 + ∫ r in (0 : ℝ)..s, g r
  rw [← h2 s, sub_add_cancel]

/-- A strongly continuous family of isometries on a continuous curve. -/
theorem continuous_isom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {F : ℝ → E →L[ℂ] E} (hF : ∀ x, Continuous fun t => F t x)
    (hn : ∀ t x, ‖F t x‖ = ‖x‖) {y : ℝ → E} (hy : Continuous y) : Continuous fun t => F t (y t) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  have h1 : Tendsto (fun t => F t (y t - y s)) (𝓝 s) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [hn]
    have := ((hy.tendsto s).sub_const (y s)).norm
    simpa using this
  have h2 := h1.add ((hF (y s)).tendsto s)
  rw [zero_add] at h2
  exact h2.congr fun t => by rw [← map_add, sub_add_cancel]

section picture

variable (κ : ℝ) (r e l : ℝ → ℝ)

/-- The proper time of the independent points. -/
def clock (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, r s

/-- A bond in the interaction picture. -/
def bondI (j : Fin (n + 1)) (t : ℝ) : HN (n + 1) →L[ℂ] HN (n + 1) :=
  ((r t * e t : ℝ) : ℂ) • (freeC T n (-clock r t) * bondOp κ j * freeC T n (clock r t))

/-- The number that is left of the shift. -/
def shiftI (t : ℝ) : ℝ := r t * (lamN T (n + 1) 0 0 - l t)

/-- The propagator in the interaction picture. -/
def inter (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (t s : ℝ) : HN (n + 1) →L[ℂ] HN (n + 1) :=
  freeC T n (-clock r t) * (V t s).toContinuousLinearEquiv.toContinuousLinearMap * freeC T n (clock r s)

theorem inter_apply (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (t s : ℝ) (x : HN (n + 1)) :
    inter T n r V t s x = freeC T n (-clock r t) (V t s (freeC T n (clock r s) x)) := rfl

theorem bondI_symm (j : Fin (n + 1)) (t : ℝ) (x y : HN (n + 1)) : ⟪bondI T n κ r e j t x, y⟫_ℂ = ⟪x, bondI T n κ r e j t y⟫_ℂ := by
  show ⟪((r t * e t : ℝ) : ℂ) • freeC T n (-clock r t) (bondOp κ j (freeC T n (clock r t) x)), y⟫_ℂ =
    ⟪x, ((r t * e t : ℝ) : ℂ) • freeC T n (-clock r t) (bondOp κ j (freeC T n (clock r t) y))⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, freeC_adj, neg_neg, bondOp_symm, freeC_adj]

theorem norm_freeC_le (s : ℝ) : ‖freeC T n s‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [norm_freeC, one_mul]

theorem norm_bondI_le (j : Fin (n + 1)) (t : ℝ) : ‖bondI T n κ r e j t‖ ≤ |r t * e t| * κ ^ 2 := by
  rw [bondI, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc _ ≤ ‖freeC T n (-clock r t)‖ * ‖bondOp κ j‖ * ‖freeC T n (clock r t)‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
    _ ≤ 1 * κ ^ 2 * 1 := by
      gcongr
      · exact norm_freeC_le T n _
      · exact norm_bondOp_le κ j
      · exact norm_freeC_le T n _
    _ = _ := by ring

variable {r e l κ}

/-- **The propagator in the interaction picture solves an equation with bounded coefficients**, in the strong sense. -/
theorem evo_of_cutFlow (hr : Continuous r) (he : Continuous e) (hl : Continuous l) {β : Finset (Fin (n + 1))}
    {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsCutFlow T n (cutSum κ β) r e l V) :
    Evo (gen (bondI T n κ r e) (shiftI T n r l) β) (inter T n r V) := by
  have hR : ∀ t, HasDerivAt (clock r) (r t) t := fun t => (hr.integral_hasStrictDerivAt 0 t).hasDerivAt
  have cR : Continuous (clock r) := continuous_iff_continuousAt.2 fun t => (hR t).continuousAt
  have hV2 : ∀ t s ρ x, V t s (V s ρ x) = V t ρ x := fun t s ρ x => congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S x) (hV.comp ρ s t)
  have hV1 : ∀ t x, V t t x = x := fun t x => by rw [hV.refl]; rfl
  refine ⟨fun t => ?_, fun t ρ s x => ?_, fun t s x y => ?_, fun s x t => ?_⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    rw [inter_apply, hV1, freeC_neg']; rfl
  · rw [inter_apply, inter_apply, inter_apply, freeC_neg, hV2]
  · rw [inter_apply, inter_apply, freeC_adj, neg_neg, ← freeC_adj T n (clock r s), ← (V s t).inner_map_map, hV2, hV1]
  · set y := freeC T n (clock r s) x with hy
    set v : ℝ → HN (n + 1) := fun t => V t s y with hv
    have cv : Continuous v := hV.continuous s y
    set g : ℝ → HN (n + 1) := fun t => -Complex.I • gen (bondI T n κ r e) (shiftI T n r l) β t (inter T n r V t s x) with hg
    -- the velocity in terms of `v`
    have hFu : ∀ t, freeC T n (clock r t) (inter T n r V t s x) = v t := fun t => by rw [inter_apply, freeC_neg]
    have eg : ∀ t, g t = -Complex.I • (((r t * e t : ℝ) : ℂ) • freeC T n (-clock r t) (cutSum κ β (v t)) + (shiftI T n r l t : ℂ) • freeC T n (-clock r t) (v t)) := fun t => by
      rw [hg]
      beta_reduce
      congr 1
      rw [gen, add_apply, sum_apply, smul_apply, one_apply_eq_self, cutSum, sum_apply, map_sum, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      show ((r t * e t : ℝ) : ℂ) • freeC T n (-clock r t) (bondOp κ j (freeC T n (clock r t) (inter T n r V t s x))) = _
      rw [hFu]
    have c1 : ∀ z : ℝ → HN (n + 1), Continuous z → Continuous fun t => freeC T n (-clock r t) (z t) := fun z hz =>
      continuous_isom (F := fun t => freeC T n (-clock r t)) (fun x => (continuous_freeC T n x).comp cR.neg) (fun t x => norm_freeC T n _ x) hz
    have cg : Continuous g := by
      rw [funext eg]
      have a := c1 _ ((cutSum κ β).continuous.comp cv)
      have b := c1 _ cv
      have c2 : Continuous (shiftI T n r l) := hr.mul (continuous_const.sub hl)
      exact (((Complex.continuous_ofReal.comp (hr.mul he)).smul a).add ((Complex.continuous_ofReal.comp c2).smul b)).const_smul (-Complex.I)
    refine hasDerivAt_of_weak (D := ((ham T (n + 1) le_rfl).domain : Set (HN (n + 1)))) (g := g) (dense_range_res (formE T (n + 1)) (one_le_formM (n + 1) le_rfl)) cg (fun f hf t => ?_) t
    -- the product rule against a vector of the domain
    obtain ⟨hd, e0⟩ := freeFlow_dom T n 1 (clock r t) ⟨f, hf⟩
    have a := (hasDerivAt_freeFlow T n 1 (clock r t) ⟨f, hf⟩).scomp t (hR t)
    have b := hV.schrodinger s y ⟨_, hd⟩ t
    have c := hasDerivAt_inner_weak a cv.continuousAt b
    have k : ∀ t, ⟪f, inter T n r V t s x⟫_ℂ = ⟪freeFlow T n 1 (clock r t) f, v t⟫_ℂ := fun t => by
      rw [inter_apply]
      have := freeC_adj T n (clock r t) f (V t s y)
      exact this.symm
    refine (c.congr_of_eventuallyEq (Eventually.of_forall k)).congr_deriv ?_
    have k2 : ∀ z, ⟪f, freeC T n (-clock r t) z⟫_ℂ = ⟪freeFlow T n 1 (clock r t) f, z⟫_ℂ := fun z => (freeC_adj T n (clock r t) f z).symm
    have k3 : ⟪cutSum κ β (freeFlow T n 1 (clock r t) f), v t⟫_ℂ = ⟪freeFlow T n 1 (clock r t) f, cutSum κ β (v t)⟫_ℂ := by
      simp only [cutSum, sum_apply, sum_inner, inner_sum, bondOp_symm]
    rw [eg, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, k2, k2, e0]
    show ⟪r t • ((-Complex.I * ((1 : ℝ) : ℂ)) • (freeFlow T n 1 (clock r t) (ham T (n + 1) le_rfl ⟨f, hf⟩) -
        ((lamN T (n + 1) 0 0 : ℝ) : ℂ) • freeFlow T n 1 (clock r t) f)), v t⟫_ℂ + -Complex.I * ((r t : ℝ) *
        (⟪freeFlow T n 1 (clock r t) (ham T (n + 1) le_rfl ⟨f, hf⟩) + (e t : ℂ) • cutSum κ β (freeFlow T n 1 (clock r t) f), v t⟫_ℂ -
          (l t : ℝ) * ⟪freeFlow T n 1 (clock r t) f, v t⟫_ℂ)) = _
    rw [inner_smul_left_eq_smul, Complex.real_smul, inner_smul_left, inner_sub_left, inner_smul_left, inner_add_left, inner_smul_left, k3, map_mul, map_neg,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, shiftI]
    push_cast
    ring

/-! ## 5. The bound -/

/-- The operator of a unitary. -/
abbrev opV (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (t s : ℝ) : HN (n + 1) →L[ℂ] HN (n + 1) := (V t s).toContinuousLinearEquiv.toContinuousLinearMap

/-- **The speed bound of a cut lattice, for one point.** `V` is any evolution with the cut coupling, `a` a real function of the point number `i`, `b` one of the points of `S'`, none of which is
within `p − 1` steps of `i`. -/
theorem cut_speed_site (hr : Continuous r) (hr0 : ∀ t, 0 ≤ r t) {e' : ℝ → ℝ} (hd : ∀ t, HasDerivAt e (e' t) t) (hc : Continuous e') (h0 : ∀ t, 0 ≤ e t)
    (hl : Continuous l) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsCutFlow T n (cutOp (n + 1) κ) r e l V)
    {Λ : ℝ → ℝ} (hΛ : ∀ t, HasDerivAt Λ (4 * κ ^ 2 * (r t * e t)) t) {i : Fin (n + 1)} {a b : C(Fin (n + 1) → ℍ, ℝ)} {S' : Set (Fin (n + 1))} {p : ℕ}
    (ha : DependsOn a {i}) (hb : DependsOn b S') (hS : ∀ k < p, Disjoint (ball i k) S') {σ τ : ℝ} (h : σ ≤ τ) :
    ‖(opV n V σ τ * phaseOp a * opV n V τ σ) * phaseOp b - phaseOp b * (opV n V σ τ * phaseOp a * opV n V τ σ)‖ ≤ 2 * ((Λ τ - Λ σ) ^ p / p.factorial) := by
  classical
  have he : Continuous e := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  -- the propagators of the sets of bonds
  have hex : ∀ β : Finset (Fin (n + 1)), ∃ U, Evo (gen (bondI T n κ r e) (shiftI T n r l) β) U ∧ (β = Finset.univ → U = inter T n r V) := fun β => by
    by_cases hβ : β = Finset.univ
    · subst hβ
      exact ⟨_, evo_of_cutFlow T n hr he hl hV, fun _ => rfl⟩
    · obtain ⟨V', hV'⟩ := exists_cutFlow T n κ β hd hc h0 hr hl
      exact ⟨_, evo_of_cutFlow T n hr he hl hV', fun h => absurd h hβ⟩
  choose U hU hU1 using hex
  -- the operators in the interaction picture
  have cj : ∀ {S : Set (Fin (n + 1))} {w : (Fin (n + 1) → ℍ) →ᵇ ℂ} (_ : DependsOn w S) (t : ℝ) {A : HN (n + 1) →L[ℂ] HN (n + 1)}
      (_ : ∀ G ∈ gens S, Commute G A), Commute (freeC T n (-t) * mulOp w * freeC T n t) A := fun hw t A hA => by
    rw [freeFlow_conj]; exact conj_commute hw _ hA
  have cb : ∀ {S : Set (Fin (n + 1))} {j : Fin (n + 1)} (_ : j ∈ S) (_ : finRotate (n + 1) j ∈ S) (t : ℝ) {A : HN (n + 1) →L[ℂ] HN (n + 1)}
      (_ : ∀ G ∈ gens S, Commute G A), Commute (bondI T n κ r e j t) A := fun h1 h2 t A hA =>
    (cj (dependsOn_bond κ h1 h2) (clock r t) hA).smul_left _
  have dc : ∀ k, Disjoint (ball i k) (ball i k)ᶜ := fun k => disjoint_compl_right
  have key := lieb_robinson (b := bondI T n κ r e) (c := shiftI T n r l) (bondI_symm T n κ r e) hU (𝒢 := fun k => gens (ball i k)ᶜ)
    (inside i) (crossing i) (fun k => Finset.disjoint_left.2 fun j h1 h2 => (mem_crossing.1 h2).2 (mem_inside.1 h1))
    (fun k => gens_mono (compl_subset_compl.2 (ball_mono i k)))
    (fun k j hj t G hG => (cb (mem_inside.1 hj).1 (mem_inside.1 hj).2 t fun G' hG' => gens_commute (dc k) hG' hG).symm)
    (fun k j hj t G hG => by
      have h1 := ball_next (mem_crossing.1 hj).1
      exact (cb h1.1 h1.2 t fun G' hG' => gens_commute (dc (k + 1)) hG' hG).symm)
    (fun k j h1 h2 t A hA => by
      have h3 : ¬(j ∈ ball i k ∨ finRotate (n + 1) j ∈ ball i k) := fun h => h2 (mem_crossing.2 ⟨h, fun h' => h1 (mem_inside.2 h')⟩)
      push Not at h3
      exact cb (S := (ball i k)ᶜ) h3.1 h3.2 t hA)
    hΛ (fun k t => by
      have h1 : 0 ≤ r t * e t := mul_nonneg (hr0 t) (h0 t)
      refine (Finset.sum_le_card_nsmul _ _ (2 * (r t * e t * κ ^ 2)) fun j _ => ?_).trans ?_
      · have := norm_bondI_le T n κ r e j t
        rw [abs_of_nonneg h1] at this
        linarith
      · rw [nsmul_eq_mul]
        have h2 : ((crossing i k).card : ℝ) ≤ 2 := by exact_mod_cast boundary_card i k
        have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 * (r t * e t * κ ^ 2) by positivity)
        linarith)
    (B := freeC T n (-clock r σ) * phaseOp b * freeC T n (clock r σ)) (σ := σ) p 0
    (fun k hk A hA => by
      rw [zero_add] at hA
      rw [phaseOp_eq_mulOp]
      refine (cj (dependsOn_phaseFn hb) (clock r σ) fun G hG => hA G (gens_mono ?_ hG)).symm
      exact fun x hx hx' => Set.disjoint_left.1 (hS k hk) hx' hx)
    (freeC T n (-clock r τ) * phaseOp a * freeC T n (clock r τ))
    (fun G hG => by
      rw [phaseOp_eq_mulOp]
      refine (cj (S := ball i 0) (dependsOn_phaseFn fun x y hxy => ha fun j hj => hxy j ?_) (clock r τ) fun G' hG' => gens_commute (dc 0) hG' hG).symm
      rw [mem_singleton_iff.1 hj]
      exact mem_ball_zero i) τ h
  rw [hU1 _ rfl] at key
  have f1 : ∀ s, freeC T n s * freeC T n (-s) = 1 := fun s => ContinuousLinearMap.ext fun x => freeC_neg T n s x
  have np : ∀ s : C(Fin (n + 1) → ℍ, ℝ), ‖phaseOp s‖ ≤ 1 := fun s => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact norm_phaseOp_le s x
  have nc : ∀ s (M : HN (n + 1) →L[ℂ] HN (n + 1)) t, ‖freeC T n s * M * freeC T n t‖ ≤ ‖M‖ := fun s M t => by
    calc _ ≤ ‖freeC T n s‖ * ‖M‖ * ‖freeC T n t‖ := (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
      _ ≤ 1 * ‖M‖ * 1 := by gcongr <;> exact norm_freeC_le T n _
      _ = _ := by ring
  set X := opV n V σ τ * phaseOp a * opV n V τ σ with hX
  have e1 : inter T n r V σ τ * (freeC T n (-clock r τ) * phaseOp a * freeC T n (clock r τ)) * inter T n r V τ σ =
      freeC T n (-clock r σ) * X * freeC T n (clock r σ) := by
    show (freeC T n (-clock r σ) * opV n V σ τ * freeC T n (clock r τ)) * (freeC T n (-clock r τ) * phaseOp a * freeC T n (clock r τ)) *
      (freeC T n (-clock r τ) * opV n V τ σ * freeC T n (clock r σ)) = _
    calc _ = freeC T n (-clock r σ) * opV n V σ τ * (freeC T n (clock r τ) * freeC T n (-clock r τ)) * phaseOp a *
          (freeC T n (clock r τ) * freeC T n (-clock r τ)) * opV n V τ σ * freeC T n (clock r σ) := by simp only [mul_assoc]
      _ = _ := by rw [f1, mul_one, mul_one, hX]; simp only [mul_assoc]
  have e2 : ∀ M M' : HN (n + 1) →L[ℂ] HN (n + 1), (freeC T n (-clock r σ) * M * freeC T n (clock r σ)) * (freeC T n (-clock r σ) * M' * freeC T n (clock r σ)) =
      freeC T n (-clock r σ) * (M * M') * freeC T n (clock r σ) := fun M M' => by
    calc _ = freeC T n (-clock r σ) * M * (freeC T n (clock r σ) * freeC T n (-clock r σ)) * M' * freeC T n (clock r σ) := by simp only [mul_assoc]
      _ = _ := by rw [f1, mul_one]; simp only [mul_assoc]
  rw [e1, e2, e2, ← sub_mul, ← mul_sub] at key
  -- back to the Schrödinger picture
  have e3 : X * phaseOp b - phaseOp b * X = freeC T n (clock r σ) * (freeC T n (-clock r σ) * (X * phaseOp b - phaseOp b * X) * freeC T n (clock r σ)) *
      freeC T n (-clock r σ) := by
    calc _ = (freeC T n (clock r σ) * freeC T n (-clock r σ)) * (X * phaseOp b - phaseOp b * X) * (freeC T n (clock r σ) * freeC T n (-clock r σ)) := by
          rw [f1, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  rw [e3]
  refine (nc _ _ _).trans (key.trans ?_)
  have hmono : Λ σ ≤ Λ τ := (monotone_of_deriv_nonneg (fun t => (hΛ t).differentiableAt) fun t => by
    rw [(hΛ t).deriv]; exact mul_nonneg (by positivity) (mul_nonneg (hr0 t) (h0 t))) h
  have hq : 0 ≤ (Λ τ - Λ σ) ^ p / p.factorial := by
    have := sub_nonneg.2 hmono
    positivity
  refine mul_le_mul_of_nonneg_right ?_ hq
  have h1 := (nc (-clock r τ) (phaseOp a) (clock r τ)).trans (np a)
  have h2 := (nc (-clock r σ) (phaseOp b) (clock r σ)).trans (np b)
  calc _ ≤ (2 : ℝ) * 1 * 1 := by gcongr
    _ = 2 := by norm_num

end picture

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.exists_cutFlow
#print axioms RH.GravityLaw.RootIILimit.freeFlow_isCutFlow
#print axioms RH.GravityLaw.RootIILimit.freeFlow_conj
#print axioms RH.GravityLaw.RootIILimit.evo_of_cutFlow
#print axioms RH.GravityLaw.RootIILimit.cut_speed_site
