import Vendor.Whole.Dec30.FiveProved.Fluid
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Fefferman's (A) is false at every viscosity: OpenAI's theorem, and the tree's hypothesis proved from it

Tom, 2026-12-31: "didn't we do this", then "okay great keep going do all of them".

`RH.FiveProved.not_navierStokesA` (December 30) refutes Fefferman's alternative (A) on a named statement, `AlpogeBuckmaster`, whose numerical certificate was not public when the tree last read it. OpenAI's theorem of December 2026 (family 388, `ComparatorChallenges/NavierStokes.lean` at `a2bbc6fd79ca`, standard axioms in their Lean) gives the same with no certificate to wait for, at every viscosity.

* `UnforcedBreakdown`: their statement `not_navier_stokes_existence_and_smoothness_R3`, with its definitions (Formal Conjectures' form of the Clay problem), copied word for word; the periodic and forced cases are left out. A named statement; their proof is not built here.
* `theirs_of_ours`: a solution in the tree's sense is one in theirs. The tree asks for the equations at `t > 0` and they ask for them at `t ≥ 0`: the equation passes to `t = 0` because both sides are continuous up to the boundary (`momentum_closed`).
* **`breakdown_every_viscosity`**: at every `ν > 0` some divergence-free Schwartz datum has no smooth solution of bounded energy.
* **`alpogeBuckmaster_of_openai`**, **`not_navierStokesA_openai`**: so the tree's named hypothesis holds, and (A) is false.

**Triviality check.** The two forms of the Clay problem were written separately: components against vectors, a sum of second partials against Mathlib's Laplacian, a Schwartz map against decay of every derivative. That they agree is what is proved.

**Not here.** Their stable blow-up (an open ball of data), the torus.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FluidBreakdown

open ContDiff Set InnerProductSpace MeasureTheory Filter Topology
open scoped Laplacian

/-! ## 1. OpenAI's statement -/

namespace Millennium

local notation "ℝ^" n:65 => EuclideanSpace ℝ (Fin n)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/--
The divergence $\nabla \cdot v$ of a vector field $v : \mathbb{R}^n \to \mathbb{R}^n$
at a point $x$, computed as the trace of the Jacobian matrix.

In coordinates, $\nabla \cdot v = \sum_i \partial v_i / \partial x_i$.

This is available as the notation `∇⬝ v`. If `v` is not differentiable at `x`, then
`fderiv` is the zero map, so this definition has the corresponding junk value $0$.
-/
def divergence (v : ℝ^n → ℝ^n) (x : ℝ^n) : ℝ := (fderiv ℝ v x).trace ℝ (ℝ^n)

local notation "∇⬝" => divergence

/--
Basic conditions on initial velocity field for the Navier-Stokes equations
in $n$-dimensional space.

The initial velocity must be
- Divergence-free (incompressibility condition: $\nabla \cdot u_0 = 0$)
- Smooth ($C^\infty$)

These conditions apply regardless of spatial dimension.
-/
structure InitialVelocityCondition (u₀ : ℝ^n → ℝ^n) : Prop where
  /-- The initial velocity field is divergence-free (equation 2).
      This is the incompressibility constraint for the fluid. -/
  div_free : ∀ x, ∇⬝ u₀ x = 0
  /-- The initial velocity field is smooth ($C^\infty$ in all variables). -/
  smooth : ContDiff ℝ ∞ u₀

/--
Initial velocity conditions for the Navier-Stokes problem on all of $\mathbb{R}^n$.

In addition to being smooth and divergence-free, the velocity must decay
faster than any polynomial at spatial infinity (condition 4 in Fefferman's paper).

This condition ensures the velocity field has finite energy and reasonable
behavior as $\lVert x \rVert \to \infty$.
-/
structure InitialVelocityConditionDecay (u₀ : ℝ^n → ℝ^n) : Prop extends
    InitialVelocityCondition u₀ where
  /-- All derivatives of u₀ decay faster than any polynomial (condition 4).
  For any derivative order $m$ and any decay rate $K$, there exists a constant $C$
  such that $\lVert \partial^m u_0(x) \rVert \le C/(1+\lVert x \rVert)^K$. -/
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

/--
A solution (v, p) to the Navier-Stokes equations in n-dimensional space
with viscosity $\nu$, initial velocity $u_0$, and external force $f$.

This structure captures the core requirements for a solution.
1. The velocity and pressure satisfy the Navier-Stokes PDE (equation 1)
2. The velocity remains divergence-free for all time (equation 2)
3. The initial condition is satisfied (equation 3)
4. The solution is smooth ($C^\infty$) for all time $t \ge 0$ (equations 6, 11)
-/
structure NavierStokesExistenceAndSmoothness
    (nu : ℝ) (u₀ : ℝ^n → ℝ^n) (f : ℝ^n → ℝ → ℝ^n)
    (v : ℝ^n → ℝ → ℝ^n) (p : ℝ^n → ℝ → ℝ) : Prop where
  /-- The Navier-Stokes equation (equation 1) gives
  $\partial v/\partial t + (v \cdot \nabla)v = \nu\Delta v - \nabla p + f$. -/
  navier_stokes : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      nu • Δ (v · t) x - gradient (p · t) x + f x t
  /-- Incompressibility (equation 2) means $\nabla \cdot v = 0$ for all
  $x$ and $t \ge 0$. -/
  div_free : ∀ x, ∀ t ≥ 0, ∇⬝ (v · t) x = 0
  /-- Initial condition (equation 3): $v(x,0) = u_0(x)$ for all $x$. -/
  initial_condition : ∀ x, v x 0 = u₀ x
  /-- The velocity field is smooth ($C^\infty$) on $\mathbb{R}^n \times [0,\infty)$
  (conditions 6, 11). -/
  velocity_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Set.Ici 0)
  /-- The pressure field is smooth ($C^\infty$) on $\mathbb{R}^n \times [0,\infty)$
  (conditions 6, 11). -/
  pressure_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)

/--
A solution to the Navier-Stokes equations on all of $\mathbb{R}^n$ with appropriate
decay and energy bounds.

Two energy conditions supplement the basic solution properties.
- The velocity is in $L^2$ at each time $t \ge 0$ (finite kinetic energy)
- The total energy remains bounded for all time (condition 7)
-/
structure NavierStokesExistenceAndSmoothnessRn
    (nu : ℝ) (u₀ : ℝ^n → ℝ^n) (f : ℝ^n → ℝ → ℝ^n)
    (v : ℝ^n → ℝ → ℝ^n) (p : ℝ^n → ℝ → ℝ) : Prop
  extends NavierStokesExistenceAndSmoothness nu u₀ f v p where
  /-- The velocity is square-integrable at each time $t \ge 0$ (condition 7). -/
  integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  /-- The kinetic energy $\int \lVert v(x,t) \rVert^2\,dx$ remains uniformly bounded
  for all time (condition 7), where the integral is the Lebesgue integral. -/
  globally_bounded_energy : ∃ E, ∀ t ≥ 0, (∫ x : ℝ^n, ‖v x t‖ ^ 2) < E


/-- OpenAI's `not_navier_stokes_existence_and_smoothness_R3`: negation of (A) for unforced Navier–Stokes solutions on ℝ³. -/
def UnforcedBreakdown : Prop := ∀ (nu : ℝ) (_ : nu > 0),
    ¬ (∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionDecay u₀ →
      ∃ v p, NavierStokesExistenceAndSmoothnessRn nu u₀ (f := 0) v p)

end Millennium

open Millennium RH.ColeyProblems

/-! ## 2. Derivatives up to the boundary -/

/-- The `i`-th component. -/
abbrev pr (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- Space-time from time `0` on. -/
abbrev St : Set (ℝ × E3) := Ici 0 ×ˢ univ

theorem uniq : UniqueDiffOn ℝ St := (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : ℝ × E3 → G} {t : ℝ}

/-- The derivative of `F` along `w`, up to the boundary. -/
def D (F : ℝ × E3 → G) (w : ℝ × E3) (z : ℝ × E3) : G := fderivWithin ℝ F St z w

theorem D_smooth (hF : ContDiffOn ℝ ∞ F St) (w : ℝ × E3) : ContDiffOn ℝ ∞ (D F w) St :=
  (hF.fderivWithin uniq (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem slice (hF : ContDiffOn ℝ ∞ F St) (ht : 0 ≤ t) (x : E3) : HasFDerivAt (fun y => F (t, y)) ((fderivWithin ℝ F St (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E3)) x := by
  have h1 : HasFDerivWithinAt F (fderivWithin ℝ F St (t, x)) St (t, x) := (hF.differentiableOn (by simp) (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
  have h2 := h1.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x).hasFDerivWithinAt (show MapsTo (fun y : E3 => (t, y)) univ St from fun y _ => ⟨ht, mem_univ y⟩)
  exact hasFDerivWithinAt_univ.1 h2

theorem slice_time (hF : ContDiffOn ℝ ∞ F St) (ht : 0 ≤ t) (x : E3) : HasDerivWithinAt (fun s => F (s, x)) (D F (1, 0) (t, x)) (Ici 0) t := by
  have h1 : HasFDerivWithinAt F (fderivWithin ℝ F St (t, x)) St (t, x) := (hF.differentiableOn (by simp) (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt
  have h2 := h1.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasFDerivWithinAt (show MapsTo (fun s : ℝ => (s, x)) (Ici 0) St from fun s hs => ⟨hs, mem_univ x⟩)
  have h3 : HasDerivWithinAt (fun s => F (s, x)) _ (Ici 0) t := h2.hasDerivWithinAt
  exact h3.congr_deriv (by simp [D])

theorem pd_slice (hF : ContDiffOn ℝ ∞ F St) (ht : 0 ≤ t) (i : Fin 3) (x : E3) : pd i (fun y => F (t, y)) x = D F (0, EuclideanSpace.single i 1) (t, x) := by
  rw [pd, (slice hF ht x).fderiv]; simp [D]

theorem lap_slice {f : ℝ × E3 → ℝ} (hF : ContDiffOn ℝ ∞ f St) (ht : 0 ≤ t) (x : E3) :
    lap (fun y => f (t, y)) x = ∑ i, D (D f (0, EuclideanSpace.single i 1)) (0, EuclideanSpace.single i 1) (t, x) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : pd i (fun y => f (t, y)) = fun y => D f (0, EuclideanSpace.single i 1) (t, y) := funext fun y => pd_slice hF ht i y
  rw [e]; exact pd_slice (D_smooth hF _) ht i x

theorem slice_contDiff (hF : ContDiffOn ℝ ∞ F St) (ht : 0 ≤ t) : ContDiff ℝ ∞ (fun y => F (t, y)) :=
  contDiffOn_univ.1 (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun y _ => ⟨ht, mem_univ y⟩)

/-! ## 3. Vectors against components -/

theorem apply_eq_sum (L : E3 →L[ℝ] ℝ) (v : E3) : L v = ∑ j, v j * L (EuclideanSpace.single j 1) := by
  have h : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [h]
  simp [map_sum]

theorem div_eq (v : E3 → E3) (x : E3) (hv : DifferentiableAt ℝ v x) : Millennium.divergence v x = RH.ColeyProblems.divergence v x := by
  unfold Millennium.divergence RH.ColeyProblems.divergence pd
  have h : ∀ i, fderiv ℝ (fun y => v y i) x (EuclideanSpace.single i 1) = fderiv ℝ v x (EuclideanSpace.single i 1) i := fun i => by
    have := ((pr i).hasFDerivAt.comp x hv.hasFDerivAt).fderiv
    exact congrArg (fun L => L (EuclideanSpace.single i 1)) this
  simp only [h]
  refine (LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)).trans (Finset.sum_congr rfl fun i _ => ?_)
  simp [EuclideanSpace.inner_single_left]

theorem lap_eq {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (x : E3) : Δ f x = lap f x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := ((hf.fderiv_right (m := 1) (by norm_cast)).differentiable (by norm_num)) x
  rw [iteratedFDeriv_two_apply]
  unfold pd
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem grad_apply (f : E3 → ℝ) (x : E3) (i : Fin 3) : gradient f x i = pd i f x := by
  have h : inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) = fderiv ℝ f x (EuclideanSpace.single i 1) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [pd, ← h, PiLp.inner_apply]; simp [Pi.single_apply]

/-! ## 4. A solution in the tree's sense is one in theirs -/

variable {ν : ℝ} {u₀ : E3 → E3} {u : ℝ → E3 → E3} {p : ℝ → E3 → ℝ}

theorem comp_smooth (h : IsNavierStokesSolution ν u₀ u p) (i : Fin 3) : ContDiffOn ℝ ∞ (fun z : ℝ × E3 => u z.1 z.2 i) St :=
  (pr i).contDiff.comp_contDiffOn h.1

/-- **The momentum equation holds up to `t = 0`.** -/
theorem momentum_closed (h : IsNavierStokesSolution ν u₀ u p) (x : E3) (i : Fin 3) : ∀ t ∈ Ici (0 : ℝ),
    D (fun z : ℝ × E3 => u z.1 z.2 i) (1, 0) (t, x) + ∑ j, u t x j * D (fun z : ℝ × E3 => u z.1 z.2 i) (0, EuclideanSpace.single j 1) (t, x) =
      ν * ∑ j, D (D (fun z : ℝ × E3 => u z.1 z.2 i) (0, EuclideanSpace.single j 1)) (0, EuclideanSpace.single j 1) (t, x) - D (fun z : ℝ × E3 => p z.1 z.2) (0, EuclideanSpace.single i 1) (t, x) := by
  have hU := comp_smooth h i
  have hc : ∀ {f : ℝ × E3 → ℝ}, ContDiffOn ℝ ∞ f St → ContinuousOn (fun t => f (t, x)) (Ici 0) := fun hf =>
    hf.continuousOn.comp (by fun_prop) fun t ht => ⟨ht, mem_univ x⟩
  have hopen : ∀ t ∈ Ioi (0 : ℝ), _ := fun t (ht : 0 < t) => by
    have h1 := h.2.2.2.1 t ht x i
    rw [((slice_time hU ht.le x).hasDerivAt (Ici_mem_nhds ht)).deriv, lap_slice hU ht.le x, pd_slice h.2.1 ht.le i x] at h1
    simp only [fun j => pd_slice hU ht.le j x] at h1
    exact h1
  refine Set.EqOn.of_subset_closure hopen ?_ ?_ Ioi_subset_Ici_self (by rw [closure_Ioi])
  · exact (hc (D_smooth hU _)).add (continuousOn_finsetSum _ fun j _ => (hc (comp_smooth h j)).mul (hc (D_smooth hU _)))
  · exact (continuousOn_const.mul (continuousOn_finsetSum _ fun j _ => hc (D_smooth (D_smooth hU _) _))).sub (hc (D_smooth h.2.1 _))

theorem theirs_of_ours (h0 : ∀ x, RH.ColeyProblems.divergence u₀ x = 0) (h : IsNavierStokesSolution ν u₀ u p) :
    NavierStokesExistenceAndSmoothnessRn ν u₀ (f := 0) (fun x t => u t x) (fun x t => p t x) := by
  have hswap : ContDiff ℝ ∞ (fun z : E3 × ℝ => (z.2, z.1)) := contDiff_snd.prodMk contDiff_fst
  have hs : MapsTo (fun z : E3 × ℝ => (z.2, z.1)) (univ ×ˢ Ici 0) St := fun z hz => ⟨hz.2, mem_univ _⟩
  have hus : ∀ t, 0 ≤ t → ContDiff ℝ ∞ (u t) := fun t ht => slice_contDiff h.1 ht
  refine ⟨⟨fun x t ht => ?_, fun x t ht => ?_, h.2.2.1, h.1.comp hswap.contDiffOn hs, h.2.1.comp hswap.contDiffOn hs⟩, fun t ht => ?_, h.2.2.2.2.2.2⟩
  · ext i
    have hU := comp_smooth h i
    have e1 : (derivWithin (fun s => u s x) (Ici 0) t) i = D (fun z : ℝ × E3 => u z.1 z.2 i) (1, 0) (t, x) := by
      have hv := slice_time h.1 ht x
      have h1 := ((pr i).hasFDerivAt.comp_hasDerivWithinAt t hv)
      rw [hv.derivWithin (uniqueDiffOn_Ici 0 t ht)]
      exact (uniqueDiffOn_Ici 0 t ht).eq_deriv _ h1 (slice_time hU ht x)
    have hd : DifferentiableAt ℝ (u t) x := (hus t ht).differentiable (by simp) x
    have e2 : (fderiv ℝ (u t) x (u t x)) i = ∑ j, u t x j * D (fun z : ℝ × E3 => u z.1 z.2 i) (0, EuclideanSpace.single j 1) (t, x) := by
      have h1 := ((pr i).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
      have h2 : (fderiv ℝ (u t) x (u t x)) i = fderiv ℝ (fun y => u t y i) x (u t x) := (congrArg (fun L => L (u t x)) h1).symm
      rw [h2, apply_eq_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [← pd_slice hU ht j x]; rfl
    have e3 : (Δ (u t) x) i = ∑ j, D (D (fun z : ℝ × E3 => u z.1 z.2 i) (0, EuclideanSpace.single j 1)) (0, EuclideanSpace.single j 1) (t, x) := by
      have h1 : Δ (fun y => u t y i) x = (Δ (u t) x) i := ((hus t ht).contDiffAt.of_le (by norm_cast)).laplacian_CLM_comp_left (l := pr i)
      rw [← h1, lap_eq (slice_contDiff hU ht), lap_slice hU ht]
    have e4 : (gradient (p t) x) i = D (fun z : ℝ × E3 => p z.1 z.2) (0, EuclideanSpace.single i 1) (t, x) := by rw [grad_apply]; exact pd_slice h.2.1 ht i x
    have key := momentum_closed h x i t ht
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Pi.zero_apply, PiLp.zero_apply, add_zero]
    rw [e1, e2, e3, e4]; exact key
  · rw [div_eq _ _ ((hus t ht).differentiable (by simp) x)]
    rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | h1
    · have : u 0 = u₀ := funext h.2.2.1
      rw [this]; exact h0 x
    · exact h.2.2.2.2.1 t h1 x
  · refine (memLp_two_iff_integrable_sq ((hus t ht).continuous.norm.aestronglyMeasurable)).2 (h.2.2.2.2.2.1 t ht)

/-- A datum with their decay is a Schwartz map. -/
def toSchwartz {u₀ : E3 → E3} (h : InitialVelocityConditionDecay u₀) : SchwartzMap E3 E3 where
  toFun := u₀
  smooth' := h.smooth
  decay' k n := by
    obtain ⟨C, hC⟩ := h.decay n k
    refine ⟨C, fun x => ?_⟩
    have h1 := hC x
    have hp : 0 < (1 + ‖x‖) ^ k := by positivity
    rw [Real.rpow_natCast, le_div_iff₀ hp] at h1
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n u₀ x‖ ≤ (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n u₀ x‖ := by gcongr; linarith
      _ ≤ C := by rw [mul_comm]; exact h1

/-! ## 5. The Clay problem -/

/-- **Breakdown at every viscosity**, for the tree's solutions. -/
theorem breakdown_every_viscosity (H : UnforcedBreakdown) {ν : ℝ} (hν : 0 < ν) : ∃ u₀ : SchwartzMap E3 E3, (∀ x, RH.ColeyProblems.divergence u₀ x = 0) ∧
    ¬ ∃ (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ), IsNavierStokesSolution ν u₀ u p := by
  have h := H ν hν
  push Not at h
  obtain ⟨u₀, hu, hno⟩ := h
  have hdiv : ∀ x, RH.ColeyProblems.divergence u₀ x = 0 := fun x => by rw [← div_eq _ _ (hu.smooth.differentiable (by simp) x)]; exact hu.div_free x
  refine ⟨toSchwartz hu, hdiv, ?_⟩
  rintro ⟨u, p, hs⟩
  exact hno _ _ (theirs_of_ours hdiv hs)

/-- **The tree's named hypothesis holds on OpenAI's theorem.** -/
theorem alpogeBuckmaster_of_openai (H : UnforcedBreakdown) : RH.FiveProved.AlpogeBuckmaster := ⟨1, one_pos, breakdown_every_viscosity H one_pos⟩

/-- **Fefferman's (A) is false**, on OpenAI's theorem. -/
theorem not_navierStokesA_openai (H : UnforcedBreakdown) : ¬ NavierStokesA := RH.FiveProved.not_navierStokesA (alpogeBuckmaster_of_openai H)

end RH.FluidBreakdown

end

#print axioms RH.FluidBreakdown.momentum_closed
#print axioms RH.FluidBreakdown.theirs_of_ours
#print axioms RH.FluidBreakdown.breakdown_every_viscosity
#print axioms RH.FluidBreakdown.alpogeBuckmaster_of_openai
#print axioms RH.FluidBreakdown.not_navierStokesA_openai
