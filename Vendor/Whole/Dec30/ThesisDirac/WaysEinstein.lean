import Vendor.Whole.Dec30.ThesisDirac.FreeWays
import Vendor.Whole.Dec24.GravityLaw.Identities.LowDim

/-!
# Einstein's equation from the rest of the ways, when every site has its own number

Twenty-ninth file of the folder. What follows if the curvature on the ways is Ricci's (`WaysRicci.lean`).

**Where it was.** `near_rest`: under the action a site rests when curvature and load add up on all its roads to one number. The tree has the second Bianchi identity, contracted, for every metric (`RH.GravityLaw.Identities.contracted_bianchi`), and Schur's lemma, the case without matter.

* **`ways_give_einstein`**: let `g` be a metric on a connected open part of ℝ⁴, three times differentiable, `T` a symmetric tensor that is kept, `∇·T = 0`. If at every point the 24 ways rest, `Ric(v, v) − κ T(v, v) = l g(v, v)` with a number `l` of the point, then `G + Λ g = κ T` with one constant `Λ`. That is Einstein's equation in full, not for weak fields only.
* **`one_number_too_much`**: if the number is the same for all of space, the trace of the load cannot change from place to place, and there is no body.
* **`own_number`**: the same on the lattice: the numbers of the neighbours take up what the loads of a site do not keep.
* **`momentum_kept`**: with weights that are the same at all sites, what hops between a wave and the same wave moved by `s` is kept at every site, for every `s`.
* `ricci_of_rest`, `number_moves`: the two steps of the proof.

**What it teaches.** The trace was never the trouble. A site cannot weigh all its ways up at once, since its law is divided by its sum, so it knows Ricci's tensor and the load only up to one number, and that number is its own. The freedom of coordinates then does the rest: by Bianchi's identity the number has to follow the trace of the load, and it follows it just as Einstein has it, `−½`. So light has its factor 2 without being given it, and what is left over is one number for the whole of space, his constant. That is no contradiction to `light_share`: there the cost was a square of the field, and here it is the cost of a curvature.
**One law for every site and not one for all of space**: what `WaysField.lean` left as a choice is decided.

**Triviality check.** The two steps are `quad_inj`, that 24 directions are enough for a tensor, and the contracted Bianchi identity of the tree. The argument is known: Einstein's equation without its trace (Einstein 1919, unimodular gravity), and from the heat balance of every horizon (Jacobson 1995), where all directions of light do what the 24 ways do here.
**Put in:** that the cost of the curvature on a way is `Ric(v, v)`. The lattice has that curvature for weak fields (`wayCurv_is_ricci`); the step of the tree uses another (`WaysRicci.lean`). That the load is `T(v, v)` for a tensor that is kept in the curved metric: on the lattice it is shown for plane waves (`load_is_stress`) and flat weights (`momentum_kept`). The sign and the strength `κ`, as in `WaysField.lean`: the ways grow with the load, which is the sign that draws.
**The signature** is free in `ways_give_einstein`: the metric need only be symmetric and nowhere degenerate.

What is not here: the way from the lattice to the smooth space; the step that leads to this rest.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix Filter Topology
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## What the load has to keep -/

section Kept

/-- **At rest the site's own number takes up what the load does not keep.** Let the curvature of every way be `c` times its load and the numbers of its two ends. Then the loads of the 24 ways, each along its way, are balanced by the numbers of the neighbours. -/
theorem own_number {ψ T : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ} {l : (Fin 4 → ℤ) → ℝ} {c : ℝ} (hψ : ∀ x v, ψ (x + v) (-v) = ψ x v) (h : ∀ x, ∀ v ∈ ways, wayCurv ψ x v = c * T x v + (l x + l (x + v))) (x : Fin 4 → ℤ) (μ : Fin 4) :
    c * ∑ v ∈ ways, (v μ : ℝ) * T x v + ∑ v ∈ ways, (v μ : ℝ) * l (x + v) = 0 := by
  have k := wayCurv_kept hψ x μ
  rw [Finset.sum_congr rfl fun v hv => by rw [h x v hv]] at k
  have z : ∑ v ∈ ways, (v μ : ℝ) = 0 := by
    have q : ∀ μ, ∑ v ∈ ways, v μ = 0 := by decide +kernel
    exact_mod_cast q μ
  have e : ∑ v ∈ ways, (v μ : ℝ) * (c * T x v + (l x + l (x + v))) = c * ∑ v ∈ ways, (v μ : ℝ) * T x v + l x * ∑ v ∈ ways, (v μ : ℝ) + ∑ v ∈ ways, (v μ : ℝ) * l (x + v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, z, mul_zero, add_zero] at k; exact k

/-- **Momentum is kept on the lattice**: with weights that are the same at all sites, a wave moved by `s` is again a solution, and what hops between it and `η` is kept at every site, for every `s`. -/
theorem momentum_kept {ω : (Fin 4 → ℤ) → ℝ} {m : ℂ} {η χ : (Fin 4 → ℤ) → Fin 4 → ℂ} (hχ : ∀ x, openWilson (fun _ => ω) (fun _ => m) (fun _ _ => 1) χ x = 0)
    (hη : ∀ x, stays (fun _ => ω) (fun _ => m) x • η x + ∑ v ∈ ways, (1 / 12 * ((ω v : ℂ) * 1)) • (η (x - v) ᵥ* (slash v - (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ))) = 0) (s x : Fin 4 → ℤ) :
    ∑ v ∈ ways, sent (fun _ => ω) (fun _ _ => 1) η (fun y => χ (y + s)) x v = ∑ v ∈ ways, sent (fun _ => ω) (fun _ _ => 1) η (fun y => χ (y + s)) (x - v) v := by
  refine current_kept (m := fun _ => m) ?_ (hη x)
  have := hχ (x + s)
  rw [openWilson] at this ⊢
  rw [← this]; congr 2
  exact Finset.sum_congr rfl fun v _ => by rw [show x + v + s = x + s + v by abel]

end Kept

/-! ## Einstein's equation -/

section Einstein

open RH.GravityLaw RH.GravityLaw.Covariance RH.GravityLaw.Identities

variable {g T : MetricField 4} {V : Set (Coord 4)} {κ : ℝ}

theorem covDiv_smul (g T : MetricField 4) (κ : ℝ) (j : Fin 4) (p : Coord 4) : covDiv g (fun q => κ • T q) j p = κ * covDiv g T j p := by
  simp only [covDiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have e : covDeriv g (fun q => κ • T q) i k j p = κ * covDeriv g T i k j p := by
    simp only [covDeriv, Matrix.smul_apply, smul_eq_mul]
    rw [Calculus.coordPartial_const_mul]
    simp only [mul_sub, Finset.mul_sum]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun s _ => by ring
    · exact Finset.sum_congr rfl fun s _ => by ring
  rw [e]; ring

/-- If all 24 ways of a point rest with one number, the Ricci tensor is the load and that number. -/
theorem ricci_of_rest (hV : IsOpen V) (hg : IsMetricOn g V) {q : Coord 4} (hq : q ∈ V) (hTs : (T q).IsSymm) {l : ℝ} (h : ∀ v ∈ ways, ThesisDirac.quad (ricM g q) v - κ * ThesisDirac.quad (T q) v = l * ThesisDirac.quad (g q) v) : ricM g q = κ • T q + l • g q := by
  have sR : ∀ μ ν, ricM g q μ ν = ricM g q ν μ := fun μ ν => ricci_symm hV hg hq μ ν
  have sg : ∀ μ ν, g q μ ν = g q ν μ := fun μ ν => ((hg.symm q hq).apply ν μ).symm ▸ rfl
  have sT : ∀ μ ν, T q μ ν = T q ν μ := fun μ ν => (hTs.apply ν μ).symm ▸ rfl
  have z := quad_inj (H := ricM g q - (κ • T q + l • g q)) (fun μ ν => by simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, sR μ ν, sg μ ν, sT μ ν]) fun v hv => by
    have := h v hv
    have e : ThesisDirac.quad (ricM g q - (κ • T q + l • g q)) v = ThesisDirac.quad (ricM g q) v - κ * ThesisDirac.quad (T q) v - l * ThesisDirac.quad (g q) v := by
      simp only [ThesisDirac.quad, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e]; linarith
  exact sub_eq_zero.1 z

/-- The change of the number of a point, from the contracted Bianchi identity and a load that is kept: `∂R = 2 ∂l`. -/
theorem number_moves (hV : IsOpen V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) (hT : ∀ q ∈ V, DiffM T q) (hdiv : ∀ q ∈ V, ∀ j, covDiv g T j q = 0) {l : Coord 4 → ℝ} (h : ∀ q ∈ V, ricM g q = κ • T q + l q • g q) :
    (∀ q ∈ V, DifferentiableAt ℝ l q) ∧ ∀ q ∈ V, ∀ m, coordPartial m (scalarCurvature g) q = 2 * coordPartial m l q := by
  have inv : ∀ q ∈ V, (g q)⁻¹ * g q = 1 := fun q hq => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hg.nondeg q hq))
  have mix : ∀ q ∈ V, ricciMixed g q = (g q)⁻¹ * (κ • T q) + l q • (1 : Matrix (Fin 4) (Fin 4) ℝ) := fun q hq => by
    rw [ricciMixed, h q hq, Matrix.mul_add, Matrix.mul_smul _ (l q), inv q hq]
  have dP : ∀ q ∈ V, DiffM (fun q => (g q)⁻¹ * (κ • T q)) q := fun q hq =>
    (((hg.smooth q hq).inv (hg.nondeg q hq)).diffM (by norm_num)).mul fun a b => ((hT q hq) a b).const_mul κ
  have dR : ∀ q ∈ V, DiffM (ricciMixed g) q := fun q hq => diffM_ricciMixed hV hg hq (h3 q hq)
  have dl : ∀ q ∈ V, DifferentiableAt ℝ l q := fun q hq => by
    have e : l =ᶠ[𝓝 q] fun r => ricciMixed g r 0 0 - ((g r)⁻¹ * (κ • T r)) 0 0 := Filter.eventually_of_mem (hV.mem_nhds hq) fun r hr => by
      show l r = ricciMixed g r 0 0 - ((g r)⁻¹ * (κ • T r)) 0 0; rw [mix r hr]; simp
    exact ((dR q hq 0 0).sub (dP q hq 0 0)).congr_of_eventuallyEq e
  refine ⟨dl, fun q hq m => ?_⟩
  have b := contracted_bianchi hV hg hq (h3 q hq) m
  have ev : (fun r => ricciMixed g r - l r • (1 : Matrix (Fin 4) (Fin 4) ℝ)) =ᶠ[𝓝 q] fun r => (g r)⁻¹ * (κ • T r) := Filter.eventually_of_mem (hV.mem_nhds hq) fun r hr => by
    show ricciMixed g r - _ = _; rw [mix r hr, add_sub_cancel_right]
  have d1 : DiffM (fun r => l r • (1 : Matrix (Fin 4) (Fin 4) ℝ)) q := fun a b => (dl q hq).mul_const _
  have s := mixedDiv_congr (g := g) ev m
  rw [mixedDiv_sub (dR q hq) d1, mixedDiv_smul_one] at s
  have c : mixedDiv g (fun r => (g r)⁻¹ * (κ • T r)) m q = 0 := by
    rw [← covDiv_eq_mixedDiv hV hg hq (T := fun r => κ • T r) (fun a b => ((hT q hq) a b).const_mul κ), covDiv_smul g T κ m q, hdiv q hq m, mul_zero]
  rw [b]; linarith

/-- **Einstein's equation, from ways that rest with a number of their own at every point.** Let the cost of the curvature on a way be Ricci's, `Ric(v, v)`, and the load `v·T·v` with a stress tensor `T` that is kept, `∇·T = 0`. If at every point the 24 ways rest, each point with its own number, then Einstein's equation holds, for the metric itself and not only for weak fields, and the numbers leave one constant `Λ`. -/
theorem ways_give_einstein (hV : IsOpen V) (hc : IsPreconnected V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) (hT : ∀ q ∈ V, DiffM T q) (hTs : ∀ q ∈ V, (T q).IsSymm) (hdiv : ∀ q ∈ V, ∀ j, covDiv g T j q = 0)
    (rest : ∀ q ∈ V, ∃ l : ℝ, ∀ v ∈ ways, ThesisDirac.quad (ricM g q) v - κ * ThesisDirac.quad (T q) v = l * ThesisDirac.quad (g q) v) : ∃ Λ : ℝ, EinsteinEquation g Λ κ T V := by
  classical
  let l : Coord 4 → ℝ := fun q => if hq : q ∈ V then (rest q hq).choose else 0
  have R : ∀ q ∈ V, ricM g q = κ • T q + l q • g q := fun q hq => by
    refine ricci_of_rest hV hg hq (hTs q hq) ?_
    have := (rest q hq).choose_spec; simpa only [l, dif_pos hq] using this
  obtain ⟨dl, step⟩ := number_moves hV hg h3 hT hdiv R
  have dS : ∀ q ∈ V, DifferentiableAt ℝ (scalarCurvature g) q := fun q hq => differentiableAt_scalarCurvature hV hg hq (h3 q hq)
  have dF : ∀ q ∈ V, DifferentiableAt ℝ (fun r => scalarCurvature g r - 2 * l r) q := fun q hq => (dS q hq).sub ((dl q hq).const_mul 2)
  obtain ⟨c, hc⟩ := hV.exists_is_const_of_fderiv_eq_zero (𝕜 := ℝ) hc (fun q hq => (dF q hq).differentiableWithinAt) (fun q hq => by
    ext v
    rw [fderiv_vec _ q v]
    have z : ∀ m, coordPartial m (fun r => scalarCurvature g r - 2 * l r) q = 0 := fun m => by
      rw [Calculus.coordPartial_sub (dS q hq) ((dl q hq).const_mul 2), Calculus.coordPartial_const_mul, step q hq m, sub_self]
    simp [z])
  refine ⟨c / 2, fun q hq k j => ?_⟩
  have e := congrFun (congrFun (R q hq) k) j
  have f : scalarCurvature g q - 2 * l q = c := hc q hq
  simp only [ricM, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e
  rw [einsteinTensor, e, ← f]; ring

/-- **One number for all of space is too much**: then the trace of the load cannot change from place to place, and there is no body. -/
theorem one_number_too_much (hV : IsOpen V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) (hT : ∀ q ∈ V, DiffM T q) (hTs : ∀ q ∈ V, (T q).IsSymm) (hdiv : ∀ q ∈ V, ∀ j, covDiv g T j q = 0) {l : ℝ}
    (rest : ∀ q ∈ V, ∀ v ∈ ways, ThesisDirac.quad (ricM g q) v - κ * ThesisDirac.quad (T q) v = l * ThesisDirac.quad (g q) v) : ∀ q ∈ V, ∀ m, coordPartial m (fun r => κ * ((g r)⁻¹ * T r).trace) q = 0 := by
  have R : ∀ q ∈ V, ricM g q = κ • T q + (fun _ => l) q • g q := fun q hq => ricci_of_rest hV hg hq (hTs q hq) (rest q hq)
  obtain ⟨-, step⟩ := number_moves hV hg h3 hT hdiv R
  intro q hq m
  have s := step q hq m
  rw [Calculus.coordPartial_const, mul_zero] at s
  have e : scalarCurvature g =ᶠ[𝓝 q] fun r => κ * ((g r)⁻¹ * T r).trace + 4 * l := Filter.eventually_of_mem (hV.mem_nhds hq) fun r hr => by
    show scalarCurvature g r = _
    rw [scalarCurvature_eq_trace hg hr]
    show (ricciMixed g r).trace = _
    rw [ricciMixed, R r hr, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hg.nondeg r hr)), Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
    simp; ring
  rw [Calculus.coordPartial_congr e] at s
  have dt : DifferentiableAt ℝ (fun r => κ * ((g r)⁻¹ * T r).trace) q := by
    have d : DiffM (fun r => (g r)⁻¹ * T r) q := (((hg.smooth q hq).inv (hg.nondeg q hq)).diffM (by norm_num)).mul (hT q hq)
    exact (DifferentiableAt.fun_sum fun i _ => d i i).const_mul κ
  rwa [Calculus.coordPartial_add dt (differentiableAt_const _), Calculus.coordPartial_const, add_zero] at s

end Einstein

end RH.ThesisDirac
