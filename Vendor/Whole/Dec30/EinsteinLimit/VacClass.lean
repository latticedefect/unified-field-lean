import Vendor.Whole.Dec30.EinsteinLimit.VacDefs
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# The classical half of Einstein's vacuum equations: the momentum constraint, the metric of the half plane, the law of the energy

* **`vacuumPair_of_flux`**: a periodic pair `(P, P')` of class `C²` that solves the two field equations on the times `(a, b)`, and whose total momentum round the circle is zero at one time, has a periodic third function `λ`: `(P, P', λ)` solves all of Einstein's vacuum equations on `(a, b)`.
  The two equations for `λ` prescribe both of its partial derivatives, `density` in the time and `flux` along the circle. `flux_eq_density`: `∂_t flux = ∂_θ density`, by the field equations. So the prescribed form is closed, and on the slab, which is convex, it has a primitive.
  The change of the primitive round the circle does not depend on the point, since its derivative is zero; at the given time it is the total momentum, which is zero.
* **`pair_metric`**: for the points `w` of a metric, moved by an element of the reflection group, `|w_t|² + e^{−2t} |w_θ|² = density` and `2 ⟨w_θ, w_t⟩ = flux`, in the metric of the half plane.
  `pair_moebius`, `pair_neg_conj`: the symmetries of the half plane keep the product of two tangent vectors. `pair_gowdyPt`: the product of any two partial derivatives of `P' + i e^{−P}`.
* **`waveE_deriv`**: the energy of a wave falls at the rate `e^{−2t} ∮ |w_θ|²`. Every map into the half plane is `P' + i e^{−P}` with `P = −log Im`, so this is `Gowdy.hasDerivAt_energy`.

Used by name: `gowdy_isVacuum_iff`, `coordPartial_density`, `coordPartial_flux` (`Gowdy/Ricci.lean`), `hasDerivAt_theta`, `pt_eta` (`Gowdy/Null.lean`), `hasDerivAt_energy`, `continuous_theta` (`Gowdy/Energy.lean`), `coordPartial_comm`, `contDiffAt_coordPartial` (`Calculus/Partial.lean`);
`io`, `io_eq`, `io_t`, `io_x`, `fderiv_pair`, `fderiv_of_line`, `hasDerivAt_line` (`Wave.lean`); `gowdyPt_eq`, `smul_coe_cases`, `moebius_ne`, `field_of_waveAt` (`OnlyPde.lean`); `Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric` (the Poincaré lemma for a convex set, Mathlib).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.Calculus

open RH.GravityLaw.Gowdy (late base gowdy FieldEquations LambdaEquations waveP waveQ density)

open scoped Topology ContDiff ComplexConjugate

/-! ## 1. The third function of the metric -/

section third
variable {P P' : Coord 2 → ℝ}

/-- **The conservation law of the momentum**: `∂_t flux = ∂_θ density` for solutions of the field equations. -/
theorem flux_eq_density {r : Coord 2} (hP : ContDiffAt ℝ 2 P r) (hP' : ContDiffAt ℝ 2 P' r) (hF : waveP P P' r = 0 ∧ waveQ P P' r = 0) : coordPartial 0 (Gowdy.flux P P') r = coordPartial 1 (density P P') r := by
  obtain ⟨h1, h2⟩ := hF
  rw [Gowdy.coordPartial_density hP hP', Gowdy.coordPartial_flux hP hP', coordPartial_comm hP 1 0, coordPartial_comm hP' 1 0]
  simp only [waveP, waveQ, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)] at h1 h2 ⊢
  linear_combination 2 * coordPartial 1 P r * h1 + 2 * Real.exp (2 * P r) * coordPartial 1 P' r * h2

theorem contDiffAt_density {r : Coord 2} (hP : ContDiffAt ℝ 2 P r) (hP' : ContDiffAt ℝ 2 P' r) : ContDiffAt ℝ 1 (density P P') r ∧ ContDiffAt ℝ 1 (Gowdy.flux P P') r := by
  have h : (1 : WithTop ℕ∞) + 1 ≤ 2 := by norm_num
  have p := fun i => contDiffAt_coordPartial hP h i
  have q := fun i => contDiffAt_coordPartial hP' h i
  have E : ContDiffAt ℝ 1 (fun r => Real.exp (2 * P r)) r := (contDiffAt_const.mul (hP.of_le (by norm_num))).exp
  have S : ContDiffAt ℝ 1 (fun r : Coord 2 => Real.exp (-2 * r 0)) r := (contDiffAt_const.mul (contDiff_apply ℝ ℝ (0 : Fin 2)).contDiffAt).exp
  exact ⟨(((p 0).pow 2).add (S.mul ((p 1).pow 2))).add (E.mul (((q 0).pow 2).add (S.mul ((q 1).pow 2)))), contDiffAt_const.mul (((p 1).mul (p 0)).add (E.mul ((q 1).mul (q 0))))⟩

/-- The form `d₀ dt + d₁ dθ`. -/
def form2 (d₀ d₁ : Coord 2 → ℝ) (r : Coord 2) : Coord 2 →L[ℝ] ℝ := d₀ r • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 + d₁ r • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

theorem form2_apply (d₀ d₁ : Coord 2 → ℝ) (r x : Coord 2) : form2 d₀ d₁ r x = d₀ r * x 0 + d₁ r * x 1 := rfl

theorem fderiv_two (f : Coord 2 → ℝ) (r x : Coord 2) : fderiv ℝ f r x = x 0 * coordPartial 0 f r + x 1 * coordPartial 1 f r := by
  have e : x = x 0 • (Pi.single 0 1 : Coord 2) + x 1 • (Pi.single 1 1 : Coord 2) := by ext i; fin_cases i <;> simp
  conv_lhs => rw [e, map_add, map_smul, map_smul]
  rfl

/-- **A closed form of class `C¹` on an open convex set of the plane has a primitive of class `C²`.** -/
theorem exists_primitive {S : Set (Coord 2)} (hS : IsOpen S) (hc : Convex ℝ S) {d₀ d₁ : Coord 2 → ℝ} (h₀ : ∀ r ∈ S, ContDiffAt ℝ 1 d₀ r) (h₁ : ∀ r ∈ S, ContDiffAt ℝ 1 d₁ r) (h : ∀ r ∈ S, coordPartial 0 d₁ r = coordPartial 1 d₀ r) :
    ∃ f : Coord 2 → ℝ, (∀ r ∈ S, HasFDerivAt f (form2 d₀ d₁ r) r) ∧ ∀ r ∈ S, ContDiffAt ℝ 2 f r := by
  have hω : ∀ r ∈ S, ContDiffAt ℝ 1 (form2 d₀ d₁) r := fun r hr => ((h₀ r hr).smul contDiffAt_const).add ((h₁ r hr).smul contDiffAt_const)
  have hd : ∀ r ∈ S, ∀ x y, fderiv ℝ (form2 d₀ d₁) r x y = fderiv ℝ d₀ r x * y 0 + fderiv ℝ d₁ r x * y 1 := fun r hr x y => by
    have k0 := ((h₀ r hr).differentiableAt one_ne_zero).hasFDerivAt.smul_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)
    have k1 := ((h₁ r hr).differentiableAt one_ne_zero).hasFDerivAt.smul_const (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)
    have k : HasFDerivAt (form2 d₀ d₁) _ r := k0.add k1
    rw [k.fderiv]; rfl
  obtain ⟨f, hf⟩ := hc.exists_forall_hasFDerivAt_of_fderiv_symmetric hS (fun r hr => ((hω r hr).differentiableAt one_ne_zero).differentiableWithinAt) fun r hr x y => by
    rw [hd r hr, hd r hr, fderiv_two, fderiv_two, fderiv_two, fderiv_two, h r hr]; ring
  refine ⟨f, hf, fun r hr => ?_⟩
  have k : ContDiffAt ℝ (1 + 1) f r := contDiffAt_succ_iff_hasFDerivAt.2 ⟨form2 d₀ d₁, ⟨S, hS.mem_nhds hr, hf⟩, hω r hr⟩
  rwa [one_add_one_eq_two] at k

theorem isOpen_slab (a b : ℝ) : IsOpen {r : Coord 2 | r 0 ∈ Ioo a b} := isOpen_Ioo.preimage (continuous_apply 0)

theorem convex_slab (a b : ℝ) : Convex ℝ {r : Coord 2 | r 0 ∈ Ioo a b} := (convex_Ioo a b).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0)

/-- The step once round the circle. -/
theorem pt_add (r : Coord 2) (L : ℝ) : r + Gowdy.pt 0 L = Gowdy.pt (r 0) (r 1 + L) := by ext i; fin_cases i <;> simp [Gowdy.pt]

theorem coordPartial_add_period {F : Coord 2 → ℝ} {L : ℝ} (hF : ∀ t x, F (Gowdy.pt t (x + L)) = F (Gowdy.pt t x)) (i : Fin 2) (r : Coord 2) : coordPartial i F (r + Gowdy.pt 0 L) = coordPartial i F r := by
  have e : (fun r => F (r + Gowdy.pt 0 L)) = F := funext fun r => by rw [pt_add, hF, Gowdy.pt_eta]
  have h := fderiv_comp_add_right (𝕜 := ℝ) (f := F) (x := r) (Gowdy.pt 0 L)
  rw [e] at h
  rw [coordPartial, coordPartial, h]

/-- **Some periodic `λ` completes a solution of the field equations with total momentum zero to a solution of all of Einstein's vacuum equations.** -/
theorem vacuumPair_of_flux {P P' : Coord 2 → ℝ} {L a b : ℝ} (hL : 0 < L) (hP : ∀ r : Coord 2, r 0 ∈ Ioo a b → ContDiffAt ℝ 2 P r) (hP' : ∀ r : Coord 2, r 0 ∈ Ioo a b → ContDiffAt ℝ 2 P' r)
    (pP : ∀ t x, P (Gowdy.pt t (x + L)) = P (Gowdy.pt t x)) (pP' : ∀ t x, P' (Gowdy.pt t (x + L)) = P' (Gowdy.pt t x)) (hF : FieldEquations P P' {r | r 0 ∈ Ioo a b})
    {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo a b) (h0 : ∫ θ in (0 : ℝ)..L, Gowdy.flux P P' (Gowdy.pt t₁ θ) = 0) : VacuumPair L P P' {r | r 0 ∈ Ioo a b} := by
  obtain ⟨lam, hlam, hs⟩ := exists_primitive (isOpen_slab a b) (convex_slab a b) (fun r hr => (contDiffAt_density (hP r hr) (hP' r hr)).1) (fun r hr => (contDiffAt_density (hP r hr) (hP' r hr)).2)
    fun r hr => flux_eq_density (hP r hr) (hP' r hr) (hF r hr)
  have hE : LambdaEquations P P' lam {r | r 0 ∈ Ioo a b} := fun r hr => by
    constructor <;> rw [coordPartial, (hlam r hr).fderiv, form2_apply] <;> simp
  refine ⟨lam, hs, fun t x ht => ?_, (Gowdy.gowdy_isVacuum_iff (isOpen_slab a b) hP hP' hs).2 ⟨hF, hE⟩⟩
  -- the change round the circle does not depend on the point
  have hv0 : ∀ r : Coord 2, (r + Gowdy.pt 0 L) 0 = r 0 := fun r => by simp
  have hper : ∀ r : Coord 2, density P P' (r + Gowdy.pt 0 L) = density P P' r ∧ Gowdy.flux P P' (r + Gowdy.pt 0 L) = Gowdy.flux P P' r := fun r => by
    have e : P (r + Gowdy.pt 0 L) = P r := by rw [pt_add, pP, Gowdy.pt_eta]
    constructor <;> simp only [density, Gowdy.flux, coordPartial_add_period pP, coordPartial_add_period pP', e, hv0]
  have hg : ∀ r ∈ {r : Coord 2 | r 0 ∈ Ioo a b}, HasFDerivAt (fun r => lam (r + Gowdy.pt 0 L) - lam r) (0 : Coord 2 →L[ℝ] ℝ) r := fun r hr => by
    have hr' : r + Gowdy.pt 0 L ∈ {r : Coord 2 | r 0 ∈ Ioo a b} := by show (r + Gowdy.pt 0 L) 0 ∈ Ioo a b; rw [hv0]; exact hr
    have k := ((hasFDerivAt_comp_add_right (Gowdy.pt 0 L)).2 (hlam _ hr')).fun_sub (hlam r hr)
    refine k.congr_fderiv ?_
    ext x
    show form2 _ _ (r + Gowdy.pt 0 L) x - form2 _ _ r x = 0
    rw [form2_apply, form2_apply, (hper r).1, (hper r).2, sub_self]
  have hconst := (isOpen_slab a b).is_const_of_fderiv_eq_zero (convex_slab a b).isPreconnected (fun r hr => (hg r hr).differentiableAt.differentiableWithinAt) (fun r hr => (hg r hr).fderiv) ht (show Gowdy.pt t₁ 0 ∈ {r : Coord 2 | r 0 ∈ Ioo a b} from ht₁)
  -- and at the time `t₁` it is the total momentum
  have h1 : ∫ θ in (0 : ℝ)..L, Gowdy.flux P P' (Gowdy.pt t₁ θ) = lam (Gowdy.pt t₁ L) - lam (Gowdy.pt t₁ 0) := by
    have hm : ∀ θ, Gowdy.pt t₁ θ ∈ {r : Coord 2 | r 0 ∈ Ioo a b} := fun _ => ht₁
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => lam (Gowdy.pt t₁ θ)) (fun θ _ => ?_) ((Gowdy.continuous_theta fun θ => (contDiffAt_density (hP _ (hm θ)) (hP' _ (hm θ))).2.continuousAt).intervalIntegrable _ _)
    exact (Gowdy.hasDerivAt_theta (hlam _ (hm θ)).differentiableAt).congr_deriv (hE _ (hm θ)).2
  rw [h0] at h1
  simp only [pt_add, Gowdy.pt_zero, Gowdy.pt_one, zero_add] at hconst
  rw [← h1] at hconst
  exact sub_eq_zero.1 hconst

end third

/-! ## 2. The metric of the half plane -/

/-- `z ↦ −z̄` keeps the product. -/
theorem pair_neg_conj (z u v : ℂ) : pair (-conj z) (-conj u) (-conj v) = pair z u v := by
  simp only [pair, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, map_neg, Complex.conj_conj]
  ring

theorem moebius_im {α β γ δ : ℝ} (hd : α * δ - β * γ = 1) {z : ℂ} (hz : 0 < z.im) : (((α : ℂ) * z + β) / ((γ : ℂ) * z + δ)).im = z.im / Complex.normSq ((γ : ℂ) * z + δ) := by
  have hn : Complex.normSq ((γ : ℂ) * z + δ) ≠ 0 := Complex.normSq_eq_zero.not.2 (moebius_ne hd hz)
  rw [Complex.div_im, ← sub_div, div_eq_div_iff hn hn]
  congr 1
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  linear_combination z.im * hd

/-- **Möbius transformations keep the product.** -/
theorem pair_moebius {α β γ δ : ℝ} (hd : α * δ - β * γ = 1) {z : ℂ} (hz : 0 < z.im) (u v : ℂ) :
    pair (((α : ℂ) * z + β) / ((γ : ℂ) * z + δ)) (u / ((γ : ℂ) * z + δ) ^ 2) (v / ((γ : ℂ) * z + δ) ^ 2) = pair z u v := by
  have hn : Complex.normSq ((γ : ℂ) * z + δ) ≠ 0 := Complex.normSq_eq_zero.not.2 (moebius_ne hd hz)
  rw [pair, pair, moebius_im hd hz]
  generalize (γ : ℂ) * z + δ = D at hn ⊢
  have e : conj (u / D ^ 2) * (v / D ^ 2) = conj u * v * (((Complex.normSq D ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [map_div₀, map_pow, div_mul_div_comm, ← mul_pow, ← Complex.normSq_eq_conj_mul_self, div_eq_mul_inv]
    push_cast; rfl
  rw [e, Complex.re_mul_ofReal]
  have := hz.ne'
  field_simp

theorem fderiv_moebius {Z : ℝ × ℝ → ℂ} {x : ℝ × ℝ} (hx : DifferentiableAt ℝ Z x) (hz : 0 < (Z x).im) {α β γ δ : ℝ} (hd : α * δ - β * γ = 1) (v : ℝ × ℝ) :
    fderiv ℝ (fun r => ((α : ℂ) * Z r + β) / ((γ : ℂ) * Z r + δ)) x v = fderiv ℝ Z x v / ((γ : ℂ) * Z x + δ) ^ 2 := by
  have hdc : (α : ℂ) * δ - β * γ = 1 := by exact_mod_cast hd
  have zero : x + (0 : ℝ) • v = x := by simp
  have hn := moebius_ne hd hz
  have a := hasDerivAt_line hx v
  have b := ((a.const_mul (α : ℂ)).add_const (β : ℂ)).div ((a.const_mul (γ : ℂ)).add_const (δ : ℂ)) (by rw [zero]; exact hn)
  refine fderiv_of_line ?_ (b.congr_deriv ?_)
  · simp only [div_eq_mul_inv]
    exact ((hx.const_mul (α : ℂ)).add_const (β : ℂ)).mul (((hx.const_mul (γ : ℂ)).add_const (δ : ℂ)).inv hn)
  · rw [zero]
    congr 1
    linear_combination (fderiv ℝ Z x v) * hdc

/-- **The reflection group of the table keeps the products of the derivatives of a map.** -/
theorem pair_smul (g : W) {w : ℝ × ℝ → ℍ} {x : ℝ × ℝ} (hx : DifferentiableAt ℝ (fun r => (w r : ℂ)) x) (v v' : ℝ × ℝ) :
    pair ((g • w x : ℍ) : ℂ) (fderiv ℝ (fun r => ((g • w r : ℍ) : ℂ)) x v) (fderiv ℝ (fun r => ((g • w r : ℍ) : ℂ)) x v') = pair (w x : ℂ) (fderiv ℝ (fun r => (w r : ℂ)) x v) (fderiv ℝ (fun r => (w r : ℂ)) x v') := by
  obtain ⟨α, β, γ, δ, hd, hs | hs⟩ := smul_coe_cases g
  · simp only [hs]
    rw [fderiv_moebius hx (w x).im_pos hd, fderiv_moebius hx (w x).im_pos hd, pair_moebius hd (w x).im_pos]
  · have hm : DifferentiableAt ℝ (fun r => ((α : ℂ) * (w r : ℂ) + β) / ((γ : ℂ) * (w r : ℂ) + δ)) x := by
      simp only [div_eq_mul_inv]
      exact ((hx.const_mul (α : ℂ)).add_const (β : ℂ)).mul (((hx.const_mul (γ : ℂ)).add_const (δ : ℂ)).inv (moebius_ne hd (w x).im_pos))
    have e : ∀ v, fderiv ℝ (fun r => -conj (((α : ℂ) * (w r : ℂ) + β) / ((γ : ℂ) * (w r : ℂ) + δ))) x v = -conj (fderiv ℝ (fun r => ((α : ℂ) * (w r : ℂ) + β) / ((γ : ℂ) * (w r : ℂ) + δ)) x v) := fun v => by
      have k : HasFDerivAt (fun r => -conj (((α : ℂ) * (w r : ℂ) + β) / ((γ : ℂ) * (w r : ℂ) + δ))) _ x := ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hm.hasFDerivAt).neg
      rw [k.fderiv]; rfl
    simp only [hs]
    rw [e, e, pair_neg_conj, fderiv_moebius hx (w x).im_pos hd, fderiv_moebius hx (w x).im_pos hd, pair_moebius hd (w x).im_pos]

section metric
variable {P P' : Coord 2 → ℝ}

theorem differentiableAt_gowdyPt {r : ℝ × ℝ} (hP : DifferentiableAt ℝ P (io r)) (hP' : DifferentiableAt ℝ P' (io r)) : DifferentiableAt ℝ (fun r : ℝ × ℝ => ((gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ)) r := by
  rw [gowdyPt_eq]
  exact (Complex.ofRealCLM.differentiableAt.comp r (hP'.comp r io.differentiableAt)).add ((Complex.ofRealCLM.differentiableAt.comp r (hP.neg.exp.comp r io.differentiableAt)).const_mul Complex.I)

/-- **The products of the partial derivatives of the points of a metric.** -/
theorem pair_gowdyPt {r : ℝ × ℝ} (hP : DifferentiableAt ℝ P (io r)) (hP' : DifferentiableAt ℝ P' (io r)) {v v' : ℝ × ℝ} {i j : Fin 2} (hv : io v = Pi.single i 1) (hv' : io v' = Pi.single j 1) :
    pair ((gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ) (fderiv ℝ (fun r : ℝ × ℝ => ((gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ)) r v) (fderiv ℝ (fun r : ℝ × ℝ => ((gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ)) r v') =
      coordPartial i P (io r) * coordPartial j P (io r) + Real.exp (2 * P (io r)) * (coordPartial i P' (io r) * coordPartial j P' (io r)) := by
  have hy : DifferentiableAt ℝ (fun q => Real.exp (-P q)) (io r) := hP.fun_neg.exp
  have e : ∀ k, coordPartial k (fun q => Real.exp (-P q)) (io r) = -(Real.exp (-P (io r)) * coordPartial k P (io r)) := fun k => by rw [coordPartial_exp hP.fun_neg, coordPartial_neg]; ring
  have him : ((gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ).im = Real.exp (-P (io r)) := by rw [io_eq]; rfl
  have h2 : Real.exp (2 * P (io r)) = (Real.exp (-P (io r)) ^ 2)⁻¹ := by rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  rw [pair, him, gowdyPt_eq, fderiv_pair hP' hy hv, fderiv_pair hP' hy hv', e, e, h2]
  have hE := Real.exp_ne_zero (-P (io r))
  generalize Real.exp (-P (io r)) = y at hE ⊢
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
  field_simp
  ring

/-- The products of the velocity and the slope of the moved map are those of the metric. -/
theorem pair_metric {P P' : Coord 2 → ℝ} {t θ : ℝ} (hP : ContDiffAt ℝ 1 P (Gowdy.pt t θ)) (hP' : ContDiffAt ℝ 1 P' (Gowdy.pt t θ)) (g : W) {w : ℝ × ℝ → ℂ} (hw : w = fun r => ((g • gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ)) :
    pair (w (t, θ)) (dt w (t, θ)) (dt w (t, θ)) + Real.exp (-2 * t) * pair (w (t, θ)) (dθ w (t, θ)) (dθ w (t, θ)) = Gowdy.density P P' (Gowdy.pt t θ) ∧ 2 * pair (w (t, θ)) (dθ w (t, θ)) (dt w (t, θ)) = Gowdy.flux P P' (Gowdy.pt t θ) := by
  have e0 : io (t, θ) = Gowdy.pt t θ := io_eq _
  have dP : DifferentiableAt ℝ P (io (t, θ)) := by rw [e0]; exact hP.differentiableAt one_ne_zero
  have dP' : DifferentiableAt ℝ P' (io (t, θ)) := by rw [e0]; exact hP'.differentiableAt one_ne_zero
  have hd := differentiableAt_gowdyPt dP dP'
  subst hw
  simp only [dt, dθ]
  have k := fun v v' => pair_smul g (w := fun r => gowdyPt P P' (Gowdy.pt r.1 r.2)) hd v v'
  simp only at k
  rw [k, k, k, pair_gowdyPt dP dP' io_t io_t, pair_gowdyPt dP dP' io_x io_x, pair_gowdyPt dP dP' io_x io_t, e0]
  constructor
  · rw [density, Gowdy.pt_zero]; ring
  · rw [Gowdy.flux]

end metric

/-! ## 3. The energy of a wave -/

/-- **A wave is a metric**: `P = −log Im Z` and `P' = Re Z` solve the field equations, and their points are those of `Z`. -/
theorem gowdy_of_wave {L T0 : ℝ} (hL : 0 < L) {Z : ℝ × ℝ → ℂ} (hZ : IsWave L T0 Z) :
    ∃ P P' : Coord 2 → ℝ, Gowdy.IsGowdySolution P P' T0 L ∧ ∀ r : ℝ × ℝ, T0 < r.1 → Z =ᶠ[𝓝 r] fun r => ((gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ) := by
  obtain ⟨pr, hpr⟩ : ∃ pr : Coord 2 →L[ℝ] ℝ × ℝ, pr = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).prod (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) := ⟨_, rfl⟩
  have epr : ∀ q : Coord 2, pr q = (q 0, q 1) := fun q => by rw [hpr]; rfl
  obtain ⟨P, hP⟩ : ∃ P : Coord 2 → ℝ, P = fun q => -Real.log (Z (pr q)).im := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : Coord 2 → ℝ, P' = fun q => (Z (pr q)).re := ⟨_, rfl⟩
  have near : ∀ r : ℝ × ℝ, T0 < r.1 → Z =ᶠ[𝓝 r] fun r => ((gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ) := fun r hr => by
    filter_upwards [(isOpen_after T0).mem_nhds hr] with x hx
    have e : pr (Gowdy.pt x.1 x.2) = x := by rw [epr]; rfl
    refine Complex.ext ?_ ?_
    · show _ = P' _; rw [hP']; simp only [e]
    · show _ = Real.exp (-P _); rw [hP]; simp only [e, neg_neg, Real.exp_log (hZ.upper x hx)]
  have sZ : ∀ q ∈ late T0, ContDiffAt ℝ 3 (fun q => Z (pr q)) q := fun q hq => (hZ.smooth (pr q) (by rw [epr]; exact hq)).comp q pr.contDiff.contDiffAt
  have sP : ∀ q ∈ late T0, ContDiffAt ℝ 3 P q := fun q hq => by
    rw [hP]
    exact ((Complex.imCLM.contDiff.contDiffAt.comp q (sZ q hq)).log (hZ.upper (pr q) (by rw [epr]; exact hq)).ne').neg
  have sP' : ∀ q ∈ late T0, ContDiffAt ℝ 3 P' q := fun q hq => by rw [hP']; exact Complex.reCLM.contDiff.contDiffAt.comp q (sZ q hq)
  refine ⟨P, P', ⟨hL, sP, sP', fun t x ht => ?_, fun t x ht => ?_, fun q hq => ?_⟩, near⟩
  · simp only [hP, epr, Gowdy.pt_zero, Gowdy.pt_one, hZ.per t x ht]
  · simp only [hP', epr, Gowdy.pt_zero, Gowdy.pt_one, hZ.per t x ht]
  · obtain ⟨r, rfl⟩ : ∃ r : ℝ × ℝ, io r = q := ⟨(q 0, q 1), by rw [io_eq]; exact Gowdy.pt_eta q⟩
    have hr : T0 < r.1 := by have := hq; rw [io_eq] at this; exact this
    have h23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
    have n1 := near r hr
    have n2 : ∀ v : ℝ × ℝ, fderiv ℝ (fun r : ℝ × ℝ => ((gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ)) r v = fderiv ℝ Z r v := fun v => by rw [n1.fderiv_eq]
    have n3 : ∀ v : ℝ × ℝ, dd v (fun r : ℝ × ℝ => ((gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ)) r = dd v Z r := fun v => dd_congr (n1.fderiv.mono fun x hx => by rw [hx])
    refine field_of_waveAt ((sP _ hq).of_le h23) ((sP' _ hq).of_le h23) ⟨contDiffAt_gowdyPt ((sP _ hq).of_le h23) ((sP' _ hq).of_le h23), UpperHalfPlane.im_pos _, ?_⟩
    have n4 : ((gowdyPt P P' (Gowdy.pt r.1 r.2) : ℍ) : ℂ) = Z r := n1.self_of_nhds.symm
    rw [n3, n3, n2, n2, n4]
    exact hZ.eqn r hr

/-- The energy of a wave falls at the rate of its slope. -/
theorem waveE_deriv {L T0 : ℝ} (hL : 0 < L) {Z : ℝ × ℝ → ℂ} (hZ : IsWave L T0 Z) {t : ℝ} (ht : T0 < t) :
    HasDerivAt (waveE L Z) (-(Real.exp (-2 * t) * ∫ θ in (0 : ℝ)..L, pair (Z (t, θ)) (dθ Z (t, θ)) (dθ Z (t, θ)))) t := by
  obtain ⟨P, P', hG, near⟩ := gowdy_of_wave hL hZ
  have key : ∀ s, T0 < s → ∀ (θ : ℝ) {v v' : ℝ × ℝ} {i j : Fin 2}, io v = Pi.single i 1 → io v' = Pi.single j 1 → pair (Z (s, θ)) (fderiv ℝ Z (s, θ) v) (fderiv ℝ Z (s, θ) v') =
      coordPartial i P (Gowdy.pt s θ) * coordPartial j P (Gowdy.pt s θ) + Real.exp (2 * P (Gowdy.pt s θ)) * (coordPartial i P' (Gowdy.pt s θ) * coordPartial j P' (Gowdy.pt s θ)) := fun s hs θ v v' i j hv hv' => by
    have n1 := near (s, θ) hs
    have e0 : io (s, θ) = Gowdy.pt s θ := io_eq _
    have dP : DifferentiableAt ℝ P (io (s, θ)) := by rw [e0]; exact (hG.smP _ hs).differentiableAt three_ne_zero
    have dP' : DifferentiableAt ℝ P' (io (s, θ)) := by rw [e0]; exact (hG.smQ _ hs).differentiableAt three_ne_zero
    rw [n1.fderiv_eq, n1.self_of_nhds, pair_gowdyPt dP dP' hv hv', e0]
  have h := Gowdy.hasDerivAt_energy hG ht
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with s hs
    rw [waveE, Gowdy.energy]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [dt, dθ]
    rw [key s hs θ io_t io_t, key s hs θ io_x io_x]
    simp only [density, Gowdy.pt_zero]
    ring
  · rw [← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [dθ]
    rw [key t ht θ io_x io_x]
    simp only [Gowdy.gradient, Gowdy.pt_zero]
    ring

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.vacuumPair_of_flux
#print axioms RH.GravityLaw.EinsteinLimit.pair_metric
#print axioms RH.GravityLaw.EinsteinLimit.waveE_deriv
