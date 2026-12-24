import Vendor.Whole.Dec24.GravityLaw.HoleLattice

/-!
# The Hecke operator at `p` is the `p + 1` covers of the symmetry torus, one touch time apart

A Gowdy space-time has a torus of symmetries at every point `(τ, θ)`. Its area is `e^(−τ)`, the clock; its shape is the point
`z = Q + i e^(−P)` of the half-plane (`RH.GravityLaw.Root.gowdyPt`). The torus has `p + 1` covers of degree `p`, one for each sublattice
of index `p` of its period lattice. On a cover the area is `p` times larger, so the clock reads `τ − log p`: one touch time earlier
(`touch_time`, `log p = 2 · touch (p + 1)`); the circle, measured by the same clock, is `p` times longer; and the shape is one of the
`p + 1` points `p z`, `(z + j)/p`.

* `zoom c`: the stretch `τ ↦ τ + c`, `θ ↦ e^(−c) θ` of the `(τ, θ)` plane.
* `coverP`, `coverQ`: the fields `P(zoom c ·) − a`, `e^a Q(zoom c ·) + b`, whose shape is `e^a z + b` at the stretched point
  (`gowdyPt_cover`).
* `waveP_cover`, `waveQ_cover`: the two field equations' left sides of the cover are those of the space-time at the stretched point,
  the second times `e^a`.
* **`cover_isGowdySolution`**: the cover of a solution of the Gowdy field equations on `τ > T0` with period `ℓ` is a solution on
  `τ > T0 − c` with period `e^c ℓ`.
* **`hecke_covers`**: at a prime `p` the `p + 1` covers of degree `p` are solutions on `τ > T0 − log p` with period `p ℓ`.
* **`cover_hecke`**: for an odd Hecke wave `ψ` of the table, the sum of `ψ` over the shapes of the `p + 1` covers at `(τ, θ)` is
  `λ_p` times `ψ` at the shape of the space-time at `(τ + log p, θ/p)`.

On the proof path: the Hecke equation of the waves (`RH.BilliardBound.HeckeWave.hecke`) is the statement that the wave of one point of
space is reproduced, up to `λ_p`, on the `p`-fold covers of the symmetry torus, and those covers are solutions of Einstein's vacuum
equations one generation of the tree of `RH.GravityLaw.HoleLattice` apart. The step that is not here is the quantum one: an operator
between the lattice theories of `RH.GravityLaw.Root` at the times `τ` and `τ + log p` that acts on the wave of each point as this sum.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.HoleLattice

open Real Filter RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy RH.GravityLaw.Root RH.BilliardBound UpperHalfPlane
open scoped Topology

/-! ## 1. The stretch -/

/-- The factors of the stretch: `1` on `τ`, `e^(−c)` on `θ`. -/
def dil (c : ℝ) : Fin 2 → ℝ := ![1, Real.exp (-c)]

/-- The shift of the stretch: `c` on `τ`. -/
def shift (c : ℝ) : Coord 2 := ![c, 0]

@[simp] theorem dil_zero (c : ℝ) : dil c 0 = 1 := rfl
@[simp] theorem dil_one (c : ℝ) : dil c 1 = Real.exp (-c) := rfl
@[simp] theorem shift_zero (c : ℝ) : shift c 0 = c := rfl
@[simp] theorem shift_one (c : ℝ) : shift c 1 = 0 := rfl

/-- The linear part of the stretch. -/
def zoomL (c : ℝ) : Coord 2 →L[ℝ] Coord 2 := ContinuousLinearMap.pi fun i => dil c i • ContinuousLinearMap.proj i

/-- **The stretch** of the `(τ, θ)` plane: `τ ↦ τ + c`, `θ ↦ e^(−c) θ`. -/
def zoom (c : ℝ) (r : Coord 2) : Coord 2 := zoomL c r + shift c

theorem zoomL_apply (c : ℝ) (v : Coord 2) (i : Fin 2) : zoomL c v i = dil c i * v i := by
  simp [zoomL]

theorem zoom_apply (c : ℝ) (r : Coord 2) (i : Fin 2) : zoom c r i = dil c i * r i + shift c i := by
  rw [zoom, Pi.add_apply, zoomL_apply]

@[simp] theorem zoom_zero (c : ℝ) (r : Coord 2) : zoom c r 0 = r 0 + c := by
  rw [zoom_apply, dil_zero, shift_zero, one_mul]

@[simp] theorem zoom_one (c : ℝ) (r : Coord 2) : zoom c r 1 = Real.exp (-c) * r 1 := by
  rw [zoom_apply, dil_one, shift_one, add_zero]

theorem zoom_pt (c t x : ℝ) : zoom c (pt t x) = pt (t + c) (Real.exp (-c) * x) := by
  funext i
  revert i
  rw [Fin.forall_fin_two]
  exact ⟨by rw [zoom_zero, pt_zero, pt_zero], by rw [zoom_one, pt_one, pt_one]⟩

theorem mem_late_zoom {c T0 : ℝ} {r : Coord 2} (hr : r ∈ late (T0 - c)) : zoom c r ∈ late T0 := by
  have h : T0 - c < r 0 := hr
  show T0 < zoom c r 0
  rw [zoom_zero]
  linarith

theorem hasFDerivAt_zoom (c : ℝ) (r : Coord 2) : HasFDerivAt (zoom c) (zoomL c) r :=
  (zoomL c).hasFDerivAt.add_const (shift c)

theorem contDiff_zoom (c : ℝ) {m : WithTop ℕ∞} : ContDiff ℝ m (zoom c) :=
  (zoomL c).contDiff.add contDiff_const

theorem zoomL_single (c : ℝ) (i : Fin 2) [inst : DecidableEq (Fin 2)] :
    zoomL c (@Pi.single (Fin 2) (fun _ => ℝ) _ inst i 1) = dil c i • (@Pi.single (Fin 2) (fun _ => ℝ) _ inst i 1 : Coord 2) := by
  ext j
  rw [zoomL_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = i
  · rw [hj]
  · rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]

/-- The chain rule for the stretch. -/
theorem coordPartial_zoom {f : Coord 2 → ℝ} {c : ℝ} {r : Coord 2} (hf : DifferentiableAt ℝ f (zoom c r)) (i : Fin 2) :
    coordPartial i (fun x => f (zoom c x)) r = dil c i * coordPartial i f (zoom c r) := by
  have h : fderiv ℝ (fun x => f (zoom c x)) r = (fderiv ℝ f (zoom c r)).comp (zoomL c) :=
    (hf.hasFDerivAt.comp r (hasFDerivAt_zoom c r)).fderiv
  unfold coordPartial
  rw [h, ContinuousLinearMap.comp_apply]
  refine (congrArg (fderiv ℝ f (zoom c r)) (zoomL_single c i (inst := instDecidableEqFin 2))).trans ?_
  exact map_smul _ _ _

/-- The chain rule for the stretch, twice. -/
theorem coordPartial2_zoom {f : Coord 2 → ℝ} {c : ℝ} {r : Coord 2} (hf : ContDiffAt ℝ 2 f (zoom c r)) (i : Fin 2) :
    coordPartial i (coordPartial i fun x => f (zoom c x)) r = dil c i ^ 2 * coordPartial i (coordPartial i f) (zoom c r) := by
  have hev : (coordPartial i fun x => f (zoom c x)) =ᶠ[𝓝 r] fun x => dil c i * coordPartial i f (zoom c x) := by
    filter_upwards [(hasFDerivAt_zoom c r).continuousAt.tendsto.eventually (eventually_differentiableAt hf)] with x hx
    exact coordPartial_zoom hx i
  rw [coordPartial_congr hev i, coordPartial_const_mul, coordPartial_zoom (differentiableAt_coordPartial hf i) i]
  ring

/-! ## 2. The cover of a Gowdy space-time -/

/-- The field `P` of the cover: `P` at the stretched point, minus `a`. -/
def coverP (P : Coord 2 → ℝ) (a c : ℝ) : Coord 2 → ℝ := fun x => P (zoom c x) - a

/-- The field `Q` of the cover: `e^a Q` at the stretched point, plus `b`. -/
def coverQ (Q : Coord 2 → ℝ) (a b c : ℝ) : Coord 2 → ℝ := fun x => Real.exp a * Q (zoom c x) + b

theorem gowdyPt_re (P Q : Coord 2 → ℝ) (r : Coord 2) : ((gowdyPt P Q r : ℍ) : ℂ).re = Q r := rfl

theorem gowdyPt_im (P Q : Coord 2 → ℝ) (r : Coord 2) : ((gowdyPt P Q r : ℍ) : ℂ).im = Real.exp (-P r) := rfl

/-- **The shape of the cover** is `e^a z + b`, with `z` the shape of the space-time at the stretched point. -/
theorem gowdyPt_cover (P Q : Coord 2 → ℝ) (a b c : ℝ) (r : Coord 2) :
    ((gowdyPt (coverP P a c) (coverQ Q a b c) r : ℍ) : ℂ) =
      ((Real.exp a : ℝ) : ℂ) * ((gowdyPt P Q (zoom c r) : ℍ) : ℂ) + ((b : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [gowdyPt_re]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, gowdyPt_re]
    rfl
  · rw [gowdyPt_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, gowdyPt_im]
    show Real.exp (-(P (zoom c r) - a)) = Real.exp a * Real.exp (-P (zoom c r))
    rw [← Real.exp_add]
    congr 1
    ring

theorem coordPartial_coverP (P : Coord 2 → ℝ) (a c : ℝ) (i : Fin 2) :
    coordPartial i (coverP P a c) = coordPartial i fun x => P (zoom c x) := by
  funext r
  unfold coordPartial coverP
  rw [fderiv_sub_const]

theorem coordPartial_coverQ (Q : Coord 2 → ℝ) (a b c : ℝ) (i : Fin 2) (r : Coord 2) :
    coordPartial i (coverQ Q a b c) r = Real.exp a * coordPartial i (fun x => Q (zoom c x)) r := by
  calc coordPartial i (coverQ Q a b c) r = coordPartial i (fun x => Real.exp a * Q (zoom c x)) r := by
        unfold coordPartial coverQ
        rw [fderiv_add_const]
    _ = _ := coordPartial_const_mul (Real.exp a) (fun x => Q (zoom c x)) i r

variable {P Q : Coord 2 → ℝ} {c : ℝ} {r : Coord 2}

theorem coordPartial1_coverP (a : ℝ) (hP : DifferentiableAt ℝ P (zoom c r)) (i : Fin 2) :
    coordPartial i (coverP P a c) r = dil c i * coordPartial i P (zoom c r) := by
  rw [coordPartial_coverP, coordPartial_zoom hP]

theorem coordPartial2_coverP (a : ℝ) (hP : ContDiffAt ℝ 2 P (zoom c r)) (i : Fin 2) :
    coordPartial i (coordPartial i (coverP P a c)) r = dil c i ^ 2 * coordPartial i (coordPartial i P) (zoom c r) := by
  rw [coordPartial_coverP, coordPartial2_zoom hP]

theorem coordPartial1_coverQ (a b : ℝ) (hQ : DifferentiableAt ℝ Q (zoom c r)) (i : Fin 2) :
    coordPartial i (coverQ Q a b c) r = Real.exp a * (dil c i * coordPartial i Q (zoom c r)) := by
  rw [coordPartial_coverQ, coordPartial_zoom hQ]

theorem coordPartial2_coverQ (a b : ℝ) (hQ : ContDiffAt ℝ 2 Q (zoom c r)) (i : Fin 2) :
    coordPartial i (coordPartial i (coverQ Q a b c)) r =
      Real.exp a * (dil c i ^ 2 * coordPartial i (coordPartial i Q) (zoom c r)) := by
  have e : coordPartial i (coverQ Q a b c) = fun x => Real.exp a * coordPartial i (fun y => Q (zoom c y)) x :=
    funext fun x => coordPartial_coverQ Q a b c i x
  rw [e, coordPartial_const_mul, coordPartial2_zoom hQ]

theorem exp_stretch (c : ℝ) (r : Coord 2) : Real.exp (-2 * r 0) * Real.exp (-c) ^ 2 = Real.exp (-2 * zoom c r 0) := by
  rw [zoom_zero, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- **The first field equation of the cover** is that of the space-time at the stretched point. -/
theorem waveP_cover (a b : ℝ) (hP : ContDiffAt ℝ 2 P (zoom c r)) (hQ : ContDiffAt ℝ 2 Q (zoom c r)) :
    waveP (coverP P a c) (coverQ Q a b c) r = waveP P Q (zoom c r) := by
  have hQd : DifferentiableAt ℝ Q (zoom c r) := hQ.differentiableAt (by norm_num)
  have hED := exp_stretch c r
  have hA : Real.exp (2 * (P (zoom c r) - a)) * Real.exp a ^ 2 = Real.exp (2 * P (zoom c r)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  unfold waveP
  rw [coordPartial2_coverP a hP 0, coordPartial2_coverP a hP 1, coordPartial1_coverQ a b hQd 0, coordPartial1_coverQ a b hQd 1]
  simp only [dil_zero, dil_one, coverP]
  linear_combination
    (-(coordPartial 1 (coordPartial 1 P) (zoom c r)) + coordPartial 1 Q (zoom c r) ^ 2 * Real.exp (2 * P (zoom c r))) * hED +
      (-(coordPartial 0 Q (zoom c r) ^ 2) + coordPartial 1 Q (zoom c r) ^ 2 * Real.exp (-2 * r 0) * Real.exp (-c) ^ 2) * hA

/-- **The second field equation of the cover** is `e^a` times that of the space-time at the stretched point. -/
theorem waveQ_cover (a b : ℝ) (hP : ContDiffAt ℝ 2 P (zoom c r)) (hQ : ContDiffAt ℝ 2 Q (zoom c r)) :
    waveQ (coverP P a c) (coverQ Q a b c) r = Real.exp a * waveQ P Q (zoom c r) := by
  have hPd : DifferentiableAt ℝ P (zoom c r) := hP.differentiableAt (by norm_num)
  have hQd : DifferentiableAt ℝ Q (zoom c r) := hQ.differentiableAt (by norm_num)
  have hED := exp_stretch c r
  unfold waveQ
  rw [coordPartial2_coverQ a b hQ 0, coordPartial2_coverQ a b hQ 1, coordPartial1_coverP a hPd 0, coordPartial1_coverP a hPd 1,
    coordPartial1_coverQ a b hQd 0, coordPartial1_coverQ a b hQd 1]
  simp only [dil_zero, dil_one]
  linear_combination
    (-(Real.exp a * coordPartial 1 (coordPartial 1 Q) (zoom c r)) -
      2 * Real.exp a * coordPartial 1 P (zoom c r) * coordPartial 1 Q (zoom c r)) * hED

/-- **The cover of a Gowdy solution is a Gowdy solution**: earlier by `c`, on a circle `e^c` times longer. -/
theorem cover_isGowdySolution {T0 ℓ : ℝ} (h : IsGowdySolution P Q T0 ℓ) (a b c : ℝ) :
    IsGowdySolution (coverP P a c) (coverQ Q a b c) (T0 - c) (Real.exp c * ℓ) where
  pos := mul_pos (Real.exp_pos c) h.pos
  smP r hr := ((h.smP _ (mem_late_zoom hr)).comp r (contDiff_zoom c).contDiffAt).sub contDiffAt_const
  smQ r hr := (contDiffAt_const.mul ((h.smQ _ (mem_late_zoom hr)).comp r (contDiff_zoom c).contDiffAt)).add contDiffAt_const
  perP t x ht := by
    have e1 : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
    have e : Real.exp (-c) * (x + Real.exp c * ℓ) = Real.exp (-c) * x + ℓ := by linear_combination ℓ * e1
    show P (zoom c (pt t (x + Real.exp c * ℓ))) - a = P (zoom c (pt t x)) - a
    rw [zoom_pt, zoom_pt, e, h.perP (t + c) (Real.exp (-c) * x) (by linarith)]
  perQ t x ht := by
    have e1 : Real.exp (-c) * Real.exp c = 1 := by rw [← Real.exp_add]; simp
    have e : Real.exp (-c) * (x + Real.exp c * ℓ) = Real.exp (-c) * x + ℓ := by linear_combination ℓ * e1
    show Real.exp a * Q (zoom c (pt t (x + Real.exp c * ℓ))) + b = Real.exp a * Q (zoom c (pt t x)) + b
    rw [zoom_pt, zoom_pt, e, h.perQ (t + c) (Real.exp (-c) * x) (by linarith)]
  eqs r hr := by
    have hz := mem_late_zoom hr
    have l23 : (2 : WithTop ℕ∞) ≤ 3 := by norm_num
    have hP2 : ContDiffAt ℝ 2 P (zoom c r) := (h.smP _ hz).of_le l23
    have hQ2 : ContDiffAt ℝ 2 Q (zoom c r) := (h.smQ _ hz).of_le l23
    obtain ⟨e1, e2⟩ := h.eqs _ hz
    exact ⟨by rw [waveP_cover a b hP2 hQ2, e1], by rw [waveQ_cover a b hP2 hQ2, e2, mul_zero]⟩

/-! ## 3. The Hecke operator at `p` -/

/-- **The `p + 1` covers of degree `p` of a Gowdy solution are Gowdy solutions**, one touch time `log p` earlier, on a circle `p` times
longer: the cover with shape `p z`, and the covers with shapes `(z + j)/p`. -/
theorem hecke_covers {T0 ℓ : ℝ} (h : IsGowdySolution P Q T0 ℓ) {p : ℕ} (hp : p.Prime) :
    IsGowdySolution (coverP P (Real.log p) (Real.log p)) (coverQ Q (Real.log p) 0 (Real.log p)) (T0 - Real.log p) (p * ℓ) ∧
      ∀ j : ℕ, IsGowdySolution (coverP P (-Real.log p) (Real.log p)) (coverQ Q (-Real.log p) ((j : ℝ) / p) (Real.log p))
        (T0 - Real.log p) (p * ℓ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine ⟨?_, fun j => ?_⟩
  · have := cover_isGowdySolution h (Real.log p) 0 (Real.log p)
    rwa [Real.exp_log hp0] at this
  · have := cover_isGowdySolution h (-Real.log p) ((j : ℝ) / p) (Real.log p)
    rwa [Real.exp_log hp0] at this

/-- **The Hecke equation is the sum over the covers.** For an odd Hecke wave `ψ` of the table and any fields `P`, `Q`: the sum of `ψ`
over the shapes at `(τ, θ)` of the `p + 1` covers of degree `p` is `λ_p` times `ψ` at the shape of the space-time one touch time later,
at `(τ + log p, θ/p)`. -/
theorem cover_hecke {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) {p : ℕ} (hp : p.Prime) (P Q : Coord 2 → ℝ)
    (r : Coord 2) :
    ψ ((gowdyPt (coverP P (Real.log p) (Real.log p)) (coverQ Q (Real.log p) 0 (Real.log p)) r : ℍ) : ℂ) +
        ∑ j ∈ Finset.range p,
          ψ ((gowdyPt (coverP P (-Real.log p) (Real.log p)) (coverQ Q (-Real.log p) ((j : ℝ) / p) (Real.log p)) r : ℍ) : ℂ) =
      lam p * ψ ((gowdyPt P Q (zoom (Real.log p) r) : ℍ) : ℂ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [← h.hecke p hp (gowdyPt P Q (zoom (Real.log p) r))]
  congr 1
  · rw [gowdyPt_cover, Real.exp_log hp0]
    congr 1
    simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [gowdyPt_cover, Real.exp_neg, Real.exp_log hp0]
    congr 1
    push_cast
    ring

end RH.GravityLaw.HoleLattice
