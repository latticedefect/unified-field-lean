import Vendor.Whole.Dec28.RadiationEntropy.LightHands

/-!
# One hand of light is a steady flow of a fluid

Tom, 2027-01-01: "light seems to work like a vortex as well and vortex everywhere", "Write the Lean".

On the three-sphere a mode of light of one hand turns into itself: `curl V = ± n V` (`RH.RadiationEntropy.hand`). Read `V` as the velocity of a fluid. Its vorticity then lies along its velocity, and a fluid is pushed only across its vorticity.

* `cross`, `accel`, `half`, `tan`: the product across on the sphere, the acceleration `(V·∇)V`, the energy `|V|²/2`, and the part along the sphere.
* **`lamb`**: for every field along the sphere the acceleration is the gradient of `|V|²/2` and `curl V × V` (Lamb's identity, on the three-sphere).
* **`hand_steady`**: for one hand the second term is zero: a steady flow without friction, held by the pressure `−|V|²/2` (a Beltrami flow).
* `SphereFlow ν κ u p`: the Navier–Stokes equations on the sphere, with the friction `ν (κ u − curl curl u)`. There are two frictions in use on a curved space: `κ = 0` (Hodge's Laplacian) and `κ = 4` (the friction of the stresses, `κ` twice the Ricci curvature `2`).
* **`light_flow`**: light of one hand at the frequency `n` solves them for all time, with the amplitude `e^{−ν(n² − κ)t}`. **`same_field`**: the same field is light, `cos(nη) V`, and a fluid, `e^{−νn²t} V`. Nothing blows up.
* **`lowest_light_runs_forever`**: with the friction of the stresses the lowest light, the one along Hopf's circles, is not slowed at all: it turns the sphere as a whole.
* **`hands_push`**: two hands of the same frequency `n = 3` together are not steady: no pressure holds them. The circulation of their acceleration round a great circle is not zero.

**Triviality check.** `hand_steady` is `V × V = 0` once `lamb` is there. `lamb` uses no equation of light. What is not by construction is `hands_push`, and that the modes of light are all of the fields of one hand there are (`light_complete`, `light_count_hand`).

**Not here.** Blow-up: these are the flows that do not. That light in nature is a fluid. That every smooth flow is a sum of these; `light_complete` is about polynomials.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open MvPolynomial SpherePacking RH.RadiationEntropy

/-! ## 1. Lamb's identity on the sphere -/

/-- The product across, on the sphere: `∑ ε_{ijkm} xⱼ Aₖ B_m`. -/
def cross (A B : Fin 4 → Poly) (i : Fin 4) : Poly := ∑ j, ∑ k, ∑ m, (eps i j k m : Poly) * (X j * A k * B m)

/-- The acceleration of a fluid particle, `(V·∇)V`. -/
def accel (V : Fin 4 → Poly) (i : Fin 4) : Poly := ∑ j, V j * pderiv j (V i)

/-- The energy of motion, `|V|²/2`. -/
def half (V : Fin 4 → Poly) : Poly := C (1 / 2) * ∑ j, V j ^ 2

/-- The gradient. -/
def grad (p : Poly) (i : Fin 4) : Poly := pderiv i p

/-- The part along the sphere at `x`. -/
def tan (A : Fin 4 → Poly) (x : Fin 4 → ℝ) (i : Fin 4) : ℝ := eval x (A i) - x i * ∑ k, x k * eval x (A k)

theorem c_two : (C 2 : Poly) = 2 := map_ofNat C 2
theorem c_three : (C 3 : Poly) = 3 := map_ofNat C 3

theorem grad_half (V : Fin 4 → Poly) (i : Fin 4) : grad (half V) i = ∑ j, V j * pderiv i (V j) := by
  have h : (C (1 / 2) : Poly) * 2 = 1 := by rw [← c_two, ← map_mul]; norm_num
  simp only [grad, half, pderiv_C_mul, map_sum, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  linear_combination (V j * pderiv i (V j)) * h

theorem accel_sub (V : Fin 4 → Poly) (i : Fin 4) : accel V i - grad (half V) i = -∑ j, field V i j * V j := by
  rw [grad_half, accel, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [field]; ring

/-- **Lamb's identity on the three-sphere**, as an identity of polynomials: no equation of light is used. -/
theorem lamb {V : Fin 4 → Poly} (hV : radial V = 0) (i : Fin 4) :
    rsq * (accel V i - grad (half V) i) = cross (curl V) V i - X i * ∑ j, (∑ k, X k * field V k j) * V j := by
  rw [accel_sub]
  rw [radial_apply, Fin.sum_univ_four] at hV
  have hr : (rsq : Poly) = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 := by simp [rsq, radialPolynomial, Fin.sum_univ_four]
  have a := field_anti V
  have z : ∀ i, field V i i = 0 := fun i => by rw [field, sub_self]
  rw [hr]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross, curl_0, curl_1, curl_2, curl_3, cyc, Fin.sum_univ_four, eps, ord, Fin.isValue, Fin.reduceLT, Fin.reduceEq, if_true, if_false,
    lt_self_iff_false, z, a 1 0, a 2 0, a 3 0, a 2 1, a 3 1, a 3 2] <;> push_cast
  · linear_combination (X 1 * field V 0 1 + X 2 * field V 0 2 + X 3 * field V 0 3) * (-hV)
  · linear_combination (-(X 0 * field V 0 1) + X 2 * field V 1 2 + X 3 * field V 1 3) * (-hV)
  · linear_combination (-(X 0 * field V 0 2) - X 1 * field V 1 2 + X 3 * field V 2 3) * (-hV)
  · linear_combination (-(X 0 * field V 0 3) - X 1 * field V 1 3 - X 2 * field V 2 3) * (-hV)

theorem cross_radial (A B : Fin 4 → Poly) : ∑ i, X i * cross A B i = 0 := by
  simp only [cross, Fin.sum_univ_four, eps, ord, Fin.isValue, Fin.reduceLT, Fin.reduceEq, if_true, if_false, lt_self_iff_false]
  push_cast; ring

theorem eval_rsq {x : Fin 4 → ℝ} (hx : ∑ i, x i ^ 2 = 1) : eval x rsq = 1 := by simp [rsq, radialPolynomial, hx]

/-- **On the sphere**: along it, the acceleration is the gradient of the energy and the push across the vorticity. -/
theorem lamb_sphere {V : Fin 4 → Poly} (hV : radial V = 0) {x : Fin 4 → ℝ} (hx : ∑ i, x i ^ 2 = 1) (i : Fin 4) :
    tan (accel V) x i = tan (grad (half V)) x i + eval x (cross (curl V) V i) := by
  obtain ⟨e, he⟩ : ∃ e, e = eval x (∑ j, (∑ k, X k * field V k j) * V j) := ⟨_, rfl⟩
  have h : ∀ i, eval x (accel V i) = eval x (grad (half V) i) + eval x (cross (curl V) V i) - x i * e := fun i => by
    have h1 := congrArg (eval x) (lamb hV i)
    rw [map_mul, eval_rsq hx, one_mul, map_sub, map_sub, map_mul, eval_X, ← he] at h1
    linarith
  have c : ∑ k, x k * eval x (cross (curl V) V k) = 0 := by simpa using congrArg (eval x) (cross_radial (curl V) V)
  have s : ∑ k, x k * eval x (accel V k) = ∑ k, x k * eval x (grad (half V) k) - e := by
    have h2 : ∀ k, x k * eval x (accel V k) = x k * eval x (grad (half V) k) + x k * eval x (cross (curl V) V k) - x k ^ 2 * e := fun k => by rw [h k]; ring
    rw [Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_sub_distrib, Finset.sum_add_distrib, c, ← Finset.sum_mul, hx]; ring
  rw [tan, tan, h i, s]; ring

/-! ## 2. One hand is steady -/

theorem cross_self (c : ℝ) (V : Fin 4 → Poly) (i : Fin 4) : cross (c • V) V i = 0 := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross, Pi.smul_apply, smul_eq_C_mul, Fin.sum_univ_four, eps, ord, Fin.isValue, Fin.reduceLT, Fin.reduceEq, if_true, if_false,
    lt_self_iff_false] <;> push_cast <;> ring

/-- **Light of one hand is a steady flow**: its acceleration is the gradient of `|V|²/2`. -/
theorem hand_steady {l : ℕ} {s : ℝ} {V : Fin 4 → Poly} (hV : V ∈ hand l s) {x : Fin 4 → ℝ} (hx : ∑ i, x i ^ 2 = 1) (i : Fin 4) :
    tan (accel V) x i = tan (grad (half V)) x i := by
  obtain ⟨h1, h2⟩ := mem_hand.1 hV
  rw [lamb_sphere h1.2.1 hx, h2, cross_self, map_zero, add_zero]

/-- **The Navier–Stokes equations on the three-sphere** for polynomial velocities `u t` and pressures `p t`: along the sphere, without sources, and
`∂ₜu + (u·∇)u = −∇p + ν (κ u − curl curl u)`. For `x · u = 0` the divergence of four-space is that of the sphere. -/
structure SphereFlow (ν κ : ℝ) (u : ℝ → Fin 4 → Poly) (p : ℝ → Poly) : Prop where
  along : ∀ t, radial (u t) = 0
  no_source : ∀ t, divg (u t) = 0
  momentum : ∀ t (x : Fin 4 → ℝ), ∑ i, x i ^ 2 = 1 → ∀ i,
    HasDerivAt (fun τ => eval x (u τ i)) (-tan (accel (u t)) x i - tan (grad (p t)) x i + ν * (κ * eval x (u t i) - eval x (curl (curl (u t)) i))) t

theorem tan_neg (p : Poly) (x : Fin 4 → ℝ) (i : Fin 4) : tan (grad (-p)) x i = -tan (grad p) x i := by
  simp only [tan, grad, map_neg, mul_neg, Finset.sum_neg_distrib]; ring

/-- **Light of one hand solves the Navier–Stokes equations for all time**, and only fades. -/
theorem light_flow {l : ℕ} {s : ℝ} {V : Fin 4 → Poly} (hV : V ∈ hand l s) (ν κ : ℝ) :
    SphereFlow ν κ (fun t => Real.exp (-(ν * (((l : ℝ) + 1) ^ 2 - κ) * t)) • V) fun t => -half (Real.exp (-(ν * (((l : ℝ) + 1) ^ 2 - κ) * t)) • V) := by
  have hm : ∀ t : ℝ, Real.exp (-(ν * (((l : ℝ) + 1) ^ 2 - κ) * t)) • V ∈ hand l s := fun t => Submodule.smul_mem _ _ hV
  have hl : ∀ t : ℝ, Real.exp (-(ν * (((l : ℝ) + 1) ^ 2 - κ) * t)) • V ∈ lightModes l := fun t => (mem_hand.1 (hm t)).1
  refine ⟨fun t => (hl t).2.1, fun t => (mem_lightModes_iff.1 (hl t)).2.2, fun t x hx i => ?_⟩
  rw [hand_steady (hm t) hx, tan_neg, curl_curl (hl t)]
  have d : HasDerivAt (fun τ => Real.exp (-(ν * (((l : ℝ) + 1) ^ 2 - κ) * τ))) (Real.exp (-(ν * (((l : ℝ) + 1) ^ 2 - κ) * t)) * -(ν * (((l : ℝ) + 1) ^ 2 - κ))) t := by
    have := (((hasDerivAt_id t).const_mul (ν * (((l : ℝ) + 1) ^ 2 - κ))).neg).exp
    simpa using this
  have e : (fun τ : ℝ => eval x ((Real.exp (-(ν * (((l : ℝ) + 1) ^ 2 - κ) * τ)) • V) i)) = fun τ => Real.exp (-(ν * (((l : ℝ) + 1) ^ 2 - κ) * τ)) * eval x (V i) := by
    funext τ; rw [Pi.smul_apply, smul_eval]
  rw [e]
  refine (d.mul_const (eval x (V i))).congr_deriv ?_
  simp only [Pi.smul_apply, smul_eval]; ring

/-- **One field, light and fluid**: `cos(nη) V` is a wave of light, and `e^{−νn²t} V` is a flow of a fluid with the friction `ν`. -/
theorem same_field {l : ℕ} {s : ℝ} {V : Fin 4 → Poly} (hV : V ∈ hand l s) (h0 : V ≠ 0) (ν : ℝ) :
    (∀ η : ℝ, deriv (deriv fun η : ℝ => Real.cos (((l : ℝ) + 1) * η)) η • V = -(Real.cos (((l : ℝ) + 1) * η) • curl (curl V))) ∧
      SphereFlow ν 0 (fun t => Real.exp (-(ν * (((l : ℝ) + 1) ^ 2 - 0) * t)) • V) fun t => -half (Real.exp (-(ν * (((l : ℝ) + 1) ^ 2 - 0) * t)) • V) :=
  ⟨(light_wave_iff (mem_hand.1 hV).1 h0 _).2 rfl, light_flow hV ν 0⟩

/-- **The lowest light is not slowed by the friction of the stresses**: for `n = 2` and `κ = 4` the flow stands as it is, whatever `ν`. -/
theorem lowest_light_runs_forever {s : ℝ} {V : Fin 4 → Poly} (hV : V ∈ hand 1 s) (ν : ℝ) : SphereFlow ν 4 (fun _ => V) fun _ => -half V := by
  have h := light_flow hV ν 4
  have e : ∀ t : ℝ, Real.exp (-(ν * (((1 : ℕ) + 1 : ℝ) ^ 2 - 4) * t)) = 1 := fun t => by
    rw [show -(ν * (((1 : ℕ) + 1 : ℝ) ^ 2 - 4) * t) = 0 by push_cast; ring, Real.exp_zero]
  simpa only [e, one_smul] using h

/-- It is not empty: the field along Hopf's circles, in either hand. -/
theorem hopf_runs_forever {M : Matrix (Fin 4) (Fin 4) ℝ} (h : ∀ i j, M i j = -M j i) {s : ℝ} (h1 : M 2 3 = -(s * M 0 1)) (h2 : M 3 1 = -(s * M 0 2)) (h3 : M 1 2 = -(s * M 0 3)) (hs : s * s = 1) (ν : ℝ) :
    SphereFlow ν 4 (fun _ => linField M) fun _ => -half (linField M) :=
  lowest_light_runs_forever (s := s) (mem_hand.2 ⟨hopf_light h, by rw [hopf_hand h h1 h2 h3 hs]; norm_num⟩) ν

/-! ## 3. Two hands push each other -/

/-- A mode of the left hand, `n = 3`. -/
def leftThree : Fin 4 → Poly := ![-(X 0 * X 2) - X 1 * X 3, -(X 0 * X 3) + X 1 * X 2, X 0 ^ 2 - X 1 ^ 2, 2 * (X 0 * X 1)]

/-- A mode of the right hand, `n = 3`. -/
def rightThree : Fin 4 → Poly := ![-(X 0 * X 1) - X 2 * X 3, X 0 ^ 2 - X 2 ^ 2, -(X 0 * X 3) + X 1 * X 2, 2 * (X 0 * X 2)]

theorem pd_two (i : Fin 4) : pderiv i (2 : Poly) = 0 := by rw [← c_two, pderiv_C]

theorem quad_light {V : Fin 4 → Poly} (h : ∀ i, (V i).IsHomogeneous 2) (hr : radial V = 0) {c : ℝ} (hm : ∀ j, ∑ i, pderiv i (field V i j) = 0) (hc : curl V = c • V) {s : ℝ} (hs : c = s * (((2 : ℕ) : ℝ) + 1)) : V ∈ hand 2 s :=
  mem_hand.2 ⟨⟨h, hr, hm⟩, by rw [hc, hs]⟩

theorem homX (i j : Fin 4) : (X i * X j : Poly).IsHomogeneous 2 := (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ j)
theorem homX2 (i : Fin 4) : (X i ^ 2 : Poly).IsHomogeneous 2 := by simpa using (isHomogeneous_X ℝ i).pow 2
theorem hom2 (i j : Fin 4) : (2 * (X i * X j) : Poly).IsHomogeneous 2 := by rw [← c_two]; simpa using (isHomogeneous_C (Fin 4) (2 : ℝ)).mul (homX i j)

theorem leftThree_mem : leftThree ∈ hand 2 1 := by
  refine quad_light (c := 3) (fun i => ?_) ?_ (fun j => ?_) ?_ (by norm_num)
  · fin_cases i
    exacts [(homX 0 2).neg.sub (homX 1 3), (homX 0 3).neg.add (homX 1 2), (homX2 0).sub (homX2 1), hom2 0 1]
  · rw [radial_apply, Fin.sum_univ_four]; simp [leftThree]; ring
  · fin_cases j <;> simp [Fin.sum_univ_four, field, leftThree, pd_X, pd_two, Derivation.leibniz_pow] <;> ring
  · have h3 : ∀ p : Poly, (3 : ℝ) • p = 3 * p := fun p => by rw [smul_eq_C_mul, c_three]
    funext i; rw [Pi.smul_apply, h3]
    fin_cases i <;> simp [curl_0, curl_1, curl_2, curl_3, cyc, field, leftThree, pd_X, pd_two, Derivation.leibniz_pow] <;> ring

theorem rightThree_mem : rightThree ∈ hand 2 (-1) := by
  refine quad_light (c := -3) (fun i => ?_) ?_ (fun j => ?_) ?_ (by norm_num)
  · fin_cases i
    exacts [(homX 0 1).neg.sub (homX 2 3), (homX2 0).sub (homX2 2), (homX 0 3).neg.add (homX 1 2), hom2 0 2]
  · rw [radial_apply, Fin.sum_univ_four]; simp [rightThree]; ring
  · fin_cases j <;> simp [Fin.sum_univ_four, field, rightThree, pd_X, pd_two, Derivation.leibniz_pow] <;> ring
  · have h3 : ∀ p : Poly, (-3 : ℝ) • p = -3 * p := fun p => by rw [smul_eq_C_mul, map_neg, c_three]
    funext i; rw [Pi.smul_apply, h3]
    fin_cases i <;> simp [curl_0, curl_1, curl_2, curl_3, cyc, field, rightThree, pd_X, pd_two, Derivation.leibniz_pow] <;> ring

/-- The great circle through the first and the last direction, and its velocity. -/
def ring03 (t : ℝ) : Fin 4 → ℝ := ![Real.cos t, 0, 0, Real.sin t]
def ring03' (t : ℝ) : Fin 4 → ℝ := ![-Real.sin t, 0, 0, Real.cos t]

/-- **Two hands of one frequency push each other, and no pressure holds them.** For the two modes above together there is no differentiable function whose slope along the sphere is the acceleration. -/
theorem hands_push : ¬ ∃ q : (Fin 4 → ℝ) → ℝ, Differentiable ℝ q ∧ ∀ x w : Fin 4 → ℝ, ∑ i, x i ^ 2 = 1 → ∑ i, x i * w i = 0 →
    ∑ i, w i * eval x (accel (leftThree + rightThree) i) = fderiv ℝ q x w := by
  rintro ⟨q, hq, h⟩
  have hd : ∀ t, HasDerivAt ring03 (ring03' t) t := fun t => hasDerivAt_pi.2 fun i => by
    fin_cases i
    exacts [Real.hasDerivAt_cos t, hasDerivAt_const t 0, hasDerivAt_const t 0, Real.hasDerivAt_sin t]
  have hw : ∀ t, ∑ i, ring03' t i * eval (ring03 t) (accel (leftThree + rightThree) i) = -2 * Real.sin t * Real.cos t + 4 * Real.cos t ^ 4 := fun t => by
    have hc := Real.sin_sq_add_cos_sq t
    simp [Fin.sum_univ_four, accel, leftThree, rightThree, ring03, ring03', pd_X, pd_two, Derivation.leibniz_pow]
    linear_combination (-2 * Real.sin t * Real.cos t) * hc
  have hs : ∀ t, ∑ i, ring03 t i ^ 2 = 1 := fun t => by simp [Fin.sum_univ_four, ring03]
  have ho : ∀ t, ∑ i, ring03 t i * ring03' t i = 0 := fun t => by simp [Fin.sum_univ_four, ring03, ring03']; ring
  have hg : ∀ t, HasDerivAt (fun t => q (ring03 t)) (-2 * Real.sin t * Real.cos t + 4 * Real.cos t ^ 4) t := fun t => by
    rw [← hw t, h _ _ (hs t) (ho t)]
    exact (hq (ring03 t)).hasFDerivAt.comp_hasDerivAt t (hd t)
  have hF : ∀ t, HasDerivAt (fun t : ℝ => Real.cos t ^ 2 + (3 / 2 * t + Real.sin (2 * t) + Real.sin (4 * t) / 8)) (-2 * Real.sin t * Real.cos t + 4 * Real.cos t ^ 4) t := fun t => by
    have a := (Real.hasDerivAt_cos t).pow 2
    have b := ((hasDerivAt_id t).const_mul (2 : ℝ)).sin
    have c := (((hasDerivAt_id t).const_mul (4 : ℝ)).sin).div_const 8
    have d := (hasDerivAt_id t).const_mul (3 / 2 : ℝ)
    refine (a.add ((d.add b).add c)).congr_deriv ?_
    have e2 := Real.cos_two_mul t
    have e4 : Real.cos (4 * t) = 2 * Real.cos (2 * t) ^ 2 - 1 := by rw [← Real.cos_two_mul]; ring_nf
    simp only [id_eq]
    rw [e4, e2]; push_cast; ring
  have hk := is_const_of_deriv_eq_zero (f := fun t => q (ring03 t) - (Real.cos t ^ 2 + (3 / 2 * t + Real.sin (2 * t) + Real.sin (4 * t) / 8)))
    (fun t => ((hg t).sub (hF t)).differentiableAt) (fun t => (((hg t).sub (hF t)).congr_deriv (sub_self _)).deriv) (2 * Real.pi) 0
  have e1 : ring03 (2 * Real.pi) = ring03 0 := by simp [ring03]
  have s2 : Real.sin (2 * (2 * Real.pi)) = 0 := by have := Real.sin_nat_mul_pi 4; push_cast at this; rw [← this]; ring_nf
  have s4 : Real.sin (4 * (2 * Real.pi)) = 0 := by have := Real.sin_nat_mul_pi 8; push_cast at this; rw [← this]; ring_nf
  simp only [e1, s2, s4, Real.cos_two_pi, Real.cos_zero, mul_zero, Real.sin_zero] at hk
  have := Real.pi_pos
  linarith

end RH.LightVortex

end
