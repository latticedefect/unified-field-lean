import Vendor.Whole.Dec29.GhysLink.View
import Vendor.Whole.Dec29.EraKnot.LogDelta
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-!
# The space of lattices on the three-sphere

Tom, 2026-12-29: "Prove Ghys's step".

* A lattice with a basis is a pair `(τ, λ)`: the ratio `τ` in the upper half plane and a logarithm `λ` of the second basis vector. `zz = e^{−4λ} E₄(τ)`, `ww = e^{−6λ} E₆(τ)`.
* `pt z w`: the point of the three-sphere on the curve `ρ ↦ (ρ² z, ρ³ w)`, that is the lattice up to its size. `knot u`: the trefoil, from `(e^{2iu}, e^{3iu})`. **`pt_off_knot`**: if the cube of `z` is not the square of `w` the point is not on the knot.
* `Om (τ, λ)`: the point of a lattice. **`Om_off`**: never on the knot, because the discriminant is not zero. `Om_T`, `Om_S`: it does not depend on the basis. `Om_smooth`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GhysLink

open Set MeasureTheory Filter Topology Matrix RH.HopfLink
open scoped UpperHalfPlane

/-! ## 1. The sphere, the size taken out -/

/-- Homogeneous of degree twelve under `(ρ² z, ρ³ w)`. -/
def nn (z w : ℂ) : ℝ := (Complex.normSq z ^ 3 + Complex.normSq w ^ 2) / 2

def lift4 (z w : ℂ) : V4 := ![z.re, z.im, nn z w ^ (-(1 / 12) : ℝ) * w.re, nn z w ^ (-(1 / 12) : ℝ) * w.im]

/-- The point of the three-sphere. -/
def pt (z w : ℂ) : V4 := norm4 (lift4 z w)

/-- The trefoil. -/
def knot (u : ℝ) : V4 := ![Real.cos (2 * u) / √2, Real.sin (2 * u) / √2, Real.cos (3 * u) / √2, Real.sin (3 * u) / √2]

theorem nn_pos {z w : ℂ} (h : z ≠ 0 ∨ w ≠ 0) : 0 < nn z w := by
  have a := Complex.normSq_nonneg z
  have b := Complex.normSq_nonneg w
  rcases h with h | h
  · have := Complex.normSq_pos.2 h; unfold nn; positivity
  · have := Complex.normSq_pos.2 h; unfold nn; positivity

theorem lift4_ne {z w : ℂ} (h : z ≠ 0 ∨ w ≠ 0) : lift4 z w ≠ 0 := fun e => by
  have m := Real.rpow_pos_of_pos (nn_pos h) (-(1 / 12))
  have e0 := congrFun e 0; have e1 := congrFun e 1; have e2 := congrFun e 2; have e3 := congrFun e 3
  simp only [lift4, cons_val_zero, cons_val_one, cons_val, Pi.zero_apply] at e0 e1 e2 e3
  rcases h with h | h
  · exact h (Complex.ext e0 e1)
  · exact h (Complex.ext ((mul_eq_zero.1 e2).resolve_left m.ne') ((mul_eq_zero.1 e3).resolve_left m.ne'))

theorem pt_unit {z w : ℂ} (h : z ≠ 0 ∨ w ≠ 0) : pt z w ⬝ᵥ pt z w = 1 := norm4_unit (lift4_ne h)

theorem knot_unit (u : ℝ) : knot u ⬝ᵥ knot u = 1 := by
  have s : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [unit_iff]
  simp only [knot, cons_val_zero, cons_val_one, cons_val, div_pow, s]
  linarith [Real.sin_sq_add_cos_sq (2 * u), Real.sin_sq_add_cos_sq (3 * u)]

/-- **Off the curve `cube = square` the point is not on the knot.** -/
theorem pt_off_knot {z w : ℂ} (h : z ≠ 0 ∨ w ≠ 0) (off : z ^ 3 ≠ w ^ 2) (u : ℝ) : pt z w ≠ knot u := fun e => by
  have n0 := nn_pos h
  set m := nn z w ^ (-(1 / 12) : ℝ) with hm
  have m0 : 0 < m := Real.rpow_pos_of_pos n0 _
  have m12 : m⁻¹ ^ 12 = nn z w := by
    rw [hm, ← Real.rpow_neg n0.le, ← Real.rpow_natCast, ← Real.rpow_mul n0.le]; norm_num
  have l0 : lift4 z w ⬝ᵥ lift4 z w > 0 := by
    have := d4_pos (lift4_ne h)
    rw [unit_iff]; simpa [d4] using this
  -- the size
  set μ := √(lift4 z w ⬝ᵥ lift4 z w) / √2 with hμ
  have μ0 : 0 < μ := div_pos (Real.sqrt_pos.2 l0) (Real.sqrt_pos.2 two_pos)
  have s0 := (Real.sqrt_pos.2 l0).ne'
  have k : ∀ i, lift4 z w i = μ * (√2 * knot u i) := fun i => by
    have := congrFun e i
    rw [pt, norm4, Pi.smul_apply, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ s0] at this
    rw [this, hμ]; field_simp
  have s2 : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have k0 := k 0; have k1 := k 1; have k2 := k 2; have k3 := k 3
  simp only [lift4, knot, cons_val_zero, cons_val_one, cons_val, mul_div_cancel₀ _ s2, ← hm] at k0 k1 k2 k3
  have hz : z = μ * Complex.exp (Complex.I * u) ^ 2 := by
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.I * u) = ((2 * u : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, k0, k1] <;> ring
  have hw : w = (μ * m⁻¹ : ℝ) * Complex.exp (Complex.I * u) ^ 3 := by
    rw [← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (Complex.I * u) = ((3 * u : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have a : w.re = μ * m⁻¹ * Real.cos (3 * u) := by field_simp; linarith
    have b : w.im = μ * m⁻¹ * Real.sin (3 * u) := by field_simp; linarith
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, a, b] <;> ring
  -- its size is the weight one expects
  have ne : Complex.normSq (Complex.exp (Complex.I * u)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]
  have nz : Complex.normSq z = μ ^ 2 := by rw [hz, map_mul, map_pow, ne, Complex.normSq_ofReal]; ring
  have nw : Complex.normSq w = (μ * m⁻¹) ^ 2 := by rw [hw, map_mul, map_pow, ne, Complex.normSq_ofReal]; ring
  set r := m⁻¹ with hr
  have r0 : 0 < r := inv_pos.2 m0
  rw [nn, nz, nw] at m12
  have key : μ = r ^ 2 := by
    have q : 2 * r ^ 12 = μ ^ 4 * (μ ^ 2 + r ^ 4) := by linear_combination 2 * m12
    rcases lt_trichotomy μ (r ^ 2) with c | c | c
    · exfalso
      have c1 : μ ^ 4 < (r ^ 2) ^ 4 := pow_lt_pow_left₀ c μ0.le (by norm_num)
      have c2 : μ ^ 2 < (r ^ 2) ^ 2 := pow_lt_pow_left₀ c μ0.le (by norm_num)
      have : μ ^ 4 * (μ ^ 2 + r ^ 4) < (r ^ 2) ^ 4 * ((r ^ 2) ^ 2 + r ^ 4) := by gcongr
      nlinarith
    · exact c
    · exfalso
      have c0 : 0 < r ^ 2 := by positivity
      have c1 : (r ^ 2) ^ 4 < μ ^ 4 := pow_lt_pow_left₀ c c0.le (by norm_num)
      have c2 : (r ^ 2) ^ 2 < μ ^ 2 := pow_lt_pow_left₀ c c0.le (by norm_num)
      have : (r ^ 2) ^ 4 * ((r ^ 2) ^ 2 + r ^ 4) < μ ^ 4 * (μ ^ 2 + r ^ 4) := by gcongr
      nlinarith
  refine off ?_
  rw [hz, hw, key]; push_cast; ring

/-! ## 2. Lattices -/

/-- The space of bases: the ratio `τ` and a logarithm of the second vector. -/
abbrev Bas : Set (ℂ × ℂ) := {b | 0 < b.1.im}

theorem Bas_convex : Convex ℝ Bas := (convex_halfSpace_im_gt 0).linear_preimage (LinearMap.fst ℝ ℂ ℂ)

def e4 (τ : ℂ) : ℂ := ModularForm.E₄ (UpperHalfPlane.ofComplex τ)
def e6 (τ : ℂ) : ℂ := ModularForm.E₆ (UpperHalfPlane.ofComplex τ)

theorem e4_diff : DifferentiableOn ℂ e4 {z | 0 < z.im} := UpperHalfPlane.mdifferentiable_iff.1 (ModularFormClass.holo ModularForm.E₄)
theorem e6_diff : DifferentiableOn ℂ e6 {z | 0 < z.im} := UpperHalfPlane.mdifferentiable_iff.1 (ModularFormClass.holo ModularForm.E₆)

theorem e4_T (τ : ℂ) : e4 (τ + 1) = e4 τ := by
  have := SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄ (h := 1) (by simp)
  change ModularForm.E₄ (UpperHalfPlane.ofComplex (τ + 1)) = ModularForm.E₄ (UpperHalfPlane.ofComplex τ)
  simpa using this τ
theorem e6_T (τ : ℂ) : e6 (τ + 1) = e6 τ := by
  have := SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₆ (h := 1) (by simp)
  change ModularForm.E₆ (UpperHalfPlane.ofComplex (τ + 1)) = ModularForm.E₆ (UpperHalfPlane.ofComplex τ)
  simpa using this τ

theorem of_mk {τ : ℂ} (h : 0 < τ.im) : UpperHalfPlane.ofComplex τ = UpperHalfPlane.mk τ h := UpperHalfPlane.ofComplex_apply_of_im_pos h

theorem inv_pow_im {τ : ℂ} (h : 0 < τ.im) (n : ℕ) {a b : ℂ} (k : a * τ ^ (-(n : ℤ)) = b) : a = τ ^ n * b := by
  have t0 := EraKnot.ne_zero_of_im h
  rw [← k, _root_.zpow_neg, zpow_natCast]; field_simp

theorem e4_S {τ : ℂ} (h : 0 < τ.im) : e4 (-τ⁻¹) = τ ^ 4 * e4 τ := by
  have k := congrFun (SlashInvariantForm.slash_action_eqn ModularForm.E₄ (ModularGroup.S : GL (Fin 2) ℝ) ⟨ModularGroup.S, rfl⟩) (UpperHalfPlane.mk τ h)
  have k' := SlashInvariantForm.slash_S_apply ModularForm.E₄ 4 (UpperHalfPlane.mk τ h)
  rw [ModularForm.SL_slash, k] at k'
  rw [e4, e4, of_mk h, of_mk (EraKnot.neg_inv_im h)]
  refine inv_pow_im h 4 (Eq.trans ?_ k'.symm)
  congr 2; ext; simp [inv_neg]
theorem e6_S {τ : ℂ} (h : 0 < τ.im) : e6 (-τ⁻¹) = τ ^ 6 * e6 τ := by
  have k := congrFun (SlashInvariantForm.slash_action_eqn ModularForm.E₆ (ModularGroup.S : GL (Fin 2) ℝ) ⟨ModularGroup.S, rfl⟩) (UpperHalfPlane.mk τ h)
  have k' := SlashInvariantForm.slash_S_apply ModularForm.E₆ 6 (UpperHalfPlane.mk τ h)
  rw [ModularForm.SL_slash, k] at k'
  rw [e6, e6, of_mk h, of_mk (EraKnot.neg_inv_im h)]
  refine inv_pow_im h 6 (Eq.trans ?_ k'.symm)
  congr 2; ext; simp [inv_neg]

/-- `E₄³ ≠ E₆²`: the discriminant is not zero. -/
theorem e46 {τ : ℂ} (h : 0 < τ.im) : e4 τ ^ 3 ≠ e6 τ ^ 2 := fun e => by
  have k := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.mk τ h)
  rw [e4, e6, of_mk h] at e
  rw [e, sub_self, zero_div] at k
  exact ModularForm.discriminant_ne_zero _ k

/-- The invariants of the lattice. -/
def zz (b : ℂ × ℂ) : ℂ := Complex.exp (-4 * b.2) * e4 b.1
def ww (b : ℂ × ℂ) : ℂ := Complex.exp (-6 * b.2) * e6 b.1

theorem zw_off {b : ℂ × ℂ} (h : b ∈ Bas) : zz b ^ 3 ≠ ww b ^ 2 := fun e => by
  rw [zz, ww, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, show ((3 : ℕ) : ℂ) * (-4 * b.2) = ((2 : ℕ) : ℂ) * (-6 * b.2) by push_cast; ring] at e
  exact e46 h (mul_left_cancel₀ (Complex.exp_ne_zero _) e)

theorem zw_ne {b : ℂ × ℂ} (h : b ∈ Bas) : zz b ≠ 0 ∨ ww b ≠ 0 := by
  by_contra k
  push Not at k
  exact zw_off h (by rw [k.1, k.2]; ring)

/-- The lattice on the three-sphere. -/
def Om (b : ℂ × ℂ) : V4 := pt (zz b) (ww b)

theorem Om_unit {b : ℂ × ℂ} (h : b ∈ Bas) : Om b ⬝ᵥ Om b = 1 := pt_unit (zw_ne h)
/-- **A lattice is never on the knot.** -/
theorem Om_off {b : ℂ × ℂ} (h : b ∈ Bas) (u : ℝ) : Om b ≠ knot u := pt_off_knot (zw_ne h) (zw_off h) u

/-- The two changes of basis. -/
def sT (b : ℂ × ℂ) : ℂ × ℂ := (b.1 + 1, b.2)
def sS (b : ℂ × ℂ) : ℂ × ℂ := (-b.1⁻¹, b.2 + Complex.log b.1)

theorem sT_mem {b : ℂ × ℂ} (h : b ∈ Bas) : sT b ∈ Bas := by change 0 < (b.1 + 1).im; simpa using h
theorem sS_mem {b : ℂ × ℂ} (h : b ∈ Bas) : sS b ∈ Bas := EraKnot.neg_inv_im h

theorem Om_T (b : ℂ × ℂ) : Om (sT b) = Om b := by simp only [Om, zz, ww, sT, e4_T, e6_T]
theorem Om_S {b : ℂ × ℂ} (h : b ∈ Bas) : Om (sS b) = Om b := by
  have h' : 0 < b.1.im := h
  have t0 := EraKnot.ne_zero_of_im h'
  have a : zz (sS b) = zz b := by
    simp only [zz, sS]
    rw [e4_S h', mul_add, Complex.exp_add, show -4 * Complex.log b.1 = -(((4 : ℕ) : ℂ) * Complex.log b.1) by push_cast; ring, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log t0]
    field_simp
  have c : ww (sS b) = ww b := by
    simp only [ww, sS]
    rw [e6_S h', mul_add, Complex.exp_add, show -6 * Complex.log b.1 = -(((6 : ℕ) : ℂ) * Complex.log b.1) by push_cast; ring, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_log t0]
    field_simp
  rw [Om, a, c, Om]

/-! ## 3. Smoothness -/

theorem norm4_smooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {n : WithTop ℕ∞} {f : A → V4} {x : A} (hf : ContDiffAt ℝ n f x) (h : f x ≠ 0) : ContDiffAt ℝ n (fun x => norm4 (f x)) x := by
  have c := fun i => contDiffAt_pi.1 hf i
  have p : 0 < f x ⬝ᵥ f x := by
    have := d4_pos h
    rw [unit_iff]; simpa [d4] using this
  have s : ContDiffAt ℝ n (fun x => f x ⬝ᵥ f x) x := by
    simp only [dotProduct, Fin.sum_univ_four]
    exact ((((c 0).mul (c 0)).add ((c 1).mul (c 1))).add ((c 2).mul (c 2))).add ((c 3).mul (c 3))
  exact ((s.sqrt p.ne').inv (Real.sqrt_pos.2 p).ne').smul hf

theorem lift4_smooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {n : WithTop ℕ∞} {z w : A → ℂ} {x : A} (hz : ContDiffAt ℝ n z x) (hw : ContDiffAt ℝ n w x) (h : z x ≠ 0 ∨ w x ≠ 0) : ContDiffAt ℝ n (fun x => lift4 (z x) (w x)) x := by
  have re : ∀ {f : A → ℂ}, ContDiffAt ℝ n f x → ContDiffAt ℝ n (fun x => (f x).re) x := fun hf => Complex.reCLM.contDiff.contDiffAt.comp x hf
  have im : ∀ {f : A → ℂ}, ContDiffAt ℝ n f x → ContDiffAt ℝ n (fun x => (f x).im) x := fun hf => Complex.imCLM.contDiff.contDiffAt.comp x hf
  have ns : ∀ {f : A → ℂ}, ContDiffAt ℝ n f x → ContDiffAt ℝ n (fun x => Complex.normSq (f x)) x := fun hf => by
    simp only [Complex.normSq_apply]; exact ((re hf).mul (re hf)).add ((im hf).mul (im hf))
  have m : ContDiffAt ℝ n (fun x => nn (z x) (w x) ^ (-(1 / 12) : ℝ)) x := ContDiffAt.rpow_const_of_ne (by unfold nn; exact (((ns hz).pow 3).add ((ns hw).pow 2)).div_const 2) (nn_pos h).ne'
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact re hz
  · exact im hz
  · exact m.mul (re hw)
  · exact m.mul (im hw)

theorem pt_smooth {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {n : WithTop ℕ∞} {z w : A → ℂ} {x : A} (hz : ContDiffAt ℝ n z x) (hw : ContDiffAt ℝ n w x) (h : z x ≠ 0 ∨ w x ≠ 0) : ContDiffAt ℝ n (fun x => pt (z x) (w x)) x :=
  norm4_smooth (lift4_smooth hz hw h) (lift4_ne h)

theorem hol_smooth {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hf : DifferentiableOn ℂ f s) {τ : ℂ} (h : τ ∈ s) (n : WithTop ℕ∞) : ContDiffAt ℝ n f τ := by
  have a : AnalyticAt ℂ f τ := hf.analyticAt (hs.mem_nhds h)
  exact (a.contDiffAt (n := n)).restrict_scalars ℝ

theorem Om_smooth {b : ℂ × ℂ} (h : b ∈ Bas) : ContDiffAt ℝ 2 Om b := by
  have o : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have ex : ∀ c : ℂ, ContDiffAt ℝ 2 (fun b : ℂ × ℂ => Complex.exp (c * b.2)) b := fun c => (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp b (contDiff_const.mul contDiff_snd).contDiffAt
  have e : ∀ {f : ℂ → ℂ}, DifferentiableOn ℂ f {z | 0 < z.im} → ContDiffAt ℝ 2 (fun b : ℂ × ℂ => f b.1) b := fun hf => ContDiffAt.comp b (hol_smooth o hf h 2) contDiffAt_fst
  exact pt_smooth ((ex (-4)).mul (e e4_diff)) ((ex (-6)).mul (e e6_diff)) (zw_ne h)

theorem sS_smooth {b : ℂ × ℂ} (h : b ∈ Bas) : ContDiffAt ℝ 2 sS b := by
  have t0 := EraKnot.ne_zero_of_im (show 0 < b.1.im from h)
  have i : ContDiffAt ℝ 2 (fun b : ℂ × ℂ => b.1⁻¹) b := ContDiffAt.comp b (g := fun z : ℂ => z⁻¹) ((contDiffAt_inv ℂ t0).restrict_scalars ℝ) contDiffAt_fst
  have l : ContDiffAt ℝ 2 (fun b : ℂ × ℂ => Complex.log b.1) b := ContDiffAt.comp b (g := Complex.log) ((Complex.contDiffAt_log (EraKnot.slit_of_im h)).restrict_scalars ℝ) contDiffAt_fst
  exact i.neg.prodMk (contDiffAt_snd.add l)

theorem sT_smooth (b : ℂ × ℂ) : ContDiffAt ℝ 2 sT b := ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffAt

theorem knot_loop : Loop knot where
  smooth := contDiff_pi.2 fun i => by
    fin_cases i
    · exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const _
    · exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _
    · exact (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).div_const _
    · exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _
  closed t := by
    have a : ∀ k : ℕ, Real.cos (k * (t + 2 * Real.pi)) = Real.cos (k * t) := fun k => by rw [mul_add]; exact Real.cos_add_nat_mul_two_pi _ k
    have b : ∀ k : ℕ, Real.sin (k * (t + 2 * Real.pi)) = Real.sin (k * t) := fun k => by rw [mul_add]; exact Real.sin_add_nat_mul_two_pi _ k
    have a2 := a 2; have a3 := a 3; have b2 := b 2; have b3 := b 3
    push_cast at a2 a3 b2 b3
    simp only [knot, a2, a3, b2, b3]
  unit := knot_unit

end RH.GhysLink
