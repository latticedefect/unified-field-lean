import Vendor.Whole.Dec24.GravityLaw.KerrMirror
import Vendor.Whole.Dec24.GravityLaw.KerrVelocity
import Vendor.Whole.Dec24.GravityLaw.Gowdy.Energy

/-!
# The energy density of the rotating hole's Gowdy metric, in closed form, and its two conserved charge densities

First of the `Thermo*` files: the thermodynamics of the rotating hole read off its Gowdy metric.

**Used by name.** The hole's fields `kerrP`, `kerrQ`, `kerrLam`, `kerrW`, the chart `rK`, `cK`, `uK`, `thK`, `al`, `be`, `wedge`, `trig`,
`partials`, `kerr_interior_fieldEquations` (`Vendor/Whole/Dec24/GravityLaw/KerrInterior.lean`); the inner wedge as the outer wedge of mass
`−M`: `kerrPin_eq`, `kerrQin_eq`, `kerrLamIn_eq`, `kerr_inner_fieldEquations`, `sig_pos_neg`, `gff_pos_neg` (`KerrMirror.lean`);
`LambdaEquations`, `density` (`Gowdy/Ricci.lean`), `gradient` (`Gowdy/Energy.lean`).

**New here.**
* `HoleEnd m a k`: what the proofs use of a wedge. `HoleEnd.outer`: the wedge at the outer horizon is `HoleEnd M a k`; `HoleEnd.inner`: the wedge
  at the inner horizon is `HoleEnd (−M) a k` (`a ≠ 0`). Every statement below is for both.
* `chart_partials`: the four partial derivatives of the chart in `x = cos u = (r − m)/k`, `c = cos θ`.
* **`lam_tau_closed`**, `lam_Z_closed`: `λ_τ` and `λ_Z` in closed form.
* **`gradient_closed`**: the coupling part `e^(−2τ)(P_Z² + e^(2P) Q_Z²)` of the energy density in closed form; it is a multiple of `m² cos² θ`.
* **`spin_potential`**: `e^(2P) Q_τ = ∂_Z T`, `T = 2 m a ((3c − c³) + a² c (1 − c²)²/Σ)`.
* **`mass_potential`**: `1 + P_τ − e^(2P) Q Q_τ = ∂_Z X`, `X = 2 m c (r² + a²)/Σ`.

**Triviality check.** The closed forms are computations on Kerr's metric and use it: for another solution of the Gowdy equations they are false.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.RootIILimit

open Real Filter Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Gowdy RH.GravityLaw.KerrInterior
open scoped Topology

variable {m a k : ℝ} {q : Coord 2}

/-! ## 1. The two ends of the hole -/

/-- What is used of a wedge of the hole. `m = M` is the wedge at the outer horizon, `m = −M` the wedge at the inner one. -/
structure HoleEnd (m a k : ℝ) : Prop where
  hk : 0 < k
  hkm : k ^ 2 = m ^ 2 - a ^ 2
  hm : m ≠ 0
  /-- the radius of the horizon is not `0` -/
  hr : m + k ≠ 0
  sig : ∀ q ∈ wedge k, 0 < rK m k q ^ 2 + a ^ 2 * cK k q ^ 2
  gff : ∀ q ∈ wedge k, 0 < gff m a (rK m k q) (cK k q)
  field : FieldEquations (kerrP m a k) (kerrQ m a k) (wedge k)
  lam : LambdaEquations (kerrP m a k) (kerrQ m a k) (kerrLam m a k) (wedge k)

/-- **The wedge at the outer horizon.** -/
theorem HoleEnd.outer {M : ℝ} (hM : 0 < M) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) : HoleEnd M a k where
  hk := hk
  hkm := hkM
  hm := hM.ne'
  hr := (add_pos hM hk).ne'
  sig _ hq := sig_pos a hM hk hq
  gff _ hq := gff_pos a hM hk hq
  field := (kerr_interior_fieldEquations hM hk hkM).1
  lam := (kerr_interior_fieldEquations hM hk hkM).2

open RH.GravityLaw.KerrMirror in
/-- **The wedge at the inner horizon.** For `a = 0` there is none: the end is the singularity `r = 0`. -/
theorem HoleEnd.inner {M : ℝ} (hM : 0 < M) (ha : a ≠ 0) (hk : 0 < k) (hkM : k ^ 2 = M ^ 2 - a ^ 2) : HoleEnd (-M) a k where
  hk := hk
  hkm := hkM_neg hkM
  hm := (neg_neg_of_pos hM).ne
  hr := by
    intro h
    have h1 : k = M := by linarith
    rw [h1] at hkM
    exact ha (pow_eq_zero_iff two_ne_zero |>.1 (by linarith : a ^ 2 = 0))
  sig _ hq := sig_pos_neg hM hk hkM hq
  gff _ hq := gff_pos_neg hM hk hkM hq
  field := by
    have h := (kerr_inner_fieldEquations hM hk hkM).1
    rwa [kerrPin_eq, kerrQin_eq] at h
  lam := by
    have h := (kerr_inner_fieldEquations hM hk hkM).2
    rwa [kerrPin_eq, kerrQin_eq, kerrLamIn_eq] at h

/-! ## 2. The chart -/

/-- `x = cos u`, so that `r = m + k x`. -/
def xK (k : ℝ) (q : Coord 2) : ℝ := cos (uK k q)

theorem rK_xK (m k : ℝ) (q : Coord 2) : rK m k q = m + k * xK k q := rfl

/-- `sin(θ − u) sin(θ + u) = cos² u − cos² θ`, at every point. -/
theorem sin_mul_sin (k : ℝ) (q : Coord 2) : sin (al k q) * sin (be k q) = xK k q ^ 2 - cK k q ^ 2 := by
  have e1 : al k q = thK k q - uK k q := by unfold thK uK; ring
  have e2 : be k q = thK k q + uK k q := by unfold thK uK; ring
  rw [e1, e2, sin_sub, sin_add]
  unfold xK cK
  have h1 := sin_sq_add_cos_sq (thK k q)
  have h2 := sin_sq_add_cos_sq (uK k q)
  linear_combination cos (uK k q) ^ 2 * h1 - cos (thK k q) ^ 2 * h2

/-- `0 < x < 1`, `c² < x²`, `c² < 1` and `e^(−2τ) = k²(1 − x²)(1 − c²)` on the wedge. -/
theorem chart_range (hk : 0 < k) (hq : q ∈ wedge k) :
    0 < xK k q ∧ 0 < 1 - xK k q ^ 2 ∧ 0 < 1 - cK k q ^ 2 ∧ 0 < xK k q ^ 2 - cK k q ^ 2 ∧
      exp (-q 0) ^ 2 = k ^ 2 * (1 - xK k q ^ 2) * (1 - cK k q ^ 2) := by
  obtain ⟨hsa, hsb, hsu, hcu, hst, hR, -⟩ := trig hk hq
  have h1 : 1 - xK k q ^ 2 = sin (uK k q) ^ 2 := by
    unfold xK; linear_combination -sin_sq_add_cos_sq (uK k q)
  have h2 := hV k q
  refine ⟨hcu, by rw [h1]; positivity, by rw [h2]; positivity, by rw [← sin_mul_sin]; positivity, ?_⟩
  rw [hR, h1, h2]; ring

/-- **The partial derivatives of the chart**, with `x = cos u`, `c = cos θ`, `D = x² − c²`. -/
theorem chart_partials (m : ℝ) (hk : 0 < k) (hq : q ∈ wedge k) :
    coordPartial 0 (rK m k) q = k * xK k q * (1 - xK k q ^ 2) * (1 - cK k q ^ 2) / (xK k q ^ 2 - cK k q ^ 2) ∧
      coordPartial 1 (rK m k) q = -(cK k q * (1 - xK k q ^ 2)) / (xK k q ^ 2 - cK k q ^ 2) ∧
      coordPartial 0 (cK k) q = -(cK k q * (1 - xK k q ^ 2) * (1 - cK k q ^ 2)) / (xK k q ^ 2 - cK k q ^ 2) ∧
      coordPartial 1 (cK k) q = xK k q * (1 - cK k q ^ 2) / (k * (xK k q ^ 2 - cK k q ^ 2)) := by
  obtain ⟨hsa, hsb, hsu, hcu, hst, hR, -⟩ := trig hk hq
  obtain ⟨p1, p2, p3, p4⟩ := partials m hk hq
  have h1 : 1 - xK k q ^ 2 = sin (uK k q) ^ 2 := by
    unfold xK; linear_combination -sin_sq_add_cos_sq (uK k q)
  have h2 := hV k q
  have e1 : al k q = thK k q - uK k q := by unfold thK uK; ring
  have e2 : be k q = thK k q + uK k q := by unfold thK uK; ring
  have s1 : sin (al k q) + sin (be k q) = 2 * sin (thK k q) * xK k q := by
    rw [e1, e2, sin_sub, sin_add]; unfold xK; ring
  have s2 : sin (be k q) - sin (al k q) = 2 * cK k q * sin (uK k q) := by
    rw [e1, e2, sin_sub, sin_add]; unfold cK; ring
  have hk0 := hk.ne'
  have ha0 := hsa.ne'
  have hb0 := hsb.ne'
  have t1 : 1 / sin (al k q) + 1 / sin (be k q) = 2 * sin (thK k q) * xK k q / (sin (al k q) * sin (be k q)) := by
    rw [← s1]; field_simp; ring
  have t2 : 1 / sin (al k q) - 1 / sin (be k q) = 2 * cK k q * sin (uK k q) / (sin (al k q) * sin (be k q)) := by
    rw [← s2]; field_simp
  rw [p1, p2, p3, p4, t1, t2, sin_mul_sin, h1, h2, hR]
  have hD : xK k q ^ 2 - cK k q ^ 2 ≠ 0 := by rw [← sin_mul_sin]; positivity
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp

/-- The chain rule for a function of `(r, c)` along the chart, from its two ordinary partial derivatives. -/
theorem chart_chain {Φ : ℝ → ℝ → ℝ} {Φr Φc : ℝ} (m : ℝ) (hk : 0 < k) (hq : q ∈ wedge k)
    (hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => Φ p.1 p.2) (rK m k q, cK k q))
    (h1 : HasDerivAt (fun s => Φ s (cK k q)) Φr (rK m k q)) (h2 : HasDerivAt (fun s => Φ (rK m k q) s) Φc (cK k q)) :
    DifferentiableAt ℝ (fun p => Φ (rK m k p) (cK k p)) q ∧ ∀ i,
      coordPartial i (fun p => Φ (rK m k p) (cK k p)) q =
        Φr * coordPartial i (rK m k) q + Φc * coordPartial i (cK k) q := by
  have hr := ((contDiffAt_rK m hk hq (m := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have hc := ((contDiffAt_cK hk hq (m := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have hcomp := HasFDerivAt.comp q (g := fun p : ℝ × ℝ => Φ p.1 p.2) hd.hasFDerivAt (hr.prodMk hc)
  refine ⟨hcomp.differentiableAt, fun i => ?_⟩
  have g1 := (HasFDerivAt.comp_hasDerivAt (rK m k q) (l := fun p : ℝ × ℝ => Φ p.1 p.2) (f := fun s => (s, cK k q))
    hd.hasFDerivAt ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).unique h1
  have g2 := (HasFDerivAt.comp_hasDerivAt (cK k q) (l := fun p : ℝ × ℝ => Φ p.1 p.2) (f := fun s => (rK m k q, s))
    hd.hasFDerivAt ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).unique h2
  have e : coordPartial i (fun p => Φ (rK m k p) (cK k p)) q =
      fderiv ℝ (fun p : ℝ × ℝ => Φ p.1 p.2) (rK m k q, cK k q) (coordPartial i (rK m k) q, coordPartial i (cK k) q) := by
    unfold coordPartial
    rw [show (fun p => Φ (rK m k p) (cK k p)) = (fun p : ℝ × ℝ => Φ p.1 p.2) ∘ fun x => (rK m k x, cK k x) from rfl,
      hcomp.fderiv]
    rfl
  rw [e, show ((coordPartial i (rK m k) q, coordPartial i (cK k) q) : ℝ × ℝ) =
      coordPartial i (rK m k) q • ((1 : ℝ), (0 : ℝ)) + coordPartial i (cK k) q • ((0 : ℝ), (1 : ℝ)) by simp,
    map_add, map_smul, map_smul, g1, g2, smul_eq_mul, smul_eq_mul]
  ring

/-! ## 3. The fields as functions of `(r, c)` -/

/-- `B = (r² + a²) Σ + 2 m a² r (1 − c²)`, the numerator of `g_φφ`. -/
def bigB (m a r c : ℝ) : ℝ := (r ^ 2 + a ^ 2) * (r ^ 2 + a ^ 2 * c ^ 2) + 2 * m * a ^ 2 * r * (1 - c ^ 2)

theorem gff_bigB (m a : ℝ) {r c : ℝ} (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0) :
    gff m a r c = (1 - c ^ 2) * bigB m a r c / (r ^ 2 + a ^ 2 * c ^ 2) := by
  have h := div_mul_cancel₀ (a ^ 2 * (2 * m * r) * (1 - c ^ 2)) hS
  rw [eq_div_iff hS]
  unfold gff bigB
  linear_combination (1 - c ^ 2) * h

theorem bigB_pos {r c : ℝ} (hS : 0 < r ^ 2 + a ^ 2 * c ^ 2) (hc : 0 < 1 - c ^ 2) (hg : 0 < gff m a r c) : 0 < bigB m a r c := by
  rw [gff_bigB m a hS.ne', lt_div_iff₀ hS, zero_mul] at hg
  exact pos_of_mul_pos_right hg hc.le

theorem gtf_div_gff (m a : ℝ) {r c : ℝ} (hS : r ^ 2 + a ^ 2 * c ^ 2 ≠ 0) (hc : 1 - c ^ 2 ≠ 0) (hB : bigB m a r c ≠ 0) :
    gtf m a r c / gff m a r c = -(2 * m * a * r) / bigB m a r c := by
  rw [gff_bigB m a hS]; unfold gtf; field_simp

theorem bigB_dr (m a r c : ℝ) : HasDerivAt (fun s => bigB m a s c)
    (2 * r * (r ^ 2 + a ^ 2 * c ^ 2) + 2 * r * (r ^ 2 + a ^ 2) + 2 * m * a ^ 2 * (1 - c ^ 2)) r := by
  have h := hasDerivAt_id' r
  have := (((h.fun_pow 2).add_const (a ^ 2)).fun_mul ((h.fun_pow 2).add_const (a ^ 2 * c ^ 2))).fun_add
    ((h.const_mul (2 * m * a ^ 2)).mul_const (1 - c ^ 2))
  unfold bigB
  refine this.congr_deriv ?_
  push_cast; ring

theorem bigB_dc (m a r c : ℝ) : HasDerivAt (fun s => bigB m a r s)
    (2 * a ^ 2 * c * (r ^ 2 + a ^ 2 - 2 * m * r)) c := by
  have h := hasDerivAt_id' c
  have := ((((h.fun_pow 2).const_mul (a ^ 2)).const_add (r ^ 2)).const_mul (r ^ 2 + a ^ 2)).fun_add
    (((h.fun_pow 2).const_sub 1).const_mul (2 * m * a ^ 2 * r))
  unfold bigB
  refine this.congr_deriv ?_
  push_cast; ring

theorem sig_diff (a : ℝ) (x : ℝ × ℝ) : DifferentiableAt ℝ (fun p : ℝ × ℝ => p.1 ^ 2 + a ^ 2 * p.2 ^ 2) x := by fun_prop

theorem bigB_diff (m a : ℝ) (x : ℝ × ℝ) : DifferentiableAt ℝ (fun p : ℝ × ℝ => bigB m a p.1 p.2) x := by
  unfold bigB; fun_prop

theorem div_diff {f g : ℝ × ℝ → ℝ} {x : ℝ × ℝ} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h : g x ≠ 0) :
    DifferentiableAt ℝ (fun p => f p / g p) x := by
  simp only [div_eq_mul_inv]
  exact hf.fun_mul (hg.fun_inv h)

theorem QQ_aux (E m a r B X Y S T : ℝ) :
    E * (-(2 * m * a * r) / B) * (2 * m * a * X / B ^ 2 * S + 2 * m * a * r * Y / B ^ 2 * T) =
      a ^ 2 * (-(E * (2 * m) ^ 2 * r) / B * ((X * S + r * Y * T) / B ^ 2)) := by ring

theorem Q_sq_aux (E m a r B X Y S T : ℝ) :
    E * (2 * m * a * X / B ^ 2 * S + 2 * m * a * r * Y / B ^ 2 * T) ^ 2 =
      a ^ 2 * (E * (2 * m) ^ 2 * ((X * S + r * Y * T) / B ^ 2) ^ 2) := by ring

theorem sig_dr (a r c : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 + a ^ 2 * c ^ 2) (2 * r) r := by
  refine (((hasDerivAt_id' r).fun_pow 2).add_const _).congr_deriv ?_
  push_cast; ring

theorem sig_dc (a r c : ℝ) : HasDerivAt (fun s : ℝ => r ^ 2 + a ^ 2 * s ^ 2) (2 * a ^ 2 * c) c := by
  refine ((((hasDerivAt_id' c).fun_pow 2).const_mul (a ^ 2)).const_add _).congr_deriv ?_
  push_cast; ring

/-- On the wedge: the facts of a point used below. -/
theorem HoleEnd.pt_facts (h : HoleEnd m a k) (hq : q ∈ wedge k) :
    0 < rK m k q ^ 2 + a ^ 2 * cK k q ^ 2 ∧ 0 < bigB m a (rK m k q) (cK k q) ∧ 0 < 1 - cK k q ^ 2 := by
  have h1 := h.sig q hq
  have h2 := (chart_range h.hk hq).2.2.1
  exact ⟨h1, bigB_pos h1 h2 (h.gff q hq), h2⟩

theorem HoleEnd.kerrQ_bigB (h : HoleEnd m a k) (hq : q ∈ wedge k) :
    kerrQ m a k q = -(2 * m * a * rK m k q) / bigB m a (rK m k q) (cK k q) := by
  obtain ⟨h1, h2, h3⟩ := h.pt_facts hq
  exact gtf_div_gff m a h1.ne' h3.ne' h2.ne'

/-- `e^P = g_φφ e^τ`. -/
theorem HoleEnd.exp_kerrP (h : HoleEnd m a k) (hq : q ∈ wedge k) :
    exp (kerrP m a k q) = KerrInterior.gff m a (rK m k q) (cK k q) * exp (q 0) := by
  unfold kerrP; rw [exp_add, exp_log (h.gff q hq)]

/-- The partial derivatives of `Q`. -/
theorem HoleEnd.partial_kerrQ (h : HoleEnd m a k) (hq : q ∈ wedge k) (i : Fin 2) :
    coordPartial i (kerrQ m a k) q =
      2 * m * a * (rK m k q * (2 * rK m k q * (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) + 2 * rK m k q * (rK m k q ^ 2 + a ^ 2) +
          2 * m * a ^ 2 * (1 - cK k q ^ 2)) - bigB m a (rK m k q) (cK k q)) / bigB m a (rK m k q) (cK k q) ^ 2 *
          coordPartial i (rK m k) q +
        2 * m * a * rK m k q * (2 * a ^ 2 * cK k q * (rK m k q ^ 2 + a ^ 2 - 2 * m * rK m k q)) /
          bigB m a (rK m k q) (cK k q) ^ 2 * coordPartial i (cK k) q := by
  obtain ⟨-, hB, -⟩ := h.pt_facts hq
  have e : coordPartial i (kerrQ m a k) q =
      coordPartial i (fun p => -(2 * m * a * rK m k p) / bigB m a (rK m k p) (cK k p)) q :=
    coordPartial_congr_of_isOpen (isOpen_wedge k) (fun p hp => h.kerrQ_bigB hp) hq i
  rw [e]
  refine (chart_chain (Φ := fun r c => -(2 * m * a * r) / bigB m a r c) m h.hk hq ?_ ?_ ?_).2 i
  · have hn : DifferentiableAt ℝ (fun p : ℝ × ℝ => -(2 * m * a * p.1)) (rK m k q, cK k q) := by fun_prop
    exact div_diff hn (bigB_diff m a _) hB.ne'
  · refine ((((hasDerivAt_id' _).const_mul (2 * m * a)).fun_neg).fun_div (bigB_dr m a _ _) hB.ne').congr_deriv ?_
    ring
  · refine ((hasDerivAt_const _ (-(2 * m * a * rK m k q))).fun_div (bigB_dc m a _ _) hB.ne').congr_deriv ?_
    ring

/-- The partial derivatives of `P`. -/
theorem HoleEnd.partial_kerrP (h : HoleEnd m a k) (hq : q ∈ wedge k) (i : Fin 2) :
    coordPartial i (kerrP m a k) q = (if i = 0 then 1 else 0) +
      (((2 * rK m k q * (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) + 2 * rK m k q * (rK m k q ^ 2 + a ^ 2) +
          2 * m * a ^ 2 * (1 - cK k q ^ 2)) / bigB m a (rK m k q) (cK k q) -
          2 * rK m k q / (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2)) * coordPartial i (rK m k) q +
        (-(2 * cK k q) / (1 - cK k q ^ 2) +
          2 * a ^ 2 * cK k q * (rK m k q ^ 2 + a ^ 2 - 2 * m * rK m k q) / bigB m a (rK m k q) (cK k q) -
          2 * a ^ 2 * cK k q / (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2)) * coordPartial i (cK k) q) := by
  obtain ⟨hS, hB, hc⟩ := h.pt_facts hq
  have e : coordPartial i (kerrP m a k) q = coordPartial i (fun p => p 0 +
      (log (1 - cK k p ^ 2) + log (bigB m a (rK m k p) (cK k p)) - log (rK m k p ^ 2 + a ^ 2 * cK k p ^ 2))) q := by
    refine coordPartial_congr_of_isOpen (isOpen_wedge k) (fun p hp => ?_) hq i
    obtain ⟨h1, h2, h3⟩ := h.pt_facts hp
    show kerrP m a k p = _
    unfold kerrP
    rw [gff_bigB m a h1.ne', log_div (mul_pos h3 h2).ne' h1.ne', log_mul h3.ne' h2.ne']
    ring
  have key := chart_chain (Φ := fun r c => log (1 - c ^ 2) + log (bigB m a r c) - log (r ^ 2 + a ^ 2 * c ^ 2)) m h.hk hq
    (Φr := (2 * rK m k q * (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) + 2 * rK m k q * (rK m k q ^ 2 + a ^ 2) +
          2 * m * a ^ 2 * (1 - cK k q ^ 2)) / bigB m a (rK m k q) (cK k q) -
          2 * rK m k q / (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2))
    (Φc := -(2 * cK k q) / (1 - cK k q ^ 2) +
          2 * a ^ 2 * cK k q * (rK m k q ^ 2 + a ^ 2 - 2 * m * rK m k q) / bigB m a (rK m k q) (cK k q) -
          2 * a ^ 2 * cK k q / (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2)) ?_ ?_ ?_
  · rw [e, coordPartial_add ((contDiffAt_c0 q (m := 1)).differentiableAt one_ne_zero) key.1, coordPartial_coord, key.2 i]
  · have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => log (1 - p.2 ^ 2)) (rK m k q, cK k q) :=
      DifferentiableAt.log (f := fun p : ℝ × ℝ => 1 - p.2 ^ 2) (by fun_prop) hc.ne'
    have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => log (bigB m a p.1 p.2)) (rK m k q, cK k q) :=
      (bigB_diff m a _).log hB.ne'
    have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ => log (p.1 ^ 2 + a ^ 2 * p.2 ^ 2)) (rK m k q, cK k q) :=
      (sig_diff a _).log hS.ne'
    exact (h1.fun_add h2).fun_sub h3
  · exact (((bigB_dr m a _ _).log hB.ne').const_add _).fun_sub ((sig_dr a _ _).log hS.ne')
  · have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * cK k q)) (cK k q) := by
      refine (((hasDerivAt_id' _).fun_pow 2).const_sub 1).congr_deriv ?_
      push_cast; ring
    exact ((h1.log hc.ne').fun_add ((bigB_dc m a _ _).log hB.ne')).fun_sub ((sig_dc a _ _).log hS.ne')

/-! ## 4. The field `λ` -/

theorem kerrW_eq (m a k : ℝ) (q : Coord 2) :
    kerrW m a k q = (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) / (k ^ 2 * (xK k q ^ 2 - cK k q ^ 2)) := by
  unfold kerrW; rw [mul_assoc, sin_mul_sin]

/-- The partial derivatives of `λ`. -/
theorem HoleEnd.partial_kerrLam (h : HoleEnd m a k) (hq : q ∈ wedge k) (i : Fin 2) :
    coordPartial i (kerrLam m a k) q = (if i = 0 then 1 else 0) +
      ((-(4 * rK m k q) / (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) +
          4 * (rK m k q - m) / ((rK m k q - m) ^ 2 - k ^ 2 * cK k q ^ 2)) * coordPartial i (rK m k) q +
        (-(4 * a ^ 2 * cK k q) / (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) -
          4 * k ^ 2 * cK k q / ((rK m k q - m) ^ 2 - k ^ 2 * cK k q ^ 2)) * coordPartial i (cK k) q) := by
  obtain ⟨hS, -, -⟩ := h.pt_facts hq
  have hE : ∀ p ∈ wedge k, 0 < (rK m k p - m) ^ 2 - k ^ 2 * cK k p ^ 2 := fun p hp => by
    have h1 := (chart_range h.hk hp).2.2.2.1
    have h2 := h.hk
    have : (rK m k p - m) ^ 2 - k ^ 2 * cK k p ^ 2 = k ^ 2 * (xK k p ^ 2 - cK k p ^ 2) := by rw [rK_xK]; ring
    rw [this]; positivity
  have e : coordPartial i (kerrLam m a k) q = coordPartial i (fun p => p 0 +
      (2 * log ((rK m k p - m) ^ 2 - k ^ 2 * cK k p ^ 2) - 2 * log (rK m k p ^ 2 + a ^ 2 * cK k p ^ 2))) q := by
    refine coordPartial_congr_of_isOpen (isOpen_wedge k) (fun p hp => ?_) hq i
    show kerrLam m a k p = _
    have h1 : k ^ 2 * (xK k p ^ 2 - cK k p ^ 2) = (rK m k p - m) ^ 2 - k ^ 2 * cK k p ^ 2 := by rw [rK_xK]; ring
    unfold kerrLam
    rw [kerrW_eq, h1, log_div (h.sig p hp).ne' (hE p hp).ne']
    ring
  have key := chart_chain (Φ := fun r c => 2 * log ((r - m) ^ 2 - k ^ 2 * c ^ 2) - 2 * log (r ^ 2 + a ^ 2 * c ^ 2)) m h.hk hq
    (Φr := -(4 * rK m k q) / (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) +
          4 * (rK m k q - m) / ((rK m k q - m) ^ 2 - k ^ 2 * cK k q ^ 2))
    (Φc := -(4 * a ^ 2 * cK k q) / (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) -
          4 * k ^ 2 * cK k q / ((rK m k q - m) ^ 2 - k ^ 2 * cK k q ^ 2)) ?_ ?_ ?_
  · rw [e, coordPartial_add ((contDiffAt_c0 q (m := 1)).differentiableAt one_ne_zero) key.1, coordPartial_coord, key.2 i]
  · have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => log ((p.1 - m) ^ 2 - k ^ 2 * p.2 ^ 2)) (rK m k q, cK k q) :=
      DifferentiableAt.log (f := fun p : ℝ × ℝ => (p.1 - m) ^ 2 - k ^ 2 * p.2 ^ 2) (by fun_prop) (hE q hq).ne'
    have h3 : DifferentiableAt ℝ (fun p : ℝ × ℝ => log (p.1 ^ 2 + a ^ 2 * p.2 ^ 2)) (rK m k q, cK k q) :=
      (sig_diff a _).log hS.ne'
    exact (h1.const_mul 2).fun_sub (h3.const_mul 2)
  · have h1 : HasDerivAt (fun s : ℝ => (s - m) ^ 2 - k ^ 2 * cK k q ^ 2) (2 * (rK m k q - m)) (rK m k q) := by
      refine ((((hasDerivAt_id' _).sub_const m).fun_pow 2).sub_const _).congr_deriv ?_
      push_cast; ring
    refine (((h1.log (hE q hq).ne').const_mul 2).fun_sub (((sig_dr a _ _).log hS.ne').const_mul 2)).congr_deriv ?_
    ring
  · have h1 : HasDerivAt (fun s : ℝ => (rK m k q - m) ^ 2 - k ^ 2 * s ^ 2) (-(2 * k ^ 2 * cK k q)) (cK k q) := by
      refine ((((hasDerivAt_id' _).fun_pow 2).const_mul (k ^ 2)).const_sub _).congr_deriv ?_
      push_cast; ring
    refine (((h1.log (hE q hq).ne').const_mul 2).fun_sub (((sig_dc a _ _).log hS.ne').const_mul 2)).congr_deriv ?_
    ring

/-- **The energy density of the hole's Gowdy metric**, `λ_τ = P_τ² + e^(−2τ)P_Z² + e^(2P)(Q_τ² + e^(−2τ)Q_Z²)`, in closed form: with
`x = cos u = (r − m)/k`, `c = cos θ`, `Σ = r² + a² c²`,
`λ_τ = 1 + 4 (1 − x²)(1 − c²)/(x² − c²) · ((x² + c²)/(x² − c²) − (r (r − m) − a² c²)/Σ)`. -/
theorem HoleEnd.lam_tau_closed (h : HoleEnd m a k) (hq : q ∈ wedge k) :
    density (kerrP m a k) (kerrQ m a k) q = coordPartial 0 (kerrLam m a k) q ∧
    coordPartial 0 (kerrLam m a k) q =
      1 + 4 * ((1 - xK k q ^ 2) * (1 - cK k q ^ 2) / (xK k q ^ 2 - cK k q ^ 2)) *
        ((xK k q ^ 2 + cK k q ^ 2) / (xK k q ^ 2 - cK k q ^ 2) -
          (rK m k q * (rK m k q - m) - a ^ 2 * cK k q ^ 2) / (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2)) := by
  refine ⟨((h.lam q hq).1).symm, ?_⟩
  obtain ⟨-, -, -, hD, -⟩ := chart_range h.hk hq
  obtain ⟨p1, -, p3, -⟩ := chart_partials m h.hk hq
  have hS := (h.sig q hq).ne'
  have hD0 := hD.ne'
  have hk0 := h.hk.ne'
  rw [h.partial_kerrLam hq 0, p1, p3, if_pos rfl]
  have e1 : rK m k q - m = k * xK k q := by rw [rK_xK]; ring
  have e2 : (k * xK k q) ^ 2 - k ^ 2 * cK k q ^ 2 = k ^ 2 * (xK k q ^ 2 - cK k q ^ 2) := by ring
  rw [e1, e2]
  generalize rK m k q = r at *
  field_simp
  ring

/-- `λ_Z` in closed form. -/
theorem HoleEnd.lam_Z_closed (h : HoleEnd m a k) (hq : q ∈ wedge k) :
    coordPartial 1 (kerrLam m a k) q =
      4 * cK k q / (xK k q ^ 2 - cK k q ^ 2) *
        ((rK m k q * (1 - xK k q ^ 2) - a ^ 2 * xK k q * (1 - cK k q ^ 2) / k) / (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) -
          xK k q * (2 - xK k q ^ 2 - cK k q ^ 2) / (k * (xK k q ^ 2 - cK k q ^ 2))) := by
  obtain ⟨-, -, -, hD, -⟩ := chart_range h.hk hq
  obtain ⟨-, p2, -, p4⟩ := chart_partials m h.hk hq
  have hS := (h.sig q hq).ne'
  have hD0 := hD.ne'
  have hk0 := h.hk.ne'
  rw [h.partial_kerrLam hq 1, p2, p4, if_neg one_ne_zero]
  have e1 : rK m k q - m = k * xK k q := by rw [rK_xK]; ring
  have e2 : (k * xK k q) ^ 2 - k ^ 2 * cK k q ^ 2 = k ^ 2 * (xK k q ^ 2 - cK k q ^ 2) := by ring
  rw [e1, e2]
  generalize rK m k q = r at *
  field_simp
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The coupling part of the energy density**, `e^(−2τ)(P_Z² + e^(2P) Q_Z²)`, in closed form. It vanishes on the equator `c = 0`, and it
is a multiple of `e^(−2τ)`: with `(1 − x²)(1 − c²) = e^(−2τ)/k²`, it goes out at the horizon. -/
theorem HoleEnd.gradient_closed (h : HoleEnd m a k) (hq : q ∈ wedge k) :
    Gowdy.gradient (kerrP m a k) (kerrQ m a k) q =
      4 * m ^ 2 * cK k q ^ 2 * (1 - xK k q ^ 2) * (1 - cK k q ^ 2) *
        (rK m k q ^ 2 * (1 + xK k q ^ 2) + 2 * xK k q * rK m k q * (k + m * xK k q) - a ^ 2 * cK k q ^ 2 * (1 - xK k q ^ 2)) /
        ((xK k q ^ 2 - cK k q ^ 2) ^ 2 * (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) ^ 2) := by
  obtain ⟨-, -, hc, hD, hR⟩ := chart_range h.hk hq
  obtain ⟨-, p2, -, p4⟩ := chart_partials m h.hk hq
  obtain ⟨hS, hB, -⟩ := h.pt_facts hq
  have hE : exp (2 * kerrP m a k q) * exp (-2 * q 0) = KerrInterior.gff m a (rK m k q) (cK k q) ^ 2 := by
    rw [Gowdy.exp_two, h.exp_kerrP hq, Gowdy.exp_neg_two, mul_pow, mul_assoc, ← mul_pow, ← exp_add]; simp
  have e : Gowdy.gradient (kerrP m a k) (kerrQ m a k) q = exp (-q 0) ^ 2 * coordPartial 1 (kerrP m a k) q ^ 2 +
      KerrInterior.gff m a (rK m k q) (cK k q) ^ 2 * coordPartial 1 (kerrQ m a k) q ^ 2 := by
    unfold Gowdy.gradient; rw [← hE, ← Gowdy.exp_neg_two]; ring
  rw [e, hR, h.partial_kerrP hq 1, h.partial_kerrQ hq 1, p2, p4, if_neg one_ne_zero, gff_bigB m a hS.ne',
    Q_sq_aux]
  have hD0 := hD.ne'
  have hS0 := hS.ne'
  have hB0 := hB.ne'
  have hc0 := hc.ne'
  have hk0 := h.hk.ne'
  have ha : a ^ 2 = m ^ 2 - k ^ 2 := by linarith [h.hkm]
  have hBdef : bigB m a (rK m k q) (cK k q) = (rK m k q ^ 2 + a ^ 2) * (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) +
    2 * m * a ^ 2 * rK m k q * (1 - cK k q ^ 2) := rfl
  rw [rK_xK] at *
  generalize xK k q = x at *
  generalize cK k q = c at *
  generalize bigB m a (m + k * x) c = B at *
  rw [ha] at *
  clear p2 p4 hE e hR
  generalize hSS : (m + k * x) ^ 2 + (m ^ 2 - k ^ 2) * c ^ 2 = S at *
  field_simp
  subst hBdef
  subst hSS
  ring

/-! ## 5. The two conserved charge densities -/

/-- `e^(2P) Q_i` times `e^(−2τ)` is `g_φφ² Q_i`. -/
theorem HoleEnd.exp_two_P (h : HoleEnd m a k) (hq : q ∈ wedge k) :
    exp (2 * kerrP m a k q) = ((1 - cK k q ^ 2) * bigB m a (rK m k q) (cK k q) / (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2)) ^ 2 /
      (k ^ 2 * (1 - xK k q ^ 2) * (1 - cK k q ^ 2)) := by
  obtain ⟨-, -, -, -, hR⟩ := chart_range h.hk hq
  rw [Gowdy.exp_two, h.exp_kerrP hq, ← hR, gff_bigB m a (h.sig q hq).ne', mul_pow, exp_neg]
  field_simp

/-- The potential of the spin density: `T = 2 m a ((3c − c³) + a² c (1 − c²)²/Σ)`. -/
def spinPot (m a r c : ℝ) : ℝ := 2 * m * a * ((3 * c - c ^ 3) + a ^ 2 * (c * (1 - c ^ 2) ^ 2) / (r ^ 2 + a ^ 2 * c ^ 2))

/-- The potential of the mass density: `X = 2 m c (r² + a²)/Σ`. -/
def massPot (m a r c : ℝ) : ℝ := 2 * m * (c * (r ^ 2 + a ^ 2)) / (r ^ 2 + a ^ 2 * c ^ 2)

/-- The spin density `e^(2P) Q_τ` of a Gowdy metric: the conserved density of the symmetry `Q ↦ Q + β`. -/
def spinDensity (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ := exp (2 * P r) * coordPartial 0 Q r

/-- The mass density `1 + P_τ − e^(2P) Q Q_τ` of a Gowdy metric: `1` and the conserved density of the scaling `P ↦ P + α`,
`Q ↦ e^(−α) Q`. -/
def massDensity (P Q : Coord 2 → ℝ) (r : Coord 2) : ℝ := 1 + coordPartial 0 P r - exp (2 * P r) * Q r * coordPartial 0 Q r

set_option maxHeartbeats 1000000 in
/-- **The spin density of the hole is a `Z`-derivative**: `e^(2P) Q_τ = ∂_Z T`. -/
theorem HoleEnd.spin_potential (h : HoleEnd m a k) (hq : q ∈ wedge k) :
    DifferentiableAt ℝ (fun p => spinPot m a (rK m k p) (cK k p)) q ∧
      coordPartial 1 (fun p => spinPot m a (rK m k p) (cK k p)) q = spinDensity (kerrP m a k) (kerrQ m a k) q := by
  obtain ⟨-, hx, hc, hD, -⟩ := chart_range h.hk hq
  obtain ⟨p1, p2, p3, p4⟩ := chart_partials m h.hk hq
  obtain ⟨hS, hB, -⟩ := h.pt_facts hq
  have key := chart_chain (Φ := spinPot m a) m h.hk hq
    (Φr := 2 * m * a * (-(a ^ 2 * (cK k q * (1 - cK k q ^ 2) ^ 2) * (2 * rK m k q)) / (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) ^ 2))
    (Φc := 2 * m * a * ((3 - 3 * cK k q ^ 2) + (a ^ 2 * ((1 - cK k q ^ 2) ^ 2 - 4 * cK k q ^ 2 * (1 - cK k q ^ 2)) *
      (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) - a ^ 2 * (cK k q * (1 - cK k q ^ 2) ^ 2) * (2 * a ^ 2 * cK k q)) /
        (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) ^ 2)) ?_ ?_ ?_
  · refine ⟨key.1, ?_⟩
    rw [key.2 1, spinDensity, h.exp_two_P hq, h.partial_kerrQ hq 0, p1, p2, p3, p4]
    have hD0 := hD.ne'
    have hS0 := hS.ne'
    have hB0 := hB.ne'
    have hc0 := hc.ne'
    have hx0 := hx.ne'
    have hk0 := h.hk.ne'
    have hDel : rK m k q ^ 2 + a ^ 2 - 2 * m * rK m k q = -(k ^ 2 * (1 - xK k q ^ 2)) := by
      rw [rK_xK]; linear_combination h.hkm
    rw [hDel]
    have hBdef : bigB m a (rK m k q) (cK k q) = (rK m k q ^ 2 + a ^ 2) * (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) +
      2 * m * a ^ 2 * rK m k q * (1 - cK k q ^ 2) := rfl
    generalize rK m k q = r at *
    generalize xK k q = x at *
    generalize cK k q = c at *
    generalize bigB m a r c = B at *
    field_simp
    subst hBdef
    ring
  · unfold spinPot
    have n1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => 3 * p.2 - p.2 ^ 3) (rK m k q, cK k q) := by fun_prop
    have n2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => a ^ 2 * (p.2 * (1 - p.2 ^ 2) ^ 2)) (rK m k q, cK k q) := by fun_prop
    have n3 := div_diff n2 (sig_diff a (rK m k q, cK k q)) hS.ne'
    exact (n1.fun_add n3).const_mul _
  · unfold spinPot
    refine ((((hasDerivAt_const _ (a ^ 2 * (cK k q * (1 - cK k q ^ 2) ^ 2))).fun_div (sig_dr a _ _) hS.ne').const_add _).const_mul _).congr_deriv ?_
    ring
  · unfold spinPot
    have i := hasDerivAt_id' (cK k q)
    have n1 : HasDerivAt (fun s : ℝ => a ^ 2 * (s * (1 - s ^ 2) ^ 2))
        (a ^ 2 * ((1 - cK k q ^ 2) ^ 2 - 4 * cK k q ^ 2 * (1 - cK k q ^ 2))) (cK k q) := by
      refine ((i.fun_mul (((i.fun_pow 2).const_sub 1).fun_pow 2)).const_mul (a ^ 2)).congr_deriv ?_
      push_cast; ring
    have n2 : HasDerivAt (fun s : ℝ => 3 * s - s ^ 3) (3 - 3 * cK k q ^ 2) (cK k q) := by
      refine ((i.const_mul 3).fun_sub (i.fun_pow 3)).congr_deriv ?_
      push_cast; ring
    exact (n2.fun_add (n1.fun_div (sig_dc a _ _) hS.ne')).const_mul _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The mass density of the hole is a `Z`-derivative**: `1 + P_τ − e^(2P) Q Q_τ = ∂_Z X`. -/
theorem HoleEnd.mass_potential (h : HoleEnd m a k) (hq : q ∈ wedge k) :
    DifferentiableAt ℝ (fun p => massPot m a (rK m k p) (cK k p)) q ∧
      coordPartial 1 (fun p => massPot m a (rK m k p) (cK k p)) q = massDensity (kerrP m a k) (kerrQ m a k) q := by
  obtain ⟨-, hx, hc, hD, -⟩ := chart_range h.hk hq
  obtain ⟨p1, p2, p3, p4⟩ := chart_partials m h.hk hq
  obtain ⟨hS, hB, -⟩ := h.pt_facts hq
  have key := chart_chain (Φ := massPot m a) m h.hk hq
    (Φr := 2 * m * (cK k q * (2 * rK m k q) * (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) -
      cK k q * (rK m k q ^ 2 + a ^ 2) * (2 * rK m k q)) / (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) ^ 2)
    (Φc := 2 * m * ((rK m k q ^ 2 + a ^ 2) * (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) -
      cK k q * (rK m k q ^ 2 + a ^ 2) * (2 * a ^ 2 * cK k q)) / (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) ^ 2) ?_ ?_ ?_
  · refine ⟨key.1, ?_⟩
    rw [key.2 1, massDensity, h.exp_two_P hq, h.partial_kerrQ hq 0, h.partial_kerrP hq 0, h.kerrQ_bigB hq, QQ_aux, p1, p2, p3, p4,
      if_pos rfl]
    have hD0 := hD.ne'
    have hS0 := hS.ne'
    have hB0 := hB.ne'
    have hc0 := hc.ne'
    have hx0 := hx.ne'
    have hk0 := h.hk.ne'
    have ha : a ^ 2 = m ^ 2 - k ^ 2 := by linarith [h.hkm]
    have hBdef : bigB m a (rK m k q) (cK k q) = (rK m k q ^ 2 + a ^ 2) * (rK m k q ^ 2 + a ^ 2 * cK k q ^ 2) +
      2 * m * a ^ 2 * rK m k q * (1 - cK k q ^ 2) := rfl
    rw [rK_xK] at *
    generalize xK k q = x at *
    generalize cK k q = c at *
    generalize bigB m a (m + k * x) c = B at *
    rw [ha] at *
    clear p1 p2 p3 p4 key
    generalize hSS : (m + k * x) ^ 2 + (m ^ 2 - k ^ 2) * c ^ 2 = S at *
    field_simp
    subst hBdef
    subst hSS
    ring
  · unfold massPot
    have n1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => 2 * m * (p.2 * (p.1 ^ 2 + a ^ 2))) (rK m k q, cK k q) := by fun_prop
    exact div_diff n1 (sig_diff a (rK m k q, cK k q)) hS.ne'
  · unfold massPot
    have i := hasDerivAt_id' (rK m k q)
    refine (((((i.fun_pow 2).add_const (a ^ 2)).const_mul (cK k q)).const_mul (2 * m)).fun_div (sig_dr a _ _) hS.ne').congr_deriv ?_
    push_cast; ring
  · unfold massPot
    have i := hasDerivAt_id' (cK k q)
    refine (((i.mul_const (rK m k q ^ 2 + a ^ 2)).const_mul (2 * m)).fun_div (sig_dc a _ _) hS.ne').congr_deriv ?_
    ring

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.HoleEnd.inner
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.lam_tau_closed
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.lam_Z_closed
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.gradient_closed
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.spin_potential
#print axioms RH.GravityLaw.RootIILimit.HoleEnd.mass_potential
