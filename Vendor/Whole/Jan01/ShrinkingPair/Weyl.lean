import Vendor.Whole.Dec24.GravityLaw.Calculus
import Vendor.Whole.Dec24.GravityLaw.KerrGeodesic.General
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bodies at rest on a line: Einstein's exact equations are Newton's potential and what follows from it

Tom, 2027-01-01: "now go after two slow bodies". `SideBySide.lean` has several bodies in Einstein's exact equations at the speed of light. Here they are at rest, one behind the other on a line. Then the field has an axis, and with the distance `ρ` from it and the height `z` along it the metric can be written with two functions,
`ds² = −e^{2ψ} dt² + e^{2γ − 2ψ} (dρ² + dz²) + ρ² e^{−2ψ} dφ²`.

* **`weyl_vacuum_iff`**: the space is empty exactly if `ψ` solves `ψ_ρρ + ψ_ρ/ρ + ψ_zz = 0` and `γ_ρ = ρ(ψ_ρ² − ψ_z²)`, `γ_z = 2ρ ψ_ρ ψ_z`. The first is Laplace's equation, for Newton's potential, and it is linear: the potentials of several bodies add, exactly. The other two give `γ`.
* `ricci_tt`, `ricci_ff`, `ricci_rr`, `ricci_zz`, `ricci_rz`: the whole Ricci tensor, from the tree's formula for diagonal metrics (`RH.GravityLaw.Calculus.ricci_diagExp`).
* **`still_iff`**: a small body hangs at rest in the field exactly where the slope of `ψ` is zero: the same places as under Newton's pull.

**Triviality check.** Weyl, 1917. The work is the Ricci tensor; the second derivatives of `γ` are not assumed, they follow from its first (`second_of_gamma`).

**Not here.** That every field at rest with an axis has this form. The bodies themselves are in `TwoHoles.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShrinkingPair.Weyl

open Filter Topology RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.KerrGeodesic

local notation "pd" => coordPartial

/-! ## 1. Distance from the axis and height -/

/-- The distance from the axis and the height along it, `(ρ, z)`, of an event `(t, ρ, z, φ)`. -/
def mer : Coord 4 →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).prod (ContinuousLinearMap.proj 2)

theorem mer_apply (q : Coord 4) : mer q = (q 1, q 2) := rfl

theorem mer_0 : mer (Pi.single 0 1) = 0 := by rw [mer_apply]; simp
theorem mer_1 : mer (Pi.single 1 1) = (1, 0) := by rw [mer_apply]; simp
theorem mer_2 : mer (Pi.single 2 1) = (0, 1) := by rw [mer_apply]; simp
theorem mer_3 : mer (Pi.single 3 1) = 0 := by rw [mer_apply]; simp

/-- The slope away from the axis. -/
def pr (F : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : ℝ := fderiv ℝ F w (1, 0)

/-- The slope along the axis. -/
def pz (F : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : ℝ := fderiv ℝ F w (0, 1)

section lift
variable {F G : ℝ × ℝ → ℝ} {w : ℝ × ℝ} {p : Coord 4}

theorem diff_dir (h : ContDiffAt ℝ 2 F w) (d : ℝ × ℝ) : DifferentiableAt ℝ (fun w => fderiv ℝ F w d) w :=
  ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)

theorem near_diff (h : ContDiffAt ℝ 2 F w) : ∀ᶠ y in 𝓝 w, DifferentiableAt ℝ F y :=
  (h.eventually (by simp)).mono fun _ hy => hy.differentiableAt (by norm_num)

theorem pd_mer {q : Coord 4} (h : DifferentiableAt ℝ F (mer q)) (i : Fin 4) : pd i (fun q => F (mer q)) q = fderiv ℝ F (mer q) (mer (Pi.single i 1)) := by
  have := (h.hasFDerivAt.comp q mer.hasFDerivAt).fderiv
  show fderiv ℝ (F ∘ mer) q _ = _
  rw [this]; rfl

theorem pd_pd_mer (h : ContDiffAt ℝ 2 F (mer p)) (i j : Fin 4) :
    pd i (pd j fun q => F (mer q)) p = fderiv ℝ (fun w => fderiv ℝ F w (mer (Pi.single j 1))) (mer p) (mer (Pi.single i 1)) := by
  have e : (pd j fun q => F (mer q)) =ᶠ[𝓝 p] fun q => (fun w => fderiv ℝ F w (mer (Pi.single j 1))) (mer q) := by
    filter_upwards [mer.continuous.continuousAt.eventually (near_diff h)] with q hq using pd_mer hq j
  rw [coordPartial_congr e i]
  exact pd_mer (diff_dir h _) i

theorem two_sub (hF : ContDiffAt ℝ 2 F w) (hG : ContDiffAt ℝ 2 G w) (d d' : ℝ × ℝ) :
    fderiv ℝ (fun w => fderiv ℝ (fun w => F w - G w) w d) w d' = fderiv ℝ (fun w => fderiv ℝ F w d) w d' - fderiv ℝ (fun w => fderiv ℝ G w d) w d' := by
  have e : (fun w => fderiv ℝ (fun w => F w - G w) w d) =ᶠ[𝓝 w] fun w => fderiv ℝ F w d - fderiv ℝ G w d := by
    filter_upwards [near_diff hF, near_diff hG] with y h1 h2
    rw [fderiv_fun_sub h1 h2]; rfl
  rw [e.fderiv_eq, fderiv_fun_sub (diff_dir hF d) (diff_dir hG d)]; rfl

/-- The logarithm of the distance from the axis. -/
def lg (w : ℝ × ℝ) : ℝ := Real.log w.1

theorem smooth_lg (h : 0 < w.1) : ContDiffAt ℝ 2 lg w := contDiffAt_fst.log h.ne'

theorem lg_fderiv {w : ℝ × ℝ} (h : 0 < w.1) (d : ℝ × ℝ) : fderiv ℝ lg w d = w.1⁻¹ * d.1 := by
  have h1 : HasFDerivAt lg (w.1⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) w := (hasFDerivAt_fst (𝕜 := ℝ) (p := w)).log h.ne'
  rw [h1.fderiv]; rfl

theorem lg_two (h : 0 < w.1) (d d' : ℝ × ℝ) : fderiv ℝ (fun w => fderiv ℝ lg w d) w d' = -(w.1 ^ 2)⁻¹ * d'.1 * d.1 := by
  have e : (fun w => fderiv ℝ lg w d) =ᶠ[𝓝 w] fun w => w.1⁻¹ * d.1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h] with y hy using lg_fderiv hy d
  have h1 : HasFDerivAt (fun w : ℝ × ℝ => w.1⁻¹) (-(w.1 ^ 2)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) w := (hasDerivAt_inv h.ne').comp_hasFDerivAt w hasFDerivAt_fst
  rw [e.fderiv_eq, (h1.mul_const d.1).fderiv]
  simp; ring

end lift

/-! ## 2. The metric and its Ricci tensor -/

/-- The signs. -/
def sgn : Fin 4 → ℝ := ![-1, 1, 1, 1]

theorem sgn_sq (i : Fin 4) : sgn i = 1 ∨ sgn i = -1 := by fin_cases i <;> simp [sgn]

/-- Half the logarithms of the four entries of the metric. -/
def shape (ψ γ : ℝ × ℝ → ℝ) : Fin 4 → ℝ × ℝ → ℝ := ![ψ, fun w => γ w - ψ w, fun w => γ w - ψ w, fun w => lg w - ψ w]

/-- The metric `−e^{2ψ} dt² + e^{2γ − 2ψ} (dρ² + dz²) + ρ² e^{−2ψ} dφ²`. -/
def weyl (ψ γ : ℝ × ℝ → ℝ) : MetricField 4 := diagExp sgn fun i q => shape ψ γ i (mer q)

/-- Laplace's operator on a function of `ρ` and `z`. -/
def lap (ψ : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : ℝ := pr (pr ψ) w + pr ψ w / w.1 + pz (pz ψ) w

section ricci
variable {ψ γ : ℝ × ℝ → ℝ} {w : ℝ × ℝ} {p : Coord 4}

theorem smooth_shape (h : 0 < w.1) (hψ : ContDiffAt ℝ 2 ψ w) (hγ : ContDiffAt ℝ 2 γ w) (i : Fin 4) : ContDiffAt ℝ 2 (shape ψ γ i) w := by
  fin_cases i
  · exact hψ
  · exact hγ.sub hψ
  · exact hγ.sub hψ
  · exact (smooth_lg h).sub hψ

/-- The values of the first and second derivatives that enter the Ricci tensor. -/
structure Table (f : Fin 4 → Coord 4 → ℝ) (p : Coord 4) (ρ a b aa ab bb g1 g2 g11 g12 g22 : ℝ) : Prop where
  z0 : ∀ j, pd 0 (f j) p = 0
  z3 : ∀ j, pd 3 (f j) p = 0
  zl : ∀ i j, pd 0 (pd i (f j)) p = 0 ∧ pd 3 (pd i (f j)) p = 0 ∧ pd i (pd 0 (f j)) p = 0 ∧ pd i (pd 3 (f j)) p = 0
  r0 : pd 1 (f 0) p = a ∧ pd 2 (f 0) p = b
  r1 : pd 1 (f 1) p = g1 - a ∧ pd 2 (f 1) p = g2 - b
  r2 : pd 1 (f 2) p = g1 - a ∧ pd 2 (f 2) p = g2 - b
  r3 : pd 1 (f 3) p = ρ⁻¹ - a ∧ pd 2 (f 3) p = -b
  s0 : pd 1 (pd 1 (f 0)) p = aa ∧ pd 1 (pd 2 (f 0)) p = ab ∧ pd 2 (pd 1 (f 0)) p = ab ∧ pd 2 (pd 2 (f 0)) p = bb
  s1 : pd 1 (pd 1 (f 1)) p = g11 - aa ∧ pd 1 (pd 2 (f 1)) p = g12 - ab ∧ pd 2 (pd 1 (f 1)) p = g12 - ab ∧ pd 2 (pd 2 (f 1)) p = g22 - bb
  s2 : pd 1 (pd 1 (f 2)) p = g11 - aa ∧ pd 1 (pd 2 (f 2)) p = g12 - ab ∧ pd 2 (pd 1 (f 2)) p = g12 - ab ∧ pd 2 (pd 2 (f 2)) p = g22 - bb
  s3 : pd 1 (pd 1 (f 3)) p = -(ρ ^ 2)⁻¹ - aa ∧ pd 1 (pd 2 (f 3)) p = -ab ∧ pd 2 (pd 1 (f 3)) p = -ab ∧ pd 2 (pd 2 (f 3)) p = -bb

theorem mixed (h : ContDiffAt ℝ 2 ψ (mer p)) : pz (pr ψ) (mer p) = pr (pz ψ) (mer p) := by
  have hc : ContDiffAt ℝ 2 (fun q => ψ (mer q)) p := h.comp p mer.contDiff.contDiffAt
  have h1 := coordPartial_comm hc 2 1
  rwa [pd_pd_mer h, pd_pd_mer h, mer_1, mer_2] at h1

theorem table (h : 0 < (mer p).1) (hψ : ContDiffAt ℝ 2 ψ (mer p)) (hγ : ContDiffAt ℝ 2 γ (mer p)) :
    Table (fun i q => shape ψ γ i (mer q)) p (mer p).1 (pr ψ (mer p)) (pz ψ (mer p)) (pr (pr ψ) (mer p)) (pr (pz ψ) (mer p)) (pz (pz ψ) (mer p))
      (pr γ (mer p)) (pz γ (mer p)) (pr (pr γ) (mer p)) (pr (pz γ) (mer p)) (pz (pz γ) (mer p)) := by
  have hs := smooth_shape h hψ hγ
  have d1 : ∀ i j, pd i (fun q => shape ψ γ j (mer q)) p = fderiv ℝ (shape ψ γ j) (mer p) (mer (Pi.single i 1)) := fun i j => pd_mer ((hs j).differentiableAt (by norm_num)) i
  have d2 : ∀ i k j, pd i (pd k fun q => shape ψ γ j (mer q)) p = fderiv ℝ (fun w => fderiv ℝ (shape ψ γ j) w (mer (Pi.single k 1))) (mer p) (mer (Pi.single i 1)) := fun i k j => pd_pd_mer (hs j) i k
  have c0 : ∀ j, (fun w => fderiv ℝ (shape ψ γ j) w (0 : ℝ × ℝ)) = fun _ => 0 := fun j => funext fun w => map_zero _
  have hψ' := hψ.differentiableAt (by norm_num)
  have hγ' := hγ.differentiableAt (by norm_num)
  have hl' := (smooth_lg h).differentiableAt (by norm_num)
  have mψ := mixed hψ
  have mγ := mixed hγ
  have u1 : ∀ d, fderiv ℝ (fun w => γ w - ψ w) (mer p) d = fderiv ℝ γ (mer p) d - fderiv ℝ ψ (mer p) d := fun d => by rw [fderiv_fun_sub hγ' hψ']; rfl
  have u3 : ∀ d, fderiv ℝ (fun w => lg w - ψ w) (mer p) d = (mer p).1⁻¹ * d.1 - fderiv ℝ ψ (mer p) d := fun d => by rw [fderiv_fun_sub hl' hψ', ← lg_fderiv h]; rfl
  have v1 : ∀ d d', fderiv ℝ (fun w => fderiv ℝ (fun w => γ w - ψ w) w d) (mer p) d' = fderiv ℝ (fun w => fderiv ℝ γ w d) (mer p) d' - fderiv ℝ (fun w => fderiv ℝ ψ w d) (mer p) d' := two_sub hγ hψ
  have v3 : ∀ d d', fderiv ℝ (fun w => fderiv ℝ (fun w => lg w - ψ w) w d) (mer p) d' = -((mer p).1 ^ 2)⁻¹ * d'.1 * d.1 - fderiv ℝ (fun w => fderiv ℝ ψ w d) (mer p) d' := fun d d' => by rw [two_sub (smooth_lg h) hψ, lg_two h]
  refine ⟨fun j => by rw [d1, mer_0, map_zero], fun j => by rw [d1, mer_3, map_zero], fun i j => ⟨by rw [d2, mer_0, map_zero], by rw [d2, mer_3, map_zero], by rw [d2, mer_0, c0]; simp, by rw [d2, mer_3, c0]; simp⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [d1, d1, mer_1, mer_2]; exact ⟨rfl, rfl⟩
  · rw [d1, d1, mer_1, mer_2]; exact ⟨u1 _, u1 _⟩
  · rw [d1, d1, mer_1, mer_2]; exact ⟨u1 _, u1 _⟩
  · rw [d1, d1, mer_1, mer_2]; exact ⟨(u3 _).trans (by simp [pr]), (u3 _).trans (by simp [pz])⟩
  · rw [d2, d2, d2, d2, mer_1, mer_2]; exact ⟨rfl, rfl, mψ, rfl⟩
  · rw [d2, d2, d2, d2, mer_1, mer_2]; exact ⟨v1 _ _, v1 _ _, (v1 _ _).trans (congrArg₂ (· - ·) mγ mψ), v1 _ _⟩
  · rw [d2, d2, d2, d2, mer_1, mer_2]; exact ⟨v1 _ _, v1 _ _, (v1 _ _).trans (congrArg₂ (· - ·) mγ mψ), v1 _ _⟩
  · rw [d2, d2, d2, d2, mer_1, mer_2]
    refine ⟨(v3 _ _).trans (by simp only [mul_one]; rfl), (v3 _ _).trans (by simp only [mul_zero, zero_sub]; rfl), (v3 _ _).trans ?_, (v3 _ _).trans (by simp only [mul_zero, zero_sub]; rfl)⟩
    have : fderiv ℝ (fun w => fderiv ℝ ψ w (1, 0)) (mer p) (0, 1) = pr (pz ψ) (mer p) := mψ
    rw [this]; simp

section values
variable {f : Fin 4 → Coord 4 → ℝ} {ρ a b aa ab bb g1 g2 g11 g12 g22 : ℝ}

theorem rat_same {i j : Fin 4} (e : f i = f j) (hs : sgn i * sgn j = 1) : ratio sgn f i j p = 1 := by rw [ratio, e, hs]; simp

theorem comp_tt (T : Table f p ρ a b aa ab bb g1 g2 g11 g12 g22) (hf : ∀ i, ContDiffAt ℝ 2 (f i) p) (e12 : f 1 = f 2) :
    ricci (diagExp sgn f) 0 0 p = Real.exp (2 * f 0 p - 2 * f 1 p) * (aa + a / ρ + bb) := by
  have r1 : ratio sgn f 1 0 p = -Real.exp (2 * f 0 p - 2 * f 1 p) := by simp [ratio, sgn]
  have r2 : ratio sgn f 2 0 p = -Real.exp (2 * f 0 p - 2 * f 1 p) := by rw [e12]; simp [ratio, sgn]
  rw [ricci_diagExp sgn_sq hf, if_pos rfl]
  simp only [Fin.sum_univ_four, r1, r2, T.z0, T.z3, (T.zl _ _).1, (T.zl _ _).2.1, T.r0.1, T.r0.2, T.r1.1, T.r1.2, T.r2.1, T.r2.2, T.r3.1, T.r3.2, T.s0.1, T.s0.2.2.2]
  ring

theorem comp_ff (T : Table f p ρ a b aa ab bb g1 g2 g11 g12 g22) (hf : ∀ i, ContDiffAt ℝ 2 (f i) p) (e12 : f 1 = f 2) :
    ricci (diagExp sgn f) 3 3 p = Real.exp (2 * f 3 p - 2 * f 1 p) * (aa + a / ρ + bb) := by
  have r1 : ratio sgn f 1 3 p = Real.exp (2 * f 3 p - 2 * f 1 p) := by simp [ratio, sgn]
  have r2 : ratio sgn f 2 3 p = Real.exp (2 * f 3 p - 2 * f 1 p) := by rw [e12]; simp [ratio, sgn]
  rw [ricci_diagExp sgn_sq hf, if_pos rfl]
  simp only [Fin.sum_univ_four, r1, r2, T.z0, T.z3, (T.zl _ _).1, (T.zl _ _).2.1, T.r0.1, T.r0.2, T.r1.1, T.r1.2, T.r2.1, T.r2.2, T.r3.1, T.r3.2, T.s3.1, T.s3.2.2.2]
  ring

theorem comp_rr (T : Table f p ρ a b aa ab bb g1 g2 g11 g12 g22) (hf : ∀ i, ContDiffAt ℝ 2 (f i) p) (e12 : f 1 = f 2) :
    ricci (diagExp sgn f) 1 1 p = aa + a / ρ + bb - (g11 + g22) + g1 / ρ - 2 * a ^ 2 := by
  have r1 : ratio sgn f 1 1 p = 1 := ratio_self sgn_sq 1
  have r2 : ratio sgn f 2 1 p = 1 := rat_same e12.symm (by simp [sgn])
  rw [ricci_diagExp sgn_sq hf, if_pos rfl]
  simp only [Fin.sum_univ_four, r1, r2, T.z0, T.z3, (T.zl _ _).1, (T.zl _ _).2.1, T.r0.1, T.r0.2, T.r1.1, T.r1.2, T.r2.1, T.r2.2, T.r3.1, T.r3.2, T.s0.1, T.s1.1, T.s1.2.2.2, T.s2.1, T.s3.1]
  ring

theorem comp_zz (T : Table f p ρ a b aa ab bb g1 g2 g11 g12 g22) (hf : ∀ i, ContDiffAt ℝ 2 (f i) p) (e12 : f 1 = f 2) :
    ricci (diagExp sgn f) 2 2 p = aa + a / ρ + bb - (g11 + g22) - g1 / ρ - 2 * b ^ 2 := by
  have r1 : ratio sgn f 1 2 p = 1 := rat_same e12 (by simp [sgn])
  have r2 : ratio sgn f 2 2 p = 1 := ratio_self sgn_sq 2
  rw [ricci_diagExp sgn_sq hf, if_pos rfl]
  simp only [Fin.sum_univ_four, r1, r2, T.z0, T.z3, (T.zl _ _).1, (T.zl _ _).2.1, T.r0.1, T.r0.2, T.r1.1, T.r1.2, T.r2.1, T.r2.2, T.r3.1, T.r3.2, T.s0.2.2.2, T.s2.1, T.s2.2.2.2, T.s1.2.2.2, T.s3.2.2.2]
  ring

theorem comp_rz (T : Table f p ρ a b aa ab bb g1 g2 g11 g12 g22) (hf : ∀ i, ContDiffAt ℝ 2 (f i) p) :
    ricci (diagExp sgn f) 1 2 p = g2 / ρ - 2 * (a * b) ∧ ricci (diagExp sgn f) 2 1 p = g2 / ρ - 2 * (a * b) := by
  constructor
  · rw [ricci_diagExp sgn_sq hf, if_neg (by decide)]
    simp only [Fin.sum_univ_four, T.r0.1, T.r0.2, T.r1.1, T.r1.2, T.r2.1, T.r2.2, T.r3.1, T.r3.2, T.s0.2.2.1, T.s1.2.1, T.s1.2.2.1, T.s2.2.1, T.s2.2.2.1, T.s3.2.2.1]
    ring
  · rw [ricci_diagExp sgn_sq hf, if_neg (by decide)]
    simp only [Fin.sum_univ_four, T.r0.1, T.r0.2, T.r1.1, T.r1.2, T.r2.1, T.r2.2, T.r3.1, T.r3.2, T.s0.2.1, T.s1.2.1, T.s1.2.2.1, T.s2.2.1, T.s2.2.2.1, T.s3.2.1]
    ring

theorem comp_else (T : Table f p ρ a b aa ab bb g1 g2 g11 g12 g22) (hf : ∀ i, ContDiffAt ℝ 2 (f i) p) {k j : Fin 4} (hkj : k ≠ j) (h : k = 0 ∨ k = 3 ∨ j = 0 ∨ j = 3) : ricci (diagExp sgn f) k j p = 0 := by
  rw [ricci_diagExp sgn_sq hf, if_neg hkj.symm]
  rcases h with rfl | rfl | rfl | rfl <;>
    simp only [Fin.sum_univ_four, T.z0, T.z3, (T.zl _ _).1, (T.zl _ _).2.1, (T.zl _ _).2.2.1, (T.zl _ _).2.2.2] <;> ring

end values

theorem smooth_lift (h : 0 < (mer p).1) (hψ : ContDiffAt ℝ 2 ψ (mer p)) (hγ : ContDiffAt ℝ 2 γ (mer p)) (i : Fin 4) : ContDiffAt ℝ 2 (fun q => shape ψ γ i (mer q)) p :=
  (smooth_shape h hψ hγ i).comp p mer.contDiff.contDiffAt

/-- On an open set where the two equations for `γ` hold, its second derivatives are fixed by `ψ`. -/
theorem second_of_gamma {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hψ : ContDiffAt ℝ 2 ψ w) (hw : w ∈ U) (hr : 0 < w.1)
    (h1 : ∀ w ∈ U, pr γ w = w.1 * (pr ψ w ^ 2 - pz ψ w ^ 2)) (h2 : ∀ w ∈ U, pz γ w = 2 * w.1 * (pr ψ w * pz ψ w)) (hm : pz (pr ψ) w = pr (pz ψ) w) (hl : lap ψ w = 0) :
    pr (pr γ) w + pz (pz γ) w = -(pr ψ w ^ 2 + pz ψ w ^ 2) := by
  have hA : HasFDerivAt (pr ψ) (fderiv ℝ (pr ψ) w) w := (diff_dir hψ (1, 0)).hasFDerivAt
  have hB : HasFDerivAt (pz ψ) (fderiv ℝ (pz ψ) w) w := (diff_dir hψ (0, 1)).hasFDerivAt
  have hf : HasFDerivAt (fun w : ℝ × ℝ => w.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) w := hasFDerivAt_fst
  have e1 : pr (pr γ) w = (pr ψ w ^ 2 - pz ψ w ^ 2) + w.1 * (2 * pr ψ w * pr (pr ψ) w - 2 * pz ψ w * pr (pz ψ) w) := by
    have h3 : pr γ =ᶠ[𝓝 w] fun w => w.1 * (pr ψ w * pr ψ w - pz ψ w * pz ψ w) := by
      filter_upwards [hU.mem_nhds hw] with y hy; rw [h1 y hy]; ring
    have h4 := hf.mul ((hA.mul hA).sub (hB.mul hB))
    show fderiv ℝ (pr γ) w (1, 0) = _
    rw [h3.fderiv_eq]
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) h4.fderiv).trans ?_
    simp [pr]; ring
  have e2 : pz (pz γ) w = 2 * w.1 * (pr (pz ψ) w * pz ψ w + pr ψ w * pz (pz ψ) w) := by
    have h3 : pz γ =ᶠ[𝓝 w] fun w => w.1 * (2 * (pr ψ w * pz ψ w)) := by
      filter_upwards [hU.mem_nhds hw] with y hy; rw [h2 y hy]; ring
    have h4 := hf.mul ((hA.mul hB).const_mul 2)
    show fderiv ℝ (pz γ) w (0, 1) = _
    rw [h3.fderiv_eq]
    refine (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h4.fderiv).trans ?_
    rw [← hm]
    simp [pz]; ring
  rw [e1, e2]
  unfold lap at hl
  have h5 : pr (pr ψ) w + pz (pz ψ) w = -(pr ψ w / w.1) := by linarith
  have h6 : w.1 * (pr ψ w / w.1) = pr ψ w := by field_simp
  linear_combination 2 * w.1 * pr ψ w * h5 - 2 * pr ψ w * h6

/-- **Einstein's equations for bodies at rest on a line**: the space is empty exactly if `ψ` solves Laplace's equation, as Newton's potential does, and the slopes of `γ` are the two products of those of `ψ`. -/
theorem weyl_vacuum_iff {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hr : ∀ w ∈ U, 0 < w.1) (hψ : ∀ w ∈ U, ContDiffAt ℝ 2 ψ w) (hγ : ∀ w ∈ U, ContDiffAt ℝ 2 γ w) :
    IsVacuum (weyl ψ γ) (mer ⁻¹' U) ↔ ∀ w ∈ U, lap ψ w = 0 ∧ pr γ w = w.1 * (pr ψ w ^ 2 - pz ψ w ^ 2) ∧ pz γ w = 2 * w.1 * (pr ψ w * pz ψ w) := by
  constructor
  · intro h w hw
    have hp : mer (![0, w.1, w.2, 0] : Coord 4) = w := by rw [mer_apply]; simp
    set p : Coord 4 := ![0, w.1, w.2, 0]
    have hwp : mer p ∈ U := by rw [hp]; exact hw
    have T := table (hr _ hwp) (hψ _ hwp) (hγ _ hwp)
    have hf := smooth_lift (hr _ hwp) (hψ _ hwp) (hγ _ hwp)
    have v := h p hwp
    have v0 := v 0 0
    have v1 := v 1 1
    have v2 := v 2 2
    have v3 := v 1 2
    rw [weyl, comp_tt T hf rfl] at v0
    rw [weyl, comp_rr T hf rfl] at v1
    rw [weyl, comp_zz T hf rfl] at v2
    rw [weyl, (comp_rz T hf).1] at v3
    have hl := (mul_eq_zero.1 v0).resolve_left (Real.exp_ne_zero _)
    rw [hp] at hl v1 v2 v3
    have hρ := (hr w hw).ne'
    refine ⟨hl, ?_, ?_⟩
    · have h3 : pr γ w / w.1 = pr ψ w ^ 2 - pz ψ w ^ 2 := by linarith
      rw [← h3]; field_simp
    · have h3 : pz γ w / w.1 = 2 * (pr ψ w * pz ψ w) := by linarith
      have h4 : pz γ w = w.1 * (pz γ w / w.1) := by field_simp
      rw [h4, h3]; ring
  · intro h p hp k j
    have hwp : mer p ∈ U := hp
    have T := table (hr _ hwp) (hψ _ hwp) (hγ _ hwp)
    have hf := smooth_lift (hr _ hwp) (hψ _ hwp) (hγ _ hwp)
    obtain ⟨hl, h1, h2⟩ := h _ hwp
    have hs := second_of_gamma hU (hψ _ hwp) hwp (hr _ hwp) (fun w hw => (h w hw).2.1) (fun w hw => (h w hw).2.2) (mixed (hψ _ hwp)) hl
    have hρ := (hr _ hwp).ne'
    have e1 : pr γ (mer p) / (mer p).1 = pr ψ (mer p) ^ 2 - pz ψ (mer p) ^ 2 := by rw [h1]; field_simp
    have e2 : pz γ (mer p) / (mer p).1 = 2 * (pr ψ (mer p) * pz ψ (mer p)) := by rw [h2]; field_simp
    have hl' : pr (pr ψ) (mer p) + pr ψ (mer p) / (mer p).1 + pz (pz ψ) (mer p) = 0 := hl
    have c00 : ricci (weyl ψ γ) 0 0 p = 0 := by rw [weyl, comp_tt T hf rfl, hl', mul_zero]
    have c33 : ricci (weyl ψ γ) 3 3 p = 0 := by rw [weyl, comp_ff T hf rfl, hl', mul_zero]
    have c11 : ricci (weyl ψ γ) 1 1 p = 0 := by rw [weyl, comp_rr T hf rfl, hl', hs, e1]; ring
    have c22 : ricci (weyl ψ γ) 2 2 p = 0 := by rw [weyl, comp_zz T hf rfl, hl', hs, e1]; ring
    have c12 : ricci (weyl ψ γ) 1 2 p = 0 := by rw [weyl, (comp_rz T hf).1, e2, sub_self]
    have c21 : ricci (weyl ψ γ) 2 1 p = 0 := by rw [weyl, (comp_rz T hf).2, e2, sub_self]
    fin_cases k <;> fin_cases j
    · exact c00
    · exact comp_else T hf (by decide) (Or.inl rfl)
    · exact comp_else T hf (by decide) (Or.inl rfl)
    · exact comp_else T hf (by decide) (Or.inl rfl)
    · exact comp_else T hf (by decide) (Or.inr (Or.inr (Or.inl rfl)))
    · exact c11
    · exact c12
    · exact comp_else T hf (by decide) (Or.inr (Or.inr (Or.inr rfl)))
    · exact comp_else T hf (by decide) (Or.inr (Or.inr (Or.inl rfl)))
    · exact c21
    · exact c22
    · exact comp_else T hf (by decide) (Or.inr (Or.inr (Or.inr rfl)))
    · exact comp_else T hf (by decide) (Or.inr (Or.inl rfl))
    · exact comp_else T hf (by decide) (Or.inr (Or.inl rfl))
    · exact comp_else T hf (by decide) (Or.inr (Or.inl rfl))
    · exact c33

/-! ## 3. A small body at rest -/

/-- The line of a body at rest. -/
def still (w : ℝ × ℝ) (φ t : ℝ) : Coord 4 := ![t, w.1, w.2, φ]

theorem mer_still (w : ℝ × ℝ) (φ t : ℝ) : mer (still w φ t) = w := by rw [mer_apply]; simp [still]

theorem vel_still (w : ℝ × ℝ) (φ t : ℝ) : vel (still w φ) t = ![1, 0, 0, 0] := by
  funext i
  fin_cases i
  · exact (hasDerivAt_id t).deriv
  · exact (hasDerivAt_const t w.1).deriv
  · exact (hasDerivAt_const t w.2).deriv
  · exact (hasDerivAt_const t φ).deriv

theorem twice_still (w : ℝ × ℝ) (φ t : ℝ) : TwiceDiffAt (still w φ) t := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · exact differentiableAt_id
    · exact differentiableAt_const _
    · exact differentiableAt_const _
    · exact differentiableAt_const _
  · simp only [vel_still]; exact differentiableAt_const _

/-- **A small body stays at rest exactly where the slope of `ψ` is zero**: where Newton's pulls of the bodies cancel. -/
theorem still_iff (hr : 0 < w.1) (hψ : ContDiffAt ℝ 2 ψ w) (hγ : ContDiffAt ℝ 2 γ w) (φ : ℝ) : IsGeodesic (weyl ψ γ) (still w φ) ↔ pr ψ w = 0 ∧ pz ψ w = 0 := by
  have hq : ∀ q : Coord 4, quad (weyl ψ γ) q ![1, 0, 0, 0] = -Real.exp (2 * ψ (mer q)) := fun q => by
    simp [quad, weyl, diagExp, dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Fin.sum_univ_four, sgn, shape]
  have key : ∀ t l, pd l (fun q => quad (weyl ψ γ) q ![1, 0, 0, 0]) (still w φ t) = -(Real.exp (2 * ψ w) * (2 * fderiv ℝ ψ w (mer (Pi.single l 1)))) := fun t l => by
    have hd : DifferentiableAt ℝ ψ (mer (still w φ t)) := by rw [mer_still]; exact hψ.differentiableAt (by norm_num)
    have hd' : DifferentiableAt ℝ (fun q => ψ (mer q)) (still w φ t) := hd.comp _ mer.differentiableAt
    simp only [hq]
    rw [coordPartial_neg, coordPartial_exp (hd'.const_mul 2), coordPartial_const_mul, pd_mer hd, mer_still]
  have hm : ∀ t l, mom (weyl ψ γ) (still w φ) t l = if l = 0 then -Real.exp (2 * ψ w) else 0 := fun t l => by
    simp only [mom, vel_still, weyl, diagExp, mer_still]
    rw [Matrix.mulVec_diagonal]
    fin_cases l <;> simp [sgn, shape]
  have reg : ∀ t, RegularAt (weyl ψ γ) (still w φ t) := fun t => by
    have hs : ∀ i, DifferentiableAt ℝ (fun q => shape ψ γ i (mer q)) (still w φ t) := fun i =>
      (smooth_lift (by rw [mer_still]; exact hr) (by rw [mer_still]; exact hψ) (by rw [mer_still]; exact hγ) i).differentiableAt (by norm_num)
    refine ⟨fun q => Matrix.isSymm_diagonal _, ?_, fun i j => ?_⟩
    · rw [weyl, diagExp, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (sign_ne_zero sgn_sq i) (Real.exp_ne_zero _)
    · simp only [weyl, diagExp_apply]
      by_cases h : i = j
      · simp only [if_pos h]; exact (((hs i).const_mul 2).exp).const_mul _
      · simp only [if_neg h]; exact differentiableAt_const _
  have main : IsGeodesic (weyl ψ γ) (still w φ) ↔ ∀ t : ℝ, ∀ l : Fin 4, fderiv ℝ ψ w (mer (Pi.single l 1)) = 0 := by
    refine forall_congr' fun t => ((isGeodesicAt_iff_momentum (reg t) (twice_still w φ t)).trans (forall_congr' fun l => ?_))
    have e : (fun u => mom (weyl ψ γ) (still w φ) u l) = fun _ => if l = 0 then -Real.exp (2 * ψ w) else 0 := funext fun u => hm u l
    rw [e, vel_still, key]
    have hx := Real.exp_ne_zero (2 * ψ w)
    constructor
    · intro h
      have h1 := h.unique (hasDerivAt_const t _)
      have h2 : Real.exp (2 * ψ w) * fderiv ℝ ψ w (mer (Pi.single l 1)) = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_left hx
    · intro h
      rw [h]
      exact (hasDerivAt_const t _).congr_deriv (by ring)
  rw [main]
  constructor
  · intro h
    have h1 := h 0 1
    have h2 := h 0 2
    rw [mer_1] at h1; rw [mer_2] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩ t l
    fin_cases l
    · show fderiv ℝ ψ w (mer (Pi.single 0 1)) = 0; rw [mer_0, map_zero]
    · show fderiv ℝ ψ w (mer (Pi.single 1 1)) = 0; rw [mer_1]; exact h1
    · show fderiv ℝ ψ w (mer (Pi.single 2 1)) = 0; rw [mer_2]; exact h2
    · show fderiv ℝ ψ w (mer (Pi.single 3 1)) = 0; rw [mer_3, map_zero]

end ricci

end RH.ShrinkingPair.Weyl

end

#print axioms RH.ShrinkingPair.Weyl.weyl_vacuum_iff
#print axioms RH.ShrinkingPair.Weyl.still_iff
