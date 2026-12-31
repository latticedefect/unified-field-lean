import Vendor.Whole.Dec30.EinsteinLimit.VacMom
import Vendor.Whole.Dec30.EinsteinLimit.VacClass

/-!
# The steps of the lattice minus the slope of the path, squared

For section 1 of `VACUUM.md`. `siteF` is the field `χ(z)(α + β z)` that is `u(t, θ_j)` at `w(t, θ_j)`; `fsq` the sum of its squares over the circle, `bsq` the square of the steps minus the field of the slope.
`fsq_near`: near the path `fsq` is `∮⟨u, u⟩`. **`bond_square`**: the bonds of a configuration are at least those of the path, and what is more bounds `bsq`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology ContDiff InnerProductSpace ComplexConjugate BoundedContinuousFunction

/-! ## Assembly 2: the two squares -/

section squares

/-- The field `α + β z` that is `u` at `w`. -/
def fA (w u : ℂ) : ℝ := u.re - u.im / w.im * w.re
def fB (w u : ℂ) : ℝ := u.im / w.im

theorem motF_fld {w : ℂ} (hw : w.im ≠ 0) (u : ℂ) : motF (fA w u) (fB w u) w = u := by
  apply Complex.ext
  · rw [motF_re, fA, fB]; ring
  · rw [motF_im, fB]; field_simp

theorem cur_fld {w : ℂ} (hw : w.im ≠ 0) (u v : ℂ) : cur (fA w u) (fB w u) w v = pair w u v := by
  rw [cur, pair, show ((fA w u : ℝ) : ℂ) + (fB w u : ℝ) * w = u from motF_fld hw u]

theorem cur_split (α β : ℝ) (w v : ℂ) : cur α β w v = α * cur 1 0 w v + β * cur 0 1 w v := by
  simp only [cur_cpq, cp, cq]; ring

/-- **A periodic function of class `C¹` on a strip is bounded, with its slope.** -/
theorem slab_lip {L σ τ : ℝ} (hL : 0 < L) {Φ : ℝ × ℝ → ℝ} (hΦ : ∀ r : ℝ × ℝ, r.1 ∈ Icc σ τ → ContDiffAt ℝ 1 Φ r) (hp : ∀ t ∈ Icc σ τ, Function.Periodic (fun x => Φ (t, x)) L) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ t ∈ Icc σ τ, (∀ x, |Φ (t, x)| ≤ G) ∧ ∀ x y, |Φ (t, x) - Φ (t, y)| ≤ G * |x - y| := by
  obtain ⟨C₁, h1, hC₁⟩ := slab_bound (L := L) (σ := σ) (τ := τ) (f := fun t x => Φ (t, x)) fun r hr => (hΦ r hr.1).continuousAt.continuousWithinAt
  obtain ⟨C₂, h2, hC₂⟩ := slab_bound (L := L) (σ := σ) (τ := τ) (f := fun t x => fderiv ℝ Φ (t, x) (0, 1)) fun r hr =>
    (((hΦ r hr.1).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  have hd : ∀ t ∈ Icc σ τ, ∀ x, HasDerivAt (fun x => Φ (t, x)) (fderiv ℝ Φ (t, x) (0, 1)) x := fun t ht x => by
    have a : HasDerivAt (fun x : ℝ => (t, x)) ((0 : ℝ), (1 : ℝ)) x := (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
    exact ((hΦ (t, x) ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x a
  refine ⟨max C₁ C₂, h1.trans (le_max_left _ _), fun t ht => ⟨fun x => ?_, fun x y => ?_⟩⟩
  · obtain ⟨y, hy, e⟩ := (hp t ht).exists_mem_Ico₀ hL x
    have e : Φ (t, x) = Φ (t, y) := e
    rw [e]
    exact (hC₁ t ht y ⟨hy.1, hy.2.le⟩).trans (le_max_left _ _)
  · have hb : ∀ x, ‖fderiv ℝ Φ (t, x) (0, 1)‖ ≤ max C₁ C₂ := fun x => by
      have hq : Function.Periodic (deriv fun x => Φ (t, x)) L := fun x => by
        rw [← deriv_comp_add_const]
        exact congrArg (fun f => deriv f x) (funext (hp t ht))
      obtain ⟨y, hy, e⟩ := hq.exists_mem_Ico₀ hL x
      rw [(hd t ht x).deriv, (hd t ht y).deriv] at e
      rw [e]
      exact (hC₂ t ht y ⟨hy.1, hy.2.le⟩).trans (le_max_right _ _)
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (x := y) (y := x) (fun x _ => (hd t ht x).hasDerivWithinAt) (fun x _ => hb x) convex_univ (mem_univ _) (mem_univ _)
    simpa only [Real.norm_eq_abs] using this

theorem riemann_real {L G : ℝ} (hL : 0 < L) (hG0 : 0 ≤ G) {Φ : ℝ → ℝ} (hG : ∀ x y, |Φ x - Φ y| ≤ G * |x - y|) (n : ℕ) :
    |∑ l : Fin (n + 1), L / ((n : ℝ) + 1) * Φ (l * (L / ((n : ℝ) + 1))) - ∫ θ in (0 : ℝ)..L, Φ θ| ≤ L * G * (L / ((n : ℝ) + 1)) := by
  have h := riemann_le (L := L) (K := G) (M := 1) hL hG0 (G := fun x => (Φ x : ℂ)) (u := fun x => (x : ℂ)) (u' := fun _ => 1) (fun x y => by rw [← Complex.ofReal_sub, Complex.norm_real]; exact hG x y) (fun x => Complex.ofRealCLM.hasDerivAt) continuous_const
    (fun _ => by simp) n
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq (by ring)))
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  congr 1
  rw [Complex.ofReal_sub, Complex.ofReal_sum, ← intervalIntegral.integral_ofReal]
  congr 1
  · refine Finset.sum_congr rfl fun l _ => ?_
    push_cast; ring
  · simp only [mul_one]

variable {χ : ℂ → ℝ} {U : Set ℂ}

theorem norm_mot_le {α β G R : ℝ} {z : ℂ} (ha : |α| ≤ G) (hb : |β| ≤ G) (hz : ‖z‖ ≤ R) : ‖motF α β z‖ ≤ G + G * R :=
  (norm_motF_le hz).trans (add_le_add ha (mul_le_mul_of_nonneg_right hb ((norm_nonneg _).trans hz)))

/-- The length squared of the cut-off field is bounded. -/
theorem lsq_le (hχ : CutF χ U) {G : ℝ} (hG : 0 ≤ G) : ∃ K : ℝ, 0 ≤ K ∧ ∀ α β : ℝ, |α| ≤ G → |β| ≤ G → ∀ z : ℂ, ‖vf χ α β z‖ ^ 2 / z.im ^ 2 ≤ K := by
  obtain ⟨R, hR⟩ := hχ.compact.isCompact.isBounded.exists_norm_le
  refine ⟨4 * (G + G * R) ^ 2, by positivity, fun α β ha hb z => ?_⟩
  by_cases hz : z ∈ tsupport χ
  · have hi := im_tileC (hχ.inside hz)
    have h1 : ‖vf χ α β z‖ ≤ G + G * R := by
      rw [show vf χ α β z = χ z • motF α β z from rfl, norm_smul, Real.norm_of_nonneg (hχ.nonneg z)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one z)).trans (norm_mot_le ha hb (hR z hz))
    rw [div_le_iff₀ (by positivity)]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : 1 ≤ 4 * z.im ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (G + G * R))]
  · rw [show vf χ α β z = χ z • motF α β z from rfl, image_eq_zero_of_notMem_tsupport hz]
    simp only [zero_smul, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    positivity

theorem lsq_eq (α β : ℝ) (z : ℂ) : ‖motF α β z‖ ^ 2 / z.im ^ 2 = (covF α β z * motF α β z).re := by
  rw [← cur_eq, cur, show ((α : ℂ) + β * z) = motF α β z from rfl, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Near `w` the length squared of the field is close to that at `w`. -/
theorem lsq_near {α β G R : ℝ} {z w : ℂ} (ha : |α| ≤ G) (hb : |β| ≤ G) (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) (hi : 1 / 2 ≤ z.im) (hi' : 1 / 2 ≤ w.im) :
    |‖motF α β z‖ ^ 2 / z.im ^ 2 - ‖motF α β w‖ ^ 2 / w.im ^ 2| ≤ ((4 * G + 16 * (G + G * R)) * (G + G * R) + 4 * (G + G * R) * G) * ‖z - w‖ := by
  have hG : 0 ≤ G := (abs_nonneg _).trans ha
  have hR : 0 ≤ R := (norm_nonneg _).trans hz
  have h0 : |α| + |β| * R ≤ G + G * R := add_le_add ha (mul_le_mul_of_nonneg_right hb hR)
  have h1 : ‖covF α β z - covF α β w‖ ≤ (4 * G + 16 * (G + G * R)) * ‖z - w‖ := (covF_lip hi hi' hw).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have h2 : ‖covF α β w‖ ≤ 4 * (G + G * R) := (norm_covF_le hi' hw).trans (by linarith)
  have h3 : ‖motF α β z - motF α β w‖ ≤ G * ‖z - w‖ := by
    rw [show motF α β z - motF α β w = (β : ℂ) * (z - w) by rw [motF, motF]; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  rw [lsq_eq, lsq_eq, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [show covF α β z * motF α β z - covF α β w * motF α β w = (covF α β z - covF α β w) * motF α β z + covF α β w * (motF α β z - motF α β w) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc _ ≤ (4 * G + 16 * (G + G * R)) * ‖z - w‖ * (G + G * R) + 4 * (G + G * R) * (G * ‖z - w‖) :=
        add_le_add (mul_le_mul h1 (norm_mot_le ha hb hz) (norm_nonneg _) (by positivity)) (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- The field that is `u` along `w`, at the point `j`. -/
def siteF (L : ℝ) (n : ℕ) (χ : ℂ → ℝ) (w u : ℝ × ℝ → ℂ) (t : ℝ) (z : Fin (n + 1) → ℍ) (j : Fin (n + 1)) : ℂ :=
  vf χ (fA (w (t, j * (L / ((n : ℝ) + 1)))) (u (t, j * (L / ((n : ℝ) + 1))))) (fB (w (t, j * (L / ((n : ℝ) + 1)))) (u (t, j * (L / ((n : ℝ) + 1))))) (z j)

/-- The square of the field, summed over the circle. -/
def fsq (L : ℝ) (n : ℕ) (χ : ℂ → ℝ) (w u : ℝ × ℝ → ℂ) (t : ℝ) (z : Fin (n + 1) → ℍ) : ℝ := ∑ j, L / ((n : ℝ) + 1) * (‖siteF L n χ w u t z j‖ ^ 2 / (z j).im ^ 2)

/-- The square of the steps minus the field of the slope. -/
def bsq (L : ℝ) (n : ℕ) (χ : ℂ → ℝ) (w : ℝ × ℝ → ℂ) (t : ℝ) (z : Fin (n + 1) → ℍ) : ℝ := dens₀ L n * ∑ j, ‖stepF z j - (L / ((n : ℝ) + 1)) • siteF L n χ w (dθ w) t z j‖ ^ 2 / (z j).im ^ 2

/-- A field along a path: of class `C¹`, periodic. -/
structure Along (L σ τ : ℝ) (u : ℝ × ℝ → ℂ) : Prop where
  smooth : ∀ r : ℝ × ℝ, r.1 ∈ Icc σ τ → ContDiffAt ℝ 1 u r
  periodic : ∀ t ∈ Icc σ τ, ∀ θ, u (t, θ + L) = u (t, θ)

variable {L σ τ : ℝ} {w u v : ℝ × ℝ → ℂ}

theorem Path.along (hw : Path L σ τ w) : Along L σ τ w := ⟨fun r hr => (hw.smooth r hr).of_le (by norm_num), hw.periodic⟩

theorem Path.along_dθ (hw : Path L σ τ w) : Along L σ τ (dθ w) where
  smooth r hr := contDiffAt_dθ (m := 1) (hw.smooth r hr) (by norm_num)
  periodic t ht θ := by
    have a := (hw.slice ht).1 (θ + L)
    have b := (hw.slice ht).1 θ
    have c : HasDerivAt (fun x => w (t, x)) (dθ w (t, θ + L)) θ := by
      have := a.comp_add_const θ L
      rwa [show (fun x => w (t, x + L)) = fun x => w (t, x) from funext (hw.periodic t ht)] at this
    exact c.unique b

theorem Path.along_dt (hστ : σ < τ) (hw : Path L σ τ w) : Along L σ τ (dt w) where
  smooth r hr := ((hw.smooth r hr).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  periodic t ht θ := by
    have h : ∀ x, HasDerivWithinAt (fun s => w (s, x)) (dt w (t, x)) (Icc σ τ) t := fun x => by
      have a : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : ℝ)) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      exact (((hw.smooth (t, x) ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t a).hasDerivWithinAt
    have a := (h (θ + L)).congr (f₁ := fun s => w (s, θ)) (fun s hs => (hw.periodic s hs θ).symm) (hw.periodic t ht θ).symm
    exact (uniqueDiffOn_Icc hστ t ht).eq_deriv _ a (h θ)

theorem smooth_re (h : ∀ r : ℝ × ℝ, r.1 ∈ Icc σ τ → ContDiffAt ℝ 1 u r) {r : ℝ × ℝ} (hr : r.1 ∈ Icc σ τ) : ContDiffAt ℝ 1 (fun r => (u r).re) r := Complex.reCLM.contDiff.contDiffAt.comp r (h r hr)
theorem smooth_im (h : ∀ r : ℝ × ℝ, r.1 ∈ Icc σ τ → ContDiffAt ℝ 1 u r) {r : ℝ × ℝ} (hr : r.1 ∈ Icc σ τ) : ContDiffAt ℝ 1 (fun r => (u r).im) r := Complex.imCLM.contDiff.contDiffAt.comp r (h r hr)

theorem Along.pair_eq (w u v : ℂ) : pair w u v = (u.re * v.re + u.im * v.im) / w.im ^ 2 := by
  rw [pair]; congr 1; simp

/-- The coefficients of the field, and the product of two fields, with one bound and one Lipschitz constant. -/
theorem Along.bounds (hL : 0 < L) (hw : Path L σ τ w) (hu : Along L σ τ u) (hv : Along L σ τ v) : ∃ G : ℝ, 0 ≤ G ∧ ∀ t ∈ Icc σ τ,
    ((∀ x, |fA (w (t, x)) (u (t, x))| ≤ G) ∧ ∀ x y, |fA (w (t, x)) (u (t, x)) - fA (w (t, y)) (u (t, y))| ≤ G * |x - y|) ∧
      ((∀ x, |fB (w (t, x)) (u (t, x))| ≤ G) ∧ ∀ x y, |fB (w (t, x)) (u (t, x)) - fB (w (t, y)) (u (t, y))| ≤ G * |x - y|) ∧
        ((∀ x, |pair (w (t, x)) (u (t, x)) (v (t, x))| ≤ G) ∧ ∀ x y, |pair (w (t, x)) (u (t, x)) (v (t, x)) - pair (w (t, y)) (u (t, y)) (v (t, y))| ≤ G * |x - y|) := by
  have ne : ∀ r : ℝ × ℝ, r.1 ∈ Icc σ τ → (w r).im ≠ 0 := fun r hr => (hw.im_pos hr r.2).ne'
  have sB : ∀ r : ℝ × ℝ, r.1 ∈ Icc σ τ → ContDiffAt ℝ 1 (fun r => fB (w r) (u r)) r := fun r hr => (smooth_im hu.smooth hr).div (smooth_im hw.along.smooth hr) (ne r hr)
  have sA : ∀ r : ℝ × ℝ, r.1 ∈ Icc σ τ → ContDiffAt ℝ 1 (fun r => fA (w r) (u r)) r := fun r hr => (smooth_re hu.smooth hr).sub ((sB r hr).mul (smooth_re hw.along.smooth hr))
  have sP : ∀ r : ℝ × ℝ, r.1 ∈ Icc σ τ → ContDiffAt ℝ 1 (fun r => pair (w r) (u r) (v r)) r := fun r hr => by
    simp only [Along.pair_eq]
    exact (((smooth_re hu.smooth hr).mul (smooth_re hv.smooth hr)).add ((smooth_im hu.smooth hr).mul (smooth_im hv.smooth hr))).div ((smooth_im hw.along.smooth hr).pow 2) (pow_ne_zero 2 (ne r hr))
  obtain ⟨G₁, h1, H1⟩ := slab_lip hL sA fun t ht x => by simp only [hw.periodic t ht x, hu.periodic t ht x]
  obtain ⟨G₂, h2, H2⟩ := slab_lip hL sB fun t ht x => by simp only [hw.periodic t ht x, hu.periodic t ht x]
  obtain ⟨G₃, h3, H3⟩ := slab_lip hL sP fun t ht x => by simp only [hw.periodic t ht x, hu.periodic t ht x, hv.periodic t ht x]
  have up : ∀ {g G : ℝ} (_ : g ≤ G) {f : ℝ → ℝ}, ((∀ x, |f x| ≤ g) ∧ ∀ x y, |f x - f y| ≤ g * |x - y|) → (∀ x, |f x| ≤ G) ∧ ∀ x y, |f x - f y| ≤ G * |x - y| := fun h f hf =>
    ⟨fun x => (hf.1 x).trans h, fun x y => (hf.2 x y).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))⟩
  exact ⟨G₁ + G₂ + G₃, by positivity, fun t ht => ⟨up (by linarith) (H1 t ht), up (by linarith) (H2 t ht), up (by linarith) (H3 t ht)⟩⟩

/-- **The sum of the squares of the field**: near the path it is `∮ ⟨u, u⟩`; it is bounded everywhere. -/
theorem fsq_near (hL : 0 < L) (hw : Path L σ τ w) (hu : Along L σ τ u) (hχ : CutF χ U) (hU : ∀ t ∈ Icc σ τ, ∀ θ, w (t, θ) ∈ U) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ t ∈ Icc σ τ, (|∫ θ in (0 : ℝ)..L, pair (w (t, θ)) (u (t, θ)) (u (t, θ))| ≤ C) ∧ ∀ (n : ℕ) (z : Fin (n + 1) → ℍ), fsq L n χ w u t z ≤ C ∧
      ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ ρ₀ → (∀ j, ‖(z j : ℂ) - smp' L n w t j‖ ≤ ρ) → |fsq L n χ w u t z - ∫ θ in (0 : ℝ)..L, pair (w (t, θ)) (u (t, θ)) (u (t, θ))| ≤ C * (ρ + 1 / ((n : ℝ) + 1)) := by
  obtain ⟨G, hG, hb⟩ := Along.bounds hL hw hu hu
  obtain ⟨K, hK, hKb⟩ := lsq_le hχ hG
  obtain ⟨R, M, ρ₁, hR0, -, hρ₁, hR⟩ := hw.exists_bounds hL hχ.isOpen hU
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (4 * G + 16 * (G + G * (R + 1))) * (G + G * (R + 1)) + 4 * (G + G * (R + 1)) * G := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  refine ⟨L * K + L * Q + L * G * L + G * L, min ρ₁ (1 / 4), by positivity, by positivity, fun t ht => ⟨?_, fun n z => ⟨?_, fun ρ hρ0 hρ hz => ?_⟩⟩⟩
  · have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L) (f := fun θ => pair (w (t, θ)) (u (t, θ)) (u (t, θ))) (C := G) fun x _ => ((hb t ht).2.2.1 x)
    rw [sub_zero, abs_of_pos hL] at this
    refine this.trans ?_
    have : 0 ≤ L * K + L * Q + L * G * L := by positivity
    linarith
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc _ ≤ ∑ _j : Fin (n + 1), L / ((n : ℝ) + 1) * K := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hKb _ _ ((hb t ht).1.1 _) ((hb t ht).2.1.1 _) _) (by positivity)
      _ = L * K := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
      _ ≤ _ := by
        have : 0 ≤ L * Q + L * G * L + G * L := by positivity
        linarith
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have one : ∀ j : Fin (n + 1), |‖siteF L n χ w u t z j‖ ^ 2 / (z j).im ^ 2 - pair (w (t, j * (L / ((n : ℝ) + 1)))) (u (t, j * (L / ((n : ℝ) + 1)))) (u (t, j * (L / ((n : ℝ) + 1))))| ≤ Q * ρ := fun j => by
      have hj : ‖(z j : ℂ) - w (t, j * (L / ((n : ℝ) + 1)))‖ ≤ ρ := hz j
      have hwi := im_tileC (hw.inside t ht (j * (L / ((n : ℝ) + 1))))
      have hzi : 1 / 2 ≤ (z j : ℂ).im := by
        have a := (Complex.abs_im_le_norm _).trans hj
        rw [Complex.sub_im] at a
        linarith [(abs_le.1 a).1, hρ.trans (min_le_right _ _)]
      have hzR : ‖(z j : ℂ)‖ ≤ R + 1 := by
        have a := norm_add_le ((z j : ℂ) - w (t, j * (L / ((n : ℝ) + 1)))) (w (t, j * (L / ((n : ℝ) + 1))))
        rw [sub_add_cancel] at a
        linarith [(hR t ht (j * (L / ((n : ℝ) + 1)))).1, hρ.trans (min_le_right _ _)]
      have h1 : χ (z j) = 1 := hχ.one _ ((hR t ht _).2.2 _ (hj.trans (hρ.trans (min_le_left _ _))))
      have e1 : siteF L n χ w u t z j = motF (fA (w (t, j * (L / ((n : ℝ) + 1)))) (u (t, j * (L / ((n : ℝ) + 1))))) (fB (w (t, j * (L / ((n : ℝ) + 1)))) (u (t, j * (L / ((n : ℝ) + 1))))) (z j) := by
        rw [siteF, vf, h1, one_smul, motF]
      have e2 : ∀ c d : ℂ, pair c d d = ‖d‖ ^ 2 / c.im ^ 2 := fun c d => by rw [pair, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have h2 := lsq_near (z := z j) (w := w (t, j * (L / ((n : ℝ) + 1)))) ((hb t ht).1.1 (j * (L / ((n : ℝ) + 1)))) ((hb t ht).2.1.1 (j * (L / ((n : ℝ) + 1)))) hzR ((hR t ht _).1.trans (by linarith)) hzi (by linarith)
      rw [motF_fld (hw.im_pos ht _).ne', ← hQ] at h2
      rw [e1, e2]
      exact h2.trans (mul_le_mul_of_nonneg_left hj hQ0)
    have h3 := riemann_real hL hG (hb t ht).2.2.2 n
    have h4 : |fsq L n χ w u t z - ∑ l : Fin (n + 1), L / ((n : ℝ) + 1) * pair (w (t, l * (L / ((n : ℝ) + 1)))) (u (t, l * (L / ((n : ℝ) + 1)))) (u (t, l * (L / ((n : ℝ) + 1))))| ≤ L * (Q * ρ) := by
      rw [fsq, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _j : Fin (n + 1), L / ((n : ℝ) + 1) * (Q * ρ) := Finset.sum_le_sum fun j _ => by
            rw [← mul_sub, abs_mul, abs_of_nonneg (show 0 ≤ L / ((n : ℝ) + 1) by positivity)]
            exact mul_le_mul_of_nonneg_left (one j) (by positivity)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp
    refine (abs_sub_le _ _ _).trans ((add_le_add h4 h3).trans ?_)
    have a1 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    rw [show L * G * (L / ((n : ℝ) + 1)) = L * G * L * (1 / ((n : ℝ) + 1)) by ring]
    have b1 : 0 ≤ (L * K + L * G * L + G * L) * ρ := by positivity
    have b2 : 0 ≤ (L * K + L * Q + G * L) * (1 / ((n : ℝ) + 1)) := by positivity
    linarith

end squares

/-! ## Assembly 3: the bonds -/

section bonds

variable {χ : ℂ → ℝ} {U : Set ℂ} {L σ τ : ℝ} {w u v : ℝ × ℝ → ℂ}

theorem gap_step {n : ℕ} (z : Fin (n + 1) → ℍ) (j : Fin (n + 1)) : ‖stepF z j‖ ^ 2 / (z j).im ^ 2 = ManyPoints.gap j z ^ 2 := by
  have hy := (z j).im_pos.ne'
  rw [stepF, lf_len, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hy)]
  rfl

theorem bsq_expand (hL : 0 < L) (n : ℕ) (t : ℝ) (z : Fin (n + 1) → ℍ) :
    bsq L n χ w t z = dens₀ L n * coupling z - ∑ j, pair (z j) (siteF L n χ w (dθ w) t z j) (stepF z j) + fsq L n χ w (dθ w) t z / 2 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h : ∀ j, dens₀ L n * (‖stepF z j - (L / ((n : ℝ) + 1)) • siteF L n χ w (dθ w) t z j‖ ^ 2 / (z j).im ^ 2) =
      dens₀ L n * ManyPoints.gap j z ^ 2 - pair (z j) (siteF L n χ w (dθ w) t z j) (stepF z j) + L / ((n : ℝ) + 1) * (‖siteF L n χ w (dθ w) t z j‖ ^ 2 / (z j).im ^ 2) / 2 := fun j => by
    have hy : (z j).im ≠ 0 := (z j).im_pos.ne'
    rw [← gap_step, Along.pair_eq, dens₀, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply, UpperHalfPlane.coe_im]
    simp only [Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    field_simp
    ring
  rw [bsq, Finset.mul_sum, Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_sub_distrib, fsq, coupling, Finset.mul_sum, Finset.sum_div]

theorem bsq_nonneg (hL : 0 < L) (n : ℕ) (t : ℝ) (z : Fin (n + 1) → ℍ) : 0 ≤ bsq L n χ w t z :=
  mul_nonneg (dens₀_nonneg hL n) (Finset.sum_nonneg fun _ _ => by positivity)

theorem bsq_le (hL : 0 < L) (n : ℕ) (t : ℝ) (z : Fin (n + 1) → ℍ) : bsq L n χ w t z ≤ 2 * (dens₀ L n * coupling z) + fsq L n χ w (dθ w) t z := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h : ∀ j, dens₀ L n * (‖stepF z j - (L / ((n : ℝ) + 1)) • siteF L n χ w (dθ w) t z j‖ ^ 2 / (z j).im ^ 2) ≤
      2 * (dens₀ L n * ManyPoints.gap j z ^ 2) + L / ((n : ℝ) + 1) * (‖siteF L n χ w (dθ w) t z j‖ ^ 2 / (z j).im ^ 2) := fun j => by
    have hy : (0 : ℝ) < (z j).im ^ 2 := pow_pos (z j).im_pos 2
    rw [← gap_step]
    obtain ⟨S, hS⟩ : ∃ S, S = stepF z j := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = siteF L n χ w (dθ w) t z j := ⟨_, rfl⟩
    rw [← hS, ← hY]
    have h1 : ‖S - (L / ((n : ℝ) + 1)) • Y‖ ^ 2 ≤ 2 * ‖S‖ ^ 2 + 2 * ((L / ((n : ℝ) + 1)) ^ 2 * ‖Y‖ ^ 2) := by
      have a := norm_sub_le S ((L / ((n : ℝ) + 1)) • Y)
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ L / ((n : ℝ) + 1) by positivity)] at a
      have b := pow_le_pow_left₀ (norm_nonneg _) a 2
      nlinarith [sq_nonneg (‖S‖ - L / ((n : ℝ) + 1) * ‖Y‖)]
    calc _ ≤ dens₀ L n * ((2 * ‖S‖ ^ 2 + 2 * ((L / ((n : ℝ) + 1)) ^ 2 * ‖Y‖ ^ 2)) / (z j).im ^ 2) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hy.le) (dens₀_nonneg hL n)
      _ = _ := by rw [dens₀]; field_simp
  rw [bsq, Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ => h j).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, fsq, coupling, Finset.mul_sum, Finset.mul_sum]

/-- **The bonds of a configuration are at least those of the path**, and what is more is the square of the steps minus the slope: near the path up to a small error, elsewhere up to a constant. -/
theorem bond_square (hL : 0 < L) (hστ : σ ≤ τ) (hw : Path L σ τ w) (hχ : CutF χ U) (hU : ∀ t ∈ Icc σ τ, ∀ θ, w (t, θ) ∈ U) : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ t ∈ Icc σ τ, ∀ (n : ℕ) (z : Fin (n + 1) → ℍ) (ρ : ℝ), 1 ≤ n → 0 ≤ ρ → ρ ≤ ρ₀ →
    bsq L n χ w t z ≤ 2 * (dens₀ L n * coupling z) - (∫ θ in (0 : ℝ)..L, pair (w (t, θ)) (dθ w (t, θ)) (dθ w (t, θ))) + C * (ρ + 1 / ((n : ℝ) + 1)) * (1 + dens₀ L n * coupling z) + C * (far ρ (smp' L n w t)).indicator (fun _ => 1) z := by
  obtain ⟨C₁, ρ₁, hC₁, hρ₁, H1⟩ := fsq_near hL hw hw.along_dθ hχ hU
  obtain ⟨C₂, ρ₂, hC₂, hρ₂, H2⟩ := steps_near hL hστ hw 1 0
  obtain ⟨C₃, ρ₃, hC₃, hρ₃, H3⟩ := steps_near hL hστ hw 0 1
  obtain ⟨G, hG, hb⟩ := Along.bounds hL hw hw.along_dθ hw.along_dθ
  obtain ⟨R, M, ρ₄, hR0, -, hρ₄, hR⟩ := hw.exists_bounds hL hχ.isOpen hU
  refine ⟨2 * C₁ + 2 * (C₂ * G + C₃ * G + C₁), min (min ρ₁ ρ₂) (min ρ₃ ρ₄), by positivity, by positivity, fun t ht n z ρ hn hρ0 hρ => ?_⟩
  obtain ⟨I, hI⟩ : ∃ I, I = ∫ θ in (0 : ℝ)..L, pair (w (t, θ)) (dθ w (t, θ)) (dθ w (t, θ)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = dens₀ L n * coupling z := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (dens₀_nonneg hL n) (ManyPoints.coupling_nonneg _ z)
  have h1 := H1 t ht
  rw [← hI] at h1 ⊢
  rw [← hB]
  have hm : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  by_cases hz : z ∈ far ρ (smp' L n w t)
  · rw [indicator_of_mem hz]
    have a := bsq_le (χ := χ) (w := w) hL n t z
    rw [← hB] at a
    have b := (h1.2 n z).1
    have c := (abs_le.1 h1.1).2
    have d : 0 ≤ (2 * C₁ + 2 * (C₂ * G + C₃ * G + C₁)) * (ρ + 1 / ((n : ℝ) + 1)) * (1 + B) := by positivity
    have e : 0 ≤ C₂ * G + C₃ * G := by positivity
    linarith
  · rw [indicator_of_notMem hz, mul_zero, add_zero]
    have hj : ∀ j, ‖(z j : ℂ) - smp' L n w t j‖ ≤ ρ := fun j => by
      by_contra hc
      exact hz ⟨j, (not_le.1 hc).le⟩
    have p1 : ρ ≤ ρ₁ := hρ.trans ((min_le_left _ _).trans (min_le_left _ _))
    have p2 : ρ ≤ ρ₂ := hρ.trans ((min_le_left _ _).trans (min_le_right _ _))
    have p3 : ρ ≤ ρ₃ := hρ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have p4 : ρ ≤ ρ₄ := hρ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have pA : Function.Periodic (fun x => fA (w (t, x)) (dθ w (t, x))) L := fun x => by simp only [hw.periodic t ht x, hw.along_dθ.periodic t ht x]
    have pB : Function.Periodic (fun x => fB (w (t, x)) (dθ w (t, x))) L := fun x => by simp only [hw.periodic t ht x, hw.along_dθ.periodic t ht x]
    have a2 := H2 _ G (hb t ht).1.1 (hb t ht).1.2 pA t ht n z ρ hn p2 hj
    have a3 := H3 _ G (hb t ht).2.1.1 (hb t ht).2.1.2 pB t ht n z ρ hn p3 hj
    have a1 := (h1.2 n z).2 ρ hρ0 p1 hj
    rw [← hB] at a2 a3
    -- the sums
    have hw0 : ∀ x, (w (t, x)).im ≠ 0 := fun x => (hw.im_pos ht x).ne'
    have cθ := (hw.slice ht).2
    have cw : Continuous fun x => w (t, x) := continuous_iff_continuousAt.2 fun x => ((hw.slice ht).1 x).continuousAt
    have cA : Continuous fun x => fA (w (t, x)) (dθ w (t, x)) := (Complex.continuous_re.comp cθ).sub (((Complex.continuous_im.comp cθ).div (Complex.continuous_im.comp cw) hw0).mul (Complex.continuous_re.comp cw))
    have cB : Continuous fun x => fB (w (t, x)) (dθ w (t, x)) := (Complex.continuous_im.comp cθ).div (Complex.continuous_im.comp cw) hw0
    have cc : ∀ α β : ℝ, Continuous fun x => cur α β (w (t, x)) (dθ w (t, x)) := fun α β => by
      unfold cur
      exact (Complex.continuous_re.comp ((Complex.continuous_conj.comp (continuous_const.add (continuous_const.mul cw))).mul cθ)).div ((Complex.continuous_im.comp cw).pow 2) fun x => pow_ne_zero 2 (hw0 x)
    have eI : I = (∫ θ in (0 : ℝ)..L, fA (w (t, θ)) (dθ w (t, θ)) * cur 1 0 (w (t, θ)) (dθ w (t, θ))) + ∫ θ in (0 : ℝ)..L, fB (w (t, θ)) (dθ w (t, θ)) * cur 0 1 (w (t, θ)) (dθ w (t, θ)) := by
      refine Eq.trans ?_ (intervalIntegral.integral_add ((cA.mul (cc 1 0)).intervalIntegrable 0 L) ((cB.mul (cc 0 1)).intervalIntegrable 0 L))
      rw [hI]
      refine intervalIntegral.integral_congr fun x _ => ?_
      show _ = fA (w (t, x)) (dθ w (t, x)) * cur 1 0 (w (t, x)) (dθ w (t, x)) + fB (w (t, x)) (dθ w (t, x)) * cur 0 1 (w (t, x)) (dθ w (t, x))
      rw [← cur_split, cur_fld (hw0 x)]
    have eS : ∑ j, pair (z j) (siteF L n χ w (dθ w) t z j) (stepF z j) =
        ∑ j : Fin (n + 1), fA (w (t, j * (L / ((n : ℝ) + 1)))) (dθ w (t, j * (L / ((n : ℝ) + 1)))) * cur 1 0 (z j) (lf (z j) ((z (finRotate (n + 1) j) : ℂ) - z j)) +
          ∑ j : Fin (n + 1), fB (w (t, j * (L / ((n : ℝ) + 1)))) (dθ w (t, j * (L / ((n : ℝ) + 1)))) * cur 0 1 (z j) (lf (z j) ((z (finRotate (n + 1) j) : ℂ) - z j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj' : ‖(z j : ℂ) - w (t, j * (L / ((n : ℝ) + 1)))‖ ≤ ρ := hj j
      rw [← cur_split, siteF, vf, hχ.one _ ((hR t ht _).2.2 _ (hj'.trans p4)), one_smul]
      rfl
    have key := bsq_expand (χ := χ) (w := w) hL n t z
    rw [← hB, eS] at key
    have k0 := bsq_nonneg (χ := χ) (w := w) hL n t z
    obtain ⟨S₁, hS₁⟩ : ∃ s, s = ∑ j : Fin (n + 1), fA (w (t, j * (L / ((n : ℝ) + 1)))) (dθ w (t, j * (L / ((n : ℝ) + 1)))) * cur 1 0 (z j) (lf (z j) ((z (finRotate (n + 1) j) : ℂ) - z j)) := ⟨_, rfl⟩
    obtain ⟨S₂, hS₂⟩ : ∃ s, s = ∑ j : Fin (n + 1), fB (w (t, j * (L / ((n : ℝ) + 1)))) (dθ w (t, j * (L / ((n : ℝ) + 1)))) * cur 0 1 (z j) (lf (z j) ((z (finRotate (n + 1) j) : ℂ) - z j)) := ⟨_, rfl⟩
    rw [← hS₁] at a2 key
    rw [← hS₂] at a3 key
    rw [abs_le] at a1 a2 a3
    obtain ⟨ε, hε⟩ : ∃ ε, ε = ρ + 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
    have hε0 : 0 ≤ ε := by rw [hε]; positivity
    rw [← hε] at a1 a2 a3 ⊢
    have b1 : C₁ * ε ≤ C₁ * ε * (1 + B) := le_mul_of_one_le_right (by positivity) (by linarith)
    have b2 : 0 ≤ C₁ * ε * (1 + B) := by positivity
    have b3 : 0 ≤ C₂ * G * ε * (1 + B) := by positivity
    have b4 : 0 ≤ C₃ * G * ε * (1 + B) := by positivity
    have e : (2 * C₁ + 2 * (C₂ * G + C₃ * G + C₁)) * ε * (1 + B) = 4 * (C₁ * ε * (1 + B)) + 2 * (C₂ * G * ε * (1 + B)) + 2 * (C₃ * G * ε * (1 + B)) := by ring
    rw [e]
    linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

end bonds

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.fsq_near
#print axioms RH.GravityLaw.EinsteinLimit.bond_square
