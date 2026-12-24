import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace R35.Cut
def harmonicFloor : Prop := ∀ {X : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : MeasureTheory.Measure X) [MeasureTheory.IsProbabilityMeasure μ]
    (a b d : X → ℝ) (_ha : Continuous a) (_hb : Continuous b) (_hd : Continuous d)
    (_pa : ∀ x, 0 < a x) (_pb : ∀ x, 0 < b x),
    MeasureTheory.integral μ (fun x => 2 * a x / (a x / b x + 1) * d x) ^ 2 ≤
      MeasureTheory.integral μ (fun x => MeasureTheory.integral μ
      (fun y => (2 * a x * a y / (a x / b x + a y / b y)) * (d x * d y)))
theorem harmonic_floor : harmonicFloor := by
  intro X _ _ _ _ _ μ _ a b d ha hb hd pa pb
  let harmonic := fun a b u v : ℝ => 2 * a * u / (a / b + u / v)
  let r := fun x => a x / b x
  let z := fun x => (r x - 1) / (r x + 1)
  let m := fun x => 2 * a x / (r x + 1)
  have hr : Continuous r := ha.div hb (fun x => (pb x).ne')
  have pr (x) : 0 < r x := div_pos (pa x) (pb x)
  have hz : Continuous z :=
    (hr.sub continuous_const).div (hr.add continuous_const)
      (fun x => (add_pos (pr x) zero_lt_one).ne')
  have cz (x) : |z x| < 1 := by
    unfold z
    rw [abs_div, abs_of_pos (add_pos (pr x) zero_lt_one),
      div_lt_iff₀ (add_pos (pr x) zero_lt_one), one_mul, abs_lt]
    constructor <;> linarith only [pr x]
  let K := fun p : X × X => harmonic (a p.1) (b p.1) (a p.2) (b p.2) * (d p.1 * d p.2)
  let w := fun p : X × X => z p.1 * z p.2
  have hk : Continuous K :=
    (((continuous_const.mul (ha.comp continuous_fst)).mul (ha.comp continuous_snd)).div
      ((hr.comp continuous_fst).add (hr.comp continuous_snd))
      (fun p => (add_pos (pr p.1) (pr p.2)).ne')).mul
        ((hd.comp continuous_fst).mul (hd.comp continuous_snd))
  have hw : Continuous w := (hz.comp continuous_fst).mul (hz.comp continuous_snd)
  have cw (p : X × X) : |w p| < 1 := by
    rw [show w p = z p.1 * z p.2 from rfl, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cz p.2).le).trans_lt (cz p.1)
  have iden (x y : X) :
      harmonic (a x) (b x) (a y) (b y) * (1 - z x * z y) = m x * m y := by
    change 2 * a x * a y / (r x + r y) *
        (1 - (r x - 1) / (r x + 1) * ((r y - 1) / (r y + 1))) =
      2 * a x / (r x + 1) * (2 * a y / (r y + 1))
    have hx := pr x
    have hy := pr y
    field_simp
    ring
  let R := fun (n : ℕ) (p : X × X) => K p * w p ^ n
  let f := fun (n : ℕ) (x : X) => m x * d x * z x ^ n
  have diff (n : ℕ) (p : X × X) :
      R n p - R (n+1) p = f n p.1 * f n p.2 := by
    calc
      _ = (harmonic (a p.1) (b p.1) (a p.2) (b p.2) * (1 - z p.1 * z p.2)) *
          (d p.1 * d p.2 * w p ^ n) := by
        simp only [R, K, w, pow_succ]
        ring
      _ = _ := by
        rw [iden]
        simp only [w, f, mul_pow]
        ring
  let ν := MeasureTheory.Measure.prod μ μ
  have hI {g : X × X → ℝ} (hg : Continuous g) : MeasureTheory.Integrable g ν :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc (n : ℕ) : Continuous (R n) := hk.mul (hw.pow n)
  have step (n : ℕ) : MeasureTheory.integral ν (R (n+1)) ≤ MeasureTheory.integral ν (R n) := by
    rw [← sub_nonneg, ← MeasureTheory.integral_sub (hI (hc n)) (hI (hc (n+1)))]
    simp_rw [diff]
    rw [MeasureTheory.integral_prod_mul (f n) (f n)]
    exact mul_self_nonneg _
  have ht := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := ν)
    (F := R) (f := fun _ => 0) (fun p => |K p|)
    (fun n => (hc n).aestronglyMeasurable) (hI hk.abs)
    (fun n => MeasureTheory.ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, show R n p = K p * w p ^ n from rfl, abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (cw p).le))
    (MeasureTheory.ae_of_all _ fun p => by
      simpa only [R, mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (cw p)).const_mul (K p))
  have h0 : R 0 = K := by ext p; simp [R]
  have hv : Antitone (fun n => MeasureTheory.integral ν (R n)) := antitone_nat_of_succ_le step
  have h1 := le_of_tendsto ht (Filter.eventually_atTop.2 ⟨1, fun n hn => hv hn⟩)
  rw [MeasureTheory.integral_zero] at h1
  have hdiff := MeasureTheory.integral_sub (hI (hc 0)) (hI (hc 1))
  simp_rw [show ∀ p, R 0 p - R 1 p = f 0 p.1 * f 0 p.2 from diff 0] at hdiff
  rw [MeasureTheory.integral_prod_mul (f 0) (f 0)] at hdiff
  have hf : f 0 = fun x => 2 * a x / (a x / b x + 1) * d x := by
    ext x
    simp [f, m, r]
  rw [h0, hf, ← sq] at hdiff
  rw [hdiff]
  exact (sub_le_self _ h1).trans_eq (MeasureTheory.integral_prod K (hI hk))
end R35.Cut
