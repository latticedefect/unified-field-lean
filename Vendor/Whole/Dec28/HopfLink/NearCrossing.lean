import Vendor.Whole.Dec28.HopfLink.TwoWires
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Near a crossing two curves are two straight wires

Tom, 2026-12-28: "Prove the total jumps by one when they cross".

* `W_close`: the change of Gauss's element when its three vectors change a little, `r` by `ρ²` and the others by `ρ`, at a distance of the order `ρ`: at most a constant over `ρ`.
* `taylor_at`, `lip_at`: a function of class `C²` differs from its linear part by the square of the distance.
* **`near`**: so near a clean crossing the element of the two curves differs from that of the two straight wires by at most `C/ρ`. That can be integrated over a plane, and the elements themselves, of the order `1/ρ²`, cannot.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Set MeasureTheory Filter Topology

/-! ## 1. Bounds -/

theorem coord_le (v : V3) (i : Fin 3) : |v i| ≤ ‖v‖ := by have := norm_le_pi_norm v i; rwa [Real.norm_eq_abs] at this

theorem norm_le_len (v : V3) : ‖v‖ ≤ len v := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  unfold nsq
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

theorem len_le (v : V3) : len v ≤ 2 * ‖v‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : ∀ i, v i ^ 2 ≤ ‖v‖ ^ 2 := fun i => sq_le_sq' (by have := (abs_le.1 (coord_le v i)).1; linarith) (abs_le.1 (coord_le v i)).2
  unfold nsq
  nlinarith [h 0, h 1, h 2, sq_nonneg ‖v‖]

theorem det3_le (u v w : V3) : |det3 u v w| ≤ 6 * (‖u‖ * ‖v‖ * ‖w‖) := by
  have h : ∀ i j k, |u i * (v j * w k)| ≤ ‖u‖ * ‖v‖ * ‖w‖ := fun i j k => by
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul (coord_le u i) (mul_le_mul (coord_le v j) (coord_le w k) (abs_nonneg _) (norm_nonneg _)) (by positivity) (norm_nonneg _)
  have a1 := abs_le.1 (h 0 1 2); have a2 := abs_le.1 (h 0 2 1); have a3 := abs_le.1 (h 1 0 2)
  have a4 := abs_le.1 (h 1 2 0); have a5 := abs_le.1 (h 2 0 1); have a6 := abs_le.1 (h 2 1 0)
  rw [abs_le]; unfold det3
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]

theorem nsq_diff (u v : V3) : |nsq u - nsq v| ≤ 3 * (‖u - v‖ * (‖u‖ + ‖v‖)) := by
  have h : ∀ i, |(u i - v i) * (u i + v i)| ≤ ‖u - v‖ * (‖u‖ + ‖v‖) := fun i => by
    rw [abs_mul]
    exact mul_le_mul (coord_le (u - v) i) ((abs_add_le _ _).trans (add_le_add (coord_le u i) (coord_le v i))) (abs_nonneg _) (norm_nonneg _)
  have e : nsq u - nsq v = (u 0 - v 0) * (u 0 + v 0) + (u 1 - v 1) * (u 1 + v 1) + (u 2 - v 2) * (u 2 + v 2) := by unfold nsq; ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  linarith [h 0, h 1, h 2]

/-- **Close vectors, close elements.** -/
theorem W_close {K m M : ℝ} (hK : 0 < K) (hm : 0 < m) (hM : 0 < M) {ρ : ℝ} {r l x a y b : V3} (hρ : 0 < ρ) (h1 : ‖r - l‖ ≤ K * ρ ^ 2) (h2 : ‖x - a‖ ≤ K * ρ) (h3 : ‖y - b‖ ≤ K * ρ)
    (h4 : m * ρ ≤ ‖r‖) (h5 : m * ρ ≤ ‖l‖) (h6 : ‖r‖ ≤ M * ρ) (h7 : ‖l‖ ≤ M * ρ) (h8 : ‖x‖ ≤ M) (h9 : ‖y‖ ≤ M) (h10 : ‖a‖ ≤ M) (h11 : ‖b‖ ≤ M) :
    |W r x y - W l a b| ≤ (18 * K * M ^ 2 / m ^ 3 + 144 * K * M ^ 5 / m ^ 6) / ρ := by
  have A1 : m * ρ ≤ len r := h4.trans (norm_le_len r)
  have B1 : m * ρ ≤ len l := h5.trans (norm_le_len l)
  have A2 : len r ≤ 2 * M * ρ := (len_le r).trans (by linarith)
  have B2 : len l ≤ 2 * M * ρ := (len_le l).trans (by linarith)
  have mρ : 0 < m * ρ := by positivity
  have sq : |len l ^ 2 - len r ^ 2| ≤ 6 * K * M * ρ ^ 3 := by
    rw [len_sq, len_sq]
    refine (nsq_diff l r).trans ?_
    rw [norm_sub_rev]
    calc 3 * (‖r - l‖ * (‖l‖ + ‖r‖)) ≤ 3 * (K * ρ ^ 2 * (M * ρ + M * ρ)) := by gcongr
      _ = _ := by ring
  have N1 : |det3 r x y - det3 l a b| ≤ 18 * K * M ^ 2 * ρ ^ 2 := by
    have e : det3 r x y - det3 l a b = det3 (r - l) x y + det3 l (x - a) y + det3 l a (y - b) := by simp only [det3, Pi.sub_apply]; ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have k1 := (det3_le (r - l) x y).trans (show 6 * (‖r - l‖ * ‖x‖ * ‖y‖) ≤ 6 * (K * ρ ^ 2 * M * M) by gcongr)
    have k2 := (det3_le l (x - a) y).trans (show 6 * (‖l‖ * ‖x - a‖ * ‖y‖) ≤ 6 * (M * ρ * (K * ρ) * M) by gcongr)
    have k3 := (det3_le l a (y - b)).trans (show 6 * (‖l‖ * ‖a‖ * ‖y - b‖) ≤ 6 * (M * ρ * M * (K * ρ)) by gcongr)
    linarith
  have N2 : |det3 l a b| ≤ 6 * M ^ 3 * ρ := (det3_le l a b).trans (by
    calc 6 * (‖l‖ * ‖a‖ * ‖b‖) ≤ 6 * (M * ρ * M * M) := by gcongr
      _ = _ := by ring)
  rw [W, W]
  change |det3 r x y / len r ^ 3 - det3 l a b / len l ^ 3| ≤ _
  generalize len r = A at *
  generalize len l = B at *
  have A0 : 0 < A := lt_of_lt_of_le mρ A1
  have B0 : 0 < B := lt_of_lt_of_le mρ B1
  have cube : |B ^ 3 - A ^ 3| ≤ 24 * K * M ^ 2 * ρ ^ 4 := by
    have e : |B ^ 3 - A ^ 3| = |B - A| * (A ^ 2 + A * B + B ^ 2) := by
      rw [show B ^ 3 - A ^ 3 = (B - A) * (A ^ 2 + A * B + B ^ 2) by ring, abs_mul, abs_of_pos (show 0 < A ^ 2 + A * B + B ^ 2 by positivity)]
    have e2 : |B - A| * (A + B) = |B ^ 2 - A ^ 2| := by
      rw [show B ^ 2 - A ^ 2 = (B - A) * (A + B) by ring, abs_mul, abs_of_pos (show 0 < A + B by positivity)]
    calc |B ^ 3 - A ^ 3| ≤ |B - A| * ((A + B) * (A + B)) := by rw [e]; gcongr; nlinarith [mul_pos A0 B0]
      _ = |B ^ 2 - A ^ 2| * (A + B) := by rw [← e2]; ring
      _ ≤ 6 * K * M * ρ ^ 3 * (2 * M * ρ + 2 * M * ρ) := by gcongr
      _ = _ := by ring
  have e : det3 r x y / A ^ 3 - det3 l a b / B ^ 3 = (det3 r x y - det3 l a b) / A ^ 3 + det3 l a b * (B ^ 3 - A ^ 3) / (A ^ 3 * B ^ 3) := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_mul, abs_of_pos (pow_pos A0 3), abs_of_pos (show 0 < A ^ 3 * B ^ 3 by positivity)]
  calc |det3 r x y - det3 l a b| / A ^ 3 + |det3 l a b| * |B ^ 3 - A ^ 3| / (A ^ 3 * B ^ 3)
      ≤ 18 * K * M ^ 2 * ρ ^ 2 / (m * ρ) ^ 3 + 6 * M ^ 3 * ρ * (24 * K * M ^ 2 * ρ ^ 4) / ((m * ρ) ^ 3 * (m * ρ) ^ 3) := by gcongr
    _ = _ := by field_simp; ring

/-! ## 2. Curves of class `C²` -/

section taylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem lip_at {f : E → F} {p₀ : E} (hf : ContDiffAt ℝ 1 f p₀) : ∃ K > 0, ∃ η > 0, ∀ p, ‖p - p₀‖ ≤ η → ‖f p - f p₀‖ ≤ K * ‖p - p₀‖ := by
  obtain ⟨K, t, ht, hL⟩ := hf.exists_lipschitzOnWith
  obtain ⟨η, hη, hb⟩ := Metric.mem_nhds_iff.1 ht
  refine ⟨K + 1, by positivity, η / 2, by positivity, fun p hp => ?_⟩
  have h1 : p ∈ t := hb (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
  have h2 : p₀ ∈ t := hb (Metric.mem_ball_self hη)
  have := hL.dist_le_mul p h1 p₀ h2
  rw [dist_eq_norm, dist_eq_norm] at this
  nlinarith [norm_nonneg (p - p₀)]

theorem taylor_at {f : E → F} {p₀ : E} (hf : ContDiffAt ℝ 2 f p₀) : ∃ K > 0, ∃ η > 0, ∀ p, ‖p - p₀‖ ≤ η → ‖f p - f p₀ - fderiv ℝ f p₀ (p - p₀)‖ ≤ K * ‖p - p₀‖ ^ 2 := by
  obtain ⟨K, hK, η, hη, h⟩ := lip_at (hf.fderiv_right (m := 1) (by norm_num))
  have hd : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ f p := (hf.eventually (by norm_num)).mono fun p hp => hp.differentiableAt (by norm_num)
  obtain ⟨η', hη', h'⟩ := Metric.eventually_nhds_iff_ball.1 hd
  refine ⟨K, hK, min η (η' / 2), by positivity, fun p hp => ?_⟩
  have h1 : ‖p - p₀‖ ≤ η := hp.trans (min_le_left _ _)
  have h2 : ‖p - p₀‖ ≤ η' / 2 := hp.trans (min_le_right _ _)
  have mem : ∀ x ∈ Metric.closedBall p₀ ‖p - p₀‖, ‖x - p₀‖ ≤ ‖p - p₀‖ := fun x hx => by rwa [Metric.mem_closedBall, dist_eq_norm] at hx
  have k := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := f) (φ := fderiv ℝ f p₀) (s := Metric.closedBall p₀ ‖p - p₀‖) (C := K * ‖p - p₀‖) (x := p₀) (y := p)
    (fun x hx => h' x (by rw [Metric.mem_ball, dist_eq_norm]; linarith [mem x hx])) (fun x hx => (h x ((mem x hx).trans h1)).trans (by gcongr; exact mem x hx)) (convex_closedBall _ _)
    (Metric.mem_closedBall_self (norm_nonneg _)) (by rw [Metric.mem_closedBall, dist_eq_norm])
  refine k.trans (le_of_eq (by ring))

end taylor

/-! ## 3. The two together -/

/-- The straight wires as a function of the three variables. -/
def linP (c a b : V3) (p : ℝ × ℝ × ℝ) : V3 := lin c a b p.1 p.2.1 p.2.2

/-- They do not come nearer than the distance from the crossing. -/
theorem lin_lower {c a b : V3} (hD : det3 c a b ≠ 0) : ∃ m > 0, ∀ p : ℝ × ℝ × ℝ, m * ‖p‖ ≤ ‖linP c a b p‖ := by
  let L : (ℝ × ℝ × ℝ) →ₗ[ℝ] V3 :=
    { toFun := linP c a b
      map_add' := fun p q => by funext i; simp only [linP, lin, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
      map_smul' := fun k p => by funext i; simp only [linP, lin, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have inj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun p hp => by
    have h : lin c a b p.1 p.2.1 p.2.2 = 0 := hp
    have e1 : p.1 * det3 c a b = 0 := by rw [← lin_det p.1 p.2.1 p.2.2, h]; simp [det3]
    have e2 : p.2.1 * det3 c a b = 0 := by
      have : det3 c (lin c a b p.1 p.2.1 p.2.2) b = p.2.1 * det3 c a b := by simp only [det3, lin]; ring
      rw [← this, h]; simp [det3]
    have e3 : p.2.2 * det3 c a b = 0 := by
      have : det3 c a (lin c a b p.1 p.2.1 p.2.2) = -(p.2.2 * det3 c a b) := by simp only [det3, lin]; ring
      have h0 : det3 c a (0 : V3) = 0 := by simp [det3]
      rw [h, h0] at this; linarith
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_right hD) (Prod.ext ((mul_eq_zero.1 e2).resolve_right hD) ((mul_eq_zero.1 e3).resolve_right hD))
  obtain ⟨K, hK, hL⟩ := (LinearMap.injective_iff_antilipschitz L).1 inj
  have hK' : (0 : ℝ) < K := hK
  refine ⟨(K : ℝ)⁻¹, by positivity, fun p => ?_⟩
  have := hL.le_mul_dist p 0
  rw [map_zero, dist_zero_right, dist_zero_right] at this
  rw [inv_mul_le_iff₀ hK']; exact this

theorem lin_upper (c a b : V3) (p : ℝ × ℝ × ℝ) : ‖linP c a b p‖ ≤ (‖c‖ + ‖a‖ + ‖b‖) * ‖p‖ := by
  have h1 : |p.1| ≤ ‖p‖ := norm_fst_le p
  have h2 : |p.2.1| ≤ ‖p‖ := (norm_fst_le p.2).trans (norm_snd_le p)
  have h3 : |p.2.2| ≤ ‖p‖ := (norm_snd_le p.2).trans (norm_snd_le p)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  have e : linP c a b p i = p.1 * c i + p.2.1 * a i + -(p.2.2 * b i) := by simp only [linP, lin]; ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_mul]
  have k1 := mul_le_mul h1 (coord_le c i) (abs_nonneg _) (norm_nonneg _)
  have k2 := mul_le_mul h2 (coord_le a i) (abs_nonneg _) (norm_nonneg _)
  have k3 := mul_le_mul h3 (coord_le b i) (abs_nonneg _) (norm_nonneg _)
  linarith

/-- **Near a clean crossing the element of the curves is that of straight wires**, up to a constant over the distance. -/
theorem near {R X Y : ℝ × ℝ × ℝ → V3} {c a b : V3} (hR : ContDiffAt ℝ 2 R 0) (hX : ContDiffAt ℝ 1 X 0) (hY : ContDiffAt ℝ 1 Y 0) (R0 : R 0 = 0) (dR : ∀ p, fderiv ℝ R 0 p = linP c a b p) (X0 : X 0 = a) (Y0 : Y 0 = b)
    (hD : det3 c a b ≠ 0) : ∃ C > 0, ∃ η > 0, ∀ p, p ≠ 0 → ‖p‖ ≤ η → |W (R p) (X p) (Y p) - W (linP c a b p) a b| ≤ C / ‖p‖ := by
  obtain ⟨K1, k1, η1, e1, h1⟩ := taylor_at hR
  obtain ⟨K2, k2, η2, e2, h2⟩ := lip_at hX
  obtain ⟨K3, k3, η3, e3, h3⟩ := lip_at hY
  obtain ⟨m, hm, hl⟩ := lin_lower hD
  simp only [sub_zero, R0, X0, Y0, dR] at h1 h2 h3
  set K := K1 + K2 + K3 with hKd
  have hK : 0 < K := by positivity
  set M := ‖c‖ + ‖a‖ + ‖b‖ + K + 1 with hMd
  have hM : 0 < M := by positivity
  have hm2 : 0 < m / 2 := by positivity
  refine ⟨18 * K * M ^ 2 / (m / 2) ^ 3 + 144 * K * M ^ 5 / (m / 2) ^ 6, by positivity, min (min η1 η2) (min η3 (min 1 (m / (2 * K)))), by positivity, fun p hp hpη => ?_⟩
  have ρ0 : 0 < ‖p‖ := norm_pos_iff.2 hp
  have q1 : ‖p‖ ≤ η1 := hpη.trans ((min_le_left _ _).trans (min_le_left _ _))
  have q2 : ‖p‖ ≤ η2 := hpη.trans ((min_le_left _ _).trans (min_le_right _ _))
  have q3 : ‖p‖ ≤ η3 := hpη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have q4 : ‖p‖ ≤ 1 := hpη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have q5 : ‖p‖ ≤ m / (2 * K) := hpη.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have r1 : ‖R p - linP c a b p‖ ≤ K * ‖p‖ ^ 2 := (h1 p q1).trans (by gcongr; linarith)
  have r2 : ‖X p - a‖ ≤ K * ‖p‖ := (h2 p q2).trans (by gcongr; linarith)
  have r3 : ‖Y p - b‖ ≤ K * ‖p‖ := (h3 p q3).trans (by gcongr; linarith)
  have small : K * ‖p‖ ^ 2 ≤ m / 2 * ‖p‖ := by
    have : K * ‖p‖ ≤ m / 2 := by rw [le_div_iff₀ (by positivity)] at q5; linarith
    nlinarith
  have small' : K * ‖p‖ ≤ K := by nlinarith
  have low := hl p
  have up := lin_upper c a b p
  have tri1 := norm_sub_norm_le (linP c a b p) (R p)
  have tri2 := norm_sub_norm_le (R p) (linP c a b p)
  have tri3 := norm_sub_norm_le (X p) a
  have tri4 := norm_sub_norm_le (Y p) b
  rw [norm_sub_rev] at tri1
  have na := norm_nonneg a; have nb := norm_nonneg b; have nc := norm_nonneg c
  refine W_close hK hm2 hM ρ0 r1 r2 r3 (by linarith) (by nlinarith) ?_ (up.trans (by gcongr; linarith)) (by linarith) (by linarith) (by linarith) (by linarith)
  have : K * ‖p‖ ^ 2 ≤ K * ‖p‖ := by nlinarith [mul_pos hK ρ0]
  have : ‖R p‖ ≤ (‖c‖ + ‖a‖ + ‖b‖) * ‖p‖ + K * ‖p‖ := by linarith
  refine this.trans ?_
  rw [← add_mul]; gcongr; linarith

end RH.HopfLink
