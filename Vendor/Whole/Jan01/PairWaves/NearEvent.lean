import Vendor.Whole.Jan01.PairWaves.SecondRicci
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The first-order vacuum equations near an event

Tom, 2027-01-02: "Derive it", how a body with a field of its own moves. The body's field lies on top of the metric `g` of all the others. Here `g` is brought to where the body is.

* **`ric_change`**: how the Ricci tensor of `g + s h` changes with `s` at `s = 0`, for any two metrics in four dimensions, in the symbols of `g` and the changes of `h`.
* `Sized`: how large `g`, `h` and their changes are at one event. **`lin_small`**: if the vacuum equations of `g` still hold to the first order with `h` on top, then the Ricci tensor of `h` *on flat space* is at most `70000 C⁵ (r² n₂ + r n₁ + n₀)`, with `n₀, n₁, n₂` the sizes of `h` and of its first and second changes and `r` the distance from the event.
* `NormalAt`: coordinates of one who falls freely at the event: there the metric is flat and its first changes are nought. **`normal_sized`**: near the event they meet `Sized` with one number `C`.

**What it teaches.** For one who falls freely, the field of the others can be taken out of the equations of a small body: what is left is less than the body's own terms by the square of the distance from the event. That is the principle of equivalence, as an inequality.

**Triviality check.** Such estimates are at the start of every work on small bodies (Gralla and Wald 2008). The number 70000 is not sharp.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus
open scoped Matrix ContDiff

/-! ## 1. Bounds for sums and products -/

section bounds
variable {a b α β c : ℝ}

theorem bmul (ha : |a| ≤ α) (hb : |b| ≤ β) : |a * b| ≤ α * β := by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
theorem badd (ha : |a| ≤ α) (hb : |b| ≤ β) : |a + b| ≤ α + β := (abs_add_le _ _).trans (add_le_add ha hb)
theorem bsub (ha : |a| ≤ α) (hb : |b| ≤ β) : |a - b| ≤ α + β := (abs_sub _ _).trans (add_le_add ha hb)
theorem bsum {f : Fin 4 → ℝ} (h : ∀ i, |f i| ≤ c) : |∑ i, f i| ≤ 4 * c := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_); simp

/-- The product of three matrices. -/
theorem bmat {A B C : Matrix (Fin 4) (Fin 4) ℝ} {γ : ℝ} (hA : ∀ i j, |A i j| ≤ α) (hB : ∀ i j, |B i j| ≤ β) (hC : ∀ i j, |C i j| ≤ γ) (i j : Fin 4) : |(A * B * C) i j| ≤ 16 * (α * β * γ) := by
  have h1 : ∀ i j, |(A * B) i j| ≤ 4 * (α * β) := fun i j => by rw [Matrix.mul_apply]; exact bsum fun k => bmul (hA i k) (hB k j)
  rw [Matrix.mul_apply]
  exact (bsum fun k => bmul (h1 i k) (hC k j)).trans (le_of_eq (by ring))
end bounds

/-! ## 2. The change of the Ricci tensor with a small field -/

section change
variable {G H : Matrix (Fin 4) (Fin 4) ℝ}

/-- The change of the inverse. -/
theorem inv_change (hG : G.det ≠ 0) (i j : Fin 4) : HasDerivAt (fun s : ℝ => (G + s • H)⁻¹ i j) (-(G⁻¹ * H * G⁻¹) i j) 0 := by
  have c : ContinuousAt (fun s : ℝ => -(G⁻¹ * H * (G + s • H)⁻¹) i j) 0 := by
    have := continuousAt_inv_perturb hG (fun _ => H) (0 : Coord 4)
    have h2 : ContinuousAt (fun s : ℝ => -(G⁻¹ * H * (perturb G (fun _ => H) s (0 : Coord 4))⁻¹)) 0 := (continuousAt_const.mul this).neg
    exact (continuous_id.matrix_elem i j).continuousAt.comp h2
  have d := hasDerivAt_id_mul c
  have e : (G + (0 : ℝ) • H)⁻¹ = G⁻¹ := by simp
  rw [e] at d
  refine (d.const_add (G⁻¹ i j)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_det_ne hG (fun _ => H) (0 : Coord 4)] with s hs
  have := congrFun (congrFun (inv_step (h := fun _ => H) (p := (0 : Coord 4)) hG hs) i) j
  simp only [perturb, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
  rw [this]; simp; ring

/-- The change of a product `M (X + s Y) M`. -/
theorem prod_change {M : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {M1 : Matrix (Fin 4) (Fin 4) ℝ} (hM : ∀ i j, HasDerivAt (fun s => M s i j) (M1 i j) 0) (X Y : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    HasDerivAt (fun s => (M s * (X + s • Y) * M s) i j) ((M1 * X * M 0 + M 0 * Y * M 0 + M 0 * X * M1) i j) 0 := by
  have hX : ∀ a b, HasDerivAt (fun s : ℝ => (X + s • Y) a b) (Y a b) 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Y a b)).const_add (X a b)
  simp only [Matrix.mul_apply, Matrix.add_apply] at hX ⊢
  refine (HasDerivAt.fun_sum fun b _ => (HasDerivAt.fun_sum fun a _ => (hM i a).fun_mul (hX a b)).fun_mul (hM b j)).congr_deriv ?_
  simp only [Matrix.smul_apply, zero_smul, add_zero, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring
end change

section near
variable {g h : MetricField 4} {q : Coord 4}

/-- The field on top of flat space: what the metric has already, and `s` of the new one. -/
def onTop (g h : MetricField 4) (s : ℝ) : MetricField 4 := fun p => (g p - eta 4) + s • h p

theorem onTop_eq (g h : MetricField 4) (s : ℝ) : perturb (eta 4) (onTop g h s) 1 = fun p => g p + s • h p := by funext p; simp only [perturb, onTop, one_smul]; abel

theorem onTop_smooth (hg : Covariance.SmoothM 2 g q) (hh : Covariance.SmoothM 2 h q) (s : ℝ) : Covariance.SmoothM 2 (onTop g h s) q := fun a b => by
  simp only [onTop, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((hg a b).sub contDiffAt_const).add (contDiffAt_const.mul (hh a b))

theorem onTop_d (hg : Covariance.SmoothM 2 g q) (hh : Covariance.SmoothM 2 h q) (s : ℝ) (i a b : Fin 4) : coordPartial i (fun p => onTop g h s p a b) q = coordPartial i (fun p => g p a b) q + s * coordPartial i (fun p => h p a b) q := by
  have h1 := (hg a b).differentiableAt (by norm_num); have h2 := (hh a b).differentiableAt (by norm_num)
  change coordPartial i (fun p => (g p a b - eta 4 a b) + s * h p a b) q = _
  rw [coordPartial_add (h1.sub_const _) (h2.const_mul s), coordPartial_const_mul, coordPartial_sub h1 (differentiableAt_const _), coordPartial_const, sub_zero]

theorem onTop_dd (hg : Covariance.SmoothM 2 g q) (hh : Covariance.SmoothM 2 h q) (s : ℝ) (i j a b : Fin 4) :
    coordPartial i (coordPartial j fun p => onTop g h s p a b) q = coordPartial i (coordPartial j fun p => g p a b) q + s * coordPartial i (coordPartial j fun p => h p a b) q := by
  have e : (coordPartial j fun p => onTop g h s p a b) =ᶠ[𝓝 q] fun p => coordPartial j (fun p => g p a b) p + s * coordPartial j (fun p => h p a b) p := by
    have n1 : ∀ᶠ p in 𝓝 q, Covariance.SmoothM 2 g p := eventually_all.2 fun a => eventually_all.2 fun b => (hg a b).eventually (by norm_num)
    have n2 : ∀ᶠ p in 𝓝 q, Covariance.SmoothM 2 h p := eventually_all.2 fun a => eventually_all.2 fun b => (hh a b).eventually (by norm_num)
    filter_upwards [n1, n2] with p a1 a2 using onTop_d a1 a2 s j a b
  rw [Covariance.coordPartial_congr i e, coordPartial_add (differentiableAt_coordPartial (hg a b) j) ((differentiableAt_coordPartial (hh a b) j).const_mul s), coordPartial_const_mul]

theorem onTop_low (hg : Covariance.SmoothM 2 g q) (hh : Covariance.SmoothM 2 h q) (s : ℝ) (l i j : Fin 4) : lowered (onTop g h s) l i j q = lowered g l i j q + s * lowered h l i j q := by
  simp only [lowered, onTop_d hg hh]; ring

theorem onTop_dlow (hg : Covariance.SmoothM 2 g q) (hh : Covariance.SmoothM 2 h q) (s : ℝ) (a l i j : Fin 4) : coordPartial a (lowered (onTop g h s) l i j) q = coordPartial a (lowered g l i j) q + s * coordPartial a (lowered h l i j) q := by
  rw [coordPartial_lowered (onTop_smooth hg hh s), coordPartial_lowered hg, coordPartial_lowered hh]; simp only [onTop_dd hg hh]; ring

/-- The change of the inverse metric, of a symbol and of the change of a symbol. -/
def invD (g h : MetricField 4) (q : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ := -((g q)⁻¹ * h q * (g q)⁻¹)
def midD (g h : MetricField 4) (q : Coord 4) (a k i j : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (-((invD g h q * Covariance.dM a g q * (g q)⁻¹ + (g q)⁻¹ * Covariance.dM a h q * (g q)⁻¹ + (g q)⁻¹ * Covariance.dM a g q * invD g h q) k l) * lowered g l i j q - ((g q)⁻¹ * Covariance.dM a g q * (g q)⁻¹) k l * lowered h l i j q +
    (invD g h q k l * coordPartial a (lowered g l i j) q + (g q)⁻¹ k l * coordPartial a (lowered h l i j) q))
def sym0 (g : MetricField 4) (q : Coord 4) (k i j : Fin 4) : ℝ := (1 / 2 : ℝ) * ∑ l, (g q)⁻¹ k l * lowered g l i j q
def symD (g h : MetricField 4) (q : Coord 4) (k i j : Fin 4) : ℝ := (1 / 2 : ℝ) * ∑ l, (invD g h q k l * lowered g l i j q + (g q)⁻¹ k l * lowered h l i j q)

/-- **The change of the Ricci tensor of any metric** with a small field on top of it. -/
def ricD (g h : MetricField 4) (q : Coord 4) (k j : Fin 4) : ℝ := ∑ l, (midD g h q l l j k - midD g h q j l l k) +
  ∑ l, ∑ m, (symD g h q m j k * sym0 g q l l m + sym0 g q m j k * symD g h q l l m - (symD g h q m l k * sym0 g q l j m + sym0 g q m l k * symD g h q l j m))

theorem ric_change (hG : (g q).det ≠ 0) (hg : Covariance.SmoothM 2 g q) (hh : Covariance.SmoothM 2 h q) (k j : Fin 4) : HasDerivAt (fun s : ℝ => ricci (fun p => g p + s • h p) k j q) (ricD g h q k j) 0 := by
  have pq : ∀ s, perturb (eta 4) (onTop g h s) 1 q = g q + s • h q := fun s => congrFun (onTop_eq g h s) q
  have hI : ∀ a b, HasDerivAt (fun s : ℝ => (g q + s • h q)⁻¹ a b) (invD g h q a b) 0 := fun a b => inv_change hG a b
  have I0 : (g q + (0 : ℝ) • h q)⁻¹ = (g q)⁻¹ := by simp
  have lin : ∀ x y : ℝ, HasDerivAt (fun s : ℝ => x + s * y) y 0 := fun x y => by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x
  have mid : ∀ a k i j, HasDerivAt (fun s : ℝ => midSym (perturb (eta 4) (onTop g h s) 1 q)⁻¹ (onTop g h s) 1 a k i j q) (midD g h q a k i j) 0 := fun a k i j => by
    have dX : ∀ s, (1 : ℝ) • Covariance.dM a (onTop g h s) q = Covariance.dM a g q + s • Covariance.dM a h q := fun s => by ext x y; rw [one_smul]; exact onTop_d hg hh s a x y
    simp only [midSym, pq, dX, onTop_low hg hh, onTop_dlow hg hh, Matrix.neg_apply]
    refine ((HasDerivAt.fun_sum fun l _ => (((prod_change hI (Covariance.dM a g q) (Covariance.dM a h q) k l).fun_neg.fun_mul (lin (lowered g l i j q) (lowered h l i j q))).fun_add ((hI k l).fun_mul (lin (coordPartial a (lowered g l i j) q) (coordPartial a (lowered h l i j) q))))).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    simp only [midD, I0, zero_mul, add_zero, zero_smul]
    congr 1; refine Finset.sum_congr rfl fun l _ => ?_; ring
  have sy : ∀ k i j, HasDerivAt (fun s : ℝ => symC (eta 4) (onTop g h s) 1 k i j q) (symD g h q k i j) 0 := fun k i j => by
    simp only [symC, pq, onTop_low hg hh]
    refine ((HasDerivAt.fun_sum fun l _ => (hI k l).fun_mul (lin (lowered g l i j q) (lowered h l i j q))).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    simp only [symD, I0, zero_mul, add_zero]
  have sy0 : ∀ k i j, symC (eta 4) (onTop g h 0) 1 k i j q = sym0 g q k i j := fun k i j => by
    simp only [symC, pq, onTop_low hg hh, I0, zero_mul, add_zero, sym0]
  have F := (HasDerivAt.fun_sum (u := Finset.univ) fun l _ => (mid l l j k).fun_sub (mid j l l k)).fun_add (HasDerivAt.fun_sum (u := Finset.univ) fun l _ => HasDerivAt.fun_sum (u := Finset.univ) fun m _ => ((sy m j k).fun_mul (sy l l m)).fun_sub ((sy m l k).fun_mul (sy l j m)))
  refine (F.congr_of_eventuallyEq ?_).congr_deriv (by simp only [sy0, ricD])
  filter_upwards [eventually_det_ne hG h q] with s hs
  have hs' : (perturb (eta 4) (onTop g h s) 1 q).det ≠ 0 := by rw [pq]; exact hs
  rw [← onTop_eq, ricci_mid (onTop_smooth hg hh s) hs', one_mul, one_mul]
end near

/-! ## 3. Near an event in free fall -/

/-- What the metric and the field are at a place, at most: `r` is how far the place is from the event. -/
structure Sized (g h : MetricField 4) (q : Coord 4) (C r n₀ n₁ n₂ : ℝ) : Prop where
  C1 : 1 ≤ C
  r0 : 0 ≤ r
  r1 : r ≤ 1
  p0 : 0 ≤ n₀
  p1 : 0 ≤ n₁
  p2 : 0 ≤ n₂
  inv : ∀ a b, |(g q)⁻¹ a b| ≤ C
  flat : ∀ a b, |(g q)⁻¹ a b - eta 4 a b| ≤ C * r ^ 2
  one : ∀ c a b, |coordPartial c (fun p => g p a b) q| ≤ C * r
  two : ∀ c d a b, |coordPartial c (coordPartial d fun p => g p a b) q| ≤ C
  size : ∀ a b, |h q a b| ≤ n₀
  size1 : ∀ c a b, |coordPartial c (fun p => h p a b) q| ≤ n₁
  size2 : ∀ c d a b, |coordPartial c (coordPartial d fun p => h p a b) q| ≤ n₂

section sized
variable {g h : MetricField 4} {q : Coord 4} {C r n₀ n₁ n₂ : ℝ}

/-- **Near an event where the metric is flat to the first order, a field that keeps the vacuum equations of that metric keeps those of flat space, up to a small part.** -/
theorem lin_small (b : Sized g h q C r n₀ n₁ n₂) (hG : (g q).det ≠ 0) (hg : Covariance.SmoothM 2 g q) (hh : Covariance.SmoothM 2 h q) (hs : ∀ p, (h p).IsSymm) (k j : Fin 4)
    (vac : HasDerivAt (fun s : ℝ => ricci (fun p => g p + s • h p) k j q) 0 0) : |linRicci (eta 4) h k j q| ≤ 70000 * C ^ 5 * (r ^ 2 * n₂ + r * n₁ + n₀) := by
  have C1 := b.C1; have r0 := b.r0; have r1 := b.r1; have p0 := b.p0; have p1 := b.p1; have p2 := b.p2
  have C0 : 0 ≤ C := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = r ^ 2 * n₂ + r * n₁ + n₀ := ⟨_, rfl⟩
  have e0 : 0 ≤ r ^ 2 * n₂ := by positivity
  have e1 : 0 ≤ r * n₁ := by positivity
  have E0 : 0 ≤ E := by rw [hE]; positivity
  have lo : ∀ l i j, |lowered g l i j q| ≤ 3 * (C * r) := fun l i j => (bsub (badd (b.one i j l) (b.one j i l)) (b.one l i j)).trans (le_of_eq (by ring))
  have lh : ∀ l i j, |lowered h l i j q| ≤ 3 * n₁ := fun l i j => (bsub (badd (b.size1 i j l) (b.size1 j i l)) (b.size1 l i j)).trans (le_of_eq (by ring))
  have dlo : ∀ a l i j, |coordPartial a (lowered g l i j) q| ≤ 3 * C := fun a l i j => by rw [coordPartial_lowered hg]; exact (bsub (badd (b.two a i j l) (b.two a j i l)) (b.two a l i j)).trans (le_of_eq (by ring))
  have dlh : ∀ a l i j, |coordPartial a (lowered h l i j) q| ≤ 3 * n₂ := fun a l i j => by rw [coordPartial_lowered hh]; exact (bsub (badd (b.size2 a i j l) (b.size2 a j i l)) (b.size2 a l i j)).trans (le_of_eq (by ring))
  have gX : ∀ a i j, |Covariance.dM a g q i j| ≤ C * r := b.one
  have hX : ∀ a i j, |Covariance.dM a h q i j| ≤ n₁ := b.size1
  have iD : ∀ a c, |invD g h q a c| ≤ 16 * (C * n₀ * C) := fun a c => by rw [invD, Matrix.neg_apply, abs_neg]; exact bmat b.inv b.size b.inv a c
  have C2 : C ^ 2 ≤ C ^ 5 := pow_le_pow_right₀ C1 (by norm_num)
  have C3 : C ^ 3 ≤ C ^ 5 := pow_le_pow_right₀ C1 (by norm_num)
  have Cp : 0 ≤ C ^ 5 := by positivity
  have one5 : C ≤ C ^ 5 := by simpa using pow_le_pow_right₀ C1 (by norm_num : 1 ≤ 5)
  have rr : r ^ 2 ≤ 1 := by nlinarith
  -- a symbol's change
  have mid : ∀ a k i j, |midD g h q a k i j - (1 / 2 : ℝ) * ∑ l, eta 4 k l * coordPartial a (lowered h l i j) q| ≤ 3300 * C ^ 5 * E := fun a k i j => by
    have e : midD g h q a k i j - (1 / 2 : ℝ) * ∑ l, eta 4 k l * coordPartial a (lowered h l i j) q = (1 / 2 : ℝ) * ∑ l, (-((invD g h q * Covariance.dM a g q * (g q)⁻¹ + (g q)⁻¹ * Covariance.dM a h q * (g q)⁻¹ + (g q)⁻¹ * Covariance.dM a g q * invD g h q) k l) * lowered g l i j q -
        ((g q)⁻¹ * Covariance.dM a g q * (g q)⁻¹) k l * lowered h l i j q + (invD g h q k l * coordPartial a (lowered g l i j) q + ((g q)⁻¹ k l - eta 4 k l) * coordPartial a (lowered h l i j) q)) := by
      rw [midD, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun l _ => by ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have t : ∀ l, |(-((invD g h q * Covariance.dM a g q * (g q)⁻¹ + (g q)⁻¹ * Covariance.dM a h q * (g q)⁻¹ + (g q)⁻¹ * Covariance.dM a g q * invD g h q) k l) * lowered g l i j q -
        ((g q)⁻¹ * Covariance.dM a g q * (g q)⁻¹) k l * lowered h l i j q + (invD g h q k l * coordPartial a (lowered g l i j) q + ((g q)⁻¹ k l - eta 4 k l) * coordPartial a (lowered h l i j) q))| ≤ 1650 * C ^ 5 * E := fun l => by
      have u1 := bmat iD (gX a) b.inv k l
      have u2 := bmat b.inv (hX a) b.inv k l
      have u3 := bmat b.inv (gX a) iD k l
      have u := badd (badd u1 u2) u3
      have u' : |-((invD g h q * Covariance.dM a g q * (g q)⁻¹ + (g q)⁻¹ * Covariance.dM a h q * (g q)⁻¹ + (g q)⁻¹ * Covariance.dM a g q * invD g h q) k l)| ≤ 16 * (16 * (C * n₀ * C) * (C * r) * C) + 16 * (C * n₁ * C) + 16 * (C * (C * r) * (16 * (C * n₀ * C))) := by
        rw [abs_neg]; exact u
      have w := badd (bsub (bmul u' (lo l i j)) (bmul (bmat b.inv (gX a) b.inv k l) (lh l i j))) (badd (bmul (iD k l) (dlo a l i j)) (bmul (b.flat k l) (dlh a l i j)))
      refine w.trans ?_
      have a1 : (16 * (16 * (C * n₀ * C) * (C * r) * C) + 16 * (C * n₁ * C) + 16 * (C * (C * r) * (16 * (C * n₀ * C)))) * (3 * (C * r)) + 16 * (C * (C * r) * C) * (3 * n₁) + (16 * (C * n₀ * C) * (3 * C) + C * r ^ 2 * (3 * n₂)) =
          1536 * (C ^ 5 * (r ^ 2 * n₀)) + 96 * (C ^ 3 * (r * n₁)) + 48 * (C ^ 3 * n₀) + 3 * (C * (r ^ 2 * n₂)) := by ring
      refine (le_of_eq a1).trans ?_
      have b1 : C ^ 5 * (r ^ 2 * n₀) ≤ C ^ 5 * n₀ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left p0 rr) Cp
      have b2 := mul_le_mul_of_nonneg_right C3 e1
      have b3 := mul_le_mul_of_nonneg_right C3 p0
      have b4 := mul_le_mul_of_nonneg_right one5 e0
      have s1 := mul_nonneg Cp e0; have s2 := mul_nonneg Cp e1; have s3 := mul_nonneg Cp p0
      have : 1650 * C ^ 5 * E = 1650 * (C ^ 5 * (r ^ 2 * n₂)) + 1650 * (C ^ 5 * (r * n₁)) + 1650 * (C ^ 5 * n₀) := by rw [hE]; ring
      rw [this]; linarith
    linarith [bsum t]
  -- the symbols themselves
  have s0 : ∀ k i j, |sym0 g q k i j| ≤ 6 * C ^ 2 * r := fun k i j => by
    rw [sym0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [bsum fun l => bmul (b.inv k l) (lo l i j), (by ring : C * (3 * (C * r)) = 3 * C ^ 2 * r)]
  have sD : ∀ k i j, |symD g h q k i j| ≤ 96 * (C ^ 3 * (r * n₀)) + 6 * (C * n₁) := fun k i j => by
    rw [symD, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [bsum fun l => badd (bmul (iD k l) (lo l i j)) (bmul (b.inv k l) (lh l i j)), (by ring : 16 * (C * n₀ * C) * (3 * (C * r)) + C * (3 * n₁) = 48 * (C ^ 3 * (r * n₀)) + 3 * (C * n₁))]
  have pr : ∀ k i j k' i' j', |symD g h q k i j * sym0 g q k' i' j'| ≤ 612 * C ^ 5 * E := fun k i j k' i' j' => by
    refine (bmul (sD k i j) (s0 k' i' j')).trans ?_
    have a1 : (96 * (C ^ 3 * (r * n₀)) + 6 * (C * n₁)) * (6 * C ^ 2 * r) = 576 * (C ^ 5 * (r ^ 2 * n₀)) + 36 * (C ^ 3 * (r * n₁)) := by ring
    refine (le_of_eq a1).trans ?_
    have b1 : C ^ 5 * (r ^ 2 * n₀) ≤ C ^ 5 * n₀ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left p0 rr) Cp
    have b2 := mul_le_mul_of_nonneg_right C3 e1
    have s1 := mul_nonneg Cp e0; have s2 := mul_nonneg Cp e1; have s3 := mul_nonneg Cp p0
    have : 612 * C ^ 5 * E = 612 * (C ^ 5 * (r ^ 2 * n₂)) + 612 * (C ^ 5 * (r * n₁)) + 612 * (C ^ 5 * n₀) := by rw [hE]; ring
    rw [this]; linarith
  -- together
  have D0 : ricD g h q k j = 0 := (ric_change hG hg hh k j).unique vac
  have L : linRicci (eta 4) h k j q = ∑ l, ((1 / 2 : ℝ) * ∑ m, eta 4 l m * coordPartial l (lowered h m j k) q - (1 / 2 : ℝ) * ∑ m, eta 4 l m * coordPartial j (lowered h m l k) q) := by
    rw [← lin_mid eta_det_ne eta_isSymm hs hh k j]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [midSym, zero_smul, Matrix.mul_zero, Matrix.zero_mul, neg_zero, Matrix.zero_apply, zero_mul, zero_add, eta_inv]
  have e : linRicci (eta 4) h k j q = -(∑ l, ((midD g h q l l j k - (1 / 2 : ℝ) * ∑ m, eta 4 l m * coordPartial l (lowered h m j k) q) - (midD g h q j l l k - (1 / 2 : ℝ) * ∑ m, eta 4 l m * coordPartial j (lowered h m l k) q)) +
      ∑ l, ∑ m, (symD g h q m j k * sym0 g q l l m + sym0 g q m j k * symD g h q l l m - (symD g h q m l k * sym0 g q l j m + sym0 g q m l k * symD g h q l j m))) := by
    rw [L]; rw [ricD] at D0
    simp only [Finset.sum_sub_distrib] at D0 ⊢
    linear_combination D0
  rw [e, abs_neg]
  have t1 := bsum fun l => bsub (mid l l j k) (mid j l l k)
  have pr' : ∀ k i j k' i' j', |sym0 g q k' i' j' * symD g h q k i j| ≤ 612 * C ^ 5 * E := fun k i j k' i' j' => by rw [mul_comm]; exact pr k i j k' i' j'
  have t2 := bsum fun l => bsum fun m => bsub (badd (pr m j k l l m) (pr' l l m m j k)) (badd (pr m l k l j m) (pr' l j m m l k))
  refine (badd t1 t2).trans ?_
  rw [← hE]
  have := mul_nonneg Cp E0
  linarith [(by ring : 4 * (3300 * C ^ 5 * E + 3300 * C ^ 5 * E) + 4 * (4 * (612 * C ^ 5 * E + 612 * C ^ 5 * E + (612 * C ^ 5 * E + 612 * C ^ 5 * E))) = 65568 * (C ^ 5 * E)), (by ring : 70000 * C ^ 5 * E = 70000 * (C ^ 5 * E))]
end sized

/-- **A metric that is flat to the first order at an event**: normal coordinates, those of one who falls freely there. -/
structure NormalAt (g : MetricField 4) : Prop where
  smooth : ∀ a b, ContDiffAt ℝ ∞ (fun p => g p a b) 0
  flat : g 0 = eta 4
  still : ∀ c a b, coordPartial c (fun p => g p a b) 0 = 0

theorem two_top : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : ((2 : ℕ) : ℕ∞) ≤ ⊤)

theorem le_sum2 {K : Fin 4 → Fin 4 → ℝ} (h : ∀ a b, 0 ≤ K a b) (a b : Fin 4) : K a b ≤ ∑ a, ∑ b, K a b :=
  (Finset.single_le_sum (f := fun b => K a b) (fun b _ => h a b) (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, K a b) (fun a _ => Finset.sum_nonneg fun b _ => h a b) (Finset.mem_univ a))

section normal
variable {g : MetricField 4}

theorem NormalAt.sm (n : NormalAt g) : Covariance.SmoothM 2 g 0 := fun a b => (n.smooth a b).of_le two_top

/-- The first changes, by the second. -/
theorem normal_one (n : NormalAt g) : ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ q in 𝓝 (0 : Coord 4), ∀ a b, ‖fderiv ℝ (fun p => g p a b) q‖ ≤ S * ‖q‖ := by
  have one : ∀ a b, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ q in 𝓝 (0 : Coord 4), ‖fderiv ℝ (fun p => g p a b) q‖ ≤ K * ‖q‖ := fun a b => by
    have f0 : fderiv ℝ (fun p => g p a b) 0 = 0 := by ext v; rw [Covariance.fderiv_vec]; simp [n.still]
    have c1 : ContDiffAt ℝ 1 (fderiv ℝ fun p => g p a b) 0 := (n.sm a b).fderiv_right (by norm_num)
    obtain ⟨K, t, ht, hK⟩ := c1.exists_lipschitzOnWith
    refine ⟨K, K.2, ?_⟩
    filter_upwards [ht] with q hq
    have := hK.dist_le_mul q hq 0 (mem_of_mem_nhds ht)
    rwa [f0, dist_zero_right, dist_zero_right] at this
  choose K K0 hK using one
  refine ⟨∑ a, ∑ b, K a b, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => K0 a b, ?_⟩
  filter_upwards [eventually_all.2 fun a => eventually_all.2 fun b => hK a b] with q hq a b
  exact (hq a b).trans (mul_le_mul_of_nonneg_right (le_sum2 K0 a b) (norm_nonneg _))

/-- The second changes are bounded. -/
theorem normal_two (n : NormalAt g) : ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ q in 𝓝 (0 : Coord 4), ∀ c d a b, |coordPartial c (coordPartial d fun p => g p a b) q| ≤ T := by
  have two : ∀ c d a b, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ q in 𝓝 (0 : Coord 4), |coordPartial c (coordPartial d fun p => g p a b) q| ≤ B := fun c d a b => by
    have h1 : ContDiffAt ℝ 1 (coordPartial d fun p => g p a b) 0 := Calculus.contDiffAt_coordPartial (n.sm a b) (by norm_num) d
    have h2 : ContDiffAt ℝ 0 (coordPartial c (coordPartial d fun p => g p a b)) 0 := Calculus.contDiffAt_coordPartial h1 (by norm_num) c
    exact ⟨|coordPartial c (coordPartial d fun p => g p a b) 0| + 1, by positivity, h2.continuousAt.abs.eventually (ge_mem_nhds (lt_add_one _))⟩
  choose B B0 hB using two
  refine ⟨∑ c, ∑ d, ∑ a, ∑ b, B c d a b, Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => B0 c d a b, ?_⟩
  filter_upwards [eventually_all.2 fun c => eventually_all.2 fun d => eventually_all.2 fun a => eventually_all.2 fun b => hB c d a b] with q hq c d a b
  exact (hq c d a b).trans ((le_sum2 (B0 c d) a b).trans (le_sum2 (K := fun c d => ∑ a, ∑ b, B c d a b) (fun c d => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => B0 c d a b) c d))

/-- And so is the inverse. -/
theorem normal_inv (n : NormalAt g) : ∀ᶠ q in 𝓝 (0 : Coord 4), (g q).det ≠ 0 ∧ Covariance.SmoothM 2 g q ∧ ∀ a b, |(g q)⁻¹ a b| ≤ 2 := by
  have d0 : (g 0).det ≠ 0 := by rw [n.flat]; exact eta_det_ne
  have inv : ∀ a b, ∀ᶠ q in 𝓝 (0 : Coord 4), |(g q)⁻¹ a b| ≤ 2 := fun a b => by
    have c : ContinuousAt (fun q => (g q)⁻¹ a b) 0 := ((n.sm.inv d0) a b).continuousAt
    have v : |(g 0)⁻¹ a b| < 2 := by
      rw [n.flat, eta_inv, eta, Matrix.diagonal_apply]; split_ifs <;> norm_num
    exact c.abs.eventually (ge_mem_nhds v)
  have smn : ∀ᶠ q in 𝓝 (0 : Coord 4), Covariance.SmoothM 2 g q := eventually_all.2 fun a => eventually_all.2 fun b => (n.sm a b).eventually (by norm_num)
  exact ((Covariance.smooth_det n.sm).continuousAt.eventually_ne d0).and (smn.and (eventually_all.2 fun a => eventually_all.2 fun b => inv a b))

theorem eta_le (a b : Fin 4) : |eta 4 a b| ≤ 1 := by rw [eta, Matrix.diagonal_apply]; split_ifs <;> norm_num

/-- The inverse is as flat as the metric. -/
theorem inv_flat {q : Coord 4} {S : ℝ} (hd : (g q).det ≠ 0) (hi : ∀ a b, |(g q)⁻¹ a b| ≤ 2) (hz : ∀ a b, |(g q - eta 4) a b| ≤ S) (a b : Fin 4) : |(g q)⁻¹ a b - eta 4 a b| ≤ 32 * S := by
  have pe : perturb (eta 4) (fun p => g p - eta 4) 1 q = g q := by simp [perturb]
  have st := inv_step (h := fun p => g p - eta 4) (p := q) eta_det_ne (by rw [pe]; exact hd)
  rw [pe, one_smul, eta_inv] at st
  have e : (g q)⁻¹ a b - eta 4 a b = -(eta 4 * (g q - eta 4) * (g q)⁻¹) a b := by
    have := congrFun (congrFun st a) b; rw [Matrix.sub_apply] at this; linarith
  rw [e, abs_neg]
  exact (bmat eta_le hz hi a b).trans (le_of_eq (by ring))

/-- **Near such an event the metric is as flat as that.** -/
theorem normal_sized (n : NormalAt g) : ∃ C r₀ : ℝ, 1 ≤ C ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ q : Coord 4, ‖q‖ < r₀ → (g q).det ≠ 0 ∧ Covariance.SmoothM 2 g q ∧ (∀ a b, |(g q)⁻¹ a b| ≤ C) ∧ (∀ a b, |(g q)⁻¹ a b - eta 4 a b| ≤ C * ‖q‖ ^ 2) ∧
    (∀ c a b, |coordPartial c (fun p => g p a b) q| ≤ C * ‖q‖) ∧ ∀ c d a b, |coordPartial c (coordPartial d fun p => g p a b) q| ≤ C := by
  obtain ⟨S, S0, hS⟩ := normal_one n
  obtain ⟨T, T0, hT⟩ := normal_two n
  obtain ⟨R, R0, hR⟩ := Metric.eventually_nhds_iff_ball.1 (hS.and (hT.and (normal_inv n)))
  refine ⟨2 + T + 32 * S, min R 1, by linarith, lt_min R0 one_pos, min_le_right _ _, fun q hq => ?_⟩
  have qR : ∀ y : Coord 4, ‖y‖ ≤ ‖q‖ → y ∈ Metric.ball (0 : Coord 4) R := fun y hy => mem_ball_zero_iff.2 (hy.trans_lt (hq.trans_le (min_le_left _ _)))
  obtain ⟨h1, h2, h5, h4, h3⟩ := hR q (qR q le_rfl)
  have q0 := norm_nonneg q
  have first : ∀ c a b, |coordPartial c (fun p => g p a b) q| ≤ S * ‖q‖ := fun c a b => by
    have := (fderiv ℝ (fun p => g p a b) q).le_opNorm (Pi.single c 1)
    rw [show ‖(Pi.single c 1 : Coord 4)‖ = 1 by rw [Pi.norm_single]; simp, mul_one] at this
    exact this.trans (h1 a b)
  have zero : ∀ a b, |(g q - eta 4) a b| ≤ S * ‖q‖ ^ 2 := fun a b => by
    have m := (convex_closedBall (0 : Coord 4) ‖q‖).norm_image_sub_le_of_norm_fderiv_le (f := fun p => g p a b) (C := S * ‖q‖) (x := 0) (y := q)
      (fun y hy => ((hR y (qR y (mem_closedBall_zero_iff.1 hy))).2.2.2.1 a b).differentiableAt (by norm_num))
      (fun y hy => ((hR y (qR y (mem_closedBall_zero_iff.1 hy))).1 a b).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hy) S0)) (Metric.mem_closedBall_self q0) (mem_closedBall_zero_iff.2 le_rfl)
    rw [n.flat, sub_zero, Real.norm_eq_abs] at m
    rw [Matrix.sub_apply]; exact m.trans (le_of_eq (by ring))
  have s2 := sq_nonneg ‖q‖
  refine ⟨h5, h4, fun a b => (h3 a b).trans (by linarith), fun a b => (inv_flat h5 h3 zero a b).trans ?_, fun c a b => (first c a b).trans (mul_le_mul_of_nonneg_right (by linarith) q0), fun c d a b => (h2 c d a b).trans (by linarith)⟩
  have := mul_le_mul_of_nonneg_right (by linarith : 32 * S ≤ 2 + T + 32 * S) s2
  linarith
end normal

end RH.PairWaves

end

#print axioms RH.PairWaves.inv_change
#print axioms RH.PairWaves.ric_change
#print axioms RH.PairWaves.lin_small
#print axioms RH.PairWaves.normal_sized
