import Vendor.Whole.Jan01.PairWaves.Momentum

/-!
# The first-order vacuum equations near an event, with the curvature kept

**Draft of 2027-01-02, not built yet**: nothing here is proved until it compiles. It is not in `Vendor.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus

/-! ## 1. What the curvature adds -/

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℝ

/-- The lowered symbols of first changes `J c a b`. -/
def low1 (J : Fin 4 → Mat4) (l i j : Fin 4) : ℝ := J i j l + J j i l - J l i j

/-- The symbols of them, by flat rulers. -/
def syB (J : Fin 4 → Mat4) (k i j : Fin 4) : ℝ := (1 / 2 : ℝ) * ∑ l, eta 4 k l * low1 J l i j

/-- The part of the change of a symbol that holds both fields once. -/
def midB (g₀ : Mat4) (g₁ : Fin 4 → Mat4) (g₂ : Fin 4 → Fin 4 → Mat4) (h₀ : Mat4) (h₁ : Fin 4 → Mat4) (h₂ : Fin 4 → Fin 4 → Mat4) (a k i j : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (-((eta 4 * h₁ a * eta 4) k l * low1 g₁ l i j) - (eta 4 * g₁ a * eta 4) k l * low1 h₁ l i j - (eta 4 * h₀ * eta 4) k l * low1 (g₂ a) l i j - (eta 4 * g₀ * eta 4) k l * low1 (h₂ a) l i j)

/-- **The Ricci tensor of two small fields, with each of them once**, in the fields and their first and second changes. -/
def bil (g₀ : Mat4) (g₁ : Fin 4 → Mat4) (g₂ : Fin 4 → Fin 4 → Mat4) (h₀ : Mat4) (h₁ : Fin 4 → Mat4) (h₂ : Fin 4 → Fin 4 → Mat4) (k j : Fin 4) : ℝ :=
  ∑ l, (midB g₀ g₁ g₂ h₀ h₁ h₂ l l j k - midB g₀ g₁ g₂ h₀ h₁ h₂ j l l k) + ∑ l, ∑ m, (syB h₁ m j k * syB g₁ l l m + syB g₁ m j k * syB h₁ l l m - (syB h₁ m l k * syB g₁ l j m + syB g₁ m l k * syB h₁ l j m))

section bil
variable {g₀ g₀' h₀ h₀' : Mat4} {g₁ g₁' h₁ h₁' : Fin 4 → Mat4} {g₂ g₂' h₂ h₂' : Fin 4 → Fin 4 → Mat4}

theorem low1_sub (J J' : Fin 4 → Mat4) (l i j : Fin 4) : low1 (J - J') l i j = low1 J l i j - low1 J' l i j := by simp only [low1, Pi.sub_apply, Matrix.sub_apply]; ring
theorem syB_sub (J J' : Fin 4 → Mat4) (k i j : Fin 4) : syB (J - J') k i j = syB J k i j - syB J' k i j := by
  rw [syB, syB, syB, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1; exact Finset.sum_congr rfl fun l _ => by rw [low1_sub]; ring

theorem bil_sub_left (k j : Fin 4) : bil (g₀ - g₀') (g₁ - g₁') (g₂ - g₂') h₀ h₁ h₂ k j = bil g₀ g₁ g₂ h₀ h₁ h₂ k j - bil g₀' g₁' g₂' h₀ h₁ h₂ k j := by
  have m : ∀ a k i j, midB (g₀ - g₀') (g₁ - g₁') (g₂ - g₂') h₀ h₁ h₂ a k i j = midB g₀ g₁ g₂ h₀ h₁ h₂ a k i j - midB g₀' g₁' g₂' h₀ h₁ h₂ a k i j := fun a k i j => by
    rw [midB, midB, midB, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Pi.sub_apply, Pi.sub_apply, low1_sub, low1_sub]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]; ring
  simp only [bil, m, syB_sub]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun l _ => by ring
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ => by ring

theorem bil_sub_right (k j : Fin 4) : bil g₀ g₁ g₂ (h₀ - h₀') (h₁ - h₁') (h₂ - h₂') k j = bil g₀ g₁ g₂ h₀ h₁ h₂ k j - bil g₀ g₁ g₂ h₀' h₁' h₂' k j := by
  have m : ∀ a k i j, midB g₀ g₁ g₂ (h₀ - h₀') (h₁ - h₁') (h₂ - h₂') a k i j = midB g₀ g₁ g₂ h₀ h₁ h₂ a k i j - midB g₀ g₁ g₂ h₀' h₁' h₂' a k i j := fun a k i j => by
    rw [midB, midB, midB, ← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Pi.sub_apply, Pi.sub_apply, low1_sub, low1_sub]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]; ring
  simp only [bil, m, syB_sub]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun l _ => by ring
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun m _ => by ring

theorem bneg {a α : ℝ} (h : |a| ≤ α) : |-a| ≤ α := by rwa [abs_neg]

theorem eta_one (a b : Fin 4) : |eta 4 a b| ≤ 1 := eta_le a b

theorem low1_le {J : Fin 4 → Mat4} {c : ℝ} (h : ∀ x a b, |J x a b| ≤ c) (l i j : Fin 4) : |low1 J l i j| ≤ 3 * c := (bsub (badd (h i j l) (h j i l)) (h l i j)).trans (le_of_eq (by ring))
theorem syB_le {J : Fin 4 → Mat4} {c : ℝ} (h : ∀ x a b, |J x a b| ≤ c) (k i j : Fin 4) : |syB J k i j| ≤ 6 * c := by
  rw [syB, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith [bsum fun l => bmul (eta_one k l) (low1_le h l i j)]

theorem dsum {f : Fin 4 → Fin 4 → ℝ} {c : ℝ} (h : ∀ i j, |f i j| ≤ c) : |∑ i, ∑ j, f i j| ≤ 16 * c := (bsum fun i => bsum fun j => h i j).trans (le_of_eq (by ring))

/-- **Its size**: each product has two changes in all. -/
theorem bil_le {G₀ G₁ G₂ H₀ H₁ H₂ : ℝ} (a0 : ∀ a b, |g₀ a b| ≤ G₀) (a1 : ∀ c a b, |g₁ c a b| ≤ G₁) (a2 : ∀ c d a b, |g₂ c d a b| ≤ G₂) (b0 : ∀ a b, |h₀ a b| ≤ H₀) (b1 : ∀ c a b, |h₁ c a b| ≤ H₁) (b2 : ∀ c d a b, |h₂ c d a b| ≤ H₂) (k j : Fin 4) :
    |bil g₀ g₁ g₂ h₀ h₁ h₂ k j| ≤ 4000 * (G₀ * H₂ + G₁ * H₁ + G₂ * H₀) := by
  have p0 := (abs_nonneg _).trans (a0 0 0); have p1 := (abs_nonneg _).trans (a1 0 0 0); have p2 := (abs_nonneg _).trans (a2 0 0 0 0)
  have q0 := (abs_nonneg _).trans (b0 0 0); have q1 := (abs_nonneg _).trans (b1 0 0 0); have q2 := (abs_nonneg _).trans (b2 0 0 0 0)
  have m : ∀ a k i j, |midB g₀ g₁ g₂ h₀ h₁ h₂ a k i j| ≤ 192 * (G₁ * H₁) + 96 * (G₀ * H₂) + 96 * (G₂ * H₀) := fun a k i j => by
    rw [midB, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have t := fun l => bsub (bsub (bsub (bneg (bmul (bmat eta_one (b1 a) eta_one k l) (low1_le a1 l i j))) (bmul (bmat eta_one (a1 a) eta_one k l) (low1_le b1 l i j))) (bmul (bmat eta_one b0 eta_one k l) (low1_le (a2 a) l i j))) (bmul (bmat eta_one a0 eta_one k l) (low1_le (b2 a) l i j))
    have := bsum t; linarith
  have s := fun k i j k' i' j' => bmul (syB_le b1 k i j) (syB_le a1 k' i' j')
  have s' := fun k i j k' i' j' => bmul (syB_le a1 k i j) (syB_le b1 k' i' j')
  have u := badd (bsum fun l => bsub (m l l j k) (m j l l k)) (dsum fun l m => bsub (badd (s m j k l l m) (s' m j k l l m)) (badd (s m l k l j m) (s' m l k l j m)))
  refine (show |bil g₀ g₁ g₂ h₀ h₁ h₂ k j| ≤ _ from u).trans ?_
  have := mul_nonneg p0 q2; have := mul_nonneg p1 q1; have := mul_nonneg p2 q0
  linarith
end bil

/-! ## 2. The equations near an event, one step further -/

section next
variable {g h : MetricField 4} {q : Coord 4} {C r n₀ n₁ n₂ : ℝ}

/-- The first and second changes of a field at a place. -/
def jet1 (f : MetricField 4) (q : Coord 4) (c : Fin 4) : Mat4 := Matrix.of fun a b => coordPartial c (fun p => f p a b) q
def jet2 (f : MetricField 4) (q : Coord 4) (c d : Fin 4) : Mat4 := Matrix.of fun a b => coordPartial c (coordPartial d fun p => f p a b) q

/-- **Near an event where the metric is flat to the first order, a field that keeps the vacuum equations of that metric fails those of flat space by `bil`**, up to what is smaller by the square of the distance. -/
theorem lin_next (b : Sized g h q C r n₀ n₁ n₂) (flat2 : ∀ a c, |((g q)⁻¹ - eta 4 + eta 4 * (g q - eta 4) * eta 4) a c| ≤ C * r ^ 4) (hG : (g q).det ≠ 0) (hg : Covariance.SmoothM 2 g q) (hh : Covariance.SmoothM 2 h q) (hs : ∀ p, (h p).IsSymm) (k j : Fin 4)
    (vac : HasDerivAt (fun s : ℝ => ricci (fun p => g p + s • h p) k j q) 0 0) :
    |linRicci (eta 4) h k j q + bil (g q - eta 4) (jet1 g q) (jet2 g q) (h q) (jet1 h q) (jet2 h q) k j| ≤ 70000 * C ^ 6 * (r ^ 4 * n₂ + r ^ 3 * n₁ + r ^ 2 * n₀) := by
  have C1 := b.C1; have r0 := b.r0; have r1 := b.r1; have p0 := b.p0; have p1 := b.p1; have p2 := b.p2
  have C0 : 0 ≤ C := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = r ^ 4 * n₂ + r ^ 3 * n₁ + r ^ 2 * n₀ := ⟨_, rfl⟩
  have Cp : ∀ n, n ≤ 6 → C ^ n ≤ C ^ 6 := fun n hn => pow_le_pow_right₀ C1 hn
  -- each product that comes is one of the three
  have t0 : ∀ n, n ≤ 6 → C ^ n * (r ^ 2 * n₀) ≤ C ^ 6 * (r ^ 2 * n₀) := fun n hn => mul_le_mul_of_nonneg_right (Cp n hn) (by positivity)
  have t1 : ∀ n, n ≤ 6 → C ^ n * (r ^ 3 * n₁) ≤ C ^ 6 * (r ^ 3 * n₁) := fun n hn => mul_le_mul_of_nonneg_right (Cp n hn) (by positivity)
  have t2 : ∀ n, n ≤ 6 → C ^ n * (r ^ 4 * n₂) ≤ C ^ 6 * (r ^ 4 * n₂) := fun n hn => mul_le_mul_of_nonneg_right (Cp n hn) (by positivity)
  have w0 : 0 ≤ C ^ 6 * (r ^ 2 * n₀) := by positivity
  have w1 : 0 ≤ C ^ 6 * (r ^ 3 * n₁) := by positivity
  have w2 : 0 ≤ C ^ 6 * (r ^ 4 * n₂) := by positivity
  have EE : C ^ 6 * E = C ^ 6 * (r ^ 4 * n₂) + C ^ 6 * (r ^ 3 * n₁) + C ^ 6 * (r ^ 2 * n₀) := by rw [hE]; ring
  have e1 := eta_one
  have lo : ∀ l i j, |lowered g l i j q| ≤ 3 * (C * r) := fun l i j => low1_le (J := jet1 g q) b.one l i j
  have lh : ∀ l i j, |lowered h l i j q| ≤ 3 * n₁ := fun l i j => low1_le (J := jet1 h q) b.size1 l i j
  have dlo : ∀ a l i j, |coordPartial a (lowered g l i j) q| ≤ 3 * C := fun a l i j => by rw [coordPartial_lowered hg]; exact low1_le (J := jet2 g q a) (b.two a) l i j
  have dlh : ∀ a l i j, |coordPartial a (lowered h l i j) q| ≤ 3 * n₂ := fun a l i j => by rw [coordPartial_lowered hh]; exact low1_le (J := jet2 h q a) (b.size2 a) l i j
  have gX : ∀ a i j, |Covariance.dM a g q i j| ≤ C * r := b.one
  have hX : ∀ a i j, |Covariance.dM a h q i j| ≤ n₁ := b.size1
  have iD : ∀ a c, |invD g h q a c| ≤ 16 * (C * n₀ * C) := fun a c => by rw [invD, Matrix.neg_apply, abs_neg]; exact bmat b.inv b.size b.inv a c
  obtain ⟨X, hX'⟩ : ∃ X, X = (g q)⁻¹ := ⟨_, rfl⟩
  have Xb : ∀ a c, |X a c| ≤ C := by rw [hX']; exact b.inv
  have Xf : ∀ a c, |(X - eta 4) a c| ≤ C * r ^ 2 := by rw [hX']; exact b.flat
  have X2 : ∀ a c, |(X - eta 4 + eta 4 * (g q - eta 4) * eta 4) a c| ≤ C * r ^ 4 := by rw [hX']; exact flat2
  -- a symbol's change
  have mid : ∀ a k i j, |midD g h q a k i j - (1 / 2 : ℝ) * ∑ l, eta 4 k l * coordPartial a (lowered h l i j) q - midB (g q - eta 4) (jet1 g q) (jet2 g q) (h q) (jet1 h q) (jet2 h q) a k i j| ≤ 3300 * (C ^ 6 * E) := fun a k i j => by
    have e : midD g h q a k i j - (1 / 2 : ℝ) * ∑ l, eta 4 k l * coordPartial a (lowered h l i j) q - midB (g q - eta 4) (jet1 g q) (jet2 g q) (h q) (jet1 h q) (jet2 h q) a k i j = (1 / 2 : ℝ) * ∑ l,
        (-((invD g h q * Covariance.dM a g q * X + X * Covariance.dM a g q * invD g h q + (X - eta 4) * Covariance.dM a h q * X + eta 4 * Covariance.dM a h q * (X - eta 4)) k l * lowered g l i j q) - ((X - eta 4) * Covariance.dM a g q * X + eta 4 * Covariance.dM a g q * (X - eta 4)) k l * lowered h l i j q +
          (-(((X - eta 4) * h q * X + eta 4 * h q * (X - eta 4)) k l * coordPartial a (lowered g l i j) q) + (X - eta 4 + eta 4 * (g q - eta 4) * eta 4) k l * coordPartial a (lowered h l i j) q)) := by
      rw [midD, midB, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      have j1 : low1 (jet1 g q) l i j = lowered g l i j q := rfl
      have j2 : low1 (jet1 h q) l i j = lowered h l i j q := rfl
      have j3 : low1 (jet2 g q a) l i j = coordPartial a (lowered g l i j) q := by rw [coordPartial_lowered hg]; rfl
      have j4 : low1 (jet2 h q a) l i j = coordPartial a (lowered h l i j) q := by rw [coordPartial_lowered hh]; rfl
      have j5 : jet1 g q a = Covariance.dM a g q := rfl
      have j6 : jet1 h q a = Covariance.dM a h q := rfl
      have i1 : invD g h q k l = -((X * h q * X) k l) := by rw [invD, Matrix.neg_apply, hX']
      rw [j1, j2, j3, j4, j5, j6, ← hX', i1]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_apply, Matrix.sub_apply]; ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have t : ∀ l, |(-((invD g h q * Covariance.dM a g q * X + X * Covariance.dM a g q * invD g h q + (X - eta 4) * Covariance.dM a h q * X + eta 4 * Covariance.dM a h q * (X - eta 4)) k l * lowered g l i j q) - ((X - eta 4) * Covariance.dM a g q * X + eta 4 * Covariance.dM a g q * (X - eta 4)) k l * lowered h l i j q +
          (-(((X - eta 4) * h q * X + eta 4 * h q * (X - eta 4)) k l * coordPartial a (lowered g l i j) q) + (X - eta 4 + eta 4 * (g q - eta 4) * eta 4) k l * coordPartial a (lowered h l i j) q))| ≤ 1650 * (C ^ 6 * E) := fun l => by
      have u1 := badd (badd (badd (bmat iD (gX a) Xb k l) (bmat Xb (gX a) iD k l)) (bmat Xf (hX a) Xb k l)) (bmat e1 (hX a) Xf k l)
      have u2 := badd (bmat Xf (gX a) Xb k l) (bmat e1 (gX a) Xf k l)
      have u3 := badd (bmat Xf b.size Xb k l) (bmat e1 b.size Xf k l)
      have v1 : |(invD g h q * Covariance.dM a g q * X + X * Covariance.dM a g q * invD g h q + (X - eta 4) * Covariance.dM a h q * X + eta 4 * Covariance.dM a h q * (X - eta 4)) k l| ≤ _ := u1
      have v2 : |((X - eta 4) * Covariance.dM a g q * X + eta 4 * Covariance.dM a g q * (X - eta 4)) k l| ≤ _ := u2
      have v3 : |((X - eta 4) * h q * X + eta 4 * h q * (X - eta 4)) k l| ≤ _ := u3
      have w := badd (bsub (bneg (bmul v1 (lo l i j))) (bmul v2 (lh l i j))) (badd (bneg (bmul v3 (dlo a l i j))) (bmul (X2 k l) (dlh a l i j)))
      refine w.trans ?_
      have a1 : (16 * (16 * (C * n₀ * C) * (C * r) * C) + 16 * (C * (C * r) * (16 * (C * n₀ * C))) + 16 * (C * r ^ 2 * n₁ * C) + 16 * (1 * n₁ * (C * r ^ 2))) * (3 * (C * r)) + (16 * (C * r ^ 2 * (C * r) * C) + 16 * (1 * (C * r) * (C * r ^ 2))) * (3 * n₁) +
          ((16 * (C * r ^ 2 * n₀ * C) + 16 * (1 * n₀ * (C * r ^ 2))) * (3 * C) + C * r ^ 4 * (3 * n₂)) =
          1536 * (C ^ 5 * (r ^ 2 * n₀)) + 96 * (C ^ 3 * (r ^ 3 * n₁)) + 96 * (C ^ 2 * (r ^ 3 * n₁)) + 48 * (C ^ 3 * (r ^ 2 * n₀)) + 48 * (C ^ 2 * (r ^ 2 * n₀)) + 3 * (C ^ 1 * (r ^ 4 * n₂)) := by ring
      refine (le_of_eq a1).trans ?_
      rw [EE]
      linarith [t0 5 (by norm_num), t0 3 (by norm_num), t0 2 (by norm_num), t1 3 (by norm_num), t1 2 (by norm_num), t2 1 (by norm_num)]
    linarith [bsum t]
  -- the symbols themselves
  have s0 : ∀ k i j, |sym0 g q k i j| ≤ 6 * (C ^ 2 * r) := fun k i j => by
    rw [sym0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [bsum fun l => bmul (b.inv k l) (lo l i j), (by ring : C * (3 * (C * r)) = 3 * (C ^ 2 * r))]
  have sg : ∀ k i j, |sym0 g q k i j - syB (jet1 g q) k i j| ≤ 6 * (C ^ 2 * r ^ 3) := fun k i j => by
    have e : sym0 g q k i j - syB (jet1 g q) k i j = (1 / 2 : ℝ) * ∑ l, (X - eta 4) k l * lowered g l i j q := by
      rw [sym0, syB, ← mul_sub, ← Finset.sum_sub_distrib, hX']; congr 1; exact Finset.sum_congr rfl fun l _ => by rw [Matrix.sub_apply, sub_mul]; rfl
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [bsum fun l => bmul (Xf k l) (lo l i j), (by ring : C * r ^ 2 * (3 * (C * r)) = 3 * (C ^ 2 * r ^ 3))]
  have sh : ∀ k i j, |symD g h q k i j - syB (jet1 h q) k i j| ≤ 96 * (C ^ 3 * (r * n₀)) + 6 * (C * (r ^ 2 * n₁)) := fun k i j => by
    have e : symD g h q k i j - syB (jet1 h q) k i j = (1 / 2 : ℝ) * ∑ l, (invD g h q k l * lowered g l i j q + (X - eta 4) k l * lowered h l i j q) := by
      rw [symD, syB, ← mul_sub, ← Finset.sum_sub_distrib, hX']; congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show low1 (jet1 h q) l i j = lowered h l i j q from rfl, Matrix.sub_apply]; ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [bsum fun l => badd (bmul (iD k l) (lo l i j)) (bmul (Xf k l) (lh l i j)), (by ring : 16 * (C * n₀ * C) * (3 * (C * r)) + C * r ^ 2 * (3 * n₁) = 48 * (C ^ 3 * (r * n₀)) + 3 * (C * (r ^ 2 * n₁)))]
  have yh : ∀ k i j, |syB (jet1 h q) k i j| ≤ 6 * n₁ := fun k i j => syB_le b.size1 k i j
  have pr : ∀ k i j k' i' j', |symD g h q k i j * sym0 g q k' i' j' - syB (jet1 h q) k i j * syB (jet1 g q) k' i' j'| ≤ 650 * (C ^ 6 * E) := fun k i j k' i' j' => by
    have e : symD g h q k i j * sym0 g q k' i' j' - syB (jet1 h q) k i j * syB (jet1 g q) k' i' j' = (symD g h q k i j - syB (jet1 h q) k i j) * sym0 g q k' i' j' + syB (jet1 h q) k i j * (sym0 g q k' i' j' - syB (jet1 g q) k' i' j') := by ring
    rw [e]
    refine (badd (bmul (sh k i j) (s0 k' i' j')) (bmul (yh k i j) (sg k' i' j'))).trans ?_
    have a1 : (96 * (C ^ 3 * (r * n₀)) + 6 * (C * (r ^ 2 * n₁))) * (6 * (C ^ 2 * r)) + 6 * n₁ * (6 * (C ^ 2 * r ^ 3)) = 576 * (C ^ 5 * (r ^ 2 * n₀)) + 36 * (C ^ 3 * (r ^ 3 * n₁)) + 36 * (C ^ 2 * (r ^ 3 * n₁)) := by ring
    refine (le_of_eq a1).trans ?_
    rw [EE]; linarith [t0 5 (by norm_num), t1 3 (by norm_num), t1 2 (by norm_num)]
  have pr' : ∀ k i j k' i' j', |sym0 g q k' i' j' * symD g h q k i j - syB (jet1 g q) k' i' j' * syB (jet1 h q) k i j| ≤ 650 * (C ^ 6 * E) := fun k i j k' i' j' => by
    have := pr k i j k' i' j'; rwa [mul_comm (symD g h q k i j), mul_comm (syB (jet1 h q) k i j)] at this
  -- together
  have D0 : ricD g h q k j = 0 := (ric_change hG hg hh k j).unique vac
  have L : linRicci (eta 4) h k j q = ∑ l, ((1 / 2 : ℝ) * ∑ m, eta 4 l m * coordPartial l (lowered h m j k) q - (1 / 2 : ℝ) * ∑ m, eta 4 l m * coordPartial j (lowered h m l k) q) := by
    rw [← lin_mid eta_det_ne eta_isSymm hs hh k j]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [midSym, zero_smul, Matrix.mul_zero, Matrix.zero_mul, neg_zero, Matrix.zero_apply, zero_mul, zero_add, eta_inv]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = midB (g q - eta 4) (jet1 g q) (jet2 g q) (h q) (jet1 h q) (jet2 h q) := ⟨_, rfl⟩
  have e : linRicci (eta 4) h k j q + bil (g q - eta 4) (jet1 g q) (jet2 g q) (h q) (jet1 h q) (jet2 h q) k j = -(∑ l, ((midD g h q l l j k - (1 / 2 : ℝ) * ∑ m, eta 4 l m * coordPartial l (lowered h m j k) q - μ l l j k) - (midD g h q j l l k - (1 / 2 : ℝ) * ∑ m, eta 4 l m * coordPartial j (lowered h m l k) q - μ j l l k)) +
      ∑ l, ∑ m, ((symD g h q m j k * sym0 g q l l m - syB (jet1 h q) m j k * syB (jet1 g q) l l m) + (sym0 g q m j k * symD g h q l l m - syB (jet1 g q) m j k * syB (jet1 h q) l l m) -
        ((symD g h q m l k * sym0 g q l j m - syB (jet1 h q) m l k * syB (jet1 g q) l j m) + (sym0 g q m l k * symD g h q l j m - syB (jet1 g q) m l k * syB (jet1 h q) l j m)))) := by
    rw [L, bil, ← hμ]; rw [ricD] at D0
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at D0 ⊢
    linear_combination D0
  rw [e, abs_neg]
  have u := badd (bsum fun l => bsub (mid l l j k) (mid j l l k)) (dsum fun l m => bsub (badd (pr m j k l l m) (pr' l l m m j k)) (badd (pr m l k l j m) (pr' l j m m l k)))
  rw [← hμ] at u
  refine u.trans ?_
  have : 0 ≤ C ^ 6 * E := by rw [EE]; positivity
  rw [← hE, mul_assoc]; linarith
end next

end RH.PairWaves

end

#print axioms RH.PairWaves.bil_sub_left
#print axioms RH.PairWaves.bil_sub_right
#print axioms RH.PairWaves.bil_le
#print axioms RH.PairWaves.lin_next
