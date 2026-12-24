import Vendor.Whole.Dec24.GravityLaw.TwoDim.Geodesic
import Vendor.Whole.Dec21.BilliardBound.Table

/-!
# The law of the billiard on the table

A state `((x, y), p)` is a point of the half-plane and a unit tangent vector there, `p` the stereographic coordinate of its
direction: the vector is `y · (2p, p² − 1)/(1 + p²)` (`vel`, of length one by `quad_vel`). The one direction with no `p` is
straight up.

* `geo`: the free motion, `(x, y) ↦` the point at arc length `t` along the geodesic. `geo_isGeodesic` derives it from the
  law `RH.GravityLaw.IsGeodesic` for the half-plane metric; `hasDerivAt_geo` says its velocity is `vel`.
* `Edge i`: the three walls of `RH.BilliardBound.table` without corners, `normal i` their normals, `mirror` the reflection
  of a vector in a wall.
* `IsBilliardPath`: **the law of the billiard**. Around each instant the motion is free inside the table, or it is a
  specular bounce at one wall.
* `billiard_unique`: a state determines its billiard path.

On the path: the return map and the ergodicity of the billiard are proved for this law.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.GaussErgodic

open MeasureTheory Set Filter Topology RH.BilliardBound

/-- A state: a point `(x, y)` and the stereographic coordinate `p` of a direction. -/
abbrev BState := (ℝ × ℝ) × ℝ

/-- The point of a state, as coordinates of the half-plane. -/
def bpos (s : BState) : Coord 2 := ![s.1.1, s.1.2]

/-- The unit tangent vector of a state: `y · (2p, p² − 1)/(1 + p²)`. -/
def vel (s : BState) : Coord 2 :=
  ![s.1.2 * (2 * s.2 / (1 + s.2 ^ 2)), s.1.2 * ((s.2 ^ 2 - 1) / (1 + s.2 ^ 2))]

theorem vel_zero (s : BState) : vel s 0 = s.1.2 * (2 * s.2 / (1 + s.2 ^ 2)) := rfl

theorem vel_one (s : BState) : vel s 1 = s.1.2 * ((s.2 ^ 2 - 1) / (1 + s.2 ^ 2)) := rfl

theorem one_add_sq_pos (p : ℝ) : 0 < 1 + p ^ 2 := by positivity

/-- `vel` has length one in the half-plane metric. -/
theorem quad_vel {s : BState} (hy : 0 < s.1.2) : quad (TwoDim.halfPlane 1) (bpos s) (vel s) = 1 := by
  rw [TwoDim.quad_halfPlane]
  have := one_add_sq_pos s.2
  simp only [vel, bpos, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  ring

/-- The velocity and the height determine the direction. -/
theorem vel_injective {s s' : BState} (hy : 0 < s.1.2) (h : s.1 = s'.1) (hv : vel s = vel s') : s = s' := by
  obtain ⟨⟨x, y⟩, p⟩ := s
  obtain ⟨⟨x', y'⟩, p'⟩ := s'
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hy' : 0 < y := hy
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  simp only [vel, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have q1 := one_add_sq_pos p
  have q2 := one_add_sq_pos p'
  have h0' := mul_left_cancel₀ hy'.ne' h0
  have h1' := mul_left_cancel₀ hy'.ne' h1
  rw [div_eq_div_iff q1.ne' q2.ne'] at h0' h1'
  have h2 : p ^ 2 = p' ^ 2 := by nlinarith
  rw [h2] at h0'
  have h3 := mul_right_cancel₀ q2.ne' h0'
  have : p = p' := by linarith
  rw [this]

/-! ## 1. Free motion -/

/-- **The free motion**: the state at arc length `t` along the geodesic of the state. -/
def geo (t : ℝ) (s : BState) : BState :=
  let p' := Real.exp (-t) * s.2
  let y' := Real.exp (-t) * (s.1.2 * (1 + s.2 ^ 2)) / (1 + p' ^ 2)
  ((s.1.1 + s.1.2 * s.2 - y' * p', y'), p')

theorem geo_zero (s : BState) : geo 0 s = s := by
  obtain ⟨⟨x, y⟩, p⟩ := s
  have := one_add_sq_pos p
  simp only [geo, neg_zero, Real.exp_zero, one_mul, Prod.mk.injEq, and_true]
  constructor
  · field_simp; ring
  · field_simp

theorem geo_add (t u : ℝ) (s : BState) : geo (t + u) s = geo t (geo u s) := by
  obtain ⟨⟨x, y⟩, p⟩ := s
  have e : Real.exp (-(t + u)) = Real.exp (-t) * Real.exp (-u) := by rw [← Real.exp_add]; ring_nf
  have q1 := one_add_sq_pos (Real.exp (-u) * p)
  have q2 := one_add_sq_pos (Real.exp (-t) * (Real.exp (-u) * p))
  have q3 := one_add_sq_pos (Real.exp (-t) * Real.exp (-u) * p)
  simp only [geo, e, Prod.mk.injEq]
  have hy : Real.exp (-t) * Real.exp (-u) * (y * (1 + p ^ 2)) / (1 + (Real.exp (-t) * Real.exp (-u) * p) ^ 2) =
      Real.exp (-t) * (Real.exp (-u) * (y * (1 + p ^ 2)) / (1 + (Real.exp (-u) * p) ^ 2) *
        (1 + (Real.exp (-u) * p) ^ 2)) / (1 + (Real.exp (-t) * (Real.exp (-u) * p)) ^ 2) := by
    rw [div_mul_cancel₀ _ q1.ne', ← mul_assoc (Real.exp (-t)) (Real.exp (-u)) p]
    ring
  refine ⟨⟨?_, hy⟩, by ring⟩
  rw [hy]
  ring

theorem geo_height {t : ℝ} {s : BState} (hy : 0 < s.1.2) : 0 < (geo t s).1.2 := by
  have := one_add_sq_pos (Real.exp (-t) * s.2)
  have := one_add_sq_pos s.2
  simp only [geo]
  positivity

theorem geo_neg_geo (t : ℝ) (s : BState) : geo (-t) (geo t s) = s := by rw [← geo_add, neg_add_cancel, geo_zero]

theorem geo_geo_neg (t : ℝ) (s : BState) : geo t (geo (-t) s) = s := by rw [← geo_add, add_neg_cancel, geo_zero]

theorem hasDerivAt_geo_coords (s : BState) (t : ℝ) :
    HasDerivAt (fun t => (geo t s).1.1) (vel (geo t s) 0) t ∧
      HasDerivAt (fun t => (geo t s).1.2) (vel (geo t s) 1) t := by
  obtain ⟨⟨x, y⟩, p⟩ := s
  have he : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have hp : HasDerivAt (fun t : ℝ => Real.exp (-t) * p) (-Real.exp (-t) * p) t := he.mul_const p
  have hq := one_add_sq_pos (Real.exp (-t) * p)
  have hd : HasDerivAt (fun t : ℝ => 1 + (Real.exp (-t) * p) ^ 2)
      (2 * (Real.exp (-t) * p) * (-Real.exp (-t) * p)) t := by
    have := (hp.pow 2).const_add 1
    refine this.congr_deriv ?_
    norm_num
  have hy : HasDerivAt (fun t : ℝ => Real.exp (-t) * (y * (1 + p ^ 2)) / (1 + (Real.exp (-t) * p) ^ 2))
      ((-Real.exp (-t) * (y * (1 + p ^ 2)) * (1 + (Real.exp (-t) * p) ^ 2) -
        Real.exp (-t) * (y * (1 + p ^ 2)) * (2 * (Real.exp (-t) * p) * (-Real.exp (-t) * p))) /
          (1 + (Real.exp (-t) * p) ^ 2) ^ 2) t := (he.mul_const _).div hd hq.ne'
  constructor
  · have hx := (hy.mul hp).const_sub (x + y * p)
    refine hx.congr_deriv ?_
    simp only [vel_zero, geo]
    field_simp
    ring
  · refine hy.congr_deriv ?_
    simp only [vel_one, geo]
    field_simp
    ring

/-- The velocity of the free motion is the unit vector carried by the state. -/
theorem hasDerivAt_geo (s : BState) (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun t => bpos (geo t s) i) (vel (geo t s) i) t := by
  obtain ⟨h0, h1⟩ := hasDerivAt_geo_coords s t
  fin_cases i
  · exact h0
  · exact h1

/-- **The free motion obeys the law of geodesics** of the half-plane metric `(dx² + dy²)/y²`. -/
theorem geo_isGeodesic {s : BState} (hy : 0 < s.1.2) :
    IsGeodesic (TwoDim.halfPlane 1) fun t => bpos (geo t s) := by
  rw [TwoDim.isGeodesic_halfPlane_iff one_ne_zero fun t => (geo_height (t := t) hy).ne']
  have hx1 : (deriv fun v => bpos (geo v s) 0) = fun t => vel (geo t s) 0 :=
    funext fun t => (hasDerivAt_geo s t 0).deriv
  have hy1 : (deriv fun v => bpos (geo v s) 1) = fun t => vel (geo t s) 1 :=
    funext fun t => (hasDerivAt_geo s t 1).deriv
  intro t
  rw [hx1, hy1]
  have hY : HasDerivAt (fun t => (geo t s).1.2) (vel (geo t s) 1) t := (hasDerivAt_geo_coords s t).2
  have hP : HasDerivAt (fun t => (geo t s).2) (-(geo t s).2) t := by
    have h : HasDerivAt (fun t : ℝ => Real.exp (-t) * s.2) (-Real.exp (-t) * s.2) t := by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by simpa using (hasDerivAt_neg t).exp
      exact h1.mul_const s.2
    refine h.congr_deriv ?_
    simp only [geo]
    ring
  have hY0 : 0 < (geo t s).1.2 := geo_height hy
  have hq := one_add_sq_pos (geo t s).2
  have hD : HasDerivAt (fun t => 1 + (geo t s).2 ^ 2) (2 * (geo t s).2 * (-(geo t s).2)) t := by
    refine ((hP.pow 2).const_add 1).congr_deriv ?_
    norm_num
  have h0 := (hY.mul ((hP.const_mul 2).div hD hq.ne')).deriv
  have h1 := (hY.mul (((hP.pow 2).sub_const 1).div hD hq.ne')).deriv
  constructor
  · refine Eq.trans h0 ?_
    show _ = 2 * vel (geo t s) 0 * vel (geo t s) 1 / (geo t s).1.2
    rw [vel_zero, vel_one]
    simp only [Pi.div_apply, Pi.pow_apply]
    field_simp
    ring
  · refine Eq.trans h1 ?_
    show _ = (vel (geo t s) 1 ^ 2 - vel (geo t s) 0 ^ 2) / (geo t s).1.2
    rw [vel_zero, vel_one]
    simp only [Pi.div_apply, Pi.pow_apply]

    field_simp
    ring

/-! ## 2. The walls -/

/-- The three walls of the table without their corners: `x = 0`, `x = ½`, `x² + y² = 1`. -/
def Edge : Fin 3 → Set (ℝ × ℝ)
  | 0 => {z | z.1 = 0 ∧ 1 < z.2}
  | 1 => {z | z.1 = 1 / 2 ∧ 0 < z.2 ∧ 1 < z.1 ^ 2 + z.2 ^ 2}
  | 2 => {z | 0 < z.1 ∧ z.1 < 1 / 2 ∧ 0 < z.2 ∧ z.1 ^ 2 + z.2 ^ 2 = 1}

/-- The normal of each wall at a point: the gradient of `x`, `x`, `(x² + y²)/2`. -/
def normal : Fin 3 → ℝ × ℝ → Coord 2
  | 0, _ => ![1, 0]
  | 1, _ => ![1, 0]
  | 2, z => ![z.1, z.2]

/-- The reflection of `v` in the line orthogonal to `n`: `v − 2 (v · n)/(n · n) n`. The half-plane metric is conformal to the
Euclidean one, so this is the reflection for either. -/
def mirror (n v : Coord 2) : Coord 2 := v - (2 * (v ⬝ᵥ n) / (n ⬝ᵥ n)) • n

/-- The reflection is an involution. -/
theorem mirror_mirror {n : Coord 2} (hn : n ⬝ᵥ n ≠ 0) (v : Coord 2) : mirror n (mirror n v) = v := by
  unfold mirror
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
  have : 2 * (v ⬝ᵥ n - 2 * (v ⬝ᵥ n) / (n ⬝ᵥ n) * (n ⬝ᵥ n)) / (n ⬝ᵥ n) = -(2 * (v ⬝ᵥ n) / (n ⬝ᵥ n)) := by
    field_simp; ring
  rw [this, neg_smul]
  abel

theorem edge_height {i : Fin 3} {z : ℝ × ℝ} (h : z ∈ Edge i) : 0 < z.2 := by
  fin_cases i
  · exact zero_lt_one.trans h.2
  · exact h.2.1
  · exact h.2.2.1

theorem normal_ne {i : Fin 3} {z : ℝ × ℝ} (h : z ∈ Edge i) : normal i z ⬝ᵥ normal i z ≠ 0 := by
  have hy := edge_height h
  fin_cases i <;> simp [normal, dotProduct, Fin.sum_univ_two]
  nlinarith [mul_pos hy hy, mul_self_nonneg z.1]

theorem edge_not_table {i : Fin 3} {z : ℝ × ℝ} (h : z ∈ Edge i) : z ∉ table := by
  rintro ⟨h1, h2, h3, h4⟩
  fin_cases i
  · exact h1.ne' h.1
  · exact h2.ne h.1
  · exact h4.ne' h.2.2.2

theorem edge_unique {i j : Fin 3} {z : ℝ × ℝ} (h : z ∈ Edge i) (h' : z ∈ Edge j) : i = j := by
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals exfalso
  · have := h.1.symm.trans h'.1; norm_num at this
  · exact h'.1.ne' h.1
  · have := h'.1.symm.trans h.1; norm_num at this
  · exact h'.2.1.ne h.1
  · exact h.1.ne' h'.1
  · exact h.2.1.ne h'.1

/-! ## 3. The law -/

/-- Free motion inside the table around the instant `t`. -/
def IsFreeAt (γ : ℝ → BState) (t : ℝ) : Prop :=
  (γ t).1 ∈ table ∧ ∃ ε > 0, ∀ h, |h| < ε → γ (t + h) = geo h (γ t) ∧ (γ (t + h)).1 ∈ table

/-- A specular bounce at one wall at the instant `t`: the path arrives in a state `s`, whose velocity is the mirror image of
the velocity `γ t` with which it leaves, and is inside the table just before and just after. -/
def IsBounceAt (γ : ℝ → BState) (t : ℝ) : Prop :=
  ∃ i, (γ t).1 ∈ Edge i ∧ ∃ s : BState, s.1 = (γ t).1 ∧ vel (γ t) = mirror (normal i (γ t).1) (vel s) ∧
    ∃ ε > 0, ∀ h, 0 < h → h < ε → (γ (t + h) = geo h (γ t) ∧ (γ (t + h)).1 ∈ table) ∧
      (γ (t - h) = geo (-h) s ∧ (γ (t - h)).1 ∈ table)

/-- **The law of the billiard** on `RH.BilliardBound.table`: at every instant the motion is free or bounces specularly. -/
def IsBilliardPath (γ : ℝ → BState) : Prop := ∀ t, IsFreeAt γ t ∨ IsBounceAt γ t

/-- What the law says to the right of an instant. -/
theorem IsBilliardPath.right {γ : ℝ → BState} (h : IsBilliardPath γ) (t : ℝ) :
    ∃ ε > 0, ∀ u, 0 < u → u < ε → γ (t + u) = geo u (γ t) := by
  rcases h t with ⟨_, ε, hε, h1⟩ | ⟨i, _, s, _, _, ε, hε, h1⟩
  · exact ⟨ε, hε, fun u hu hu2 => (h1 u (by rwa [abs_of_pos hu])).1⟩
  · exact ⟨ε, hε, fun u hu hu2 => (h1 u hu hu2).1.1⟩

/-- What the law says to the left: there is an arriving state, equal to `γ t` inside the table and its mirror image on a
wall. -/
theorem IsBilliardPath.left {γ : ℝ → BState} (h : IsBilliardPath γ) (t : ℝ) :
    ∃ s : BState, s.1 = (γ t).1 ∧ (((γ t).1 ∈ table ∧ s = γ t) ∨
      ∃ i, (γ t).1 ∈ Edge i ∧ vel (γ t) = mirror (normal i (γ t).1) (vel s)) ∧
      ∃ ε > 0, ∀ u, 0 < u → u < ε → γ (t - u) = geo (-u) s := by
  rcases h t with ⟨h0, ε, hε, h1⟩ | ⟨i, hi, s, hs, hv, ε, hε, h1⟩
  · refine ⟨γ t, rfl, Or.inl ⟨h0, rfl⟩, ε, hε, fun u hu hu2 => ?_⟩
    have := (h1 (-u) (by rwa [abs_neg, abs_of_pos hu])).1
    rwa [← sub_eq_add_neg] at this
  · exact ⟨s, hs, Or.inr ⟨i, hi, hv⟩, ε, hε, fun u hu hu2 => (h1 u hu hu2).2.1⟩

theorem table_height {z : ℝ × ℝ} (h : z ∈ table) : 0 < z.2 := h.2.2.1

/-- The arriving state and the leaving state determine each other. -/
theorem arrive_iff {s s' g g' : BState} (h1 : s.1 = g.1) (h1' : s'.1 = g'.1)
    (h2 : (g.1 ∈ table ∧ s = g) ∨ ∃ i, g.1 ∈ Edge i ∧ vel g = mirror (normal i g.1) (vel s))
    (h2' : (g'.1 ∈ table ∧ s' = g') ∨ ∃ i, g'.1 ∈ Edge i ∧ vel g' = mirror (normal i g'.1) (vel s')) :
    s = s' ↔ g = g' := by
  constructor
  · rintro rfl
    have e : g.1 = g'.1 := h1.symm.trans h1'
    rcases h2 with ⟨ha, hb⟩ | ⟨i, ha, hb⟩ <;> rcases h2' with ⟨ha', hb'⟩ | ⟨j, ha', hb'⟩
    · exact hb.symm.trans hb'
    · exact absurd (e ▸ ha) (edge_not_table ha')
    · exact absurd (e.symm ▸ ha') (edge_not_table ha)
    · have hij : i = j := edge_unique ha (e.symm ▸ ha')
      subst hij
      exact vel_injective (edge_height ha) e (by rw [hb, hb', e])
  · rintro rfl
    have e : s.1 = s'.1 := h1.trans h1'.symm
    rcases h2 with ⟨ha, hb⟩ | ⟨i, ha, hb⟩ <;> rcases h2' with ⟨ha', hb'⟩ | ⟨j, ha', hb'⟩
    · exact hb.trans hb'.symm
    · exact absurd ha (edge_not_table ha')
    · exact absurd ha' (edge_not_table ha)
    · have hij : i = j := edge_unique ha ha'
      subst hij
      refine vel_injective (by rw [h1]; exact edge_height ha) e ?_
      have := hb.symm.trans hb'
      rw [← mirror_mirror (normal_ne ha) (vel s), this, mirror_mirror (normal_ne ha)]

/-- **A state determines its billiard path**, in both directions of time. -/
theorem billiard_unique {γ γ' : ℝ → BState} (h : IsBilliardPath γ) (h' : IsBilliardPath γ') {t₀ : ℝ}
    (h0 : γ t₀ = γ' t₀) : γ = γ' := by
  have hopen : IsOpen {t | γ t = γ' t} := by
    rw [Metric.isOpen_iff]
    intro t ht
    have ht' : γ t = γ' t := ht
    obtain ⟨ε, hε, h1⟩ := h.right t
    obtain ⟨ε', hε', h1'⟩ := h'.right t
    obtain ⟨s, hs, hsg, δ, hδ, h2⟩ := h.left t
    obtain ⟨s', hs', hsg', δ', hδ', h2'⟩ := h'.left t
    have hss := (arrive_iff hs hs' hsg hsg').2 ht'
    refine ⟨min (min ε ε') (min δ δ'), by positivity, fun u hu => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, lt_min_iff, lt_min_iff, lt_min_iff] at hu
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ := hu
    show γ u = γ' u
    rcases lt_trichotomy u t with hlt | rfl | hgt
    · rw [abs_of_neg (by linarith)] at u3 u4
      have e : u = t - (t - u) := by ring
      rw [e, h2 _ (by linarith) (by linarith), h2' _ (by linarith) (by linarith), hss]
    · exact ht'
    · rw [abs_of_pos (by linarith)] at u1 u2
      have e : u = t + (u - t) := by ring
      rw [e, h1 _ (by linarith) (by linarith), h1' _ (by linarith) (by linarith), ht']
  have hclosed : IsClosed {t | γ t = γ' t} := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro t ht
    obtain ⟨ε, hε, h1⟩ := h.right t
    obtain ⟨ε', hε', h1'⟩ := h'.right t
    obtain ⟨s, hs, hsg, δ, hδ, h2⟩ := h.left t
    obtain ⟨s', hs', hsg', δ', hδ', h2'⟩ := h'.left t
    refine ⟨min (min ε ε') (min δ δ'), by positivity, fun u hu hcon => ht ?_⟩
    have hcon' : γ u = γ' u := hcon
    show γ t = γ' t
    rw [Metric.mem_ball, Real.dist_eq, lt_min_iff, lt_min_iff, lt_min_iff] at hu
    obtain ⟨⟨u1, u2⟩, u3, u4⟩ := hu
    rcases lt_trichotomy u t with hlt | rfl | hgt
    · rw [abs_of_neg (by linarith)] at u3 u4
      have e : u = t - (t - u) := by ring
      rw [e, h2 _ (by linarith) (by linarith), h2' _ (by linarith) (by linarith)] at hcon'
      refine (arrive_iff hs hs' hsg hsg').1 ?_
      rw [← geo_geo_neg (t - u) s, hcon', geo_geo_neg]
    · exact hcon'
    · rw [abs_of_pos (by linarith)] at u1 u2
      have e : u = t + (u - t) := by ring
      rw [e, h1 _ (by linarith) (by linarith), h1' _ (by linarith) (by linarith)] at hcon'
      rw [← geo_neg_geo (u - t) (γ t), hcon', geo_neg_geo]
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨t₀, h0⟩
  funext t
  exact (Set.ext_iff.1 huniv t).2 (mem_univ t)

end RH.GravityLaw.GaussErgodic
