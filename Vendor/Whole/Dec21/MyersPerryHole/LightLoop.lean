import Vendor.Whole.Dec21.MyersPerryHole.Singularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# The rotation picked up by a loop of light

* `turn J θ`: the rotation by `θ` in all planes of `J` at once; `turn_isometry`: it is an isometry of the equal-spin hole.
* `light_loop`: **light sent from a point at radius `r₁` in to radius `r₂` and back out to `r₁` returns to the starting point
  turned by `loopTurn = −2a ∫_{r₂}^{r₁} (u² + a²)^m/X(u) du`**, `X` the horizon function, after the time
  `loopTime = 2 ∫_{r₂}^{r₁} (u² + a²)^{m+1}/X(u) du`. The angle depends only on the two radii, so all points of one radius turn
  together. The ratio of the two integrands is the angular velocity `a/(u² + a²)`.
* `exists_turning`: outside a horizon every angle `−θ`, `θ ≥ 0`, is the turn of some loop, with `r₂` between the horizon and
  `r₁`.

On the proof path: the hole side of `RH.MPHole.loop_lattice`. The turn is that of the light rays in the coordinates `w`; it is
not the holonomy of the Levi-Civita connection.
-/

set_option autoImplicit false

namespace RH.MPHole

open Set Filter Topology MeasureTheory

variable {n : Type*} [Fintype n] [DecidableEq n] {m : ℕ} {μ a : ℝ} {J : Matrix n n ℝ}

/-! ## The turns are isometries -/

/-- The rotation by `θ` in all planes of `J`. -/
noncomputable def turn (J : Matrix n n ℝ) (θ : ℝ) (x : Ix n → ℝ) : Ix n → ℝ
  | Sum.inl i => x (Sum.inl i)
  | Sum.inr i => Real.cos θ * x (Sum.inr i) + Real.sin θ * jw J x i

section Isometry

variable (hJ : IsRot J)
include hJ

theorem jw_dot (x v : Ix n → ℝ) : ∑ i, jw J x i * v (Sum.inr i) = -∑ i, x (Sum.inr i) * jw J v i := by
  have h1 : ∑ i, jw J x i * v (Sum.inr i) = ∑ i, ∑ j, J i j * x (Sum.inr j) * v (Sum.inr i) := by
    unfold jw; simp only [Finset.sum_mul]
  rw [h1, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold jw
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [hJ.skew i j]; ring

theorem jw_jw (v : Ix n → ℝ) (θ : ℝ) (i : n) :
    jw J (turn J θ v) i = Real.cos θ * jw J v i - Real.sin θ * v (Sum.inr i) := by
  have h : jw J (turn J θ v) i = Real.cos θ * (∑ j, J i j * v (Sum.inr j)) + Real.sin θ * ∑ j, J i j * jw J v j := by
    show ∑ j, J i j * (Real.cos θ * v (Sum.inr j) + Real.sin θ * jw J v j) = _
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [h, sum_J_jw hJ]; unfold jw; ring

theorem turn_dot (x v : Ix n → ℝ) (θ : ℝ) :
    ∑ i, turn J θ x (Sum.inr i) * turn J θ v (Sum.inr i) = ∑ i, x (Sum.inr i) * v (Sum.inr i) := by
  have h1 := jw_dot hJ x v
  have h2 : ∑ i, jw J x i * jw J v i = ∑ i, x (Sum.inr i) * v (Sum.inr i) := by
    have h3 := jw_dot hJ x (fun α => Sum.elim (fun _ => 0) (jw J v) α)
    have h4 : ∀ i, jw J (fun α => Sum.elim (fun _ => (0 : ℝ)) (jw J v) α) i = -v (Sum.inr i) := fun i => sum_J_jw hJ i
    simp only [h4, Sum.elim_inr] at h3
    rw [h3, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∑ i, turn J θ x (Sum.inr i) * turn J θ v (Sum.inr i)
      = Real.cos θ ^ 2 * (∑ i, x (Sum.inr i) * v (Sum.inr i)) + Real.sin θ ^ 2 * (∑ i, jw J x i * jw J v i)
        + Real.cos θ * Real.sin θ * ((∑ i, jw J x i * v (Sum.inr i)) + ∑ i, x (Sum.inr i) * jw J v i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [turn]; ring
  rw [h5, h1, h2]; linear_combination (∑ i, x (Sum.inr i) * v (Sum.inr i)) * Real.sin_sq_add_cos_sq θ

theorem turn_rr (θ : ℝ) (x : Ix n → ℝ) : rr a (turn J θ x) = rr a x := by
  have h : bb a (turn J θ x) = bb a x := by
    have := turn_dot hJ x x θ
    unfold bb; simp only [sq] at this ⊢; rw [this]; rfl
  unfold rr root; rw [h]; rfl

theorem turn_mem {θ : ℝ} {x : Ix n → ℝ} : turn J θ x ∈ dom a ↔ x ∈ dom a := by
  show 0 < rr a (turn J θ x) ↔ 0 < rr a x
  rw [turn_rr hJ]

/-- **The turn is an isometry of the hole**: `g(turn v, turn v)` at `turn x` is `g(v, v)` at `x`. -/
theorem turn_isometry (θ : ℝ) (x v : Ix n → ℝ) :
    quad (mp m μ a J (turn J θ x)) (turn J θ v) = quad (mp m μ a J x) v := by
  have hr := turn_rr (a := a) hJ θ x
  have hc : cc a (turn J θ x) = cc a x := by unfold cc; rw [hr]; rfl
  have hP : PP a (turn J θ x) = PP a x := by unfold PP; rw [hr]
  have hH : HH m μ a (turn J θ x) = HH m μ a x := by unfold HH psi PP SS; rw [hr, hc]
  have hk : ∀ i, kk a J (Sum.inr i) (turn J θ x) = turn J θ (fun α => kk a J α x) (Sum.inr i) := by
    intro i
    have h1 : jw J (fun α => kk a J α x) i = (rr a x * jw J x i - a * x (Sum.inr i)) / PP a x := by
      have h2 : jw J (fun α => kk a J α x) i
          = rr a x / PP a x * (∑ l, J i l * x (Sum.inr l)) + a / PP a x * ∑ l, J i l * jw J x l := by
        show ∑ l, J i l * kk a J (Sum.inr l) x = _
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun l _ => by simp only [kk]; ring
      rw [h2, sum_J_jw hJ, show ∑ l, J i l * x (Sum.inr l) = jw J x i from rfl]; ring
    show (rr a (turn J θ x) * turn J θ x (Sum.inr i) + a * jw J (turn J θ x) i) / PP a (turn J θ x) = _
    show _ = Real.cos θ * kk a J (Sum.inr i) x + Real.sin θ * jw J (fun α => kk a J α x) i
    rw [h1, hr, hP, jw_jw hJ]; simp only [turn, kk]; ring
  have hkv : kv a J (turn J θ x) (turn J θ v) = kv a J x v := by
    unfold kv
    rw [sum_ix', sum_ix', Finset.sum_congr rfl fun i _ => by rw [hk], turn_dot hJ (fun α => kk a J α x) v θ]
    simp only [kk, hc, turn]
  have hv := turn_dot hJ v v θ
  rw [quad_mp, quad_mp, hH, hkv]
  simp only [sq] at hv ⊢; rw [hv]; rfl

end Isometry

/-! ## The loop -/

/-- The infalling light ray is a future-directed causal curve. -/
theorem infall_reaches (hJ : IsRot J) {p : Ix n → ℝ} (hp : p ∈ dom a) {s : ℝ} (h0 : 0 ≤ s) (hs : s < rr a p) :
    Reaches (mp m μ a J) (dom a) p (infall a J p s) := by
  refine ⟨infall a J p, fun _ α => -(sgn α * kk a J α p), s, h0, ⟨fun t ht => infall_mem hJ hp (ht.2.trans_lt hs),
    fun t _ => (infall_deriv t).hasDerivWithinAt, continuousOn_const, fun t ht => ?_, fun t _ => by simp [sgn, kk]⟩,
    by funext α; simp [infall], rfl⟩
  have hk := kk_infall hJ hp (ht.2.trans_lt hs)
  unfold mp
  rw [quad_ks]
  have h1 : ∑ α, sgn α * (-(sgn α * kk a J α p) * -(sgn α * kk a J α p)) = 0 := by
    rw [← kk_null hJ hp]; exact Finset.sum_congr rfl fun α _ => by linear_combination (sgn α * kk a J α p ^ 2) * sgn_sq α
  have h2 : ∑ α, kk a J α (infall a J p t) * -(sgn α * kk a J α p) = 0 := by
    rw [← neg_zero, ← kk_null hJ hp, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [hk]; ring
  rw [h1, h2]; simp

/-- The angle picked up between the radii `r₂ ≤ r₁`: `−2a ∫ (u² + a²)^m/X(u) du`. -/
noncomputable def loopTurn (m : ℕ) (μ a r1 r2 : ℝ) : ℝ :=
  -(2 * a * ∫ u in r2..r1, (u ^ 2 + a ^ 2) ^ m / ((u ^ 2 + a ^ 2) ^ (m + 1) - μ * u))

/-- The time taken: `2 ∫ (u² + a²)^{m+1}/X(u) du`. -/
noncomputable def loopTime (m : ℕ) (μ a r1 r2 : ℝ) : ℝ :=
  2 * ∫ u in r2..r1, (u ^ 2 + a ^ 2) ^ (m + 1) / ((u ^ 2 + a ^ 2) ^ (m + 1) - μ * u)

/-- The end of the loop: the starting point, turned, and later. -/
noncomputable def loopEnd (m : ℕ) (μ a : ℝ) (J : Matrix n n ℝ) (p : Ix n → ℝ) (r2 : ℝ) : Ix n → ℝ := fun α =>
  turn J (loopTurn m μ a (rr a p) r2) p α + if α = Sum.inl 0 then loopTime m μ a (rr a p) r2 else 0

theorem arctan_diff (ha : 0 < a) {r1 r2 : ℝ} :
    Real.cos (Real.arctan (r1 / a) - Real.arctan (r2 / a)) = (a ^ 2 + r1 * r2) / (√(r1 ^ 2 + a ^ 2) * √(r2 ^ 2 + a ^ 2)) ∧
    Real.sin (Real.arctan (r1 / a) - Real.arctan (r2 / a)) = a * (r1 - r2) / (√(r1 ^ 2 + a ^ 2) * √(r2 ^ 2 + a ^ 2)) := by
  have h : ∀ r : ℝ, √(1 + (r / a) ^ 2) = √(r ^ 2 + a ^ 2) / a := fun r => by
    rw [show 1 + (r / a) ^ 2 = (r ^ 2 + a ^ 2) / a ^ 2 by field_simp; ring, Real.sqrt_div' _ (by positivity), Real.sqrt_sq ha.le]
  have h1 : √(r1 ^ 2 + a ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h2 : √(r2 ^ 2 + a ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  constructor
  · rw [Real.cos_sub, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan, h, h]; field_simp
  · rw [Real.sin_sub, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan, h, h]; field_simp

section Loop

variable {p : Ix n → ℝ} {r2 : ℝ}

theorem loop_integrals (ha : 0 < a) {r1 : ℝ} (h2 : 0 < r2) (hle : r2 ≤ r1)
    (hX : ∀ s, r2 ≤ s → 0 < (s ^ 2 + a ^ 2) ^ (m + 1) - μ * s) :
    (r1 - r2) + (∫ u in r2..r1, Fc m μ a r2 u) = loopTime m μ a r1 r2 ∧
    -(a * ∫ u in r2..r1, Fc m μ a r2 u / (u ^ 2 + a ^ 2))
      = loopTurn m μ a r1 r2 + (Real.arctan (r1 / a) - Real.arctan (r2 / a)) := by
  have hI : uIcc r2 r1 = Icc r2 r1 := uIcc_of_le hle
  have hX' : ∀ u ∈ uIcc r2 r1, (u ^ 2 + a ^ 2) ^ (m + 1) - μ * u ≠ 0 := fun u hu => by
    rw [hI] at hu; exact (hX u hu.1).ne'
  have hP : ∀ u : ℝ, u ^ 2 + a ^ 2 ≠ 0 := fun u => by positivity
  have i1 : IntervalIntegrable (fun u => (u ^ 2 + a ^ 2) ^ (m + 1) / ((u ^ 2 + a ^ 2) ^ (m + 1) - μ * u)) volume r2 r1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) hX').intervalIntegrable
  have i2 : IntervalIntegrable (fun u => (u ^ 2 + a ^ 2) ^ m / ((u ^ 2 + a ^ 2) ^ (m + 1) - μ * u)) volume r2 r1 :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) hX').intervalIntegrable
  have i3 : IntervalIntegrable (fun u : ℝ => 1 / (u ^ 2 + a ^ 2)) volume r2 r1 :=
    (Continuous.div (by fun_prop) (by fun_prop) hP).intervalIntegrable _ _
  have hF : ∀ u ∈ uIcc r2 r1, Fc m μ a r2 u = 2 * ((u ^ 2 + a ^ 2) ^ (m + 1) / ((u ^ 2 + a ^ 2) ^ (m + 1) - μ * u)) - 1 := by
    intro u hu
    have h1 := hX' u hu
    rw [hI] at hu
    unfold Fc Fr; rw [max_eq_left hu.1]
    generalize (u ^ 2 + a ^ 2) ^ (m + 1) = Q at h1 ⊢
    field_simp; ring
  constructor
  · rw [intervalIntegral.integral_congr hF, intervalIntegral.integral_sub (i1.const_mul 2) (by simp),
      intervalIntegral.integral_const_mul]
    simp [loopTime]
  · have hG : ∀ u ∈ uIcc r2 r1, Fc m μ a r2 u / (u ^ 2 + a ^ 2)
        = 2 * ((u ^ 2 + a ^ 2) ^ m / ((u ^ 2 + a ^ 2) ^ (m + 1) - μ * u)) - 1 / (u ^ 2 + a ^ 2) := by
      intro u hu
      rw [hF u hu]; have h1 := hX' u hu; have h3 := hP u
      rw [pow_succ] at h1 ⊢; field_simp
    have hA : ∫ u in r2..r1, 1 / (u ^ 2 + a ^ 2) = (Real.arctan (r1 / a) - Real.arctan (r2 / a)) / a := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => Real.arctan (u / a) / a) (fun u _ => ?_) i3]
      · ring
      · have h := (((hasDerivAt_id u).div_const a).arctan).div_const a
        refine h.congr_deriv ?_
        have := hP u; simp only [id]; field_simp; ring
    rw [intervalIntegral.integral_congr hG, intervalIntegral.integral_sub (i2.const_mul 2) i3,
      intervalIntegral.integral_const_mul, hA]
    have h9 : a * ((Real.arctan (r1 / a) - Real.arctan (r2 / a)) / a) = Real.arctan (r1 / a) - Real.arctan (r2 / a) := by
      field_simp
    unfold loopTurn; linear_combination h9

/-- **The light loop.** Light from `p` goes in to radius `r₂` and back out to the radius of `p`; it arrives at `p` turned by
`loopTurn` in all planes at once, later by `loopTime`. -/
theorem light_loop (hJ : IsRot J) (hμ : 0 ≤ μ) (ha : 0 < a) (hp : p ∈ dom a) (h2 : 0 < r2) (hle : r2 ≤ rr a p)
    (hX : ∀ s, r2 ≤ s → 0 < (s ^ 2 + a ^ 2) ^ (m + 1) - μ * s) :
    ∃ q, rr a q = r2 ∧ Reaches (mp m μ a J) (dom a) p q ∧ Reaches (mp m μ a J) (dom a) q (loopEnd m μ a J p r2) := by
  set r1 := rr a p with hr1
  have h1 : 0 < r1 := h2.trans_le hle
  have hs : r1 - r2 < rr a p := by linarith
  set q := infall a J p (r1 - r2) with hq
  have hqr : rr a q = r2 := by rw [hq, rr_infall hJ hp hs]; ring
  have hqd : q ∈ dom a := infall_mem hJ hp hs
  have hX' : ∀ s, rr a q ≤ s → 0 < (s ^ 2 + a ^ 2) ^ (m + 1) - μ * s := by rw [hqr]; exact hX
  refine ⟨q, hqr, infall_reaches hJ hp (by linarith) hs, ?_⟩
  have hray := ray_reaches (m := m) hqd hX' hJ hμ (R := r1) (by rw [hqr]; exact hle)
  have hend : ray m μ a J q r1 = loopEnd m μ a J p r2 := by
    obtain ⟨hT, hΘ⟩ := loop_integrals (m := m) (μ := μ) ha (r1 := r1) h2 hle hX
    funext α; revert α
    refine forall_ix ?_ ?_ fun i => ?_
    · simp only [ray, loopEnd, turn, if_true, hqr]
      rw [← hr1, ← hT]
      have : q (Sum.inl 0) = p (Sum.inl 0) + (r1 - r2) := by simp [hq, infall, sgn, kk]; ring
      rw [this]; ring
    · simp only [ray, loopEnd, turn, Sum.inl.injEq, one_ne_zero, if_false, add_zero]
      rw [cc_infall hJ hp hs, z_eq hp]
    · simp only [ray, loopEnd, turn, reduceCtorEq, if_false, add_zero, hqr]
      rw [← hr1, hΘ]
      set Θ := loopTurn m μ a r1 r2
      set D := Real.arctan (r1 / a) - Real.arctan (r2 / a) with hD
      obtain ⟨hc, hsn⟩ := arctan_diff ha (r1 := r1) (r2 := r2)
      rw [← hD] at hc hsn
      have hP1 : 0 < r1 ^ 2 + a ^ 2 := by positivity
      have hP2 : 0 < r2 ^ 2 + a ^ 2 := by positivity
      have hs1 := Real.sq_sqrt hP1.le
      have hs2 := Real.sq_sqrt hP2.le
      have hs1' : √(r1 ^ 2 + a ^ 2) ≠ 0 := (Real.sqrt_pos.2 hP1).ne'
      have hs2' : √(r2 ^ 2 + a ^ 2) ≠ 0 := (Real.sqrt_pos.2 hP2).ne'
      have hPp : PP a p = r1 ^ 2 + a ^ 2 := rfl
      have hPq : PP a q = r2 ^ 2 + a ^ 2 := by unfold PP; rw [hqr]
      have hk : kk a J (Sum.inr i) p = (r1 * p (Sum.inr i) + a * jw J p i) / (r1 ^ 2 + a ^ 2) := rfl
      have hkj : ∑ l, J i l * kk a J (Sum.inr l) p = (r1 * jw J p i - a * p (Sum.inr i)) / (r1 ^ 2 + a ^ 2) := by
        have h3 : ∑ l, J i l * kk a J (Sum.inr l) p
            = r1 / PP a p * (∑ l, J i l * p (Sum.inr l)) + a / PP a p * ∑ l, J i l * jw J p l := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => by simp only [kk, ← hr1]; ring
        rw [h3, sum_J_jw hJ, hPp]; unfold jw; ring
      have hqi : q (Sum.inr i) = p (Sum.inr i) - (r1 - r2) * kk a J (Sum.inr i) p := by simp only [hq, infall, sgn]; ring
      have hqj : jw J q i = jw J p i - (r1 - r2) * ∑ l, J i l * kk a J (Sum.inr l) p := by
        unfold jw; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ => by simp only [hq, infall, sgn]; ring
      rw [hqi, hqj, hkj, hk, hPq, Real.sqrt_div hP1.le, Real.cos_add, Real.sin_add, hc, hsn]
      generalize p (Sum.inr i) = w
      generalize jw J p i = v
      generalize Real.cos Θ = c
      generalize Real.sin Θ = s
      generalize hS1 : √(r1 ^ 2 + a ^ 2) = S1 at hs1 hs1' ⊢
      generalize hS2 : √(r2 ^ 2 + a ^ 2) = S2 at hs2 hs2' ⊢
      have hP1' := hP1.ne'
      field_simp
      rw [hs2]
      ring
  rwa [hend] at hray

end Loop

/-! ## Every angle occurs -/

/-- Beyond a root `r₊`, `(u² + a²)^m/X(u) ≥ 1/(2(m + 1) r₁ (u − r₊))` for `u ≤ r₁`. -/
theorem turn_density_ge (hμ : 0 ≤ μ) {rp r1 u : ℝ} (hrp : 0 < rp) (h0 : XX m μ a rp = 0) (hu : rp < u) (hu1 : u ≤ r1)
    (hX : 0 < XX m μ a u) :
    1 / (2 * (m + 1) * r1) * (1 / (u - rp)) ≤ (u ^ 2 + a ^ 2) ^ m / ((u ^ 2 + a ^ 2) ^ (m + 1) - μ * u) := by
  have hu0 : 0 < u := hrp.trans hu
  have hd : 0 < u - rp := sub_pos.2 hu
  have hP : 0 < u ^ 2 + a ^ 2 := by positivity
  have hle : rp ^ 2 + a ^ 2 ≤ u ^ 2 + a ^ 2 := by nlinarith
  have h2 := pow_sub_le (by positivity) hle m
  have h3 : u ^ 2 + a ^ 2 - (rp ^ 2 + a ^ 2) ≤ 2 * r1 * (u - rp) := by nlinarith
  have h4 : (m + 1) * (u ^ 2 + a ^ 2) ^ m * (u ^ 2 + a ^ 2 - (rp ^ 2 + a ^ 2))
      ≤ (m + 1) * (u ^ 2 + a ^ 2) ^ m * (2 * r1 * (u - rp)) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : XX m μ a u ≤ (m + 1) * (u ^ 2 + a ^ 2) ^ m * (2 * r1 * (u - rp)) := by
    have h6 := mul_nonneg hμ hd.le
    unfold XX at h0 ⊢; linarith
  have hr1 : 0 < r1 := hu0.trans_le hu1
  show _ ≤ (u ^ 2 + a ^ 2) ^ m / XX m μ a u
  rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) hX]
  linarith

/-- **Every angle is the turn of a loop**: outside the horizon `r₊`, for `θ ≥ 0` there is a turning radius `r₂`, `r₊ < r₂ ≤ r₁`,
with `loopTurn = −θ`. -/
theorem exists_turning (hμ : 0 ≤ μ) (ha : 0 < a) {rp r1 : ℝ} (hrp : 0 < rp) (h0 : XX m μ a rp = 0)
    (hout : ∀ r, rp < r → 0 < XX m μ a r) (h1 : rp < r1) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∃ r2, rp < r2 ∧ r2 ≤ r1 ∧ loopTurn m μ a r1 r2 = -θ := by
  set f : ℝ → ℝ := fun u => (u ^ 2 + a ^ 2) ^ m / ((u ^ 2 + a ^ 2) ^ (m + 1) - μ * u) with hf
  have hr1 : 0 < r1 := hrp.trans h1
  set c : ℝ := 1 / (2 * (m + 1) * r1) with hc
  have hc0 : 0 < c := by positivity
  set r3 := rp + (r1 - rp) * Real.exp (-(θ / (2 * a * c))) with hr3
  have hd1 : 0 < r1 - rp := sub_pos.2 h1
  have h31 : rp < r3 := by rw [hr3]; have := mul_pos hd1 (Real.exp_pos (-(θ / (2 * a * c)))); linarith
  have h32 : r3 ≤ r1 := by
    have : Real.exp (-(θ / (2 * a * c))) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    rw [hr3]; nlinarith
  have hcont : ContinuousOn f (uIcc r3 r1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ?_
    rw [uIcc_of_le h32] at hu; exact (hout u (h31.trans_le hu.1)).ne'
  have hG : ContinuousOn (fun r => ∫ u in r..r1, f u) (Icc r3 r1) := by
    have := intervalIntegral.continuousOn_primitive_interval_left (μ := volume) (hcont.integrableOn_compact isCompact_uIcc)
    rwa [uIcc_of_le h32] at this
  have hlow : θ / (2 * a) ≤ ∫ u in r3..r1, f u := by
    have i1 : ContinuousOn (fun u => c * (1 / (u - rp))) (uIcc r3 r1) := by
      refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ?_)
      rw [uIcc_of_le h32] at hu; exact (sub_pos.2 (h31.trans_le hu.1)).ne'
    have h4 : ∫ u in r3..r1, c * (1 / (u - rp)) = θ / (2 * a) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => c * Real.log (u - rp)) (fun u hu => ?_)
        i1.intervalIntegrable]
      · have h5 : r3 - rp = (r1 - rp) * Real.exp (-(θ / (2 * a * c))) := by rw [hr3]; ring
        rw [h5, Real.log_mul hd1.ne' (Real.exp_pos _).ne', Real.log_exp]; field_simp; ring
      · rw [uIcc_of_le h32] at hu
        exact ((((hasDerivAt_id u).sub_const rp).log (sub_pos.2 (h31.trans_le hu.1)).ne').const_mul c)
    rw [← h4]
    refine intervalIntegral.integral_mono_on h32 i1.intervalIntegrable hcont.intervalIntegrable fun u hu => ?_
    have hu1 := h31.trans_le hu.1
    exact turn_density_ge hμ hrp h0 hu1 hu.2 (hout u hu1)
  have himg := intermediate_value_Icc' h32 hG
  have hmem : θ / (2 * a) ∈ Icc (∫ u in r1..r1, f u) (∫ u in r3..r1, f u) := ⟨by simp; positivity, hlow⟩
  obtain ⟨r2, hr2, he⟩ := himg hmem
  refine ⟨r2, h31.trans_le hr2.1, hr2.2, ?_⟩
  unfold loopTurn
  simp only at he
  rw [he]; field_simp

end RH.MPHole
