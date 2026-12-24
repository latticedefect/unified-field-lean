import Vendor.Whole.Dec24.GravityLaw.BianchiNine.Billiard
import Vendor.Whole.Dec24.GravityLaw.TwoDim.Geodesic
import Vendor.Whole.Dec24.GravityLaw.BianchiTwo.Bounce

/-!
# The billiard in the half-plane

`planePt v` is the point `x + iy` of the scale factors `v = β(s, x, y)`.

* `line_geodesic`: a null line `A + τ v` of the DeWitt form that enters the cone projects to a geodesic of `(dx² + dy²)/y²`
  (`RH.GravityLaw.TwoDim.halfPlane 1`, `RH.GravityLaw.IsGeodesic`), of unit speed in the parameter `log s`.
* `IsBilliard.segment`: between two bounces a billiard moves on one line. `IsBilliard.plane_free`: its point moves on one geodesic.
* `IsBilliard.plane_bounce`: at the wall `βᵢ = 0` the point leaves on the image of its geodesic under the reflection `wallRefl i`.
* `bounce_is_bianchiTwo`: the incoming and outgoing velocities are the two ends of a vacuum Bianchi II solution.

On the proof path: it carries the approach to the singularity to the table of the record, in the metric whose waves are the billiard's.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw
open RH.GravityLaw.DeWittWave
open RH.GravityLaw.TwoDim (halfPlane toCoord isGeodesic_halfPlane_iff quad_halfPlane)
open RH.WallLattice (reflect3 wall3 betaVec)
open Real (exp log)
open UpperHalfPlane Filter Set
open scoped BigOperators Topology

/-! ## 1. The point of the half-plane -/

/-- The point `x + iy` of the scale factors: `x = v₀/(v₀ + v₁)`, `y = s/(v₀ + v₁)` (`RH.GravityLaw.DeWittWave.unpolar`). -/
def planePt (v : Coord 3) : ℍ := if h : 0 < yOf v then ⟨⟨xOf v, yOf v⟩, h⟩ else UpperHalfPlane.I

theorem planePt_re {v : Coord 3} (h : v ∈ nappe) : (planePt v).re = xOf v := by
  rw [planePt, dif_pos (yOf_pos h)]; rfl

theorem planePt_im {v : Coord 3} (h : v ∈ nappe) : (planePt v).im = yOf v := by
  rw [planePt, dif_pos (yOf_pos h)]; rfl

/-- `β(s, planePt v) = v`: the point and `s` determine the scale factors. -/
theorem betaOf_planePt {v : Coord 3} (h : v ∈ nappe) : betaOf (sOf v) (planePt v) = v := by
  rw [betaOf, planePt_re h, planePt_im h, betaVec_unpolar h]

theorem planePt_betaOf {s : ℝ} (hs : 0 < s) (z : ℍ) : planePt (betaOf s z) = z := by
  have h : betaOf s z ∈ nappe := betaVec_mem hs z.im_pos
  apply UpperHalfPlane.ext_re_im
  · rw [planePt_re h, betaOf, xOf_betaVec hs z.im_pos]
  · rw [planePt_im h, betaOf, yOf_betaVec hs z.im_pos]

/-- The reflection of the scale factors in a wall is the reflection of the point. -/
theorem planePt_reflect {v : Coord 3} (h : v ∈ nappe) (i : Fin 3) :
    planePt (reflect3 (curvWall i) v) = wallRefl i (planePt v) := by
  conv_lhs => rw [← betaOf_planePt h]
  rw [← beta_wallRefl, planePt_betaOf (sOf_pos h)]

/-- Scale factors `≥ 0` inside the cone are in the nappe. -/
theorem mem_nappe_of_nonneg {A : Coord 3} (hA : ∀ i, 0 ≤ A i) (hq : dewitt A < 0) : A ∈ nappe := by
  refine ⟨hq, ?_⟩
  rw [Fin.sum_univ_three]
  have h0 := hA 0
  have h1 := hA 1
  have h2 := hA 2
  rcases (add_nonneg (add_nonneg h0 h1) h2).eq_or_lt with h | h
  · exfalso
    have e0 : A 0 = 0 := by linarith
    have e1 : A 1 = 0 := by linarith
    rw [dewitt_eq, e0, e1] at hq
    linarith
  · exact h

/-! ## 2. Null lines are geodesics -/

section Line

/-- The curve `x = (a + b w)/(c + d w)`, `y = e^ℓ/(c + d w)`, `w = e^(2ℓ)`. -/
def arc (a b c d ℓ : ℝ) : Coord 2 :=
  ![(a + b * exp ℓ ^ 2) / (c + d * exp ℓ ^ 2), exp ℓ / (c + d * exp ℓ ^ 2)]

variable {a b c d : ℝ} (hden : ∀ ℓ, 0 < c + d * exp ℓ ^ 2)

include hden

theorem arc_pos (ℓ : ℝ) : 0 < arc a b c d ℓ 1 := div_pos (Real.exp_pos ℓ) (hden ℓ)

theorem hasDerivAt_arc_zero (ℓ : ℝ) :
    HasDerivAt (fun ℓ => arc a b c d ℓ 0) (2 * (b * c - a * d) * (exp ℓ / (c + d * exp ℓ ^ 2)) ^ 2) ℓ := by
  have he := (Real.hasDerivAt_exp ℓ).fun_pow 2
  have hn := (hden ℓ).ne'
  have h := ((he.const_mul b).const_add a).fun_div ((he.const_mul d).const_add c) hn
  refine h.congr_deriv ?_
  push_cast
  field_simp
  ring

theorem hasDerivAt_arc_one (ℓ : ℝ) : HasDerivAt (fun ℓ => arc a b c d ℓ 1)
    (exp ℓ / (c + d * exp ℓ ^ 2) * ((c - d * exp ℓ ^ 2) / (c + d * exp ℓ ^ 2))) ℓ := by
  have he := (Real.hasDerivAt_exp ℓ).fun_pow 2
  have hn := (hden ℓ).ne'
  have h := (Real.hasDerivAt_exp ℓ).fun_div ((he.const_mul d).const_add c) hn
  refine h.congr_deriv ?_
  push_cast
  field_simp
  ring

/-- **These curves are geodesics of the half-plane** when `(bc − ad)² = cd`. -/
theorem isGeodesic_arc (hΔ : (b * c - a * d) ^ 2 = c * d) : IsGeodesic (halfPlane 1) (arc a b c d) ∧
    (∀ k, Differentiable ℝ fun ℓ => arc a b c d ℓ k) ∧ (∀ k, Differentiable ℝ (deriv fun ℓ => arc a b c d ℓ k)) ∧
    ∀ ℓ, quad (halfPlane 1) (arc a b c d ℓ) (fun k => deriv (fun ℓ => arc a b c d ℓ k) ℓ) = 1 := by
  have e0 : (deriv fun ℓ => arc a b c d ℓ 0) = fun ℓ => 2 * (b * c - a * d) * (exp ℓ / (c + d * exp ℓ ^ 2)) ^ 2 :=
    funext fun ℓ => (hasDerivAt_arc_zero hden ℓ).deriv
  have e1 : (deriv fun ℓ => arc a b c d ℓ 1) =
      fun ℓ => exp ℓ / (c + d * exp ℓ ^ 2) * ((c - d * exp ℓ ^ 2) / (c + d * exp ℓ ^ 2)) :=
    funext fun ℓ => (hasDerivAt_arc_one hden ℓ).deriv
  have hy := fun ℓ => hasDerivAt_arc_one (a := a) (b := b) hden ℓ
  have d0 : ∀ ℓ, HasDerivAt (fun ℓ => 2 * (b * c - a * d) * (exp ℓ / (c + d * exp ℓ ^ 2)) ^ 2)
      (4 * (b * c - a * d) * (exp ℓ / (c + d * exp ℓ ^ 2)) ^ 2 * ((c - d * exp ℓ ^ 2) / (c + d * exp ℓ ^ 2))) ℓ := by
    intro ℓ
    have h := ((hy ℓ).fun_pow 2).const_mul (2 * (b * c - a * d))
    refine h.congr_deriv ?_
    show 2 * (b * c - a * d) * (((2 : ℕ) : ℝ) * (exp ℓ / (c + d * exp ℓ ^ 2)) ^ (2 - 1) *
      (exp ℓ / (c + d * exp ℓ ^ 2) * ((c - d * exp ℓ ^ 2) / (c + d * exp ℓ ^ 2)))) = _
    push_cast
    ring
  have d1 : ∀ ℓ, HasDerivAt (fun ℓ => exp ℓ / (c + d * exp ℓ ^ 2) * ((c - d * exp ℓ ^ 2) / (c + d * exp ℓ ^ 2)))
      (exp ℓ / (c + d * exp ℓ ^ 2) * ((c - d * exp ℓ ^ 2) / (c + d * exp ℓ ^ 2)) ^ 2 -
        4 * (c * d) * (exp ℓ / (c + d * exp ℓ ^ 2)) ^ 3) ℓ := by
    intro ℓ
    have he := (Real.hasDerivAt_exp ℓ).fun_pow 2
    have hn := (hden ℓ).ne'
    have h := (hy ℓ).fun_mul (((he.const_mul d).const_sub c).fun_div ((he.const_mul d).const_add c) hn)
    refine h.congr_deriv ?_
    show exp ℓ / (c + d * exp ℓ ^ 2) * ((c - d * exp ℓ ^ 2) / (c + d * exp ℓ ^ 2)) *
      ((c - d * exp ℓ ^ 2) / (c + d * exp ℓ ^ 2)) + exp ℓ / (c + d * exp ℓ ^ 2) * _ = _
    push_cast
    field_simp
    ring
  refine ⟨(isGeodesic_halfPlane_iff one_ne_zero fun ℓ => (arc_pos hden ℓ).ne').2 fun ℓ => ?_, fun k => ?_, fun k => ?_,
    fun ℓ => ?_⟩
  · have hn := (hden ℓ).ne'
    have hex := Real.exp_ne_zero ℓ
    have hval : arc a b c d ℓ 1 = exp ℓ / (c + d * exp ℓ ^ 2) := rfl
    have e0' := congrFun e0 ℓ
    have e1' := congrFun e1 ℓ
    beta_reduce at e0' e1'
    rw [e0', e1', e0, e1, (d0 ℓ).deriv, (d1 ℓ).deriv, hval]
    constructor
    · field_simp
      ring
    · rw [show (2 * (b * c - a * d) * (exp ℓ / (c + d * exp ℓ ^ 2)) ^ 2) ^ 2 =
        4 * (c * d) * (exp ℓ / (c + d * exp ℓ ^ 2)) ^ 4 by rw [← hΔ]; ring]
      field_simp
  · fin_cases k
    · exact fun ℓ => (hasDerivAt_arc_zero hden ℓ).differentiableAt
    · exact fun ℓ => (hasDerivAt_arc_one hden ℓ).differentiableAt
  · fin_cases k
    · show Differentiable ℝ (deriv fun ℓ => arc a b c d ℓ 0)
      rw [e0]; exact fun ℓ => (d0 ℓ).differentiableAt
    · show Differentiable ℝ (deriv fun ℓ => arc a b c d ℓ 1)
      rw [e1]; exact fun ℓ => (d1 ℓ).differentiableAt
  · rw [quad_halfPlane]
    have hn := (hden ℓ).ne'
    have hex := Real.exp_ne_zero ℓ
    have hval : arc a b c d ℓ 1 = exp ℓ / (c + d * exp ℓ ^ 2) := rfl
    have e0' := congrFun e0 ℓ
    have e1' := congrFun e1 ℓ
    beta_reduce at e0' e1' ⊢
    rw [e0', e1', hval, show (2 * (b * c - a * d) * (exp ℓ / (c + d * exp ℓ ^ 2)) ^ 2) ^ 2 =
        4 * (c * d) * (exp ℓ / (c + d * exp ℓ ^ 2)) ^ 4 by rw [← hΔ]; ring]
    field_simp
    ring

end Line

/-- A curve in the half-plane that solves the geodesic equation of `(dx² + dy²)/y²` with unit speed. -/
structure UnitGeodesic (γ : ℝ → Coord 2) : Prop where
  pos : ∀ ℓ, 0 < γ ℓ 1
  geodesic : IsGeodesic (halfPlane 1) γ
  diff : ∀ k, Differentiable ℝ fun ℓ => γ ℓ k
  diff_deriv : ∀ k, Differentiable ℝ (deriv fun ℓ => γ ℓ k)
  speed : ∀ ℓ, quad (halfPlane 1) (γ ℓ) (fun k => deriv (fun ℓ => γ ℓ k) ℓ) = 1

/-- The pair sums of a null vector with positive sum are nonnegative, and at most one vanishes. -/
theorem null_pairs {v : Coord 3} (hv : dewitt v = 0) (hs : 0 < ∑ i, v i) :
    0 ≤ v 0 + v 1 ∧ 0 ≤ v 1 + v 2 ∧ 0 ≤ v 2 + v 0 := by
  rw [Fin.sum_univ_three] at hs
  rw [dewitt_eq] at hv
  have key : ∀ p r q : ℝ, 0 < p + r → (p + r) * p = 3 / 4 * p ^ 2 + 1 / 4 * q ^ 2 → 0 ≤ p := fun p r q h1 h2 =>
    nonneg_of_mul_nonneg_right (by rw [h2]; positivity) h1
  exact ⟨key _ (v 2) (v 0 - v 1) (by linarith) (by linear_combination (-1 / 2 : ℝ) * hv),
    key _ (v 0) (v 1 - v 2) (by linarith) (by linear_combination (-1 / 2 : ℝ) * hv),
    key _ (v 1) (v 2 - v 0) (by linarith) (by linear_combination (-1 / 2 : ℝ) * hv)⟩

/-- **A null line in the cone projects to a geodesic**: with `s` the DeWitt radius, the point of `A + τ v` is `γ(log s)`, `γ` a geodesic
of the half-plane metric of unit speed, and `s` increases with `τ`. -/
theorem line_geodesic {A v : Coord 3} (hA : ∀ i, 0 ≤ A i) (hq : dewitt A < 0) (hv : dewitt v = 0) (hs : 0 < ∑ i, v i) :
    ∃ γ : ℝ → Coord 2, UnitGeodesic γ ∧
      (∀ τ, dewitt (fun i => A i + v i * τ) < 0 → (fun i => A i + v i * τ) ∈ nappe ∧
        toCoord (planePt fun i => A i + v i * τ) = γ (log (sOf fun i => A i + v i * τ))) ∧
      ∃ c > 0, ∀ τ, dewitt (fun i => A i + v i * τ) = dewitt A - 2 * c * τ := by
  obtain ⟨p0, p1, p2⟩ := null_pairs hv hs
  have hv' := hv
  rw [dewitt_eq] at hv' hq
  rw [Fin.sum_univ_three] at hs
  have a0 := hA 0
  have a1 := hA 1
  have a2 := hA 2
  set q := A 0 * A 1 + A 1 * A 2 + A 2 * A 0 with hqdef
  have hq0 : 0 < q := by linarith
  set c := A 0 * (v 1 + v 2) + A 1 * (v 2 + v 0) + A 2 * (v 0 + v 1) with hc
  -- `c ≥ 0`, and `c = 0` would put `A` on the cone
  have hc0 : 0 < c := by
    have m0 := mul_nonneg a0 p1
    have m1 := mul_nonneg a1 p2
    have m2 := mul_nonneg a2 p0
    rcases (by linarith : 0 ≤ c).eq_or_lt with h | h
    · exfalso
      have z0 : A 0 * (v 1 + v 2) = 0 := by linarith
      have z1 : A 1 * (v 2 + v 0) = 0 := by linarith
      have z2 : A 2 * (v 0 + v 1) = 0 := by linarith
      -- two of the pair sums cannot vanish together
      have two : ∀ x y z : ℝ, 0 < x + y + z → x * y + y * z + z * x = 0 → x + y = 0 → y + z = 0 → False := by
        intro x y z h1 h2 h3 h4
        have ex : x = -y := by linarith
        have ez : z = -y := by linarith
        rw [ex, ez] at h2
        have : y ^ 2 = 0 := by linarith
        have hy : y = 0 := pow_eq_zero_iff two_ne_zero |>.1 this
        rw [ex, ez, hy] at h1
        norm_num at h1
      have hn : v 0 * v 1 + v 1 * v 2 + v 2 * v 0 = 0 := by linarith
      rcases mul_eq_zero.1 z0 with e0 | e0 <;> rcases mul_eq_zero.1 z1 with e1 | e1 <;>
        rcases mul_eq_zero.1 z2 with e2 | e2
      · rw [hqdef, e0, e1, e2] at hq0; norm_num at hq0
      · rw [hqdef, e0, e1] at hq0; norm_num at hq0
      · rw [hqdef, e0, e2] at hq0; norm_num at hq0
      · exact two (v 2) (v 0) (v 1) (by linarith) (by linarith) e1 e2
      · rw [hqdef, e1, e2] at hq0; norm_num at hq0
      · exact two (v 0) (v 1) (v 2) (by linarith) (by linarith) e2 e0
      · exact two (v 1) (v 2) (v 0) (by linarith) (by linarith) e0 e1
      · exact two (v 0) (v 1) (v 2) (by linarith) (by linarith) e2 e0
    · exact h
  have hform : ∀ τ, dewitt (fun i => A i + v i * τ) = -2 * (q + c * τ) := fun τ => by
    rw [dewitt_eq, hqdef, hc]
    linear_combination τ ^ 2 * hv'
  have hcne := hc0.ne'
  -- the coefficients of the curve
  set c' := A 0 + A 1 - (v 0 + v 1) * q / c with hc'
  set d := (v 0 + v 1) / c with hd
  set a' := A 0 - v 0 * q / c with ha'
  set b' := v 0 / c with hb'
  have hcc : c' * c = (A 0 + A 1) ^ 2 * v 2 + A 0 ^ 2 * v 1 + A 1 ^ 2 * v 0 := by
    rw [hc']; field_simp; rw [hc, hqdef]; ring
  have hΔ' : (v 0 * A 1 - A 0 * v 1) ^ 2 = (v 0 + v 1) * (c' * c) := by
    rw [hcc]; linear_combination (1 / 2 : ℝ) * (A 0 + A 1) ^ 2 * hv'
  have hΔ : (b' * c' - a' * d) ^ 2 = c' * d := by
    have e : b' * c' - a' * d = (v 0 * A 1 - A 0 * v 1) / c := by rw [hb', hc', ha', hd]; field_simp; ring
    rw [e, div_pow, hΔ', hd]; field_simp
  have hd0 : 0 ≤ d := div_nonneg p0 hc0.le
  have hden : ∀ ℓ, 0 < c' + d * exp ℓ ^ 2 := by
    intro ℓ
    have hE : 0 < exp ℓ ^ 2 := by positivity
    rcases p0.eq_or_lt with h | h
    · have e1 : v 1 = -v 0 := by linarith
      rw [e1] at hv'
      have e2 : v 0 ^ 2 = 0 := by linarith
      have e3 : v 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 e2
      have e4 : v 0 + v 1 = 0 := h.symm
      have hA01 : 0 < A 0 + A 1 := by
        rcases (add_nonneg a0 a1).eq_or_lt with h5 | h5
        · exfalso
          have e5 : A 0 = 0 := by linarith
          have e6 : A 1 = 0 := by linarith
          rw [hqdef, e5, e6] at hq0; norm_num at hq0
        · exact h5
      rw [hd, hc', e4]; simpa using hA01
    · have h1 : 0 ≤ c' * c := nonneg_of_mul_nonneg_right (by rw [← hΔ']; positivity) h
      have h2 : 0 ≤ c' := nonneg_of_mul_nonneg_left h1 hc0
      have h3 : 0 < d := div_pos h hc0
      have := mul_pos h3 hE
      linarith
  obtain ⟨g1, g2, g3, g4⟩ := isGeodesic_arc hden hΔ
  refine ⟨arc a' b' c' d, ⟨arc_pos hden, g1, g2, g3, g4⟩, fun τ hτ => ?_, c, hc0, fun τ => ?_⟩
  · rw [hform] at hτ
    have hw : 0 < q + c * τ := by linarith
    have hsOf : sOf (fun i => A i + v i * τ) = √(q + c * τ) := by
      rw [sOf]
      congr 1
      have h1 := hform τ
      rw [dewitt_eq] at h1
      linarith
    have hexp : exp (log (√(q + c * τ))) = √(q + c * τ) := Real.exp_log (Real.sqrt_pos.2 hw)
    have hD : c' + d * √(q + c * τ) ^ 2 = A 0 + v 0 * τ + (A 1 + v 1 * τ) := by
      rw [Real.sq_sqrt hw.le, hc', hd]; field_simp; ring
    have hNum : a' + b' * √(q + c * τ) ^ 2 = A 0 + v 0 * τ := by
      rw [Real.sq_sqrt hw.le, ha', hb']; field_simp; ring
    have hpos01 : 0 < A 0 + v 0 * τ + (A 1 + v 1 * τ) := by
      have := hden (log (√(q + c * τ)))
      rwa [hexp, hD] at this
    have hmem : (fun i => A i + v i * τ) ∈ nappe := by
      refine ⟨by rw [hform]; linarith, ?_⟩
      rw [Fin.sum_univ_three]
      have h1 := hform τ
      rw [dewitt_eq] at h1
      generalize A 0 + v 0 * τ = x at *
      generalize A 1 + v 1 * τ = y at *
      generalize A 2 + v 2 * τ = z at *
      have h2 : 0 < x * y + y * z + z * x := by linarith
      have h3 : 0 < (x + y) * (x + y + z) := by linarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y, sq_nonneg (x - y)]
      exact (pos_iff_pos_of_mul_pos h3).1 hpos01
    refine ⟨hmem, ?_⟩
    funext k
    fin_cases k
    · show (planePt fun i => A i + v i * τ).re = _
      rw [planePt_re hmem, hsOf, xOf]
      show _ = (a' + b' * exp (log √(q + c * τ)) ^ 2) / (c' + d * exp (log √(q + c * τ)) ^ 2)
      rw [hexp, hD, hNum]
    · show (planePt fun i => A i + v i * τ).im = _
      rw [planePt_im hmem, yOf, hsOf]
      show _ = exp (log √(q + c * τ)) / (c' + d * exp (log √(q + c * τ)) ^ 2)
      rw [hexp, hD]
  · rw [hform, dewitt_eq A]; ring

/-! ## 3. The billiard's point -/

theorem reflect_line (i : Fin 3) {A v : Coord 3} (hA : A i = 0) (x : ℝ) :
    reflect3 (curvWall i) (fun j => A j + v j * x) = fun j => A j + reflect3 (curvWall i) v j * x := by
  rw [reflect_curvWall, reflect_curvWall]
  funext j
  rw [hA]
  by_cases hj : j = i
  · simp only [hj, if_true, hA]; ring
  · simp only [hj, if_false]; ring

section

variable {B : Fin 3 → ℝ → ℝ} (hB : IsBilliard B)

include hB

/-- **Between two bounces a billiard moves on one line, with one null velocity.** -/
theorem IsBilliard.segment {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (hpos : ∀ τ ∈ Ioo s t, ∀ i, 0 < B i τ) :
    ∃ v : Fin 3 → ℝ, dewitt v = 0 ∧ ∀ τ ∈ Icc s t, ∀ i, B i τ = B i s + v i * (τ - s) := by
  have hloc : ∀ τ₀ ∈ Ioo s t, ∃ v : Fin 3 → ℝ, dewitt v = 0 ∧ ∀ᶠ τ in 𝓝 τ₀, ∀ i, B i τ = B i τ₀ + v i * (τ - τ₀) := by
    intro τ₀ h0
    obtain ⟨ε, hε, v, hv, h1⟩ := hB.free τ₀ (hs.trans_lt h0.1) (hpos τ₀ h0)
    exact ⟨v, hv, eventually_of_mem (Icc_mem_nhds (by linarith) (by linarith)) h1⟩
  choose! V hV hBV using hloc
  have hder : ∀ τ₀ ∈ Ioo s t, ∀ i, B i =ᶠ[𝓝 τ₀] fun τ => B i τ₀ + V τ₀ i * (τ - τ₀) := fun τ₀ h0 i =>
    (hBV τ₀ h0).mono fun τ h => h i
  have hd : ∀ (a c x : ℝ) (τ : ℝ), HasDerivAt (fun τ => a + c * (τ - x)) c τ := fun a c x τ => by
    simpa using (((hasDerivAt_id' τ).sub_const x).const_mul c).const_add a
  have hD : ∀ τ₀ ∈ Ioo s t, ∀ i, HasDerivAt (B i) (V τ₀ i) τ₀ := fun τ₀ h0 i =>
    (hd _ _ _ _).congr_of_eventuallyEq (hder τ₀ h0 i)
  have hloc2 : ∀ τ₀ ∈ Ioo s t, ∀ i, HasDerivAt (fun τ => V τ i) 0 τ₀ := by
    intro τ₀ h0 i
    refine (hasDerivAt_const τ₀ (V τ₀ i)).congr_of_eventuallyEq ?_
    filter_upwards [(hder τ₀ h0 i).eventuallyEq_nhds, Ioo_mem_nhds h0.1 h0.2] with τ h1 h2
    exact (hD τ h2 i).unique ((hd _ _ _ _).congr_of_eventuallyEq h1)
  set m := (s + t) / 2 with hm
  have hmI : m ∈ Ioo s t := ⟨by linarith, by linarith⟩
  have hconst : ∀ τ ∈ Ioo s t, ∀ i, V τ i = V m i := by
    intro τ hτ i
    exact (isOpen_Ioo).is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hloc2 x hx i).differentiableAt.differentiableWithinAt) (fun x hx => (hloc2 x hx i).deriv) hτ hmI
  have hcont : ∀ i, ContinuousOn (B i) (Icc s t) := by
    intro i
    obtain ⟨K, hK⟩ := hB.lipschitz
    have hK0 : 0 ≤ K := by
      have := (abs_nonneg _).trans (hK 0 le_rfl 1 zero_le_one 0)
      simpa using this
    have h1 : LipschitzOnWith (Real.toNNReal K) (B i) (Icc s t) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal K hK0, abs_sub_comm, abs_sub_comm x y]
      exact hK x (hs.trans hx.1) y (hs.trans hy.1) i
    exact h1.continuousOn
  refine ⟨V m, hV m hmI, fun τ hτ i => ?_⟩
  -- `B i − V m i (τ − s)` is constant on `[s, t]`
  have h1 : ∀ x ∈ Icc s t, B i x - V m i * (x - s) = B i s - V m i * (s - s) := by
    have hc : ContinuousOn (fun x => B i x - V m i * (x - s)) (Icc s t) := (hcont i).sub (by fun_prop)
    have hz : ∀ x ∈ interior (Icc s t), HasDerivAt (fun x => B i x - V m i * (x - s)) 0 x := fun x hx => by
      rw [interior_Icc] at hx
      have h2 := (hD x hx i).fun_sub (((hasDerivAt_id' x).sub_const s).const_mul (V m i))
      rw [hconst x hx i] at h2
      simpa using h2
    have hdz : DifferentiableOn ℝ (fun x => B i x - V m i * (x - s)) (interior (Icc s t)) := fun x hx =>
      (hz x hx).differentiableAt.differentiableWithinAt
    have hsm := left_mem_Icc.2 hst.le
    intro x hx
    exact le_antisymm
      (antitoneOn_of_deriv_nonpos (convex_Icc s t) hc hdz (fun x hx => (hz x hx).deriv.le) hsm hx hx.1)
      (monotoneOn_of_deriv_nonneg (convex_Icc s t) hc hdz (fun x hx => (hz x hx).deriv.ge) hsm hx hx.1)
  have := h1 τ hτ
  rw [sub_self, mul_zero, sub_zero] at this
  linarith

/-- Inside the cone a billiard's scale factors are in the nappe. -/
theorem IsBilliard.mem_nappe {τ : ℝ} (hτ : 0 ≤ τ) (hin : dewitt (fun i => B i τ) < 0) : (fun i => B i τ) ∈ nappe :=
  mem_nappe_of_nonneg (hB.nonneg τ hτ) hin

/-- Inside the cone a billiard meets at most one wall at a time. -/
theorem IsBilliard.one_wall {τ : ℝ} (hτ : 0 ≤ τ) (hin : dewitt (fun i => B i τ) < 0) {i : Fin 3} (hi : B i τ = 0) :
    ∀ j, j ≠ i → 0 < B j τ := by
  have p := hB.nonneg τ hτ
  rw [dewitt_eq] at hin
  intro j hj
  refine lt_of_le_of_ne (p j) fun h0 => ?_
  have h0' : B j τ = 0 := h0.symm
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi h0' hj hin <;>
    first
    | exact hj rfl
    | (rw [hi, h0'] at hin; norm_num at hin)

/-- **Between two bounces the point of the billiard moves on one geodesic of the half-plane.** -/
theorem IsBilliard.plane_free {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (hpos : ∀ τ ∈ Ioo s t, ∀ i, 0 < B i τ)
    (hin : ∀ τ ∈ Icc s t, dewitt (fun i => B i τ) < 0) (hgrow : B 0 s + B 1 s + B 2 s < B 0 t + B 1 t + B 2 t) :
    ∃ γ : ℝ → Coord 2, UnitGeodesic γ ∧
      ∀ τ ∈ Icc s t, toCoord (planePt fun i => B i τ) = γ (log (sOf fun i => B i τ)) := by
  obtain ⟨v, hv, hBv⟩ := hB.segment hs hst hpos
  have hsum : 0 < ∑ i, v i := by
    have e := fun i => hBv t (right_mem_Icc.2 hst.le) i
    rw [Fin.sum_univ_three]
    have h1 : (v 0 + v 1 + v 2) * (t - s) = (B 0 t + B 1 t + B 2 t) - (B 0 s + B 1 s + B 2 s) := by
      rw [e 0, e 1, e 2]; ring
    exact (pos_iff_pos_of_mul_pos (by rw [h1]; linarith)).2 (sub_pos.2 hst)
  obtain ⟨γ, hγ, h1, -⟩ := line_geodesic (A := fun i => B i s) (hB.nonneg s hs) (hin s (left_mem_Icc.2 hst.le)) hv hsum
  refine ⟨γ, hγ, fun τ hτ => ?_⟩
  have e : (fun i => B i τ) = fun i => B i s + v i * (τ - s) := funext fun i => hBv τ hτ i
  have h2 := hin τ hτ
  rw [e] at h2 ⊢
  exact (h1 (τ - s) h2).2

/-- **At a wall the point of the billiard is reflected**: it comes in on a geodesic `γ` and goes out on the image of the continuation of
`γ` under the reflection of the half-plane in that wall. -/
theorem IsBilliard.plane_bounce {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hin : dewitt (fun i => B i τ₀) < 0)
    (hgrow : ∀ s, 0 ≤ s → s < τ₀ → B 0 s + B 1 s + B 2 s < B 0 τ₀ + B 1 τ₀ + B 2 τ₀) {i : Fin 3} (hi : B i τ₀ = 0) :
    ∃ ε > 0, ∃ v : Fin 3 → ℝ, ∃ γ : ℝ → Coord 2, dewitt v = 0 ∧ v i ≤ 0 ∧ UnitGeodesic γ ∧
      (∀ τ, |τ - τ₀| ≤ ε → toCoord (planePt fun j => B j τ₀ + v j * (τ - τ₀)) =
        γ (log (sOf fun j => B j τ₀ + v j * (τ - τ₀)))) ∧
      (∀ τ ∈ Icc (τ₀ - ε) τ₀, (fun j => B j τ) = fun j => B j τ₀ + v j * (τ - τ₀)) ∧
      ∀ τ ∈ Icc τ₀ (τ₀ + ε), planePt (fun j => B j τ) = wallRefl i (planePt fun j => B j τ₀ + v j * (τ - τ₀)) := by
  obtain ⟨ε₁, hε₁, v, hv, hvi, hl, hr⟩ := hB.bounce τ₀ hτ₀ i hi (hB.one_wall hτ₀.le hin hi)
  have hsum : 0 < ∑ j, v j := by
    set s := max 0 (τ₀ - ε₁) with hs
    have hs0 : 0 ≤ s := le_max_left _ _
    have hs1 : s < τ₀ := max_lt hτ₀ (by linarith)
    have e := fun j => hl s ⟨le_max_right _ _, hs1.le⟩ j
    have h1 := hgrow s hs0 hs1
    rw [Fin.sum_univ_three]
    have h2 : (v 0 + v 1 + v 2) * (τ₀ - s) = (B 0 τ₀ + B 1 τ₀ + B 2 τ₀) - (B 0 s + B 1 s + B 2 s) := by
      rw [e 0, e 1, e 2]; ring
    exact (pos_iff_pos_of_mul_pos (by rw [h2]; linarith)).2 (sub_pos.2 hs1)
  obtain ⟨γ, hγ, h1, c, hc, hform⟩ := line_geodesic (A := fun j => B j τ₀) (hB.nonneg τ₀ hτ₀.le) hin hv hsum
  -- a time on which the continued line stays in the cone
  set δ := -dewitt (fun j => B j τ₀) / (4 * c) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by linarith)
  have hstay : ∀ x, |x| ≤ δ → dewitt (fun j => B j τ₀ + v j * x) < 0 := fun x hx => by
    rw [hform]
    have h2 : -(2 * c * x) ≤ 2 * c * δ := by
      have := mul_le_mul_of_nonneg_left (abs_le.1 hx).1 (by linarith : 0 ≤ 2 * c)
      linarith
    have h3 : 2 * c * δ = -dewitt (fun j => B j τ₀) / 2 := by rw [hδ]; field_simp; ring
    linarith
  refine ⟨min ε₁ δ, lt_min hε₁ hδ0, v, γ, hv, hvi, hγ, fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
  · exact (h1 _ (hstay _ (hτ.trans (min_le_right _ _)))).2
  · exact funext fun j => hl τ ⟨by linarith [hτ.1, min_le_left ε₁ δ], hτ.2⟩ j
  · have h2 : |τ - τ₀| ≤ δ := by
      rw [abs_of_nonneg (sub_nonneg.2 hτ.1)]; linarith [hτ.2, min_le_right ε₁ δ]
    have hmem := (h1 _ (hstay _ h2)).1
    rw [← planePt_reflect hmem, reflect_line i hi]
    congr 1
    exact funext fun j => hr τ ⟨hτ.1, by linarith [hτ.2, min_le_left ε₁ δ]⟩ j

end

/-- **The bounce is the one of vacuum Bianchi II** (`RH.GravityLaw.BianchiTwo.bounce_law`): an incoming null velocity `v` with `vᵢ < 0` and
its reflection are, after the relabelling that makes the wall the first, the velocities at the two ends of a vacuum solution of Bianchi
type II for all times. The singularity being at `t → −∞`, the incoming velocity is the one at `t → +∞`. -/
theorem bounce_is_bianchiTwo {v : Fin 3 → ℝ} (hv : dewitt v = 0) {i : Fin 3} (hi : v i < 0) :
    ∃ b : Fin 3 → ℝ → ℝ, (∀ k, ContDiff ℝ 2 (b k)) ∧ IsVacuum (RH.GravityLaw.BianchiTwo.gauged b) Set.univ ∧
      Tendsto (fun t k => deriv (b k) t) atTop (𝓝 fun k => v (Equiv.swap 0 i k)) ∧
      Tendsto (fun t k => deriv (b k) t) atBot (𝓝 fun k => reflect3 (curvWall i) v (Equiv.swap 0 i k)) := by
  set σ := Equiv.swap 0 i with hσ
  have hw : dewitt (fun k => v (σ k)) = 0 := (dewitt_relabel σ v).trans hv
  have h0 : v (σ 0) < 0 := by rw [hσ, Equiv.swap_apply_left]; exact hi
  rw [dewitt_eq] at hw
  set k := -v (σ 0) with hk
  have hk0 : 0 < k := by linarith
  set w : Fin 2 → ℝ := ![v (σ 1) + v (σ 0), v (σ 2) + v (σ 0)] with hwdef
  have hww : w 0 * w 1 = k ^ 2 := by
    show (v (σ 1) + v (σ 0)) * (v (σ 2) + v (σ 0)) = _
    rw [hk]; linear_combination (-1 / 2 : ℝ) * hw
  refine ⟨RH.GravityLaw.BianchiTwo.taub k 0 0 w, fun j => RH.GravityLaw.BianchiTwo.contDiff_taub hk0 0 0 w j,
    (RH.GravityLaw.BianchiTwo.taub_isVacuum hk0 0 0 w hww).1, ?_, ?_⟩
  · have h1 := RH.GravityLaw.BianchiTwo.tendsto_deriv_taub_atTop hk0 0 0 w
    convert h1 using 2
    funext j
    fin_cases j
    · show v (σ 0) = -k; rw [hk]; ring
    · show v (σ 1) = v (σ 1) + v (σ 0) + k; rw [hk]; ring
    · show v (σ 2) = v (σ 2) + v (σ 0) + k; rw [hk]; ring
  · have h1 := RH.GravityLaw.BianchiTwo.tendsto_deriv_taub_atBot hk0 0 0 w
    convert h1 using 2
    funext j
    have hinv : ∀ l, σ (σ l) = l := fun l => Equiv.swap_apply_self 0 i l
    have e : reflect3 (curvWall i) v (σ j) = reflect3 (curvWall 0) (fun l => v (σ l)) j := by
      have := reflect_relabel i (fun l => v (σ l)) (σ j)
      rw [← hσ] at this
      simp only [hinv] at this
      exact this
    rw [e, reflect_curvWall]
    fin_cases j
    · show -v (σ 0) = k; rw [hk]
    · show v (σ 1) + 2 * v (σ 0) = v (σ 1) + v (σ 0) - k; rw [hk]; ring
    · show v (σ 2) + 2 * v (σ 0) = v (σ 2) + v (σ 0) - k; rw [hk]; ring

end RH.GravityLaw.BianchiNine
