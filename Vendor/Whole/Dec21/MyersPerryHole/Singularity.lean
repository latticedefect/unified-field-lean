import Vendor.Whole.Dec21.MyersPerryHole.Kretschmann
import Vendor.Whole.Dec21.MyersPerryHole.BlackHole

/-!
# The curvature singularity of the equal-spin black holes

* `mp_kretschmann`: `R_{abcd} R^{abcd} = ψ · D D (r · D D H)`, `D = k·∂`, for the equal-spin metric in every even dimension.
* `infall p s = p − s K`: the infalling light ray from `p`; `rr_infall`: its radius is `r(p) − s`.
* `kretschmann_equator`: where `a z = 0`, `R_{abcd} R^{abcd} = μ² q(y)/((r² + a²)^{2m} r⁶)`, `y = r²/(r² + a²)`, `q = q4 m`,
  `q(0) = 12`.
* `EndsInSingularity g U p`: a future-directed light ray from `p`, a geodesic with affine parameter `s`, stays in `U` for
  `0 ≤ s < S`, `S` finite, and `R_{abcd} R^{abcd} → +∞` along it as `s → S`.
* `ends_in_singularity`: **the infalling light ray from every point of the equatorial plane `z = 0` ends in a curvature
  singularity**, at `S = r(p)`; with `a = 0`, from every point.
* `infall_in_hole`: for a black hole the end of the ray lies in the black-hole region; `naked`: below the extremal mass there is
  no black-hole region and the singularity is still there.

On the proof path: the singularity of the thesis's cell, `RH.MPHole.cell_singularity`.
-/

set_option autoImplicit false

namespace RH.MPHole

open Set Filter Topology

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A future-directed affinely parametrised light ray from `p` reaches unbounded curvature at a finite parameter. -/
def EndsInSingularity (g : (Ix n → ℝ) → Matrix (Ix n) (Ix n) ℝ) (U : Set (Ix n → ℝ)) (p : Ix n → ℝ) : Prop :=
  ∃ (γ v : ℝ → Ix n → ℝ) (S : ℝ), 0 < S ∧ γ 0 = p ∧
    (∀ s ∈ Ico 0 S, γ s ∈ U ∧ HasDerivAt γ (v s) s ∧ quad (g (γ s)) (v s) = 0 ∧ 0 < v s (Sum.inl 0) ∧
      ∀ ρ, HasDerivAt (fun s => v s ρ) (-∑ μ, ∑ ν, christoffel g ρ μ ν (γ s) * v s μ * v s ν) s) ∧
    Tendsto (fun s => kretschmann g (γ s)) (𝓝[<] S) atTop

variable {m : ℕ} {μ a : ℝ} {J : Matrix n n ℝ} {x : Ix n → ℝ}

theorem mp_smoothData (hcard : Fintype.card n = 2 * (m + 1)) (hJ : IsRot J) (μ a : ℝ) :
    SmoothData sgn (dom a) (HH m μ a) (psi m μ a) (kk a J) where
  toVacuumData := mp_vacuumData hcard hJ μ a
  sH _ hx := contDiffAt_HH hx
  sψ _ hx := contDiffAt_psi hx
  sk i _ hx := contDiffAt_kk hx i

/-- `T (ψ f) = ψ D f`. -/
theorem Tk_psi (S : SmoothData sgn (dom a) (HH m μ a) (psi m μ a) (kk a J)) {f : (Ix n → ℝ) → ℝ} (hf : Sm (dom a) f)
    (hx : x ∈ dom a) : Tk sgn (kk a J) (fun y => psi m μ a y * f y) x = psi m μ a x * Dk sgn (kk a J) f x := by
  have h1 : ∀ β, pd β (fun y => psi m μ a y * f y) x = pd β (psi m μ a) x * f x + psi m μ a x * pd β f x := fun β =>
    ((S.sψ.hp hx).mul (hf.hp hx)).pd β
  have h2 := S.conserved x hx
  have h3 : Dk sgn (kk a J) (fun y => psi m μ a y * f y) x
      = f x * (∑ β, sgn β * kk a J β x * pd β (psi m μ a) x) + psi m μ a x * Dk sgn (kk a J) f x := by
    unfold Dk
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ => by rw [h1]; ring
  unfold Tk
  rw [h3]
  unfold dvg
  linear_combination (f x) * h2

/-- **The Kretschmann scalar of the equal-spin metric**: `ψ · D D (r · D D H)`. -/
theorem mp_kretschmann (hcard : Fintype.card n = 2 * (m + 1)) (hJ : IsRot J) (hx : x ∈ dom a) :
    kretschmann (mp m μ a J) x = psi m μ a x *
      Dk sgn (kk a J) (Dk sgn (kk a J) fun y => rr a y * lam sgn (HH m μ a) (kk a J) y) x := by
  have S := mp_smoothData (m := m) hcard hJ μ a
  have sr : Sm (dom (n := n) a) (rr a) := fun _ hx => contDiffAt_rr hx
  have sf : Sm (dom (n := n) a) fun y => rr a y * lam sgn (HH m μ a) (kk a J) y := sr.mul (S.s_Dk S.s_along)
  have h1 : (fun y => HH m μ a y * lam sgn (HH m μ a) (kk a J) y)
      = fun y => psi m μ a y * (rr a y * lam sgn (HH m μ a) (kk a J) y) := funext fun y => by unfold HH; ring
  have h2 : Tk sgn (kk a J) (Tk sgn (kk a J) fun y => HH m μ a y * lam sgn (HH m μ a) (kk a J) y) x
      = Tk sgn (kk a J) (fun y => psi m μ a y * Dk sgn (kk a J) (fun y => rr a y * lam sgn (HH m μ a) (kk a J) y) y) x := by
    rw [h1]
    unfold Tk Dk
    simp only []
    congr 1
    · refine Finset.sum_congr rfl fun β _ => ?_
      congr 1
      exact Sm.congr_on isOpen_dom hx (fun y hy => Tk_psi S sf hy) β
    · congr 1; exact Tk_psi S sf hx
  exact (S.kretschmann_kerrSchild hx).trans (h2.trans (Tk_psi S (S.s_Dk sf) hx))

/-! ## The infalling light ray -/

/-- The infalling light ray `p − s K`, `K^α = ε_α k_α(p)`. -/
noncomputable def infall (a : ℝ) (J : Matrix n n ℝ) (p : Ix n → ℝ) (s : ℝ) (α : Ix n) : ℝ := p α - s * (sgn α * kk a J α p)

section Infall

variable {p : Ix n → ℝ} (hJ : IsRot J) (hp : p ∈ dom a)
include hJ hp

/-- `w = r k_w − a J k_w`. -/
theorem w_eq (i : n) : p (Sum.inr i) = rr a p * kk a J (Sum.inr i) p - a * ∑ l, J i l * kk a J (Sum.inr l) p := by
  have hP := PP_pos hp
  have h1 : ∑ l, J i l * kk a J (Sum.inr l) p
      = rr a p / PP a p * (∑ l, J i l * p (Sum.inr l)) + a / PP a p * ∑ l, J i l * jw J p l := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [kk]; ring
  rw [h1, sum_J_jw hJ, show ∑ l, J i l * p (Sum.inr l) = jw J p i from rfl]
  simp only [kk]; field_simp; unfold PP; ring

/-- **The radius along the ray is `r(p) − s`.** -/
theorem rr_infall {s : ℝ} (hs : s < rr a p) : rr a (infall a J p s) = rr a p - s := by
  have h0 : 0 < rr a p := hp
  refine rr_unique (sub_pos.2 hs) ?_
  have h1 : ∑ i, infall a J p s (Sum.inr i) ^ 2 = (∑ i, p (Sum.inr i) ^ 2) - 2 * s * (∑ i, p (Sum.inr i) * kk a J (Sum.inr i) p)
      + s ^ 2 * ∑ i, kk a J (Sum.inr i) p ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [infall, sgn]; ring
  have h2 : infall a J p s (Sum.inl 1) = (rr a p - s) * cc a p := by
    simp only [infall, sgn, kk]; rw [z_eq hp]; ring
  rw [h1, h2, wsq_eq hp, sum_w_kk hJ hp, sum_kk_kk hJ hp]; unfold PP; ring

theorem infall_mem {s : ℝ} (hs : s < rr a p) : infall a J p s ∈ dom a := by
  show 0 < rr a (infall a J p s)
  rw [rr_infall hJ hp hs]; exact sub_pos.2 hs

theorem cc_infall {s : ℝ} (hs : s < rr a p) : cc a (infall a J p s) = cc a p := by
  have h1 : rr a p - s ≠ 0 := (sub_pos.2 hs).ne'
  unfold cc
  rw [rr_infall hJ hp hs]
  have h2 : infall a J p s (Sum.inl 1) = (rr a p - s) * cc a p := by
    simp only [infall, sgn, kk]; rw [z_eq hp]; ring
  rw [h2]; unfold cc; field_simp

/-- `k` is constant along the ray. -/
theorem kk_infall {s : ℝ} (hs : s < rr a p) : ∀ α, kk a J α (infall a J p s) = kk a J α p := by
  refine forall_ix rfl (cc_infall hJ hp hs) fun i => ?_
  have hP := PP_pos (infall_mem hJ hp hs)
  have h1 : jw J (infall a J p s) i = jw J p i - s * ∑ l, J i l * kk a J (Sum.inr l) p := by
    unfold jw
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by simp only [infall, sgn]; ring
  have hw := w_eq hJ hp i
  have hj : jw J p i = rr a p * (∑ l, J i l * kk a J (Sum.inr l) p) + a * kk a J (Sum.inr i) p := by
    have h2 : ∀ l, J i l * p (Sum.inr l)
        = rr a p * (J i l * kk a J (Sum.inr l) p) - a * (J i l * ∑ q, J l q * kk a J (Sum.inr q) p) := fun l => by
      rw [w_eq hJ hp l]; ring
    have h3 : ∑ l, J i l * ∑ q, J l q * kk a J (Sum.inr q) p = -kk a J (Sum.inr i) p :=
      sum_J_jw hJ (x := fun α => kk a J α p) i
    unfold jw
    rw [Finset.sum_congr rfl fun l _ => h2 l, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3]; ring
  have h4 : infall a J p s (Sum.inr i) = p (Sum.inr i) - s * kk a J (Sum.inr i) p := by simp only [infall, sgn]; ring
  show (rr a (infall a J p s) * infall a J p s (Sum.inr i) + a * jw J (infall a J p s) i) / PP a (infall a J p s) = _
  rw [div_eq_iff hP.ne', h1, h4, hj, hw]
  unfold PP
  rw [rr_infall hJ hp hs]; ring

omit hp hJ in
theorem infall_deriv (s : ℝ) : HasDerivAt (infall a J p) (fun α => -(sgn α * kk a J α p)) s := by
  rw [hasDerivAt_pi]
  intro α
  have h := ((hasDerivAt_id s).mul_const (sgn α * kk a J α p)).const_sub (p α)
  simpa [infall] using h

/-- Along the ray, `D f` is `−d/ds`: in the radius `ρ = r(p) − s`, `D = d/dρ`. -/
theorem Dk_infall {f : (Ix n → ℝ) → ℝ} (hf : Sm (dom a) f) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun ρ => f (infall a J p (rr a p - ρ))) (Dk sgn (kk a J) f (infall a J p (rr a p - ρ))) ρ := by
  have hs : rr a p - ρ < rr a p := by linarith
  have hm := infall_mem hJ hp hs
  have h1 : HasDerivAt (fun ρ => infall a J p (rr a p - ρ)) (fun α => sgn α * kk a J α p) ρ := by
    rw [hasDerivAt_pi]
    intro α
    have h := (((hasDerivAt_id ρ).const_sub (rr a p)).mul_const (sgn α * kk a J α p)).const_sub (p α)
    simpa [infall] using h
  have h2 : HasFDerivAt f (lform fun i => pd i f (infall a J p (rr a p - ρ))) (infall a J p (rr a p - ρ)) := hf.hp hm
  have h3 := h2.comp_hasDerivAt ρ h1
  refine h3.congr_deriv ?_
  rw [lform_apply]; unfold Dk
  exact Finset.sum_congr rfl fun α _ => by rw [kk_infall hJ hp hs]; ring

end Infall

/-! ## The scalar on the equatorial plane -/

/-- `y = ρ²/(ρ² + a²)`. -/
noncomputable def yy (a ρ : ℝ) : ℝ := ρ ^ 2 / (ρ ^ 2 + a ^ 2)

/-- `(ρ² + a²)^{−m}`. -/
noncomputable def pp (m : ℕ) (a ρ : ℝ) : ℝ := ((ρ ^ 2 + a ^ 2) ^ m)⁻¹

theorem yy_deriv {ρ : ℝ} (hρ : 0 < ρ) : HasDerivAt (yy a) (2 * yy a ρ * (1 - yy a ρ) / ρ) ρ := by
  have h0 : ρ ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_pow 2 ρ).fun_div ((hasDerivAt_pow 2 ρ).add_const (a ^ 2)) h0
  refine h.congr_deriv ?_
  unfold yy; field_simp; ring

theorem pp_deriv (m : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : HasDerivAt (pp m a) (-(2 * m * yy a ρ) * pp m a ρ / ρ) ρ := by
  have h0 : ρ ^ 2 + a ^ 2 ≠ 0 := by positivity
  have h := (((hasDerivAt_pow 2 ρ).add_const (a ^ 2)).fun_pow m).fun_inv (pow_ne_zero m h0)
  refine h.congr_deriv ?_
  have hm : (m : ℝ) * (ρ ^ 2 + a ^ 2) ^ (m - 1) = m * (ρ ^ 2 + a ^ 2) ^ m / (ρ ^ 2 + a ^ 2) := by
    rcases m with _ | m
    · simp
    · rw [Nat.add_sub_cancel]; field_simp; ring
  rw [hm]; unfold yy pp
  have hQ : (ρ ^ 2 + a ^ 2) ^ m ≠ 0 := pow_ne_zero m h0
  generalize (ρ ^ 2 + a ^ 2) ^ m = Q at hQ ⊢
  field_simp; ring

/-- `d/dρ (p ρ^{−N} Q(y)) = p ρ^{−N−1} ((−2my − N) Q + 2y(1 − y) Q′)`. -/
theorem step_deriv (m N : ℕ) (c : ℝ) {Q : ℝ → ℝ} {q' ρ : ℝ} (hρ : 0 < ρ) (hQ : HasDerivAt Q q' (yy a ρ)) :
    HasDerivAt (fun ρ => c * (pp m a ρ / ρ ^ N * Q (yy a ρ)))
      (c * (pp m a ρ / ρ ^ (N + 1) * ((-(2 * m * yy a ρ) - N) * Q (yy a ρ) + 2 * yy a ρ * (1 - yy a ρ) * q'))) ρ := by
  have hN : ρ ^ N ≠ 0 := pow_ne_zero N hρ.ne'
  have h := ((((pp_deriv (a := a) m hρ).fun_div (hasDerivAt_pow N ρ) hN).fun_mul (hQ.comp ρ (yy_deriv hρ))).const_mul c)
  refine h.congr_deriv ?_
  have hN' : (N : ℝ) * ρ ^ (N - 1) = N * ρ ^ N / ρ := by
    rcases N with _ | N
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; field_simp
  rw [hN', pow_succ]
  simp only [Function.comp]
  generalize Q (yy a ρ) = u
  generalize yy a ρ = y
  generalize pp m a ρ = P
  field_simp; ring

/-- The polynomials of the successive derivatives. -/
def q1 (m : ℕ) (y : ℝ) : ℝ := -(2 * m * y) - 1
def q2 (m : ℕ) (y : ℝ) : ℝ := 4 * m * (m + 1) * y ^ 2 + 2 * m * y + 2
def q3 (m : ℕ) (y : ℝ) : ℝ := -(8 * m * (m + 1) * (m + 2) * y ^ 3) + 4 * m * (m + 1) * y ^ 2 - 4 * m * y - 4
/-- `q4 m y`: `R_{abcd} R^{abcd} · r⁶ (r² + a²)^{2m}/μ²` on the equatorial plane, in `y = r²/(r² + a²)`. -/
def q4 (m : ℕ) (y : ℝ) : ℝ :=
  (-(2 * m * y) - 3) * q3 m y + 2 * y * (1 - y) * (-(24 * m * (m + 1) * (m + 2) * y ^ 2) + 8 * m * (m + 1) * y - 4 * m)

theorem q4_zero (m : ℕ) : q4 m 0 = 12 := by unfold q4 q3; ring
theorem q4_one (m : ℕ) : q4 m 1 = 4 * (m + 1) ^ 2 * (2 * m + 1) * (2 * m + 3) := by unfold q4 q3; ring

theorem poly_deriv (c0 c1 c2 c3 y : ℝ) :
    HasDerivAt (fun y => c3 * y ^ 3 + c2 * y ^ 2 + c1 * y + c0) (3 * c3 * y ^ 2 + 2 * c2 * y + c1) y := by
  have h := ((((hasDerivAt_pow 3 y).const_mul c3).fun_add ((hasDerivAt_pow 2 y).const_mul c2)).fun_add
    ((hasDerivAt_id y).const_mul c1)).add_const c0
  refine h.congr_deriv ?_
  norm_num; ring

/-- **The Kretschmann scalar where `a z = 0`**: `μ² q(y)/((r² + a²)^{2m} r⁶)`, `y = r²/(r² + a²)`. -/
theorem kretschmann_equator (hcard : Fintype.card n = 2 * (m + 1)) (hJ : IsRot J) (hx : x ∈ dom a)
    (hz : a * x (Sum.inl 1) = 0) :
    kretschmann (mp m μ a J) x = μ ^ 2 * pp m a (rr a x) ^ 2 * q4 m (yy a (rr a x)) / rr a x ^ 6 := by
  have S := mp_smoothData (m := m) hcard hJ μ a
  have h0 : 0 < rr a x := hx
  have hc : a ^ 2 * cc a x ^ 2 = 0 := by
    have : a * cc a x = 0 := by unfold cc; rw [← mul_div_assoc, hz, zero_div]
    rw [← mul_pow, this]; ring
  set ℓ : ℝ → Ix n → ℝ := fun ρ => infall a J x (rr a x - ρ) with hℓ
  have hlt : ∀ {ρ : ℝ}, 0 < ρ → rr a x - ρ < rr a x := fun h => by linarith
  have hrr : ∀ {ρ : ℝ}, 0 < ρ → rr a (ℓ ρ) = ρ := fun h => by rw [hℓ]; simp only; rw [rr_infall hJ hx (hlt h)]; ring
  have hpsi : ∀ {ρ : ℝ}, 0 < ρ → psi m μ a (ℓ ρ) = μ * (pp m a ρ / ρ ^ 2 * 1) := by
    intro ρ h
    have h1 : cc a (ℓ ρ) = cc a x := cc_infall hJ hx (hlt h)
    unfold psi PP SS pp
    rw [hrr h, h1, hc]
    have : ρ ^ 2 + a ^ 2 ≠ 0 := by positivity
    have hQ : (ρ ^ 2 + a ^ 2) ^ m ≠ 0 := pow_ne_zero m this
    field_simp; ring
  have hloc : ∀ {f g : ℝ → ℝ}, (∀ ρ, 0 < ρ → f ρ = g ρ) → ∀ {ρ : ℝ}, 0 < ρ → f =ᶠ[𝓝 ρ] g := by
    intro f g h ρ hρ
    filter_upwards [Ioi_mem_nhds hρ] with t ht using h t ht
  -- `H`, `D H`, `D D H`, `r D D H` and its two derivatives along the ray
  have e0 : ∀ ρ, 0 < ρ → HH m μ a (ℓ ρ) = μ * (pp m a ρ / ρ ^ 1 * (fun _ => (1 : ℝ)) (yy a ρ)) := by
    intro ρ h; unfold HH; rw [hrr h, hpsi h]; field_simp
  have e1 : ∀ ρ, 0 < ρ → along sgn (HH m μ a) (kk a J) (ℓ ρ) = μ * (pp m a ρ / ρ ^ 2 * q1 m (yy a ρ)) := by
    intro ρ h
    have h1 := (Dk_infall hJ hx S.sH h).congr_of_eventuallyEq (hloc (fun t ht => (e0 t ht).symm) h)
    have h2 := h1.unique (step_deriv m 1 μ h (hasDerivAt_const _ _))
    refine (show along sgn (HH m μ a) (kk a J) (ℓ ρ) = Dk sgn (kk a J) (HH m μ a) (ℓ ρ) from rfl).trans (h2.trans ?_)
    unfold q1; push_cast; ring
  have d1 : ∀ y, HasDerivAt (q1 m) (-(2 * m)) y := fun y => by
    refine ((poly_deriv (-1) (-(2 * m)) 0 0 y).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · unfold q1; ring
    · ring
  have e2 : ∀ ρ, 0 < ρ → rr a (ℓ ρ) * lam sgn (HH m μ a) (kk a J) (ℓ ρ) = μ * (pp m a ρ / ρ ^ 2 * q2 m (yy a ρ)) := by
    intro ρ h
    have h1 := (Dk_infall hJ hx S.s_along h).congr_of_eventuallyEq (hloc (fun t ht => (e1 t ht).symm) h)
    have h2 := h1.unique (step_deriv m 2 μ h (d1 _))
    rw [show lam sgn (HH m μ a) (kk a J) (ℓ ρ) = Dk sgn (kk a J) (along sgn (HH m μ a) (kk a J)) (ℓ ρ) from rfl, h2, hrr h]
    unfold q1 q2; push_cast; field_simp; ring
  have sr : Sm (dom (n := n) a) (rr a) := fun _ hx => contDiffAt_rr hx
  have sf : Sm (dom (n := n) a) fun y => rr a y * lam sgn (HH m μ a) (kk a J) y := sr.mul (S.s_Dk S.s_along)
  have d2 : ∀ y, HasDerivAt (q2 m) (8 * m * (m + 1) * y + 2 * m) y := fun y => by
    refine ((poly_deriv 2 (2 * m) (4 * m * (m + 1)) 0 y).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · unfold q2; ring
    · ring
  have e3 : ∀ ρ, 0 < ρ → Dk sgn (kk a J) (fun y => rr a y * lam sgn (HH m μ a) (kk a J) y) (ℓ ρ)
      = μ * (pp m a ρ / ρ ^ 3 * q3 m (yy a ρ)) := by
    intro ρ h
    have h1 := (Dk_infall hJ hx sf h).congr_of_eventuallyEq (hloc (fun t ht => (e2 t ht).symm) h)
    rw [h1.unique (step_deriv m 2 μ h (d2 _))]
    unfold q2 q3; push_cast; ring
  have d3 : ∀ y, HasDerivAt (q3 m) (-(24 * m * (m + 1) * (m + 2) * y ^ 2) + 8 * m * (m + 1) * y - 4 * m) y := fun y => by
    refine ((poly_deriv (-4) (-(4 * m)) (4 * m * (m + 1)) (-(8 * m * (m + 1) * (m + 2))) y).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · unfold q3; ring
    · ring
  have e4 : Dk sgn (kk a J) (Dk sgn (kk a J) fun y => rr a y * lam sgn (HH m μ a) (kk a J) y) (ℓ (rr a x))
      = μ * (pp m a (rr a x) / rr a x ^ 4 * q4 m (yy a (rr a x))) := by
    have h1 := (Dk_infall hJ hx (S.s_Dk sf) h0).congr_of_eventuallyEq (hloc (fun t ht => (e3 t ht).symm) h0)
    rw [h1.unique (step_deriv m 3 μ h0 (d3 _))]
    unfold q4; push_cast; ring
  have hend : ℓ (rr a x) = x := by funext α; simp [hℓ, infall]
  have h2 := hpsi h0
  rw [hend] at e4 h2
  rw [mp_kretschmann hcard hJ hx, e4, h2]
  field_simp

/-! ## The singularity -/

/-- `μ² p² q(y)/ρ⁶ → +∞` as `ρ → 0`. -/
theorem blow_up (m : ℕ) (hμ : μ ≠ 0) (a : ℝ) :
    Tendsto (fun ρ => μ ^ 2 * pp m a ρ ^ 2 * q4 m (yy a ρ) / ρ ^ 6) (𝓝[>] 0) atTop := by
  have h6 : Tendsto (fun ρ : ℝ => (ρ ^ 6)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : Tendsto (fun ρ : ℝ => ρ ^ 6) (𝓝 0) (𝓝 0) := by simpa using (continuous_pow 6).tendsto (0 : ℝ)
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ hρ
      exact pow_pos (mem_Ioi.1 hρ) 6
  by_cases ha : a = 0
  · subst ha
    have hc : 0 < μ ^ 2 * q4 m 1 := by rw [q4_one]; positivity
    refine tendsto_atTop_mono' _ ?_ (h6.const_mul_atTop hc)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
    have h0 : 0 < ρ := hρ.1
    have hy : yy 0 ρ = 1 := by unfold yy; field_simp; ring
    have hp : 1 ≤ pp m 0 ρ ^ 2 := by
      have h1 : (ρ ^ 2 + 0 ^ 2) ^ m ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith [hρ.2])
      have h2 : 1 ≤ pp m 0 ρ := one_le_inv_iff₀.2 ⟨by positivity, h1⟩
      exact one_le_pow₀ h2
    rw [hy, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left hp hc.le
    linarith
  · have hcont : Tendsto (fun ρ => μ ^ 2 * pp m a ρ ^ 2 * q4 m (yy a ρ)) (𝓝[>] 0)
        (𝓝 (μ ^ 2 * pp m a 0 ^ 2 * q4 m (yy a 0))) := by
      have ha2 : ∀ ρ : ℝ, ρ ^ 2 + a ^ 2 ≠ 0 := fun ρ => by positivity
      have h1 : Continuous fun ρ => μ ^ 2 * pp m a ρ ^ 2 * q4 m (yy a ρ) := by
        have hy : Continuous (yy a) := by unfold yy; exact Continuous.div (by fun_prop) (by fun_prop) ha2
        have hp : Continuous (pp m a) := by
          unfold pp; exact Continuous.inv₀ (by fun_prop) fun ρ => pow_ne_zero m (ha2 ρ)
        have hq : Continuous (q4 m) := by unfold q4 q3; fun_prop
        exact (continuous_const.mul (hp.pow 2)).mul (hq.comp hy)
      exact (h1.tendsto 0).mono_left nhdsWithin_le_nhds
    have hpos : 0 < μ ^ 2 * pp m a 0 ^ 2 * q4 m (yy a 0) := by
      have hy : yy a 0 = 0 := by unfold yy; simp
      rw [hy, q4_zero]; unfold pp; positivity
    simp only [div_eq_mul_inv]
    exact hcont.pos_mul_atTop hpos h6

/-- `Σ Γ^ρ_{μν} K^μ K^ν = 0`: the ray is an affinely parametrised geodesic. -/
theorem VacuumData.geodesic {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℝ} {U : Set (ι → ℝ)} {H ψ : (ι → ℝ) → ℝ}
    {k : ι → (ι → ℝ) → ℝ} (D : VacuumData ε U H ψ k) {x : ι → ℝ} (hx : x ∈ U) (ρ : ι) :
    ∑ α, ∑ β, christoffel (ks ε H k) ρ α β x * (ε α * k α x) * (ε β * k β x) = 0 := by
  have hj := D.jet_ok hx
  set j := jet ε H k x with hjd
  have h1 : ∀ α, ∑ l, j.ε l * j.k l * j.TT ρ α l = j.δ * j.k ρ * j.k α := by
    intro α
    have : ∑ l, j.ε l * j.k l * j.TT ρ α l
        = (j.a α * j.k ρ + j.H * j.B α ρ - j.a ρ * j.k α - j.H * j.B ρ α + j.H * j.δ * j.k ρ * j.k α)
            * (∑ l, j.ε l * j.k l * j.k l)
          + j.k ρ * j.k α * (∑ l, j.ε l * j.k l * j.a l) + j.H * j.k ρ * (∑ l, j.ε l * j.k l * j.B α l)
          + j.H * j.k ρ * (∑ l, j.ε l * j.k l * j.B l α) + j.H * j.k α * (∑ l, j.ε l * j.k l * j.B l ρ)
          - j.H * j.k α * ∑ l, j.ε l * j.k l * j.B ρ l := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by unfold Jet.TT; ring
    rw [this, hj.kk, hj.ka, hj.Bk, hj.Bk, hj.kB, hj.kB]; ring
  have h2 : ∑ α, ∑ β, christoffel (ks ε H k) ρ α β x * (ε α * k α x) * (ε β * k β x)
      = 1 / 2 * ε ρ * ∑ α, ε α * k α x * ∑ l, j.ε l * j.k l * j.TT ρ α l := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [D.christoffel_ks hx, VacuumData.chr_eq]
    show _ = 1 / 2 * ε ρ * (ε α * k α x * (ε β * k β x * _)); ring
  have h3 : ∑ α, ε α * k α x * ∑ l, j.ε l * j.k l * j.TT ρ α l = j.δ * j.k ρ * ∑ l, j.ε l * j.k l * j.k l := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by
      rw [h1]; show ε α * k α x * (j.δ * j.k ρ * k α x) = j.δ * j.k ρ * (ε α * k α x * k α x); ring
  rw [h2, h3, hj.kk]; ring

/-- **The infalling light ray from a point with `a z = 0` ends in a curvature singularity.** In every even dimension
`d = 2m + 4`, for every mass parameter `μ ≠ 0` and spin `a`: the ray is a future-directed null geodesic with affine parameter
`s`, it stays in the spacetime for `s < r(p)`, and `R_{abcd} R^{abcd} → +∞` as `s → r(p)`. -/
theorem ends_in_singularity (hcard : Fintype.card n = 2 * (m + 1)) (hJ : IsRot J) (hμ : μ ≠ 0) {p : Ix n → ℝ}
    (hp : p ∈ dom a) (hz : a * p (Sum.inl 1) = 0) : EndsInSingularity (mp m μ a J) (dom a) p := by
  have D := mp_vacuumData (m := m) hcard hJ μ a
  refine ⟨infall a J p, fun _ α => -(sgn α * kk a J α p), rr a p, hp, by funext α; simp [infall], ?_, ?_⟩
  · intro s hs
    have hm := infall_mem hJ hp hs.2
    have hk := kk_infall hJ hp hs.2
    refine ⟨hm, infall_deriv s, ?_, by simp [sgn, kk], fun ρ => ?_⟩
    · unfold mp
      rw [quad_ks]
      have h1 : ∑ α, sgn α * (-(sgn α * kk a J α p) * -(sgn α * kk a J α p)) = 0 := by
        rw [← kk_null hJ hp]; exact Finset.sum_congr rfl fun α _ => by linear_combination (sgn α * kk a J α p ^ 2) * sgn_sq α
      have h2 : ∑ α, kk a J α (infall a J p s) * -(sgn α * kk a J α p) = 0 := by
        rw [← neg_zero, ← kk_null hJ hp, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun α _ => by rw [hk]; ring
      rw [h1, h2]; ring
    · have h := D.geodesic hm ρ
      have h2 : ∑ α, ∑ β, christoffel (mp m μ a J) ρ α β (infall a J p s) * -(sgn α * kk a J α p) * -(sgn β * kk a J β p) = 0 := by
        rw [← h]
        exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [hk, hk]; unfold mp; ring
      rw [h2, neg_zero]; exact hasDerivAt_const _ _
  · have h1 : Tendsto (fun s => rr a p - s) (𝓝[<] (rr a p)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s => rr a p - s) (𝓝 (rr a p)) (𝓝 (rr a p - rr a p)) := (continuous_const.sub continuous_id).tendsto _
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_pos.2 (mem_Iio.1 hs)
    refine ((blow_up m hμ a).comp h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s < rr a p := hs
    have hz' : a * infall a J p s (Sum.inl 1) = 0 := by
      have h2 : infall a J p s (Sum.inl 1) = (rr a p - s) * cc a p := by
        simp only [infall, sgn, kk]; rw [z_eq hp]; ring
      have h3 : a * cc a p = 0 := by unfold cc; rw [← mul_div_assoc, hz, zero_div]
      rw [h2]; linear_combination (rr a p - s) * h3
    rw [kretschmann_equator hcard hJ (infall_mem hJ hp hs') hz', rr_infall hJ hp hs']
    rfl

/-- For a black hole with horizon `r₊`, the infalling ray from `p` is in the black-hole region from `s = r(p) − r₊` on. -/
theorem infall_in_hole (hJ : IsRot J) (hμ : 0 ≤ μ) {rp : ℝ} (hrp : 0 < rp) (h0 : XX m μ a rp = 0)
    (hout : ∀ r, rp < r → 0 < XX m μ a r) {p : Ix n → ℝ} (hp : p ∈ dom a) {s : ℝ} (h1 : rr a p - rp ≤ s) (h2 : s < rr a p) :
    infall a J p s ∈ blackHoleRegion (mp m μ a J) (dom a) := by
  rw [region_eq hJ hμ hrp h0 hout]
  exact ⟨infall_mem hJ hp h2, by rw [rr_infall hJ hp h2]; linarith⟩

/-- A point of the plane `z = 0` at any radius `r > 0`. -/
theorem exists_equator [Nonempty n] {r : ℝ} (hr : 0 < r) (a : ℝ) :
    ∃ p : Ix n → ℝ, p ∈ dom a ∧ rr a p = r ∧ p (Sum.inl 1) = 0 := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have h : rr a (Sum.elim (fun _ => 0) (fun j => if j = i then √(r ^ 2 + a ^ 2) else 0) : Ix n → ℝ) = r := by
    refine rr_unique hr ?_
    have h1 : ∑ j, (if j = i then √(r ^ 2 + a ^ 2) else 0) ^ 2 = r ^ 2 + a ^ 2 := by
      simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact Real.sq_sqrt (by positivity)
    simp only [Sum.elim_inr, Sum.elim_inl, h1]; ring
  exact ⟨_, by show 0 < rr a _; rw [h]; exact hr, h, rfl⟩

/-- **Below the extremal mass the singularity is naked**: there is no black-hole region, and the infalling light rays of the
plane `z = 0` still end in a curvature singularity. -/
theorem naked (hcard : Fintype.card n = 2 * (m + 1)) (hJ : IsRot J) (hμ : 0 < μ) (ha : 0 < a) (h : μ < muExt m a) :
    blackHoleRegion (mp m μ a J) (dom a) = ∅ ∧
      ∀ p ∈ dom a, p (Sum.inl 1) = 0 → EndsInSingularity (mp m μ a J) (dom a) p :=
  ⟨region_empty hJ hμ.le fun _ hr => XX_pos_of_lt ha h hr,
    fun _ hp hz => ends_in_singularity hcard hJ hμ.ne' hp (by rw [hz, mul_zero])⟩

end RH.MPHole
