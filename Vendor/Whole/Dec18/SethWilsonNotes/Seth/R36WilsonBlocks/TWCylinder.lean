import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.TWStrip
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.TWScalar
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.StrongCoupling.SU2QuaternionLinear

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Real StatementsV3
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]

def cylinder (U : LatticeConfig 2 L) (z : LatticeSite L) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, ∑ s ∈ Finset.range L,
    (1 - (Matrix.trace (plaquetteHolonomy U (pt z t s) 0 1 : Matrix (Fin 2) (Fin 2) ℂ)).re / 2)

/-- On an actual periodic Wilson cylinder the optimal angular cost for a
central twist forces the phase of every intermediate winding loop. -/
theorem cylinder_rigidity (U : LatticeConfig 2 L) (z : LatticeSite L) (N : ℕ)
    (hn : 8 ≤ N*L) (hl : phase (loop U z 0) = 0) (hr : phase (loop U z N) = π) :
    let b := ((N*L:ℕ):ℝ) * (1 - cos (π / ((N*L:ℕ):ℝ)))
    b ≤ cylinder U z N ∧ (cylinder U z N ≤ b →
      (∀ t : ℕ, t ≤ N → phase (loop U z t) = (t:ℝ) * (π / N)) ∧
      ∀ i, i < N → phase (stripHol U z i L) ≤ π / N) := by
  intro b
  let P := (Finset.range N) ×ˢ (Finset.range L)
  let θ := fun p : ℕ × ℕ => phase (plaquetteHolonomy U (pt z p.1 p.2) 0 1)
  have hp : P.card = N*L := by simp [P]
  have rang (p) (_ : p ∈ P) : θ p ∈ Set.Icc 0 π :=
    ⟨arccos_nonneg _, arccos_le_pi _⟩
  let g := fun t => phase (loop U z t)
  have tot : π ≤ ∑ p ∈ P, θ p := by
    unfold P
    rw [Finset.sum_product]
    have h := Finset.sum_le_sum (s := Finset.range N)
      (f := fun t => g (t+1) - g t)
      (g := fun t => ∑ s ∈ Finset.range L, θ (t,s))
      (fun t _ => sub_le_iff_le_add'.mpr (strip U z t))
    rw [Finset.sum_range_sub] at h
    change phase (loop U z N) - phase (loop U z 0) ≤ _ at h
    rwa [hl, hr, sub_zero] at h
  have e : (∑ p ∈ P, (1-cos (θ p))) = cylinder U z N := by
    unfold P
    rw [Finset.sum_product]
    simp only [θ, cos_phase, cylinder]
  have hc := angular_cost P θ (by rw [hp]; exact hn) rang tot
  rw [hp, e] at hc
  refine ⟨hc.1, fun he => ?_⟩
  have np : (0:ℝ) < N := by
    have : 0 < N := Nat.pos_of_mul_pos_right (by omega : 0 < N*L)
    exact_mod_cast this
  have lp : (0:ℝ) < L := by exact_mod_cast (NeZero.pos L)
  have hstep (i : ℕ) (hi : i < N) :
      (∑ s ∈ Finset.range L, phase (plaquetteHolonomy U (pt z i s) 0 1)) = π / N := by
    change (∑ s ∈ Finset.range L, θ (i,s)) = _
    rw [Finset.sum_congr rfl (fun s hs =>
      hc.2 he (i,s) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, hs⟩)),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
    field_simp
  have diff (i : ℕ) (hi : i < N) : g (i+1) ≤ g i + π / N := by
    exact (strip U z i).trans_eq (congrArg (g i + ·) (hstep i hi))
  refine ⟨?_, fun i hi => (stripHol_le U z i L).trans_eq (hstep i hi)⟩
  let d := fun t : ℕ => g t - (t:ℝ) * (π/N)
  have mono (i j : ℕ) (h : i ≤ j) (hj : j ≤ N) : d j ≤ d i := by
    induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      apply le_trans _ (ih (by omega))
      unfold d
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [diff j (by omega)]
  have dz : d 0 = 0 := by simp [d, g, hl]
  have dn : d N = 0 := by
    unfold d g
    rw [hr, mul_div_cancel₀ _ np.ne', sub_self]
  intro t ht
  exact sub_eq_zero.mp (le_antisymm ((mono 0 t (Nat.zero_le _) ht).trans_eq dz)
    (dn.symm.trans_le (mono t N ht le_rfl)))

open YMCentre.Compactified YMCentre.StrongCoupling

local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

private theorem trace_flip (b : SUN 2) :
    (b : Mat₂) + ((b⁻¹ : SUN 2) : Mat₂) =
      (((Matrix.trace (b : Mat₂)).re : ℂ) • (1 : Mat₂)) := by
  change (b : Mat₂) + star (b : Mat₂) = _
  rw [coe_sun2_eq_quatMat b]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, Matrix.star_apply, Matrix.trace_fin_two, Complex.ext_iff]

theorem trace_split (a b : SUN 2) :
    halfReTr (a*b) + halfReTr (a*b⁻¹) = 2 * halfReTr a * halfReTr b := by
  unfold halfReTr
  rw [coe_mul_SUN, coe_mul_SUN, ← add_div, ← Complex.add_re, ← Matrix.trace_add,
    ← mul_add, trace_flip, Matrix.mul_smul, mul_one, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- A traceless parallel marker converts a relative winding into a signed
product of two ordinary mixed Wilson traces. -/
theorem marker_product (a b y : SUN 2) (hy : halfReTr y = 0) (hb : Commute y b) :
    halfReTr (a*y) * halfReTr (b*y) = halfReTr (a*b⁻¹) - halfReTr a * halfReTr b := by
  have h := trace_split (a*y) (b*y)
  rw [show a*y*(b*y) = a*b*y*y by rw [← mul_assoc, mul_assoc a, hb.eq, ← mul_assoc],
    show a*y*(b*y)⁻¹ = a*b⁻¹ by group] at h
  have ht := trace_split (a*b*y) y
  rw [mul_inv_cancel_right, hy, mul_zero] at ht
  linarith only [ht, h, trace_split a b]

theorem marker_sq (a y : SUN 2) (hy : halfReTr y = 0) (ha : Commute y a) :
    halfReTr (a*y)^2 = 1 - halfReTr a ^ 2 := by
  rw [sq, marker_product a a y hy ha, mul_inv_cancel, sq]
  have h : halfReTr 1 = 1 := by rw [← show Real.cos (phase 1) = halfReTr 1 from cos_phase 1,
    phase_one, Real.cos_zero]
  rw [h]

theorem same_sign (a b y : SUN 2) (hy : halfReTr y = 0)
    (ha : Commute y a) (hb : Commute y b)
    (hl : halfReTr a = 1/2) (hr : halfReTr b = -(1/2))
    (hd : phase (b*a⁻¹) ≤ π/3) :
    halfReTr (a*y) = halfReTr (b*y) ∧ halfReTr (a*y)^2 = 3/4 := by
  have he : 1/2 ≤ halfReTr (b*a⁻¹) := by
    change 1/2 ≤ (Matrix.trace (↑(b*a⁻¹) : Mat₂)).re / 2
    rw [← cos_phase, ← Real.cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg _) (by linarith [pi_pos]) hd
  have hp := marker_product b a y hy ha
  rw [hl, hr] at hp
  have h₁ := marker_sq a y hy ha
  have h₂ := marker_sq b y hy hb
  rw [hl] at h₁
  rw [hr] at h₂
  constructor
  · apply sub_eq_zero.mp
    apply sq_eq_zero_iff.mp
    nlinarith only [h₁,h₂,hp,he,sq_nonneg (halfReTr (a*y) - halfReTr (b*y))]
  · norm_num at h₁ ⊢
    exact h₁

/-- Signed trace of a pair of based windings. It is odd under marker
inversion on all configurations, including those away from minima. -/
def mixed (x y : SUN 2) : ℝ := halfReTr (x*y) - halfReTr x * halfReTr y

theorem mixed_inv (x y : SUN 2) : mixed x y⁻¹ = - mixed x y := by
  have hy : halfReTr y⁻¹ = halfReTr y := by
    change (Matrix.trace (↑y⁻¹ : Mat₂)).re / 2 = (Matrix.trace (↑y : Mat₂)).re / 2
    rw [← cos_phase, ← cos_phase, phase_inv]
  unfold mixed
  rw [hy]
  linarith only [trace_split x y]

theorem mixed_conj (u x y : SUN 2) :
    mixed (u*x*u⁻¹) (u*y*u⁻¹) = mixed x y := by
  have hc (v : SUN 2) : halfReTr (u*v*u⁻¹) = halfReTr v := by
    unfold halfReTr
    rw [trace_conj_SUN]
  unfold mixed
  rw [hc, hc, show u*x*u⁻¹*(u*y*u⁻¹) = u*(x*y)*u⁻¹ by group, hc]

def vertical (U : LatticeConfig 2 L) (z : LatticeSite L) : ℕ → SUN 2
  | 0 => 1
  | t+1 => vertical U z t * U (pt z t 0) 0

def carried (U : LatticeConfig 2 L) (z : LatticeSite L) (t : ℕ) : SUN 2 :=
  vertical U z t * loop U z t * (vertical U z t)⁻¹

omit [NeZero L] in
theorem carried_dist (U : LatticeConfig 2 L) (z : LatticeSite L) (t : ℕ) :
    phase (carried U z (t+1) * (carried U z t)⁻¹) = phase (stripHol U z t L) := by
  rw [← phase_conj (vertical U z t) (stripHol U z t L)]
  congr 1
  unfold carried loop stripHol
  rw [pt_wrap, vertical]
  group

omit [NeZero L] in
theorem carried_bound (U : LatticeConfig 2 L) (z : LatticeSite L) (N : ℕ)
    (hu : ∀ i, i < N → phase (stripHol U z i L) ≤ π / N)
    (t m : ℕ) (hl : t+m ≤ N) :
    phase (carried U z (t+m) * (carried U z t)⁻¹) ≤ (m:ℝ) * (π/N) := by
  induction m with
  | zero => simp [phase_one]
  | succ m ih =>
    let x := carried U z t
    let y := carried U z (t+m)
    let w := carried U z (t+m+1)
    have h := phase_mul (w*y⁻¹) (y*x⁻¹)
    rw [show w*y⁻¹*(y*x⁻¹) = w*x⁻¹ by group] at h
    have hs : phase (w*y⁻¹) ≤ π/N := (carried_dist U z (t+m)).trans_le (hu _ hl)
    rw [Nat.cast_succ, add_mul, one_mul, add_comm ((m:ℝ) * _)]
    exact h.trans (add_le_add hs (ih (by omega)))

/-- Equality on a three-stride cylinder and a parallel traceless marker
commuting at both rims force the two signed readings to agree exactly. -/
theorem locked (U : LatticeConfig 2 L) (z : LatticeSite L) {h : ℕ}
    (hn : 8 ≤ 3*h*L) (hl : phase (loop U z 0) = 0) (hr : phase (loop U z (3*h)) = π)
    (he : cylinder U z (3*h) ≤ ((3*h*L:ℕ):ℝ) * (1-cos (π / ((3*h*L:ℕ):ℝ))))
    (y : SUN 2) (hy : halfReTr y = 0)
    (h₁ : Commute y (carried U z h)) (h₂ : Commute y (carried U z (2*h))) :
    mixed (carried U z h) y = mixed (carried U z (2*h)) y ∧
    mixed (carried U z h) y ^ 2 = 3/4 := by
  obtain ⟨hw,hs⟩ := (cylinder_rigidity U z (3*h) hn hl hr).2 he
  have hn' : (h : ℝ) ≠ 0 := by
    have : 0 < h := by by_contra! h0; rw [show h = 0 by omega] at hn; simp at hn
    exact_mod_cast this.ne'
  have hm : (h:ℝ) * (π/((3*h:ℕ):ℝ)) = π/3 := by
    push_cast
    field_simp
  have htr (t) (ht : t ≤ 3*h) : halfReTr (carried U z t) = cos ((t:ℝ)*(π/((3*h:ℕ):ℝ))) := by
    rw [← hw t ht, cos_phase]
    unfold carried halfReTr
    rw [trace_conj_SUN]
  simp only [mixed, hy, mul_zero, sub_zero]
  refine same_sign _ _ y hy h₁ h₂ ?_ ?_ ?_
  · rw [htr h (by omega), hm, Real.cos_pi_div_three]
  · rw [htr (2*h) (by omega), Nat.cast_mul 2 h, mul_assoc, hm]
    rw [show ((2 : ℕ) : ℝ) * (π/3) = π-π/3 by push_cast; ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  · have hd := carried_bound U z (3*h) hs h h (by omega)
    rwa [← two_mul, hm] at hd

def tp (v : LatticeSite L) (s : ℕ) : LatticeSite L :=
  v + Pi.single (2 : Fin 4) (s : ZMod L)

def tran (U : LatticeConfig 2 L) (v : LatticeSite L) : ℕ → SUN 2
  | 0 => 1
  | s+1 => tran U v s * U (tp v s) 2

def marker (U : LatticeConfig 2 L) (v : LatticeSite L) : SUN 2 := tran U v L

omit [NeZero L] in
private theorem flat_marker_step (U : LatticeConfig 2 L) (v : LatticeSite L) (d : Fin 4)
    (hf : ∀ s, s < L → plaquetteHolonomy U (tp v s) d 2 = 1) :
    U v d * marker U (latticeShift v d) = marker U v * U v d := by
  have across (s : ℕ) : latticeShift (tp v s) d = tp (latticeShift v d) s :=
    add_right_comm _ _ _
  have along (s : ℕ) : latticeShift (tp v s) 2 = tp v (s+1) := by
    funext j
    by_cases hj : j = 2
    · subst j
      simp only [tp, latticeShift, Pi.add_apply, Pi.single_eq_same, Nat.cast_succ]
      exact add_assoc _ _ _
    · simp only [tp, latticeShift, Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
  have sqr (s : ℕ) (hs : s < L) :
      U (tp v s) d * U (tp (latticeShift v d) s) 2 =
        U (tp v s) 2 * U (tp v (s+1)) d := by
    have he := hf s hs
    rw [plaquetteHolonomy, across, along, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at he
    exact he
  have line (s : ℕ) (hs : s ≤ L) :
      U v d * tran U (latticeShift v d) s = tran U v s * U (tp v s) d := by
    induction s with
    | zero => simp [tran, tp]
    | succ s ih =>
      rw [tran, tran, ← mul_assoc, ih (by omega), mul_assoc, sqr s hs, ← mul_assoc]
  have hw : tp v L = v := by simp [tp]
  have he := line L le_rfl
  rw [hw] at he
  exact he

omit [NeZero L] in
theorem flat_marker (U : LatticeConfig 2 L) (z : LatticeSite L) (t : ℕ)
    (ht : ∀ i, i < t → ∀ s, s < L → plaquetteHolonomy U (tp (pt z i 0) s) 0 2 = 1)
    (hx : ∀ i, i < L → ∀ s, s < L → plaquetteHolonomy U (tp (pt z t i) s) 1 2 = 1) :
    vertical U z t * marker U (pt z t 0) * (vertical U z t)⁻¹ = marker U (pt z 0 0) ∧
      Commute (marker U (pt z 0 0)) (carried U z t) := by
  have time (i : ℕ) (hi : i ≤ t) :
      vertical U z i * marker U (pt z i 0) = marker U (pt z 0 0) * vertical U z i := by
    induction i with
    | zero => simp [vertical]
    | succ i ih =>
      have he := flat_marker_step U (pt z i 0) 0 (ht i hi)
      rw [pt_time] at he
      rw [vertical, mul_assoc, he, ← mul_assoc, ih (by omega), mul_assoc]
  have space (i : ℕ) (hi : i ≤ L) :
      horizontal U z t i * marker U (pt z t i) =
        marker U (pt z t 0) * horizontal U z t i := by
    induction i with
    | zero => simp [horizontal]
    | succ i ih =>
      have he := flat_marker_step U (pt z t i) 1 (hx i hi)
      rw [pt_space] at he
      rw [horizontal, mul_assoc, he, ← mul_assoc, ih (by omega), mul_assoc]
  have hv := mul_inv_eq_iff_eq_mul.mpr (time t le_rfl)
  refine ⟨hv, ?_⟩
  have hs := space L le_rfl
  rw [pt_wrap] at hs
  have hc : Commute (marker U (pt z t 0)) (loop U z t) := hs.symm
  rw [← hv]
  exact hc.map (MulAut.conj (vertical U z t))


def reading (z : LatticeSite L) (t : ℕ) : C(LatticeConfig 2 L, ℝ) :=
  ⟨fun U => mixed (loop U z t) (marker U (pt z t 0)), by
    have hx (i : ℕ) : Continuous (fun U : LatticeConfig 2 L => horizontal U z t i) := by
      induction i with
      | zero => exact continuous_const
      | succ i ih => exact ih.mul ((continuous_apply _).comp (continuous_apply _))
    have hy (i : ℕ) : Continuous (fun U : LatticeConfig 2 L => tran U (pt z t 0) i) := by
      induction i with
      | zero => exact continuous_const
      | succ i ih => exact ih.mul ((continuous_apply _).comp (continuous_apply _))
    have ht := YMCentre.Toy2D.continuous_halfReTr
    exact (ht.comp ((hx L).mul (hy L))).sub ((ht.comp (hx L)).mul (ht.comp (hy L)))⟩

/-- Geometric conditions on a single configuration at fixed volume. -/
def Saturated (U : LatticeConfig 2 L) (z : LatticeSite L) (h : ℕ) : Prop :=
  phase (loop U z 0) = 0 ∧ phase (loop U z (3*h)) = π ∧
  cylinder U z (3*h) ≤ ((3*h*L:ℕ):ℝ) * (1-cos (π / ((3*h*L:ℕ):ℝ))) ∧
  halfReTr (marker U (pt z 0 0)) = 0 ∧
  (∀ i, i < 2*h → ∀ s, s < L → plaquetteHolonomy U (tp (pt z i 0) s) 0 2 = 1) ∧
  (∀ t, t = h ∨ t = 2*h → ∀ i, i < L → ∀ s, s < L →
    plaquetteHolonomy U (tp (pt z t i) s) 1 2 = 1)

theorem reading_locked (U : LatticeConfig 2 L) (z : LatticeSite L) {h : ℕ}
    (hn : 8 ≤ 3*h*L) (hs : Saturated U z h) :
    reading z h U = reading z (2*h) U ∧ (reading z h U)^2 = 3/4 := by
  obtain ⟨hl,hr,he,hy,ht,hx⟩ := hs
  obtain ⟨hv₁,h₁⟩ := flat_marker U z h (fun i hi => ht i (by omega)) (hx h (.inl rfl))
  obtain ⟨hv₂,h₂⟩ := flat_marker U z (2*h) ht (hx (2*h) (.inr rfl))
  have hw (t : ℕ) (hv : vertical U z t * marker U (pt z t 0) * (vertical U z t)⁻¹ =
      marker U (pt z 0 0)) :
      reading z t U = mixed (carried U z t) (marker U (pt z 0 0)) := by
    rw [← hv, carried, mixed_conj]
    rfl
  rw [hw h hv₁, hw (2*h) hv₂]
  exact locked U z hn hl hr he _ hy h₁ h₂

end R35.Twist
