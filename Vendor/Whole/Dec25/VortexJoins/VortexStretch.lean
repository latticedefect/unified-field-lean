import Vendor.Whole.Dec25.IndexFlow.Crossing

/-!
# Vortex stretching: the number of material lines stretched beyond a threshold

`IndexFlow/Crossing.lean` proves that along a path of symmetric operators no negative square appears if the slope is positive on the
kernel, and says that its stretching form `⟪T v, T' v⟫` is like vortex stretching "in form". There `T` is symmetric. Here the operator
is a deformation gradient `F`, not symmetric, with `F' = G F` (`G` the velocity gradient along one trajectory), and the pencil is
`w² − F†F` in place of `w² − T²`. The likeness becomes an instance of the same theorem.

## Used by name

`not_hasNeg_of_crossing` (`Vendor/Whole/Dec25/IndexFlow/Crossing.lean`), the engine; `form`, `HasNeg`, `NegDefOn`, `Above`, `pencil`
(`Vendor/Whole/Dec25/IndexFlow/InertiaFlow.lean`); Mathlib's `image_le_of_deriv_right_lt_deriv_boundary'`,
`constant_of_has_deriv_right_zero`, `norm_le_gronwallBound_of_norm_deriv_right_le`. The proofs about the pencil follow those of
`gap_of_stretch_bound`. A relative, not used: `ratio_of_path` (`MagneticPath/RatioPath.lean`), for compact positive symmetric steps.

## What is here

* **`not_above_of_stretch`** (and `not_hasNeg_gramPencil_of_stretch`, the same with the adjoint written): if at every singular vector
  exactly at the threshold, `F†F v = w² v`, the stretching `⟪F v, G F v⟫` is less than `w w' ‖v‖²`, then the number of independent
  lines stretched by more than `w` does not go up. Every `k`; for `k = 0` it is empty, since `Above _ _ 0` always holds. The sign of
  `w` is not used.
* `gramPencil_eq_pencil`: for a symmetric step the pencil is the one of `gap_of_stretch_bound`.
* `line_le_of_stretch`: `k = 1`, for `w ≥ 0`: `‖F b v‖ ≤ w b ‖v‖` for every `v`.
* `one_line_le`: the same for one line, with the condition asked whenever that line is at the threshold. **This is Mathlib's fencing
  lemma for one vector**, with no index, no adjoint and no finite dimension; the `k = 1` sentence in that form is not new.
* `norm_eq_of_antisymm`: a flow with no strain stretches nothing.
* `planar_line_fixed`, `planar_line_le`: if `G` kills the direction of the line, the line does not move, whatever the strain in the
  plane, and so stays under a constant threshold. This is uniqueness for a linear equation (Grönwall), not the crossing theorem, whose
  strict condition fails when that line is a singular vector sitting at a constant threshold (`0 < 0`).
* `nonstrict_fails`: with `≤` in place of `<` the sentence is false.
* The planar trace-free strain `diag(3, −3, 0)` from `diag(2, ½, 1)` with threshold `eˢ`: one line is always over the threshold
  (`strain_one_above`), two never are (`strain_count`, `k = 2`), the condition at all threshold vectors fails
  (`strain_one_line_fails`) while the condition at singular vectors holds (`strain_singular`), and the line across the plane is fixed
  (`strain_vortex_fixed`). For THIS flow the count does follow from the one-line lemma, applied to each line of the fixed plane
  `v₀ = 0` with a count of dimensions (the independent checker compiled that proof); the example shows only that the condition at
  all threshold vectors can fail where the condition at singular vectors holds. That the count version differs in general from
  the one-line lemma needs another example (the checker's, by hand and numerically, not in Lean: `F_s = diag(2, ½) · R(−πs)`
  with `w = 1`).

## How thin it is

The content is in `not_hasNeg_of_crossing`; new are the pencil `w² − F†F`, its slope, and the reading. Continuity on the closed
interval is needed (a right derivative does not see a jump from the left). The planar case uses a bound on `G`, and without one it can fail when
`F a` is singular (by hand, not in the file: `e ⊥ f` unit vectors, `F s e = e + s² f`, `F s f = 0`, `G s e = 0`, `G s f = (2/s) f` for
`s > 0` and `G 0 = 0`: then `F' = G F`, and `e` moves).

## What it says of a fluid, and what it does not

With `ω = F ω₀` this is the stretching term `ω · (ω·∇)u` of the vorticity equation on one trajectory with no viscosity:
`ω' = G ω`, and `⟪ω, G ω⟫` is half the growth of `‖ω‖²`. For `w > 0` the condition is that the strain rate along the line is below
`w'/w`. `G` is given, not determined by `ω`; there is no pressure and no bound on the strain; `ω' = Gω` is the vorticity equation only for an incompressible flow with no baroclinic or other forcing, and the theorem itself uses neither `tr G = 0`, `det F = 1` nor dimension three (it holds for any linear flow `F' = GF`); with viscosity `ω` is no longer `F ω₀`. It
says nothing about solutions of the Navier–Stokes or Euler equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.VortexJoins

open RH.IndexFlow YangMills.InertiaFlow Module Set Filter Topology
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## The pencil `w² − F†F` -/

section Pencil

variable [CompleteSpace E]

/-- **The pencil of a deformation gradient `F` at the threshold `w`**: `w² − F†F`, with `F` not assumed symmetric. -/
def gramPencil (F : E →L[ℝ] E) (w : ℝ) : E →L[ℝ] E := (w ^ 2) • (1 : E →L[ℝ] E) - star F * F

/-- `⟪u, F†(G v)⟫ = ⟪F u, G v⟫`. -/
theorem inner_star_mul (F G : E →L[ℝ] E) (u v : E) : ⟪u, (star F * G) v⟫_ℝ = ⟪F u, G v⟫_ℝ := by
  rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]

/-- The pencil in weak form. -/
theorem inner_gramPencil (F : E →L[ℝ] E) (w : ℝ) (u v : E) :
    ⟪u, gramPencil F w v⟫_ℝ = w ^ 2 * ⟪u, v⟫_ℝ - ⟪F u, F v⟫_ℝ := by
  rw [gramPencil, sub_apply, inner_sub_right, inner_star_mul, smul_apply, one_apply_eq_self, inner_smul_right]

/-- The form of the pencil is `w²‖v‖² − ‖F v‖²`. -/
theorem form_gramPencil (F : E →L[ℝ] E) (w : ℝ) (v : E) :
    form (gramPencil F w) v = w ^ 2 * ‖v‖ ^ 2 - ‖F v‖ ^ 2 := by
  rw [form, RCLike.re_to_real, inner_gramPencil, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

theorem gramPencil_isSymmetric (F : E →L[ℝ] E) (w : ℝ) : (gramPencil F w : E →ₗ[ℝ] E).IsSymmetric := by
  intro u v
  show ⟪gramPencil F w u, v⟫_ℝ = ⟪u, gramPencil F w v⟫_ℝ
  rw [real_inner_comm, inner_gramPencil, inner_gramPencil, real_inner_comm v u, real_inner_comm (F v) (F u)]

/-- **Negative squares of the pencil are lines stretched by more than `w`**; no symmetry is asked. -/
theorem hasNeg_gramPencil_iff (F : E →L[ℝ] E) (w : ℝ) (k : ℕ) : HasNeg (gramPencil F w) k ↔ Above F w k := by
  unfold HasNeg Above NegDefOn
  simp only [form_gramPencil, sub_neg]

/-- **For a symmetric step this is the pencil of `gap_of_stretch_bound`.** -/
theorem gramPencil_eq_pencil {T : E →L[ℝ] E} (hT : (T : E →ₗ[ℝ] E).IsSymmetric) (w : ℝ) :
    gramPencil T w = pencil T w := by
  have h : star T = T := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hT
  rw [gramPencil, pencil, h]; rfl

/-- The kernel of the pencil is the singular vectors at the threshold: `F†F v = w² v`. -/
theorem gramPencil_apply_eq_zero_iff (F : E →L[ℝ] E) (w : ℝ) (v : E) :
    gramPencil F w v = 0 ↔ ContinuousLinearMap.adjoint F (F v) = w ^ 2 • v := by
  rw [gramPencil, sub_apply, smul_apply, one_apply_eq_self, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    sub_eq_zero, eq_comm]

/-- The same in weak form. -/
theorem gramPencil_apply_eq_zero_iff_inner (F : E →L[ℝ] E) (w : ℝ) (v : E) :
    gramPencil F w v = 0 ↔ ∀ u, ⟪F u, F v⟫_ℝ = w ^ 2 * ⟪u, v⟫_ℝ := by
  constructor
  · intro h u
    have := inner_gramPencil F w u v
    rw [h, inner_zero_right] at this
    linarith
  · intro h
    refine ext_inner_left ℝ fun u => ?_
    rw [inner_gramPencil, h u, inner_zero_right, sub_self]

/-- The slope of the pencil. -/
theorem hasDerivWithinAt_gramPencil {F : ℝ → E →L[ℝ] E} {w : ℝ → ℝ} {F' : E →L[ℝ] E} {w' s : ℝ}
    (hF : HasDerivWithinAt F F' (Ioi s) s) (hw : HasDerivWithinAt w w' (Ioi s) s) :
    HasDerivWithinAt (fun t => gramPencil (F t) (w t))
      ((2 * w s * w') • (1 : E →L[ℝ] E) - (star F' * F s + star (F s) * F')) (Ioi s) s := by
  have h1 : HasDerivWithinAt (fun t => w t ^ 2) (2 * w s * w') (Ioi s) s := by
    have h := hw.pow 2; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h; exact h
  exact (h1.smul_const (1 : E →L[ℝ] E)).sub (hF.star.mul hF)

/-- The form of the slope: twice the growth of the threshold less the stretching `⟪F v, F' v⟫`. -/
theorem form_gramPencil_slope (F F' : E →L[ℝ] E) (w w' : ℝ) (v : E) :
    form ((2 * w * w') • (1 : E →L[ℝ] E) - (star F' * F + star F * F')) v =
      2 * (w * w' * ‖v‖ ^ 2 - ⟪F v, F' v⟫_ℝ) := by
  rw [form, RCLike.re_to_real, sub_apply, add_apply, inner_sub_right, inner_add_right, inner_star_mul, inner_star_mul,
    smul_apply, one_apply_eq_self, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (F v) (F' v)]
  ring

end Pencil

/-! ## The count of over-stretched lines -/

section Count

variable [FiniteDimensional ℝ E] {F G : ℝ → E →L[ℝ] E} {w w' : ℝ → ℝ} {a b : ℝ}

/-- **The number of negative squares of `w² − F†F` does not go up**, if at each singular vector exactly at the threshold the
strain is below the growth of the threshold. (`CompleteSpace E` is automatic in finite dimension; it is written only because the
adjoint is.) -/
theorem not_hasNeg_gramPencil_of_stretch [CompleteSpace E] (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hdF : ∀ s ∈ Ico a b, HasDerivWithinAt F (G s * F s) (Ioi s) s)
    (hdw : ∀ s ∈ Ico a b, HasDerivWithinAt w (w' s) (Ioi s) s)
    (hstretch : ∀ s ∈ Ico a b, ∀ v, v ≠ 0 → ContinuousLinearMap.adjoint (F s) (F s v) = w s ^ 2 • v →
      ⟪F s v, G s (F s v)⟫_ℝ < w s * w' s * ‖v‖ ^ 2)
    {k : ℕ} (ha : ¬ HasNeg (gramPencil (F a) (w a)) k) : ¬ HasNeg (gramPencil (F b) (w b)) k :=
  not_hasNeg_of_crossing (A := fun s => gramPencil (F s) (w s)) hab
    (((hw.pow 2).smul continuousOn_const).sub (hF.star.mul hF)) (fun s _ => gramPencil_isSymmetric (F s) (w s))
    (fun s hs => hasDerivWithinAt_gramPencil (hdF s hs) (hdw s hs)) (fun s hs v hv0 hv => by
      rw [form_gramPencil_slope, mul_apply_eq_comp]
      have := hstretch s hs v hv0 ((gramPencil_apply_eq_zero_iff _ _ _).1 hv)
      linarith) ha

/-- **The number of independent material lines stretched by more than `w` does not go up.** `Above (F s) (w s) k` says that `k`
independent lines are, with all their combinations, stretched by more than `w s`. The strain rate is compared with the threshold only
at singular vectors sitting exactly at it. -/
theorem not_above_of_stretch (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hdF : ∀ s ∈ Ico a b, HasDerivWithinAt F (G s * F s) (Ioi s) s)
    (hdw : ∀ s ∈ Ico a b, HasDerivWithinAt w (w' s) (Ioi s) s)
    (hstretch : ∀ s ∈ Ico a b, ∀ v, v ≠ 0 → (∀ u, ⟪F s u, F s v⟫_ℝ = w s ^ 2 * ⟪u, v⟫_ℝ) →
      ⟪F s v, G s (F s v)⟫_ℝ < w s * w' s * ‖v‖ ^ 2)
    {k : ℕ} (ha : ¬ Above (F a) (w a) k) : ¬ Above (F b) (w b) k := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [← hasNeg_gramPencil_iff] at ha ⊢
  exact not_hasNeg_gramPencil_of_stretch hab hF hw hdF hdw (fun s hs v hv0 hv => hstretch s hs v hv0
    ((gramPencil_apply_eq_zero_iff_inner _ _ _).1 ((gramPencil_apply_eq_zero_iff _ _ _).2 hv))) ha

omit [FiniteDimensional ℝ E] in
/-- No line above the threshold is the bound `‖F v‖ ≤ w‖v‖` on every line. -/
theorem not_above_one_iff {F : E →L[ℝ] E} {w : ℝ} (hw : 0 ≤ w) : ¬ Above F w 1 ↔ ∀ v, ‖F v‖ ≤ w * ‖v‖ := by
  constructor
  · intro h v
    by_contra hc
    push Not at hc
    have hv0 : v ≠ 0 := by rintro rfl; simp at hc
    refine h ⟨Submodule.span ℝ {v}, by rw [finrank_span_singleton hv0], fun x hx hx0 => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have hc0 : c ≠ 0 := by rintro rfl; simp at hx0
    have h1 : (w * ‖v‖) ^ 2 < ‖F v‖ ^ 2 := pow_lt_pow_left₀ hc (by positivity) two_ne_zero
    have h2 : 0 < ‖c‖ ^ 2 := by positivity
    rw [map_smul, norm_smul, norm_smul]
    nlinarith
  · rintro h ⟨V, hV, hVa⟩
    have hne : V ≠ ⊥ := by rintro rfl; rw [finrank_bot] at hV; omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have h1 := hVa v hv hv0
    have h2 : ‖F v‖ ^ 2 ≤ (w * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h v) 2
    rw [mul_pow] at h2
    linarith

/-- **`k = 1`: no line is stretched beyond the threshold.** -/
theorem line_le_of_stretch (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hw : ContinuousOn w (Icc a b)) (hw0 : ∀ s ∈ Icc a b, 0 ≤ w s)
    (hdF : ∀ s ∈ Ico a b, HasDerivWithinAt F (G s * F s) (Ioi s) s)
    (hdw : ∀ s ∈ Ico a b, HasDerivWithinAt w (w' s) (Ioi s) s)
    (hstretch : ∀ s ∈ Ico a b, ∀ v, v ≠ 0 → (∀ u, ⟪F s u, F s v⟫_ℝ = w s ^ 2 * ⟪u, v⟫_ℝ) →
      ⟪F s v, G s (F s v)⟫_ℝ < w s * w' s * ‖v‖ ^ 2)
    (ha : ∀ v, ‖F a v‖ ≤ w a * ‖v‖) : ∀ v, ‖F b v‖ ≤ w b * ‖v‖ :=
  (not_above_one_iff (hw0 b ⟨hab, le_rfl⟩)).1 (not_above_of_stretch hab hF hw hdF hdw hstretch
    ((not_above_one_iff (hw0 a ⟨le_rfl, hab⟩)).2 ha))

end Count

/-! ## One line at a time: Mathlib's fencing lemma -/

section OneLine

variable {F G : ℝ → E →L[ℝ] E} {a b : ℝ}

/-- The squared length of a material line has right derivative twice its stretching. -/
theorem hasDerivWithinAt_line {s : ℝ} (hdF : HasDerivWithinAt F (G s * F s) (Ioi s) s) (v : E) :
    HasDerivWithinAt (fun t => ‖F t v‖ ^ 2) (2 * ⟪F s v, G s (F s v)⟫_ℝ) (Ici s) s := by
  have h := (hdF.clm_apply (hasDerivWithinAt_const s (Ioi s) v)).norm_sq
  rw [map_zero, add_zero, mul_apply_eq_comp] at h
  exact h.Ici_of_Ioi

theorem continuousOn_line (hF : ContinuousOn F (Icc a b)) (v : E) : ContinuousOn (fun t => ‖F t v‖ ^ 2) (Icc a b) :=
  (hF.clm_apply continuousOn_const).norm.pow 2

/-- **One line `v`, with the condition asked whenever that line is at the threshold.** Any dimension, no index: this is
`image_le_of_deriv_right_lt_deriv_boundary'` for `‖F s v‖²`. -/
theorem one_line_le {w w' : ℝ → ℝ} (hab : a ≤ b) (hF : ContinuousOn F (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hw0 : ∀ s ∈ Icc a b, 0 ≤ w s) (hdF : ∀ s ∈ Ico a b, HasDerivWithinAt F (G s * F s) (Ioi s) s)
    (hdw : ∀ s ∈ Ico a b, HasDerivWithinAt w (w' s) (Ioi s) s) (v : E)
    (h : ∀ s ∈ Ico a b, ‖F s v‖ = w s * ‖v‖ → ⟪F s v, G s (F s v)⟫_ℝ < w s * w' s * ‖v‖ ^ 2)
    (ha : ‖F a v‖ ≤ w a * ‖v‖) : ‖F b v‖ ≤ w b * ‖v‖ := by
  have hB : ∀ s ∈ Ico a b, HasDerivWithinAt (fun t => w t ^ 2 * ‖v‖ ^ 2) (2 * w s * w' s * ‖v‖ ^ 2) (Ici s) s := by
    intro s hs
    have h := (hdw s hs).pow 2
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
    exact (h.mul_const (‖v‖ ^ 2)).Ici_of_Ioi
  have key := image_le_of_deriv_right_lt_deriv_boundary' (continuousOn_line hF v)
    (fun s hs => hasDerivWithinAt_line (hdF s hs) v)
    (B := fun t => w t ^ 2 * ‖v‖ ^ 2) (by
      have := pow_le_pow_left₀ (norm_nonneg _) ha 2
      rwa [mul_pow] at this) ((hw.pow 2).mul continuousOn_const) hB (fun s hs he => by
      have h1 : ‖F s v‖ = w s * ‖v‖ := by
        have he' : ‖F s v‖ ^ 2 = (w s * ‖v‖) ^ 2 := by rw [mul_pow]; exact he
        exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (hw0 s (Ico_subset_Icc_self hs)) (norm_nonneg _))
          two_ne_zero).1 he'
      have := h s hs h1
      linarith) (right_mem_Icc.2 hab)
  have key' : ‖F b v‖ ^ 2 ≤ (w b * ‖v‖) ^ 2 := by rw [mul_pow]; exact key
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (hw0 b ⟨hab, le_rfl⟩) (norm_nonneg _)) two_ne_zero).1 key'

/-- **No strain, no stretching**: if `G` has zero form (antisymmetric, a rotation) every line keeps its length, in any dimension. -/
theorem norm_eq_of_antisymm (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hdF : ∀ s ∈ Ico a b, HasDerivWithinAt F (G s * F s) (Ioi s) s)
    (hG : ∀ s ∈ Ico a b, ∀ u, ⟪u, G s u⟫_ℝ = 0) (v : E) : ‖F b v‖ = ‖F a v‖ := by
  have h := constant_of_has_deriv_right_zero (continuousOn_line hF v) (fun s hs => by
    have h := hasDerivWithinAt_line (hdF s hs) v
    rwa [hG s hs, mul_zero] at h) b (right_mem_Icc.2 hab)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- **The planar case**: if the velocity gradient kills the direction in which the vortex line starts, the line does not move,
whatever `G` does to the other directions. `G` is asked to be bounded. -/
theorem planar_line_fixed (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hdF : ∀ s ∈ Ico a b, HasDerivWithinAt F (G s * F s) (Ioi s) s) {K : ℝ} (hK : ∀ s ∈ Ico a b, ‖G s‖ ≤ K) {e : E}
    (hG : ∀ s ∈ Ico a b, G s (F a e) = 0) : F b e = F a e := by
  have hd : ∀ s ∈ Ico a b, HasDerivWithinAt (fun t => F t e - F a e) (G s (F s e - F a e)) (Ici s) s := by
    intro s hs
    have h := (hdF s hs).clm_apply (hasDerivWithinAt_const s (Ioi s) e)
    rw [map_zero, add_zero, mul_apply_eq_comp] at h
    rw [map_sub, hG s hs, sub_zero]
    exact (h.sub_const (F a e)).Ici_of_Ioi
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) (ε := 0)
    ((hF.clm_apply continuousOn_const).sub continuousOn_const) hd (by simp) (fun s hs => by
      rw [add_zero]
      exact ((G s).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK s hs) (norm_nonneg _))) b (right_mem_Icc.2 hab)
  rw [gronwallBound_ε0_δ0] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **The planar case against a constant threshold**: that line never passes `w`, with no strict inequality and no condition on the
strain in the plane. -/
theorem planar_line_le (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hdF : ∀ s ∈ Ico a b, HasDerivWithinAt F (G s * F s) (Ioi s) s) {K : ℝ} (hK : ∀ s ∈ Ico a b, ‖G s‖ ≤ K) {e : E}
    (hG : ∀ s ∈ Ico a b, G s (F a e) = 0) {w : ℝ} (ha : ‖F a e‖ ≤ w * ‖e‖) : ‖F b e‖ ≤ w * ‖e‖ := by
  rwa [planar_line_fixed hab hF hdF hK hG]

end OneLine

/-! ## Strictness is needed -/

/-- **With `≤` in place of `<` the sentence is false**, already on the line `ℝ`: `F s = 1 + s²` with constant threshold `1` touches it
only at `s = 0`, where the stretching is `0 ≤ 0`, and passes it at once. -/
theorem nonstrict_fails : ∃ F G : ℝ → ℝ →L[ℝ] ℝ, ContinuousOn F (Icc 0 1) ∧
    (∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt F (G s * F s) (Ioi s) s) ∧
    (∀ s ∈ Ico (0 : ℝ) 1, ∀ v, ‖F s v‖ = 1 * ‖v‖ → ⟪F s v, G s (F s v)⟫_ℝ ≤ 1 * 0 * ‖v‖ ^ 2) ∧
    (∀ v, ‖F 0 v‖ ≤ 1 * ‖v‖) ∧ ¬ ∀ v, ‖F 1 v‖ ≤ 1 * ‖v‖ := by
  refine ⟨fun s => (1 + s ^ 2) • 1, fun s => (2 * s / (1 + s ^ 2)) • 1, ?_, ?_, ?_, ?_, ?_⟩
  · exact Continuous.continuousOn (by fun_prop)
  · intro s _
    have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * s) s := by
      simpa using ((hasDerivAt_id s).pow 2).const_add 1
    have h2 := (h1.smul_const (1 : ℝ →L[ℝ] ℝ)).hasDerivWithinAt (s := Ioi s)
    have h3 : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    have h4 : ((2 * s / (1 + s ^ 2)) • (1 : ℝ →L[ℝ] ℝ)) * ((1 + s ^ 2) • (1 : ℝ →L[ℝ] ℝ)) = (2 * s) • 1 := by
      rw [smul_mul_smul_comm, one_mul, div_mul_cancel₀ _ h3]
    exact h2.congr_deriv h4.symm
  · intro s _ v hv
    by_cases hv0 : v = 0
    · simp [hv0]
    have h1 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv0
    have h2 : (1 + s ^ 2) * ‖v‖ = 1 * ‖v‖ := by
      have h5 : (0 : ℝ) ≤ 1 + s ^ 2 := by positivity
      rw [← hv]
      show _ = ‖(1 + s ^ 2) • v‖
      rw [norm_smul, Real.norm_of_nonneg h5]
    have h3 := mul_right_cancel₀ h1 h2
    have h4 : s = 0 := by nlinarith
    simp [h4]
  · intro v; simp
  · intro h
    have := h 1
    norm_num at this

/-! ## An incompressible planar strain: one line over the threshold, and never two -/

section Example

/-- The operator of space with diagonal `x, y, z`. -/
def diag3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  x • (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (EuclideanSpace.single 0 1) +
  y • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (EuclideanSpace.single 1 1) +
  z • (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight (EuclideanSpace.single 2 1)

@[simp] theorem diag3_apply_zero (x y z : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : diag3 x y z v 0 = x * v 0 := by
  simp [diag3]
@[simp] theorem diag3_apply_one (x y z : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : diag3 x y z v 1 = y * v 1 := by
  simp [diag3]
@[simp] theorem diag3_apply_two (x y z : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : diag3 x y z v 2 = z * v 2 := by
  simp [diag3]

theorem diag3_mul (x y z x' y' z' : ℝ) : diag3 x y z * diag3 x' y' z' = diag3 (x * x') (y * y') (z * z') := by
  ext v i
  rw [mul_apply_eq_comp]
  fin_cases i <;> simp [mul_assoc]

/-- The strain `diag(3, −3, 0)`: trace zero, in the plane, killing the third direction. -/
def strainG : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := diag3 3 (-3) 0

/-- Its deformation gradient from `diag(2, ½, 1)`: determinant one at every time. -/
def strainF (s : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  diag3 (2 * Real.exp (3 * s)) (Real.exp (-3 * s) / 2) 1

theorem hasDerivAt_strainF (s : ℝ) : HasDerivAt strainF (strainG * strainF s) s := by
  have h0 : HasDerivAt (fun t : ℝ => 2 * Real.exp (3 * t)) (3 * (2 * Real.exp (3 * s))) s := by
    have h := ((hasDerivAt_id s).const_mul 3).exp.const_mul 2
    simp only [id_eq, mul_one] at h
    exact h.congr_deriv (by ring)
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (-3 * t) / 2) (-3 * (Real.exp (-3 * s) / 2)) s := by
    have h := ((hasDerivAt_id s).const_mul (-3)).exp.div_const 2
    simp only [id_eq, mul_one] at h
    exact h.congr_deriv (by ring)
  rw [strainG, strainF, diag3_mul]
  have h2 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (0 * 1) s := by simpa using hasDerivAt_const s (1 : ℝ)
  exact ((h0.smul_const _).add (h1.smul_const _)).add 
    (h2.smul_const ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))))

/-- At a singular vector exactly at the threshold `eˢ` the strain is below the growth of the threshold: such a vector exists only at
`s = 0`, along the third axis, which is not strained. -/
theorem strain_singular {s : ℝ} (hs : 0 ≤ s) (v : EuclideanSpace ℝ (Fin 3)) (hv0 : v ≠ 0)
    (hv : ∀ u, ⟪strainF s u, strainF s v⟫_ℝ = Real.exp s ^ 2 * ⟪u, v⟫_ℝ) :
    ⟪strainF s v, strainG (strainF s v)⟫_ℝ < Real.exp s * Real.exp s * ‖v‖ ^ 2 := by
  have e0 := hv (EuclideanSpace.single 0 1)
  have e1 := hv (EuclideanSpace.single 1 1)
  simp only [strainF, PiLp.inner_apply, Fin.sum_univ_three, diag3_apply_zero, diag3_apply_one, diag3_apply_two] at e0 e1
  simp at e0 e1
  have hX : 1 ≤ Real.exp s := Real.one_le_exp hs
  have h3 : Real.exp s ≤ Real.exp (3 * s) := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (-(3 * s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 := Real.exp_pos (-(3 * s))
  have z0 : v 0 = 0 := by
    have : (4 * Real.exp (3 * s) ^ 2 - Real.exp s ^ 2) * v 0 = 0 := by linear_combination e0
    exact (mul_eq_zero.1 this).resolve_left (by nlinarith)
  have z1 : v 1 = 0 := by
    have : (Real.exp (-(3 * s)) ^ 2 / 4 - Real.exp s ^ 2) * v 1 = 0 := by linear_combination e1
    exact (mul_eq_zero.1 this).resolve_left (by nlinarith)
  have h6 : ⟪strainF s v, strainG (strainF s v)⟫_ℝ = 0 := by
    simp [strainF, strainG, PiLp.inner_apply, Fin.sum_univ_three, z0, z1]
  rw [h6]
  have : 0 < ‖v‖ := norm_pos_iff.2 hv0
  positivity

/-- At the start at most one independent line is over the threshold `1`. -/
theorem strain_start : ¬ Above (strainF 0) (Real.exp 0) 2 := by
  rintro ⟨V, hV, hVa⟩
  let f : V →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.domRestrict V
  have hf : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by rw [finrank_self]; omega)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
  have h0 : (v : EuclideanSpace ℝ (Fin 3)) 0 = 0 := LinearMap.mem_ker.1 hv
  have h := hVa v v.2 (fun h => hv0 (Subtype.ext h))
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h
  simp [strainF, Fin.sum_univ_three, h0] at h
  nlinarith [sq_nonneg ((v : EuclideanSpace ℝ (Fin 3)) 1)]

/-- **Never two lines over the threshold**, by `not_above_of_stretch` with `k = 2`. -/
theorem strain_count {b : ℝ} (hb : 0 ≤ b) : ¬ Above (strainF b) (Real.exp b) 2 :=
  not_above_of_stretch (F := strainF) (G := fun _ => strainG) (w := Real.exp) (w' := Real.exp) hb
    (fun s _ => (hasDerivAt_strainF s).continuousAt.continuousWithinAt) Real.continuous_exp.continuousOn
    (fun s _ => (hasDerivAt_strainF s).hasDerivWithinAt) (fun s _ => (Real.hasDerivAt_exp s).hasDerivWithinAt)
    (fun _ hs v hv0 hv => strain_singular hs.1 v hv0 hv) strain_start

/-- **One line is over it all the time**, so the `k = 1` sentence does not apply to this flow. -/
theorem strain_one_above {s : ℝ} (hs : 0 ≤ s) : Above (strainF s) (Real.exp s) 1 := by
  by_contra h
  have h1 := (not_above_one_iff (Real.exp_pos s).le).1 h (EuclideanSpace.single 0 1)
  have h2 : strainF s (EuclideanSpace.single 0 1) = (2 * Real.exp (3 * s)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [strainF]
  rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
  simp at h1
  have h3 : Real.exp s ≤ Real.exp (3 * s) := Real.exp_le_exp.2 (by linarith)
  linarith [Real.exp_pos s]

/-- **The condition at every threshold vector fails for this flow**, at the time `eˢ = √2` and the line `(1, 0, √30)`: only the
condition at singular vectors holds. (The count for this flow can still be reached line by line on the fixed plane; see the
header.) -/
theorem strain_one_line_fails : ∃ s ∈ Ico (0 : ℝ) 1, ∃ v, ‖strainF s v‖ = Real.exp s * ‖v‖ ∧
    ¬ ⟪strainF s v, strainG (strainF s v)⟫_ℝ < Real.exp s * Real.exp s * ‖v‖ ^ 2 := by
  have hX : Real.exp (Real.log 2 / 2) ^ 2 = 2 := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Real.exp_log two_pos]
  have hY : Real.exp (3 * (Real.log 2 / 2)) ^ 2 = 8 := by
    have : Real.exp (3 * (Real.log 2 / 2)) = Real.exp (Real.log 2 / 2) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this, ← pow_mul, mul_comm 3 2, pow_mul, hX]; norm_num
  have h30 : Real.sqrt 30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  have hl := Real.log_two_lt_d9
  have hl' := Real.log_two_gt_d9
  refine ⟨Real.log 2 / 2, ⟨by linarith, by linarith⟩, !₂[1, 0, Real.sqrt 30], ?_, ?_⟩
  · have h1 : ‖strainF (Real.log 2 / 2) !₂[1, 0, Real.sqrt 30]‖ ^ 2 =
        (Real.exp (Real.log 2 / 2) * ‖(!₂[1, 0, Real.sqrt 30] : EuclideanSpace ℝ (Fin 3))‖) ^ 2 := by
      rw [mul_pow, hX, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_three, strainF, diag3_apply_zero, diag3_apply_one, diag3_apply_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [one_mul, h30]
      linear_combination 4 * hY
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  · rw [not_lt, EuclideanSpace.real_norm_sq_eq, ← pow_two, hX]
    simp only [PiLp.inner_apply, Fin.sum_univ_three, strainF, strainG, diag3_apply_zero, diag3_apply_one, diag3_apply_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
    rw [h30]
    nlinarith [hY]

/-- **The vortex line across the plane is not stretched**, by `planar_line_fixed`, while the plane is. -/
theorem strain_vortex_fixed {b : ℝ} (hb : 0 ≤ b) : strainF b (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
  have h0 : strainF 0 (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
    ext i; fin_cases i <;> simp [strainF]
  have h := planar_line_fixed (F := strainF) (G := fun _ => strainG) hb
    (fun s _ => (hasDerivAt_strainF s).continuousAt.continuousWithinAt) (fun s _ => (hasDerivAt_strainF s).hasDerivWithinAt)
    (K := ‖strainG‖) (fun _ _ => le_rfl) (e := EuclideanSpace.single 2 1) (fun _ _ => by
      rw [h0]; ext i; fin_cases i <;> simp [strainG])
  rw [h, h0]

end Example

end RH.VortexJoins

#print axioms RH.VortexJoins.gramPencil_eq_pencil
#print axioms RH.VortexJoins.not_hasNeg_gramPencil_of_stretch
#print axioms RH.VortexJoins.not_above_of_stretch
#print axioms RH.VortexJoins.not_above_one_iff
#print axioms RH.VortexJoins.line_le_of_stretch
#print axioms RH.VortexJoins.one_line_le
#print axioms RH.VortexJoins.norm_eq_of_antisymm
#print axioms RH.VortexJoins.planar_line_fixed
#print axioms RH.VortexJoins.planar_line_le
#print axioms RH.VortexJoins.nonstrict_fails
#print axioms RH.VortexJoins.strain_singular
#print axioms RH.VortexJoins.strain_count
#print axioms RH.VortexJoins.strain_one_above
#print axioms RH.VortexJoins.strain_one_line_fails
#print axioms RH.VortexJoins.strain_vortex_fixed
