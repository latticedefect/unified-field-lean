import Vendor.Whole.Jan01.SphereField.Meridian

/-!
# The Hilbert space of half the sphere, and the observer's clock on it

**In plain words.** The free field on the sphere is reflection positive (`RH.CascadeBoxes.sphere_positive`). So the tests on one side of the mirror have a product, the correlation of the image of one with the other, and that product is never negative on a test with itself. Divide by what has length zero, fill the gaps, and
there is a Hilbert space: the one-particle states of a quantum field in time.

* `Half`, `HalfSpace`, **`Hilbert`**: the tests that do not see the images, with this product, and the completion, for any space with a mirror. `vec_inner`, `vec_dense`.
* **`clock_symm`**: a turn in the plane that crosses the mirror moves across the product: `⟪R f, g⟫ = ⟪f, R g⟫`. So it is `e^{−αL}` with a symmetric `L`, and not a symmetry that keeps lengths: the turn is the clock in imaginary time.
* `seen α`: the correlation of the observer's test `now` with itself turned by `α`. `at s`: this test at the moment `s` of the half circle. **`moments_inner`**: `⟪at s, at t⟫ = seen (s + t)`.

**What it is not.** The turn takes some tests out of the half, so it acts on a part of the space only, and no group of unitary operators on `Hilbert` is made here. The clock in real time is in `Observer.lean`, on the list of energies.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SphereField

open Set Filter MeasureTheory RH.CascadeBoxes

open scoped Topology InnerProductSpace ContDiff

/-! ## 1. Any space with a mirror -/

section mirror
variable {V : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] {θ : V →ₗᵢ[ℝ] V} {N : Set V}

/-- **The tests on one side**: those that do not see the images. -/
def Half (θ : V →ₗᵢ[ℝ] V) (N : Set V) : Submodule ℝ (V →L[ℝ] ℝ) where
  carrier := {f | ∀ n ∈ N, f (θ n) = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {f g} hf hg n hn => by rw [add_apply, hf n hn, hg n hn, add_zero]
  smul_mem' := fun c f hf n hn => by rw [smul_apply, hf n hn, smul_zero]

/-- The same, with the product of the mirror. -/
def HalfSpace (_h : Mirror θ N) : Type _ := Half θ N

/-- The image of a test. -/
def dual (θ : V →ₗᵢ[ℝ] V) (f : V →L[ℝ] ℝ) : V →L[ℝ] ℝ := f.comp θ.toContinuousLinearMap

theorem dual_norm (h : Mirror θ N) (f : V →L[ℝ] ℝ) : ‖dual θ f‖ = ‖f‖ := by
  have b : ∀ f : V →L[ℝ] ℝ, ‖dual θ f‖ ≤ ‖f‖ := fun f => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun u => by
    rw [← θ.norm_map u]; exact f.le_opNorm _
  refine le_antisymm (b f) ?_
  have e : f = dual θ (dual θ f) := by ext u; show f u = f (θ (θ u)); rw [h.twice]
  conv_lhs => rw [e]
  exact b _

theorem cov_dual (h : Mirror θ N) (f g : V →L[ℝ] ℝ) : cov (dual θ f) g = cov (dual θ g) f := by
  have k : ∀ f g, cov (dual θ f) (dual θ g) = cov f g := fun f g => by
    rw [cov, cov, show dual θ f + dual θ g = dual θ (f + g) from rfl, show dual θ f - dual θ g = dual θ (f - g) from rfl, dual_norm h, dual_norm h]
  have e : dual θ (dual θ g) = g := by ext u; show g (θ (θ u)) = g u; rw [h.twice]
  rw [← k (dual θ g) f, e, cov_comm]

variable (h : Mirror θ N)

instance : AddCommGroup (HalfSpace h) := by unfold HalfSpace; infer_instance
instance : Module ℝ (HalfSpace h) := by unfold HalfSpace; infer_instance

/-- **The product of the mirror.** -/
@[reducible] def halfCore : PreInnerProductSpace.Core ℝ (HalfSpace h) where
  inner f g := cov (dual θ f.1) g.1
  conj_inner_symm _ _ := cov_dual h _ _
  re_inner_nonneg f := mirror_positive h f.2
  add_left f g k := cov_add (dual θ f.1) (dual θ g.1) k.1
  smul_left f g c := cov_smul c (dual θ f.1) g.1

instance : SeminormedAddCommGroup (HalfSpace h) := @InnerProductSpace.Core.toSeminormedAddCommGroup ℝ _ _ _ _ (halfCore h)
instance : InnerProductSpace ℝ (HalfSpace h) := InnerProductSpace.ofCore (halfCore h)

/-- **The Hilbert space of one side of the mirror.** -/
abbrev Hilbert := UniformSpace.Completion (HalfSpace h)

/-- A test as a vector. -/
def vec (f : V →L[ℝ] ℝ) (hf : f ∈ Half θ N) : Hilbert h := ((show HalfSpace h from ⟨f, hf⟩ : HalfSpace h) : UniformSpace.Completion (HalfSpace h))

/-- **The product is the correlation with the image.** -/
theorem vec_inner (f g : V →L[ℝ] ℝ) (hf : f ∈ Half θ N) (hg : g ∈ Half θ N) : ⟪vec h f hf, vec h g hg⟫_ℝ = cov (f.comp θ.toContinuousLinearMap) g := by
  rw [vec, vec, UniformSpace.Completion.inner_coe]; rfl

theorem vec_dense : Dense {x : Hilbert h | ∃ f hf, x = vec h f hf} := by
  refine (UniformSpace.Completion.denseRange_coe (α := HalfSpace h)).mono ?_
  rintro _ ⟨f, rfl⟩
  exact ⟨f.1, f.2, rfl⟩

end mirror

/-! ## 2. The sphere -/

section sphere
variable {d : ℕ} (hd : 1 ≤ d) {s : ℝ} [hs : Fact (0 < s)]

/-- The mirror of the sphere. -/
abbrev sphMirror : Mirror (image : Wave d (sph d) s →ₗᵢ[ℝ] Wave d (sph d) s) upper := sphere_mirror

theorem pull_flip_rot (t : ℝ) (f : Wave d (sph d) s →L[ℝ] ℝ) : pull (flip d) (pull (rot hd t) f) = pull (rot hd (-t)) (pull (flip d) f) := by
  ext u; rw [pull_apply, pull_apply, pull_apply, pull_apply]; congr 1
  exact wave_ext fun x => by rw [move_fn, move_fn, move_fn, move_fn, flip_rot]

/-- **The turn is a symmetric clock**: it moves across the product of the mirror. -/
theorem clock_symm (t : ℝ) (f g : Wave d (sph d) s →L[ℝ] ℝ) (hf : f ∈ Half image upper) (hg : g ∈ Half image upper) (hf' : pull (rot hd t) f ∈ Half image upper) (hg' : pull (rot hd t) g ∈ Half image upper) :
    ⟪vec sphMirror _ hf', vec sphMirror _ hg⟫_ℝ = ⟪vec sphMirror _ hf, vec sphMirror _ hg'⟫_ℝ := by
  rw [vec_inner, vec_inner]
  show cov (pull (flip d) (pull (rot hd t) f)) g = cov (pull (flip d) f) (pull (rot hd t) g)
  rw [pull_flip_rot, ← cov_move (rot hd t), pull_rot, neg_add_cancel]
  congr 1
  ext u; rw [pull_apply]; congr 1; exact wave_ext fun x => by rw [move_fn, rot_nil]

include hd in
/-- The space is not zero. -/
theorem hilbert_nontrivial : ∃ x : Hilbert (sphMirror (d := d) (s := s)), x ≠ 0 := by
  have hu : (upT : Wave d (sph d) s →L[ℝ] ℝ) ∈ Half image upper := fun n hn => by
    show ∫ x, up x * n.fn (flip d x) ∂(sph d) = 0
    refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
    rcases le_total (x 0) 0 with h | h
    · show up x * _ = 0; rw [up_low x h, zero_mul]
    · show _ * n.fn (flip d x) = 0; rw [hn _ (by rw [flip_zero]; linarith), mul_zero]
  refine ⟨vec sphMirror upT hu, fun h => ?_⟩
  have := vec_inner sphMirror _ _ hu hu
  rw [h, inner_zero_left] at this
  exact (tilt (s := s) hd).ne this

/-- **What the observer sees**: the correlation of the test at one moment with itself, `α` later round the circle. -/
def seen (d : ℕ) (hd : 1 ≤ d) (s : ℝ) [Fact (0 < s)] (α : ℝ) : ℝ := cov (now hd : Wave d (sph d) s →L[ℝ] ℝ) (pull (rot hd α) (now hd))

theorem seen_diff (p q : ℝ) : cov (pull (rot hd p) (now hd) : Wave d (sph d) s →L[ℝ] ℝ) (pull (rot hd q) (now hd)) = seen d hd s (q - p) := by
  rw [seen, ← cov_move (rot hd p) (now hd), pull_rot, sub_add_cancel]

theorem seen_neg (α : ℝ) : seen d hd s (-α) = seen d hd s α := by
  have := seen_diff hd (s := s) α 0
  rw [zero_sub] at this
  rw [← this, cov_comm, seen_diff, sub_zero]

theorem seen_full (α : ℝ) : seen d hd s (α + 2 * Real.pi) = seen d hd s α := by
  rw [seen, seen]; congr 1
  ext u; rw [pull_apply, pull_apply]; congr 1; exact wave_ext fun x => by rw [move_fn, move_fn, rot_full]

theorem seen_cont : Continuous (seen d hd s) := cov_continuous hd _

/-- **What is seen changes**: half a turn away the correlation is smaller. -/
theorem seen_falls : seen d hd s Real.pi < seen d hd s 0 := by
  obtain ⟨m, hm⟩ : ∃ m : Wave d (sph d) s →L[ℝ] ℝ, m = now hd := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Wave d (sph d) s →L[ℝ] ℝ, p = pull (rot hd Real.pi) (now hd) := ⟨_, rfl⟩
  have self : ∀ f : Wave d (sph d) s →L[ℝ] ℝ, cov f f = ‖f‖ ^ 2 := fun f => by
    rw [cov, sub_self, norm_zero, ← two_smul ℝ f, norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  have z : pull (rot hd 0) (now hd : Wave d (sph d) s →L[ℝ] ℝ) = now hd := by
    ext u; rw [pull_apply]; congr 1; exact wave_ext fun x => by rw [move_fn, rot_nil]
  have e0 : seen d hd s 0 = ‖m‖ ^ 2 := by rw [seen, z, self, hm]
  have e1 : seen d hd s Real.pi = cov m p := by rw [seen, hm, hp]
  have np : ‖p‖ = ‖m‖ := by rw [hp, hm, pull_norm]
  have ne : 0 < ‖p - m‖ := (norm_nonneg _).lt_of_ne fun h0 => now_moves (s := s) hd (by
    rw [← hp, ← hm]
    ext v
    have := (p - m).le_opNorm v
    rw [← h0, zero_mul, sub_apply] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this))
  have neg : ∀ f g : Wave d (sph d) s →L[ℝ] ℝ, cov (-f) g = -cov f g := fun f g => by
    rw [cov, cov, show -f + g = -(f - g) by abel, show -f - g = -(f + g) by abel, norm_neg, norm_neg]; ring
  have ex : ‖p - m‖ ^ 2 = ‖p‖ ^ 2 - 2 * cov m p + ‖m‖ ^ 2 := by
    have c1 : cov p (p + -m) = ‖p‖ ^ 2 - cov m p := by rw [cov_comm, cov_add, neg, self]; ring
    have c2 : cov m (p + -m) = cov m p - ‖m‖ ^ 2 := by rw [cov_comm, cov_add, neg, self, cov_comm p]; ring
    rw [← self (p - m), sub_eq_add_neg, cov_add, neg, c1, c2]; ring
  rw [e0, e1]; rw [np] at ex; nlinarith [pow_pos ne 2]

/-- The observer's test at the moment `t` of the half circle, counted from the mirror. -/
def moment (t : ℝ) : Wave d (sph d) s →L[ℝ] ℝ := pull (rot hd (t + Real.pi / 2)) (now hd)

theorem moment_half {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) : (moment hd t : Wave d (sph d) s →L[ℝ] ℝ) ∈ Half image upper := fun n hn => by
  show now hd (move (rot hd (t + Real.pi / 2)) (image n)) = 0
  refine now_zero hd _ (Real.sin_pos_of_mem_Ioo ht) (b := -Real.cos t) fun x hx => ?_
  show n.fn (flip d (rot hd (t + Real.pi / 2) x)) = 0
  refine hn _ ?_
  rw [flip_zero, rot_apply, rot_zero, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linarith

/-- **The product of two moments depends on their sum only.** -/
theorem moments_inner {t r : ℝ} (ht : t ∈ Ioo 0 Real.pi) (hr : r ∈ Ioo 0 Real.pi) :
    ⟪vec sphMirror (moment (s := s) hd t) (moment_half hd ht), vec sphMirror (moment hd r) (moment_half hd hr)⟫_ℝ = seen d hd s (t + r) := by
  rw [vec_inner]
  show cov (pull (flip d) (pull (rot hd (t + Real.pi / 2)) (now hd))) (pull (rot hd (r + Real.pi / 2)) (now hd)) = _
  rw [pull_flip_rot, now_flip, pull_rot, seen_diff, ← seen_full hd (t + r)]
  congr 1; ring

end sphere

end RH.SphereField
