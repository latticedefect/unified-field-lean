import Vendor.Whole.Dec24.GravityLaw.MyersPerryVacuum.Vacuum
import Vendor.Whole.Dec31.ThesisCh8.Su3Stab
import Vendor.Whole.Jan02.NightMatter.SpinIsometry

/-!
# The eight generators of the octonions' colour group are Killing fields of the hole with three equal spins

**Tom's text** (thesis, chapter 8, §8.1.2): the colour group is the part of `G₂ = Aut(𝕆)` that leaves one imaginary unit alone, and "a completely independent derivation reaches the same SU(3) from general relativity": in eight dimensions a Myers–Perry hole with three equal
spins has the isometry group `U(3)`. Here the two are one theorem.

**What the tree had**, used by name: the Myers–Perry metric `mpMetric` in every even dimension, a solution of Einstein's vacuum equations (`mpMetric_isVacuum`); `stab`, the derivations of `𝕆` that kill `e₇`, and `RH.ThesisCh8.Sept.stab_eq_su3` (they are `su(3)`); `isKilling_turn` and `mixes_only_equal` (`SpinIsometry.lean`).

* **`turns_of_the_hole`**: near every point of its domain the Myers–Perry metric, with any number of spins, has for each skew matrix `A` that commutes with the matrix of its spins and does not touch time the Killing field that is `q ↦ A q` in the hole's Cartesian coordinates; and only `A = 0` gives the field zero.
* **`colour_acts`**: with three equal spins every derivation of the octonions that kills `e₇` is such an `A`. So the octonions' `su(3)` acts on the eight-dimensional hole, and no generator is lost. The real unit is put on time, `e₇` on the hole's axis, and the three complex directions `{e₁, e₆}`, `{e₂, e₅}`, `{e₃, e₄}`
  on its three planes of rotation: `e₇` times a vector is the hole's own rotation (`spin_is_e7`).
* `common_turn`: the hole's own rotation is a ninth such turn, for any spins. With equal spins it is the `U(1)` beside `su(3)`.
* **`planes_apart`**: two planes with spins of different size are not turned into each other by any of these turns. **With two equal spins and one different a smaller group is left**: the two equal planes may be turned into each other, and the third only in itself.

**What it teaches.** The two routes of chapter 8 are not independent. Both ask for what commutes with one complex structure on six directions: for the octonions it is multiplication by `e₇`, for the hole it is its own rotation, and they are the same matrix.

**What it is not.** That this is the colour of the strong force is a reading, as in the thesis. That these are all the Killing fields of the hole is not proved. The fields are given near each point, in the coordinates in which the hole is Kerr–Schild; no global action of the group is built. In the thesis `e₇` is the direction of time; here time and `e₇` are
both left alone by all eight, and it is the real unit that is put on time.

**On `mpMetric_local_spins`.** It is the tree's `RH.GravityLaw.MyersPerryVacuum.mpMetric_local` with the same proof, and with two conclusions added that its statement leaves out: the matrix of the spins is `spinJ a`, and the change of coordinates has an inverse. The two can be folded into one.

**Triviality check.** The content is `isKilling_turn`; here is the change of coordinates and one table of which unit goes where.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightMatter.ColourActs

open scoped BigOperators Matrix Topology
open Matrix Real RH.QueensKerr RH.GravityLaw RH.GravityLaw.Covariance RH.GravityLaw.MyersPerryVacuum RH.NightMatter.SpinIsometry

variable {n : ℕ}

/-! ## The change of coordinates, with the spins in its statement -/

/-- **Near every point of its domain the Myers–Perry metric is a Kerr–Schild metric in other coordinates, with the matrix of the spins `spinJ a`.** The tree's `mpMetric_local`, with the matrix and the inverse kept in the statement. -/
theorem mpMetric_local_spins (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) {p₀ : Coord (2 + (n + n))} (hp₀ : p₀ ∈ mpDomain μ a c) :
    ∃ (X : RotData (2 + (n + n))) (φ ψ : Coord (2 + (n + n)) → Coord (2 + (n + n))) (U : Set (Coord (2 + (n + n)))), X.o = iT n ∧ X.J = spinJ a ∧
      p₀ ∈ U ∧ CoordChange φ ψ U X.V ∧ ∀ p ∈ U, mpMetric μ a c p = pullback φ (ksMetric X.eps (X.H μ) X.k) p := by
  obtain ⟨hW, hr0, hΔ0, hm0⟩ := hp₀
  -- a ball around the radius where the functions of the change of coordinates are smooth
  have cH : ContDiff ℝ 2 (horizonFn μ a) := (contDiff_Pi a 2).sub (contDiff_const.mul contDiff_id)
  obtain ⟨δ, hδ, hball⟩ : ∃ δ > 0, ∀ s ∈ Metric.ball (p₀ (iR n)) δ, s ≠ 0 ∧ horizonFn μ a s ≠ 0 := by
    have h1 : ∀ᶠ s in 𝓝 (p₀ (iR n)), s ≠ 0 ∧ horizonFn μ a s ≠ 0 :=
      (continuousAt_id.eventually_ne hr0).and (cH.continuous.continuousAt.eventually_ne hΔ0)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    exact ⟨δ, hδ, h2⟩
  set s : ℝ → ℝ := fun r => μ * r / horizonFn μ a r with hs
  have cs : ∀ r ∈ Metric.ball (p₀ (iR n)) δ, ContDiffAt ℝ 2 s r := fun r hr =>
    (contDiff_const.mul contDiff_id).contDiffAt.div cH.contDiffAt (hball r hr).2
  obtain ⟨f, hf⟩ := exists_primitive cs
  have ch : ∀ j, ∀ r ∈ Metric.ball (p₀ (iR n)) δ, ContDiffAt ℝ 2 (fun r => -(a j * (1 + s r)) / (r ^ 2 + a j ^ 2)) r := fun j r hr =>
    ((contDiffAt_const.mul (contDiffAt_const.add (cs r hr))).neg).div ((contDiffAt_id.pow 2).add contDiffAt_const)
      (quadPos (hball r hr).1 (a j)).ne'
  choose h hh using fun j => exists_primitive (ch j)
  set φ := mpMap a c f h with hφ
  set U₀ : Set (Coord (2 + (n + n))) := {p | p (iR n) ∈ Metric.ball (p₀ (iR n)) δ ∧ lat p ∈ c.W ∧ ∀ j, c.m j (lat p) ≠ 0} with hU₀
  have clat : Continuous (lat : Coord (2 + (n + n)) → Coord n) := continuous_pi fun j => continuous_apply (iY j)
  have oU₀ : IsOpen U₀ := by
    rw [isOpen_iff_mem_nhds]
    rintro p ⟨h1, h2, h3⟩
    have e1 : ∀ᶠ q in 𝓝 p, q (iR n) ∈ Metric.ball (p₀ (iR n)) δ := (continuous_apply (iR n)).continuousAt (Metric.isOpen_ball.mem_nhds h1)
    have e2 : ∀ᶠ q in 𝓝 p, lat q ∈ c.W := clat.continuousAt (c.isOpen.mem_nhds h2)
    have e3 : ∀ᶠ q in 𝓝 p, ∀ j, c.m j (lat q) ≠ 0 := Filter.eventually_all.2 fun j =>
      ((c.smooth_m j _ h2).continuousAt.comp clat.continuousAt).eventually_ne (h3 j)
    filter_upwards [e1, e2, e3] with q h1 h2 h3 using ⟨h1, h2, h3⟩
  have p₀U : p₀ ∈ U₀ := ⟨Metric.mem_ball_self hδ, hW, hm0⟩
  have sφ : ∀ p ∈ U₀, ContDiffAt ℝ 3 φ p := fun p hp =>
    mpMap_smooth a c hp.2.1 (hf _ hp.1).2 fun j => (hh j _ hp.1).2
  have inj : ∀ p ∈ U₀, ∀ v, jacobian φ p *ᵥ v = 0 → v = 0 := fun p hp v hv =>
    mpMap_inj a c hp.2.1 (hball _ hp.1).1 hp.2.2 (hf _ hp.1).2 (fun j => (hh j _ hp.1).2) (hf _ hp.1).1 (fun j => (hh j _ hp.1).1) hv
  have detJ : ∀ p ∈ U₀, (jacobian φ p).det ≠ 0 := fun p hp h0 => by
    obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hv (inj p hp v h1)
  have eqv : ∀ p ∈ U₀, ∃ A : Coord (2 + (n + n)) ≃L[ℝ] Coord (2 + (n + n)), HasFDerivAt φ (A : Coord (2 + (n + n)) →L[ℝ] Coord (2 + (n + n))) p := by
    intro p hp
    have hd := ((sφ p hp).differentiableAt (by norm_num)).hasFDerivAt
    have hi : Function.Injective (fderiv ℝ φ p : Coord (2 + (n + n)) →ₗ[ℝ] Coord (2 + (n + n))) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => inj p hp v ?_
      have e : jacobian φ p *ᵥ v = fderiv ℝ φ p v := by
        rw [fderiv_vec]
        funext i
        simp only [fderiv_single φ hd.differentiableAt, coordPartial, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [e]; exact hv
    exact ⟨(LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv, hd.congr_fderiv (by ext1 v; rfl)⟩
  obtain ⟨A₀, hA₀⟩ := eqv p₀ p₀U
  set e := ((sφ p₀ p₀U).toOpenPartialHomeomorph φ hA₀ (by norm_num)).restrOpen U₀ oU₀ with he
  have eφ : ∀ p, e p = φ p := fun _ => rfl
  have src : ∀ p ∈ e.source, p ∈ U₀ := fun p hp => hp.2
  have p₀e : p₀ ∈ e.source := ⟨ContDiffAt.mem_toOpenPartialHomeomorph_source _ hA₀ (by norm_num), p₀U⟩
  have inU : ∀ q ∈ e.target, e.symm q ∈ U₀ := fun q hq => src _ (e.map_target hq)
  have sinv : ∀ q ∈ e.target, ContDiffAt ℝ 3 e.symm q := fun q hq => by
    obtain ⟨A, hA⟩ := eqv _ (inU q hq)
    exact e.contDiffAt_symm hq hA (sφ _ (inU q hq))
  have right : ∀ q ∈ e.target, φ (e.symm q) = q := fun q hq => e.right_inv hq
  have rne : ∀ q ∈ e.target, e.symm q (iR n) ≠ 0 := fun q hq => (hball _ (inU q hq).1).1
  let X : RotData (2 + (n + n)) :=
    { o := iT n
      J := spinJ a
      V := e.target
      r := fun q => e.symm q (iR n)
      K := fun i q => mpDir c h (e.symm q) i
      P := fun q => spinP a (e.symm q (iR n))
      ψ := psi a
      isOpen := e.open_target
      r_ne := rne
      smooth_r := fun q hq => (smooth_coord (iR n) (e.symm q)).comp q (sinv q hq)
      smooth_K := fun i q hq => (mpDir_smooth c (inU q hq).2.1 (fun j => (hh j _ (inU q hq).1).2) i).comp q (sinv q hq)
      K_o := fun q _ => by simp [mpDir]
      unit := fun q hq => mpDir_unit c h (inU q hq).2.1
      rel := fun q hq i => by
        have h1 := mp_rel a c f h (e.symm q) i
        rw [show mpMap a c f h (e.symm q) = q from right q hq] at h1
        exact h1
      P_inv := fun q hq => spinP_inv a (rne q hq)
      P_o := fun q _ i => spinP_o a i
      h1 := fun q hq => spinP_h1 a (rne q hq)
      h2 := fun q hq => spinP_h2 a (rne q hq)
      smooth_ψ := fun q hq => psi_smooth a (rne q hq)
      deriv_ψ := fun q hq => deriv_psi a (rne q hq) }
  refine ⟨X, φ, e.symm, e.source, rfl, rfl, p₀e, ⟨e.open_source, e.open_target, fun p hp => e.map_source hp, fun q hq => e.map_target hq,
    fun p hp => e.left_inv hp, fun q hq => e.right_inv hq, fun p hp => (sφ p (src p hp)).contDiffWithinAt, fun q hq => (sinv q hq).contDiffWithinAt⟩, fun p hp => ?_⟩
  -- the pulled-back form at `p`
  have hpU := src p hp
  have hq : φ p ∈ X.V := e.map_source hp
  have back : e.symm (φ p) = p := e.left_inv hp
  have hr := (hball _ hpU.1).1
  have sy : (ksMetric X.eps (X.H μ) X.k (φ p)).IsSymm :=
    (isLorentzianAt_ksMetric X.o (fun _ => rfl) ((RotData.isKS (X := X) μ).null _ hq)).1
  refine eq_of_quad (mpMetric_symm μ a c p) ?_ fun v => ?_
  · unfold pullback Matrix.IsSymm
    rw [transpose_mul, transpose_mul, transpose_transpose, sy, Matrix.mul_assoc]
  change quad (mpMetric μ a c) p v = quad (pullback φ (ksMetric X.eps (X.H μ) X.k)) p v
  have hX_r : X.r (φ p) = p (iR n) := by change e.symm (φ p) (iR n) = _; rw [back]
  have hX_K : ∀ i, X.K i (φ p) = mpDir c h p i := fun i => by change mpDir c h (e.symm (φ p)) i = _; rw [back]
  have hX_P : X.P (φ p) = spinP a (p (iR n)) := by change spinP a (e.symm (φ p) (iR n)) = _; rw [back]
  have hP := fun j => (quadPos hr (a j)).ne'
  have hu := c.unit _ hpU.2.1
  have hF := (mpF_pos (a := a) hr hu).ne'
  -- the value of `H`
  have hs1 : (X.pt hq).s = mpF a (p (iR n)) (fun i => c.m i (lat p)) / p (iR n) := by
    have e0 : (X.pt hq).s = mpDir c h p ⬝ᵥ (spinP a (p (iR n)) *ᵥ mpDir c h p) := by
      change (fun i => X.K i (φ p)) ⬝ᵥ (X.P (φ p) *ᵥ fun i => X.K i (φ p)) = _
      rw [hX_P, funext hX_K]
    rw [e0, spinP, blk_mulVec, dotProduct, sumD]
    simp only [mpDir, vec_T, vec_R, vec_Y, vec_F]
    have eF : mpF a (p (iR n)) (fun i => c.m i (lat p)) / p (iR n) =
        ∑ j, (c.m j (lat p) ^ 2 - a j ^ 2 * c.m j (lat p) ^ 2 / (p (iR n) ^ 2 + a j ^ 2)) / p (iR n) + c.α (lat p) ^ 2 / p (iR n) := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← add_div, mpF]; congr 1; linear_combination -hu
    rw [← Finset.sum_add_distrib, eF]
    have : ∀ j, c.m j (lat p) * cos (p (iF j) + h j (p (iR n))) * (p (iR n) / (p (iR n) ^ 2 + a j ^ 2) * (c.m j (lat p) * cos (p (iF j) + h j (p (iR n)))) +
        -a j / (p (iR n) ^ 2 + a j ^ 2) * (c.m j (lat p) * sin (p (iF j) + h j (p (iR n))))) +
        c.m j (lat p) * sin (p (iF j) + h j (p (iR n))) * (a j / (p (iR n) ^ 2 + a j ^ 2) * (c.m j (lat p) * cos (p (iF j) + h j (p (iR n)))) +
        p (iR n) / (p (iR n) ^ 2 + a j ^ 2) * (c.m j (lat p) * sin (p (iF j) + h j (p (iR n))))) =
        (c.m j (lat p) ^ 2 - a j ^ 2 * c.m j (lat p) ^ 2 / (p (iR n) ^ 2 + a j ^ 2)) / p (iR n) := fun j => by
      have := hP j
      field_simp
      linear_combination (c.m j (lat p) ^ 2 * p (iR n) ^ 2) * sin_sq_add_cos_sq (p (iF j) + h j (p (iR n)))
    simp only [this]; ring
  have hH : X.H μ (φ p) = μ * p (iR n) / ((∏ i, (p (iR n) ^ 2 + a i ^ 2)) * mpF a (p (iR n)) fun i => c.m i (lat p)) := by
    rw [RotData.H_eq μ hq, hs1, hX_r]
    change μ * (∏ i, (p (iR n) ^ 2 + a i ^ 2))⁻¹ / _ = _
    have := prod_ne a hr
    field_simp
  rw [quad_pullback, quad_ksMetric, hH, hφ, mpMap_jac a c hpU.2.1 (hf _ hpU.1).2 (fun j => (hh j _ hpU.1).2) (hf _ hpU.1).1
    (fun j => (hh j _ hpU.1).1), quad_mpMetric, sumD, sumD,
    ← form_identity hr (hball _ hpU.1).2 hu (chart_tangent c hpU.2.1 (lat v)) (s := s (p (iR n))) rfl
      (h' := fun j => -(a j * (1 + s (p (iR n)))) / (p (iR n) ^ 2 + a j ^ 2)) (fun _ => rfl)]
  have k1 : ∀ i, X.k i (mpMap a c f h p) = mpDir c h p i + if i = iT n then 1 else 0 := fun i => by
    rw [RotData.k, show mpMap a c f h p = φ p from rfl, hX_K]
  have ep : ∀ i, X.eps i = if i = iT n then -1 else 1 := fun _ => rfl
  simp only [k1, ep, vec_T, vec_R, vec_Y, vec_F, mpDir, if_true, iR_ne_iT, iY_ne_iT, iF_ne_iT, if_false]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have s1 : ∀ x : ℝ, ∀ A B : ℝ, 1 * (cos x * A - sin x * B) ^ 2 + 1 * (sin x * A + cos x * B) ^ 2 = A ^ 2 + B ^ 2 := fun x A B => by
    linear_combination (A ^ 2 + B ^ 2) * sin_sq_add_cos_sq x
  have s2 : ∀ x m A B : ℝ, (m * cos x + 0) * (cos x * A - sin x * B) + (m * sin x + 0) * (sin x * A + cos x * B) = m * A := fun x m A B => by
    linear_combination (m * A) * sin_sq_add_cos_sq x
  simp only [s1, s2]
  ring

/-! ## Killing fields are carried back -/

section back
variable {m : ℕ} {φ ψ : Coord m → Coord m} {U V : Set (Coord m)} {g : MetricField m}

/-- **A Killing field is carried back** by a change of coordinates. -/
theorem killing_back (h : CoordChange φ ψ U V) (hg : IsMetricOn g V) {η : Coord m → Coord m} (hη : ∀ q ∈ V, DifferentiableAt ℝ η q) (hk : IsKilling g η V) :
    IsKilling (pullback φ g) (pushforward ψ φ η) U := by
  intro p hp i j
  have hq := h.mapsTo hp
  have hφ : DifferentiableAt ℝ φ p := (h.contDiffAt hp).differentiableAt (by norm_num)
  have hJ : DiffM (jacobian ψ) (φ p) := (h.symm.isLocalChange.smooth_jac hq).diffM (by norm_num)
  have hξ : DifferentiableAt ℝ (pushforward ψ φ η) p := by
    refine differentiableAt_pi.2 fun a => ?_
    have h1 : DifferentiableAt ℝ (fun x => ∑ k, jacobian ψ x a k * η x k) (φ p) :=
      DifferentiableAt.fun_sum fun k _ => (hJ a k).mul (differentiableAt_pi.1 (hη _ hq) k)
    exact h1.comp p hφ
  have key := lieM_pullback ((h.contDiffAt hp).of_le (by norm_num)) ((hg.smooth _ hq).diffM (by norm_num)) hξ (hη _ hq)
    (Filter.eventually_of_mem (h.isOpen_source.mem_nhds hp) fun q hqU => by
      simp only [pushforward]
      rw [mulVec_mulVec, mul_eq_one_comm.1 (h.jacobian_mul hqU), one_mulVec])
  have z : lieM g η (φ p) = 0 := Matrix.ext fun a b => hk _ hq a b
  rw [z, Matrix.mul_zero, Matrix.zero_mul] at key
  exact congrFun (congrFun key i) j

/-- The condition sees the metric only near the point. -/
theorem killing_congr {g' : MetricField m} (hU : IsOpen U) (e : ∀ p ∈ U, g' p = g p) {ξ : Coord m → Coord m} (h : IsKilling g ξ U) : IsKilling g' ξ U := by
  intro p hp i j
  rw [← h p hp i j]
  unfold lieMetric
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e p hp, RH.GravityLaw.Calculus.coordPartial_congr_of_isOpen hU (fun q hq => by rw [e q hq]) hp k]

end back

/-! ## The turns of the hole -/

/-- **The turns of a rotating hole.** -/
theorem turns_of_the_hole (μ : ℝ) (a : Fin n → ℝ) (c : SphereChart n) {p₀ : Coord (2 + (n + n))} (hp₀ : p₀ ∈ mpDomain μ a c) :
    ∃ (φ ψ : Coord (2 + (n + n)) → Coord (2 + (n + n))) (U V : Set (Coord (2 + (n + n)))), p₀ ∈ U ∧ CoordChange φ ψ U V ∧
      ∀ A : Matrix (Fin (2 + (n + n))) (Fin (2 + (n + n))) ℝ, (∀ i j, A i j + A j i = 0) → A * spinJ a = spinJ a * A → (∀ i, A i (iT n) = 0) →
        IsKilling (mpMetric μ a c) (pushforward ψ φ fun q => A *ᵥ q) U ∧ ((∀ p ∈ U, pushforward ψ φ (fun q => A *ᵥ q) p = 0) → A = 0) := by
  obtain ⟨X, φ, ψ, U, ho, hJ, hp, h, heq⟩ := mpMetric_local_spins μ a c hp₀
  refine ⟨φ, ψ, U, X.V, hp, h, fun A hs hc ht => ⟨?_, fun h0 => ?_⟩⟩
  · have hKS := RotData.isKS (X := X) μ
    have hg : IsMetricOn (ksMetric X.eps (X.H μ) X.k) X.V :=
      ⟨fun q hq i j => contDiffAt_const.add (hKS.smooth_pert hq i j),
        fun q hq => (isLorentzianAt_ksMetric X.o (fun _ => rfl) (hKS.null _ hq)).1, fun q hq => det_ks_ne_zero hKS.sq (hKS.null q hq)⟩
    have k : Keeps X A := ⟨hs, by rw [hJ]; exact hc, fun i => by rw [ho]; exact ht i⟩
    exact killing_congr h.isOpen_source heq (killing_back h hg (fun q _ => differentiableAt_pi.2 fun b => lin_diff A b q) (isKilling_turn k μ))
  · have z : ∀ q ∈ X.V, ∀ b, (A *ᵥ q) b = 0 := fun q hq b => by
      have e := h0 (ψ q) (h.mapsTo_inv hq)
      simp only [pushforward, h.right_inv hq] at e
      have f : jacobian φ (ψ q) *ᵥ (jacobian ψ q *ᵥ (A *ᵥ q)) = 0 := by rw [e, mulVec_zero]
      have g := h.jacobian_mul (h.mapsTo_inv hq)
      rw [h.right_inv hq] at g
      rw [mulVec_mulVec, mul_eq_one_comm.1 g, one_mulVec] at f
      exact congrFun f b
    ext b i
    have hq := h.mapsTo hp
    rw [← pd_lin A i b (φ p₀), RH.GravityLaw.Calculus.coordPartial_congr_of_isOpen h.isOpen_target (h := fun _ => 0) (fun q hq => z q hq b) hq i, RH.GravityLaw.Calculus.coordPartial_const]
    rfl

/-- **The hole's own rotation is one of its turns**, for any spins. -/
theorem common_turn (a : Fin n → ℝ) : (∀ i j, spinJ a i j + spinJ a j i = 0) ∧ spinJ a * spinJ a = spinJ a * spinJ a ∧ ∀ i, spinJ a i (iT n) = 0 := by
  refine ⟨fun i j => ?_, rfl, fun i => ?_⟩
  · have h := congrFun (congrFun (spinJ_transpose (a := a)) j) i
    rw [transpose_apply, neg_apply] at h
    linarith
  · induction i using casesD <;> simp [spinJ, blk, diagonal_apply]

/-- The entries of the matrix of the spins. -/
theorem spinJ_entries (a : Fin n → ℝ) : (∀ k, spinJ a (iT n) k = 0) ∧ (∀ k, spinJ a (iR n) k = 0) ∧ (∀ j, spinJ a (iY j) (iT n) = 0) ∧ (∀ j, spinJ a (iY j) (iR n) = 0) ∧
    (∀ j, spinJ a (iF j) (iT n) = 0) ∧ (∀ j, spinJ a (iF j) (iR n) = 0) ∧
    (∀ j l, spinJ a (iY j) (iY l) = 0 ∧ spinJ a (iY j) (iF l) = if j = l then -a j else 0) ∧ ∀ j l, spinJ a (iF j) (iY l) = (if j = l then a j else 0) ∧ spinJ a (iF j) (iF l) = 0 := by
  refine ⟨fun k => ?_, fun k => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, fun j l => ⟨?_, ?_⟩, fun j l => ⟨?_, ?_⟩⟩
  · induction k using casesD <;> simp [spinJ, blk, diagonal_apply]
  · induction k using casesD <;> simp [spinJ, blk, diagonal_apply]
  all_goals simp [spinJ, blk, diagonal_apply]

/-- The size of the spin of each direction: none for time and the axis. -/
def size (a : Fin n → ℝ) : Fin (2 + (n + n)) → ℝ := vec 0 0 a a

theorem spinJ_sq (a : Fin n → ℝ) : spinJ a * spinJ a = -diagonal fun i => size a i ^ 2 := by
  have e : (diagonal fun i => size a i ^ 2) = blk 0 0 (fun j => a j ^ 2) 0 0 fun j => a j ^ 2 := by
    ext i k
    induction i using casesD <;> induction k using casesD <;> simp [blk, diagonal_apply, size]
  rw [e, spinJ, blk_mul, ← neg_one_smul ℝ, blk_smul]
  congr 1 <;> first | (funext j; simp; ring) | simp

/-- **Planes with spins of different size stay apart**: no turn of the hole turns the one into the other. So with two equal spins and one different, the third plane is left to itself. -/
theorem planes_apart {a : Fin n → ℝ} {A : Matrix (Fin (2 + (n + n))) (Fin (2 + (n + n))) ℝ} (h : A * spinJ a = spinJ a * A) {j l : Fin n} (hjl : a j ^ 2 ≠ a l ^ 2) :
    A (iY j) (iY l) = 0 ∧ A (iY j) (iF l) = 0 ∧ A (iF j) (iY l) = 0 ∧ A (iF j) (iF l) = 0 := by
  have k : ∀ {i m}, A i m ≠ 0 → size a i ^ 2 = size a m ^ 2 := fun hA => mixes_only_equal (spinJ_sq a) h hA
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · by_contra hA; exact hjl (by simpa [size] using k hA)

/-! ## The octonions -/

open RH.ThesisCh8.Sept in
/-- Multiplication by `e₇` on the six directions beside `1` and `e₇`. -/
def inner7 : Matrix (Fin 8) (Fin 8) ℚ := Matrix.of fun i j => if i = 0 ∨ i = 7 then 0 else Jm i j

/-- Which unit goes on which direction of the hole: `1` on time, `e₇` on the axis, and a pair on each plane. -/
def place : Fin (2 + (3 + 3)) ≃ Fin 8 where
  toFun := ![0, 7, 6, 2, 3, 1, 5, 4]
  invFun := ![0, 5, 3, 4, 7, 6, 2, 1]
  left_inv := by decide
  right_inv := by decide

/-- A matrix on the octonions, read on the hole. -/
def onHole (A : Matrix (Fin 8) (Fin 8) ℚ) : Matrix (Fin (2 + (3 + 3))) (Fin (2 + (3 + 3))) ℝ := (A.map fun x : ℚ => (x : ℝ)).submatrix place place

theorem onHole_mul (A B : Matrix (Fin 8) (Fin 8) ℚ) : onHole (A * B) = onHole A * onHole B := by
  rw [onHole, onHole, onHole, submatrix_mul_equiv]
  congr 1
  exact Matrix.map_mul (f := Rat.castHom ℝ)

theorem place_T : place (iT 3) = 0 := rfl
theorem place_R : place (iR 3) = 7 := rfl
theorem place_Y (j : Fin 3) : place (iY j) = ![6, 2, 3] j := by fin_cases j <;> rfl
theorem place_F (j : Fin 3) : place (iF j) = ![1, 5, 4] j := by fin_cases j <;> rfl

open RH.ThesisCh8.Sept in
/-- **The hole's rotation is multiplication by `e₇`**, times the spin, when its three spins are equal. -/
theorem spin_is_e7 (s : ℝ) : spinJ (fun _ : Fin 3 => s) = s • onHole inner7 := by
  ext i k
  rw [Matrix.smul_apply, onHole, submatrix_apply, Matrix.map_apply]
  obtain ⟨t1, t2, t3, t4, t3', t4', t5, t6⟩ := spinJ_entries fun _ : Fin 3 => s
  induction i using casesD with
  | hT => rw [place_T, t1]; simp [inner7]
  | hR => rw [place_R, t2]; simp [inner7]
  | hY j =>
    induction k using casesD with
    | hT => rw [place_Y, place_T, t3 j]; fin_cases j <;> simp [inner7, Jm]
    | hR => rw [place_Y, place_R, t4 j]; fin_cases j <;> simp [inner7, Jm]
    | hY l => rw [place_Y, place_Y, (t5 j l).1]; fin_cases j <;> fin_cases l <;> simp [inner7, Jm]
    | hF l => rw [place_Y, place_F, (t5 j l).2]; fin_cases j <;> fin_cases l <;> simp [inner7, Jm]
  | hF j =>
    induction k using casesD with
    | hT => rw [place_F, place_T, (t3' j)]; fin_cases j <;> simp [inner7, Jm]
    | hR => rw [place_F, place_R, (t4' j)]; fin_cases j <;> simp [inner7, Jm]
    | hY l => rw [place_F, place_Y, (t6 j l).1]; fin_cases j <;> fin_cases l <;> simp [inner7, Jm]
    | hF l => rw [place_F, place_F, (t6 j l).2]; fin_cases j <;> fin_cases l <;> simp [inner7, Jm]

open RH.ThesisCh8.Sept in
/-- What commutes with `e₇` and leaves `1` and `e₇` alone commutes with its inner part. -/
theorem inner_comm {A : Matrix (Fin 8) (Fin 8) ℚ} (hA : A ∈ su3Q) : A * inner7 = inner7 * A := by
  obtain ⟨h0, h7, hs, hc, -⟩ := hA
  have r0 : ∀ j, A 0 j = 0 := fun j => by have := hs 0 j; rw [h0, add_zero] at this; exact this
  have r7 : ∀ j, A 7 j = 0 := fun j => by have := hs 7 j; rw [h7, add_zero] at this; exact this
  have l : A * inner7 = A * Jm := by
    ext i k
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m = 0 ∨ m = 7
    · rcases hm with rfl | rfl
      · rw [h0]; ring
      · rw [h7]; ring
    · simp only [inner7, of_apply, if_neg hm]
  have r : inner7 * A = Jm * A := by
    ext i k
    by_cases hi : i = 0 ∨ i = 7
    · have z : (A * Jm) i k = 0 := by
        rw [Matrix.mul_apply]
        rcases hi with rfl | rfl
        · exact Finset.sum_eq_zero fun m _ => by rw [r0, zero_mul]
        · exact Finset.sum_eq_zero fun m _ => by rw [r7, zero_mul]
      rw [← hc, z, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun m _ => by simp only [inner7, of_apply, if_pos hi, zero_mul]
    · rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun m _ => by simp only [inner7, of_apply, if_neg hi]
  rw [l, r, hc]

open RH.ThesisCh8.Sept in
/-- **The octonions' colour acts on the hole with three equal spins**: near every point, each derivation `A` of `𝕆` that kills `e₇` is a Killing field of the eight-dimensional Myers–Perry metric, and only `A = 0` is the field zero. -/
theorem colour_acts (μ s : ℝ) (c : SphereChart 3) {p₀ : Coord (2 + (3 + 3))} (hp₀ : p₀ ∈ mpDomain μ (fun _ => s) c) :
    ∃ (φ ψ : Coord (2 + (3 + 3)) → Coord (2 + (3 + 3))) (U V : Set (Coord (2 + (3 + 3)))), p₀ ∈ U ∧ CoordChange φ ψ U V ∧
      ∀ A ∈ stab, IsKilling (mpMetric μ (fun _ => s) c) (pushforward ψ φ fun q => onHole A *ᵥ q) U ∧
        ((∀ p ∈ U, pushforward ψ φ (fun q => onHole A *ᵥ q) p = 0) → A = 0) := by
  obtain ⟨φ, ψ, U, V, hp, h, H⟩ := turns_of_the_hole μ (fun _ => s) c hp₀
  refine ⟨φ, ψ, U, V, hp, h, fun A hA => ?_⟩
  rw [stab_eq_su3] at hA
  have s1 : ∀ i j, onHole A i j + onHole A j i = 0 := fun i j => by
    have e : ((A (place i) (place j) + A (place j) (place i) : ℚ) : ℝ) = ((0 : ℚ) : ℝ) := by rw [hA.2.2.1]
    push_cast at e
    exact e
  have s2 : onHole A * spinJ (fun _ : Fin 3 => s) = spinJ (fun _ : Fin 3 => s) * onHole A := by
    rw [spin_is_e7, Matrix.mul_smul, Matrix.smul_mul, ← onHole_mul, ← onHole_mul, inner_comm hA]
  have s3 : ∀ i, onHole A i (iT 3) = 0 := fun i => by
    show ((A (place i) (place (iT 3)) : ℚ) : ℝ) = 0
    rw [place_T, hA.1, Rat.cast_zero]
  obtain ⟨k, f⟩ := H (onHole A) s1 s2 s3
  refine ⟨k, fun z => ?_⟩
  have e := f z
  ext i j
  have g := congrFun (congrFun e (place.symm i)) (place.symm j)
  simpa [onHole] using g

end RH.NightMatter.ColourActs

end

#print axioms RH.NightMatter.ColourActs.mpMetric_local_spins
#print axioms RH.NightMatter.ColourActs.killing_back
#print axioms RH.NightMatter.ColourActs.turns_of_the_hole
#print axioms RH.NightMatter.ColourActs.common_turn
#print axioms RH.NightMatter.ColourActs.planes_apart
#print axioms RH.NightMatter.ColourActs.spin_is_e7
#print axioms RH.NightMatter.ColourActs.colour_acts
