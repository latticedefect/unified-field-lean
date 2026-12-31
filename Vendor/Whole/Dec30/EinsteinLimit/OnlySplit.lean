import Vendor.Whole.Dec30.EinsteinLimit.OnlyDefs

/-!
# The fast part of a state is split off: the part that holds in every Hilbert space

Nothing here speaks of gravity.

* **`exists_split`**: `S` a bounded positive operator, `Re ⟪y, S y⟫ ≤ E`, `k > 0`. One `μ` among `2, 4, …, 2^K`, `K` depending only on `E/k`, has a `u` with `S u = μ (y − u)` and `μ ‖y − u‖² ≤ k`: so `‖y − u‖ ≤ √(k/μ)` and `‖S u‖ ≤ √(k μ)`,
  and the product of the two is at most `k`. The vector `u = (1 + S/μ)⁻¹ y` has no more norm and no more energy than `y`. Proof: `e(μ) = Re ⟪y, S u_μ⟫` lies in `[0, E]` and grows by at least `μ ‖y − u_{2μ}‖²` from `μ` to `2μ` (`split_step`).
* `hamM Y M t = G M t − P M`: the Hamiltonian of a time-dependent system `Y : Root.Sys Q H` on its first `M` components, positive (`hamM_pos`); `bondM` the coupling on them.
* `sol_mem`: the finite evolution keeps the first `M` components. `sol_energy`: if the coupling decreases, the energy does not increase. `sol_speed`: `‖hamM u‖²` grows only through the coupling, its derivative is `2 ε' Re ⟪hamM u, bondM u⟫`.
* `slow_start`: the split of the first `M` components of a vector of the form domain, for the Hamiltonian on these components, `M` large.
* `sol_unif`: the finite evolutions of a vector of the form domain converge to the evolution uniformly on an interval of times.

Used by name: `pert`, `one_le_pert`, `mul_inverse_apply`, `norm_sq_le_inner` (`ManyPoints/FormOperator.lean`, `Perturbation.lean`), `Sys.J`, `Sys.P`, `Sys.G`, `Sys.A`, `Sys.tail`, `Sys.energy_deriv` (`Root/Galerkin.lean`),
`sol_solves`, `lim_spec`, `V_holder`, `ulf` (`Root/Propagator.lean`), `norm_P_le`, `re_swap` (`ConeEvolve.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.Root.Sys RH.GravityLaw.RootIILimit

open scoped Topology InnerProductSpace ComplexConjugate

universe w

/-! ## 1. The split -/

section split

variable {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem re_add_smul_left (x y z : H) (c : ℝ) : (⟪x + (c : ℂ) • y, z⟫_ℂ).re = (⟪x, z⟫_ℂ).re + c * (⟪y, z⟫_ℂ).re := by
  rw [inner_add_left, inner_smul_left, Complex.conj_ofReal, Complex.add_re, Complex.re_ofReal_mul]

theorem re_add_smul_right (x y z : H) (c : ℝ) : (⟪z, x + (c : ℂ) • y⟫_ℂ).re = (⟪z, x⟫_ℂ).re + c * (⟪z, y⟫_ℂ).re := by
  rw [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]

theorem re_inner_comm' (x y : H) : (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]

theorem re_inner_self' (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

variable [CompleteSpace H] {S : H →L[ℂ] H} (hS : S.IsPositive)
include hS

theorem exists_res {c : ℝ} (hc : 0 ≤ c) (y : H) : ∃ u, u + (c : ℂ) • S u = y := by
  refine ⟨Ring.inverse (pert S c) y, ?_⟩
  have h := mul_inverse_apply (one_le_pert hS hc) y
  rwa [pert, add_apply, one_apply_eq_self, smul_apply] at h

theorem res_unique {c : ℝ} (hc : 0 ≤ c) {u v : H} (h : u + (c : ℂ) • S u = v + (c : ℂ) • S v) : u = v := by
  have h1 : pert S c u = pert S c v := by
    rw [pert, add_apply, one_apply_eq_self, smul_apply, add_apply, one_apply_eq_self, smul_apply]; exact h
  rw [← inverse_mul_apply (one_le_pert hS hc) u, h1, inverse_mul_apply (one_le_pert hS hc)]

theorem re_pos (x : H) : 0 ≤ (⟪x, S x⟫_ℂ).re := hS.re_inner_nonneg_right x

/-- **The energy of the slow part grows with the cut** by at least the norm of what is left out. -/
theorem split_step {c : ℝ} (hc : 0 ≤ c) {y u v : H} (hu : u + ((2 * c : ℝ) : ℂ) • S u = y) (hv : v + (c : ℂ) • S v = y) : ‖y - v‖ ^ 2 ≤ 2 * c * ((⟪y, S v⟫_ℂ).re - (⟪y, S u⟫_ℂ).re) := by
  obtain ⟨r, hr⟩ := exists_res hS hc u
  have e1 : v = r + ((2 * c : ℝ) : ℂ) • S r := res_unique hS hc (by
    rw [hv, ← hu, ← hr]
    simp only [map_add, map_smul, smul_add, smul_smul]
    rw [mul_comm (c : ℂ)]
    abel)
  obtain ⟨a, ha⟩ : ∃ a, a = S r := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = S a := ⟨_, rfl⟩
  have e2 : S v = a + ((2 * c : ℝ) : ℂ) • b := by rw [e1, map_add, map_smul, ← ha, ← hb]
  have e3 : S u = a + (c : ℂ) • b := by rw [← hr, map_add, map_smul, ← ha, ← hb]
  have e4 : y - v = (0 + (c : ℂ) • a) + ((2 * c ^ 2 : ℝ) : ℂ) • b := by
    rw [← hv, e2, add_sub_cancel_left, smul_add, smul_smul, zero_add]
    congr 2
    push_cast; ring
  have e5 : y = (r + ((3 * c : ℝ) : ℂ) • a) + ((2 * c ^ 2 : ℝ) : ℂ) • b := by
    rw [← sub_add_cancel y v, e4, e1, ← ha]
    have : ((3 * c : ℝ) : ℂ) • a = (c : ℂ) • a + ((2 * c : ℝ) : ℂ) • a := by rw [← add_smul]; congr 1; push_cast; ring
    rw [this, zero_add]
    abel
  have k1 : (⟪r, b⟫_ℂ).re = ‖a‖ ^ 2 := by rw [hb, ← hS.inner_left_eq_inner_right, ← ha]; exact re_inner_self' a
  have k2 : (⟪b, a⟫_ℂ).re = (⟪a, b⟫_ℂ).re := re_inner_comm' _ _
  have k3 : 0 ≤ (⟪a, b⟫_ℂ).re := by rw [hb]; exact re_pos hS a
  rw [← re_inner_self', e4, e2, e3]
  simp only [re_add_smul_left, re_add_smul_right, inner_zero_left, inner_zero_right, Complex.zero_re, k2]
  rw [re_inner_self' a, re_inner_self' b]
  have k4 : (⟪y, b⟫_ℂ).re = ‖a‖ ^ 2 + 3 * c * (⟪a, b⟫_ℂ).re + 2 * c ^ 2 * ‖b‖ ^ 2 := by
    conv_lhs => rw [e5]
    rw [re_add_smul_left, re_add_smul_left, k1, re_inner_self']
  rw [k4]
  have k5 : 0 ≤ c ^ 2 * ‖a‖ ^ 2 + 2 * c ^ 3 * (⟪a, b⟫_ℂ).re := by positivity
  nlinarith [k5]

/-- The norm and the energy of the slow part. -/
theorem split_bounds {c : ℝ} (hc : 0 ≤ c) {y u : H} (hu : u + (c : ℂ) • S u = y) : ‖u‖ ≤ ‖y‖ ∧ (⟪u, S u⟫_ℂ).re ≤ (⟪y, S y⟫_ℂ).re ∧ 0 ≤ (⟪y, S u⟫_ℂ).re ∧ (⟪y, S u⟫_ℂ).re ≤ (⟪y, S y⟫_ℂ).re := by
  have p1 := re_pos hS u
  have p2 := re_pos hS (S u)
  have e0 : (⟪S u, S u⟫_ℂ).re = ‖S u‖ ^ 2 := re_inner_self' _
  have e1 : (⟪y, S u⟫_ℂ).re = (⟪u, S u⟫_ℂ).re + c * ‖S u‖ ^ 2 := by rw [← hu, ← e0, re_add_smul_left]
  have e2 : (⟪y, S y⟫_ℂ).re = (⟪u, S u⟫_ℂ).re + 2 * c * ‖S u‖ ^ 2 + c ^ 2 * (⟪S u, S (S u)⟫_ℂ).re := by
    have k : (⟪u, S (S u)⟫_ℂ).re = ‖S u‖ ^ 2 := by rw [← hS.inner_left_eq_inner_right, e0]
    rw [← hu, map_add, map_smul, re_add_smul_left, re_add_smul_right, re_add_smul_right, e0, k]
    ring
  have p3 : 0 ≤ c * ‖S u‖ ^ 2 := by positivity
  have p4 : 0 ≤ c ^ 2 * (⟪S u, S (S u)⟫_ℂ).re := by positivity
  refine ⟨?_, by linarith, by linarith, by linarith⟩
  have h1 : ‖u‖ ^ 2 ≤ ‖u‖ * ‖y‖ := by
    have h2 : (⟪u, y⟫_ℂ).re = ‖u‖ ^ 2 + c * (⟪u, S u⟫_ℂ).re := by rw [← hu, re_add_smul_right, re_inner_self']
    have h3 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) u y)
    have h4 : 0 ≤ c * (⟪u, S u⟫_ℂ).re := by positivity
    linarith
  by_contra h
  push Not at h
  nlinarith [norm_nonneg y]

end split

/-- **The split of a state into a slow and a small part**, with `K` depending only on `E` and `k`. -/
theorem exists_split {E k : ℝ} (hE : 0 ≤ E) (hk : 0 < k) : ∃ K : ℕ, ∀ {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H}, S.IsPositive → ∀ y : H, (⟪y, S y⟫_ℂ).re ≤ E →
    ∃ (i : ℕ) (u : H), 1 ≤ i ∧ i ≤ K ∧ u + ((((2 : ℝ) ^ i)⁻¹ : ℝ) : ℂ) • S u = y ∧ (2 : ℝ) ^ i * ‖y - u‖ ^ 2 ≤ k ∧ ‖u‖ ≤ ‖y‖ ∧ (⟪u, S u⟫_ℂ).re ≤ (⟪y, S y⟫_ℂ).re := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * E / k)
  rw [div_lt_iff₀ hk] at hK
  refine ⟨K, fun {H} _ _ _ {S} hS y hy => ?_⟩
  have hp : ∀ i : ℕ, 0 ≤ ((2 : ℝ) ^ i)⁻¹ := fun i => by positivity
  choose u hu using fun i : ℕ => exists_res hS (hp i) y
  have h1 : ∀ i : ℕ, (2 : ℝ) ^ (i + 1) * ‖y - u (i + 1)‖ ^ 2 ≤ 2 * ((⟪y, S (u (i + 1))⟫_ℂ).re - (⟪y, S (u i)⟫_ℂ).re) := fun i => by
    have e : 2 * ((2 : ℝ) ^ (i + 1))⁻¹ = ((2 : ℝ) ^ i)⁻¹ := by rw [pow_succ]; field_simp
    have h2 := split_step hS (hp (i + 1)) (u := u i) (by rw [e]; exact hu i) (hu (i + 1))
    have h3 : (0 : ℝ) < 2 ^ (i + 1) := by positivity
    calc _ ≤ (2 : ℝ) ^ (i + 1) * (2 * ((2 : ℝ) ^ (i + 1))⁻¹ * ((⟪y, S (u (i + 1))⟫_ℂ).re - (⟪y, S (u i)⟫_ℂ).re)) := mul_le_mul_of_nonneg_left h2 h3.le
      _ = _ := by field_simp
  by_cases hex : ∃ i < K, (2 : ℝ) ^ (i + 1) * ‖y - u (i + 1)‖ ^ 2 ≤ k
  · obtain ⟨i, hi, h2⟩ := hex
    obtain ⟨b1, b2, -, -⟩ := split_bounds hS (hp (i + 1)) (hu (i + 1))
    exact ⟨i + 1, u (i + 1), by omega, by omega, hu (i + 1), h2, b1, b2⟩
  · exfalso
    push Not at hex
    have h2 : ∀ j ≤ K, j * k ≤ 2 * ((⟪y, S (u j)⟫_ℂ).re - (⟪y, S (u 0)⟫_ℂ).re) := fun j => by
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have a := ih (by omega)
        have b := hex j (by omega)
        have c := h1 j
        push_cast
        linarith
    have h3 := h2 K le_rfl
    obtain ⟨-, -, -, b3⟩ := split_bounds hS (hp K) (hu K)
    obtain ⟨-, -, b4, -⟩ := split_bounds hS (hp 0) (hu 0)
    linarith

/-! ## 2. The Hamiltonian on the first components -/

section sys

variable {Q : Type*} {H : Type w} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (Y : Sys Q H)

/-- **The Hamiltonian on the first `M` components**, `G M t − P M`. -/
def hamM (M : ℕ) (t : ℝ) : H →L[ℂ] H := Y.G M t - Y.P M

/-- The coupling on the first `M` components. -/
def bondM (M : ℕ) : H →L[ℂ] H := ContinuousLinearMap.adjoint (Y.J M) ∘L Y.B ∘L Y.J M

theorem inner_bondM (M : ℕ) (x y : H) : ⟪x, bondM Y M y⟫_ℂ = ⟪Y.J M x, Y.B (Y.J M y)⟫_ℂ := by
  rw [bondM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.comp_apply]

theorem P_P (M : ℕ) (x : H) : Y.P M (Y.P M x) = Y.P M x := congrArg Y.j.emb (Y.J_P M x)

theorem P_G (M : ℕ) (t : ℝ) (x : H) : Y.P M (Y.G M t x) = Y.G M t x := ext_inner_left ℂ fun y => by rw [← P_symm, inner_G, inner_G, J_P]

theorem inner_hamM (M : ℕ) (t : ℝ) (x y : H) : ⟪x, hamM Y M t y⟫_ℂ = ⟪Y.J M x, Y.M t (Y.J M y)⟫_ℂ - ⟪Y.P M x, Y.P M y⟫_ℂ := by
  rw [hamM, sub_apply, inner_sub_right, inner_G, P_symm, P_P]

theorem P_hamM (M : ℕ) (t : ℝ) (x : H) : Y.P M (hamM Y M t x) = hamM Y M t x := by rw [hamM, sub_apply, map_sub, P_G, P_P]

theorem hamM_symm (M : ℕ) (t : ℝ) (x y : H) : ⟪hamM Y M t x, y⟫_ℂ = ⟪x, hamM Y M t y⟫_ℂ := by
  rw [← inner_conj_symm, inner_hamM, inner_hamM, map_sub, inner_conj_symm, inner_conj_symm, symm_of_one_le (Y.oneM t)]

theorem re_hamM (M : ℕ) (t : ℝ) (x : H) : (⟪x, hamM Y M t x⟫_ℂ).re = (⟪Y.J M x, Y.M t (Y.J M x)⟫_ℂ).re - ‖Y.P M x‖ ^ 2 := by
  rw [inner_hamM, Complex.sub_re, re_inner_self']

theorem im_hamM (M : ℕ) (t : ℝ) (x : H) : (⟪x, hamM Y M t x⟫_ℂ).im = 0 := by
  have h := hamM_symm Y M t x x
  rw [← inner_conj_symm] at h
  exact Complex.conj_eq_iff_im.1 h

theorem hamM_pos (M : ℕ) (t : ℝ) : (hamM Y M t).IsPositive := by
  refine ⟨fun x y => hamM_symm Y M t x y, fun x => ?_⟩
  show 0 ≤ (⟪hamM Y M t x, x⟫_ℂ).re
  rw [hamM_symm, re_hamM]
  have h1 := norm_sq_le_inner (Y.oneM t) (Y.J M x)
  have h2 : ‖Y.P M x‖ ^ 2 ≤ ‖Y.J M x‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (Y.j.contr _) 2
  linarith

theorem hamM_eq (M : ℕ) (t : ℝ) (x : H) : hamM Y M t x = (ContinuousLinearMap.adjoint (Y.J M) ∘L Y.J M - Y.P M) x + (Y.ε t : ℂ) • bondM Y M x := by
  refine ext_inner_left ℂ fun z => ?_
  rw [inner_add_right, inner_smul_right, inner_bondM, hamM, sub_apply, sub_apply, inner_sub_right, inner_sub_right, inner_G, inner_pert, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  ring

/-- The generator of the finite equation on the first components. -/
theorem A_eq (M : ℕ) (t : ℝ) {x : H} (hx : Y.P M x = x) : Y.A M t x = (-Complex.I * (Y.r t : ℂ)) • (hamM Y M t x - (Y.l t : ℂ) • x) := by
  rw [A_apply, hamM, sub_apply, hx]
  congr 1
  push_cast
  rw [add_smul, one_smul]
  abel

/-! ## 3. The finite evolution -/

variable {Y} {M : ℕ} {T : ℝ} {u : ℝ → H} (hu : Solves (Y.A M) T u)
include hu

/-- **The finite evolution keeps the first components.** -/
theorem sol_mem {s t : ℝ} (hs : s ∈ Icc (-T) T) (h0 : Y.P M (u s) = u s) (ht : t ∈ Icc (-T) T) : Y.P M (u t) = u t := by
  have h := tail hu hs ht
  rw [h0, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h
  exact h.symm

/-- **The energy does not increase** when the coupling decreases. -/
theorem sol_energy (hε : ∀ t, Y.ε' t ≤ 0) {s t : ℝ} (hs : s ∈ Icc (-T) T) (h0 : Y.P M (u s) = u s) (ht : t ∈ Icc (-T) T) (hst : s ≤ t) :
    (⟪u t, hamM Y M t (u t)⟫_ℂ).re ≤ (⟪u s, hamM Y M s (u s)⟫_ℂ).re := by
  have h1 : AntitoneOn (fun t => (⟪Y.J M (u t), Y.M t (Y.J M (u t))⟫_ℂ).re) (Icc (-T) T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun t ht => (energy_deriv hu ht).continuousWithinAt)
      (fun t ht => (energy_deriv hu (interior_subset ht)).mono interior_subset) fun t _ =>
        mul_nonpos_of_nonpos_of_nonneg (hε t) (Y.posB.re_inner_nonneg_right _)
  have h2 := h1 hs ht hst
  beta_reduce at h2
  rw [re_hamM, re_hamM, sol_mem hu hs h0 ht, h0, hu.norm_eq (Y.skew M) hs ht]
  linarith

/-- **The norm of the Hamiltonian changes only through the coupling.** -/
theorem sol_speed {t : ℝ} (ht : t ∈ Icc (-T) T) (hx : Y.P M (u t) = u t) : HasDerivWithinAt (fun t => ‖hamM Y M t (u t)‖ ^ 2)
    (2 * Y.ε' t * (⟪hamM Y M t (u t), bondM Y M (u t)⟫_ℂ).re) (Icc (-T) T) t := by
  have h1 := hu t ht
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = ContinuousLinearMap.adjoint (Y.J M) ∘L Y.J M - Y.P M := ⟨_, rfl⟩
  have h2 : HasDerivWithinAt (fun t => K₀ (u t)) (K₀ (Y.A M t (u t))) (Icc (-T) T) t := (K₀.restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t h1
  have h3 : HasDerivWithinAt (fun t => bondM Y M (u t)) (bondM Y M (Y.A M t (u t))) (Icc (-T) T) t := ((bondM Y M).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t h1
  have h4 : HasDerivWithinAt (fun t => (Y.ε t : ℂ)) (Y.ε' t : ℂ) (Icc (-T) T) t := (Y.dε t).ofReal_comp.hasDerivWithinAt
  have h5 : HasDerivWithinAt (fun t => hamM Y M t (u t)) (hamM Y M t (Y.A M t (u t)) + (Y.ε' t : ℂ) • bondM Y M (u t)) (Icc (-T) T) t := by
    have h6 := h2.add (h4.smul h3)
    refine (h6.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_) ?_
    · rw [hamM_eq, hK₀, add_assoc]
    · show hamM Y M t (u t) = K₀ (u t) + (Y.ε t : ℂ) • bondM Y M (u t)
      rw [hamM_eq, hK₀]
    · show hamM Y M t (u t) = K₀ (u t) + (Y.ε t : ℂ) • bondM Y M (u t)
      rw [hamM_eq, hK₀]
  have h7 := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t (h5.inner ℂ h5)
  have e : (fun t => ‖hamM Y M t (u t)‖ ^ 2) = fun t => (⟪hamM Y M t (u t), hamM Y M t (u t)⟫_ℂ).re := funext fun t => (re_inner_self' _).symm
  rw [e]
  refine h7.congr_deriv ?_
  obtain ⟨x, hxd⟩ : ∃ x, x = hamM Y M t (u t) := ⟨_, rfl⟩
  have k1 : (⟪x, hamM Y M t (Y.A M t (u t))⟫_ℂ).re = 0 := by
    rw [A_eq Y M t hx, ← hxd, map_smul, map_sub, map_smul, ← hxd, inner_smul_right, inner_sub_right, inner_smul_right]
    have i1 : (⟪x, x⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) x
    have i2 := im_hamM Y M t x
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, i1, i2]
    ring
  rw [← hxd]
  show (⟪x, hamM Y M t (Y.A M t (u t)) + (Y.ε' t : ℂ) • bondM Y M (u t)⟫_ℂ + ⟪hamM Y M t (Y.A M t (u t)) + (Y.ε' t : ℂ) • bondM Y M (u t), x⟫_ℂ).re = _
  rw [Complex.add_re, re_inner_comm' _ x, re_add_smul_right, k1]
  ring

/-- **The growth of the Hamiltonian** when `−d ≤ ε' ≤ 0` and the coupling is bounded below against the Hamiltonian. -/
theorem sol_growth {σ τ d b : ℝ} (hsub : Icc σ τ ⊆ Icc (-T) T) (h0 : Y.P M (u σ) = u σ) (hε : ∀ t ∈ Icc σ τ, Y.ε' t ≤ 0 ∧ -d ≤ Y.ε' t) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (H : ∀ t ∈ Icc σ τ, -b ≤ (⟪hamM Y M t (u t), bondM Y M (u t)⟫_ℂ).re) {t : ℝ} (ht : t ∈ Icc σ τ) : ‖hamM Y M t (u t)‖ ^ 2 ≤ ‖hamM Y M σ (u σ)‖ ^ 2 + 2 * d * b * (t - σ) := by
  have hσ : σ ∈ Icc σ τ := left_mem_Icc.2 (ht.1.trans ht.2)
  have hD : ∀ r ∈ Icc σ τ, HasDerivWithinAt (fun r => ‖hamM Y M r (u r)‖ ^ 2 - 2 * d * b * r) (2 * Y.ε' r * (⟪hamM Y M r (u r), bondM Y M (u r)⟫_ℂ).re - 2 * d * b) (Icc σ τ) r := fun r hr => by
    refine ((sol_speed hu (hsub hr) (sol_mem hu (hsub hσ) h0 (hsub hr))).mono hsub).sub ?_
    exact ((hasDerivAt_id r).const_mul (2 * d * b)).hasDerivWithinAt.congr_deriv (mul_one _)
  have h1 : AntitoneOn (fun r => ‖hamM Y M r (u r)‖ ^ 2 - 2 * d * b * r) (Icc σ τ) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun r hr => (hD r hr).continuousWithinAt) (fun r hr => (hD r (interior_subset hr)).mono interior_subset) fun r hr => by
      obtain ⟨a1, a2⟩ := hε r (interior_subset hr)
      have a3 := H r (interior_subset hr)
      nlinarith [mul_nonneg (neg_nonneg.2 a1) (by linarith : 0 ≤ (⟪hamM Y M r (u r), bondM Y M (u r)⟫_ℂ).re + b), mul_nonneg (by linarith : 0 ≤ Y.ε' r + d) hb]
  have h2 := h1 hσ ht ht.1
  beta_reduce at h2
  linarith

end sys

/-! ## 4. The finite evolutions converge uniformly -/

section unif

variable {Q : Type*} {H : Type w} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (Y : Sys Q H)

/-- **The finite evolutions of a vector of the form domain converge uniformly** on an interval of times. -/
theorem sol_unif (σ τ : ℝ) (q : Q) {η : ℝ} (hη : 0 < η) : ∀ᶠ M : ℕ in (ulf : Filter ℕ), ∀ t ∈ Icc σ τ, ‖Y.sol M σ (Y.j.emb q) t - Y.V t σ (Y.j.emb q)‖ ≤ η := by
  rcases lt_or_ge τ σ with h | h
  · exact Eventually.of_forall fun M t ht => absurd (ht.1.trans ht.2) (not_le.2 h)
  obtain ⟨L, hL0, h1, h2⟩ := Y.V_holder σ (max |σ| |τ|) (le_max_left _ _) q
  have hsub : Icc σ τ ⊆ Icc (-(max |σ| |τ|)) (max |σ| |τ|) := Icc_subset_Icc (abs_le.1 (le_max_left _ _)).1 (abs_le.1 (le_max_right _ _)).2
  have hδ : 0 < (η / 3) ^ 2 / (L + 1) := by positivity
  obtain ⟨c, hc, hfin, hcov⟩ := (isCompact_Icc (a := σ) (b := τ)).finite_cover_balls hδ
  have h3 : ∀ᶠ M : ℕ in (ulf : Filter ℕ), ∀ x ∈ c, ‖Y.sol M σ (Y.j.emb q) x - Y.V x σ (Y.j.emb q)‖ < η / 3 := (Filter.eventually_all_finite hfin).2 fun x _ => by
    have h4 := ((Y.lim_spec x σ (Y.j.emb q)).sub_const (Y.V x σ (Y.j.emb q))).norm
    rw [← V_apply, sub_self, norm_zero] at h4
    exact h4.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1, h3] with M hM h5 t ht
  obtain ⟨x, hx, hd⟩ := mem_iUnion₂.1 (hcov ht)
  rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ (by positivity)] at hd
  have hs : ∀ w : H, ‖w‖ ^ 2 ≤ L * |t - x| → ‖w‖ ≤ η / 3 := fun w hw => by
    refine le_of_sq_le_sq (hw.trans ?_) (by positivity)
    nlinarith [abs_nonneg (t - x)]
  have a1 := hs _ (hM t (hsub ht) x (hsub (hc hx)))
  have a2 := hs _ (h2 t (hsub ht) x (hsub (hc hx)))
  have a3 := h5 x hx
  have e : Y.sol M σ (Y.j.emb q) t - Y.V t σ (Y.j.emb q) = (Y.sol M σ (Y.j.emb q) t - Y.sol M σ (Y.j.emb q) x) + (Y.sol M σ (Y.j.emb q) x - Y.V x σ (Y.j.emb q)) - (Y.V t σ (Y.j.emb q) - Y.V x σ (Y.j.emb q)) := by abel
  rw [e]
  have a4 := norm_sub_le ((Y.sol M σ (Y.j.emb q) t - Y.sol M σ (Y.j.emb q) x) + (Y.sol M σ (Y.j.emb q) x - Y.V x σ (Y.j.emb q))) (Y.V t σ (Y.j.emb q) - Y.V x σ (Y.j.emb q))
  have a5 := norm_add_le (Y.sol M σ (Y.j.emb q) t - Y.sol M σ (Y.j.emb q) x) (Y.sol M σ (Y.j.emb q) x - Y.V x σ (Y.j.emb q))
  linarith

/-! ## 5. The split at the start -/

/-- **The slow part at the start**: for `M` large the first `M` components of `q` have a slow part `u`, for the Hamiltonian on these components in the unit `ρ`. -/
theorem slow_start {K : ℕ} {E k : ℝ} (hK : ∀ {S : H →L[ℂ] H}, S.IsPositive → ∀ y : H, (⟪y, S y⟫_ℂ).re ≤ E + 1 →
      ∃ (i : ℕ) (u : H), 1 ≤ i ∧ i ≤ K ∧ u + ((((2 : ℝ) ^ i)⁻¹ : ℝ) : ℂ) • S u = y ∧ (2 : ℝ) ^ i * ‖y - u‖ ^ 2 ≤ k ∧ ‖u‖ ≤ ‖y‖ ∧ (⟪u, S u⟫_ℂ).re ≤ (⟪y, S y⟫_ℂ).re)
    {ρ σ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (q : Q) (h1 : ‖Y.j.emb q‖ ≤ 1) (hq : ρ * ((⟪q, Y.M σ q⟫_ℂ).re - ‖Y.j.emb q‖ ^ 2) ≤ E) :
    ∀ᶠ M : ℕ in atTop, ∃ (i : ℕ) (u : H), 1 ≤ i ∧ i ≤ K ∧ Y.P M u = u ∧ ‖u‖ ≤ 1 ∧ ‖Y.P M (Y.j.emb q) - u‖ ≤ √(k / 2 ^ i) ∧ ρ * ‖hamM Y M σ u‖ ≤ √(k * 2 ^ i) ∧
      ρ * (⟪u, hamM Y M σ u⟫_ℂ).re ≤ E + η := by
  have cE : Continuous fun p : Q => ρ * ((⟪p, Y.M σ p⟫_ℂ).re - ‖Y.j.emb p‖ ^ 2) :=
    continuous_const.mul ((Complex.continuous_re.comp (continuous_id.inner (Y.M σ).continuous)).sub (Y.j.emb.continuous.norm.pow 2))
  have h2 := (cE.tendsto q).comp (Y.J_emb_tendsto q)
  filter_upwards [h2.eventually_le_const (hq.trans_lt (lt_add_of_pos_right E (lt_min one_pos hη)))] with M hM
  obtain ⟨y, hy⟩ : ∃ y, y = Y.P M (Y.j.emb q) := ⟨_, rfl⟩
  have hPy : Y.P M y = y := by rw [hy, P_P]
  have hS : ((ρ : ℂ) • hamM Y M σ).IsPositive := (hamM_pos Y M σ).smul_of_nonneg (by exact_mod_cast hρ.le)
  have e1 : ∀ x, (⟪x, ((ρ : ℂ) • hamM Y M σ) x⟫_ℂ).re = ρ * (⟪x, hamM Y M σ x⟫_ℂ).re := fun x => by rw [smul_apply, inner_smul_right, Complex.re_ofReal_mul]
  have e2 : (⟪y, ((ρ : ℂ) • hamM Y M σ) y⟫_ℂ).re ≤ E + min 1 η := by
    rw [e1, re_hamM, hy, J_P, P_P]; exact hM
  obtain ⟨i, u, a1, a2, a3, a4, a5, a6⟩ := hK hS y (e2.trans (add_le_add_right (min_le_left _ _) _))
  have h2i : (0 : ℝ) < 2 ^ i := by positivity
  have e3 : y - u = ((((2 : ℝ) ^ i)⁻¹ * ρ : ℝ) : ℂ) • hamM Y M σ u := by
    rw [← a3, add_sub_cancel_left, smul_apply, smul_smul]; push_cast; rfl
  have e4 : ρ * ‖hamM Y M σ u‖ = 2 ^ i * ‖y - u‖ := by
    rw [e3, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  refine ⟨i, u, a1, a2, ?_, a5.trans ((hy ▸ norm_P_le Y M _).trans h1), ?_, ?_, ?_⟩
  · have e5 : u = y - ((((2 : ℝ) ^ i)⁻¹ * ρ : ℝ) : ℂ) • hamM Y M σ u := by rw [← e3, sub_sub_cancel]
    rw [e5, map_sub, map_smul, hPy, P_hamM]
  · rw [← hy]
    refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ h2i]; linarith
  · rw [e4]
    refine Real.le_sqrt_of_sq_le ?_
    calc (2 ^ i * ‖y - u‖) ^ 2 = (2 ^ i * ‖y - u‖ ^ 2) * 2 ^ i := by ring
      _ ≤ k * 2 ^ i := mul_le_mul_of_nonneg_right a4 h2i.le
  · rw [← e1]
    exact (a6.trans e2).trans (add_le_add_right (min_le_right _ _) _)

end unif

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.exists_split
#print axioms RH.GravityLaw.EinsteinLimit.sol_growth
#print axioms RH.GravityLaw.EinsteinLimit.sol_unif
#print axioms RH.GravityLaw.EinsteinLimit.slow_start
