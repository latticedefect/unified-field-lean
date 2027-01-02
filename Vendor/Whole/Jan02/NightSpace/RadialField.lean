import Vendor.Whole.Dec24.GravityLaw.Linearised.Newton
import Vendor.Whole.Jan01.SphereWaves.EulerLight
import Vendor.Whole.Nov17.YmGapNewer.PrimeTrees

/-!
# The field of one body, in space and on the tree of a prime: one family

A field with no source but at one point, the same in all directions. Which are there?

* **`radial_space`**: in space of `n = m + 3` dimensions, away from the point, exactly `a + b/r^(n − 2)`. In three dimensions that is Newton's `1/r` and a constant, and nothing else.
* **`radial_tree`**: on the tree in which every place has `q + 1` neighbours, away from the point, exactly `a + b/q^k`, `k` the number of steps. At a prime `q` it is the network on which Hecke's operator steps.
* **`space_to_tree`**, **`tree_from_space`**: the two are one family. Read the field of space at the distances `1, ℓ, ℓ², …` with `ℓ^(n−2) = q`, and it is a field of the tree; every field of the tree comes so, from one field of space.
* **`one_fall`**: three fields that the tree had, side by side: Newton's `pointMass` at the distance `q^k` in three dimensions, the charge of `RH.SphereWaves.charge` at the distance `√q^k` in four, and the photon's kernel `photonKernel` of the tree after `k` steps, each `1/q^k` up to its own constant.

**What it teaches.** One step on the tree of `q` takes the potential down by the factor `q`. That is all it fixes. It does not fix how far the step goes: in three dimensions it is a factor `q` in the distance (`step_three`), in four a factor `√q` (`step_four`), which is the length that the Euler factor of a prime has as the field of a charge (`RH.SphereWaves.euler_charge`, `|y| = √q q^(−s)`).
So the tree does not pick out three dimensions, and three and four do not contradict each other.

**Triviality check.** Both halves are classical: an ordinary equation in `r`, and a recurrence in `k`. The join is the substitution `r = ℓ^k`. It joins the two families of fields and not the two spaces: the surface of a ball grows like `r^(n−1)` in space, and like `q^k = r^(n−2)` on the tree.

**What was there.** `laplacian_pointMass` (that `1/r` is such a field), `RH.ThesisDirac.newton` (that the 24 ways see it as one for small cells), `photon_greens_function`. That there are no others was open in the list of the derivation chain (§9.2.4).
Tom's computation of chapter 11 (`06_inverse_square_law_lattice_green.sage`) on a ball of 3,589 places did not show `1/r`: its own verdict is that the product `G·r` varies by 20 per cent.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.RadialField

open Finset Filter Topology Set RH.GravityLaw RH.GravityLaw.Calculus
open YangMills.GoldenTree (Vertex adj wdist pdist parent child photonKernel kernel wdist_nil_left wdist_nil_right wdist_cons_cons wdist_self pdist_nil pdist_cons_nil
  pdist_cons_cons_self pdist_cons_cons_ne sum_ite_eq_fin dist_parent dist_child)

/-- The number of steps between two places of the tree. -/
local notation "steps" => YangMills.GoldenTree.dist

/-! ## 1. In space -/

section space

variable {n : ℕ}

/-- The distance from the origin. -/
def size (x : Coord n) : ℝ := √(∑ j, x j ^ 2)

theorem sum_sq_pos {x : Coord n} (hx : x ≠ 0) : 0 < ∑ j, x j ^ 2 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ j, by have : x j ≠ 0 := hj; positivity⟩

theorem size_pos {x : Coord n} (hx : x ≠ 0) : 0 < size x := Real.sqrt_pos.2 (sum_sq_pos hx)

theorem size_sq (x : Coord n) : size x ^ 2 = ∑ j, x j ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem diff_sq (x : Coord n) : DifferentiableAt ℝ (fun q : Coord n => ∑ j, q j ^ 2) x := by fun_prop

theorem diff_size {x : Coord n} (hx : x ≠ 0) : DifferentiableAt ℝ (size (n := n)) x := (diff_sq x).sqrt (sum_sq_pos hx).ne'

theorem partial_sq (i : Fin n) (x : Coord n) : coordPartial i (fun q : Coord n => ∑ j, q j ^ 2) x = 2 * x i := by
  rw [coordPartial_sum univ fun j _ => (differentiableAt_apply j x).fun_pow 2]
  have h : ∀ j, coordPartial i (fun q : Coord n => q j ^ 2) x = if i = j then deriv (fun t : ℝ => t ^ 2) (x j) else 0 := fun j => coordPartial_coord_fun (fun t : ℝ => t ^ 2) i j x
  simp [h]

theorem partial_size (i : Fin n) {x : Coord n} (hx : x ≠ 0) : coordPartial i size x = x i / size x := by
  have hs := Real.hasDerivAt_sqrt (sum_sq_pos hx).ne'
  have h := coordPartial_comp (φ := fun t : ℝ => √t) (f := fun q : Coord n => ∑ j, q j ^ 2) hs.differentiableAt (diff_sq x) i
  rw [hs.deriv, partial_sq] at h
  have h0 := (size_pos hx).ne'
  refine h.trans ?_
  show 2 * x i * (1 / (2 * size x)) = x i / size x
  field_simp

variable {f : ℝ → ℝ}

theorem diff_deriv (hf : ContDiffOn ℝ 2 f (Ioi 0)) {r : ℝ} (hr : 0 < r) : DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r := by
  have h : ContDiffAt ℝ 2 f r := hf.contDiffAt (Ioi_mem_nhds hr)
  exact ⟨h.differentiableAt (by norm_num), ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)⟩

/-- **The Laplacian of a field that is the same in all directions.** -/
theorem lap_radial (hf : ContDiffOn ℝ 2 f (Ioi 0)) {x : Coord n} (hx : x ≠ 0) :
    ∑ i, coordPartial i (coordPartial i fun y => f (size y)) x = deriv (deriv f) (size x) + (n - 1) / size x * deriv f (size x) := by
  have s0 := size_pos hx
  have near : ∀ᶠ q in 𝓝 x, q ≠ 0 := isOpen_ne.mem_nhds hx
  have one : ∀ i, coordPartial i (fun y => f (size y)) =ᶠ[𝓝 x] fun q => q i * (deriv f (size q) / size q) := fun i => near.mono fun q hq => by
    have h := coordPartial_comp (diff_deriv hf (size_pos hq)).1 (diff_size hq) i
    rw [partial_size i hq, smul_eq_mul] at h
    rw [h]; ring
  have dg : HasDerivAt (fun r => deriv f r / r) ((deriv (deriv f) (size x) * size x - deriv f (size x) * 1) / size x ^ 2) (size x) :=
    (diff_deriv hf s0).2.hasDerivAt.div (hasDerivAt_id _) s0.ne'
  have two : ∀ i, coordPartial i (coordPartial i fun y => f (size y)) x = deriv f (size x) / size x + x i ^ 2 * ((deriv (deriv f) (size x) * size x - deriv f (size x)) / size x ^ 3) := fun i => by
    rw [coordPartial_congr (one i)]
    have h1 := coordPartial_comp (φ := fun r => deriv f r / r) dg.differentiableAt (diff_size hx) i
    have h2 := coordPartial_smul (c := fun q : Coord n => q i) (f := fun q => deriv f (size q) / size q) (differentiableAt_apply i x) (dg.differentiableAt.comp x (diff_size hx)) i
    have h3 : coordPartial i (fun q : Coord n => q i) x = 1 := by rw [coordPartial_coord]; simp
    rw [h1, h3, dg.deriv, partial_size i hx] at h2
    simp only [smul_eq_mul] at h2
    rw [h2]
    have := s0.ne'
    field_simp
    ring
  simp only [two]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← size_sq, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := s0.ne'
  field_simp
  ring

/-- There is a place at every distance. -/
theorem size_single {m : ℕ} {r : ℝ} (hr : 0 < r) : size (Pi.single 0 r : Coord (m + 3)) = r ∧ (Pi.single 0 r : Coord (m + 3)) ≠ 0 := by
  constructor
  · rw [size, Finset.sum_eq_single 0 (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; norm_num) (by simp), Pi.single_eq_same, Real.sqrt_sq hr.le]
  · intro h
    have := congrFun h 0
    rw [Pi.single_eq_same] at this
    exact hr.ne' this

/-- **In space of `m + 3` dimensions the fields of one body are `a + b/r^(m+1)`, and no others.** -/
theorem radial_space (m : ℕ) (hf : ContDiffOn ℝ 2 f (Ioi 0)) :
    (∀ x : Coord (m + 3), x ≠ 0 → ∑ i, coordPartial i (coordPartial i fun y => f (size y)) x = 0) ↔ ∃ a b, ∀ r, 0 < r → f r = a + b / r ^ (m + 1) := by
  have dh : ∀ r : ℝ, 0 < r → HasDerivAt (fun r => r ^ (m + 2) * deriv f r) (r ^ (m + 2) * (deriv (deriv f) r + (m + 2) / r * deriv f r)) r := fun r hr => by
    have h := (hasDerivAt_pow (m + 2) r).mul (diff_deriv hf hr).2.hasDerivAt
    refine h.congr_deriv ?_
    have := hr.ne'
    rw [show m + 2 - 1 = m + 1 from rfl]
    push_cast
    field_simp
    ring
  have ode : (∀ x : Coord (m + 3), x ≠ 0 → ∑ i, coordPartial i (coordPartial i fun y => f (size y)) x = 0) ↔ ∀ r, 0 < r → deriv (deriv f) r + (m + 2) / r * deriv f r = 0 := by
    have e : (((m + 3 : ℕ) : ℝ) - 1) = m + 2 := by push_cast; ring
    constructor
    · intro h r hr
      obtain ⟨h1, h2⟩ := size_single (m := m) hr
      have := h _ h2
      rwa [lap_radial hf h2, h1, e] at this
    · intro h x hx
      rw [lap_radial hf hx, e]; exact h _ (size_pos hx)
  have dp : ∀ (b r : ℝ), 0 < r → HasDerivAt (fun r : ℝ => b / r ^ (m + 1)) (-((m + 1) * b / r ^ (m + 2))) r := fun b r hr => by
    have h := (hasDerivAt_const r b).div (hasDerivAt_pow (m + 1) r) (pow_ne_zero _ hr.ne')
    refine h.congr_deriv ?_
    have := hr.ne'
    rw [show m + 1 - 1 = m from rfl]
    push_cast
    field_simp
    ring
  rw [ode]
  constructor
  · intro h
    set c := (1 : ℝ) ^ (m + 2) * deriv f 1 with hc
    have hk : ∀ r : ℝ, 0 < r → r ^ (m + 2) * deriv f r = c := fun r hr =>
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (fun r hr => (dh r hr).differentiableAt.differentiableWithinAt)
        (fun r hr => by rw [(dh r hr).deriv, h r hr, mul_zero]; rfl) (show r ∈ Ioi (0 : ℝ) from hr) (Set.mem_Ioi.2 (zero_lt_one (α := ℝ)))
    have m1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have dk : ∀ r : ℝ, 0 < r → HasDerivAt (fun r => f r - -(c / (m + 1)) / r ^ (m + 1)) 0 r := fun r hr => by
      refine ((diff_deriv hf hr).1.hasDerivAt.sub (dp (-(c / (m + 1))) r hr)).congr_deriv ?_
      rw [← hk r hr]
      have := hr.ne'
      field_simp
      ring
    refine ⟨f 1 - -(c / (m + 1)) / 1 ^ (m + 1), -(c / (m + 1)), fun r hr => ?_⟩
    have := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (fun r hr => (dk r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (dk r hr).deriv) (show r ∈ Ioi (0 : ℝ) from hr) (Set.mem_Ioi.2 (zero_lt_one (α := ℝ)))
    linarith
  · rintro ⟨a, b, h⟩ r hr
    have d1 : ∀ r : ℝ, 0 < r → deriv f r = -((m + 1) * b / r ^ (m + 2)) := fun r hr => by
      have e : f =ᶠ[𝓝 r] fun r => a + b / r ^ (m + 1) := eventually_of_mem (Ioi_mem_nhds hr) h
      rw [e.deriv_eq]; exact ((dp b r hr).const_add a).deriv
    have e : (fun r => r ^ (m + 2) * deriv f r) =ᶠ[𝓝 r] fun _ => -((m + 1) * b) := eventually_of_mem (Ioi_mem_nhds hr) fun r hr => by
      have hr' : (0 : ℝ) < r := hr
      show r ^ (m + 2) * deriv f r = _
      rw [d1 r hr']; field_simp
    have z := ((dh r hr).congr_of_eventuallyEq e.symm).unique (hasDerivAt_const r _)
    exact (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ hr.ne')

end space

/-! ## 2. On the tree -/

section tree

variable {q : ℕ}

theorem near_words (f : ℕ → ℝ) : ∀ v w : List (Fin q), v ≠ w → ∃ k, wdist v w = k + 1 ∧ f (pdist v w) + ∑ a : Fin q, f (wdist (v ++ [a]) w) = f k + q * f (k + 2) := by
  intro v
  induction v with
  | nil =>
    intro w hw
    cases w with
    | nil => exact absurd rfl hw
    | cons b w =>
      refine ⟨w.length, by simp, ?_⟩
      have h : ∑ a : Fin q, f (wdist ([] ++ [a]) (b :: w)) = ∑ a : Fin q, (if a = b then f w.length else f (w.length + 2)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : a = b
        · simp [h]
        · simp only [List.nil_append, wdist_cons_cons, if_neg h, List.length_nil]
          congr 1; omega
      rw [h, sum_ite_eq_fin, pdist_nil]
      simp only [List.length_cons]
      ring
  | cons a v ih =>
    intro w hw
    cases w with
    | nil =>
      refine ⟨v.length, by simp, ?_⟩
      have h : ∑ c : Fin q, f (wdist ((a :: v) ++ [c]) []) = q * f (v.length + 2) := by simp
      rw [h, pdist_cons_nil]
    | cons b w =>
      by_cases h : a = b
      · subst h
        obtain ⟨k, h1, h2⟩ := ih w fun e => hw (by rw [e])
        exact ⟨k, by simpa using h1, by simpa [pdist_cons_cons_self] using h2⟩
      · refine ⟨v.length + (w.length + 1), by rw [wdist_cons_cons, if_neg h]; omega, ?_⟩
        have h1 : ∑ c : Fin q, f (wdist ((a :: v) ++ [c]) (b :: w)) = q * f (v.length + (w.length + 1) + 2) := by
          have h2 : ∀ c : Fin q, f (wdist ((a :: v) ++ [c]) (b :: w)) = f (v.length + (w.length + 1) + 2) := fun c => by
            simp only [List.cons_append, wdist_cons_cons, if_neg h, List.length_append, List.length_cons, List.length_nil]
            congr 1; omega
          rw [Finset.sum_congr rfl fun c _ => h2 c]; simp
        rw [h1, pdist_cons_cons_ne h]

/-- **One neighbour nearer and `q` farther**, for any function of the number of steps. -/
theorem adj_radial (f : ℕ → ℝ) {x y : Vertex q} (h : x ≠ y) : ∃ k, steps x y = k + 1 ∧ adj (fun z => f (steps z y)) x = f k + q * f (k + 2) := by
  obtain ⟨s, v⟩ := x
  obtain ⟨t, w⟩ := y
  simp only [adj, dist_parent, dist_child]
  by_cases hst : s = t
  · subst hst
    obtain ⟨k, h1, h2⟩ := near_words f v w fun e => h (by rw [e])
    exact ⟨k, by simpa [YangMills.GoldenTree.dist] using h1, by simpa using h2⟩
  · refine ⟨v.length + w.length, by simp only [YangMills.GoldenTree.dist, if_neg hst]; omega, ?_⟩
    simp only [if_neg hst, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show v.length + 1 + 1 + w.length = v.length + w.length + 2 by omega]

theorem wdist_append (w l : List (Fin q)) : wdist (w ++ l) w = l.length := by
  induction w with
  | nil => simp
  | cons a w ih => simpa using ih

/-- There is a place at every number of steps. -/
theorem exists_steps (hq : 0 < q) (y : Vertex q) (k : ℕ) : ∃ x : Vertex q, steps x y = k := by
  refine ⟨(y.1, y.2 ++ List.replicate k ⟨0, hq⟩), ?_⟩
  simp only [YangMills.GoldenTree.dist, if_true, wdist_append, List.length_replicate]

/-- **On the tree of `q + 1` neighbours the fields of one body are `a + b/q^k`, and no others.** -/
theorem radial_tree (hq : 2 ≤ q) (y : Vertex q) (F : ℕ → ℝ) :
    (∀ x, x ≠ y → ((q : ℝ) + 1) * F (steps x y) = adj (fun z => F (steps z y)) x) ↔ ∃ a b, ∀ k, F k = a + b / (q : ℝ) ^ k := by
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have q0 : (q : ℝ) ≠ 0 := by linarith
  have q1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have law : (∀ x, x ≠ y → ((q : ℝ) + 1) * F (steps x y) = adj (fun z => F (steps z y)) x) ↔ ∀ k, ((q : ℝ) + 1) * F (k + 1) = F k + q * F (k + 2) := by
    constructor
    · intro h k
      obtain ⟨x, hx⟩ := exists_steps (by omega) y (k + 1)
      have hne : x ≠ y := fun e => by rw [e, YangMills.GoldenTree.dist_self] at hx; omega
      obtain ⟨j, h1, h2⟩ := adj_radial F hne
      have hj : j = k := by omega
      have := h x hne
      rwa [h2, hx, hj] at this
    · intro h x hne
      obtain ⟨j, h1, h2⟩ := adj_radial F hne
      rw [h2, h1]; exact h j
  rw [law]
  constructor
  · intro h
    refine ⟨F 0 - (F 0 - F 1) * q / (q - 1), (F 0 - F 1) * q / (q - 1), fun k => ?_⟩
    have two : ∀ k, F k = F 0 - (F 0 - F 1) * q / (q - 1) + (F 0 - F 1) * q / (q - 1) / (q : ℝ) ^ k ∧
        F (k + 1) = F 0 - (F 0 - F 1) * q / (q - 1) + (F 0 - F 1) * q / (q - 1) / (q : ℝ) ^ (k + 1) := fun k => by
      induction k with
      | zero => constructor <;> field_simp <;> ring
      | succ k ih =>
        refine ⟨ih.2, ?_⟩
        have e : F (k + 2) = (((q : ℝ) + 1) * F (k + 1) - F k) / q := by rw [h k]; field_simp; ring
        rw [e, ih.1, ih.2]
        field_simp
        ring
    exact (two k).1
  · rintro ⟨a, b, h⟩ k
    rw [h, h, h]
    field_simp
    ring

end tree

/-! ## 3. One family -/

/-- What a step of the tree of `q` is as a factor of the distance, in `m + 3` dimensions: `q^(1/(m+1))`. -/
def stride (m q : ℕ) : ℝ := (q : ℝ) ^ (1 / ((m : ℝ) + 1))

theorem stride_pow (m q k : ℕ) : (stride m q ^ k) ^ (m + 1) = (q : ℝ) ^ k := by
  have h : stride m q ^ (m + 1) = q := by
    rw [stride, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q)]
    push_cast
    rw [one_div_mul_cancel (by positivity), Real.rpow_one]
  rw [← pow_mul, mul_comm, pow_mul, h]

theorem stride_pos (m : ℕ) {q : ℕ} (hq : 2 ≤ q) : 0 < stride m q := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < q)) _

/-- **In three dimensions a step is a factor `q` in the distance.** -/
theorem step_three (q : ℕ) : stride 0 q = q := by rw [stride]; simp

/-- **In four dimensions it is a factor `√q`.** -/
theorem step_four (q : ℕ) : stride 1 q = √q := by rw [stride, Real.sqrt_eq_rpow]; norm_num

/-- **The field of space, read step by step, is a field of the tree.** -/
theorem space_to_tree (m : ℕ) {q : ℕ} (hq : 2 ≤ q) (y : Vertex q) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (h : ∀ x : Coord (m + 3), x ≠ 0 → ∑ i, coordPartial i (coordPartial i fun y => f (size y)) x = 0) :
    ∀ x, x ≠ y → ((q : ℝ) + 1) * f (stride m q ^ steps x y) = adj (fun z => f (stride m q ^ steps z y)) x := by
  obtain ⟨a, b, e⟩ := (radial_space m hf).1 h
  exact (radial_tree hq y fun k => f (stride m q ^ k)).2 ⟨a, b, fun k => by rw [e _ (pow_pos (stride_pos m hq) k), stride_pow]⟩

/-- **Every field of the tree comes so, and from one field of space only.** -/
theorem tree_from_space (m : ℕ) {q : ℕ} (hq : 2 ≤ q) (y : Vertex q) {F : ℕ → ℝ} (h : ∀ x, x ≠ y → ((q : ℝ) + 1) * F (steps x y) = adj (fun z => F (steps z y)) x) :
    ∃ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Ioi 0) ∧ (∀ x : Coord (m + 3), x ≠ 0 → ∑ i, coordPartial i (coordPartial i fun y => f (size y)) x = 0) ∧ (∀ k, f (stride m q ^ k) = F k) ∧
      ∀ g : ℝ → ℝ, ContDiffOn ℝ 2 g (Ioi 0) → (∀ x : Coord (m + 3), x ≠ 0 → ∑ i, coordPartial i (coordPartial i fun y => g (size y)) x = 0) → (∀ k, g (stride m q ^ k) = F k) →
        ∀ r, 0 < r → g r = f r := by
  obtain ⟨a, b, e⟩ := (radial_tree hq y F).1 h
  have hf : ContDiffOn ℝ 2 (fun r : ℝ => a + b / r ^ (m + 1)) (Ioi 0) := fun r hr =>
    (contDiffAt_const.add (contDiffAt_const.div (contDiffAt_id.pow _) (pow_ne_zero _ (ne_of_gt hr)))).contDiffWithinAt
  refine ⟨_, hf, (radial_space m hf).2 ⟨a, b, fun _ _ => rfl⟩, fun k => by rw [stride_pow, e], fun g hg hg1 hg2 r hr => ?_⟩
  obtain ⟨a', b', e'⟩ := (radial_space m hg).1 hg1
  have q2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have k0 := hg2 0
  have k1 := hg2 1
  rw [e' _ (pow_pos (stride_pos m hq) _), stride_pow, e] at k0 k1
  rw [pow_zero, div_one, div_one] at k0
  rw [pow_one] at k1
  have q0 : (q : ℝ) ≠ 0 := by linarith
  have hb : b' = b := by
    have h1 : (b' - b) * (q - 1) = 0 := by field_simp at k1; linear_combination q * k0 - k1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right (by linarith))
  have ha : a' = a := by rw [hb] at k0; linarith
  rw [e' r hr, ha, hb]

/-- **One fall, three fields of the tree's own**: Newton's point mass in three dimensions at the distance `q^k`, the charge of the Euler factor in four at the distance `√q^k`, and the photon's kernel on the tree of `q` after `k` steps. -/
theorem one_fall {q : ℕ} (k : ℕ) {x : Coord 3} (hx : Linearised.radius x = (q : ℝ) ^ k) {z : Coord 4} (hz : size z = √(q : ℝ) ^ k) {v y : Vertex q} (hv : steps v y = k) :
    Linearised.pointMass (-1) x = 1 / (q : ℝ) ^ k ∧ RH.SphereWaves.charge (z + Pi.single 0 1) = 1 / (q : ℝ) ^ k ∧ photonKernel q v y = (q : ℝ) / ((q : ℝ) ^ 2 - 1) * (1 / (q : ℝ) ^ k) := by
  refine ⟨by rw [Linearised.pointMass, hx, neg_neg], ?_, by rw [photonKernel, kernel, hv, inv_pow, one_div]⟩
  have h1 : RH.SphereWaves.toOne (z + Pi.single 0 1) = size z ^ 2 := by
    rw [size_sq, Fin.sum_univ_four]
    simp [RH.SphereWaves.toOne]
  rw [RH.SphereWaves.charge, h1, hz, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg q), one_div]

end RH.NightSpace.RadialField

#print axioms RH.NightSpace.RadialField.lap_radial
#print axioms RH.NightSpace.RadialField.radial_space
#print axioms RH.NightSpace.RadialField.adj_radial
#print axioms RH.NightSpace.RadialField.radial_tree
#print axioms RH.NightSpace.RadialField.step_three
#print axioms RH.NightSpace.RadialField.step_four
#print axioms RH.NightSpace.RadialField.space_to_tree
#print axioms RH.NightSpace.RadialField.tree_from_space
#print axioms RH.NightSpace.RadialField.one_fall
