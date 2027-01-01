import Vendor.Whole.Dec30.ShannonGravity.RingHold

/-!
# Two horizons hold the turns, for every number of turns and so for every prime

Tom, 2026-12-30: "spacetime is tiny blackholes", "yes the spring are the spin axis myers perry blackhole", "prove it for all primes".

A mirror, or any other relabelling, can leave one shape where it is. It cannot leave two (**`fix_two`**). So let each point of the ring be a small hole with its two horizons: two shapes `z`, `w` at the distance `c`, with a spring from each to
the same one of the next point, and one relabelling for both. Each spring still takes the cheapest image of its neighbour, over all the relabellings; no mark is put in and no link is held.

* `holeE c ℓ y`: the energy: at each point the least over all `s` of `d(z, s z')² + d(w, s w')²`, and `(d(z, w) − c)²` to keep the horizons apart.
* **`spread`**: along the golden line every change but `1` moves the two horizons by at least `η > 0` together, one `η` for the whole line.
* **`price`**: a ring that costs less than the golden ring plus `δ` has every spring at its own image, strictly. `δ` depends on the springs to a turn and on `c`, and **not on the number of turns**.
* **`turns_held_every`**: with enough springs to a turn, for **every** `r ≥ 1` the golden ring with `r` turns is a local minimum at `2 (2r log φ)²/N > 0`; and on any path from it on which the energy stays below that plus `δ`, it never goes under it.
* **`turns_held_prime`**: so for every prime number of turns, with one `δ` for all of them.
* **`horizon_gap`**: the distance of the two horizons of a hole is `log(A₊/A₋)`, positive below full spin. At full spin it is `0`, the two are one shape, and one mirror undoes all the turns (`RingAllFluxes.collapse`).

**What it teaches.** What holds the turns is that a hole has two horizons. While they are apart no change is free, and to undo the turns, however many, one must pay the same price. When they meet nothing holds.

**Used by name.** `line`, `half_line`, `goldRing_link` (`RingHold`), `cosh_golden`, `cosh_turns`, `unroll` (`RingFlux`), `finite_meet` (`BilliardBound`), `half_loop_cost`.

**Triviality check.** `fix_two` is that an isometry that is not a reflection is fixed by two points, and that the golden line is no mirror line (`5 d² = 1` has no whole solution). `spread` adds that relabellings do not accumulate. The work is in `price`,
which has to be uniform in the number of turns.

What is not here: a value for the least number of springs to a turn, or for `δ` (they are shown to exist); a preference for prime numbers of turns over others, or for one prime: the theorem holds for every `r ≥ 1`; that a point of space is a hole; and why the
two horizons should lie along the golden line, which is where the ring costs least.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.RingPair

open Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw.UnfoldedLattice RH.FluxSum RH.RingHold
open RH.RingFlux (half golden golden_pow half_sq cosh_golden cosh_turns half_moves unroll unroll_zero unroll_last snoc_rot dist_le_sum exists_gl half_loop_cost)
open RH.GravityLaw.HoleTable (gl rho_gl gl_val)
open scoped Topology

variable {n : ℕ}

/-! ## 1. No change leaves two shapes of the golden line in place -/

theorem line_inj {s t : ℝ} (h : line s = line t) : s = t := by
  have := dist_line s t
  rw [h, dist_self] at this
  exact sub_eq_zero.1 (abs_eq_zero.1 this.symm)

theorem line_re_ne {s t : ℝ} (h : s ≠ t) : (line s).re ≠ (line t).re := fun h1 => by
  have a := line_on s
  have b := line_on t
  rw [h1] at a
  have h2 : (line s).im ^ 2 = (line t).im ^ 2 := by linarith
  have h3 : (line s).im = (line t).im := (pow_left_inj₀ (line s).im_pos.le (line t).im_pos.le two_ne_zero).1 h2
  exact h (line_inj (UpperHalfPlane.ext_re_im h1 h3))

/-- **No change leaves two shapes in place**, but the change that is none. -/
theorem fix_two {g : W} {z w : ℍ} (hz : z.re ^ 2 + z.im ^ 2 = z.re + 1) (hw : w.re ^ 2 + w.im ^ 2 = w.re + 1) (hne : z.re ≠ w.re) (h1 : g • z = z) (h2 : g • w = w) : g = 1 := by
  obtain ⟨A, hA⟩ := g.2
  have hg : ∀ x : ℍ, g • x = rho A x := fun x => by rw [W_smul, ← hA]
  rw [hg] at h1 h2
  have hx : z.re - w.re ≠ 0 := sub_ne_zero.2 hne
  have two : ∀ {p q : ℝ}, p * z.re + q = 0 → p * w.re + q = 0 → p = 0 ∧ q = 0 := fun {p q} e1 e2 => by
    have e3 : p * (z.re - w.re) = 0 := by linear_combination e1 - e2
    have e4 : p = 0 := (mul_eq_zero.1 e3).resolve_right hx
    exact ⟨e4, by rw [e4] at e1; linarith⟩
  have five : ∀ {c d : ℤ}, c ^ 2 + 2 * c * d = 0 → c ^ 2 + d ^ 2 = 1 → c = 0 := fun {c d} e1 e2 => by
    have e3 : c * (c + 2 * d) = 0 := by linear_combination e1
    rcases mul_eq_zero.1 e3 with h | h
    · exact h
    · exfalso
      have e4 : c = -2 * d := by linarith
      rw [e4] at e2
      have e5 : 5 * (d * d) = 1 := by linear_combination e2
      omega
  rcases det_cases A with hd | hd
  · obtain ⟨a, b, c, d, h, rfl⟩ := exists_gl hd
    have key : ∀ {x : ℍ}, x.re ^ 2 + x.im ^ 2 = x.re + 1 → rho (gl a b c d h) x = x → ((c : ℝ) ^ 2 + 2 * c * d) * x.re + ((c : ℝ) ^ 2 + d ^ 2 - 1) = 0 ∧ ((a : ℝ) * c + a * d + b * c - 1) * x.re + (a * c + b * d) = 0 := fun {x} hx1 hx2 => by
      obtain ⟨-, e2, e3, -⟩ := rho_gl h x
      rw [hx2] at e2 e3
      have e4 : ((c : ℝ) * x.re + d) ^ 2 + (c * x.im) ^ 2 = 1 := mul_left_cancel₀ x.im_pos.ne' (by rw [e2, mul_one])
      rw [e4, mul_one] at e3
      exact ⟨by linear_combination e4 - (c : ℝ) ^ 2 * hx1, by linear_combination -e3 - (a : ℝ) * c * hx1⟩
    obtain ⟨p1, p2⟩ := key hz h1
    obtain ⟨q1, q2⟩ := key hw h2
    obtain ⟨c1, c2⟩ := two p1 q1
    obtain ⟨-, c4⟩ := two p2 q2
    have hc : c = 0 := five (d := d) (by exact_mod_cast c1) (by have : (c : ℝ) ^ 2 + d ^ 2 = 1 := by linarith
                                                            exact_mod_cast this)
    subst hc
    have hd2 : d * d = 1 := by
      have : (d : ℝ) * d = 1 := by push_cast at c2; linear_combination c2
      exact_mod_cast this
    have hb : b = 0 := by
      have h4 : b * d = 0 := by
        have : (b : ℝ) * d = 0 := by push_cast at c4; linear_combination c4
        exact_mod_cast this
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact h5
      · rw [h5] at hd2; norm_num at hd2
    subst hb
    have had : a = d := by
      have h4 : a * d = 1 := by linarith
      calc a = a * (d * d) := by rw [hd2, mul_one]
        _ = a * d * d := by ring
        _ = d := by rw [h4, one_mul]
    have h6 := one_of_trivial h had
    exact Subtype.ext (hA.symm.trans (congrArg Subtype.val h6))
  · exfalso
    have hJ : ∀ x : ℍ, rho A x = J • rho (JZ * A) x := fun x => by rw [rho_of_det_neg hd, rho_of_det_one (det_JZ_mul' hd)]
    obtain ⟨a, b, c, d, h, e⟩ := exists_gl (det_JZ_mul' hd)
    rw [hJ, e] at h1 h2
    have key : ∀ {x : ℍ}, x.re ^ 2 + x.im ^ 2 = x.re + 1 → J • rho (gl a b c d h) x = x → ((c : ℝ) ^ 2 + 2 * c * d) * x.re + ((c : ℝ) ^ 2 + d ^ 2 - 1) = 0 ∧ ((a : ℝ) * c + a * d + b * c + 1) * x.re + (a * c + b * d) = 0 := fun {x} hx1 hx2 => by
      obtain ⟨-, e2, e3, -⟩ := rho_gl h x
      have r1 := congrArg UpperHalfPlane.re hx2
      have r2 := congrArg UpperHalfPlane.im hx2
      rw [J_re] at r1
      rw [J_im] at r2
      rw [r2] at e2
      have r3 : (rho (gl a b c d h) x).re = -x.re := by linarith
      rw [r3] at e3
      have e4 : ((c : ℝ) * x.re + d) ^ 2 + (c * x.im) ^ 2 = 1 := mul_left_cancel₀ x.im_pos.ne' (by rw [e2, mul_one])
      rw [e4, mul_one] at e3
      exact ⟨by linear_combination e4 - (c : ℝ) ^ 2 * hx1, by linear_combination -e3 - (a : ℝ) * c * hx1⟩
    obtain ⟨p1, p2⟩ := key hz h1
    obtain ⟨q1, q2⟩ := key hw h2
    obtain ⟨c1, c2⟩ := two p1 q1
    obtain ⟨c3, -⟩ := two p2 q2
    have hc : c = 0 := five (d := d) (by exact_mod_cast c1) (by have : (c : ℝ) ^ 2 + d ^ 2 = 1 := by linarith
                                                            exact_mod_cast this)
    subst hc
    have h4 : (a : ℝ) * d = 1 := by have : a * d = 1 := by linarith
                                    exact_mod_cast this
    push_cast at c3
    linarith

/-! ## 2. One bound for the whole golden line -/

theorem line_isometry : Isometry line := Isometry.of_dist_eq fun s t => by rw [dist_line, Real.dist_eq]

theorem half_zpow_line (k : ℤ) (s : ℝ) : half ^ k • line s = line (s + k * (2 * Real.log Real.goldenRatio)) := by
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, half_pow_line]
    congr 1
    push_cast
    ring
  | negSucc m =>
    rw [zpow_negSucc, inv_smul_eq_iff, half_pow_line]
    congr 1
    push_cast
    ring

/-- What a change moves the two horizons by, together. -/
def move (c : ℝ) (g : W) (u : ℝ) : ℝ := dist (line u) (g • line u) + dist (line (u + c)) (g • line (u + c))

theorem move_continuous (c : ℝ) (g : W) : Continuous (move c g) := by
  have h1 := line_isometry.continuous
  have h2 : Continuous fun u : ℝ => line (u + c) := h1.comp (continuous_id.add continuous_const)
  exact (h1.dist ((continuous_const_smul g).comp h1)).add (h2.dist ((continuous_const_smul g).comp h2))

theorem move_pos {c : ℝ} (hc : 0 < c) {g : W} (hg : g ≠ 1) (u : ℝ) : 0 < move c g u := by
  refine lt_of_le_of_ne (add_nonneg dist_nonneg dist_nonneg) fun h => hg ?_
  have h1 : dist (line u) (g • line u) = 0 := by
    have a := dist_nonneg (x := line u) (y := g • line u)
    have b := dist_nonneg (x := line (u + c)) (y := g • line (u + c))
    unfold move at h
    linarith
  have h2 : dist (line (u + c)) (g • line (u + c)) = 0 := by unfold move at h; linarith
  exact fix_two (line_on u) (line_on (u + c)) (line_re_ne (by linarith)) (dist_eq_zero.1 h1).symm (dist_eq_zero.1 h2).symm

/-- **Along the whole golden line every change but none moves the two horizons by at least one `η > 0` together.** -/
theorem spread {c : ℝ} (hc : 0 < c) : ∃ η : ℝ, 0 < η ∧ ∀ g : W, g ≠ 1 → ∀ u, η ≤ move c g u := by
  set T := 2 * Real.log Real.goldenRatio with hT
  have hT0 : 0 < T := mul_pos two_pos (Real.log_pos Real.one_lt_goldenRatio)
  have hF : {g : W | ∃ z ∈ Metric.closedBall (line 0) T, g • z ∈ Metric.closedBall (line 0) (T + 1)}.Finite := finite_meet (isCompact_closedBall _ _) (isCompact_closedBall _ _)
  have h1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ g ∈ {g : W | ∃ z ∈ Metric.closedBall (line 0) T, g • z ∈ Metric.closedBall (line 0) (T + 1)}, g ≠ 1 → ∀ u ∈ Icc 0 T, η ≤ move c g u := by
    rw [eventually_all_finite hF]
    intro g _
    by_cases hg : g = 1
    · exact Eventually.of_forall fun _ h => absurd hg h
    · obtain ⟨u₀, -, hu₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMinOn ⟨0, le_rfl, hT0.le⟩ (move_continuous c g).continuousOn
      have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ move c g u₀ := (eventually_le_nhds (move_pos hc hg u₀)).filter_mono nhdsWithin_le_nhds
      filter_upwards [h2] with η hη _ u hu
      exact hη.trans (hu₀ hu)
  have h3 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ 1 := (eventually_le_nhds one_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, ⟨h4, h5⟩, h6⟩ := ((h1.and h3).and (self_mem_nhdsWithin : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioi 0)).exists
  have base : ∀ g : W, g ≠ 1 → ∀ u ∈ Icc 0 T, η ≤ move c g u := fun g hg u hu => by
    by_cases hgF : g ∈ {g : W | ∃ z ∈ Metric.closedBall (line 0) T, g • z ∈ Metric.closedBall (line 0) (T + 1)}
    · exact h4 g hgF hg u hu
    · have a1 : line u ∈ Metric.closedBall (line 0) T := by
        rw [Metric.mem_closedBall, dist_line, sub_zero, abs_of_nonneg hu.1]; exact hu.2
      have a2 : ¬ dist (g • line u) (line 0) ≤ T + 1 := fun h => hgF ⟨_, a1, h⟩
      have a3 := dist_triangle (g • line u) (line u) (line 0)
      rw [Metric.mem_closedBall] at a1
      rw [dist_comm (g • line u) (line u)] at a3
      have a4 := dist_nonneg (x := line (u + c)) (y := g • line (u + c))
      unfold move
      linarith [not_le.1 a2]
  refine ⟨η, h6, fun g hg u => ?_⟩
  set k : ℤ := ⌊u / T⌋ with hk
  have b1 : (k : ℝ) * T ≤ u := by have := Int.floor_le (u / T); rwa [le_div_iff₀ hT0] at this
  have b2 : u < (k + 1) * T := by have := Int.lt_floor_add_one (u / T); rwa [div_lt_iff₀ hT0] at this
  have b3 : ∀ x, line (x + k * T) = half ^ k • line x := fun x => (half_zpow_line k x).symm
  have b4 : (half ^ k)⁻¹ * g * half ^ k ≠ 1 := fun h => hg (by
    have : g = half ^ k * ((half ^ k)⁻¹ * g * half ^ k) * (half ^ k)⁻¹ := by group
    rw [this, h]; group)
  have b5 := base _ b4 (u - k * T) ⟨by linarith, by linarith⟩
  have b6 : ∀ x, dist (line (x + k * T)) (g • line (x + k * T)) = dist (line x) (((half ^ k)⁻¹ * g * half ^ k) • line x) := fun x => by
    rw [b3, ← dist_smul (half ^ k)⁻¹, inv_smul_smul, mul_smul, mul_smul]
  have b7 : move c g u = move c ((half ^ k)⁻¹ * g * half ^ k) (u - k * T) := by
    unfold move
    rw [← b6, ← b6]
    congr 3 <;> ring_nf
  rw [b7]
  exact b5

/-! ## 3. The ring of holes -/

/-- What the two springs from the point `i` cost with the change `s` in their link. -/
def cost (ℓ : Fin (n + 1) → W) (y : Fin (n + 1) → ℍ × ℍ) (i : Fin (n + 1)) (s : W) : ℝ :=
  dist (y i).1 (s • ℓ i • (y (finRotate (n + 1) i)).1) ^ 2 + dist (y i).2 (s • ℓ i • (y (finRotate (n + 1) i)).2) ^ 2

/-- **The energy of the ring of holes**: each spring takes the cheapest image of its neighbour, one relabelling for both horizons, and the horizons of a point are kept at the distance `c`. -/
def holeE (c : ℝ) (ℓ : Fin (n + 1) → W) (y : Fin (n + 1) → ℍ × ℍ) : ℝ := ∑ i, ((⨅ s : W, cost ℓ y i s) + (dist (y i).1 (y i).2 - c) ^ 2)

/-- The same with every spring at its own image. -/
def heldE (c : ℝ) (ℓ : Fin (n + 1) → W) (y : Fin (n + 1) → ℍ × ℍ) : ℝ :=
  couplingLink ℓ (fun i => (y i).1) + couplingLink ℓ (fun i => (y i).2) + ∑ i, (dist (y i).1 (y i).2 - c) ^ 2

theorem heldE_eq (c : ℝ) (ℓ : Fin (n + 1) → W) (y : Fin (n + 1) → ℍ × ℍ) : heldE c ℓ y = ∑ i, (cost ℓ y i 1 + (dist (y i).1 (y i).2 - c) ^ 2) := by
  rw [heldE, couplingLink, couplingLink, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cost, one_smul, one_smul]

/-- Every spring is at its cheapest image. -/
def Best (ℓ : Fin (n + 1) → W) (y : Fin (n + 1) → ℍ × ℍ) : Prop := ∀ i s, cost ℓ y i 1 ≤ cost ℓ y i s

theorem Best.energy {c : ℝ} {ℓ : Fin (n + 1) → W} {y : Fin (n + 1) → ℍ × ℍ} (h : Best ℓ y) : holeE c ℓ y = heldE c ℓ y := by
  rw [heldE_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  exact le_antisymm (ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; unfold cost; positivity⟩ 1) (le_ciInf (h i))

/-- The two horizons at the end of each spring are near the golden line, `c` apart, and the springs are short: `η` more than covers both. -/
def Near (c η : ℝ) (ℓ : Fin (n + 1) → W) (y : Fin (n + 1) → ℍ × ℍ) : Prop := ∀ i, ∃ u : ℝ,
  (2 * dist (ℓ i • (y (finRotate (n + 1) i)).1) (line u) + 2 * dist (ℓ i • (y (finRotate (n + 1) i)).2) (line (u + c)) +
    3 * (dist (y i).1 (ℓ i • (y (finRotate (n + 1) i)).1) + dist (y i).2 (ℓ i • (y (finRotate (n + 1) i)).2)) < η) ∨
  (2 * dist (ℓ i • (y (finRotate (n + 1) i)).2) (line u) + 2 * dist (ℓ i • (y (finRotate (n + 1) i)).1) (line (u + c)) +
    3 * (dist (y i).1 (ℓ i • (y (finRotate (n + 1) i)).1) + dist (y i).2 (ℓ i • (y (finRotate (n + 1) i)).2)) < η)

theorem far_enough {η a b p q P Q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) (h1 : P ≤ a + p) (h2 : Q ≤ b + q) (h3 : 4 * (a + b) - (a + b) ≤ η) (h4 : η ≤ P + Q) : a ^ 2 + b ^ 2 ≤ p ^ 2 + q ^ 2 := by
  have h5 : 2 * (a + b) ≤ p + q := by linarith
  have h6 : (2 * (a + b)) ^ 2 ≤ (p + q) ^ 2 := pow_le_pow_left₀ (by linarith) h5 2
  nlinarith [sq_nonneg (p - q), mul_nonneg ha hb]

/-- **Near the golden line every spring is at its cheapest image.** -/
theorem Near.best {c η : ℝ} (hη : ∀ g : W, g ≠ 1 → ∀ u, η ≤ move c g u) {ℓ : Fin (n + 1) → W} {y : Fin (n + 1) → ℍ × ℍ} (h : Near c η ℓ y) : Best ℓ y := fun i s => by
  by_cases hs : s = 1
  · rw [hs]
  · unfold cost
    rw [one_smul, one_smul]
    set Z := ℓ i • (y (finRotate (n + 1) i)).1
    set V := ℓ i • (y (finRotate (n + 1) i)).2
    have t1 : dist Z (s • Z) ≤ dist (y i).1 Z + dist (y i).1 (s • Z) := by rw [dist_comm (y i).1 Z]; exact dist_triangle _ _ _
    have t2 : dist V (s • V) ≤ dist (y i).2 V + dist (y i).2 (s • V) := by rw [dist_comm (y i).2 V]; exact dist_triangle _ _ _
    have far : ∀ (X : ℍ) (v : ℝ), dist (line v) (s • line v) ≤ 2 * dist X (line v) + dist X (s • X) := fun X v => by
      have e1 := dist_triangle (line v) X (s • line v)
      have e2 := dist_triangle X (s • X) (s • line v)
      rw [dist_smul] at e2
      rw [dist_comm (line v) X] at e1
      linarith
    obtain ⟨u, hu | hu⟩ := h i
    · have f1 := far Z u
      have f2 := far V (u + c)
      have f3 := hη s hs u
      unfold move at f3
      refine far_enough (η := 3 * (dist (y i).1 Z + dist (y i).2 V)) dist_nonneg dist_nonneg dist_nonneg dist_nonneg t1 t2 (by linarith) (by linarith)
    · have f1 := far V u
      have f2 := far Z (u + c)
      have f3 := hη s hs u
      unfold move at f3
      refine far_enough (η := 3 * (dist (y i).1 Z + dist (y i).2 V)) dist_nonneg dist_nonneg dist_nonneg dist_nonneg t1 t2 (by linarith) (by linarith)

theorem cont_one (ℓ : Fin (n + 1) → W) (i : Fin (n + 1)) : (Continuous fun y : Fin (n + 1) → ℍ × ℍ => (y i).1) ∧ (Continuous fun y : Fin (n + 1) → ℍ × ℍ => (y i).2) ∧
    (Continuous fun y : Fin (n + 1) → ℍ × ℍ => ℓ i • (y (finRotate (n + 1) i)).1) ∧ (Continuous fun y : Fin (n + 1) → ℍ × ℍ => ℓ i • (y (finRotate (n + 1) i)).2) :=
  ⟨continuous_fst.comp (continuous_apply i), continuous_snd.comp (continuous_apply i), (continuous_const_smul _).comp (continuous_fst.comp (continuous_apply _)),
    (continuous_const_smul _).comp (continuous_snd.comp (continuous_apply _))⟩

theorem near_open (c η : ℝ) (ℓ : Fin (n + 1) → W) : IsOpen {y | Near c η ℓ y} := by
  rw [isOpen_iff_eventually]
  intro y hy
  refine eventually_all.2 fun i => ?_
  obtain ⟨c1, c2, c3, c4⟩ := cont_one ℓ i
  have c5 := continuous_const (y := (3 : ℝ)).mul ((c1.dist c3).add (c2.dist c4))
  obtain ⟨u, hu | hu⟩ := hy i
  · have h1 := (((continuous_const (y := (2 : ℝ))).mul (c3.dist (continuous_const (y := line u)))).add ((continuous_const (y := (2 : ℝ))).mul (c4.dist (continuous_const (y := line (u + c)))))).add c5
    filter_upwards [h1.continuousAt.eventually_lt continuousAt_const hu] with y' hy'
    exact ⟨u, Or.inl hy'⟩
  · have h1 := (((continuous_const (y := (2 : ℝ))).mul (c4.dist (continuous_const (y := line u)))).add ((continuous_const (y := (2 : ℝ))).mul (c3.dist (continuous_const (y := line (u + c)))))).add c5
    filter_upwards [h1.continuousAt.eventually_lt continuousAt_const hu] with y' hy'
    exact ⟨u, Or.inr hy'⟩

theorem best_closed (ℓ : Fin (n + 1) → W) : IsClosed {y | Best ℓ y} := by
  have e : {y | Best ℓ y} = ⋂ i, ⋂ s, {y | cost ℓ y i 1 ≤ cost ℓ y i s} := by ext y; simp [Best]
  rw [e]
  refine isClosed_iInter fun i => isClosed_iInter fun s => ?_
  obtain ⟨c1, c2, c3, c4⟩ := cont_one ℓ i
  have h : ∀ t : W, Continuous fun y : Fin (n + 1) → ℍ × ℍ => cost ℓ y i t := fun t =>
    ((c1.dist ((continuous_const_smul t).comp c3)).pow 2).add ((c2.dist ((continuous_const_smul t).comp c4)).pow 2)
  exact isClosed_le (h 1) (h s)

/-! ## 4. The golden ring of holes -/

/-- The golden ring of holes: the two horizons of each point on the golden line, `c` apart. -/
def goldPair (n r : ℕ) (c : ℝ) (i : Fin (n + 1)) : ℍ × ℍ := (line (place n r i), line (place n r i + c))

theorem goldPair_link (n r : ℕ) (c : ℝ) (i : Fin (n + 1)) : close n (half ^ r) i • line (place n r (finRotate (n + 1) i) + c) = line (place n r i + 2 * r * Real.log Real.goldenRatio / (n + 1) + c) := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ x, close n (half ^ r) i • line x = line (x + t) := by
    by_cases h : (i : ℕ) = 0
    · have : i = 0 := Fin.ext h
      subst this
      exact ⟨2 * r * Real.log Real.goldenRatio, fun x => half_pow_line r x⟩
    · exact ⟨0, fun x => by rw [close_ne _ h, one_smul, add_zero]⟩
  have h1 := goldRing_link n r i
  rw [goldRing, ht] at h1
  have h2 := line_inj h1
  rw [ht, ← h2]
  congr 1
  ring

theorem goldPair_held (n r : ℕ) {c : ℝ} (hc : 0 < c) : heldE c (close n (half ^ r)) (goldPair n r c) = 2 * ((2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1)) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have h1 : couplingLink (close n (half ^ r)) (fun i => (goldPair n r c i).1) = (2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1) := goldRing_energy n r
  have h2 : couplingLink (close n (half ^ r)) (fun i => (goldPair n r c i).2) = (2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1) := by
    have e : ∀ i, dist (line (place n r i + c)) (close n (half ^ r) i • line (place n r (finRotate (n + 1) i) + c)) ^ 2 = (2 * r * Real.log Real.goldenRatio / (n + 1)) ^ 2 := fun i => by
      rw [goldPair_link, dist_line, sq_abs]; ring
    show ∑ i, dist (line (place n r i + c)) (close n (half ^ r) i • line (place n r (finRotate (n + 1) i) + c)) ^ 2 = _
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have h3 : ∑ i, (dist (goldPair n r c i).1 (goldPair n r c i).2 - c) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by
    show (dist (line (place n r i)) (line (place n r i + c)) - c) ^ 2 = 0
    rw [dist_line, sub_add_cancel_left, abs_neg, abs_of_pos hc, sub_self]; norm_num
  rw [heldE, h1, h2, h3]
  ring

theorem goldPair_near (n r : ℕ) {c η : ℝ} (h : 6 * (2 * r * Real.log Real.goldenRatio / (n + 1)) < η) : Near c η (close n (half ^ r)) (goldPair n r c) := fun i => by
  have hL := Real.log_pos Real.one_lt_goldenRatio
  refine ⟨place n r i + 2 * r * Real.log Real.goldenRatio / (n + 1), Or.inl ?_⟩
  have e1 : close n (half ^ r) i • (goldPair n r c (finRotate (n + 1) i)).1 = line (place n r i + 2 * r * Real.log Real.goldenRatio / (n + 1)) := goldRing_link n r i
  have e2 : close n (half ^ r) i • (goldPair n r c (finRotate (n + 1) i)).2 = line (place n r i + 2 * r * Real.log Real.goldenRatio / (n + 1) + c) := goldPair_link n r c i
  rw [e1, e2, dist_self, dist_self]
  show 2 * 0 + 2 * 0 + 3 * (dist (line (place n r i)) _ + dist (line (place n r i + c)) _) < η
  have hh : 0 ≤ 2 * r * Real.log Real.goldenRatio / ((n : ℝ) + 1) := by positivity
  rw [dist_line, dist_line, sub_add_cancel_left, abs_neg, abs_of_nonneg hh, show place n r i + c - (place n r i + 2 * r * Real.log Real.goldenRatio / (n + 1) + c) = -(2 * r * Real.log Real.goldenRatio / (n + 1)) by ring, abs_neg, abs_of_nonneg hh]
  linarith

/-- With the springs at their own images no ring of holes costs less than the golden one. -/
theorem heldE_ge (c : ℝ) (r : ℕ) (y : Fin (n + 1) → ℍ × ℍ) : 2 * ((2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1)) ≤ heldE c (close n (half ^ r)) y := by
  have h1 := (half_loop_cost (ℓ := close n (half ^ r)) (flux_close _)).2 ⟨fun i => (y i).1, rfl⟩
  have h2 := (half_loop_cost (ℓ := close n (half ^ r)) (flux_close _)).2 ⟨fun i => (y i).2, rfl⟩
  have h3 : 0 ≤ ∑ i, (dist (y i).1 (y i).2 - c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold heldE
  linarith

/-! ## 5. A ring that costs little more than the golden one is near the golden line -/

theorem unroll_step (ℓ : Fin (n + 1) → W) (z : Fin (n + 1) → ℍ) (i : Fin (n + 1)) : dist (unroll ℓ z i.castSucc) (unroll ℓ z i.succ) = dist (z i) (ℓ i • z (finRotate (n + 1) i)) := by
  rw [unroll, unroll, Fin.partialProd_succ, Fin.snoc_castSucc, snoc_rot, mul_smul, dist_smul]

theorem partialProd_one (m : ℕ) (j : Fin (m + 1)) : Fin.partialProd (fun _ : Fin m => (1 : W)) j = 1 := by
  induction j using Fin.induction with
  | zero => exact Fin.partialProd_zero _
  | succ i ih => rw [Fin.partialProd_succ, ih, one_mul]

theorem unroll_close (g : W) (z : Fin (n + 1) → ℍ) {j : Fin (n + 1)} (hj : (j : ℕ) ≠ 0) : unroll (close n g) z j.castSucc = g • z j := by
  rw [unroll, Fin.snoc_castSucc]
  congr 1
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (fun h0 : j = 0 => hj (by rw [h0]; rfl))
  rw [← Fin.succ_castSucc, Fin.partialProd_succ']
  show g * Fin.partialProd (Fin.tail (Fin.cons g fun _ : Fin n => (1 : W))) k.castSucc = g
  rw [Fin.tail_cons, partialProd_one, mul_one]

/-- **From every point, going round is no shorter than what the flux moves that point by.** -/
theorem round_ge (g : W) (z : Fin (n + 1) → ℍ) (j : Fin (n + 1)) : dist (z j) (g • z j) ≤ ∑ i, dist (z i) (close n g i • z (finRotate (n + 1) i)) := by
  let f : ℕ → ℍ := fun k => if h : k < n + 2 then unroll (close n g) z ⟨k, h⟩ else UpperHalfPlane.I
  have f0 : f 0 = z 0 := by simp only [f]; rw [dif_pos (by omega)]; exact unroll_zero _ _
  have f1 : f (n + 1) = g • z 0 := by
    simp only [f]; rw [dif_pos (by omega)]
    have := unroll_last (close n g) z
    rwa [flux_close] at this
  have hs : ∑ k ∈ Finset.range (n + 1), dist (f k) (f (k + 1)) = ∑ i, dist (z i) (close n g i • z (finRotate (n + 1) i)) := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← unroll_step]
    simp only [f]
    rw [dif_pos (by omega), dif_pos (by omega)]
    rfl
  rw [← hs]
  by_cases hj : (j : ℕ) = 0
  · have h0 : j = 0 := Fin.ext hj
    rw [h0, ← f0, ← show f (n + 1) = g • f 0 by rw [f1, f0]]
    exact dist_le_range_sum_dist f (n + 1)
  · have fj : f j = g • z j := by
      simp only [f]; rw [dif_pos (by omega)]
      exact unroll_close g z hj
    have h1 := dist_le_Ico_sum_dist f (Nat.zero_le (j : ℕ))
    have h2 := dist_le_Ico_sum_dist f (show (j : ℕ) ≤ n + 1 by omega)
    have h3 : ∑ k ∈ Finset.range (n + 1), dist (f k) (f (k + 1)) = ∑ k ∈ Finset.Ico 0 (j : ℕ), dist (f k) (f (k + 1)) + ∑ k ∈ Finset.Ico (j : ℕ) (n + 1), dist (f k) (f (k + 1)) := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)]
    have h4 := dist_triangle (g • z j) (g • z 0) (g • g • z j)
    rw [dist_smul, dist_smul, dist_smul] at h4
    rw [f0, fj] at h1
    rw [fj, f1, dist_smul] at h2
    rw [h3]
    linarith

/-- How far a shape is from the golden line, squared and up to a factor. -/
def off (z : ℍ) : ℝ := ((z.re ^ 2 + z.im ^ 2 - z.re - 1) / z.im) ^ 2

/-- **A shape has a foot on the golden line.** -/
theorem exists_foot (z : ℍ) : ∃ u, Real.sinh (dist z (line u)) ^ 2 = off z / 5 := by
  have hy := z.im_pos
  have h5 : (0 : ℝ) < √5 := by positivity
  set X := z.re - 1 / 2 with hX
  set P := z.re ^ 2 + z.im ^ 2 - z.re - 1 with hP
  have hQ : 0 < P ^ 2 + 5 * z.im ^ 2 := by positivity
  set k := √(P ^ 2 + 5 * z.im ^ 2) with hk
  have hk0 : 0 < k := Real.sqrt_pos.2 hQ
  have hk2 : k ^ 2 = P ^ 2 + 5 * z.im ^ 2 := Real.sq_sqrt hQ.le
  have hM : 0 < P + 5 / 2 := by
    have : P + 5 / 2 = X ^ 2 + z.im ^ 2 + 5 / 4 := by rw [hP, hX]; ring
    rw [this]; positivity
  have hs : √(5 : ℝ) ^ 2 = 5 := sq5
  refine ⟨Real.arsinh (√5 * X / k), ?_⟩
  have hc : Real.cosh (Real.arsinh (√5 * X / k)) = (P + 5 / 2) / k := by
    rw [Real.cosh_arsinh, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    rw [hk2]
    rw [show (√5 * X) ^ 2 = 5 * X ^ 2 by rw [mul_pow, hs]]
    rw [hP, hX]
    ring
  have h1 : Real.cosh (dist z (line (Real.arsinh (√5 * X / k)))) = k / (√5 * z.im) := by
    rw [UpperHalfPlane.cosh_dist', line_re, line_im, hc, Real.sinh_arsinh]
    have hre : z.re = X + 1 / 2 := by rw [hX]; ring
    have hPX : P = X ^ 2 + z.im ^ 2 - 5 / 4 := by rw [hP, hX]; ring
    rw [hre, div_eq_div_iff (by positivity) (by positivity)]
    field_simp
    have e1 : √(5 : ℝ) ^ 4 = 25 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hs]; norm_num
    have e2 : √(5 : ℝ) ^ 3 = 5 * √5 := by rw [pow_succ, hs]
    have hk4 : k ^ 2 = (X ^ 2 + z.im ^ 2 - 5 / 4) ^ 2 + 5 * z.im ^ 2 := by rw [hk2, hPX]
    ring_nf
    rw [hPX]
    nlinarith [hk4, hs]
  have h2 := Real.cosh_sq (dist z (line (Real.arsinh (√5 * X / k))))
  rw [h1] at h2
  have h3 : (k / (√5 * z.im)) ^ 2 = off z / 5 + 1 := by
    rw [div_pow, hk2, mul_pow, hs, off, ← hP]
    field_simp
  linarith

/-- **A shape off the golden line is moved by more**, at a rate that does not depend on the number of turns. -/
theorem off_le {r : ℕ} (hr : 1 ≤ r) (z : ℍ) : off z ≤ 7 * (Real.exp (2 * (dist z (half ^ r • z) - 2 * r * Real.log Real.goldenRatio)) - 1) := by
  have hy := z.im_pos
  set d := dist z (half ^ r • z) with hd
  set D := 2 * r * Real.log Real.goldenRatio with hD
  have hdD : D ≤ d := half_moves r z
  have hD0 : 0 ≤ D := mul_nonneg (by positivity) (Real.log_nonneg Real.one_lt_goldenRatio.le)
  have h1 : dist z (golden r • z) ≤ 2 * d := by
    have e : half ^ r • half ^ r • z = golden r • z := by rw [← mul_smul, ← pow_add, ← two_mul, pow_mul, half_sq, ← golden_pow]
    have t := dist_triangle z (half ^ r • z) (half ^ r • half ^ r • z)
    rw [dist_smul, e] at t
    linarith
  have h2 : Real.cosh (dist z (golden r • z)) ≤ Real.cosh (2 * d) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg (by positivity)]
    exact h1
  have h3 : Real.cosh (2 * d) ≤ Real.exp (2 * (d - D)) * Real.cosh (2 * D) := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have e1 : Real.exp (2 * d) = Real.exp (2 * (d - D)) * Real.exp (2 * D) := by rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(2 * d)) ≤ Real.exp (2 * (d - D)) * Real.exp (-(2 * D)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    rw [e1]
    linarith
  have h4 : Real.cosh (2 * D) = 1 + 5 * (Nat.fib (2 * r) : ℝ) ^ 2 / 2 := by rw [← cosh_turns r, hD]; congr 1; ring
  have h5 : Real.cosh (dist z (golden r • z)) = 1 + 5 * (Nat.fib (2 * r) : ℝ) ^ 2 / 2 + (Nat.fib (2 * r) : ℝ) ^ 2 * off z / 2 := by
    rw [cosh_golden, off]
    field_simp
    ring
  have hF : (1 : ℝ) ≤ (Nat.fib (2 * r) : ℝ) ^ 2 := by
    have : 1 ≤ Nat.fib (2 * r) := Nat.fib_pos.2 (by omega)
    have h6 : (1 : ℝ) ≤ Nat.fib (2 * r) := by exact_mod_cast this
    nlinarith
  rw [h5] at h2
  rw [h4] at h3
  have hE : 1 ≤ Real.exp (2 * (d - D)) := Real.one_le_exp (by linarith)
  have ho : 0 ≤ off z := sq_nonneg _
  set F := (Nat.fib (2 * r) : ℝ) ^ 2
  set E := Real.exp (2 * (d - D))
  have h7 : F * off z ≤ (E - 1) * (2 + 5 * F) := by nlinarith
  have h8 : (E - 1) * (2 + 5 * F) ≤ (E - 1) * (7 * F) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h9 : F * off z ≤ F * (7 * (E - 1)) := by nlinarith
  exact le_of_mul_le_mul_left h9 (by linarith)

/-- One horizon: if its springs cost less than the golden ring's plus `δ`, every spring is within `√δ` of the common length `h`, and every point within `ρ` of the golden line. -/
theorem one_horizon {r : ℕ} (hr : 1 ≤ r) {δ ρ h : ℝ} (hh : h = 2 * r * Real.log Real.goldenRatio / ((n : ℝ) + 1)) (hδ : 0 < δ) (hρ : 0 < ρ) (hδρ : 7 * (Real.exp (δ / h) - 1) / 5 ≤ Real.sinh ρ ^ 2) {z : Fin (n + 1) → ℍ}
    (hz : couplingLink (close n (half ^ r)) z < (2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1) + δ) :
    (∀ i, dist (z i) (close n (half ^ r) i • z (finRotate (n + 1) i)) ≤ h + √δ) ∧ ∀ j, ∃ u, dist (z j) (line u) ≤ ρ := by
  have hL := Real.log_pos Real.one_lt_goldenRatio
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  set D := 2 * r * Real.log Real.goldenRatio with hD
  have hD0 : 0 < D := by positivity
  have hh0 : 0 < h := by rw [hh]; positivity
  have hDh : D = ((n : ℝ) + 1) * h := by rw [hh]; field_simp
  set d : Fin (n + 1) → ℝ := fun i => dist (z i) (close n (half ^ r) i • z (finRotate (n + 1) i)) with hd
  have hsum : couplingLink (close n (half ^ r)) z = ∑ i, d i ^ 2 := rfl
  have hround : ∀ j, dist (z j) (half ^ r • z j) ≤ ∑ i, d i := round_ge (half ^ r) z
  have hS : D ≤ ∑ i, d i := (half_moves r (z 0)).trans (hround 0)
  constructor
  · intro i
    have h1 : ∑ j, (d j - h) ^ 2 < δ := by
      have e : ∑ j, (d j - h) ^ 2 = ∑ j, d j ^ 2 - 2 * h * ∑ j, d j + ((n : ℝ) + 1) * h ^ 2 := by
        have e1 : ∀ j, (d j - h) ^ 2 = d j ^ 2 - 2 * h * d j + h ^ 2 := fun j => by ring
        simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      rw [e, ← hsum]
      have e2 : D ^ 2 / ((n : ℝ) + 1) = ((n : ℝ) + 1) * h ^ 2 := by rw [hDh]; field_simp
      rw [e2] at hz
      have e3 : 2 * h * D ≤ 2 * h * ∑ j, d j := mul_le_mul_of_nonneg_left hS (by positivity)
      rw [hDh] at e3
      nlinarith
    have h2 : (d i - h) ^ 2 ≤ δ := (Finset.single_le_sum (fun j _ => sq_nonneg (d j - h)) (Finset.mem_univ i)).trans h1.le
    have h3 := Real.abs_le_sqrt h2
    linarith [(abs_le.1 h3).2]
  · intro j
    obtain ⟨u, hu⟩ := exists_foot (z j)
    refine ⟨u, ?_⟩
    have c1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := d)
    rw [Finset.card_univ, Fintype.card_fin, ← hsum] at c1
    push_cast at c1
    set x := dist (z j) (half ^ r • z j) with hx
    have hxD : D ≤ x := half_moves r (z j)
    have c2 : x ^ 2 ≤ ((n : ℝ) + 1) * couplingLink (close n (half ^ r)) z := (pow_le_pow_left₀ dist_nonneg (hround j) 2).trans c1
    have c3 : ((n : ℝ) + 1) * couplingLink (close n (half ^ r)) z < D ^ 2 + ((n : ℝ) + 1) * δ := by
      have := mul_lt_mul_of_pos_left hz hn
      rwa [mul_add, mul_div_cancel₀ _ hn.ne'] at this
    have c4 : 2 * (x - D) ≤ δ / h := by
      rw [le_div_iff₀ hh0]
      have c5 : (x - D) * (2 * D) ≤ ((n : ℝ) + 1) * δ := by nlinarith
      rw [hDh] at c5
      have c6 : ((n : ℝ) + 1) * (2 * (x - (n + 1) * h) * h) ≤ ((n : ℝ) + 1) * δ := by nlinarith
      have c7 := le_of_mul_le_mul_left c6 hn
      rwa [← hDh] at c7
    have c8 := off_le hr (z j)
    have c9 : Real.exp (2 * (x - D)) ≤ Real.exp (δ / h) := Real.exp_le_exp.2 c4
    have c10 : Real.sinh (dist (z j) (line u)) ^ 2 ≤ Real.sinh ρ ^ 2 := by
      rw [hu]
      refine le_trans ?_ hδρ
      have : off (z j) ≤ 7 * (Real.exp (δ / h) - 1) := c8.trans (by linarith)
      linarith
    have c11 : Real.sinh (dist (z j) (line u)) ≤ Real.sinh ρ := (pow_le_pow_iff_left₀ (Real.sinh_nonneg_iff.2 dist_nonneg) (Real.sinh_nonneg_iff.2 hρ.le) two_ne_zero).1 c10
    exact Real.sinh_le_sinh.1 c11

/-- **The price**: with `h` the length of a spring of the golden ring and `6h < η`, there is a `δ > 0`, the same for every number of turns, such that a ring of holes that costs less than the golden one plus `δ` is near the golden line. -/
theorem price {c η h : ℝ} (hh : 0 < h) (hη : 6 * h < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ (r n : ℕ), 1 ≤ r → h = 2 * r * Real.log Real.goldenRatio / ((n : ℝ) + 1) → ∀ y : Fin (n + 1) → ℍ × ℍ,
    heldE c (close n (half ^ r)) y < 2 * ((2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1)) + δ → Near c η (close n (half ^ r)) y := by
  set ρ := (η - 6 * h) / 17 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; linarith
  have hsρ : 0 < Real.sinh ρ ^ 2 := pow_pos (Real.sinh_pos_iff.2 hρ0) 2
  refine ⟨min (ρ ^ 2) (h * Real.log (1 + 5 * Real.sinh ρ ^ 2 / 7)), lt_min (by positivity) (mul_pos hh (Real.log_pos (by linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 5) hsρ) (by norm_num : (0 : ℝ) < 7)]))), ?_⟩
  intro r n hr hhr y hy
  set δ := min (ρ ^ 2) (h * Real.log (1 + 5 * Real.sinh ρ ^ 2 / 7)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (mul_pos hh (Real.log_pos (by linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 5) hsρ) (by norm_num : (0 : ℝ) < 7)])))
  have hδ1 : √δ ≤ ρ := by rw [← Real.sqrt_sq hρ0.le]; exact Real.sqrt_le_sqrt (min_le_left _ _)
  have hδ2 : 7 * (Real.exp (δ / h) - 1) / 5 ≤ Real.sinh ρ ^ 2 := by
    have e1 : δ / h ≤ Real.log (1 + 5 * Real.sinh ρ ^ 2 / 7) := by rw [div_le_iff₀ hh, mul_comm]; exact min_le_right _ _
    have e2 := Real.exp_le_exp.2 e1
    rw [Real.exp_log (by positivity)] at e2
    linarith
  have b1 := (half_loop_cost (ℓ := close n (half ^ r)) (flux_close _)).2 ⟨fun i => (y i).1, rfl⟩
  have b2 := (half_loop_cost (ℓ := close n (half ^ r)) (flux_close _)).2 ⟨fun i => (y i).2, rfl⟩
  have b3 : 0 ≤ ∑ i, (dist (y i).1 (y i).2 - c) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold heldE at hy
  obtain ⟨p1, p2⟩ := one_horizon (n := n) hr hhr hδ0 hρ0 hδ2 (z := fun i => (y i).1) (by linarith)
  obtain ⟨q1, q2⟩ := one_horizon (n := n) hr hhr hδ0 hρ0 hδ2 (z := fun i => (y i).2) (by linarith)
  intro i
  set j := finRotate (n + 1) i with hj
  obtain ⟨u, hu⟩ := p2 j
  obtain ⟨v, hv⟩ := q2 j
  have hrod : |dist (y j).1 (y j).2 - c| ≤ √δ := by
    refine Real.abs_le_sqrt ?_
    refine (Finset.single_le_sum (fun k _ => sq_nonneg (dist (y k).1 (y k).2 - c)) (Finset.mem_univ j)).trans ?_
    linarith
  have huv : |(|u - v|) - dist (y j).1 (y j).2| ≤ 2 * ρ := by
    rw [← dist_line, abs_le]
    have t1 := dist_triangle4 (line u) (y j).1 (y j).2 (line v)
    have t2 := dist_triangle4 (y j).1 (line u) (line v) (y j).2
    rw [dist_comm (line u) (y j).1] at t1
    rw [dist_comm (line v) (y j).2] at t2
    constructor <;> linarith
  have hr1 := abs_le.1 hrod
  have hr2 := abs_le.1 huv
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ x, close n (half ^ r) i • line x = line (x + t) := by
    by_cases h0 : (i : ℕ) = 0
    · have : i = 0 := Fin.ext h0
      rw [this]
      exact ⟨2 * r * Real.log Real.goldenRatio, fun x => half_pow_line r x⟩
    · exact ⟨0, fun x => by rw [close_ne _ h0, one_smul, add_zero]⟩
  have mv : ∀ (X : ℍ) (x : ℝ), dist (close n (half ^ r) i • X) (line (x + t)) = dist X (line x) := fun X x => by rw [← ht, dist_smul]
  have a1 := p1 i
  have a2 := q1 i
  simp only [← hj] at a1 a2
  have fin : 17 * ρ = η - 6 * h := by rw [hρ]; ring
  rcases le_total u v with huv' | huv'
  · refine ⟨u + t, Or.inl ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv')] at hr2
    have e1 : dist (close n (half ^ r) i • (y j).2) (line (u + t + c)) ≤ 3 * ρ + √δ := by
      rw [show u + t + c = (u + c) + t by ring, mv]
      have t3 := dist_triangle (y j).2 (line v) (line (u + c))
      rw [dist_line] at t3
      have : |v - (u + c)| ≤ 2 * ρ + √δ := by rw [abs_le]; constructor <;> linarith
      linarith
    rw [mv]
    linarith
  · refine ⟨v + t, Or.inr ?_⟩
    rw [abs_of_nonneg (sub_nonneg.2 huv')] at hr2
    have e1 : dist (close n (half ^ r) i • (y j).1) (line (v + t + c)) ≤ 3 * ρ + √δ := by
      rw [show v + t + c = (v + c) + t by ring, mv]
      have t3 := dist_triangle (y j).1 (line u) (line (v + c))
      rw [dist_line] at t3
      have : |u - (v + c)| ≤ 2 * ρ + √δ := by rw [abs_le]; constructor <;> linarith
      linarith
    rw [mv]
    linarith

/-! ## 6. The turns are held, for every number of turns -/

/-- **Two horizons hold the turns, whatever their number.** Let the horizons be `c > 0` apart. With `k` springs to a turn, `k` large enough, there is one price `δ > 0` for every number of turns `r ≥ 1`: the golden ring of holes with `r` turns
is a local minimum, at the energy `2 (2r log φ)²/N > 0`; and on any path from it on which the energy stays below that plus `δ`, the energy never goes under it. Every spring is free to take any image of its neighbour. -/
theorem turns_held_every {c : ℝ} (hc : 0 < c) : ∃ m : ℕ, ∀ k : ℕ, m ≤ k → ∃ δ : ℝ, 0 < δ ∧ ∀ r n : ℕ, 1 ≤ r → n + 1 = k * r →
    0 < 2 * ((2 * r * Real.log Real.goldenRatio) ^ 2 / ((n : ℝ) + 1)) ∧
    holeE c (close n (half ^ r)) (goldPair n r c) = 2 * ((2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1)) ∧
    IsLocalMin (holeE c (close n (half ^ r))) (goldPair n r c) ∧
    ∀ γ : unitInterval → Fin (n + 1) → ℍ × ℍ, Continuous γ → γ 0 = goldPair n r c →
      (∀ t, holeE c (close n (half ^ r)) (γ t) < 2 * ((2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1)) + δ) → ∀ t, 2 * ((2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1)) ≤ holeE c (close n (half ^ r)) (γ t) := by
  obtain ⟨η, hη0, hη⟩ := spread hc
  have hL := Real.log_pos Real.one_lt_goldenRatio
  obtain ⟨m, hm⟩ := exists_nat_gt (12 * Real.log Real.goldenRatio / η)
  refine ⟨m, fun k hk => ?_⟩
  have hk1 : 12 * Real.log Real.goldenRatio / η < k := hm.trans_le (by exact_mod_cast hk)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk1
  have hh0 : 0 < 2 * Real.log Real.goldenRatio / k := by positivity
  have h6 : 6 * (2 * Real.log Real.goldenRatio / k) < η := by
    rw [div_lt_iff₀ hη0] at hk1
    rw [← mul_div_assoc, div_lt_iff₀ hk0]
    linarith
  obtain ⟨δ, hδ0, hδ⟩ := price (c := c) hh0 h6
  refine ⟨δ, hδ0, fun r n hr hn => ?_⟩
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn' : (n : ℝ) + 1 = k * r := by exact_mod_cast hn
  have hh : 2 * Real.log Real.goldenRatio / k = 2 * r * Real.log Real.goldenRatio / ((n : ℝ) + 1) := by rw [hn']; field_simp
  have hnear : Near c η (close n (half ^ r)) (goldPair n r c) := goldPair_near n r (by rw [← hh]; exact h6)
  have hval : holeE c (close n (half ^ r)) (goldPair n r c) = 2 * ((2 * r * Real.log Real.goldenRatio) ^ 2 / (n + 1)) := by rw [(hnear.best hη).energy, goldPair_held n r hc]
  refine ⟨by positivity, hval, ?_, ?_⟩
  · filter_upwards [(near_open c η (close n (half ^ r))).mem_nhds hnear] with y hy
    have hy' : Near c η (close n (half ^ r)) y := hy
    rw [hval, (hy'.best hη).energy]
    exact heldE_ge c r y
  · intro γ hγ h0 hlt
    have eT : {t | Near c η (close n (half ^ r)) (γ t)} = {t | Best (close n (half ^ r)) (γ t)} := by
      ext t
      refine ⟨fun h => Near.best hη h, fun h => ?_⟩
      have h1 := hlt t
      have h2 : Best (close n (half ^ r)) (γ t) := h
      rw [h2.energy] at h1
      exact hδ r n hr hh (γ t) h1
    have hcl : IsClopen {t | Near c η (close n (half ^ r)) (γ t)} := by
      refine ⟨?_, (near_open c η _).preimage hγ⟩
      rw [eT]
      exact (best_closed _).preimage hγ
    have huniv := hcl.eq_univ ⟨0, by show Near c η _ (γ 0); rw [h0]; exact hnear⟩
    intro t
    have ht : Near c η (close n (half ^ r)) (γ t) := by
      have : t ∈ {t | Near c η (close n (half ^ r)) (γ t)} := by rw [huniv]; trivial
      exact this
    rw [(ht.best hη).energy]
    exact heldE_ge c r (γ t)

/-- **For every prime number of turns**, with one price for all the primes. -/
theorem turns_held_prime {c : ℝ} (hc : 0 < c) : ∃ m : ℕ, ∀ k : ℕ, m ≤ k → ∃ δ : ℝ, 0 < δ ∧ ∀ p n : ℕ, p.Prime → n + 1 = k * p →
    0 < 2 * ((2 * p * Real.log Real.goldenRatio) ^ 2 / ((n : ℝ) + 1)) ∧
    holeE c (close n (half ^ p)) (goldPair n p c) = 2 * ((2 * p * Real.log Real.goldenRatio) ^ 2 / (n + 1)) ∧
    IsLocalMin (holeE c (close n (half ^ p))) (goldPair n p c) ∧
    ∀ γ : unitInterval → Fin (n + 1) → ℍ × ℍ, Continuous γ → γ 0 = goldPair n p c →
      (∀ t, holeE c (close n (half ^ p)) (γ t) < 2 * ((2 * p * Real.log Real.goldenRatio) ^ 2 / (n + 1)) + δ) → ∀ t, 2 * ((2 * p * Real.log Real.goldenRatio) ^ 2 / (n + 1)) ≤ holeE c (close n (half ^ p)) (γ t) := by
  obtain ⟨m, hm⟩ := turns_held_every hc
  refine ⟨m, fun k hk => ?_⟩
  obtain ⟨δ, h0, h1⟩ := hm k hk
  exact ⟨δ, h0, fun p n hp hn => h1 p n hp.one_le hn⟩

open RH.FabricEntropy RH.KerrComplexTime RH.HalphenFlow in
/-- **How far apart the two horizons of a hole are**: the logarithm of the ratio of their areas, positive below full spin. -/
theorem horizon_gap {M a : ℝ} (h : a < M) (ha : 0 < a) : dist (iy (rp M a / a) (div_pos (RH.HoleComplexTime.rp_pos'' h ha) ha)) (iy (rm M a / a) (div_pos (rm_pos h ha) ha)) = Real.log (area M a / innerArea M a) ∧
    0 < Real.log (area M a / innerArea M a) := by
  have hp := RH.HoleComplexTime.rp_pos'' h ha
  have hm := rm_pos h ha
  have hre : ∀ {y : ℝ} (hy : 0 < y), (iy y hy).re = 0 := fun {y} hy => by
    show (Complex.I * y : ℂ).re = 0
    simp
  have h1 : 1 < area M a / innerArea M a := by rw [RH.HoleComplexTime.area_ratio h ha, one_lt_div hm]; exact rp_gt_rm h ha
  have h2 := Real.log_pos h1
  refine ⟨?_, h2⟩
  rw [UpperHalfPlane.dist_of_re_eq ((hre _).trans (hre _).symm), RH.LatticeStiffness.iy_im, RH.LatticeStiffness.iy_im, Real.dist_eq, ← Real.log_div (div_pos hp ha).ne' (div_pos hm ha).ne', div_div_div_cancel_right₀ ha.ne',
    ← RH.HoleComplexTime.area_ratio h ha, abs_of_pos h2]

end RH.RingPair
