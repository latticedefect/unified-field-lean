import Vendor.Whole.Dec24.GravityLaw.GaussErgodic.Coords

/-!
# Folding a geodesic into the table gives a billiard path

* `wf i s`: the wall functions; the point of `s` is in the table exactly when all three are positive (`table_iff`).
* `TP`: the states that are in the table just after the present instant.
* `exists_TP`, `TP_unique`: each generic state is moved into `TP` by `GL(2, ℤ)`, and two elements that do so act alike.
  `fold s` is the resulting state.
* `refl_point`, `refl_vel`: on a wall the group's reflection keeps the point and mirrors the velocity in the wall.
* `fold_isBilliardPath`: **`t ↦ fold (gfl t s)` obeys the law of the billiard.**

On the path: with `billiard_unique` this identifies the billiard flow, so its measure and its return map can be computed.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.GaussErgodic

open Set Filter Topology RH.BilliardBound Matrix
open scoped MatrixGroups Modular

/-- The slopes of the wall functions. -/
def wA : Fin 3 → ℝ → ℝ
  | 0, a => a
  | 1, a => 1 - 2 * a
  | 2, a => a ^ 2 - 1

/-- The wall functions along a geodesic: linear in `p²`. -/
def wf (i : Fin 3) (s : (ℝ × ℝ) × ℝ) : ℝ := wA i s.1.1 * s.2 ^ 2 + wA i s.1.2

theorem wf_zero (s : (ℝ × ℝ) × ℝ) : wf 0 s = (1 + s.2 ^ 2) * (toB s).1.1 := by
  have := one_add_sq_pos s.2
  simp only [wf, wA, toB]; field_simp

theorem wf_one (s : (ℝ × ℝ) × ℝ) : wf 1 s = (1 + s.2 ^ 2) * (1 - 2 * (toB s).1.1) := by
  have := one_add_sq_pos s.2
  simp only [wf, wA, toB]; field_simp; ring

theorem wf_two (s : (ℝ × ℝ) × ℝ) : wf 2 s = (1 + s.2 ^ 2) * ((toB s).1.1 ^ 2 + (toB s).1.2 ^ 2 - 1) := by
  have := one_add_sq_pos s.2
  simp only [wf, wA, toB]; field_simp; ring

/-- The wall function as a function of the point. -/
def wz : Fin 3 → ℝ × ℝ → ℝ
  | 0, z => z.1
  | 1, z => 1 - 2 * z.1
  | 2, z => z.1 ^ 2 + z.2 ^ 2 - 1

theorem wf_eq (i : Fin 3) (s : (ℝ × ℝ) × ℝ) : wf i s = (1 + s.2 ^ 2) * wz i (toB s).1 := by
  fin_cases i
  · exact wf_zero s
  · exact wf_one s
  · exact wf_two s

theorem table_iff (s : GState) : (toB s.1).1 ∈ table ↔ ∀ i, 0 < wf i s.1 := by
  have hq := one_add_sq_pos s.1.2
  have hy := toB_height s
  simp only [wf_eq, mul_pos_iff_of_pos_left hq, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
  show (0 < _ ∧ _ ∧ _ ∧ _) ↔ (0 < (toB s.1).1.1 ∧ 0 < 1 - 2 * (toB s.1).1.1 ∧
    0 < (toB s.1).1.1 ^ 2 + (toB s.1).1.2 ^ 2 - 1)
  constructor
  · rintro ⟨h1, h2, _, h4⟩
    exact ⟨h1, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h4⟩
    exact ⟨h1, by linarith, hy, by linarith⟩

theorem wA_ne {a : ℝ} (ha : Irrational a) (i : Fin 3) : wA i a ≠ 0 := by
  fin_cases i
  · exact ha.ne_zero
  · intro h
    have h' : 1 - 2 * a = 0 := h
    exact ha ⟨1 / 2, by push_cast; linarith⟩
  · intro h
    have h' : a ^ 2 - 1 = 0 := h
    have : (a - 1) * (a + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact ha.ne_one (by linarith)
    · exact ha ⟨-1, by push_cast; linarith⟩

theorem GoodPair.noCorner {z : ℝ × ℝ} (h : GoodPair z) : NoCorner z.1 z.2 := by
  have := h.2.2.2 1
  rwa [mob_one, mob_one] at this

/-- At most one wall function vanishes. -/
theorem wf_unique (s : GState) {i j : Fin 3} (hi : wf i s.1 = 0) (hj : wf j s.1 = 0) : i = j := by
  revert hi hj
  obtain ⟨⟨⟨a, b⟩, p⟩, h, -⟩ := s
  obtain ⟨n1, n2⟩ := h.noCorner
  have hab : a ≠ b := h.2.2.1
  have k02 : wf 0 ((a, b), p) = 0 → wf 2 ((a, b), p) = 0 → False := by
    intro h0 h2
    simp only [wf, wA] at h0 h2
    have : (b - a) * (a * b + 1) = 0 := by linear_combination a * h2 - (a ^ 2 - 1) * h0
    rcases mul_eq_zero.1 this with h3 | h3
    · exact hab (by linarith)
    · exact n1 (by show a * b = -1; linarith)
  have k12 : wf 1 ((a, b), p) = 0 → wf 2 ((a, b), p) = 0 → False := by
    intro h0 h2
    simp only [wf, wA] at h0 h2
    have : (a - b) * (2 * a * b - a - b + 2) = 0 := by linear_combination (1 - 2 * a) * h2 - (a ^ 2 - 1) * h0
    rcases mul_eq_zero.1 this with h3 | h3
    · exact hab (by linarith)
    · exact n2 h3
  have k01 : wf 0 ((a, b), p) = 0 → wf 1 ((a, b), p) = 0 → False := by
    intro h0 h1
    rw [wf_zero] at h0
    rw [wf_one] at h1
    have q := one_add_sq_pos p
    rcases mul_eq_zero.1 h0 with h | h
    · exact q.ne' h
    · rcases mul_eq_zero.1 h1 with h' | h'
      · exact q.ne' h'
      · linarith
  fin_cases i <;> fin_cases j <;> intro hi hj <;> try rfl
  · exact (k01 hi hj).elim
  · exact (k02 hi hj).elim
  · exact (k01 hj hi).elim
  · exact (k12 hi hj).elim
  · exact (k02 hj hi).elim
  · exact (k12 hj hi).elim

/-! ## 1. Just after and just before -/

/-- Wall `i` is behind: its function is positive, or zero and increasing. -/
def Inw (i : Fin 3) (s : (ℝ × ℝ) × ℝ) : Prop := 0 < wf i s ∨ (wf i s = 0 ∧ wA i s.1.1 < 0)

/-- Wall `i` is ahead: its function is positive, or zero and decreasing. -/
def Outw (i : Fin 3) (s : (ℝ × ℝ) × ℝ) : Prop := 0 < wf i s ∨ (wf i s = 0 ∧ 0 < wA i s.1.1)

theorem wf_flC (i : Fin 3) (t : ℝ) (s : (ℝ × ℝ) × ℝ) :
    wf i (flC t s) = wf i s + wA i s.1.1 * s.2 ^ 2 * (Real.exp (-t) ^ 2 - 1) := by
  simp only [wf, flC]; ring

theorem continuous_wf_flC (i : Fin 3) (s : (ℝ × ℝ) × ℝ) : Continuous fun t => wf i (flC t s) := by
  simp only [wf_flC]; fun_prop

theorem near_pos {i : Fin 3} {s : (ℝ × ℝ) × ℝ} (h : 0 < wf i s) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < wf i (flC t s) := by
  have h0 : flC 0 s = s := by simp [flC]
  refine (continuous_wf_flC i s).continuousAt.eventually (lt_mem_nhds ?_)
  show 0 < wf i (flC 0 s)
  rwa [h0]

theorem Inw.after {i : Fin 3} {s : (ℝ × ℝ) × ℝ} (hp : s.2 ≠ 0) (h : Inw i s) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < wf i (flC t s) := by
  rcases h with h | ⟨h0, hA⟩
  · exact (near_pos h).filter_mono nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [wf_flC, h0, zero_add]
    have h1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have h2 := Real.exp_pos (-t)
    have h3 : 0 < s.2 ^ 2 := by positivity
    have h4 : Real.exp (-t) ^ 2 - 1 < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hA h3) h4

theorem Outw.before {i : Fin 3} {s : (ℝ × ℝ) × ℝ} (hp : s.2 ≠ 0) (h : Outw i s) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < wf i (flC (-t) s) := by
  rcases h with h | ⟨h0, hA⟩
  · have h1 : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 (-0)) := continuous_neg.tendsto 0
      rw [neg_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact h1.eventually (near_pos h)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    rw [wf_flC, h0, zero_add, neg_neg]
    have h1 : 1 < Real.exp t := Real.one_lt_exp_iff.2 ht'
    have h3 : 0 < s.2 ^ 2 := by positivity
    have h4 : 0 < Real.exp t ^ 2 - 1 := by nlinarith
    positivity

/-- The states that are in the table just after the present instant. -/
def TP : Set GState := {s | ∀ i, Inw i s.1}

theorem TP_of_table {s : GState} (h : (toB s.1).1 ∈ table) : s ∈ TP := fun i => Or.inl ((table_iff s).1 h i)

theorem TP_after {s : GState} (h : s ∈ TP) : ∀ᶠ t in 𝓝[>] (0 : ℝ), (toB (gfl t s).1).1 ∈ table := by
  have : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < wf i (flC t s.1) := eventually_all.2 fun i => (h i).after (p_ne s)
  filter_upwards [this] with t ht
  exact (table_iff (gfl t s)).2 ht

/-! ## 2. The reflection in a wall -/

/-- The reflections in the three walls. -/
def rr : Fin 3 → G2
  | 0 => r0
  | 1 => r1
  | 2 => r2

theorem rr_mul_self (i : Fin 3) : rr i * rr i = 1 := by
  fin_cases i
  · exact r0_mul_self
  · exact r1_mul_self
  · exact r2_mul_self

/-- On a wall, the reflection in that wall keeps the point. -/
theorem refl_point (s : GState) {i : Fin 3} (h : wf i s.1 = 0) : (toB (rr i • s).1).1 = (toB s.1).1 := by
  obtain ⟨⟨⟨a, b⟩, p⟩, hg, hs⟩ := s
  have q := one_add_sq_pos p
  have hb : b ≠ 0 := hg.2.1.ne_zero
  have ha : a ≠ 0 := hg.1.ne_zero
  fin_cases i
  · show (toB (actC r0 ((a, b), p))).1 = _
    have h' : a * p ^ 2 + b = 0 := h
    rw [act_r0]
    simp only [toB, Prod.mk.injEq]
    constructor
    · rw [neg_sq, h', show -a * p ^ 2 + -b = 0 by linarith]
    · rw [neg_sq]; congr 1; ring
  · show (toB (actC r1 ((a, b), p))).1 = _
    have h' : (1 - 2 * a) * p ^ 2 + (1 - 2 * b) = 0 := h
    rw [act_r1]
    simp only [toB, Prod.mk.injEq]
    constructor
    · rw [neg_sq]; congr 1; linarith
    · rw [neg_sq]; congr 1; ring
  · show (toB (actC r2 ((a, b), p))).1 = _
    have h' : (a ^ 2 - 1) * p ^ 2 + (b ^ 2 - 1) = 0 := h
    rw [act_r2]
    have hd : 1 + (-(p * (a / b))) ^ 2 = (1 + p ^ 2) / b ^ 2 := by
      field_simp; linear_combination h'
    simp only [toB, Prod.mk.injEq]
    rw [hd]
    constructor
    · field_simp
    · field_simp
      ring

/-- On a wall, the reflection in that wall reverses the slope of the wall function. -/
theorem refl_slope (s : GState) (i : Fin 3) : ∃ c > 0, wA i (rr i • s).1.1.1 = -c * wA i s.1.1.1 := by
  have ha : s.1.1.1 ≠ 0 := s.2.1.1.ne_zero
  fin_cases i
  · refine ⟨1, one_pos, ?_⟩
    show (actC r0 s.1).1.1 = -1 * s.1.1.1
    rw [act_r0]; ring
  · refine ⟨1, one_pos, ?_⟩
    show 1 - 2 * (actC r1 s.1).1.1 = -1 * (1 - 2 * s.1.1.1)
    rw [act_r1]; ring
  · refine ⟨(s.1.1.1 ^ 2)⁻¹, by positivity, ?_⟩
    show (actC r2 s.1).1.1 ^ 2 - 1 = -(s.1.1.1 ^ 2)⁻¹ * (s.1.1.1 ^ 2 - 1)
    rw [act_r2]
    field_simp
    ring

/-- The states on a wall are on the corresponding edge of the table. -/
theorem edge_of (s : GState) {i : Fin 3} (h : wf i s.1 = 0) (hj : ∀ j, j ≠ i → 0 < wf j s.1) :
    (toB s.1).1 ∈ Edge i := by
  have q := one_add_sq_pos s.1.2
  have hy := toB_height s
  have hz : wz i (toB s.1).1 = 0 := by
    rw [wf_eq] at h; exact (mul_eq_zero.1 h).resolve_left q.ne'
  have hp : ∀ j, j ≠ i → 0 < wz j (toB s.1).1 := fun j hji => by
    have := hj j hji
    rw [wf_eq] at this; exact (mul_pos_iff_of_pos_left q).1 this
  fin_cases i
  · have h0 : (toB s.1).1.1 = 0 := hz
    have h2 : 0 < (toB s.1).1.1 ^ 2 + (toB s.1).1.2 ^ 2 - 1 := hp 2 (by decide)
    refine ⟨h0, ?_⟩
    rw [h0] at h2
    nlinarith
  · have h0 : 1 - 2 * (toB s.1).1.1 = 0 := hz
    have h2 : 0 < (toB s.1).1.1 ^ 2 + (toB s.1).1.2 ^ 2 - 1 := hp 2 (by decide)
    exact ⟨by linarith, hy, by linarith⟩
  · have h0 : (toB s.1).1.1 ^ 2 + (toB s.1).1.2 ^ 2 - 1 = 0 := hz
    have h1 : 0 < (toB s.1).1.1 := hp 0 (by decide)
    have h2 : 0 < 1 - 2 * (toB s.1).1.1 := hp 1 (by decide)
    exact ⟨h1, by linarith, hy, by linarith⟩

/-- **The reflection of a wall is the specular reflection**: on wall `i` the velocity of `s` is the mirror image of the
velocity of `rr i • s`. -/
theorem refl_vel (s : GState) {i : Fin 3} (h : wf i s.1 = 0) :
    vel (toB s.1) = mirror (normal i (toB s.1).1) (vel (toB (rr i • s).1)) := by
  have hpt := refl_point s h
  have q := one_add_sq_pos s.1.2
  -- the vertical walls
  have vert : ∀ p' : ℝ, p' = -s.1.2 → (toB (rr i • s).1).2 = p' → normal i (toB s.1).1 = ![1, 0] →
      vel (toB s.1) = mirror (normal i (toB s.1).1) (vel (toB (rr i • s).1)) := by
    rintro p' rfl hp hn
    rw [hn]
    have hp0 : (toB s.1).2 = s.1.2 := rfl
    ext k
    fin_cases k
    · show vel (toB s.1) 0 = _
      simp [mirror, dotProduct, Fin.sum_univ_two]
      rw [vel_zero, vel_zero, hpt, hp, hp0]
      ring
    · show vel (toB s.1) 1 = _
      simp [mirror, dotProduct, Fin.sum_univ_two]
      rw [vel_one, vel_one, hpt, hp, hp0]
      ring
  fin_cases i
  · refine vert _ rfl ?_ rfl
    show (actC r0 s.1).2 = _
    rw [act_r0]
  · refine vert _ rfl ?_ rfl
    show (actC r1 s.1).2 = _
    rw [act_r1]
  · have hcirc : (toB s.1).1.1 ^ 2 + (toB s.1).1.2 ^ 2 = 1 := by
      have h' : wf 2 s.1 = 0 := h
      rw [wf_two] at h'
      linarith [(mul_eq_zero.1 h').resolve_left q.ne']
    have hb : s.1.1.2 = (toB s.1).1.1 + (toB s.1).1.2 * s.1.2 := by
      simp only [toB]; field_simp; ring
    have hb0 : s.1.1.2 ≠ 0 := s.2.1.2.1.ne_zero
    have he : -(s.1.2 * s.1.1.1) = (toB s.1).1.2 - (toB s.1).1.1 * s.1.2 := by
      simp only [toB]; field_simp; ring
    have hp : (toB (rr 2 • s).1).2 = ((toB s.1).1.2 - (toB s.1).1.1 * s.1.2) /
        ((toB s.1).1.1 + (toB s.1).1.2 * s.1.2) := by
      show (actC r2 s.1).2 = _
      rw [act_r2, ← hb, ← he]
      ring
    have hp0 : (toB s.1).2 = s.1.2 := rfl
    have hpt' : (toB (rr 2 • s).1).1 = (toB s.1).1 := hpt
    show vel (toB s.1) = mirror (normal 2 (toB s.1).1) (vel (toB (rr 2 • s).1))
    have hv0 := vel_zero (toB (rr 2 • s).1)
    have hv1 := vel_one (toB (rr 2 • s).1)
    have hu0 := vel_zero (toB s.1)
    have hu1 := vel_one (toB s.1)
    rw [hpt', hp] at hv0 hv1
    rw [hp0] at hu0 hu1
    set x := (toB s.1).1.1
    set y := (toB s.1).1.2
    set p := s.1.2
    have hd : x + y * p ≠ 0 := by rw [← hb]; exact hb0
    have hn : (x + y * p) ^ 2 + (y - x * p) ^ 2 = 1 + p ^ 2 := by linear_combination (1 + p ^ 2) * hcirc
    have e1 : 1 + ((y - x * p) / (x + y * p)) ^ 2 = (1 + p ^ 2) / (x + y * p) ^ 2 := by
      rw [← hn]; field_simp
    have f0 : vel (toB (rr 2 • s).1) 0 = y * (2 * (x + y * p) * (y - x * p) / (1 + p ^ 2)) := by
      rw [hv0, e1]; field_simp
    have f1 : vel (toB (rr 2 • s).1) 1 = y * (((y - x * p) ^ 2 - (x + y * p) ^ 2) / (1 + p ^ 2)) := by
      rw [hv1, e1]; field_simp
    have hnn : normal 2 (toB s.1).1 = ![x, y] := rfl
    rw [hnn]
    have hdot : (![x, y] : Coord 2) ⬝ᵥ ![x, y] = 1 := by
      simp [dotProduct, Fin.sum_univ_two]; linarith
    ext k
    unfold mirror
    rw [hdot, div_one]
    fin_cases k
    · show vel (toB s.1) 0 = _
      simp only [Pi.sub_apply, Pi.smul_apply, dotProduct, Fin.sum_univ_two, smul_eq_mul]
      simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [f0, f1, hu0]
      linear_combination (y / (1 + p ^ 2) * (-2 * x * y * p ^ 2 - 4 * x ^ 2 * p + 2 * x * y - 2 * p)) * hcirc
    · show vel (toB s.1) 1 = _
      simp only [Pi.sub_apply, Pi.smul_apply, dotProduct, Fin.sum_univ_two, smul_eq_mul]
      simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [f0, f1, hu1]
      linear_combination (y / (1 + p ^ 2) * (-2 * y ^ 2 * p ^ 2 - 4 * x * y * p + 2 * y ^ 2 - p ^ 2 + 1)) * hcirc

/-! ## 3. The group folds every generic state into the table, in one way -/

theorem mk_smul (g h : G2) (s : GState) : (g * h) • s = g • h • s := mul_smul g h s

theorem exists_closed (s : GState) : ∃ g : G2, ∀ i, 0 ≤ wf i (g • s).1 := by
  obtain ⟨k, hk1, hk2⟩ := ModularGroup.exists_smul_mem_fd (hpt s)
  rw [← hpt_smul] at hk1 hk2
  have hx : (hpt (ofSL k • s)).re = (toB (ofSL k • s).1).1.1 := rfl
  have hn : Complex.normSq (hpt (ofSL k • s) : ℂ) = (toB (ofSL k • s).1).1.1 ^ 2 + (toB (ofSL k • s).1).1.2 ^ 2 := by
    rw [Complex.normSq_apply]
    show (toB (ofSL k • s).1).1.1 * (toB (ofSL k • s).1).1.1 + (toB (ofSL k • s).1).1.2 * (toB (ofSL k • s).1).1.2 = _
    ring
  rw [hn] at hk1
  rw [hx, abs_le] at hk2
  set u := ofSL k • s with hu
  have q := one_add_sq_pos u.1.2
  rcases le_total 0 (toB u.1).1.1 with h | h
  · refine ⟨ofSL k, fun i => ?_⟩
    rw [← hu, wf_eq]
    refine mul_nonneg q.le ?_
    fin_cases i
    · exact h
    · show 0 ≤ 1 - 2 * (toB u.1).1.1; linarith [hk2.2]
    · show 0 ≤ (toB u.1).1.1 ^ 2 + (toB u.1).1.2 ^ 2 - 1; linarith
  · refine ⟨r0 * ofSL k, fun i => ?_⟩
    rw [mk_smul, ← hu]
    have e : (r0 • u).1 = ((-u.1.1.1, -u.1.1.2), -u.1.2) := act_r0 u.1
    have hx' : (toB (r0 • u).1).1.1 = -(toB u.1).1.1 := by
      rw [e]; simp only [toB, neg_sq]; ring
    have hy' : (toB (r0 • u).1).1.2 = (toB u.1).1.2 := by
      rw [e]; simp only [toB, neg_sq]; ring
    rw [wf_eq]
    refine mul_nonneg (one_add_sq_pos _).le ?_
    fin_cases i
    · show 0 ≤ (toB (r0 • u).1).1.1; rw [hx']; linarith
    · show 0 ≤ 1 - 2 * (toB (r0 • u).1).1.1; rw [hx']; linarith [hk2.1]
    · show 0 ≤ (toB (r0 • u).1).1.1 ^ 2 + (toB (r0 • u).1).1.2 ^ 2 - 1; rw [hx', hy']; linarith

/-- Reflecting in a wall that is ahead puts it behind and leaves the others behind. -/
theorem refl_TP {s : GState} {i : Fin 3} (h0 : wf i s.1 = 0) (hj : ∀ j, j ≠ i → 0 < wf j s.1) :
    wf i (rr i • s).1 = 0 ∧ ∀ j, j ≠ i → 0 < wf j (rr i • s).1 := by
  have hp := refl_point s h0
  have q := one_add_sq_pos s.1.2
  have q' := one_add_sq_pos (rr i • s).1.2
  constructor
  · rw [wf_eq] at h0 ⊢
    rw [hp, (mul_eq_zero.1 h0).resolve_left q.ne', mul_zero]
  · intro j hji
    have := hj j hji
    rw [wf_eq] at this ⊢
    rw [hp]
    exact mul_pos q' ((mul_pos_iff_of_pos_left q).1 this)

/-- **Every generic state is folded into the table by an element of `GL(2, ℤ)`.** -/
theorem exists_TP (s : GState) : ∃ g : G2, g • s ∈ TP := by
  obtain ⟨g, hg⟩ := exists_closed s
  by_cases h : g • s ∈ TP
  · exact ⟨g, h⟩
  · have h1 : ∃ i, ¬ Inw i (g • s).1 := not_forall.1 h
    obtain ⟨i, hi⟩ := h1
    rw [Inw, not_or, not_and, not_lt, not_lt] at hi
    have h0 : wf i (g • s).1 = 0 := le_antisymm hi.1 (hg i)
    have hA := lt_of_le_of_ne (hi.2 h0) (wA_ne (g • s).2.1.1 i).symm
    have hj : ∀ j, j ≠ i → 0 < wf j (g • s).1 := fun j hji =>
      lt_of_le_of_ne (hg j) fun h => hji (wf_unique _ h.symm h0)
    obtain ⟨h2, h3⟩ := refl_TP h0 hj
    refine ⟨rr i * g, fun j => ?_⟩
    rw [mk_smul]
    by_cases hji : j = i
    · subst hji
      obtain ⟨c, hc, hs⟩ := refl_slope (g • s) j
      refine Or.inr ⟨h2, ?_⟩
      rw [hs]; nlinarith
    · exact Or.inl (h3 j hji)

/-- The elements `±1` act trivially. -/
theorem triv_smul {k : SL(2, ℤ)} (h : k = 1 ∨ k = -1) (s : GState) : ofSL k • s = s := by
  rcases h with rfl | rfl
  · rw [ofSL_one, one_smul]
  · apply Subtype.ext
    show actC (ofSL (-1)) s.1 = s.1
    simp [actC, mob, den, en, sg, ofSL, Matrix.det_fin_two]

theorem mem_fdo {s : GState} (h1 : |(toB s.1).1.1| < 1 / 2) (h2 : 1 < (toB s.1).1.1 ^ 2 + (toB s.1).1.2 ^ 2) :
    hpt s ∈ ModularGroup.fdo := by
  refine ⟨?_, h1⟩
  rw [Complex.normSq_apply]
  show 1 < (toB s.1).1.1 * (toB s.1).1.1 + (toB s.1).1.2 * (toB s.1).1.2
  linarith

/-- An element that keeps a point of the open table in the open table acts trivially on all states. -/
theorem table_unique {s : GState} {g : G2} (h : (toB s.1).1 ∈ table) (hg : (toB (g • s).1).1 ∈ table) (u : GState) :
    g • u = u := by
  have hs : hpt s ∈ ModularGroup.fdo :=
    mem_fdo (abs_lt.2 ⟨by linarith [h.1], h.2.1⟩) h.2.2.2
  rcases sg_cases g with h1 | h1
  · obtain ⟨k, rfl⟩ := exists_ofSL h1
    have h2 : k • hpt s ∈ ModularGroup.fdo := by
      rw [← hpt_smul]
      exact mem_fdo (abs_lt.2 ⟨by linarith [hg.1], hg.2.1⟩) hg.2.2.2
    exact triv_smul (ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hs h2) u
  · exfalso
    have h3 : sg (r0 * g) = 1 := by rw [sg_mul, sg_r0, h1]; norm_num
    obtain ⟨k, hk⟩ := exists_ofSL h3
    set w := g • s with hw
    have e : (r0 • w).1 = ((-w.1.1.1, -w.1.1.2), -w.1.2) := act_r0 w.1
    have hx' : (toB (r0 • w).1).1.1 = -(toB w.1).1.1 := by
      rw [e]; simp only [toB, neg_sq]; ring
    have hy' : (toB (r0 • w).1).1.2 = (toB w.1).1.2 := by
      rw [e]; simp only [toB, neg_sq]; ring
    have h2 : k • hpt s ∈ ModularGroup.fdo := by
      rw [← hpt_smul, hk, mk_smul, ← hw]
      refine mem_fdo ?_ ?_
      · rw [hx', abs_neg]; exact abs_lt.2 ⟨by linarith [hg.1], hg.2.1⟩
      · rw [hx', hy', neg_sq]; exact hg.2.2.2
    have h4 := triv_smul (ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hs h2) s
    rw [hk, mk_smul, ← hw] at h4
    have h5 := hg.1
    have h6 := h.1
    rw [← h4, hx'] at h6
    linarith

/-- **Two elements that fold a state into the table act alike.** -/
theorem TP_unique {s : GState} {g : G2} (h : s ∈ TP) (hg : g • s ∈ TP) (u : GState) : g • u = u := by
  obtain ⟨t, h1, h2⟩ := ((TP_after h).and (TP_after hg)).exists
  rw [← smul_gfl] at h2
  exact table_unique h1 h2 u

/-- **The state folded into the table.** -/
def fold (s : GState) : GState := (exists_TP s).choose • s

theorem fold_mem (s : GState) : fold s ∈ TP := (exists_TP s).choose_spec

theorem fold_eq {s : GState} {g : G2} (h : g • s ∈ TP) : fold s = g • s := by
  have h1 := fold_mem s
  set k := (exists_TP s).choose with hk
  have e : fold s = (k * g⁻¹) • g • s := by rw [← mul_smul, inv_mul_cancel_right]; rfl
  rw [e] at h1 ⊢
  exact TP_unique h h1 _

theorem fold_of_TP {s : GState} (h : s ∈ TP) : fold s = s := by
  have := fold_eq (s := s) (g := 1) (by rwa [one_smul])
  rwa [one_smul] at this

theorem fold_smul (g : G2) (s : GState) : fold (g • s) = fold s := by
  have h := fold_mem s
  have e : fold s = ((exists_TP s).choose * g⁻¹) • g • s := by rw [← mul_smul, inv_mul_cancel_right]; rfl
  rw [e] at h
  rw [fold_eq h, ← e]

theorem fold_gfl_fold (t : ℝ) (s : GState) : fold (gfl t (fold s)) = fold (gfl t s) := by
  show fold (gfl t ((exists_TP s).choose • s)) = _
  rw [← smul_gfl, fold_smul]

/-! ## 4. The folded geodesic is a billiard path -/

theorem eventually_right {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t) : ∃ ε > 0, ∀ t, 0 < t → t < ε → P t := by
  obtain ⟨ε, hε, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨ε, hε, fun t h2 h3 => h1 ⟨h2, h3⟩⟩

/-- **The folded geodesic obeys the law of the billiard.** -/
theorem fold_isBilliardPath (s : GState) : IsBilliardPath fun t => toB (fold (gfl t s)).1 := by
  intro t
  set u := fold (gfl t s) with hu
  have hadd : ∀ h, fold (gfl (t + h) s) = fold (gfl h u) := by
    intro h
    rw [hu, fold_gfl_fold, ← gfl_add, add_comm]
  have huTP : u ∈ TP := fold_mem _
  by_cases hall : ∀ i, 0 < wf i u.1
  · left
    refine ⟨(table_iff u).2 hall, ?_⟩
    have h1 : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ i, 0 < wf i (flC h u.1) := eventually_all.2 fun i => near_pos (hall i)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨ε, hε, fun h hh => ?_⟩
    have h3 : (toB (gfl h u).1).1 ∈ table := (table_iff (gfl h u)).2 (h2 (by rwa [Real.dist_eq, sub_zero]))
    show toB (fold (gfl (t + h) s)).1 = geo h (toB u.1) ∧ (toB (fold (gfl (t + h) s)).1).1 ∈ table
    rw [hadd, fold_of_TP (TP_of_table h3), geo_toB]
    exact ⟨rfl, h3⟩
  · right
    obtain ⟨i, hi⟩ := not_forall.1 hall
    have hI := huTP i
    obtain ⟨h0, hA⟩ : wf i u.1 = 0 ∧ wA i u.1.1.1 < 0 := hI.resolve_left hi
    have hj : ∀ j, j ≠ i → 0 < wf j u.1 := fun j hji => by
      rcases huTP j with h | ⟨h, _⟩
      · exact h
      · exact absurd (wf_unique u h h0) hji
    refine ⟨i, edge_of u h0 hj, toB (rr i • u).1, refl_point u h0, refl_vel u h0, ?_⟩
    obtain ⟨h2, h3⟩ := refl_TP h0 hj
    have hout : ∀ j, Outw j (rr i • u).1 := by
      intro j
      by_cases hji : j = i
      · subst hji
        obtain ⟨c, hc, hs⟩ := refl_slope u j
        refine Or.inr ⟨h2, ?_⟩
        rw [hs]; nlinarith
      · exact Or.inl (h3 j hji)
    have hb : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ j, 0 < wf j (flC (-h) (rr i • u).1) :=
      eventually_all.2 fun j => (hout j).before (p_ne (rr i • u))
    obtain ⟨ε, hε, h4⟩ := eventually_right ((TP_after huTP).and hb)
    refine ⟨ε, hε, fun h hh1 hh2 => ?_⟩
    obtain ⟨h5, h6⟩ := h4 h hh1 hh2
    constructor
    · show toB (fold (gfl (t + h) s)).1 = geo h (toB u.1) ∧ (toB (fold (gfl (t + h) s)).1).1 ∈ table
      rw [hadd, fold_of_TP (TP_of_table h5), geo_toB]
      exact ⟨rfl, h5⟩
    · have h7 : (toB (gfl (-h) (rr i • u)).1).1 ∈ table := (table_iff (gfl (-h) (rr i • u))).2 h6
      show toB (fold (gfl (t - h) s)).1 = geo (-h) (toB (rr i • u).1) ∧ (toB (fold (gfl (t - h) s)).1).1 ∈ table
      rw [sub_eq_add_neg, hadd, ← fold_smul (rr i), smul_gfl, fold_of_TP (TP_of_table h7), geo_toB]
      exact ⟨rfl, h7⟩

end RH.GravityLaw.GaussErgodic
