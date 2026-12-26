import Vendor.Whole.Dec26.JitterbugPhase.LightRung

/-!
# No averaging: the cell at rest is the corner, and there the three copies count six

Tom, 2026-12-26: "no averaging that is the point for qunatum gravity"; "the grassmaninan is not smooth".

**The corner.** A sum that is not averaged is its larger part (`no_averaging`): this is how the Grassmannian gets its creases, the tropical one. On `Gr(3, 6)` the jitterbug's cell has the centre `1 + t³` on the `D₄` star.
* **`centre_creased`**: at the stage `t = e^{βτ}` it becomes the larger of `0` and `3τ`, with one crease, at `t = 1`.
* **`rest_selected`**: so the cuboctahedron, the cell at rest, is selected: every total between `0` and `3` answers to it and to no other stage (`meeting_selects`). It is the stage where the amplitude has its pole (`resonance`).

**The three copies.** Bennett and Nielsen (arXiv:hep-ph/9607278) need three copies of light to count as about `6` and not `3`, and get it from a hexagonal lattice of the three phases; the cubic one gives `3`.
* **`copies_eq`**, `copies_mix`: lay the three phases along the three contacts of one triangle of the cell. They count `3(1 + t)²/(1 + t²)`: three of their own and `6 cos` from the mixing.
* **`copies_six`**: `3` at the octahedron, which is the cubic lattice, `6` at the cuboctahedron, which is the hexagonal one, and never more; `6` is reached at rest only.
* **`hard_six`**: so with no averaging the count is `6`.

**What it teaches.** Their choice of lattice is a stage of the jitterbug, and the crease of the Grassmannian selects the stage. Of the two things that were chosen by hand in their calculation, the count of the copies and the strength of one copy, the first is given by the cell at rest.

**What it does not do.** It does not select the strength of the glue, which drops out when nothing is averaged. With `6`, the measured hypercharge at Planck's scale, `1/α = 55.5`, asks for `9.25` from one copy. The bare edge of light's cubic lattice is `12.7`, which gives `76`, too much; they correct it downwards by a
procedure whose number was not read here. The edge on the lattice of these cells is not known.

**Triviality check.** `copies` is the squared length of the sum of three vectors at one angle, and `rest_selected` is the corner of `max(0, 3τ)`. That the cell's centre is the free energy that the total answers to is the reading. All twenty coordinates of the cell are `2t`, `2t²`, `1 − t³`, `1 + t³` (`four_sizes`), so
none has a crease anywhere else.

What is not here: `Gr(3, 8)`, with two cells and the creases of the seam; the strength of one copy.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RunningElectron

open Real Set Filter Topology

/-! ## A fixed total and its coupling -/

/-- The coupling `b` answers to the fixed total `E`: it makes `F(b) − E b` least. -/
def Answers (F : ℝ → ℝ) (E b : ℝ) : Prop := ∀ c, F b - E * b ≤ F c - E * c

/-- **A meeting of two phases selects**: where two smooth convex laws cross, with the slopes `l < r`, the same coupling answers to every total between `l` and `r`, and no other coupling does. -/
theorem meeting_selects {F₁ F₂ : ℝ → ℝ} {b l r : ℝ} (c₁ : ConvexOn ℝ univ F₁) (c₂ : ConvexOn ℝ univ F₂) (d₁ : HasDerivAt F₁ l b) (d₂ : HasDerivAt F₂ r b) (hb : F₁ b = F₂ b) {E : ℝ}
    (h1 : l < E) (h2 : E < r) : Answers (fun c => max (F₁ c) (F₂ c)) E b ∧ ∀ c, Answers (fun c => max (F₁ c) (F₂ c)) E c → c = b := by
  have t₁ : ∀ c, F₁ b + l * (c - b) ≤ F₁ c := fun c => by
    rcases lt_trichotomy c b with h | h | h
    · have := c₁.slope_le_of_hasDerivAt (mem_univ c) (mem_univ b) h d₁
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this; linarith
    · rw [h]; linarith
    · have := c₁.le_slope_of_hasDerivAt (mem_univ b) (mem_univ c) h d₁
      rw [slope_def_field, le_div_iff₀ (by linarith)] at this; linarith
  have t₂ : ∀ c, F₂ b + r * (c - b) ≤ F₂ c := fun c => by
    rcases lt_trichotomy c b with h | h | h
    · have := c₂.slope_le_of_hasDerivAt (mem_univ c) (mem_univ b) h d₂
      rw [slope_def_field, div_le_iff₀ (by linarith)] at this; linarith
    · rw [h]; linarith
    · have := c₂.le_slope_of_hasDerivAt (mem_univ b) (mem_univ c) h d₂
      rw [slope_def_field, le_div_iff₀ (by linarith)] at this; linarith
  have hm : max (F₁ b) (F₂ b) = F₁ b := by rw [← hb, max_self]
  have strict : ∀ c, c ≠ b → F₁ b - E * b < max (F₁ c) (F₂ c) - E * c := fun c hc => by
    rcases lt_or_gt_of_ne hc with h | h
    · have := le_max_left (F₁ c) (F₂ c)
      have := t₁ c
      nlinarith
    · have := le_max_right (F₁ c) (F₂ c)
      have := t₂ c
      nlinarith
  constructor
  · intro c
    show max (F₁ b) (F₂ b) - E * b ≤ max (F₁ c) (F₂ c) - E * c
    rw [hm]
    rcases eq_or_ne c b with rfl | hc
    · rw [hm]
    · exact (strict c hc).le
  · intro c hc
    by_contra hne
    have h3 : max (F₁ c) (F₂ c) - E * c ≤ max (F₁ b) (F₂ b) - E * b := hc b
    rw [hm] at h3
    linarith [strict c hne]

end RH.RunningElectron

namespace RH.JitterbugPhase

open Matrix Real Filter Topology Set RH.RunningElectron
open scoped goldenRatio

/-! ## Three copies along the three corners of a triangle -/

/-- Three copies of light, their phases laid along the three contacts of one triangle of the cell: how strong the common phase is, in the unit of one copy. -/
def copies (t : ℝ) : ℝ := ((RH.Jitterbug.base t 0 + RH.Jitterbug.base t 1 + RH.Jitterbug.base t 2) ⬝ᵥ (RH.Jitterbug.base t 0 + RH.Jitterbug.base t 1 + RH.Jitterbug.base t 2)) / (RH.Jitterbug.base t 0 ⬝ᵥ RH.Jitterbug.base t 0)

theorem copies_eq (t : ℝ) : copies t = 3 * (1 + t) ^ 2 / (1 + t ^ 2) := by
  have h : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  rw [copies]
  simp [RH.Jitterbug.base, dotProduct, Fin.sum_univ_succ]
  field_simp
  ring

/-- **Three of their own, and the mixing**: `3 + 6 cos`, the cosine of two contacts of the triangle. -/
theorem copies_mix (t : ℝ) : copies t = 3 + 6 * (t / (1 + t ^ 2)) := by
  have h : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  rw [copies_eq]; field_simp; ring

/-- **Three at the octahedron, six at the cuboctahedron, and never more than six**, which is reached at rest only. -/
theorem copies_six (t : ℝ) : copies 0 = 3 ∧ copies 1 = 6 ∧ copies t ≤ 6 ∧ (copies t = 6 ↔ t = 1) := by
  have h : (0 : ℝ) < 1 + t ^ 2 := by positivity
  refine ⟨by rw [copies_eq]; norm_num, by rw [copies_eq]; norm_num, ?_, ?_⟩
  · rw [copies_eq, div_le_iff₀ h]; nlinarith [sq_nonneg (t - 1)]
  · rw [copies_eq, div_eq_iff h.ne']
    constructor
    · intro e
      have : (t - 1) ^ 2 = 0 := by linarith
      linarith [pow_eq_zero_iff two_ne_zero |>.1 this]
    · rintro rfl; norm_num

/-! ## No averaging -/

/-- **With no averaging a sum is its larger part**: `log(1 + e^{βs})/β → max(0, s)`. -/
theorem no_averaging (s : ℝ) : Tendsto (fun β : ℝ => log (1 + exp (β * s)) / β) atTop (𝓝 (max 0 s)) := by
  have hlow : ∀ᶠ β : ℝ in atTop, max 0 s ≤ log (1 + exp (β * s)) / β := by
    filter_upwards [eventually_gt_atTop 0] with β hβ
    rw [le_div_iff₀ hβ]
    rcases le_total 0 s with h | h
    · rw [max_eq_right h, mul_comm, ← log_exp (β * s)]
      exact log_le_log (exp_pos _) (by rw [log_exp]; linarith [exp_pos (β * s)])
    · rw [max_eq_left h, zero_mul]
      exact log_nonneg (by linarith [exp_pos (β * s)])
  have hup : ∀ᶠ β : ℝ in atTop, log (1 + exp (β * s)) / β ≤ max 0 s + log 2 / β := by
    filter_upwards [eventually_gt_atTop 0] with β hβ
    have h1 : 1 + exp (β * s) ≤ 2 * exp (β * max 0 s) := by
      have a := exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_right 0 s) hβ.le)
      have b := one_le_exp (mul_nonneg hβ.le (le_max_left 0 s))
      linarith
    have h2 := log_le_log (by positivity) h1
    rw [log_mul two_ne_zero (exp_pos _).ne', log_exp] at h2
    rw [div_le_iff₀ hβ, add_mul, div_mul_cancel₀ _ hβ.ne']
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_ hlow hup
  have h := (tendsto_const_nhds (x := log 2)).div_atTop (tendsto_id (α := ℝ) (x := atTop))
  simpa using h.const_add (max 0 s)

/-- The centre of the cell's `D₄` star is `1 + t³`. At the stage `t = e^{βτ}`, with no averaging, it is the larger of `0` and `3τ`. -/
theorem centre_creased (τ : ℝ) : Tendsto (fun β : ℝ => log (RH.GrassmannCluster.starVar (cell (exp (β * τ))) 0) / β) atTop (𝓝 (max 0 (3 * τ))) := by
  refine (no_averaging (3 * τ)).congr fun β => ?_
  rw [star_of_cell]
  show _ = log (1 + exp (β * τ) ^ 3) / β
  rw [← exp_nat_mul]; congr 3; push_cast; ring

/-- **With no averaging the cell at rest is selected**: the crease is at `τ = 0`, the cuboctahedron, and every total between `0` and `3` answers to it and to nothing else. -/
theorem rest_selected {E : ℝ} (h0 : 0 < E) (h3 : E < 3) : Answers (fun τ => max 0 (3 * τ)) E 0 ∧ ∀ τ, Answers (fun τ => max 0 (3 * τ)) E τ → τ = 0 := by
  have c2 : ConvexOn ℝ univ fun τ : ℝ => 3 * τ := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ => le_of_eq ?_⟩
    simp only [smul_eq_mul]; ring
  have d2 : HasDerivAt (fun τ : ℝ => 3 * τ) 3 0 := by simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 3
  exact meeting_selects (convexOn_const 0 convex_univ) c2 (hasDerivAt_const 0 (0 : ℝ)) d2 (by simp) h0 h3

/-- **So the three copies count six**: the stage that is selected with no averaging is the one where they mix the most. -/
theorem hard_six {E : ℝ} (h0 : 0 < E) (h3 : E < 3) {τ : ℝ} (h : Answers (fun τ => max 0 (3 * τ)) E τ) : copies (exp τ) = 6 := by
  rw [(rest_selected h0 h3).2 τ h, exp_zero]; exact (copies_six 1).2.1

end RH.JitterbugPhase
