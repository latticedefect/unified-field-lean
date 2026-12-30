import Vendor.Whole.Dec29.SpinSlip.Corner
import Vendor.Whole.Dec26.ScratchAlpha.EdgeOfLight

/-!
# Phases meeting, on the tree's own cells: the corner does select one strength there

**Status: speculative and exploratory** as far as `α` goes (Tom, 2026-12-29, on all the `α` work). The theorems are proved mathematics. No value of `α` is derived.

Tom, 2026-12-29: "Phases meeting", then "we have the corner please look serach". The corner is `Dec26/JitterbugPhase/ThreeCopies.lean`: with no averaging the cell at rest is a crease, it is selected (`rest_selected`), and there three copies of light count six (`copies_six`, `hard_six`).

**This corrects `Corner.lean`.** There a bare lattice of light was looked at, and its corner leaves the charge of the weight open: any whole `n` does as well, and `1/α` comes as near to any number as one likes (`near_any`). On the tree's cells that freedom is not there.

**Proved.** The three phases of light are laid along the three contacts of a triangle of the cell at rest (`lay`).
* **`least_waves`**: a wave that comes back when any one phase goes once round has squared length at least `3/4`, and the shortest are eight, `±` four: the three phases and their sum (`glued_eq`). These are the electric charges that belong to the twelve magnetic ones of the tree, `restCharges` (`pair_whole`).
* **`hold_length`**: the weight made of the four, `cos a + cos b + cos c + cos(a+b+c)`, holds a small turn with the squared length of `lay`. **`hold_six`**: so the common phase is held six times as hard as one, which is `copies 1`.
* **`cell_strength`**: on the triangles of `D₄`, the cells' lattice (`triangles_even`), light common to the three has `1/e² = 24 β`.
* `glued_finite`: a finite lattice of the glued cells has a smooth free energy, so no corner.
* **`corner_selects`**: a corner answers to every total between its two slopes, and nothing else does; convexity is not needed.
* **`cell_corner`**: so if the free energy of the glued cells without end has a corner at `βc`, one number is selected, `1/α = 4π · 24 βc`, six times one phase's.
* **`cell_sparse`**: an electron with `k` whole units has that over `k²`; nothing lies between the whole and a quarter. Compare `near_any`.

**Computed, not proved** (`compute/cell_corner_2026-12-29/`; Metropolis, lattices of 128 to 2048 points).
* The glued cells on `D₄` do have a corner, and a hard one: the mean cosine jumps from `0.32` to `0.62`. It is at `βc = 0.4605 ± 0.0015`: half the lattice was started in order and half not, and on the
  largest lattice disorder won in every run at `0.459` and below, order in every run at `0.462` and above, and at `0.4605` the runs were split.
* The lattice's own strength there is `1/α = 139 ± 0.5`. Seen from afar, on the side where light is free, it is `79 ± 1`.
* Needed at Planck's scale (`Selects.lean`): `55.5` for hypercharge, `105` for light. **Neither is met.**
* `139` is not `137`: that would need `βc = 0.4544`, and at `0.456` disorder still won every time. And it is the wrong thing to compare: `137.04` is seen from afar and at rest, `139` is the bare number at the shortest distance.
* The others tried: one copy on `D₄`, `βc ≈ 0.612`, bare `15.4`, from afar about `6`; three glued on cubes, `βc ≈ 0.733`, bare `110`, from afar `67`; one on cubes, the known `1.01`, bare `12.7`, from afar about `6` on this size. The number moves with the lattice and the weight.

**What it teaches.** The cells give the unit and the count, and their corner gives the strength. So the way through a corner does end in one number. It is not nature's number.

**Put in:** the weight, the least waves with one price `β` for all four; that the electron has one unit; that Planck's scale is the lattice's; that nature sits at the corner.

**Triviality check.** `least_waves` is the shortest vectors of the body-centred lattice, dual to the face-centred one. `cell_corner` takes the corner as given: that it exists is computed, not proved.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinSlip

open Real MeasureTheory Filter Topology ProbabilityTheory RH.RunningElectron RH.JitterbugPhase Matrix Set

/-! ## The least waves of the glued phases -/

/-- Three phases laid along the three contacts of a triangle of the cell at rest. -/
def lay (v : Fin 3 → ℝ) : Fin 3 → ℝ := v 0 • RH.Jitterbug.base 1 0 + v 1 • RH.Jitterbug.base 1 1 + v 2 • RH.Jitterbug.base 1 2

theorem lay_eq (v : Fin 3 → ℝ) : lay v = ![v 1 + v 2, v 0 + v 2, v 0 + v 1] := by
  funext i; fin_cases i <;> simp [lay, RH.Jitterbug.base]

/-- A wave that comes back when any one of the phases goes once round. -/
def Wave (m : Fin 3 → ℝ) : Prop := ∀ i, ∃ n : ℤ, m ⬝ᵥ RH.Jitterbug.base 1 i = n

/-- The four least waves. -/
def least : Fin 4 → Fin 3 → ℝ := ![![1 / 2, 1 / 2, 1 / 2], ![-(1 / 2), 1 / 2, 1 / 2], ![1 / 2, -(1 / 2), 1 / 2], ![1 / 2, 1 / 2, -(1 / 2)]]

theorem least_lay (v : Fin 3 → ℝ) : (fun j => least j ⬝ᵥ lay v) = ![v 0 + v 1 + v 2, v 0, v 1, v 2] := by
  funext j; rw [lay_eq]; fin_cases j <;> simp [least, dotProduct, Fin.sum_univ_succ] <;> ring

theorem least_wave (j : Fin 4) : Wave (least j) := by
  intro i
  refine ⟨![![1, 1, 1], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] j i, ?_⟩
  fin_cases j <;> fin_cases i <;> simp [least, RH.Jitterbug.base, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- Three whole numbers that are odd or even together: the sum of their squares is at least `3` unless all are `0`, and `3` only if each is `±1`. -/
theorem three_odd {p q r : ℤ} (h1 : (p + q) % 2 = 0) (h2 : (q + r) % 2 = 0) (h0 : ¬(p = 0 ∧ q = 0 ∧ r = 0)) :
    3 ≤ p ^ 2 + q ^ 2 + r ^ 2 ∧ (p ^ 2 + q ^ 2 + r ^ 2 = 3 → (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1) ∧ (r = 1 ∨ r = -1)) := by
  have sq1 : ∀ x : ℤ, x ≠ 0 → 1 ≤ x ^ 2 := fun x hx => by have := sq_pos_of_ne_zero hx; omega
  have one : ∀ x : ℤ, x ^ 2 = 1 → x = 1 ∨ x = -1 := fun x hx => by
    have : (x - 1) * (x + 1) = 0 := by linear_combination hx
    rcases mul_eq_zero.1 this with h | h
    · left; omega
    · right; omega
  rcases Int.emod_two_eq_zero_or_one p with hp | hp
  · obtain ⟨a, ha⟩ : ∃ a, p = 2 * a := ⟨p / 2, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, q = 2 * b := ⟨q / 2, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, r = 2 * c := ⟨r / 2, by omega⟩
    have h4 : 1 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
      by_cases ha0 : a = 0
      · by_cases hb0 : b = 0
        · have hc0 : c ≠ 0 := fun h => h0 ⟨by omega, by omega, by omega⟩
          nlinarith [sq1 c hc0, sq_nonneg a, sq_nonneg b]
        · nlinarith [sq1 b hb0, sq_nonneg a, sq_nonneg c]
      · nlinarith [sq1 a ha0, sq_nonneg b, sq_nonneg c]
    have h5 : p ^ 2 + q ^ 2 + r ^ 2 = 4 * (a ^ 2 + b ^ 2 + c ^ 2) := by rw [ha, hb, hc]; ring
    constructor
    · omega
    · intro h; omega
  · have a1 := sq1 p (by omega); have a2 := sq1 q (by omega); have a3 := sq1 r (by omega)
    exact ⟨by omega, fun h => ⟨one p (by omega), one q (by omega), one r (by omega)⟩⟩

/-- **The least waves of the glued phases are the four and their opposites.** -/
theorem least_waves {m : Fin 3 → ℝ} (h : Wave m) (h0 : m ≠ 0) : 3 / 4 ≤ m ⬝ᵥ m ∧ (m ⬝ᵥ m = 3 / 4 ↔ ∃ j, m = least j ∨ m = -least j) := by
  obtain ⟨n0, e0⟩ := h 0
  obtain ⟨n1, e1⟩ := h 1
  obtain ⟨n2, e2⟩ := h 2
  simp [RH.Jitterbug.base, dotProduct, Fin.sum_univ_succ] at e0 e1 e2
  set p : ℤ := n1 + n2 - n0 with hp
  set q : ℤ := n0 + n2 - n1 with hq
  set r : ℤ := n0 + n1 - n2 with hr
  have x0 : m 0 = (p : ℝ) / 2 := by rw [hp]; push_cast; linarith
  have x1 : m 1 = (q : ℝ) / 2 := by rw [hq]; push_cast; linarith
  have x2 : m 2 = (r : ℝ) / 2 := by rw [hr]; push_cast; linarith
  have hs : m ⬝ᵥ m = ((p ^ 2 + q ^ 2 + r ^ 2 : ℤ) : ℝ) / 4 := by
    simp only [dotProduct, Fin.sum_univ_three, x0, x1, x2]; push_cast; ring
  have hne : ¬(p = 0 ∧ q = 0 ∧ r = 0) := by
    rintro ⟨a, b, c⟩
    refine h0 (funext fun i => ?_)
    fin_cases i
    · simpa [a] using x0
    · simpa [b] using x1
    · simpa [c] using x2
  obtain ⟨k1, k2⟩ := three_odd (p := p) (q := q) (r := r) (by omega) (by omega) hne
  have k1' : (3 : ℝ) ≤ ((p ^ 2 + q ^ 2 + r ^ 2 : ℤ) : ℝ) := by exact_mod_cast k1
  refine ⟨by rw [hs]; linarith, fun e => ?_, ?_⟩
  · have e3 : ((p ^ 2 + q ^ 2 + r ^ 2 : ℤ) : ℝ) = (3 : ℤ) := by rw [hs] at e; push_cast at e ⊢; linarith
    obtain ⟨a, b, c⟩ := k2 (by exact_mod_cast e3)
    have hm : m = ![(p : ℝ) / 2, (q : ℝ) / 2, (r : ℝ) / 2] := by funext i; fin_cases i; exacts [x0, x1, x2]
    rw [hm]
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;> rw [a, b, c]
    · exact ⟨0, Or.inl (by funext i; fin_cases i <;> simp [least])⟩
    · exact ⟨3, Or.inl (by funext i; fin_cases i <;> simp [least] <;> norm_num)⟩
    · exact ⟨2, Or.inl (by funext i; fin_cases i <;> simp [least] <;> norm_num)⟩
    · exact ⟨1, Or.inr (by funext i; fin_cases i <;> simp [least] <;> norm_num)⟩
    · exact ⟨1, Or.inl (by funext i; fin_cases i <;> simp [least] <;> norm_num)⟩
    · exact ⟨2, Or.inr (by funext i; fin_cases i <;> simp [least] <;> norm_num)⟩
    · exact ⟨3, Or.inr (by funext i; fin_cases i <;> simp [least] <;> norm_num)⟩
    · exact ⟨0, Or.inr (by funext i; fin_cases i <;> simp [least] <;> norm_num)⟩
  · rintro ⟨j, rfl | rfl⟩ <;> fin_cases j <;> simp [least, dotProduct, Fin.sum_univ_succ] <;> norm_num

/-- **They belong to the tree's twelve magnetic charges**: each least wave is whole on every one of `restCharges`. -/
theorem pair_whole (j : Fin 4) : ∀ g ∈ restCharges, ∃ n : ℤ, least j ⬝ᵥ (fun i => (g i : ℝ)) = n := by
  intro g hg
  simp only [restCharges, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases j <;>
    first
    | (refine ⟨0, ?_⟩; norm_num [least, dotProduct, Fin.sum_univ_succ]; done)
    | (refine ⟨1, ?_⟩; norm_num [least, dotProduct, Fin.sum_univ_succ]; done)
    | (refine ⟨-1, ?_⟩; norm_num [least, dotProduct, Fin.sum_univ_succ]; done)

/-! ## The weight, and how hard it holds -/

/-- The weight of the glued phases: the least waves, each once. -/
def glued (v : Fin 3 → ℝ) : ℝ := ∑ j, cos (least j ⬝ᵥ lay v)

theorem glued_eq (v : Fin 3 → ℝ) : glued v = cos (v 0 + v 1 + v 2) + cos (v 0) + cos (v 1) + cos (v 2) := by
  have h := fun j => congrFun (least_lay v) j
  simp only [glued, h]
  simp [Fin.sum_univ_succ]; ring

/-- How hard it holds a small turn. -/
def hold (v : Fin 3 → ℝ) : ℝ := ∑ j, (least j ⬝ᵥ lay v) ^ 2

theorem hold_eq (v : Fin 3 → ℝ) : hold v = (v 0 + v 1 + v 2) ^ 2 + v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  have h := fun j => congrFun (least_lay v) j
  simp only [hold, h]
  simp [Fin.sum_univ_succ]; ring

/-- **It is the squared length of the phases as they lie on the cell.** -/
theorem hold_length (v : Fin 3 → ℝ) : hold v = lay v ⬝ᵥ lay v := by
  rw [hold_eq, lay_eq]; simp [dotProduct, Fin.sum_univ_succ]; ring

/-- **The common phase is held six times as hard as one.** -/
theorem hold_six : hold (fun _ => 1) = 12 ∧ hold ![1, 0, 0] = 2 ∧ hold (fun _ => 1) / hold ![1, 0, 0] = copies 1 := by
  have h1 : hold (fun _ => 1) = 12 := by rw [hold_eq]; norm_num
  have h2 : hold ![1, 0, 0] = 2 := by rw [hold_eq]; simp; norm_num
  exact ⟨h1, h2, by rw [h1, h2, (copies_six 1).2.1]; norm_num⟩

theorem cos_small (x : ℝ) : Tendsto (fun s : ℝ => (1 - cos (s * x)) / s ^ 2) (𝓝[≠] 0) (𝓝 (x ^ 2 / 2)) := by
  have h1 : Tendsto (fun s : ℝ => sinc (s * x / 2)) (𝓝[≠] 0) (𝓝 1) := by
    have hc : Continuous fun s : ℝ => sinc (s * x / 2) := continuous_sinc.comp (by fun_prop)
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)); simpa using this
  have h2 := (h1.pow 2).const_mul (x ^ 2 / 2)
  rw [one_pow, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs : s ≠ 0 := hs
  have e2 : 1 - cos (s * x) = 2 * sin (s * x / 2) ^ 2 := by
    have := cos_sq' (s * x / 2); have h3 := cos_two_mul (s * x / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h3; rw [h3, this]; ring
  rw [e2]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [sinc_of_ne_zero (by positivity)]; field_simp

/-- **For a small turn `s v` the weight gives way by `β s² hold v / 2`.** -/
theorem glued_small (β : ℝ) (v : Fin 3 → ℝ) : Tendsto (fun s : ℝ => β * (4 - glued (s • v)) / s ^ 2) (𝓝[≠] 0) (𝓝 (β * hold v / 2)) := by
  have h : ∀ j, Tendsto (fun s : ℝ => (1 - cos (s * (least j ⬝ᵥ lay v))) / s ^ 2) (𝓝[≠] 0) (𝓝 ((least j ⬝ᵥ lay v) ^ 2 / 2)) := fun j => cos_small _
  have h2 := (tendsto_finset_sum Finset.univ fun j _ => h j).const_mul β
  have e : β * ∑ j, (least j ⬝ᵥ lay v) ^ 2 / 2 = β * hold v / 2 := by rw [hold, ← Finset.sum_div]; ring
  rw [e] at h2
  refine h2.congr fun s => ?_
  have hl : ∀ j, least j ⬝ᵥ lay (s • v) = s * (least j ⬝ᵥ lay v) := fun j => by
    have : lay (s • v) = s • lay v := by simp only [lay_eq]; funext i; fin_cases i <;> simp <;> ring
    rw [this, dotProduct_smul, smul_eq_mul]
  rw [glued, ← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [hl]
  simp; ring

/-- **On the cells' lattice**: a field common to the three phases, through the triangles of `D₄`. For each point, which has the volume two, the weight gives way by half of `24 β` times the squared field for each unit of volume: `1/e² = 24 β`. One phase alone has `4 β`. -/
theorem cell_strength (β : ℝ) (F : Fin 6 → ℝ) :
    β / 2 * ((corners.map fun p => hold fun _ => 1 / 2 * ∑ i, F i * (part i p : ℝ)).sum / 6) / 2 = 24 * β / 2 * ∑ i, F i ^ 2 ∧
      β / 2 * ((corners.map fun p => hold ![1 / 2 * ∑ i, F i * (part i p : ℝ), 0, 0]).sum / 6) / 2 = 4 * β / 2 * ∑ i, F i ^ 2 := by
  have e1 : ∀ x : ℝ, hold (fun _ => x) = 12 * x ^ 2 := fun x => by rw [hold_eq]; ring
  have e2 : ∀ x : ℝ, hold ![x, 0, 0] = 2 * x ^ 2 := fun x => by rw [hold_eq]; simp; ring
  have h := triangles_even F
  simp only [e1, e2, List.sum_map_mul_left]
  constructor
  · linear_combination 3 * β * h
  · linear_combination β / 2 * h

/-! ## The lattice of the glued cells -/

section Lattice

variable {E P : Type*} [Fintype E] [Fintype P] (D : P → E → ℤ)

/-- The sum of the least waves over all the plaquettes. -/
def gluedSum (A : E → Fin 3 → Ang) : ℝ :=
  ∑ p, (cosA (∑ h, round D (fun e => A e h) p) + ∑ h, cosA (round D (fun e => A e h) p))

/-- The partition function of the glued cells. -/
def gluedZ (β : ℝ) : ℝ := ∫ A : E → Fin 3 → Ang, exp (β * gluedSum D A)

theorem gluedSum_cont : Continuous (gluedSum D) := by
  have hr : ∀ h p, Continuous fun A : E → Fin 3 → Ang => round D (fun e => A e h) p := fun h p => by
    unfold round
    exact continuous_finset_sum _ fun e _ => ((continuous_apply h).comp (continuous_apply e)).zsmul _
  unfold gluedSum
  exact continuous_finset_sum _ fun p _ => (cosA_cont.comp (continuous_finset_sum _ fun h _ => hr h p)).add (continuous_finset_sum _ fun h _ => cosA_cont.comp (hr h p))

/-- **A finite lattice of the glued cells has no corner.** -/
theorem glued_finite (β : ℝ) : DifferentiableAt ℝ (fun β => log (gluedZ D β)) β := by
  have h : integrableExpSet (gluedSum D) (volume : Measure (E → Fin 3 → Ang)) = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    have hc : Continuous fun A : E → Fin 3 → Ang => exp (t * gluedSum D A) := Real.continuous_exp.comp (continuous_const.mul (gluedSum_cont D))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : β ∈ interior (integrableExpSet (gluedSum D) (volume : Measure (E → Fin 3 → Ang))) := by rw [h, interior_univ]; exact Set.mem_univ β
  exact (analyticAt_cgf h2).differentiableAt

end Lattice

/-! ## What the corner selects -/

/-- **A corner selects**: if `b` answers to two totals it answers to every total between them, and nothing else does. -/
theorem corner_selects {F : ℝ → ℝ} {b T T' s : ℝ} (h : Answers F T b) (h' : Answers F T' b) (h1 : T < s) (h2 : s < T') : Answers F s b ∧ ∀ c, Answers F s c → c = b := by
  constructor
  · intro c
    have a := h c
    have a' := h' c
    rcases le_total b c with hc | hc
    · nlinarith [mul_nonneg (sub_nonneg.2 h2.le) (sub_nonneg.2 hc)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 hc)]
  · intro c hc
    have a := h c
    have a' := h' c
    have d := hc b
    rcases lt_trichotomy c b with hl | hl | hl
    · nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 hl), mul_pos (sub_pos.2 h1) (sub_pos.2 hl)]
    · exact hl
    · nlinarith [mul_pos (sub_pos.2 h2) (sub_pos.2 hl), mul_pos (sub_pos.2 h1) (sub_pos.2 hl)]

/-- `1/α` of light common to the three phases on the cells, for an electron with `k` units. -/
def cellInv (β : ℝ) (k : ℕ) : ℝ := 4 * π * (24 * β) / (k : ℝ) ^ 2

/-- **The corner of the cells selects one strength.** Let the cell be the one that is selected with no averaging, and let the glued cells without end, lattices `L = 0, 1, 2, …`, have the free energy `F` with a corner at `βc`, slopes `T < T'`. Then every total between answers to `βc` and to nothing else, so to the one value `4π · 24 βc`;
and that is `copies` times what one phase alone has, six times. -/
theorem cell_corner {E P : ℕ → Type*} [∀ L, Fintype (E L)] [∀ L, Fintype (P L)] (D : ∀ L, P L → E L → ℤ) (v : ℕ → ℝ) {F : ℝ → ℝ}
    (_hF : ∀ β, Tendsto (fun L => log (gluedZ (D L) β) / v L) atTop (𝓝 (F β))) {βc T T' : ℝ} (hT : T < T') (h : Answers F T βc) (h' : Answers F T' βc)
    {e τ : ℝ} (h0 : 0 < e) (h3 : e < 3) (hτ : Answers (fun τ => max 0 (3 * τ)) e τ) :
    (∀ s ∈ Ioo T T', ∀ β, Answers F s β ↔ β = βc) ∧ (∃! u : ℝ, ∀ s ∈ Ioo T T', ∀ β, Answers F s β → cellInv β 1 = u) ∧ cellInv βc 1 = copies (exp τ) * (4 * π * (4 * βc)) ∧ ¬DifferentiableAt ℝ F βc := by
  have key : ∀ s ∈ Ioo T T', ∀ β, Answers F s β ↔ β = βc := fun s hs β =>
    ⟨(corner_selects h h' hs.1 hs.2).2 β, fun e => e ▸ (corner_selects h h' hs.1 hs.2).1⟩
  refine ⟨key, ⟨cellInv βc 1, fun s hs β hβ => by rw [(key s hs β).1 hβ], fun u hu => ?_⟩, ?_, fun hd => hT.ne (smooth_selects_nothing hd.hasDerivAt h h')⟩
  · have hm : (T + T') / 2 ∈ Ioo T T' := ⟨by linarith, by linarith⟩
    exact (hu _ hm βc ((key _ hm βc).2 rfl)).symm
  · rw [hard_six h0 h3 hτ, cellInv]; push_cast; ring

/-- **Nothing between the whole and a quarter**: an electron with more than one unit has at most a quarter. The freedom of `near_any` is gone. -/
theorem cell_sparse {βc : ℝ} (hβ : 0 < βc) {k : ℕ} (hk : 1 ≤ k) : cellInv βc k = cellInv βc 1 ∨ cellInv βc k ≤ cellInv βc 1 / 4 := by
  rcases hk.eq_or_lt with rfl | h
  · exact Or.inl rfl
  · right
    have h2 : (2 : ℝ) ≤ k := by exact_mod_cast h
    have hp : 0 < 4 * π * (24 * βc) := by positivity
    rw [cellInv, cellInv, Nat.cast_one, one_pow, div_one, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg hp.le (show (0 : ℝ) ≤ (k : ℝ) ^ 2 - 4 by nlinarith)]

end RH.SpinSlip

end
