import Vendor.Whole.Nov17.YmGapNewer.CenterSymmetry
import Vendor.Whole.Nov17.YmGapNewer.WilsonBridge

/-!
# Which turns of a sheet of links cost nothing, for any gauge group

Tom, 2026-12-28: "if energy is light it just zooms so there has to be something symetry of light vs symteyr of gluones"; "Prove the turning. Any angle for U(1), only ±1 for SU(2), in Lean; doesn't give the gap".

OpenAI's public lattice (`YangMills.Configuration g l`, `wilsonEnergy`), on `(ℤ/l)⁴`, for every closed gauge group `g`. The sheet is the set of links in the direction `a` that start at `x_a = t₀`. ym_gap has one direction (`CenterSymmetry`, 2026-11-15): an element
that commutes with the group, the same on the whole sheet, changes no plaquette. Here is the other.

* `turnSheet c a t₀`: each link of the sheet turned by its own element `c x`.
* **`free_iff`**: the energy of every field is unchanged exactly when `c` is the same all over the sheet and commutes with the whole group. `free_const_iff`: one element for the sheet is free exactly when it commutes with the group.
* **`cost_along`**: if it does not commute, there are fields of energy zero on which the turned sheet costs `l³ · price (z V z⁻¹ V⁻¹)`: one plaquette's price for every link of the sheet.

**How it goes.** All the links of one direction `j ≠ a` equal to `V` and the others one is a flat field. If the turn is free there, every turned plaquette is one (`price` is zero only at one, `chord_price`). With `V = 1` the turns at neighbouring links agree; with any `V` they commute with it.

**Triviality check.** The forward half is ym_gap's `wilsonEnergy_centerTwist`. The converse is a test on flat fields, short once the fields are named; the tree had no statement of it. It is about the energy, a function of the field. It says nothing of a mass gap.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FreeTurns

open YangMills Finset
open scoped Matrix.Norms.Frobenius

variable {g : GaugeGroup} {l : ℕ+}

/-- The links in the direction `a` that start on the sheet `x_a = t₀`, each turned by its own element. -/
def turnSheet (c : Site l → g.image) (a : Axis) (t₀ : ZMod l.val) (U : Configuration g l) : Configuration g l :=
  fun e => if e.2 = a ∧ e.1 a = t₀ then c e.1 * U e else U e

theorem turnSheet_const (z : g.image) (a : Axis) (t₀ : ZMod l.val) (U : Configuration g l) : turnSheet (fun _ => z) a t₀ U = centerTwist z a t₀ U := rfl

/-! ### The price of a plaquette -/

/-- What a plaquette costs: `1 - Re tr u/(n + 1)`. -/
def price (u : g.image) : ℝ := 1 - (u.val.val.trace).re / ((g.n + 1 : ℕ) : ℝ)

lemma price_core (u : g.image) : price u = g.core.price u := rfl

lemma price_nonneg (u : g.image) : 0 ≤ price u := (g.core.price_range u).1

@[simp] lemma price_one : price (1 : g.image) = 0 := g.core.price_one

lemma price_inv (u : g.image) : price u⁻¹ = price u := g.core.price_inv u

/-- **Only the identity is free.** -/
theorem price_zero {u : g.image} (h : price u = 0) : u = 1 := by
  have h1 : g.core.chord u ^ 2 = 2 * g.core.price u := g.core.chord_price u
  rw [← price_core, h, mul_zero] at h1
  have h2 : ‖g.core.mat u - 1‖ / Real.sqrt g.core.repDim = 0 := pow_eq_zero_iff two_ne_zero |>.1 h1
  have h3 : ‖g.core.mat u - 1‖ = 0 := by
    rcases div_eq_zero_iff.1 h2 with h | h
    · exact h
    · exact absurd h (Real.sqrt_pos.2 (by exact_mod_cast g.core.dimPos)).ne'
  have h4 : g.core.mat u = g.core.mat 1 := sub_eq_zero.1 (norm_eq_zero.1 h3)
  exact g.core.mat_injective h4

lemma energy_price (U : Configuration g l) : wilsonEnergy U = ∑ p : Site l × Directions, price (plaquette U p.1 p.2.val.1 p.2.val.2) := rfl

/-- A field of energy zero is flat. -/
lemma flat_of_energy {U : Configuration g l} (h : wilsonEnergy U = 0) (x : Site l) {i j : Axis} (hij : i < j) : plaquette U x i j = 1 := by
  rw [energy_price] at h
  exact price_zero ((Finset.sum_eq_zero_iff_of_nonneg fun p _ => price_nonneg _).1 h (x, ⟨(i, j), hij⟩) (Finset.mem_univ _))

/-! ### The flat fields along one direction -/

/-- Every link of the direction `j` is `V`, the others are one. -/
def along (j : Axis) (V : g.image) : Configuration g l := fun e => if e.2 = j then V else 1

lemma along_flat (j : Axis) (V : g.image) (x : Site l) (i k : Axis) : plaquette (along (l := l) j V) x i k = 1 := by
  unfold plaquette along
  by_cases hi : i = j <;> by_cases hk : k = j <;> simp [hi, hk]

theorem energy_along (j : Axis) (V : g.image) : wilsonEnergy (along (l := l) j V) = 0 := by
  rw [energy_price]
  exact Finset.sum_eq_zero fun p _ => by rw [along_flat, price_one]

lemma shift_ne {a k : Axis} (h : k ≠ a) (x : Site l) (t : ZMod l.val) : (x + (Pi.single k t : Site l)) a = x a := by
  rw [Pi.add_apply, Pi.single_apply, if_neg (Ne.symm h), add_zero]

/-- What the direction `k` holds in the field `along j V`. -/
def side (j : Axis) (V : g.image) (k : Axis) : g.image := if k = j then V else 1

/-- A plaquette that leaves the sheet's direction first, on the sheet. -/
lemma turned_first (c : Site l → g.image) {a k : Axis} (hk : k ≠ a) {t₀ : ZMod l.val} (j : Axis) (hj : j ≠ a) (V : g.image) {x : Site l} (hx : x a = t₀) :
    plaquette (turnSheet c a t₀ (along j V)) x a k = c x * side j V k * (c (x + Pi.single k 1))⁻¹ * (side j V k)⁻¹ := by
  have h1 := shift_ne hk x 1
  simp only [plaquette, turnSheet, along, side, h1, hx, hk, Ne.symm hj, true_and, false_and, if_true, if_false, mul_one]
  group

/-- A plaquette that comes back along the sheet's direction. -/
lemma turned_second (c : Site l → g.image) {a k : Axis} (hk : k ≠ a) {t₀ : ZMod l.val} (j : Axis) (hj : j ≠ a) (V : g.image) {x : Site l} (hx : x a = t₀) :
    plaquette (turnSheet c a t₀ (along j V)) x k a = (c x * side j V k * (c (x + Pi.single k 1))⁻¹ * (side j V k)⁻¹)⁻¹ := by
  have h1 := shift_ne hk x 1
  simp only [plaquette, turnSheet, along, side, h1, hx, hk, Ne.symm hj, true_and, false_and, if_true, if_false, mul_one]
  group

/-- Off the sheet nothing is turned. -/
lemma turned_off (c : Site l → g.image) {a : Axis} {t₀ : ZMod l.val} (U : Configuration g l) {x : Site l} {i k : Axis} (hik : i ≠ k) (h : ¬(x a = t₀ ∧ (i = a ∨ k = a))) :
    plaquette (turnSheet c a t₀ U) x i k = plaquette U x i k := by
  have h1 : ¬(i = a ∧ x a = t₀) := fun hc => h ⟨hc.2, Or.inl hc.1⟩
  have h2 : ¬(k = a ∧ x a = t₀) := fun hc => h ⟨hc.2, Or.inr hc.1⟩
  have h3 : ¬(k = a ∧ (x + (Pi.single i 1 : Site l)) a = t₀) := fun hc => h2 ⟨hc.1, by rw [shift_ne (fun e => hik (e.trans hc.1.symm))] at hc; exact hc.2⟩
  have h4 : ¬(i = a ∧ (x + (Pi.single k 1 : Site l)) a = t₀) := fun hc => h1 ⟨hc.1, by rw [shift_ne (fun e => hik (hc.1.trans e.symm))] at hc; exact hc.2⟩
  simp only [plaquette, turnSheet, h1, h2, h3, h4, if_false]

/-! ### Free turns -/

/-- A function that agrees at neighbours on the sheet is constant on it. -/
lemma const_of_steps {f : Site l → g.image} {a : Axis} {t₀ : ZMod l.val} (h : ∀ x, x a = t₀ → ∀ j ≠ a, f (x + Pi.single j 1) = f x) {x y : Site l} (hx : x a = t₀) (hy : y a = t₀) : f y = f x := by
  have : NeZero l.val := ⟨l.pos.ne'⟩
  have s1 : ∀ (n : ℕ) (x : Site l), x a = t₀ → ∀ j ≠ a, f (x + Pi.single j (n : ZMod l.val)) = f x := fun n => by
    induction n with
    | zero => intro x _ j _; simp
    | succ n ih =>
      intro x hx j hj
      have e : x + (Pi.single j ((n + 1 : ℕ) : ZMod l.val) : Site l) = x + Pi.single j (n : ZMod l.val) + Pi.single j 1 := by
        rw [add_assoc, ← Pi.single_add]; push_cast; rfl
      rw [e, h _ (by rw [shift_ne hj]; exact hx) j hj, ih x hx j hj]
  have s2 : ∀ (d : ZMod l.val) (x : Site l), x a = t₀ → ∀ j ≠ a, f (x + Pi.single j d) = f x := fun d x hx j hj => by
    have := s1 d.val x hx j hj
    rwa [ZMod.natCast_zmod_val] at this
  have s3 : ∀ s : Finset Axis, a ∉ s → (x + ∑ j ∈ s, (Pi.single j (y j - x j) : Site l)) a = t₀ ∧ f (x + ∑ j ∈ s, (Pi.single j (y j - x j) : Site l)) = f x := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; simp [hx]
    | insert j s hj ih =>
      intro ha
      have hja : j ≠ a := fun e => ha (e ▸ Finset.mem_insert_self j s)
      obtain ⟨h1, h2⟩ := ih fun hs => ha (Finset.mem_insert_of_mem hs)
      rw [Finset.sum_insert hj, add_comm (Pi.single j (y j - x j) : Site l), ← add_assoc]
      exact ⟨by rw [shift_ne hja]; exact h1, by rw [s2 _ _ h1 j hja, h2]⟩
  have e : y = x + ∑ j ∈ Finset.univ.erase a, (Pi.single j (y j - x j) : Site l) := by
    funext i
    rw [Pi.add_apply, Finset.sum_apply]
    by_cases hi : i = a
    · subst hi
      rw [Finset.sum_eq_zero fun j hj => Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj).symm _, add_zero, hx, hy]
    · rw [Finset.sum_eq_single i (fun j _ hj => Pi.single_eq_of_ne hj.symm _) fun hc => absurd (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩) hc, Pi.single_eq_same]
      ring
  rw [e]
  exact (s3 _ (Finset.notMem_erase a _)).2

/-- If the turn costs nothing, neighbouring turns are carried into each other by every element. -/
lemma carried_of_free {c : Site l → g.image} {a : Axis} {t₀ : ZMod l.val} (h : ∀ U, wilsonEnergy (turnSheet c a t₀ U) = wilsonEnergy U) {x : Site l} (hx : x a = t₀) {j : Axis} (hj : j ≠ a) (V : g.image) :
    c x * V = V * c (x + Pi.single j 1) := by
  have h0 : wilsonEnergy (turnSheet c a t₀ (along j V)) = 0 := by rw [h, energy_along]
  have key : c x * V * (c (x + Pi.single j 1))⁻¹ * V⁻¹ = 1 := by
    rcases lt_or_gt_of_ne hj with hlt | hlt
    · have h1 := flat_of_energy h0 x hlt
      rw [turned_second c hj j hj V hx, inv_eq_one] at h1
      simpa only [side, if_true] using h1
    · have h1 := flat_of_energy h0 x hlt
      rw [turned_first c hj j hj V hx] at h1
      simpa only [side, if_true] using h1
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at key
  exact key

/-- **Which turns of a sheet cost nothing**: those that are the same all over the sheet and commute with the whole group. For every closed gauge group and every size of lattice. -/
theorem free_iff (c : Site l → g.image) (a : Axis) (t₀ : ZMod l.val) :
    (∀ U, wilsonEnergy (turnSheet c a t₀ U) = wilsonEnergy U) ↔ (∀ x y, x a = t₀ → y a = t₀ → c x = c y) ∧ ∀ x, x a = t₀ → ∀ h, c x * h = h * c x := by
  constructor
  · intro h
    have h1 : ∀ x, x a = t₀ → ∀ j ≠ a, c (x + Pi.single j 1) = c x := fun x hx j hj => by
      have := carried_of_free h hx hj 1
      rw [mul_one, one_mul] at this; exact this.symm
    refine ⟨fun x y hx hy => const_of_steps h1 hy hx, fun x hx V => ?_⟩
    obtain ⟨j, hj⟩ := exists_ne a
    rw [carried_of_free h hx hj V, h1 x hx j hj]
  · rintro ⟨h1, h2⟩ U
    have e : turnSheet c a t₀ U = centerTwist (c fun _ => t₀) a t₀ U := by
      funext e
      unfold turnSheet centerTwist
      split_ifs with he
      · rw [h1 e.1 (fun _ => t₀) he.2 rfl]
      · rfl
    rw [e]
    exact wilsonEnergy_centerTwist (h2 _ rfl) a t₀ U

/-- **One element for the whole sheet** is free exactly when it commutes with the group. -/
theorem free_const_iff (z : g.image) (a : Axis) (t₀ : ZMod l.val) : (∀ U : Configuration g l, wilsonEnergy (centerTwist z a t₀ U) = wilsonEnergy U) ↔ ∀ h, z * h = h * z := by
  have h : (∀ U : Configuration g l, wilsonEnergy (centerTwist z a t₀ U) = wilsonEnergy U) ↔ _ := free_iff (fun _ => z) a t₀
  exact h.trans ⟨fun h1 => h1.2 (fun _ => t₀) rfl, fun h1 => ⟨fun _ _ _ _ => rfl, fun _ _ => h1⟩⟩

/-! ### What the other turns cost -/

/-- The sheet has `l³` sites. -/
lemma card_sheet (a : Axis) (t₀ : ZMod l.val) : (Finset.univ.filter fun x : Site l => x a = t₀).card = (l : ℕ) ^ 3 := by
  have : NeZero l.val := ⟨l.pos.ne'⟩
  have e : (Finset.univ.filter fun x : Site l => x a = t₀) = Fintype.piFinset fun i => if i = a then ({t₀} : Finset (ZMod l.val)) else Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hx i
      split_ifs with hi
      · subst hi; exact Finset.mem_singleton.2 hx
      · exact Finset.mem_univ _
    · intro hx
      have := hx a
      rwa [if_pos rfl, Finset.mem_singleton] at this
  have hc : ∀ i : Axis, (if i = a then ({t₀} : Finset (ZMod l.val)) else Finset.univ).card = if i = a then 1 else (l : ℕ) := fun i => by
    split_ifs
    · exact Finset.card_singleton _
    · rw [Finset.card_univ, ZMod.card]
  rw [e, Fintype.card_piFinset]
  simp only [hc]
  rw [Fin.prod_univ_four]
  fin_cases a <;> simp <;> ring

/-- **What a turn that does not commute costs**: on the flat field `V` along `j` the turned sheet costs `l³` times the price of `z V z⁻¹ V⁻¹`, where the field alone costs nothing (`energy_along`). -/
theorem cost_along (z V : g.image) {a j : Axis} (hj : j ≠ a) (t₀ : ZMod l.val) :
    wilsonEnergy (centerTwist z a t₀ (along (l := l) j V)) = (l : ℝ) ^ 3 * price (z * V * z⁻¹ * V⁻¹) := by
  set P := price (z * V * z⁻¹ * V⁻¹) with hP
  have hterm : ∀ (x : Site l) (d : Directions), price (plaquette (turnSheet (fun _ => z) a t₀ (along j V)) x d.val.1 d.val.2) =
      if x a = t₀ ∧ ((d.val.1 = a ∧ d.val.2 = j) ∨ (d.val.1 = j ∧ d.val.2 = a)) then P else 0 := fun x d => by
    obtain ⟨⟨i, k⟩, hik⟩ := d
    have hik' : i ≠ k := ne_of_lt hik
    show price (plaquette _ x i k) = if x a = t₀ ∧ ((i = a ∧ k = j) ∨ (i = j ∧ k = a)) then P else 0
    by_cases hs : x a = t₀ ∧ (i = a ∨ k = a)
    · obtain ⟨hx, hi | hk⟩ := hs
      · subst hi
        rw [turned_first _ hik'.symm j hj V hx]
        by_cases hkj : k = j
        · rw [if_pos ⟨hx, Or.inl ⟨rfl, hkj⟩⟩]; simp only [side, if_pos hkj, hP]
        · rw [if_neg fun hc => hc.2.elim (fun h => hkj h.2) fun h => hik' h.2.symm]; simp [side, hkj]
      · subst hk
        rw [turned_second _ hik' j hj V hx, price_inv]
        by_cases hij : i = j
        · rw [if_pos ⟨hx, Or.inr ⟨hij, rfl⟩⟩]; simp only [side, if_pos hij, hP]
        · rw [if_neg fun hc => hc.2.elim (fun h => hik' h.1) fun h => hij h.1]; simp [side, hij]
    · rw [turned_off _ _ hik' hs, along_flat, price_one, if_neg fun hc => hs ⟨hc.1, hc.2.imp (fun h => h.1) fun h => h.2⟩]
  have hsum : ∀ x : Site l, ∑ d : Directions, (if x a = t₀ ∧ ((d.val.1 = a ∧ d.val.2 = j) ∨ (d.val.1 = j ∧ d.val.2 = a)) then P else 0) = if x a = t₀ then P else 0 := fun x => by
    by_cases hx : x a = t₀
    · simp only [hx, true_and, if_true]
      rcases lt_or_gt_of_ne hj with hlt | hlt
      · rw [Finset.sum_eq_single (⟨(j, a), hlt⟩ : Directions) (fun d _ hd => if_neg fun hc => ?_) fun hc => absurd (Finset.mem_univ _) hc, if_pos (Or.inr ⟨rfl, rfl⟩)]
        rcases hc with hc | hc
        · have := d.property; rw [hc.1, hc.2] at this; exact lt_asymm hlt this
        · exact hd (Subtype.ext (Prod.ext hc.1 hc.2))
      · rw [Finset.sum_eq_single (⟨(a, j), hlt⟩ : Directions) (fun d _ hd => if_neg fun hc => ?_) fun hc => absurd (Finset.mem_univ _) hc, if_pos (Or.inl ⟨rfl, rfl⟩)]
        rcases hc with hc | hc
        · exact hd (Subtype.ext (Prod.ext hc.1 hc.2))
        · have := d.property; rw [hc.1, hc.2] at this; exact lt_asymm hlt this
    · simp only [hx, false_and, if_false, Finset.sum_const_zero]
  rw [← turnSheet_const, energy_price, Fintype.sum_prod_type]
  simp only [hterm, hsum]
  rw [← Finset.sum_filter, Finset.sum_const, card_sheet, nsmul_eq_mul]
  push_cast; ring

end RH.FreeTurns

end
