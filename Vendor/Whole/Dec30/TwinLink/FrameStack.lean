import Vendor.Whole.Dec27.SeedShell.Seed
import Vendor.Whole.Dec25.AbcStacking.ColourStack
import Vendor.Whole.Dec25.AbcStacking.Stacking

/-!
# The twelve frames along a three-fold axis: `B A C` in the close packing, `B C B C` in the icosahedron, one twist

Tom, 2026-12-30: "what about icosin and the abc", "prove it".

The jitterbug carries the twelve contacts of the close packing to the twelve vertices of the icosahedron, which are the axes
of the twelve fifth units, the frames (`RH.SeedShell.stretch`, `vertex_contact`). Seen along `(1, 1, 1)` a point has a height,
`v₀ + v₁ + v₂`, and a place in the plane read by the AbcStacking folder's stacking factor `F = v₀ + ω v₁ + ω² v₂`
(`RH.AbcStacking.factor`), whose cube is `⟨−E₆/512, −(3√3/2) h⟩` with `E₆`'s cubic and the handedness `h`
(`RH.AbcStacking.factor_cube`). The sign of `E₆` says which of the two triangle positions, `B` or `C`, a point is over; `h = 0`
says it is over a pure position, without twist.

* **`cubocta_stack`**: in the close packing (`t = 1`) the twelve contacts are `3 + 6 + 3` along the axis
  (`RH.ColourStack.twelve_neighbours`): three at height `2` over `B` (`E₆ = 512`), the hexagon at height `0` over `A` (`E₆ = 0`),
  three at height `−2` over `C` (`E₆ = −512`). The triangles have no twist; the hexagon alternates `h = ±2`, its two triangles.
* **`golden_stack`**: at the golden stage (`t = φ`) the hexagon's two triangles leave the middle, and the twelve are
  `3 + 3 + 3 + 3` at heights `φ², φ⁻¹, −φ⁻¹, −φ²` (ratio `φ³`), the `h = −2` triangle going up. `E₆` alternates in sign down the
  axis: `B C B C`. **Every one of the twelve has `E₆ = 256 √5 h`**.
* **`mirror_stack`**: at the other golden stage (`t = φ⁻¹`) the heights are `φ, φ⁻², −φ⁻², −φ`, the `h = +2` triangle goes up,
  again `B C B C`, and **every one has `E₆ = −256 √5 h`**.
* **`twist_factor`**: so the stacking factors of all twelve cube onto one line, `F³ = h (−√5 − 3√3 i)/2` at `φ` and
  `F³ = h (√5 − 3√3 i)/2` at `φ⁻¹`, mirror images. All twelve vertices are turned off their pure positions by one angle, and the
  two icosahedra of the jitterbug are its two hands: the twist of `golden_neighbours` (`tw`, opposite at `φ` and `φ⁻¹`), seen
  as a stacking.
* **`frames_stack`**: the twelve frames' axes (`axisOf z` for the fifth units `z`) lie in the four layers, with `E₆ = 256 √5 h`.

**What it teaches.** The close packing stacks `B A C`; the icosahedron, its golden stage, stacks `B C B C`: the middle layer `A`
is the one that splits, into the two triangles of the hexagon, and they take the two positions. The stacking order of the
icosahedron is the twist, and its hand is the sign in front of `√5`, which the two golden stages `φ` and `−1/φ` choose
oppositely.

**What was there**, used by name: `RH.SeedShell.stretch`, `vertex_contact`, `gold`, `gold_cm`, `gold_injective` (Dec27);
`RH.ColourStack.steps`, `height`, `twelve_neighbours` (Dec25); `RH.AbcStacking.hand`, `factor`, `factor_cube`,
`RH.HalphenFlow.e6` (Dec25); `RH.Connect.H4Fold.inv_gold_eq`.

**Triviality check.** The values are a table over twelve contacts in `ℤ[φ]`, checked by the kernel, and `φ² = φ + 1`. The
content is the reading: that `E₆` and `h`, the AbcStacking folder's position and hand, are in one fixed ratio over all twelve
vertices at each golden stage, `±√5`, and in none at the close packing.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open GoldenIcosian RH.SeedShell RH.TwelveRound Real

attribute [-instance] Classical.decEq Classical.propDecidable

local notation "φ" => goldenRatio

/-- The height along `(1, 1, 1)`. -/
def htR (v : Jitterbug.V3) : ℝ := v 0 + v 1 + v 2

/-- The handedness of a point: `RH.AbcStacking.hand` on its three coordinates. -/
def handR (v : Jitterbug.V3) : ℝ := RH.AbcStacking.hand (v 0) (v 1) (v 2)

/-- `E₆`'s cubic on a point, `RH.HalphenFlow.e6` on its coordinates: its sign is the position `B` or `C`. -/
def e6R (v : Jitterbug.V3) : ℝ := RH.HalphenFlow.e6 (v 0) (v 1) (v 2)

/-- The stacking factor of a point, `RH.AbcStacking.factor` on its coordinates: the point seen along `(1, 1, 1)`. -/
def factorR (v : Jitterbug.V3) : ℂ := RH.AbcStacking.factor (v 0) (v 1) (v 2)

/-- The handedness of a contact, in whole numbers. -/
def handI (c : Fin 3 → ℤ) : ℤ := (c 0 - c 1) * (c 1 - c 2) * (c 2 - c 0)

/-- A coordinate of the stage `gold t`, in `ℤ[φ]`. -/
def sZ (t : Z2) (c : Fin 3 → ℤ) (i : Fin 3) : Z2 := if c (i + 2) = 0 then (c i, 0) else cm (c i, 0) t

/-- The height in `ℤ[φ]`. -/
def htZ (t : Z2) (c : Fin 3 → ℤ) : Z2 := sZ t c 0 + sZ t c 1 + sZ t c 2

/-- The handedness in `ℤ[φ]`. -/
def handZ (t : Z2) (c : Fin 3 → ℤ) : Z2 := cm (cm (sZ t c 0 - sZ t c 1) (sZ t c 1 - sZ t c 2)) (sZ t c 2 - sZ t c 0)

/-- `E₆`'s cubic, without its `256`, in `ℤ[φ]`. -/
def e6Z (t : Z2) (c : Fin 3 → ℤ) : Z2 :=
  cm (cm (sZ t c 0 + sZ t c 1 - (sZ t c 2 + sZ t c 2)) (sZ t c 1 + sZ t c 2 - (sZ t c 0 + sZ t c 0)))
    (sZ t c 2 + sZ t c 0 - (sZ t c 1 + sZ t c 1))

theorem gold_add_z2 (x y : Z2) : gold (x + y) = gold x + gold y := by
  simp only [gold, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem gold_sub_z2 (x y : Z2) : gold (x - y) = gold x - gold y := by
  simp only [gold, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem gold_neg_z2 (x : Z2) : gold (-x) = -gold x := by
  simp only [gold, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

theorem stretch_gold (t : Z2) (c : Fin 3 → ℤ) (i : Fin 3) : stretch (gold t) c i = gold (sZ t c i) := by
  unfold stretch sZ
  split_ifs
  · simp [gold]
  · rw [gold_cm]; simp [gold]

theorem readings_gold (t : Z2) (c : Fin 3 → ℤ) :
    htR (stretch (gold t) c) = gold (htZ t c) ∧ handR (stretch (gold t) c) = gold (handZ t c) ∧
    e6R (stretch (gold t) c) = 256 * gold (e6Z t c) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [htR, htZ, stretch_gold, gold_add_z2]
  · simp only [handR, RH.AbcStacking.hand, handZ, stretch_gold, gold_cm, gold_sub_z2]
  · simp only [e6R, RH.HalphenFlow.e6, e6Z, stretch_gold, gold_cm, gold_sub_z2, gold_add_z2]; ring

theorem factor_cube_R (v : Jitterbug.V3) : factorR v ^ 3 = ⟨-(e6R v) / 512, -(3 * √3 / 2 * handR v)⟩ :=
  RH.AbcStacking.factor_cube _ _ _

/-- The three stages and `√5` in `ℤ[φ]`. -/
theorem gold_stages : gold (1, 0) = 1 ∧ gold (0, 1) = φ ∧ gold (-1, 1) = φ⁻¹ ∧ gold (-1, 2) = √5 := by
  refine ⟨by simp [gold], by simp [gold], ?_, ?_⟩
  · rw [RH.Connect.H4Fold.inv_gold_eq]; simp only [gold]; push_cast; ring
  · simp only [gold]; push_cast; rw [Real.goldenRatio]; ring

/-- The golden values that occur. -/
theorem gold_values :
    gold (2, 0) = 2 ∧ gold (-2, 0) = -2 ∧ gold 0 = 0 ∧ gold (1, 0) = 1 ∧ gold (-1, 0) = -1 ∧
    gold (1, 1) = φ ^ 2 ∧ gold (-1, -1) = -φ ^ 2 ∧ gold (1, -1) = -φ⁻¹ ∧ gold (-1, 1) = φ⁻¹ ∧
    gold (1, 2) = φ ^ 3 ∧ gold (-1, -2) = -φ ^ 3 ∧
    gold (0, 1) = φ ∧ gold (0, -1) = -φ ∧ gold (2, -1) = φ⁻¹ ^ 2 ∧ gold (-2, 1) = -φ⁻¹ ^ 2 ∧
    gold (3, -2) = -φ⁻¹ ^ 3 ∧ gold (-3, 2) = φ⁻¹ ^ 3 := by
  have hs := goldenRatio_sq
  have hi := RH.Connect.H4Fold.inv_gold_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [gold, hi, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, Prod.fst_zero, Prod.snd_zero]
  · ring
  · ring
  · ring
  · ring
  · ring
  · linear_combination (-1 : ℝ) * hs
  · linear_combination hs
  · ring
  · ring
  · linear_combination (-(φ + 1)) * hs
  · linear_combination (φ + 1) * hs
  · ring
  · ring
  · linear_combination (-1 : ℝ) * hs
  · linear_combination hs
  · linear_combination (φ - 2) * hs
  · linear_combination (2 - φ) * hs

/-- **The kernel's table** over the twelve contacts, at the stages `1`, `φ`, `φ⁻¹`. -/
theorem stack_table : contacts 2 = RH.ColourStack.steps ∧
    ((contacts 2).filter fun c => RH.ColourStack.height c = 0 ∧ handI c = 2).card = 3 ∧
    ((contacts 2).filter fun c => RH.ColourStack.height c = 0 ∧ handI c = -2).card = 3 ∧
    ∀ c ∈ contacts 2,
      (RH.ColourStack.height c = 1 ∧ htZ (1, 0) c = (2, 0) ∧ handZ (1, 0) c = 0 ∧ e6Z (1, 0) c = (2, 0) ∧
        htZ (0, 1) c = (1, 1) ∧ handZ (0, 1) c = (1, 0) ∧ htZ (-1, 1) c = (0, 1) ∧ handZ (-1, 1) c = (3, -2)) ∨
      (RH.ColourStack.height c = -1 ∧ htZ (1, 0) c = (-2, 0) ∧ handZ (1, 0) c = 0 ∧ e6Z (1, 0) c = (-2, 0) ∧
        htZ (0, 1) c = (-1, -1) ∧ handZ (0, 1) c = (-1, 0) ∧ htZ (-1, 1) c = (0, -1) ∧ handZ (-1, 1) c = (-3, 2)) ∨
      (RH.ColourStack.height c = 0 ∧ handI c = 2 ∧ htZ (1, 0) c = 0 ∧ handZ (1, 0) c = (2, 0) ∧ e6Z (1, 0) c = 0 ∧
        htZ (0, 1) c = (1, -1) ∧ handZ (0, 1) c = (1, 2) ∧ htZ (-1, 1) c = (2, -1) ∧ handZ (-1, 1) c = (1, 0)) ∨
      (RH.ColourStack.height c = 0 ∧ handI c = -2 ∧ htZ (1, 0) c = 0 ∧ handZ (1, 0) c = (-2, 0) ∧ e6Z (1, 0) c = 0 ∧
        htZ (0, 1) c = (-1, 1) ∧ handZ (0, 1) c = (-1, -2) ∧ htZ (-1, 1) c = (-2, 1) ∧ handZ (-1, 1) c = (-1, 0)) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **One ratio at each golden stage**: `E₆ = √5 h` at `φ`, `E₆ = −√5 h` at `φ⁻¹`, in `ℤ[φ]`. -/
theorem twist_table : ∀ c ∈ contacts 2,
    e6Z (0, 1) c = cm (-1, 2) (handZ (0, 1) c) ∧ e6Z (-1, 1) c = -cm (-1, 2) (handZ (-1, 1) c) := by
  decide +kernel

/-- **The close packing along `(1, 1, 1)`: `B`, `A`, `C`.** Three contacts at height `2` over `B`, the hexagon of six at height
`0` over `A`, its two triangles of hand `±2`, three at height `−2` over `C`. -/
theorem cubocta_stack :
    (RH.ColourStack.steps.filter fun x => RH.ColourStack.height x = 1).card = 3 ∧
    (RH.ColourStack.steps.filter fun x => RH.ColourStack.height x = 0).card = 6 ∧
    (RH.ColourStack.steps.filter fun x => RH.ColourStack.height x = -1).card = 3 ∧
    ((contacts 2).filter fun c => RH.ColourStack.height c = 0 ∧ handI c = 2).card = 3 ∧
    ((contacts 2).filter fun c => RH.ColourStack.height c = 0 ∧ handI c = -2).card = 3 ∧
    ∀ c ∈ contacts 2,
      (RH.ColourStack.height c = 1 ∧ htR (stretch 1 c) = 2 ∧ handR (stretch 1 c) = 0 ∧ e6R (stretch 1 c) = 512) ∨
      (RH.ColourStack.height c = -1 ∧ htR (stretch 1 c) = -2 ∧ handR (stretch 1 c) = 0 ∧ e6R (stretch 1 c) = -512) ∨
      (RH.ColourStack.height c = 0 ∧ handI c = 2 ∧ htR (stretch 1 c) = 0 ∧ handR (stretch 1 c) = 2 ∧ e6R (stretch 1 c) = 0) ∨
      (RH.ColourStack.height c = 0 ∧ handI c = -2 ∧ htR (stretch 1 c) = 0 ∧ handR (stretch 1 c) = -2 ∧
        e6R (stretch 1 c) = 0) := by
  obtain ⟨-, -, h0, -, h1, hm⟩ := RH.ColourStack.twelve_neighbours
  refine ⟨h1, h0, hm, stack_table.2.1, stack_table.2.2.1, fun c hc => ?_⟩
  have hr := readings_gold (1, 0) c
  rw [gold_stages.1] at hr
  obtain ⟨v2, vm2, v0, -⟩ := gold_values
  rcases stack_table.2.2.2 c hc with ⟨h, hh, hd, he, -⟩ | ⟨h, hh, hd, he, -⟩ | ⟨h, hi, hh, hd, he, -⟩ | ⟨h, hi, hh, hd, he, -⟩
  · refine Or.inl ⟨h, ?_, ?_, ?_⟩
    · rw [hr.1, hh, v2]
    · rw [hr.2.1, hd, v0]
    · rw [hr.2.2, he, v2]; norm_num
  · refine Or.inr (Or.inl ⟨h, ?_, ?_, ?_⟩)
    · rw [hr.1, hh, vm2]
    · rw [hr.2.1, hd, v0]
    · rw [hr.2.2, he, vm2]; norm_num
  · refine Or.inr (Or.inr (Or.inl ⟨h, hi, ?_, ?_, ?_⟩))
    · rw [hr.1, hh, v0]
    · rw [hr.2.1, hd, v2]
    · rw [hr.2.2, he, v0]; norm_num
  · refine Or.inr (Or.inr (Or.inr ⟨h, hi, ?_, ?_, ?_⟩))
    · rw [hr.1, hh, v0]
    · rw [hr.2.1, hd, vm2]
    · rw [hr.2.2, he, v0]; norm_num

/-- **The icosahedron along `(1, 1, 1)`: `B C B C`, one twist.** At the golden stage the twelve are three each at the heights
`φ², φ⁻¹, −φ⁻¹, −φ²`, the hexagon's `h = −2` triangle going up, and every one has `E₆ = 256 √5 h`. -/
theorem golden_stack : ∀ c ∈ contacts 2,
    ((RH.ColourStack.height c = 1 ∧ htR (stretch φ c) = φ ^ 2 ∧ handR (stretch φ c) = 1) ∨
      (RH.ColourStack.height c = 0 ∧ handI c = -2 ∧ htR (stretch φ c) = φ⁻¹ ∧ handR (stretch φ c) = -φ ^ 3) ∨
      (RH.ColourStack.height c = 0 ∧ handI c = 2 ∧ htR (stretch φ c) = -φ⁻¹ ∧ handR (stretch φ c) = φ ^ 3) ∨
      (RH.ColourStack.height c = -1 ∧ htR (stretch φ c) = -φ ^ 2 ∧ handR (stretch φ c) = -1)) ∧
    e6R (stretch φ c) = 256 * √5 * handR (stretch φ c) := by
  intro c hc
  have hr := readings_gold (0, 1) c
  rw [gold_stages.2.1] at hr
  obtain ⟨-, -, -, v1, vm1, vs, vms, vmi, vi, vc, vmc, -⟩ := gold_values
  refine ⟨?_, ?_⟩
  · rcases stack_table.2.2.2 c hc with ⟨h, -, -, -, hh, hd, -⟩ | ⟨h, -, -, -, hh, hd, -⟩ | ⟨h, hi, -, -, -, hh, hd, -⟩ |
      ⟨h, hi, -, -, -, hh, hd, -⟩
    · exact Or.inl ⟨h, by rw [hr.1, hh, vs], by rw [hr.2.1, hd, v1]⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h, by rw [hr.1, hh, vms], by rw [hr.2.1, hd, vm1]⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h, hi, by rw [hr.1, hh, vmi], by rw [hr.2.1, hd, vc]⟩))
    · exact Or.inr (Or.inl ⟨h, hi, by rw [hr.1, hh, vi], by rw [hr.2.1, hd, vmc]⟩)
  · rw [hr.2.2, hr.2.1, (twist_table c hc).1, gold_cm, gold_stages.2.2.2]; ring

/-- **The other golden stage, the other hand.** At `φ⁻¹` the heights are `φ, φ⁻², −φ⁻², −φ`, the `h = +2` triangle goes up,
and every one has `E₆ = −256 √5 h`. -/
theorem mirror_stack : ∀ c ∈ contacts 2,
    ((RH.ColourStack.height c = 1 ∧ htR (stretch φ⁻¹ c) = φ ∧ handR (stretch φ⁻¹ c) = -φ⁻¹ ^ 3) ∨
      (RH.ColourStack.height c = 0 ∧ handI c = 2 ∧ htR (stretch φ⁻¹ c) = φ⁻¹ ^ 2 ∧ handR (stretch φ⁻¹ c) = 1) ∨
      (RH.ColourStack.height c = 0 ∧ handI c = -2 ∧ htR (stretch φ⁻¹ c) = -φ⁻¹ ^ 2 ∧ handR (stretch φ⁻¹ c) = -1) ∨
      (RH.ColourStack.height c = -1 ∧ htR (stretch φ⁻¹ c) = -φ ∧ handR (stretch φ⁻¹ c) = φ⁻¹ ^ 3)) ∧
    e6R (stretch φ⁻¹ c) = -(256 * √5 * handR (stretch φ⁻¹ c)) := by
  intro c hc
  have hr := readings_gold (-1, 1) c
  rw [gold_stages.2.2.1] at hr
  obtain ⟨-, -, -, v1, vm1, -, -, -, -, -, -, vp, vmp, vq, vmq, vr, vmr⟩ := gold_values
  refine ⟨?_, ?_⟩
  · rcases stack_table.2.2.2 c hc with ⟨h, -, -, -, -, -, hh, hd⟩ | ⟨h, -, -, -, -, -, hh, hd⟩ | ⟨h, hi, -, -, -, -, -, hh, hd⟩ |
      ⟨h, hi, -, -, -, -, -, hh, hd⟩
    · exact Or.inl ⟨h, by rw [hr.1, hh, vp], by rw [hr.2.1, hd, vr]⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h, by rw [hr.1, hh, vmp], by rw [hr.2.1, hd, vmr]⟩))
    · exact Or.inr (Or.inl ⟨h, hi, by rw [hr.1, hh, vq], by rw [hr.2.1, hd, v1]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h, hi, by rw [hr.1, hh, vmq], by rw [hr.2.1, hd, vm1]⟩))
  · rw [hr.2.2, hr.2.1, (twist_table c hc).2, gold_neg_z2, gold_cm, gold_stages.2.2.2]; ring

/-- **The twelve stacking factors cube onto one line**, and the two golden stages give mirror lines. -/
theorem twist_factor (c : Fin 3 → ℤ) (hc : c ∈ contacts 2) :
    factorR (stretch φ c) ^ 3 = (handR (stretch φ c) : ℂ) * (⟨-(√5 / 2), -(3 * √3 / 2)⟩ : ℂ) ∧
    factorR (stretch φ⁻¹ c) ^ 3 = (handR (stretch φ⁻¹ c) : ℂ) * (⟨√5 / 2, -(3 * √3 / 2)⟩ : ℂ) := by
  constructor
  · rw [factor_cube_R, (golden_stack c hc).2]
    apply Complex.ext <;> simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;> ring
  · rw [factor_cube_R, (mirror_stack c hc).2]
    apply Complex.ext <;> simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;> ring

/-- **The twelve frames' axes lie in the four layers**, with one twist. -/
theorem frames_stack : ∀ z ∈ fifths,
    ((htR (axisOf z) = φ ^ 2 ∧ handR (axisOf z) = 1) ∨ (htR (axisOf z) = φ⁻¹ ∧ handR (axisOf z) = -φ ^ 3) ∨
      (htR (axisOf z) = -φ⁻¹ ∧ handR (axisOf z) = φ ^ 3) ∨ (htR (axisOf z) = -φ ^ 2 ∧ handR (axisOf z) = -1)) ∧
    e6R (axisOf z) = 256 * √5 * handR (axisOf z) := by
  intro z hz
  obtain ⟨c, ⟨hc, he⟩, -⟩ := vertex_contact z hz
  rw [← he]
  obtain ⟨hl, hw⟩ := golden_stack c hc
  refine ⟨?_, hw⟩
  rcases hl with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

end RH.TwinLink
