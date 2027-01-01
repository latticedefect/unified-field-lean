import Vendor.Whole.Jan01.CrystalStep.Flux
import Vendor.Whole.Dec25.AbcStacking.ColourStack

/-!
# The layers of the crystal, and how many lowest states the smallest one has

**The crystal.** Take `ℤ⁴` with time along `(1,1,1,1)`; `layer x = x₀ + x₁ + x₂ + x₃`.
* `link_layer`: every link goes to the next layer. `same_layer_step`: two points of a layer that share a neighbour differ by `e_i − e_j`.
* **`layer_fcc`**: a layer is the close-packed crystal `RH.ColourStack.Fcc`, and the twelve steps `e_i − e_j` are its twelve nearest neighbours (`twelve_steps`).

**The lowest states with one point in each layer.** The four links may each be turned by an element of the centre, `ω^(s i)`, without changing any face: `81` choices. Some are only a change of colour axes:
those made by the clock and the shift, and the same turn on all four links.
* **`same_vacuum_iff`**: the turns that change nothing are those with `s₀ + s₁ = s₂ + s₃`, and there are `27` (`count_gauge`). So there are three lowest states, and the loop `W₀ W₁ W₂⁻¹ W₃⁻¹` tells them apart
  (`loop_value`).
* **`never_one`**: this is not the choice of flux. For any four fluxes on the four moves the changes of axes give at most `27` of the `81`, so there are always at least three lowest states.

**What it means for the gap.** States that sit at different lowest points mix only by crossing between them, so as the coupling goes to zero the first levels come together (`levels_meet` in `PhaseGap.lean`), and the
gap on all states at once closes. A gap that holds at every weak coupling has to be stated on each of the three phases of these turns on its own, and there it does hold: `phase_gap`, as
`RH.TwistedTorus.twisted_torus_gap` has it for the two phases of `SU(2)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.CrystalStep

open Finset Matrix StatementsV3 RH.ColourLattice

/-! ## The layers -/

abbrev Z4 := Fin 4 → ℤ

/-- The layer of a point: time along `(1,1,1,1)`. -/
def layer (x : Z4) : ℤ := x 0 + x 1 + x 2 + x 3

/-- The move `e_i`. -/
def e (i : Fin 4) : Z4 := fun k => if k = i then 1 else 0

/-- **Every link goes to the next layer.** -/
theorem link_layer (x : Z4) (i : Fin 4) : layer (x + e i) = layer x + 1 := by
  fin_cases i <;> simp [layer, e] <;> ring

/-- A step forward and a step back stays in the layer. -/
theorem same_layer_step (x : Z4) (i j : Fin 4) : layer (x + e i - e j) = layer x := by
  have h := link_layer (x + e i - e j) j
  rw [sub_add_cancel, link_layer] at h
  linarith

/-- A point of the layer `0` as a point of the close-packed crystal. -/
def toFcc (x : Z4) : RH.ColourStack.Disp := ![x 0 + x 1, x 0 + x 2, x 0 + x 3]

/-- **A layer is the close-packed crystal.** -/
theorem layer_fcc : (∀ x, layer x = 0 → RH.ColourStack.Fcc (toFcc x)) ∧ (∀ x y, layer x = 0 → layer y = 0 → toFcc x = toFcc y → x = y) ∧
    ∀ d, RH.ColourStack.Fcc d → ∃ x, layer x = 0 ∧ toFcc x = d := by
  refine ⟨fun x h => ?_, fun x y hx hy h => ?_, fun d h => ?_⟩
  · simp only [RH.ColourStack.Fcc, toFcc, layer, Matrix.cons_val] at *; omega
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [toFcc, layer, Matrix.cons_val] at *
    funext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> omega
  · unfold RH.ColourStack.Fcc at h
    refine ⟨![(d 0 + d 1 + d 2) / 2, d 0 - (d 0 + d 1 + d 2) / 2, d 1 - (d 0 + d 1 + d 2) / 2, d 2 - (d 0 + d 1 + d 2) / 2], ?_, ?_⟩
    · simp only [layer, Matrix.cons_val]; omega
    · funext i; fin_cases i <;> simp [toFcc]

set_option maxRecDepth 20000 in
/-- **The twelve steps `e_i − e_j` are the twelve nearest neighbours.** -/
theorem twelve_steps : ((univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 ≠ p.2).image (fun p => toFcc (e p.1 - e p.2)) = RH.ColourStack.steps := by
  have h1 : ∀ p : Fin 4 × Fin 4, p.1 ≠ p.2 → (∀ k, toFcc (e p.1 - e p.2) k ∈ ({-1, 0, 1} : Finset ℤ)) ∧ toFcc (e p.1 - e p.2) 0 ^ 2 + toFcc (e p.1 - e p.2) 1 ^ 2 + toFcc (e p.1 - e p.2) 2 ^ 2 = 2 := by decide
  have h2 : ∀ p q : Fin 4 × Fin 4, p.1 ≠ p.2 → q.1 ≠ q.2 → toFcc (e p.1 - e p.2) = toFcc (e q.1 - e q.2) → p = q := by decide
  refine eq_of_subset_of_card_le (fun d hd => ?_) ?_
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
    exact mem_filter.2 ⟨Fintype.mem_piFinset.2 (h1 p (mem_filter.1 hp).2).1, (h1 p (mem_filter.1 hp).2).2⟩
  · rw [RH.ColourStack.twelve_neighbours.1, card_image_of_injOn fun p hp q hq h => h2 p q (mem_filter.1 hp).2 (mem_filter.1 hq).2 h]
    decide

/-! ## The lowest states -/

/-- A turn of each link by the centre. -/
abbrev Turn := Fin 4 → ZMod 3

/-- The turns that are changes of the colour axes: by the clock `p` times, by the shift `q` times, and by `k` more at each layer. -/
def gauge (v : Fin 4 → F9) (p : F9 × ZMod 3) : Turn := fun i => wedge (v i) p.1 + p.2

/-- **The turns that change nothing are those with `s₀ + s₁ = s₂ + s₃`.** -/
theorem same_vacuum_iff : ∀ s : Turn, (∃ p, gauge mv p = s) ↔ s 0 + s 1 = s 2 + s 3 := by
  have h1 : ∀ x y k : ZMod 3, gauge mv (⟨x, y⟩, k) 0 = y + k ∧ gauge mv (⟨x, y⟩, k) 1 = -y + k ∧ gauge mv (⟨x, y⟩, k) 2 = -x + k ∧ gauge mv (⟨x, y⟩, k) 3 = x + k := by decide
  have h2 : ∀ x y k : ZMod 3, y + k + (-y + k) = -x + k + (x + k) := by decide
  have h3 : ∀ a b c d : ZMod 3, a + b = c + d → (a + (a + b)) + -(a + b) = a ∧ -(a + (a + b)) + -(a + b) = b ∧ -(d + (a + b)) + -(a + b) = c ∧ d + (a + b) + -(a + b) = d := by decide
  intro s
  constructor
  · rintro ⟨⟨⟨x, y⟩, k⟩, rfl⟩
    obtain ⟨e0, e1, e2, e3⟩ := h1 x y k
    rw [e0, e1, e2, e3]; exact h2 x y k
  · intro h
    obtain ⟨e0, e1, e2, e3⟩ := h1 (s 3 + (s 0 + s 1)) (s 0 + (s 0 + s 1)) (-(s 0 + s 1))
    obtain ⟨f0, f1, f2, f3⟩ := h3 _ _ _ _ h
    refine ⟨(⟨s 3 + (s 0 + s 1), s 0 + (s 0 + s 1)⟩, -(s 0 + s 1)), ?_⟩
    funext i
    fin_cases i
    · exact e0.trans f0
    · exact e1.trans f1
    · exact e2.trans f2
    · exact e3.trans f3

/-- There are `27` of them among the `81`. -/
theorem count_gauge : (univ.filter fun s : Turn => s 0 + s 1 = s 2 + s 3).card = 27 ∧ Fintype.card Turn = 81 := by decide

/-- **With four links there are always at least three lowest states**, whatever the flux. -/
theorem never_one (v : Fin 4 → F9) : (univ.image (gauge v)).card * 3 ≤ Fintype.card Turn := by
  have h : (univ.image (gauge v)).card ≤ 27 := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_prod, card_F9, ZMod.card]
  have h2 : Fintype.card Turn = 81 := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  omega

/-- The links after a turn. -/
noncomputable def turned (s : Turn) (i : Fin 4) : SUN 3 := RH.ColourGlue.centre 3 ^ (s i).val * W i

theorem centre_comm (g : SUN 3) : RH.ColourGlue.centre 3 * g = g * RH.ColourGlue.centre 3 := by
  apply Subtype.ext
  show (RH.ColourGlue.root 3 • (1 : M3)) * (g : M3) = (g : M3) * (RH.ColourGlue.root 3 • (1 : M3))
  rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

/-- A turn changes no face. -/
theorem turned_face (s : Turn) (i j : Fin 4) : zz i j * (turned s i * turned s j * (turned s i)⁻¹ * (turned s j)⁻¹) = 1 := by
  have c : ∀ (n : ℕ) (g : SUN 3), Commute (RH.ColourGlue.centre 3 ^ n) g := fun n g => (show Commute _ g from centre_comm g).pow_left n
  have e1 : turned s i * turned s j * (turned s i)⁻¹ * (turned s j)⁻¹ = W i * W j * (W i)⁻¹ * (W j)⁻¹ := by
    unfold turned
    have ci := c (s j).val (W i)
    have cj := c (s i).val (W j)
    have cab := c (s i).val (RH.ColourGlue.centre 3 ^ (s j).val)
    have cc := (c (s i).val (W i * W j * (W i)⁻¹ * (W j)⁻¹)).mul_left (c (s j).val (W i * W j * (W i)⁻¹ * (W j)⁻¹))
    generalize RH.ColourGlue.centre 3 ^ (s i).val = a at *
    generalize RH.ColourGlue.centre 3 ^ (s j).val = b at *
    have h1 : a * W i * (b * W j) = a * b * (W i * W j) := by
      rw [mul_assoc, ← mul_assoc (W i), ← ci.eq]; group
    have h2 : (b * W j) * (a * W i) = a * b * (W j * W i) := by
      rw [mul_assoc, ← mul_assoc (W j), ← cj.eq, cab.eq]; group
    calc _ = a * W i * (b * W j) * ((b * W j) * (a * W i))⁻¹ := by group
      _ = a * b * (W i * W j) * (a * b * (W j * W i))⁻¹ := by rw [h1, h2]
      _ = (a * b) * (W i * W j * (W i)⁻¹ * (W j)⁻¹) * (a * b)⁻¹ := by group
      _ = _ := by
        rw [cc.eq]; group
  rw [e1, plaq_one]

/-- **The loop `W₀ W₁ W₂⁻¹ W₃⁻¹` tells the three lowest states apart**: it is the centre to the power `s₀ + s₁ − s₂ − s₃`. -/
theorem loop_value (s : Turn) : turned s 0 * turned s 1 * (turned s 3 * turned s 2)⁻¹ = RH.ColourGlue.centre 3 ^ (s 0 + s 1 - s 2 - s 3).val := by
  have c : ∀ (n : ℕ) (g : SUN 3), Commute (RH.ColourGlue.centre 3 ^ n) g := fun n g => (show Commute _ g from centre_comm g).pow_left n
  have h3 : RH.ColourGlue.centre 3 ^ 3 = 1 := RH.ColourGlue.centre_pow (N := 3)
  have e1 : turned s 0 * turned s 1 = RH.ColourGlue.centre 3 ^ ((s 0).val + (s 1).val) := by
    show RH.ColourGlue.centre 3 ^ (s 0).val * clockSU * (RH.ColourGlue.centre 3 ^ (s 1).val * clockSU⁻¹) = _
    rw [mul_assoc, ← mul_assoc clockSU, ← (c _ clockSU).eq, pow_add]; group
  have e2 : turned s 3 * turned s 2 = RH.ColourGlue.centre 3 ^ ((s 3).val + (s 2).val) := by
    show RH.ColourGlue.centre 3 ^ (s 3).val * shiftSU⁻¹ * (RH.ColourGlue.centre 3 ^ (s 2).val * shiftSU) = _
    rw [mul_assoc, ← mul_assoc shiftSU⁻¹, ← (c _ shiftSU⁻¹).eq, pow_add]; group
  rw [e1, e2, mul_inv_eq_iff_eq_mul, ← pow_add, pow_eq_pow_mod _ h3, pow_eq_pow_mod ((s 0 + s 1 - s 2 - s 3).val + _) h3]
  congr 1
  have key : ∀ a b c d : ZMod 3, (a.val + b.val) % 3 = ((a + b - c - d).val + (d.val + c.val)) % 3 := by decide
  exact key _ _ _ _

end RH.CrystalStep
