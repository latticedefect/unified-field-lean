import Vendor.Whole.Dec29.DiracHands.Hands
import Vendor.Whole.Dec29.FractalFabric.ThickClog

/-!
# The hand-over: the short ring gives up its flip only through its faces, and with one hand each face is matched by a long one

Tom, 2026-12-29: "have you read the clocks and stuff", "like read the storyboard on this", "prove the hand-over in Lean".

The reading (the storyboard's IV.3, `RH.FlipTemperature.flip_pow`): the short sheet of side `l` is a ring that flips, its two lines round it
anticommute; along the long plane the clog's turn is a row of clocks (`RH.KerrClog`). At the walls the flip sits in the ring; at the clog the
lines nearly commute (computed: commutator angle `2.38` of `π` at `l = 4`), and the flip has gone into the long turn. This file proves the two
steps of that hand-over that hold for every field.

**1. The ring gives up its flip only through its faces** (any field on the `l × l` sheet, links `u` along the first side and `v` along the
second, the twist on the face at the corner).
* **`stokes`**: the commutator `W₁ W₀ W₁⁻¹ W₀⁻¹` of the two lines through the corner is the inverse of the product of all the faces, each
  carried to the corner, row by row (`strip_eq`, `carry_succ`: a strip of faces closes a row against the next).
* **`flat_ring`**: if every face is its sign (at rest, `RH.ThickClog.Flat`), the commutator is `−1`: the lines anticommute, the flip is in the
  ring. `wall_ring`: so at the walls of the tile, `Flat (E0 l) (E1 l)`.
* **`ring_le_faces`**: in general the commutator is within `Σ far(face, sign)` of `−1`: the ring can leave its flip only by as much as the
  faces of its own sheet turn.
* **`free_ring_cost`**: a ring whose lines commute, the flip gone from it, has faces that turn by at least `2` in all.

**2. With one hand each face is matched** (`RH.DiracHands`, any field of unit quaternions on any finite lattice).
* **`one_hand_turns`**: if the defect of one hand is zero (`hand σ U = 0`, `σ = ±1`), every face is exactly as far from flat as its crossed
  face, `‖curl_ab(x)‖ = ‖curl_cd(x + a + b)‖` (from `face_of_hand`). So each face of the short sheet, plane `01`, turns exactly as far as the face
  of the long plane, `23`, across the corner from it.

**The hand-over, together.** The flip leaves the short ring only through the turning of the short faces (1), and in a one-handed field every
short face that turns is matched, face for face, by a long face that turns as far (2): what the ring gives up, the long turn takes. In the clog
this happens where the long turn is at its middle, the clock at rest.

**Not here.** The two parts are stated on two frames, the tile's sheet (`SU(2)`, `far`) and the unit quaternions of `RH.DiracHands` (`curl`);
the match is by norms, face by face, not as one product along the long turn. That the cheapest clog is one-handed between walls at rest is not
proved (it is in the limit for the closed clog, `RH.ClogLimit.cheapest_one_hand`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ThickClog

open Real Finset StatementsV3 YMCentre.Twist YMCentre.Twist.ElectricRP YMIRBasin.ConcreteHaar RH.SharedLink RH.TwinObjects RH.ClogString RH.GlugRest RH.Clog

variable {l : ℕ} [NeZero l]

/-! ## The sheet at whole-number places -/

/-- A link of the sheet at whole-number coordinates. -/
def shl (u : Sh l → G) (a b : ℕ) : G := u ((a : ZMod l), (b : ZMod l))

/-- The row at height `b`, `n` links along the first side. -/
def rowL (u : Sh l → G) (b : ℕ) : ℕ → G
  | 0 => 1
  | n + 1 => rowL u b n * shl u n b

/-- The column at place `a`, `n` links along the second side. -/
def colL (v : Sh l → G) (a : ℕ) : ℕ → G
  | 0 => 1
  | n + 1 => colL v a n * shl v a n

/-- The face at `(a, b)`. -/
def sface (u v : Sh l → G) (a b : ℕ) : G := shl u a b * shl v (a + 1) b * (shl u a (b + 1))⁻¹ * (shl v a b)⁻¹

/-- The faces of the row at height `b`, the first `n`, each carried to the start of the row. -/
def stripL (u v : Sh l → G) (b : ℕ) : ℕ → G
  | 0 => 1
  | n + 1 => (rowL u b n * sface u v n b * (rowL u b n)⁻¹) * stripL u v b n

/-- **A strip of faces closes a row against the next.** -/
theorem strip_eq (u v : Sh l → G) (b n : ℕ) :
    rowL u b n * shl v n b * (rowL u (b + 1) n)⁻¹ * (shl v 0 b)⁻¹ = stripL u v b n := by
  induction n with
  | zero => simp [rowL, stripL]
  | succ n ih =>
    simp only [rowL, stripL]
    rw [← ih]
    unfold sface
    group

lemma shl_period_a (u : Sh l → G) (a b : ℕ) : shl u (a + l) b = shl u a b := by
  unfold shl; push_cast; rw [ZMod.natCast_self, add_zero]

lemma shl_period_b (u : Sh l → G) (a b : ℕ) : shl u a (b + l) = shl u a b := by
  unfold shl; push_cast; rw [ZMod.natCast_self, add_zero]

lemma rowL_period (u : Sh l → G) (b n : ℕ) : rowL u (b + l) n = rowL u b n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rowL, ih, shl_period_b]

/-- The row loop at height `b`, carried down the first column to the corner. -/
def carry (u v : Sh l → G) (b : ℕ) : G := colL v 0 b * rowL u b l * (colL v 0 b)⁻¹

/-- The strip of row `b`, carried to the corner. -/
def zStrip (u v : Sh l → G) (b : ℕ) : G := colL v 0 b * stripL u v b l * (colL v 0 b)⁻¹

/-- The first `n` strips, in order. -/
def zTot (u v : Sh l → G) : ℕ → G
  | 0 => 1
  | n + 1 => zTot u v n * zStrip u v n

theorem carry_succ (u v : Sh l → G) (b : ℕ) : carry u v (b + 1) = (zStrip u v b)⁻¹ * carry u v b := by
  have h := strip_eq u v b l
  have hl : shl v l b = shl v 0 b := by simpa using shl_period_a v 0 b
  rw [hl] at h
  unfold carry zStrip
  simp only [colL]
  rw [← h]
  group

theorem carry_eq (u v : Sh l → G) (n : ℕ) : carry u v n = (zTot u v n)⁻¹ * carry u v 0 := by
  induction n with
  | zero => simp [zTot]
  | succ n ih => rw [carry_succ, ih, zTot, mul_inv_rev, mul_assoc]

/-- **Stokes on the twisted sheet**: the commutator of the two lines through the corner is the inverse of the product of the faces, each
carried to the corner. -/
theorem stokes (u v : Sh l → G) :
    colL v 0 l * rowL u 0 l * (colL v 0 l)⁻¹ * (rowL u 0 l)⁻¹ = (zTot u v l)⁻¹ := by
  have h := carry_eq u v l
  unfold carry at h
  have hp : rowL u l l = rowL u 0 l := by simpa using rowL_period u 0 l
  rw [hp] at h
  simp only [colL] at h
  rw [h]
  group

/-! ## At rest the flip is in the ring -/

/-- The sign of the face at `(a, b)`: the twist at the corner. -/
def bitS (a b : ℕ) : ZMod 2 := if (((a : ℕ) : ZMod l), ((b : ℕ) : ZMod l)) = ((0, 0) : Sh l) then 1 else 0

lemma cast_zero_iff {a : ℕ} (ha : a < l) : ((a : ℕ) : ZMod l) = 0 ↔ a = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h ha, by rintro rfl; exact dvd_zero l⟩

lemma bit_row (b : ℕ) (hb : b < l) : ∑ a ∈ range l, bitS (l := l) a b = if b = 0 then 1 else 0 := by
  rw [Finset.sum_eq_single 0]
  · unfold bitS; simp only [Nat.cast_zero, Prod.mk.injEq, true_and, cast_zero_iff hb]
  · intro a ha h0
    unfold bitS
    rw [if_neg]
    rintro h
    exact h0 ((cast_zero_iff (mem_range.1 ha)).1 (Prod.mk.inj h).1)
  · intro h0; exact absurd (mem_range.2 (NeZero.pos l)) h0

lemma bit_sum : ∑ b ∈ range l, ∑ a ∈ range l, bitS (l := l) a b = 1 := by
  rw [Finset.sum_congr rfl fun b hb => bit_row b (mem_range.1 hb), Finset.sum_ite_eq' (range l) 0]
  rw [if_pos (mem_range.2 (NeZero.pos l))]

lemma conj_cs (g : G) (s : ZMod 2) : g * cs s * g⁻¹ = cs s := by
  rw [← cs_comm, mul_assoc, mul_inv_cancel, mul_one]

/-- If every face is its sign, each strip is the sign of its row. -/
lemma strip_flat {u v : Sh l → G} (h : ∀ a b, sface u v a b = cs (bitS (l := l) a b)) (b n : ℕ) :
    stripL u v b n = cs (∑ a ∈ range n, bitS (l := l) a b) := by
  induction n with
  | zero => simp [stripL, cs_zero]
  | succ n ih => rw [stripL, h, conj_cs, ih, sum_range_succ, add_comm, cs_add]

lemma tot_flat {u v : Sh l → G} (h : ∀ a b, sface u v a b = cs (bitS (l := l) a b)) (n : ℕ) :
    zTot u v n = cs (∑ b ∈ range n, ∑ a ∈ range l, bitS (l := l) a b) := by
  induction n with
  | zero => simp [zTot, cs_zero]
  | succ n ih => rw [zTot, ih, zStrip, strip_flat h, conj_cs, sum_range_succ, cs_add]

/-- **At rest the lines anticommute**: if every face is its sign, the commutator of the two lines is `−1`. -/
theorem flat_ring {u v : Sh l → G} (h : ∀ a b, sface u v a b = cs (bitS (l := l) a b)) :
    colL v 0 l * rowL u 0 l * (colL v 0 l)⁻¹ * (rowL u 0 l)⁻¹ = negOne := by
  rw [stokes, tot_flat h, bit_sum, cs_one]
  have : negOne * negOne = (1 : G) := by rw [← cs_one, cs_mul_self]
  exact inv_eq_of_mul_eq_one_left this

lemma sface_of_flat {u v : Sh l → G} (hf : Flat u v) (a b : ℕ) : sface u v a b = cs (bitS (l := l) a b) := by
  have h := hf (((a : ℕ) : ZMod l), ((b : ℕ) : ZMod l))
  unfold sface shl bitS
  push_cast
  exact h

/-- **At the walls of the tile the flip is in the ring.** -/
theorem wall_ring : colL (E1 l) 0 l * rowL (E0 l) 0 l * (colL (E1 l) 0 l)⁻¹ * (rowL (E0 l) 0 l)⁻¹ = negOne :=
  flat_ring (sface_of_flat flat_end)

/-! ## In general the ring leaves its flip only by the turning of its faces -/

lemma far_conj (g X Y : G) : far (g * X * g⁻¹) (g * Y * g⁻¹) = far X Y := by rw [far_right, far_left]

lemma strip_far (u v : Sh l → G) (b n : ℕ) :
    far (stripL u v b n) (cs (∑ a ∈ range n, bitS (l := l) a b)) ≤ ∑ a ∈ range n, far (sface u v a b) (cs (bitS (l := l) a b)) := by
  induction n with
  | zero => simp [stripL, cs_zero, far_self]
  | succ n ih =>
    rw [stripL, sum_range_succ, add_comm (∑ a ∈ range n, bitS a b), cs_add, sum_range_succ]
    calc far (rowL u b n * sface u v n b * (rowL u b n)⁻¹ * stripL u v b n) (cs (bitS n b) * cs (∑ a ∈ range n, bitS a b))
        = far (rowL u b n * sface u v n b * (rowL u b n)⁻¹ * stripL u v b n)
            (rowL u b n * cs (bitS n b) * (rowL u b n)⁻¹ * cs (∑ a ∈ range n, bitS a b)) := by rw [conj_cs]
      _ ≤ far (rowL u b n * sface u v n b * (rowL u b n)⁻¹) (rowL u b n * cs (bitS n b) * (rowL u b n)⁻¹) +
            far (stripL u v b n) (cs (∑ a ∈ range n, bitS a b)) := far_mul _ _ _ _
      _ ≤ _ := by rw [far_conj]; linarith

lemma tot_far (u v : Sh l → G) (n : ℕ) :
    far (zTot u v n) (cs (∑ b ∈ range n, ∑ a ∈ range l, bitS (l := l) a b)) ≤
      ∑ b ∈ range n, ∑ a ∈ range l, far (sface u v a b) (cs (bitS (l := l) a b)) := by
  induction n with
  | zero => simp [zTot, cs_zero, far_self]
  | succ n ih =>
    rw [zTot, sum_range_succ, cs_add, sum_range_succ]
    calc far (zTot u v n * zStrip u v n) (cs (∑ b ∈ range n, ∑ a ∈ range l, bitS a b) * cs (∑ a ∈ range l, bitS a n))
        ≤ far (zTot u v n) (cs (∑ b ∈ range n, ∑ a ∈ range l, bitS a b)) + far (zStrip u v n) (cs (∑ a ∈ range l, bitS a n)) :=
          far_mul _ _ _ _
      _ ≤ _ := by
          have hs := strip_far u v n l
          have e : far (zStrip u v n) (cs (∑ a ∈ range l, bitS (l := l) a n)) = far (stripL u v n l) (cs (∑ a ∈ range l, bitS (l := l) a n)) := by
            have hc := far_conj (colL v 0 n) (stripL u v n l) (cs (∑ a ∈ range l, bitS (l := l) a n))
            rw [conj_cs] at hc
            unfold zStrip; exact hc
          linarith

/-- **The ring leaves its flip only by the turning of its faces**: the commutator of the two lines is within `Σ far(face, sign)` of `−1`. -/
theorem ring_le_faces (u v : Sh l → G) :
    far (colL v 0 l * rowL u 0 l * (colL v 0 l)⁻¹ * (rowL u 0 l)⁻¹) negOne ≤
      ∑ b ∈ range l, ∑ a ∈ range l, far (sface u v a b) (cs (bitS (l := l) a b)) := by
  have h := tot_far u v l
  rw [bit_sum, cs_one] at h
  have hn : negOne⁻¹ = (negOne : G) := inv_eq_of_mul_eq_one_left (by rw [← cs_one, cs_mul_self])
  rw [stokes, ← hn, far_inv]
  exact h

lemma far_one_negOne : far (1 : G) negOne = 2 := by
  have h := far_sq (1 : G) negOne
  have hn : negOne⁻¹ = (negOne : G) := inv_eq_of_mul_eq_one_left (by rw [← cs_one, cs_mul_self])
  rw [one_mul, hn, c_negOne.1] at h
  have h0 := far_nonneg (1 : G) negOne
  nlinarith

/-- **A free ring costs a turn of `2`**: if the two lines commute, the flip gone from the ring, its faces turn by at least `2` in all. -/
theorem free_ring_cost {u v : Sh l → G} (h : colL v 0 l * rowL u 0 l = rowL u 0 l * colL v 0 l) :
    2 ≤ ∑ b ∈ range l, ∑ a ∈ range l, far (sface u v a b) (cs (bitS (l := l) a b)) := by
  have hc : colL v 0 l * rowL u 0 l * (colL v 0 l)⁻¹ * (rowL u 0 l)⁻¹ = 1 := by
    rw [h]; group
  have := ring_le_faces u v
  rw [hc, far_one_negOne] at this
  exact this

end RH.ThickClog

namespace RH.DiracHands

open Finset Quaternion RH.ClogLimit

variable {A : Type*} [AddCommGroup A] [Fintype A] (e : Fin 4 → A)

/-- **With one hand every face is matched**: if the defect of one hand is zero, every face is exactly as far from flat as its crossed face. -/
theorem one_hand_turns {σ : ℝ} (hσ : |σ| = 1) {U : A → Fin 4 → Q} (hU : ∀ x μ, ‖U x μ‖ = 1) (h : hand e σ U = 0) (x : A) {a b c d : Fin 4}
    (hl : lc a b c d ≠ 0) : ‖curl e U a b x‖ = ‖curl e U c d (x + e a + e b)‖ := by
  rw [face_of_hand e h x a b c d hl, norm_smul, norm_mul, norm_mul, Quaternion.norm_star]
  have hw : ‖way e U x‖ = 1 := by unfold way word; simp only [norm_mul, hU, one_mul]
  have hlc : |lc a b c d| = 1 := by rcases lc_cases a b c d with h0 | h0 | h0 <;> simp_all
  simp only [Real.norm_eq_abs]
  rw [hσ, hlc, hw]
  ring

end RH.DiracHands

end

#print axioms RH.ThickClog.stokes
#print axioms RH.ThickClog.flat_ring
#print axioms RH.ThickClog.wall_ring
#print axioms RH.ThickClog.ring_le_faces
#print axioms RH.ThickClog.free_ring_cost
#print axioms RH.DiracHands.one_hand_turns
