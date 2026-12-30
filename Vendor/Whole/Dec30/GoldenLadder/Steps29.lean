import Vendor.Whole.Dec30.GoldenLadder.SplitCount

/-!
# The prime 29: thirty half-turns on each side

`29 = (5 + φ)(6 − φ)` in `ℤ[φ]`, and `φ` is 24 modulo the first factor and 6 modulo the second. The steps of squared length `5 + φ`
are `2 + φu`, and those of squared length `6 − φ` are `2 + φ⁻¹u`, for the thirty unit icosians `u` of real part 0. Those turn space
by a half turn about an axis through the midpoint of an edge of the icosahedron, one for each edge with its sense. At 11 the steps
were `2 + ζ` and `2 + ζ²` with `ζ` a fifth-turn (`RH.SeedShell.stepA`, `stepB`); here the turn is a half and `φ` and `1/φ` carry it.

Checked by the kernel: the steps and their squared lengths, the cover of the null lines modulo each prime on the three charts, that two
steps of one kind never agree modulo their prime, and that `6 − φ` is a unit modulo the first prime. Then `split29 : SplitPrime 29`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell

instance fact29 : Fact (Nat.Prime 29) := ⟨by norm_num⟩

/-- The thirty unit icosians of real part 0: the half-turns, one for each edge of the icosahedron with its sense. -/
def halves : List Q8 := units.filter fun u => u.x0 = zero

/-- The thirty steps `2 + φu`, of squared length `5 + φ`. -/
def stepA29 : List Q8 := halves.map fun u => addInt 2 (scale (0, 1) u)

/-- The thirty steps `2 + φ⁻¹u`, of squared length `6 − φ`. -/
def stepB29 : List Q8 := halves.map fun u => addInt 2 (scale (-1, 1) u)

theorem halves_thirty :
    halves.length = 30 ∧ stepA29.length = 30 ∧ stepB29.length = 30 ∧ stepA29.Nodup ∧ stepB29.Nodup := by
  decide +kernel

theorem steps29_norm : (∀ s ∈ stepA29, s.nrdRaw = cm (4, 0) (5, 1)) ∧ ∀ s ∈ stepB29, s.nrdRaw = cm (4, 0) (6, -1) := by
  decide +kernel

theorem mem29 : (∀ s ∈ stepA29, R Real.goldenRatio s ∈ icosianRing) ∧ ∀ s ∈ stepB29, R Real.goldenRatio s ∈ icosianRing := by
  constructor <;> intro s hs <;> obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs <;> exact addStep_mem _ (List.mem_filter.1 hu).1

theorem div29A (z : Z2) (h : rdp (24 : ZMod 29) z = 0) : ∃ w, z = cm (5, 1) w := by
  have h' : ((z.1 + z.2 * 24 : ℤ) : ZMod 29) = 0 := by simpa [rdp] using h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).1 h'
  refine ⟨(6 * k - 5 * z.2, z.2 - k), ?_⟩
  push_cast at hk
  ext <;> simp only [cm] <;> linarith

theorem div29B (z : Z2) (h : rdp (6 : ZMod 29) z = 0) : ∃ w, z = cm (6, -1) w := by
  have h' : ((z.1 + z.2 * 6 : ℤ) : ZMod 29) = 0 := by simpa [rdp] using h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 29).1 h'
  refine ⟨(5 * k - z.2, k), ?_⟩
  push_cast at hk
  ext <;> simp only [cm] <;> linarith

/-! ### The null lines, chart by chart -/

set_option maxRecDepth 100000 in
theorem null29A_one : ∀ b c d : ZMod 29, 1 + b * b + c * c + d * d = 0 → ∃ s ∈ stepA29.map (rdqp 24), KillsP s 1 b c d := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem null29A_two : ∀ c d : ZMod 29, 1 + c * c + d * d = 0 → ∃ s ∈ stepA29.map (rdqp 24), KillsP s 0 1 c d := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem null29A_three : ∀ d : ZMod 29, 1 + d * d = 0 → ∃ s ∈ stepA29.map (rdqp 24), KillsP s 0 0 1 d := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem null29B_one : ∀ b c d : ZMod 29, 1 + b * b + c * c + d * d = 0 → ∃ s ∈ stepB29.map (rdqp 6), KillsP s 1 b c d := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem null29B_two : ∀ c d : ZMod 29, 1 + c * c + d * d = 0 → ∃ s ∈ stepB29.map (rdqp 6), KillsP s 0 1 c d := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem null29B_three : ∀ d : ZMod 29, 1 + d * d = 0 → ∃ s ∈ stepB29.map (rdqp 6), KillsP s 0 0 1 d := by
  decide +kernel

/-! ### No two steps of one kind agree -/

set_option maxRecDepth 100000 in
theorem apart29A : ∀ a ∈ stepA29, ∀ a' ∈ stepA29, DiesP (24 : ZMod 29) (a'.conj.mulRaw a) → a = a' := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem apart29B : ∀ b ∈ stepB29, ∀ b' ∈ stepB29, DiesP (6 : ZMod 29) (b'.conj.mulRaw b) → b = b' := by
  decide +kernel

theorem cross29 : ∀ b ∈ stepB29, rdp (24 : ZMod 29) b.nrdRaw ≠ 0 := by
  decide +kernel

/-- **The prime 29**, with its two kinds of steps and every check. -/
def split29 : SplitPrime 29 where
  prime := by norm_num
  k := 14
  hk := by norm_num
  two := by decide
  rA := 24
  rB := 6
  hrA := by decide
  hrB := by decide
  qA := (5, 1)
  qB := (6, -1)
  hq := by decide
  hqA := by decide
  hqB := by decide
  divA := div29A
  divB := div29B
  SA := stepA29
  SB := stepB29
  memA := mem29.1
  memB := mem29.2
  nA := steps29_norm.1
  nB := steps29_norm.2
  nullA := null_of_chart (by decide +kernel) null29A_one null29A_two null29A_three
  nullB := null_of_chart (by decide +kernel) null29B_one null29B_two null29B_three
  apartA := apart29A
  apartB := apart29B
  crossA := cross29
  ndA := halves_thirty.2.2.2.1
  ndB := halves_thirty.2.2.2.2

end RH.GoldenLadder

end
