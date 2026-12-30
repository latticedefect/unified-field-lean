import Vendor.Whole.Dec30.GoldenLadder.SplitCount

/-!
# The prime 19: twenty third-turns on each side

`19 = (4 + φ)(5 − φ)` in `ℤ[φ]`, and `φ` is 15 modulo the first factor and 5 modulo the second. The steps of squared length `4 + φ`
are `2 + φ⁻¹u` for the twenty unit icosians `u` of real part `½`, and those of squared length `5 − φ` are `2 + φv` for the twenty of
real part `−½`. Each of those turns space by a third of a turn about an axis through the centre of a face of the icosahedron, one for
each face. So the three primes 11, 19, 29 carry the icosahedron's vertices, faces and edges: `2 + ζ` with `ζ` a fifth-turn at 11
(`RH.SeedShell.stepA`), third-turns here, half-turns at 29 (`stepA29`).

Checked by the kernel, as at 29. Then `split19 : SplitPrime 19`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell

instance fact19 : Fact (Nat.Prime 19) := ⟨by norm_num⟩

/-- The twenty unit icosians of real part `½`: the third-turns, one for each face of the icosahedron. -/
def thirds : List Q8 := units.filter fun u => u.x0 = hf

/-- The twenty unit icosians of real part `−½`: the third-turns the other way. -/
def thirdsBack : List Q8 := units.filter fun u => u.x0 = -hf

/-- The twenty steps `2 + φ⁻¹u`, of squared length `4 + φ`. -/
def stepA19 : List Q8 := thirds.map fun u => addInt 2 (scale (-1, 1) u)

/-- The twenty steps `2 + φv`, of squared length `5 − φ`. -/
def stepB19 : List Q8 := thirdsBack.map fun u => addInt 2 (scale (0, 1) u)

theorem thirds_twenty :
    thirds.length = 20 ∧ thirdsBack.length = 20 ∧ stepA19.length = 20 ∧ stepB19.length = 20 ∧ stepA19.Nodup ∧ stepB19.Nodup := by
  decide +kernel

theorem steps19_norm : (∀ s ∈ stepA19, s.nrdRaw = cm (4, 0) (4, 1)) ∧ ∀ s ∈ stepB19, s.nrdRaw = cm (4, 0) (5, -1) := by
  decide +kernel

theorem mem19 : (∀ s ∈ stepA19, R Real.goldenRatio s ∈ icosianRing) ∧ ∀ s ∈ stepB19, R Real.goldenRatio s ∈ icosianRing := by
  constructor <;> intro s hs <;> obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs <;> exact addStep_mem _ (List.mem_filter.1 hu).1

theorem div19A (z : Z2) (h : rdp (15 : ZMod 19) z = 0) : ∃ w, z = cm (4, 1) w := by
  have h' : ((z.1 + z.2 * 15 : ℤ) : ZMod 19) = 0 := by simpa [rdp] using h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).1 h'
  refine ⟨(5 * k - 4 * z.2, z.2 - k), ?_⟩
  push_cast at hk
  ext <;> simp only [cm] <;> linarith

theorem div19B (z : Z2) (h : rdp (5 : ZMod 19) z = 0) : ∃ w, z = cm (5, -1) w := by
  have h' : ((z.1 + z.2 * 5 : ℤ) : ZMod 19) = 0 := by simpa [rdp] using h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 19).1 h'
  refine ⟨(4 * k - z.2, k), ?_⟩
  push_cast at hk
  ext <;> simp only [cm] <;> linarith

/-! ### The null lines, chart by chart -/

set_option maxRecDepth 100000 in
theorem null19A_one : ∀ b c d : ZMod 19, 1 + b * b + c * c + d * d = 0 → ∃ s ∈ stepA19.map (rdqp 15), KillsP s 1 b c d := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem null19A_two : ∀ c d : ZMod 19, 1 + c * c + d * d = 0 → ∃ s ∈ stepA19.map (rdqp 15), KillsP s 0 1 c d := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem null19A_three : ∀ d : ZMod 19, 1 + d * d = 0 → ∃ s ∈ stepA19.map (rdqp 15), KillsP s 0 0 1 d := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem null19B_one : ∀ b c d : ZMod 19, 1 + b * b + c * c + d * d = 0 → ∃ s ∈ stepB19.map (rdqp 5), KillsP s 1 b c d := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem null19B_two : ∀ c d : ZMod 19, 1 + c * c + d * d = 0 → ∃ s ∈ stepB19.map (rdqp 5), KillsP s 0 1 c d := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem null19B_three : ∀ d : ZMod 19, 1 + d * d = 0 → ∃ s ∈ stepB19.map (rdqp 5), KillsP s 0 0 1 d := by
  decide +kernel

/-! ### No two steps of one kind agree -/

set_option maxRecDepth 100000 in
theorem apart19A : ∀ a ∈ stepA19, ∀ a' ∈ stepA19, DiesP (15 : ZMod 19) (a'.conj.mulRaw a) → a = a' := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem apart19B : ∀ b ∈ stepB19, ∀ b' ∈ stepB19, DiesP (5 : ZMod 19) (b'.conj.mulRaw b) → b = b' := by
  decide +kernel

theorem cross19 : ∀ b ∈ stepB19, rdp (15 : ZMod 19) b.nrdRaw ≠ 0 := by
  decide +kernel

/-- **The prime 19**, with its two kinds of steps and every check. -/
def split19 : SplitPrime 19 where
  prime := by norm_num
  k := 9
  hk := by norm_num
  two := by decide
  rA := 15
  rB := 5
  hrA := by decide
  hrB := by decide
  qA := (4, 1)
  qB := (5, -1)
  hq := by decide
  hqA := by decide
  hqB := by decide
  divA := div19A
  divB := div19B
  SA := stepA19
  SB := stepB19
  memA := mem19.1
  memB := mem19.2
  nA := steps19_norm.1
  nB := steps19_norm.2
  nullA := null_of_chart (by decide +kernel) null19A_one null19A_two null19A_three
  nullB := null_of_chart (by decide +kernel) null19B_one null19B_two null19B_three
  apartA := apart19A
  apartB := apart19B
  crossA := cross19
  ndA := thirds_twenty.2.2.2.2.1
  ndB := thirds_twenty.2.2.2.2.2

end RH.GoldenLadder

end
