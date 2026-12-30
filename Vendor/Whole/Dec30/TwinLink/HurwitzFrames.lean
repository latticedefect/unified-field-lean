import Vendor.Whole.Dec30.TwinLink.FifthOrbit

/-!
# The twelve frames are a torsor of the Hurwitz units

Tom, 2026-12-30: "wire the frames into the spin states kind by kind".

Among the 120 unit icosians are the 24 Hurwitz units, `±1, ±i, ±j, ±k, (±1 ± i ± j ± k)/2`: the binary tetrahedral group, the units of
the Cayley–Dickson rung below the icosians. They act on the twelve Coxeter frames (the fifth units) by conjugation, and the action is free
and transitive up to `±1`: for any two frames exactly two Hurwitz units carry one to the other. Only `±1` fixes a frame. This is the fact
that `SpinFrames.lean` sets beside the characters of the spin `11/2`.

**What was there**, used by name: `GoldenIcosian.units`, `units_nodup_vendored`, `R_injective_phi_vendored`, `R_mulRaw_vendored`,
`R_twice_vendored`, `R_conj_vendored` (Oct31); `RH.SeedShell.fifths`, `fifths_twelve` (Dec27); `orbitZ`, `orbit_eq`, `mulRaw_comm_iff`
(join 479); `raw_to_R` (join 476).

* `hurwitz`: the 24 Hurwitz units among the icosian units (`hurwitz_length`, closed under products `hurwitz_mul`).
* **`torsor_raw`**, **`frames_torsor`**: for any two fifth units `z, z'`, exactly two Hurwitz units `x` have `x z x̄ = z'`.
* **`fix_hurwitz_raw`**, **`fixed_frames_hurwitz`**: a Hurwitz unit commutes with 12 fifth units if it is `±1`, with none otherwise.
* `hurwitz_x0`, `units_x0`, `chiA`, `chiB`, `chiA_sum`, `chiB_sum`: the real parts of the Hurwitz units (`1, −1, 0, ½, −½`) and of all 120 units, and the
  integer bookkeeping that `SpinFrames.lean` uses for the spin character over all 120.

**Triviality check.** The counts are finite checks over the units by the kernel, read at `φ` through the injectivity of `R φ`. The content
is that the Hurwitz units act simply transitively on the frames modulo `±1` (twelve frames, `24 / 2` effective units).
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open GoldenIcosian RH.SeedShell

local notation "φ" => Real.goldenRatio

/-! ### The Hurwitz units -/

/-- The 24 Hurwitz units among the 120 unit icosians: no `φ` in any coordinate. -/
def hurwitz : List Q8 := units.filter fun u => u.x0.2 = 0 ∧ u.x1.2 = 0 ∧ u.x2.2 = 0 ∧ u.x3.2 = 0

theorem hurwitz_length : hurwitz.length = 24 := by decide +kernel

theorem hurwitz_nodup : hurwitz.Nodup := units_nodup_vendored.filter _

theorem hurwitz_units {h : Q8} (hh : h ∈ hurwitz) : h ∈ units := (List.mem_filter.1 hh).1

theorem hurwitz_mul : ∀ a ∈ hurwitz, ∀ b ∈ hurwitz, (a.mulRaw b).half ∈ hurwitz := by decide +kernel

theorem hurwitz_x0 : ∀ h ∈ hurwitz,
    h.x0 = (2, 0) ∨ h.x0 = (-2, 0) ∨ h.x0 = (0, 0) ∨ h.x0 = (1, 0) ∨ h.x0 = (-1, 0) := by decide +kernel

theorem torsor_raw : ∀ z ∈ fifths, ∀ z' ∈ fifths,
    (hurwitz.filter fun u => (u.mulRaw z).mulRaw u.conj = z'.twice.twice).length = 2 := by decide +kernel

theorem fix_hurwitz_raw : ∀ h ∈ hurwitz,
    (fifths.filter fun z => h.mulRaw z = z.mulRaw h).length = if h.x0 = (2, 0) ∨ h.x0 = (-2, 0) then 12 else 0 := by
  decide +kernel

theorem units_x0 : ∀ u ∈ units,
    u.x0 = (2, 0) ∨ u.x0 = (-2, 0) ∨ u.x0 = (0, 0) ∨ u.x0 = (1, 0) ∨ u.x0 = (-1, 0) ∨ u.x0 = (0, 1) ∨ u.x0 = (0, -1) ∨
      u.x0 = (-1, 1) ∨ u.x0 = (1, -1) := by decide +kernel

/-- The square of the spin-`11/2` character at a unit with real part coded by `c` is `chiA c + chiB c · φ`: `144` at `±1`, `φ² = 1 + φ` at
`±φ/2`, `φ⁻² = 2 − φ` at `±(φ − 1)/2`, `0` at `0, ±½`. -/
def chiA (c : Z2) : ℤ :=
  if c = (2, 0) ∨ c = (-2, 0) then 144 else if c = (0, 1) ∨ c = (0, -1) then 1 else if c = (-1, 1) ∨ c = (1, -1) then 2 else 0

def chiB (c : Z2) : ℤ := if c = (0, 1) ∨ c = (0, -1) then 1 else if c = (-1, 1) ∨ c = (1, -1) then -1 else 0

theorem chiA_sum : (units.map fun u => chiA u.x0).sum = 360 := by decide +kernel

theorem chiB_sum : (units.map fun u => chiB u.x0).sum = 0 := by decide +kernel

/-! ### Read at `φ` -/

theorem ncard_list_filter (L : List Q8) (hL : L.Nodup) (p : Q8 → Bool) (Q : Quaternion ℝ → Prop)
    (h : ∀ u ∈ L, p u = true ↔ Q (R φ u)) :
    {x | x ∈ R φ '' {u | u ∈ L} ∧ Q x}.ncard = (L.filter p).length := by
  have e : {x | x ∈ R φ '' {u | u ∈ L} ∧ Q x} = R φ '' (((L.filter p).toFinset : Finset Q8) : Set Q8) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hq⟩
      exact ⟨u, ⟨hu, (h u hu).2 hq⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hp⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, (h u hu).1 hp⟩
  rw [e, Set.ncard_image_of_injective _ R_injective_phi_vendored, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (hL.filter _)]

theorem conj_raw_iff' (u z z' : Q8) :
    (u.mulRaw z).mulRaw u.conj = z'.twice.twice ↔ R φ u * R φ z * star (R φ u) = R φ z' := by
  rw [← R_conj_vendored]
  constructor
  · intro h
    exact (raw_to_R h.symm).symm
  · intro h
    apply R_injective_phi_vendored
    rw [R_twice_vendored, R_twice_vendored, R_mulRaw_vendored _ Real.goldenRatio_sq, R_mulRaw_vendored _ Real.goldenRatio_sq,
      smul_mul_assoc, h]

/-- The Hurwitz units as quaternions. -/
def hurwitzQ : Set (Quaternion ℝ) := R φ '' {h | h ∈ hurwitz}

/-- The frames a quaternion `x` commutes with. -/
def fixedFrames (x : Quaternion ℝ) : Set (Quaternion ℝ) := {y | y ∈ orbitZ ∧ x * y = y * x}

theorem fixedFrames_ncard (h : Q8) :
    (fixedFrames (R φ h)).ncard = (fifths.filter fun z => h.mulRaw z = z.mulRaw h).length := by
  rw [fixedFrames, orbit_eq]
  exact ncard_list_filter fifths fifths_twelve.2.1 _ (fun y => R φ h * y = y * R φ h)
    (fun z _ => by rw [decide_eq_true_iff, mulRaw_comm_iff])

/-- **A Hurwitz unit fixes all twelve frames if it is `±1`, none otherwise.** -/
theorem fixed_frames_hurwitz {h : Q8} (hh : h ∈ hurwitz) :
    (fixedFrames (R φ h)).ncard = if h.x0 = (2, 0) ∨ h.x0 = (-2, 0) then 12 else 0 := by
  rw [fixedFrames_ncard, fix_hurwitz_raw h hh]

/-- **The frames are a torsor of the Hurwitz units modulo `±1`**: for any two frames, exactly two Hurwitz units carry one to the other. -/
theorem frames_torsor {z z' : Q8} (hz : z ∈ fifths) (hz' : z' ∈ fifths) :
    {x | x ∈ hurwitzQ ∧ x * R φ z * star x = R φ z'}.ncard = 2 := by
  rw [hurwitzQ, ncard_list_filter hurwitz hurwitz_nodup (fun u => decide ((u.mulRaw z).mulRaw u.conj = z'.twice.twice))
    (fun x => x * R φ z * star x = R φ z') (fun u _ => by rw [decide_eq_true_iff, conj_raw_iff'])]
  exact torsor_raw z hz z' hz'

end RH.TwinLink
