import Vendor.Whole.Dec30.TwinLink.CoxeterTwelve

/-!
# 12 = 120 / 10: the fifth turn's centraliser among the unit icosians has ten elements, so there are twelve Coxeter frames

Tom, 2026-12-30: "Prove 12 = 120/10. Show ζ's centraliser among the 120 unit icosians has 10 elements, giving 12 frames".

The 120 unit icosians act on themselves by conjugation. The fifth unit `ζ = ((φ − 1)/2, 0, ½, φ/2)` is fixed exactly by the ten units that
commute with it, the powers of `−ζ` (the turn by 36° about `ζ`'s axis, with `−1` its fifth power); its conjugates are exactly the twelve fifth
units; and each fifth unit is reached by exactly ten units. So `120 = 12 · 10`, and the twelve simple systems of `fifth_is_coxeter` are
the twelve conjugates.

**What was there**, used by name: `GoldenIcosian.Uset`, `Uset_ncard_vendored` (the 120 unit icosians), `units_nodup_vendored`,
`R_injective_phi_vendored`, `R_conj_vendored`, `R_mulRaw_vendored`, `R_twice_vendored` (Oct31, `IcosianGroup`); `RH.SeedShell.fifths`,
`fifths_twelve` (Dec27); `zeta5`, `R_scalar` (join 470); `raw_to_R`, `fifths_coxeter`, `TurnCoxeter`, `PentagonCoxeter`, `PentagramCoxeter`
(join 476). Beside it, not used: `RH.SeedShell.seed_unsigned` (Dec27, `SpinTwelve`), the character count of the units turning the twelve
axes.

* `ncard_units_filter`, `mulRaw_comm_iff`, `conj_raw_iff`: the unit icosians' counts and relations read at `φ`.
* **`centraliser_ncard`**: `{x ∈ U | x ζ = ζ x}` has 10 elements. **`centraliser_cyclic`**: it is `{(−ζ)ⁿ | n < 10}` (`cyc`, `cyc_pow`,
  `R_negZeta`).
* **`orbit_eq`**, **`orbit_ncard`**: `{u ζ ū | u ∈ U}` is the set of the twelve fifth units. **`fiber_ncard`**: each fifth unit is `u ζ ū`
  for exactly ten units `u`.
* **`orbit_stabiliser`**: `|U| = |orbit| · |centraliser|`, `120 = 12 · 10`.
* **`twelve_frames`**: every conjugate `u ζ ū` is the left factor of `E₈`'s Coxeter element in some simple system, with its pentagon step
  `2 + C⁶` and pentagram step `2 + C¹²`; there are `120 / 10 = 12` of them.

**Triviality check.** The counts are finite checks over the 120 units by the kernel (`centraliser_ten_raw`, `conj_lands`, `conj_reaches`,
`fiber_ten`, `centraliser_cyc_raw`), read as statements about Mathlib quaternions through the injectivity of `R φ`. The content is the
orbit–stabiliser split of the binary icosahedral group at a fifth unit, and that the orbit is exactly the set of Coxeter left factors.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open GoldenIcosian RH.SeedShell

local notation "φ" => Real.goldenRatio

/-! ### Counting unit icosians at `φ` -/

theorem ncard_units_filter (p : Q8 → Bool) (Q : Quaternion ℝ → Prop) (h : ∀ u ∈ units, p u = true ↔ Q (R φ u)) :
    {x | x ∈ Uset φ ∧ Q x}.ncard = (units.filter p).length := by
  have e : {x | x ∈ Uset φ ∧ Q x} = R φ '' (((units.filter p).toFinset : Finset Q8) : Set Q8) := by
    ext x
    simp only [Set.mem_setOf_eq, Uset, Set.mem_image, Finset.mem_coe, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hq⟩
      exact ⟨u, ⟨hu, (h u hu).2 hq⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hp⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, (h u hu).1 hp⟩
  rw [e, Set.ncard_image_of_injective _ R_injective_phi_vendored, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (units_nodup_vendored.filter _)]

theorem mulRaw_comm_iff (p q : Q8) : p.mulRaw q = q.mulRaw p ↔ R φ p * R φ q = R φ q * R φ p := by
  constructor
  · intro h
    have h' := congrArg (R φ) h
    rw [R_mulRaw_vendored _ Real.goldenRatio_sq, R_mulRaw_vendored _ Real.goldenRatio_sq] at h'
    exact smul_right_injective (Quaternion ℝ) two_ne_zero h'
  · intro h
    apply R_injective_phi_vendored
    rw [R_mulRaw_vendored _ Real.goldenRatio_sq, R_mulRaw_vendored _ Real.goldenRatio_sq, h]

theorem conj_raw_iff (u z : Q8) :
    (u.mulRaw zeta5).mulRaw u.conj = z.twice.twice ↔ R φ u * R φ zeta5 * star (R φ u) = R φ z := by
  rw [← R_conj_vendored]
  constructor
  · intro h
    exact (raw_to_R h.symm).symm
  · intro h
    apply R_injective_phi_vendored
    rw [R_twice_vendored, R_twice_vendored, R_mulRaw_vendored _ Real.goldenRatio_sq, R_mulRaw_vendored _ Real.goldenRatio_sq,
      smul_mul_assoc, h]

/-! ### The kernel's counts over the 120 units -/

theorem centraliser_ten_raw : (units.filter fun u => u.mulRaw zeta5 = zeta5.mulRaw u).length = 10 := by decide +kernel

theorem conj_lands : ∀ u ∈ units, ∃ z ∈ fifths, (u.mulRaw zeta5).mulRaw u.conj = z.twice.twice := by decide +kernel

theorem conj_reaches : ∀ z ∈ fifths, ∃ u ∈ units, (u.mulRaw zeta5).mulRaw u.conj = z.twice.twice := by decide +kernel

theorem fiber_ten : ∀ z ∈ fifths, (units.filter fun u => (u.mulRaw zeta5).mulRaw u.conj = z.twice.twice).length = 10 := by
  decide +kernel

/-- `−ζ`, the turn by 36° about `ζ`'s axis. -/
def negZeta : Q8 := ⟨(1, -1), (0, 0), (-1, 0), (0, -1)⟩

/-- The powers `(−ζ)ⁿ`, `n < 10`. -/
def cyc : Fin 10 → Q8 :=
  ![⟨(2, 0), (0, 0), (0, 0), (0, 0)⟩,
    ⟨(1, -1), (0, 0), (-1, 0), (0, -1)⟩,
    ⟨(0, -1), (0, 0), (-1, 1), (1, 0)⟩,
    ⟨(0, 1), (0, 0), (-1, 1), (1, 0)⟩,
    ⟨(-1, 1), (0, 0), (-1, 0), (0, -1)⟩,
    ⟨(-2, 0), (0, 0), (0, 0), (0, 0)⟩,
    ⟨(-1, 1), (0, 0), (1, 0), (0, 1)⟩,
    ⟨(0, 1), (0, 0), (1, -1), (-1, 0)⟩,
    ⟨(0, -1), (0, 0), (1, -1), (-1, 0)⟩,
    ⟨(1, -1), (0, 0), (1, 0), (0, 1)⟩]

theorem cyc_step : ∀ k : Fin 9, (cyc k.succ).twice = (cyc k.castSucc).mulRaw negZeta := by decide +kernel

theorem centraliser_cyc_raw : (units.filter fun u => u.mulRaw zeta5 = zeta5.mulRaw u).Perm (List.ofFn cyc) := by decide +kernel

theorem R_negZeta : R φ negZeta = -R φ zeta5 := by
  ext <;> simp only [Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, R_re_vendored, R_imI_vendored,
    R_imJ_vendored, R_imK_vendored, cv, negZeta, zeta5] <;> push_cast <;> ring

theorem cyc_pow (n : ℕ) (hn : n < 10) : R φ (cyc ⟨n, hn⟩) = (-R φ zeta5) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, show cyc ⟨0, hn⟩ = ⟨(2 * 1, 0), (0, 0), (0, 0), (0, 0)⟩ from rfl, R_scalar]
    simp
  | succ n ih =>
    have h := congrArg (R φ) (cyc_step ⟨n, by omega⟩)
    rw [R_twice_vendored, R_mulRaw_vendored _ Real.goldenRatio_sq] at h
    have h' := smul_right_injective (Quaternion ℝ) two_ne_zero h
    simp only [Fin.succ_mk, Fin.castSucc_mk] at h'
    rw [h', ih (by omega), R_negZeta, pow_succ]

/-! ### Centraliser, orbit, orbit–stabiliser -/

/-- The unit icosians that commute with `ζ`. -/
def centZ : Set (Quaternion ℝ) := {x | x ∈ Uset φ ∧ x * R φ zeta5 = R φ zeta5 * x}

/-- The conjugates of `ζ` by the unit icosians. -/
def orbitZ : Set (Quaternion ℝ) := {y | ∃ x ∈ Uset φ, x * R φ zeta5 * star x = y}

/-- **`ζ`'s centraliser has ten elements.** -/
theorem centraliser_ncard : centZ.ncard = 10 := by
  rw [centZ, ncard_units_filter (fun u => decide (u.mulRaw zeta5 = zeta5.mulRaw u)) (fun x => x * R φ zeta5 = R φ zeta5 * x)
    (fun u _ => by rw [decide_eq_true_iff, mulRaw_comm_iff])]
  exact centraliser_ten_raw

/-- **It is the cyclic group of the turn by 36°**: the units commuting with `ζ` are `(−ζ)ⁿ`, `n < 10`. -/
theorem centraliser_cyclic : centZ = {x | ∃ n < 10, (-R φ zeta5) ^ n = x} := by
  ext x
  simp only [centZ, Uset, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨u, hu, rfl⟩, hc⟩
    have hm : u ∈ units.filter (fun u => u.mulRaw zeta5 = zeta5.mulRaw u) :=
      List.mem_filter.2 ⟨hu, by rw [decide_eq_true_iff, mulRaw_comm_iff]; exact hc⟩
    obtain ⟨k, hk⟩ := List.mem_ofFn.1 (centraliser_cyc_raw.mem_iff.1 hm)
    exact ⟨k, k.2, by rw [← hk, ← cyc_pow k k.2]⟩
  · rintro ⟨n, hn, rfl⟩
    have hm : cyc ⟨n, hn⟩ ∈ units.filter (fun u => u.mulRaw zeta5 = zeta5.mulRaw u) :=
      centraliser_cyc_raw.mem_iff.2 (List.mem_ofFn.2 ⟨_, rfl⟩)
    obtain ⟨hu, hc⟩ := List.mem_filter.1 hm
    rw [decide_eq_true_iff, mulRaw_comm_iff] at hc
    exact ⟨⟨cyc ⟨n, hn⟩, hu, cyc_pow n hn⟩, by rw [← cyc_pow n hn]; exact hc⟩

/-- **The conjugates of `ζ` are the twelve fifth units.** -/
theorem orbit_eq : orbitZ = R φ '' {z | z ∈ fifths} := by
  ext y
  constructor
  · rintro ⟨x, ⟨u, hu, rfl⟩, rfl⟩
    obtain ⟨z, hz, h⟩ := conj_lands u hu
    exact ⟨z, hz, ((conj_raw_iff u z).1 h).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨u, hu, h⟩ := conj_reaches z hz
    exact ⟨R φ u, ⟨u, hu, rfl⟩, (conj_raw_iff u z).1 h⟩

theorem orbit_ncard : orbitZ.ncard = 12 := by
  have e : {z | z ∈ fifths} = ((fifths.toFinset : Finset Q8) : Set Q8) := by ext; simp
  rw [orbit_eq, Set.ncard_image_of_injective _ R_injective_phi_vendored, e, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup fifths_twelve.2.1, fifths_twelve.1]

/-- **Each fifth unit is reached by exactly ten units.** -/
theorem fiber_ncard : ∀ z ∈ fifths, {x | x ∈ Uset φ ∧ x * R φ zeta5 * star x = R φ z}.ncard = 10 := by
  intro z hz
  rw [ncard_units_filter (fun u => decide ((u.mulRaw zeta5).mulRaw u.conj = z.twice.twice))
    (fun x => x * R φ zeta5 * star x = R φ z) (fun u _ => by rw [decide_eq_true_iff, conj_raw_iff])]
  exact fiber_ten z hz

/-- **Orbit and stabiliser: `120 = 12 · 10`.** -/
theorem orbit_stabiliser :
    (Uset φ).ncard = orbitZ.ncard * centZ.ncard ∧ (Uset φ).ncard = 120 ∧ orbitZ.ncard = 12 ∧ centZ.ncard = 10 := by
  refine ⟨?_, Uset_ncard_vendored, orbit_ncard, centraliser_ncard⟩
  rw [Uset_ncard_vendored, orbit_ncard, centraliser_ncard]

/-- **Twelve frames.** Every conjugate of `ζ` by a unit icosian is the left factor of `E₈`'s Coxeter element in some simple system, with
its pentagon step `2 + C⁶` and its pentagram step `2 + C¹²`; there are `120 / 10 = 12` conjugates. -/
theorem twelve_frames :
    (∀ y ∈ orbitZ, (∃ w : Q8, w ∈ units ∧ w.x0 = hf ∧ TurnCoxeter y (R φ w)) ∧ PentagonCoxeter (2 + y) ∧
      PentagramCoxeter (2 + y * y)) ∧
    orbitZ.ncard * centZ.ncard = (Uset φ).ncard ∧ orbitZ.ncard = 12 ∧ centZ.ncard = 10 := by
  refine ⟨fun y hy => ?_, orbit_stabiliser.1.symm, orbit_ncard, centraliser_ncard⟩
  rw [orbit_eq] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨⟨w, hwu, hw0, hT⟩, hA, hB⟩ := fifths_coxeter z hz
  exact ⟨⟨w, hwu, hw0, hT⟩, hA, hB⟩

end RH.TwinLink
