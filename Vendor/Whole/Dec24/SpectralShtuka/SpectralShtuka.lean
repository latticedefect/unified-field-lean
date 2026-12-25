import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka
import OAI.NumberTheory.Beal.Spectral
import OAI.NumberTheory.Transcendence.Arith.Place.QBot

/-!
# SpectralShtuka: OpenAI's Beal spectral inequality on the shtuka's leg modifications

OpenAI's proof of Beal (`OAI.NumberTheory.Beal.conjecture`) runs on `OAI.NumberTheory.Beal.Spectral.SpectralInequality`:
at each finite place `v` a `Flag`, a unimodular `2 × 2` integer matrix with rows `α`, `β` and weights `w`, `c`, `d`; the
input vector `x` fits every flag (`Flag.Fits`), the flags are stable (`Stable`: every line `z ≠ 0` has
`Σ_v weight_v · (−w_v/2 if cross_v z = 0, else +w_v/2) > width`), and the bound weighs the local heights
`δ_v(x) = −log max |x_i|_v`. This file reads those three pieces on the tree's lattice modifications
(`RH.AbsoluteShtuka.LegModification`), at `ℚ` where the places are the primes (Tom: "Join the Beal spectral inequality to
the shtuka leg modifications").

* **A flag is a basis and a one-leg modification.** `cross z = det(α, z)` and `pivot z = det(z, β)` are the coordinates
  of `z` in the basis `(α, β)`: `z = pivot z • α + cross z • β` (`decompose`), and `slope = cross/pivot` is the line's
  coordinate at the flag. At a prime `p` and level `k`, `flagLattice F p k = {z ∈ ℤ² : p^k ∣ cross z}` has index `p^k`
  (`index_flagLattice`), and `ℤ² ⊇ flagLattice` is a one-leg modification at `p` with change of degree `−k log p`
  (`flagMod`, `flagMod_degChange`).
* **Fitting a flag is lying in its lattice.** If the flag's weight is `c = k log p`, Beal's local fit at `p` (the value
  part of `FitsLocal`, `‖slope‖_p ≤ p^{−c/log p}`) holds for an integer vector with `p ∤ pivot` exactly when it lies in
  `flagLattice F p k` (`vBound_slope_iff`, `fitsLocal_mem`), and the same for Beal's global `Fits` at a place of `ℚ`
  (`fits_mem`).
* **Beal's stability term is a slope deficit.** The line `ℤz` meets the modification in `lineLattice F p k z`
  (`lineMod`). When `w = k log p` and the line is on the flag (`cross z = 0`) or prime to it (`p ∤ cross z`), Beal's term
  `±w/2` is half the bundle's change of degree minus the line's (`stable_summand`): `−w/2` on the flag line, which keeps
  its degree, `+w/2` off it, which loses all of `k log p`. Summed over the places of `ℚ` (each of weight `1`,
  `weight_rat`), Beal's stability sum at such a `z` is the sum over the legs of these deficits (`stable_sum_rat`), so
  `Stable` asks every such line to sit below half the bundle's change of degree by more than the band's width.
* **Beal's local height is the saturation's local degree.** At a place of `ℚ` over `p`, `δ_v(x) = v_p(gcd x) log p`
  (`delta_rat`), the local change of degree at `p` of `gcd · ℤ ⊆ ℤ`, the line `ℤx` inside its saturation, in the
  coordinate of the saturated line (`gcdMod`, `delta_eq_localChange`); summed over the places,
  `Σ_v weight_v δ_v(x) = log gcd(x)`, the change of degree of the saturation (`sum_delta_rat`).
-/

set_option autoImplicit false

namespace RH.SpectralShtuka

open RH.AbsoluteShtuka OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith

/-! ## 1. A Beal flag is a basis -/

section Basis

variable (F : Spectral.Flag)

/-- The determinant of the flag's matrix, written out. -/
theorem det_eq : F.mat 0 0 * F.mat 1 1 - F.mat 0 1 * F.mat 1 0 = 1 := by
  have h := F.det
  rw [Matrix.det_fin_two] at h
  exact h

/-- `cross z = det(α, z)` on integer vectors. -/
theorem cross_int (z : Fin 2 → ℤ) : F.cross z = F.mat 0 0 * z 1 - F.mat 0 1 * z 0 := by
  simp [Spectral.Flag.cross]

/-- `pivot z = det(z, β)` on integer vectors. -/
theorem pivot_int (z : Fin 2 → ℤ) : F.pivot z = z 0 * F.mat 1 1 - z 1 * F.mat 1 0 := by
  simp [Spectral.Flag.pivot]

/-- `cross` commutes with the cast from `ℤ`. -/
theorem cross_cast {R : Type*} [Ring R] (z : Fin 2 → ℤ) :
    F.cross (fun i => (z i : R)) = ((F.cross z : ℤ) : R) := by
  simp [Spectral.Flag.cross]

/-- `pivot` commutes with the cast from `ℤ`. -/
theorem pivot_cast {R : Type*} [Ring R] (z : Fin 2 → ℤ) :
    F.pivot (fun i => (z i : R)) = ((F.pivot z : ℤ) : R) := by
  simp [Spectral.Flag.pivot]

theorem cross_alpha : F.cross (F.mat 0) = 0 := by
  rw [cross_int]; ring

theorem cross_beta : F.cross (F.mat 1) = 1 := by
  rw [cross_int]; linarith [det_eq F]

theorem pivot_alpha : F.pivot (F.mat 0) = 1 := by
  rw [pivot_int]; linarith [det_eq F]

theorem pivot_beta : F.pivot (F.mat 1) = 0 := by
  rw [pivot_int]; ring

/-- **The flag is a basis**: every integer vector is `pivot z • α + cross z • β`, so `pivot` and `cross` are its
coordinates and the slope `cross/pivot` is the coordinate of its line. -/
theorem decompose (z : Fin 2 → ℤ) : z = F.pivot z • F.mat 0 + F.cross z • F.mat 1 := by
  have h := det_eq F
  funext i
  fin_cases i
  · simp [cross_int, pivot_int]; linear_combination (-(z 0)) * h
  · simp [cross_int, pivot_int]; linear_combination (-(z 1)) * h

theorem cross_zsmul (n : ℤ) (z : Fin 2 → ℤ) : F.cross (n • z) = n * F.cross z := by
  simp [cross_int]; ring

/-- `cross` as an additive map `ℤ² → ℤ`. -/
noncomputable def crossHom : (Fin 2 → ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun z => F.cross z) fun a b => by simp [cross_int]; ring

theorem crossHom_apply (z : Fin 2 → ℤ) : crossHom F z = F.cross z := rfl

/-- `cross` is onto: `cross (n • β) = n`. -/
theorem crossHom_surjective : Function.Surjective (crossHom F) := fun n =>
  ⟨n • F.mat 1, by rw [crossHom_apply, cross_zsmul, cross_beta, mul_one]⟩

end Basis

/-! ## 2. The flag's one-leg modification -/

section FlagMod

variable (F : Spectral.Flag)

/-- The lattice of the flag at `p` and level `k`: the integer vectors `p`-adically within `p^{−k}` of the flag's line,
`{z : p^k ∣ cross z}`. -/
noncomputable def flagLattice (p k : ℕ) : AddSubgroup (Fin 2 → ℤ) :=
  (AddSubgroup.zmultiples ((p ^ k : ℕ) : ℤ)).comap (crossHom F)

theorem mem_flagLattice {p k : ℕ} {z : Fin 2 → ℤ} :
    z ∈ flagLattice F p k ↔ ((p ^ k : ℕ) : ℤ) ∣ F.cross z := by
  rw [flagLattice, AddSubgroup.mem_comap, Int.mem_zmultiples_iff, crossHom_apply]

/-- The flag's line lies in its lattice at every level. -/
theorem alpha_mem_flagLattice (p k : ℕ) : F.mat 0 ∈ flagLattice F p k := by
  rw [mem_flagLattice, cross_alpha]; exact dvd_zero _

/-- The flag's lattice has index `p^k`. -/
theorem index_flagLattice (p k : ℕ) : (flagLattice F p k).index = p ^ k :=
  index_eq_of_comap (crossHom F) (crossHom_surjective F) (p ^ k) rfl

theorem primeFactors_pow_subset {p : ℕ} (hp : p.Prime) (k : ℕ) : (p ^ k).primeFactors ⊆ {p} := by
  intro q hq
  rw [Finset.mem_singleton]
  exact (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) hp).1
    ((Nat.prime_of_mem_primeFactors hq).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hq))

/-- **The flag as a one-leg modification** `ℤ² ⊇ flagLattice F p k`, leg `p`. -/
noncomputable def flagMod {p : ℕ} (hp : p.Prime) (k : ℕ) : LegModification (Fin 2 → ℤ) where
  L := ⊤
  L' := flagLattice F p k
  legs := {p}
  legs_prime := fun q hq => by rw [Finset.mem_singleton.1 hq]; exact hp
  down_ne_zero := by
    rw [top_inf_eq, AddSubgroup.relIndex_top_right, index_flagLattice]; exact pow_ne_zero _ hp.ne_zero
  up_ne_zero := by rw [top_inf_eq, AddSubgroup.relIndex_self]; exact one_ne_zero
  down_legs := by
    rw [top_inf_eq, AddSubgroup.relIndex_top_right, index_flagLattice]; exact primeFactors_pow_subset hp k
  up_legs := by rw [top_inf_eq, AddSubgroup.relIndex_self]; simp

theorem flagMod_down {p : ℕ} (hp : p.Prime) (k : ℕ) : (flagMod F hp k).down = p ^ k := by
  change (⊤ ⊓ flagLattice F p k).relIndex ⊤ = p ^ k
  rw [top_inf_eq, AddSubgroup.relIndex_top_right, index_flagLattice]

theorem flagMod_up {p : ℕ} (hp : p.Prime) (k : ℕ) : (flagMod F hp k).up = 1 := by
  change (⊤ ⊓ flagLattice F p k).relIndex (flagLattice F p k) = 1
  rw [top_inf_eq, AddSubgroup.relIndex_self]

/-- **The flag's change of degree is `−k log p`.** -/
theorem flagMod_degChange {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (flagMod F hp k).degChange = -(k * Real.log p) := by
  rw [LegModification.degChange, flagMod_down, flagMod_up]
  push_cast
  rw [Real.log_one, Real.log_pow]
  ring

end FlagMod

/-! ## 3. Fitting a flag is lying in its lattice -/

section Fits

variable (F : Spectral.Flag)

theorem norm_intCast_padicAlgCl {p : ℕ} [Fact p.Prime] (n : ℤ) : ‖(n : PadicAlgCl p)‖ = ‖(n : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends p (n : ℚ_[p]), map_intCast]

theorem norm_intCast_eq_one {p : ℕ} [Fact p.Prime] {n : ℤ} (h : ¬ (p : ℤ) ∣ n) : ‖(n : ℚ_[p])‖ = 1 :=
  le_antisymm (Padic.norm_int_le_one n) (not_lt.1 fun h' => h (Padic.norm_intCast_lt_one_iff.1 h'))

/-- **Beal's local fit at level `k` is membership.** For an integer vector with `p ∤ pivot z`, the bound
`‖slope z‖_p ≤ p^{−k}` of Beal's `VBound` holds exactly when `z ∈ flagLattice F p k`. -/
theorem vBound_slope_iff {p : ℕ} [Fact p.Prime] (k : ℕ) {z : Fin 2 → ℤ} (hpiv : ¬ (p : ℤ) ∣ F.pivot z) :
    VBound p (F.slope (fun i => (z i : PadicAlgCl p))) k ↔ z ∈ flagLattice F p k := by
  have hd := Padic.norm_int_le_pow_iff_dvd (p := p) (F.cross z) k
  rw [zpow_neg, zpow_natCast] at hd
  rw [VBound, Spectral.Flag.slope, norm_div, cross_cast, pivot_cast, norm_intCast_padicAlgCl,
    norm_intCast_padicAlgCl, norm_intCast_eq_one hpiv, div_one, mem_flagLattice,
    Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_natCast, hd]
  push_cast
  rfl

theorem c_div_log {p : ℕ} (hp : p.Prime) (k : ℕ) (hc : F.c = k * Real.log p) : F.c / Real.log p = k := by
  have hlog : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  rw [hc]
  field_simp

/-- **Beal's local fit puts the vector in the flag's lattice**, at the weight `c = k log p`. -/
theorem fitsLocal_mem {p : ℕ} [hp : Fact p.Prime] (k : ℕ) (hc : F.c = k * Real.log p) {z : Fin 2 → ℤ}
    (hpiv : ¬ (p : ℤ) ∣ F.pivot z) (h : F.FitsLocal (fun i => (z i : PadicAlgCl p))) :
    z ∈ flagLattice F p k := by
  have h1 := h.2.val
  rw [c_div_log F hp.out k hc] at h1
  exact (vBound_slope_iff F k hpiv).1 h1

/-- **Beal's global fit at a place of `ℚ` puts the vector in the flag's lattice** at the place's prime. -/
theorem fits_mem (v : FinPlace ℚ) (k : ℕ) (hc : F.c = k * Real.log v.resPrime.val) {z : Fin 2 → ℤ}
    (hpiv : ¬ (v.resPrime.val : ℤ) ∣ F.pivot z) (h : F.Fits v (fun i => (z i : ℚ))) :
    z ∈ flagLattice F v.resPrime.val k := by
  have h1 := h.2.val
  rw [c_div_log F v.resPrime.property k hc] at h1
  refine (vBound_slope_iff F k hpiv).1 ?_
  have he : v.embedding (F.slope fun i => (z i : ℚ)) = F.slope fun i => (z i : PadicAlgCl v.resPrime.val) := by
    rw [Spectral.Flag.slope, Spectral.Flag.slope, cross_cast, pivot_cast, cross_cast, pivot_cast, map_div₀,
      map_intCast, map_intCast]
  rwa [he] at h1

end Fits

/-! ## 4. Beal's stability term is a slope deficit -/

section Stable

variable (F : Spectral.Flag)

/-- The line `ℤz` met with the flag's lattice, in the line's coordinate `n ↦ n • z`. -/
noncomputable def lineLattice (p k : ℕ) (z : Fin 2 → ℤ) : AddSubgroup ℤ :=
  (flagLattice F p k).comap (zmultiplesHom (Fin 2 → ℤ) z)

theorem mem_lineLattice {p k : ℕ} {z : Fin 2 → ℤ} {n : ℤ} :
    n ∈ lineLattice F p k z ↔ ((p ^ k : ℕ) : ℤ) ∣ n * F.cross z := by
  rw [lineLattice, AddSubgroup.mem_comap, zmultiplesHom_apply, mem_flagLattice, cross_zsmul]

theorem zmultiples_le_lineLattice (p k : ℕ) (z : Fin 2 → ℤ) :
    AddSubgroup.zmultiples ((p ^ k : ℕ) : ℤ) ≤ lineLattice F p k z := by
  intro n hn
  rw [Int.mem_zmultiples_iff] at hn
  rw [mem_lineLattice]
  exact Dvd.dvd.mul_right hn _

theorem index_lineLattice_dvd (p k : ℕ) (z : Fin 2 → ℤ) : (lineLattice F p k z).index ∣ p ^ k := by
  have h := AddSubgroup.index_dvd_of_le (zmultiples_le_lineLattice F p k z)
  rwa [Int.index_zmultiples, Int.natAbs_natCast] at h

/-- On the flag's line the line keeps all of itself. -/
theorem lineLattice_of_cross_eq_zero {p k : ℕ} {z : Fin 2 → ℤ} (h : F.cross z = 0) :
    lineLattice F p k z = ⊤ := by
  ext n; simp [mem_lineLattice, h]

/-- Prime to the flag at `p`, the line keeps only `p^k ℤ`. -/
theorem lineLattice_of_not_dvd {p k : ℕ} (hp : p.Prime) {z : Fin 2 → ℤ} (h : ¬ (p : ℤ) ∣ F.cross z) :
    lineLattice F p k z = AddSubgroup.zmultiples ((p ^ k : ℕ) : ℤ) := by
  have hc : IsCoprime ((p ^ k : ℕ) : ℤ) (F.cross z) := by
    push_cast
    exact (((Int.prime_iff_natAbs_prime.2 (by simpa using hp))).coprime_iff_not_dvd.2 h).pow_left
  ext n
  rw [mem_lineLattice, Int.mem_zmultiples_iff]
  exact ⟨fun hn => hc.dvd_of_dvd_mul_right hn, fun hn => Dvd.dvd.mul_right hn _⟩

/-- **The line's modification** `ℤz ⊇ ℤz ⊓ flagLattice F p k`, leg `p`, in the line's coordinate. -/
noncomputable def lineMod {p : ℕ} (hp : p.Prime) (k : ℕ) (z : Fin 2 → ℤ) : LegModification ℤ where
  L := ⊤
  L' := lineLattice F p k z
  legs := {p}
  legs_prime := fun q hq => by rw [Finset.mem_singleton.1 hq]; exact hp
  down_ne_zero := by
    rw [top_inf_eq, AddSubgroup.relIndex_top_right]
    exact fun h => pow_ne_zero k hp.ne_zero (Nat.eq_zero_of_zero_dvd (h ▸ index_lineLattice_dvd F p k z))
  up_ne_zero := by rw [top_inf_eq, AddSubgroup.relIndex_self]; exact one_ne_zero
  down_legs := by
    rw [top_inf_eq, AddSubgroup.relIndex_top_right]
    exact (Nat.primeFactors_mono (index_lineLattice_dvd F p k z) (pow_ne_zero k hp.ne_zero)).trans
      (primeFactors_pow_subset hp k)
  up_legs := by rw [top_inf_eq, AddSubgroup.relIndex_self]; simp

theorem lineMod_down {p : ℕ} (hp : p.Prime) (k : ℕ) (z : Fin 2 → ℤ) :
    (lineMod F hp k z).down = (lineLattice F p k z).index := by
  change (⊤ ⊓ lineLattice F p k z).relIndex ⊤ = _
  rw [top_inf_eq, AddSubgroup.relIndex_top_right]

theorem lineMod_up {p : ℕ} (hp : p.Prime) (k : ℕ) (z : Fin 2 → ℤ) : (lineMod F hp k z).up = 1 := by
  change (⊤ ⊓ lineLattice F p k z).relIndex (lineLattice F p k z) = 1
  rw [top_inf_eq, AddSubgroup.relIndex_self]

/-- The flag's own line keeps its degree. -/
theorem lineMod_degChange_of_cross_eq_zero {p : ℕ} (hp : p.Prime) (k : ℕ) {z : Fin 2 → ℤ}
    (h : F.cross z = 0) : (lineMod F hp k z).degChange = 0 := by
  rw [LegModification.degChange, lineMod_down, lineMod_up, lineLattice_of_cross_eq_zero F h,
    AddSubgroup.index_top]
  simp

/-- A line prime to the flag loses all of `k log p`. -/
theorem lineMod_degChange_of_not_dvd {p : ℕ} (hp : p.Prime) (k : ℕ) {z : Fin 2 → ℤ}
    (h : ¬ (p : ℤ) ∣ F.cross z) : (lineMod F hp k z).degChange = -(k * Real.log p) := by
  rw [LegModification.degChange, lineMod_down, lineMod_up, lineLattice_of_not_dvd F hp h, Int.index_zmultiples,
    Int.natAbs_natCast]
  push_cast
  rw [Real.log_one, Real.log_pow]
  ring

/-- **Beal's stability term is half the bundle's change of degree minus the line's.** With `w = k log p`, for a line on
the flag or prime to it at `p`, the term `−w/2` if `cross z = 0`, `+w/2` otherwise, of Beal's `Stable` equals
`degChange(flagMod)/2 − degChange(lineMod)`. -/
theorem stable_summand {p : ℕ} (hp : p.Prime) (k : ℕ) (hw : F.w = k * Real.log p) {z : Fin 2 → ℤ}
    (hz : F.cross z = 0 ∨ ¬ (p : ℤ) ∣ F.cross z) :
    (if F.cross (fun i => (z i : ℚ)) = 0 then -F.w / 2 else F.w / 2) =
      (flagMod F hp k).degChange / 2 - (lineMod F hp k z).degChange := by
  rw [flagMod_degChange, hw]
  rcases hz with h | h
  · rw [if_pos (by rw [cross_cast, h, Int.cast_zero]), lineMod_degChange_of_cross_eq_zero F hp k h]
    ring
  · have h0 : F.cross z ≠ 0 := fun h0 => h (h0 ▸ dvd_zero _)
    rw [if_neg (by rw [cross_cast]; exact_mod_cast h0), lineMod_degChange_of_not_dvd F hp k h]
    ring

/-- Every finite place of `ℚ` has Beal's weight `1`. -/
theorem weight_rat (v : FinPlace ℚ) : v.place.weight = 1 := by
  rw [Place.weight, Place.deg_fin, FinPlace.deg_one v (Module.finrank_self ℚ)]
  simp

/-- **Beal's stability sum over the places of `ℚ` is a sum of slope deficits over the legs.** Let the flags be trivial
(`w = 0`) off a finite set `S` of places and of weight `w_v = k_v log p_v` on it. For an integer `z` on or prime to the
flag at every place of `S`, the sum in Beal's `Stable` at `z` is
`Σ_{v ∈ S} (degChange(flagMod_v)/2 − degChange(lineMod_v))`. -/
theorem stable_sum_rat (flag : FinPlace ℚ → Spectral.Flag) (S : Finset (FinPlace ℚ))
    (hS : ∀ v ∉ S, (flag v).w = 0) (k : FinPlace ℚ → ℕ)
    (hw : ∀ v ∈ S, (flag v).w = k v * Real.log v.resPrime.val) {z : Fin 2 → ℤ}
    (hz : ∀ v ∈ S, (flag v).cross z = 0 ∨ ¬ (v.resPrime.val : ℤ) ∣ (flag v).cross z) :
    ∑ᶠ v, v.place.weight *
        (if (flag v).cross (fun i => (z i : ℚ)) = 0 then -(flag v).w / 2 else (flag v).w / 2) =
      ∑ v ∈ S, ((flagMod (flag v) v.resPrime.property (k v)).degChange / 2 -
        (lineMod (flag v) v.resPrime.property (k v) z).degChange) := by
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?_]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [weight_rat, one_mul]
    exact stable_summand (flag v) v.resPrime.property (k v) (hw v hv) (hz v hv)
  · intro v hv
    by_contra hvS
    apply hv
    simp [hS v hvS]

end Stable

/-! ## 5. Beal's local height is the saturation's local degree -/

section Height

theorem norm_natCast_padic {p : ℕ} [Fact p.Prime] {m : ℕ} (hm : m ≠ 0) :
    ‖(m : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValNat p m : ℤ)) := by
  have h := Padic.eq_padicNorm (p := p) (m : ℚ)
  push_cast at h
  rw [h, padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hm), padicValRat.of_nat]
  push_cast; rfl

theorem neg_log_norm_natCast {p : ℕ} [hp : Fact p.Prime] {m : ℕ} (hm : m ≠ 0) :
    -Real.log ‖(m : ℚ_[p])‖ = localDeg m p := by
  rw [norm_natCast_padic hm, Real.log_zpow, localDeg, Nat.factorization_def m hp.out]
  simp only [Int.cast_neg, Int.cast_natCast, neg_mul, neg_neg]

/-- At a place of `ℚ`, Beal's absolute value of an integer is its `p`-adic norm. -/
theorem abv_intCast (v : FinPlace ℚ) (n : ℤ) : v.abv (n : ℚ) = ‖(n : ℚ_[v.resPrime.val])‖ := by
  rw [← FinPlace.norm_embedding, map_intCast, norm_intCast_padicAlgCl]

/-- The larger `p`-adic norm of two integers is the norm of their gcd (Bézout one way, divisibility the other). -/
theorem max_norm_eq_gcd {p : ℕ} [Fact p.Prime] (a b : ℤ) :
    max ‖(a : ℚ_[p])‖ ‖(b : ℚ_[p])‖ = ‖(((Int.gcd a b : ℕ) : ℤ) : ℚ_[p])‖ := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := Int.gcd_dvd_left (a := a) (b := b)
    obtain ⟨n, hn⟩ := Int.gcd_dvd_right (a := a) (b := b)
    refine max_le ?_ ?_
    · conv_lhs => rw [hm]
      push_cast
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one m)
    · conv_lhs => rw [hn]
      push_cast
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one n)
  · rw [Int.gcd_eq_gcd_ab a b]
    push_cast
    refine (Padic.nonarchimedean _ _).trans (max_le_max ?_ ?_)
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Padic.norm_int_le_one _)

theorem gcd_ne_zero_of_ne_zero {x : Fin 2 → ℤ} (hx : x ≠ 0) : Int.gcd (x 0) (x 1) ≠ 0 := by
  intro h
  rw [Int.gcd_eq_zero_iff] at h
  exact hx (funext fun i => by fin_cases i <;> simp [h.1, h.2])

/-- **Beal's local height at a place of `ℚ` is the local degree of the gcd**: `δ_v(x) = v_p(gcd x) log p`. -/
theorem delta_rat (v : FinPlace ℚ) {x : Fin 2 → ℤ} (hx : x ≠ 0) :
    Spectral.delta v (fun i => (x i : ℚ)) = localDeg (Int.gcd (x 0) (x 1)) v.resPrime.val := by
  rw [Spectral.delta, abv_intCast, abv_intCast, max_norm_eq_gcd]
  push_cast
  exact neg_log_norm_natCast (gcd_ne_zero_of_ne_zero hx)

/-- **The saturation of a line** in the line's coordinate: `x = g · (x/g)` with `g = gcd x`, so `ℤx` is `gℤ` inside the
saturated line `ℤ`; the modification `gℤ ⊆ ℤ`, legs the primes of `g`. -/
noncomputable def gcdMod {g : ℕ} (hg : g ≠ 0) : LegModification ℤ where
  L := AddSubgroup.zmultiples (g : ℤ)
  L' := ⊤
  legs := g.primeFactors
  legs_prime _ hp := Nat.prime_of_mem_primeFactors hp
  down_ne_zero := by rw [inf_top_eq, AddSubgroup.relIndex_self]; exact one_ne_zero
  up_ne_zero := by
    rw [inf_top_eq, AddSubgroup.relIndex_top_right, Int.index_zmultiples, Int.natAbs_natCast]; exact hg
  down_legs := by rw [inf_top_eq, AddSubgroup.relIndex_self]; simp
  up_legs := by rw [inf_top_eq, AddSubgroup.relIndex_top_right, Int.index_zmultiples, Int.natAbs_natCast]

theorem gcdMod_down {g : ℕ} (hg : g ≠ 0) : (gcdMod hg).down = 1 := by
  change (AddSubgroup.zmultiples (g : ℤ) ⊓ ⊤).relIndex (AddSubgroup.zmultiples (g : ℤ)) = 1
  rw [inf_top_eq, AddSubgroup.relIndex_self]

theorem gcdMod_up {g : ℕ} (hg : g ≠ 0) : (gcdMod hg).up = g := by
  change (AddSubgroup.zmultiples (g : ℤ) ⊓ ⊤).relIndex ⊤ = g
  rw [inf_top_eq, AddSubgroup.relIndex_top_right, Int.index_zmultiples, Int.natAbs_natCast]

theorem gcdMod_localChange {g : ℕ} (hg : g ≠ 0) (p : ℕ) : (gcdMod hg).localChange p = localDeg g p := by
  rw [LegModification.localChange, gcdMod_up, gcdMod_down]
  simp [localDeg]

theorem gcdMod_degChange {g : ℕ} (hg : g ≠ 0) : (gcdMod hg).degChange = Real.log g := by
  rw [LegModification.degChange, gcdMod_up, gcdMod_down]
  simp

/-- **Beal's local height is the local change of degree of the saturation** at the place's prime. -/
theorem delta_eq_localChange (v : FinPlace ℚ) {x : Fin 2 → ℤ} (hx : x ≠ 0) :
    Spectral.delta v (fun i => (x i : ℚ)) = (gcdMod (gcd_ne_zero_of_ne_zero hx)).localChange v.resPrime.val := by
  rw [delta_rat v hx, gcdMod_localChange]

/-- **Beal's height sum is the saturation's change of degree**: `Σ_v weight_v δ_v(x) = log gcd(x)` over the places of
`ℚ`, the product formula of the modification `gcdMod`. -/
theorem sum_delta_rat {x : Fin 2 → ℤ} (hx : x ≠ 0) :
    ∑ᶠ v : FinPlace ℚ, v.place.weight * Spectral.delta v (fun i => (x i : ℚ)) =
      (gcdMod (gcd_ne_zero_of_ne_zero hx)).degChange := by
  set g := Int.gcd (x 0) (x 1) with hg
  let e : FinPlace ℚ ≃ Nat.Primes := Equiv.ofBijective _
    ⟨FinPlace.resPrime_injective (Module.finrank_self ℚ), FinPlace.resPrime_surjective⟩
  have h1 : ∀ v : FinPlace ℚ, v.place.weight * Spectral.delta v (fun i => (x i : ℚ)) = localDeg g (e v : ℕ) :=
    fun v => by rw [weight_rat, one_mul, delta_rat v hx]; rfl
  have h2 : ∑ᶠ v : FinPlace ℚ, localDeg g (e v : ℕ) = ∑ᶠ q : Nat.Primes, localDeg g (q : ℕ) :=
    finsum_comp_equiv e (f := fun q : Nat.Primes => localDeg g (q : ℕ))
  have h3 : ∑ᶠ q : Nat.Primes, localDeg g (q : ℕ) = ∑ᶠ n : ℕ, localDeg g n := by
    have h := finsum_subtype_eq_finsum_cond (f := fun n => localDeg g n) Nat.Prime
    refine h.trans (finsum_congr fun n => ?_)
    rw [finsum_eq_if]
    split_ifs with hn
    · rfl
    · exact (localDeg_eq_zero fun h' => hn (Nat.prime_of_mem_primeFactors h')).symm
  have h4 : ∑ᶠ n : ℕ, localDeg g n = ∑ n ∈ g.primeFactors, localDeg g n := by
    refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
    rw [Function.mem_support] at hn
    rw [Finset.mem_coe]
    by_contra h'
    exact hn (localDeg_eq_zero h')
  rw [finsum_congr h1, h2, h3, h4, gcdMod_degChange, ← log_eq_sum_localDeg subset_rfl]

end Height

end RH.SpectralShtuka
