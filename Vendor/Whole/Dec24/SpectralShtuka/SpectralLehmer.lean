import Vendor.Whole.Dec24.SpectralShtuka.SpectralProof
import Vendor.Whole.Dec18.TurokCmHartnollMp.EtaExpansion
import Vendor.Whole.Dec24.D16Rung.Gap

/-!
# SpectralLehmer: Ramanujan's 691 on Beal's branch, on the proof's Lehmer node and on the rank-16 count

The proof picture `RH.ProofStitch.shtuka_picture_proved` takes `LehmerTau` (`τ(p) ≠ 0` at every prime) and `DeligneBound`;
the tree proves Ramanujan's congruence `τ(p) ≡ 1 + p¹¹ (mod 691)` at every prime for the record's `τ`
(`RH.EtaExpansion.hram`, from `E₁₂ − E₆² = (762048/691) Δ` and `tauLink`). This file reads that congruence on Beal's
admissible branch, on the proof's Lehmer node and on the rank-16 neighbour count (Tom: "OKAY GREAT we are crushing it what
else?").

* **Lehmer off one class, at every prime.** In `𝔽₆₉₁`, `x¹¹ = −1` forces `x = −1` (`zmod691_pow_eleven`), so
  `691 ∣ τ(p)` exactly when `p ≡ −1 (mod 691)` (`dvd_tau_iff`), and `τ(p) ≠ 0` at every prime off that class
  (`tau_ne_zero_of_ne_neg_one`), in particular at every prime below `1381` (`tau_ne_zero_lt_1381`), the first prime of the
  class (`prime_1381`, `dvd_tau_1381`). No `τ` is computed.
* **Beal's admissible branch at those primes** (`delta_admissible_of_ne_neg_one`, `delta_admissible_lt_1381`), through
  `lehmer_at_iff_admissible`.
* **The proof's Lehmer node is one residue class.** `LehmerTau ↔ ∀ p ≡ −1 (mod 691), τ(p) ≠ 0` (`lehmerTau_iff_class`), so
  the shtuka picture follows from the genus nodes, `DeligneDelta ℓ`, Δ's local Riemann hypothesis and Beal's admissibility
  on the class `p ≡ −1 (mod 691)` alone (`shtuka_picture_of_beal_class`, `shtuka_picture_5040_of_beal_class`).
* **Deligne is the Ramanujan window of the rank-16 gap; Lehmer is its centre.** With `N = 1 + p + p² + p³` and
  `q = p¹¹`: `|τ(p)| ≤ 2√q` exactly when `N(√q − 1)² ≤ gap16 p ≤ N(√q + 1)²` (`deligne_at_iff_window`,
  `deligneBound_iff_window`), and `τ(p) ≠ 0` exactly when `gap16 p ≠ N(1 + q)` (`lehmer_at_iff_centre`). The lower edge is
  `RH.ShtukaFamily.gap16_ge_touch`.
* **The count's 691 is Ramanujan's 691.** `CountCL`'s value `405 N (1 + p¹¹ − τ(p))/691` counts lattices, so it is a natural
  number; at an odd `p ≢ −1 (mod 691)` that alone gives Ramanujan's congruence (`ramanujan_of_countCL`: `691` divides
  neither `405`, `1 + p` nor `1 + p²`, since `−1` is not a square mod `691`). Conversely, with the proved congruence, the
  `D16⁺`-neighbours of `E8 ⊕ E8` at `p` number `405 N m(p)`, `m(p) = (1 + p¹¹ − τ(p))/691` (`nbr_eq_ramanujan`,
  `dvd_nbr`). Under `WardBalanced16` and `CountCL` the gap is `691 t(p)` (`RH.D16Rung.countCL_iff_gap`), so Deligne at an
  odd `p` is `691 t(p)` in the window and Lehmer is `691 t(p) ≠ N(1 + p¹¹)` (`deligne_at_iff_count_window`,
  `lehmer_at_iff_count`).
-/

set_option autoImplicit false

namespace RH.SpectralShtuka

open RH.Rank16Holonomy RH.GluedGenus RH.ShtukaFamily RH.PhaseIndependence RH.PhaseIndependence.Shtuka
open OAI.NumberTheory.Beal.Cyclic (Qbar)

/-! ## 35. Ramanujan's 691 decides Lehmer off one class -/

section Lehmer691

theorem prime_691 : Nat.Prime 691 := by norm_num

theorem zmod691_ne_zero {n : ℕ} (h : ¬ 691 ∣ n) : (n : ZMod 691) ≠ 0 := fun h0 =>
  h ((ZMod.natCast_eq_zero_iff _ _).1 h0)

theorem zmod691_self : (691 : ZMod 691) = 0 := by exact_mod_cast ZMod.natCast_self 691

/-- In `𝔽₆₉₁`, an eleventh root of `−1` is `−1`: `x²² = 1 = x⁶⁹⁰` and `gcd(22, 690) = 2`. -/
theorem zmod691_pow_eleven {x : ZMod 691} (hx : x ^ 11 = -1) : x = -1 := by
  have := Fact.mk prime_691
  have h0 : x ≠ 0 := by
    rintro rfl
    norm_num at hx
  have h690 : x ^ 690 = 1 := ZMod.pow_card_sub_one_eq_one h0
  have h22 : x ^ 22 = 1 := by
    rw [show 22 = 11 * 2 by rfl, pow_mul, hx]
    norm_num
  have h2 : x ^ 2 = 1 := by
    have h := (pow_gcd_eq_one (M := ZMod 691)).2 ⟨h690, h22⟩
    simpa using h
  have h1 : (x - 1) * (x + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.1 h1 with h | h
  · have hx1 : x = 1 := sub_eq_zero.1 h
    subst hx1
    have h2z : ((2 : ℕ) : ZMod 691) = 0 := by push_cast; linear_combination hx
    exact (zmod691_ne_zero (by norm_num) h2z).elim
  · exact eq_neg_of_add_eq_zero_left h

/-- `−1` is not a square mod `691` (`691 ≡ 3 mod 4`). -/
theorem zmod691_sq_ne_neg_one (x : ZMod 691) : x ^ 2 ≠ -1 := by
  have := Fact.mk prime_691
  intro h
  have := (ZMod.exists_sq_eq_neg_one_iff (p := 691)).1 ⟨x, by rw [← h]; ring⟩
  exact this (by norm_num)

/-- **Ramanujan's congruence in `𝔽₆₉₁`**, for the record's `τ` at every prime. -/
theorem tau_zmod691 {p : ℕ} (hp : p.Prime) : ((tau p : ℤ) : ZMod 691) = 1 + (p : ZMod 691) ^ 11 := by
  have h := RH.EtaExpansion.hram p hp
  have h0 : ((1 + (p : ℤ) ^ 11 - tau p : ℤ) : ZMod 691) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 691).2 (by exact_mod_cast h)
  push_cast at h0
  linear_combination -h0

/-- **`691 ∣ τ(p)` exactly when `p ≡ −1 (mod 691)`.** -/
theorem dvd_tau_iff {p : ℕ} (hp : p.Prime) : (691 : ℤ) ∣ tau p ↔ (p : ZMod 691) = -1 := by
  have e : (691 : ℤ) ∣ tau p ↔ ((tau p : ℤ) : ZMod 691) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    norm_num
  rw [e, tau_zmod691 hp]
  constructor
  · intro h
    exact zmod691_pow_eleven (by linear_combination h)
  · intro h
    rw [h]
    norm_num

/-- **Lehmer at every prime off one class**: `τ(p) ≠ 0` whenever `p ≢ −1 (mod 691)`. -/
theorem tau_ne_zero_of_ne_neg_one {p : ℕ} (hp : p.Prime) (h : (p : ZMod 691) ≠ -1) : tau p ≠ 0 := by
  intro h0
  exact h ((dvd_tau_iff hp).1 (h0 ▸ dvd_zero _))

/-- Below `1381` the class `p ≡ −1 (mod 691)` holds only `690`. -/
theorem eq_690_of_neg_one {p : ℕ} (h : (p : ZMod 691) = -1) (hlt : p < 1381) : p = 690 := by
  have h1 : ((p + 1 : ℕ) : ZMod 691) = 0 := by
    push_cast
    rw [h]
    ring
  obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h1
  omega

/-- **Lehmer at every prime below `1381`**, from the congruence alone. -/
theorem tau_ne_zero_lt_1381 {p : ℕ} (hp : p.Prime) (hlt : p < 1381) : tau p ≠ 0 :=
  tau_ne_zero_of_ne_neg_one hp fun h => by
    have := eq_690_of_neg_one h hlt
    subst this
    norm_num at hp

theorem prime_1381 : Nat.Prime 1381 := by norm_num

/-- `1381` is the first prime of the class: `691 ∣ τ(1381)`. -/
theorem dvd_tau_1381 : (691 : ℤ) ∣ tau 1381 :=
  (dvd_tau_iff prime_1381).2 (eq_neg_of_add_eq_zero_left (by
    have h : ((1381 + 1 : ℕ) : ZMod 691) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (by norm_num)
    exact_mod_cast h))

/-- **The proof's Lehmer node is one residue class.** -/
theorem lehmerTau_iff_class :
    LehmerTau ↔ ∀ p : ℕ, p.Prime → (p : ZMod 691) = -1 → tau p ≠ 0 := by
  constructor
  · intro hL p hp _
    exact hL p hp
  · intro h p hp
    by_cases hc : (p : ZMod 691) = -1
    · exact h p hp hc
    · exact tau_ne_zero_of_ne_neg_one hp hc

/-- **Beal's admissible branch at every prime off the class.** -/
theorem delta_admissible_of_ne_neg_one {p : ℕ} (hp : p.Prime) (h : (p : ZMod 691) ≠ -1) :
    ∀ α β : Qbar, α + β = ((tau p : ℤ) : Qbar) → α * β = (((p : ℤ) ^ 11 : ℤ) : Qbar) →
      ∀ t ∈ ({α / β, β / α} : Finset Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 :=
  (lehmer_at_iff_admissible hp).1 (tau_ne_zero_of_ne_neg_one hp h)

/-- **Beal's admissible branch at every prime below `1381`.** -/
theorem delta_admissible_lt_1381 {p : ℕ} (hp : p.Prime) (hlt : p < 1381) :
    ∀ α β : Qbar, α + β = ((tau p : ℤ) : Qbar) → α * β = (((p : ℤ) ^ 11 : ℤ) : Qbar) →
      ∀ t ∈ ({α / β, β / α} : Finset Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1 :=
  (lehmer_at_iff_admissible hp).1 (tau_ne_zero_lt_1381 hp hlt)

end Lehmer691

/-! ## 36. The shtuka picture with Lehmer on one class -/

section PictureClass

/-- Beal's admissibility on the class `p ≡ −1 (mod 691)` is the proof's `LehmerTau`. -/
theorem lehmerTau_of_beal_class
    (hB : ∀ p : ℕ, p.Prime → (p : ZMod 691) = -1 → ∀ α β : Qbar, α + β = ((tau p : ℤ) : Qbar) →
      α * β = (((p : ℤ) ^ 11 : ℤ) : Qbar) → ∀ t ∈ ({α / β, β / α} : Finset Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) :
    LehmerTau :=
  lehmerTau_iff_class.2 fun p hp hc => (lehmer_at_iff_admissible hp).2 (hB p hp hc)

/-- **The shtuka picture from the genus, `DeligneDelta ℓ`, Δ's local Riemann hypothesis and Beal's admissibility on the
class `p ≡ −1 (mod 691)` alone.** -/
theorem shtuka_picture_of_beal_class (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd)
    (hC : CountCL nbrOdd) (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ)
    (hRH : ∀ p : ℕ, p.Prime →
      ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((tau p : ℝ) / (p : ℝ) ^ 5) p s = 0 → s.re = 1 / 2)
    (hB : ∀ p : ℕ, p.Prime → (p : ZMod 691) = -1 → ∀ α β : Qbar, α + β = ((tau p : ℤ) : Qbar) →
      α * β = (((p : ℤ) ^ 11 : ℤ) : Qbar) → ∀ t ∈ ({α / β, β / α} : Finset Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) :
    ShtukaPicture nbrOdd :=
  RH.ProofStitch.shtuka_picture_proved nbrOdd hW hC ℓ hD (deligneBound_iff_local_rh.2 hRH)
    (lehmerTau_of_beal_class hB)

/-- **The same through the 5040 mend.** -/
theorem shtuka_picture_5040_of_beal_class (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd)
    (hC : CountCL nbrOdd) (ℓ : ℕ) [Fact ℓ.Prime] (hdesc : QuadraticDescent (8 * 2) ℓ)
    (htr : ∀ D, Squarefree D → 0 < D →
      ∃ U : UnitaryGenus D,
        UnitaryTransfer (rank16 nbrOdd) U ∧ UnitaryHolonomy5040 ℓ U)
    (htw : Twist5040 ℓ (rank16 nbrOdd))
    (hRH : ∀ p : ℕ, p.Prime →
      ∀ s : ℂ, RH.PhotonRenorm.heckePoly ((tau p : ℝ) / (p : ℝ) ^ 5) p s = 0 → s.re = 1 / 2)
    (hB : ∀ p : ℕ, p.Prime → (p : ZMod 691) = -1 → ∀ α β : Qbar, α + β = ((tau p : ℤ) : Qbar) →
      α * β = (((p : ℤ) ^ 11 : ℤ) : Qbar) → ∀ t ∈ ({α / β, β / α} : Finset Qbar), t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) :
    ShtukaPicture nbrOdd :=
  RH.ProofStitch.shtuka_picture_5040_proved nbrOdd hW hC ℓ hdesc htr htw (deligneBound_iff_local_rh.2 hRH)
    (lehmerTau_of_beal_class hB)

end PictureClass

/-! ## 37. Deligne is the Ramanujan window of the rank-16 gap; Lehmer is its centre -/

section Window

/-- The rank-16 gap over `ℝ`: `gap16 p = (1 + p + p² + p³)(1 + p¹¹ − τ(p))`. -/
theorem gap16_real (p : ℕ) :
    ((gap16 p : ℚ) : ℝ) = (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℝ) ^ 11 - tau p) := by
  rw [gap16, N16_sub_mu16]
  push_cast
  ring

/-- **Deligne at `p` is the Ramanujan window of the gap**: `|τ(p)| ≤ 2p^{11/2}` exactly when
`N(√(p¹¹) − 1)² ≤ gap16 p ≤ N(√(p¹¹) + 1)²`, `N = 1 + p + p² + p³`. -/
theorem deligne_at_iff_window (p : ℕ) :
    |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) ↔
      (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 ≤ ((gap16 p : ℚ) : ℝ) ∧
        ((gap16 p : ℚ) : ℝ) ≤ (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) + 1) ^ 2 := by
  rw [← RH.PhaseIndependence.Shtuka.sqrt_pow_eleven, gap16_real, abs_le]
  have hN : (0 : ℝ) < 1 + p + p ^ 2 + p ^ 3 := by positivity
  have hs : Real.sqrt ((p : ℝ) ^ 11) ^ 2 = (p : ℝ) ^ 11 := Real.sq_sqrt (by positivity)
  set s := Real.sqrt ((p : ℝ) ^ 11)
  set N : ℝ := 1 + p + p ^ 2 + p ^ 3
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · refine mul_le_mul_of_nonneg_left ?_ hN.le
      nlinarith
    · refine mul_le_mul_of_nonneg_left ?_ hN.le
      nlinarith
  · rintro ⟨h1, h2⟩
    have h1' := le_of_mul_le_mul_left h1 hN
    have h2' := le_of_mul_le_mul_left h2 hN
    constructor <;> nlinarith

/-- **Deligne's bound is the Ramanujan window at every prime.** -/
theorem deligneBound_iff_window :
    DeligneBound ↔ ∀ p : ℕ, p.Prime →
      (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 ≤ ((gap16 p : ℚ) : ℝ) ∧
        ((gap16 p : ℚ) : ℝ) ≤ (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) + 1) ^ 2 :=
  forall₂_congr fun p _ => deligne_at_iff_window p

/-- **Lehmer at `p` is the gap off the window's centre**: `τ(p) ≠ 0` exactly when `gap16 p ≠ N(1 + p¹¹)`. -/
theorem lehmer_at_iff_centre (p : ℕ) :
    tau p ≠ 0 ↔ gap16 p ≠ (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11) := by
  rw [gap16, N16_sub_mu16]
  have hN : (1 + p + p ^ 2 + p ^ 3 : ℚ) ≠ 0 := by positivity
  constructor
  · intro h0 he
    apply h0
    have : (1 + p + p ^ 2 + p ^ 3 : ℚ) * (tau p : ℚ) = 0 := by linear_combination -he
    exact_mod_cast (mul_eq_zero.1 this).resolve_left hN
  · intro hne h0
    apply hne
    rw [h0]
    push_cast
    ring

end Window

/-! ## 38. The count's 691 is Ramanujan's 691 -/

section Count

/-- **`CountCL` gives Ramanujan's congruence** at every odd `p ≢ −1 (mod 691)`: its value
`405 (1 + p + p² + p³)(1 + p¹¹ − τ(p))/691` is a count of lattices, and `691` divides neither `405`, `1 + p` nor `1 + p²`. -/
theorem ramanujan_of_countCL {nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ} (hC : CountCL nbrOdd) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (h : (p : ZMod 691) ≠ -1) : (691 : ℤ) ∣ 1 + (p : ℤ) ^ 11 - tau p := by
  have := Fact.mk prime_691
  have hc := hC p hp hp2
  have hq : (((691 * ((rank16 nbrOdd).nbr p 0 1 : ℤ)) : ℤ) : ℚ) =
      ((405 * ((1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℤ) ^ 11 - tau p)) : ℤ) : ℚ) := by
    push_cast
    rw [hc]
    ring
  have hz : 691 * ((rank16 nbrOdd).nbr p 0 1 : ℤ) = 405 * ((1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℤ) ^ 11 - tau p)) :=
    by exact_mod_cast hq
  have hm := congrArg (Int.cast : ℤ → ZMod 691) hz
  push_cast at hm
  rw [zmod691_self, zero_mul] at hm
  have hfac : (1 + (p : ZMod 691) + (p : ZMod 691) ^ 2 + (p : ZMod 691) ^ 3) =
      (1 + (p : ZMod 691)) * (1 + (p : ZMod 691) ^ 2) := by ring
  rw [hfac] at hm
  have h405 : (405 : ZMod 691) ≠ 0 := by exact_mod_cast zmod691_ne_zero (n := 405) (by norm_num)
  have h1 : 1 + (p : ZMod 691) ≠ 0 := fun h1 => h (eq_neg_of_add_eq_zero_right h1)
  have h2 : 1 + (p : ZMod 691) ^ 2 ≠ 0 := fun h2 =>
    zmod691_sq_ne_neg_one (p : ZMod 691) (eq_neg_of_add_eq_zero_right h2)
  have hX : ((1 + (p : ℤ) ^ 11 - tau p : ℤ) : ZMod 691) = 0 := by
    push_cast
    rcases mul_eq_zero.1 hm.symm with h0 | h0
    · exact absurd h0 h405
    rcases mul_eq_zero.1 h0 with h0 | h0
    · rcases mul_eq_zero.1 h0 with h0 | h0
      · exact absurd h0 h1
      · exact absurd h0 h2
    · exact h0
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 691).1 hX
  exact_mod_cast this

/-- **The `D16⁺`-neighbours of `E8 ⊕ E8` at `p` number `405 N m(p)`**, `N = 1 + p + p² + p³` and
`m(p) = (1 + p¹¹ − τ(p))/691` Ramanujan's quotient, under `CountCL`. -/
theorem nbr_eq_ramanujan {nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ} (hC : CountCL nbrOdd) {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) :
    ((rank16 nbrOdd).nbr p 0 1 : ℤ) = 405 * (1 + p + p ^ 2 + p ^ 3) * ((1 + (p : ℤ) ^ 11 - tau p) / 691) := by
  obtain ⟨m, hm⟩ := RH.EtaExpansion.hram p hp
  rw [hm, Int.mul_ediv_cancel_left _ (by norm_num : (691 : ℤ) ≠ 0)]
  have hc := hC p hp hp2
  have hmq : (1 + (p : ℚ) ^ 11 - tau p) = 691 * m := by exact_mod_cast hm
  rw [hmq] at hc
  have : ((rank16 nbrOdd).nbr p 0 1 : ℚ) = ((405 * (1 + p + p ^ 2 + p ^ 3) * m : ℤ) : ℚ) := by
    rw [hc]
    push_cast
    ring
  exact_mod_cast this

/-- Under `CountCL`, `405 (1 + p + p² + p³)` divides the number of `D16⁺`-neighbours of `E8 ⊕ E8` at every odd prime. -/
theorem dvd_nbr {nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ} (hC : CountCL nbrOdd) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    405 * (1 + p + p ^ 2 + p ^ 3) ∣ (rank16 nbrOdd).nbr p 0 1 := by
  have h := nbr_eq_ramanujan hC hp hp2
  have : ((405 * (1 + p + p ^ 2 + p ^ 3) : ℕ) : ℤ) ∣ ((rank16 nbrOdd).nbr p 0 1 : ℤ) := by
    rw [h]
    push_cast
    exact dvd_mul_right _ _
  exact_mod_cast this

/-- **Deligne at an odd `p` is the count in the window**: under `WardBalanced16` and `CountCL`,
`|τ(p)| ≤ 2p^{11/2}` exactly when `N(√(p¹¹) − 1)² ≤ 691 t(p) ≤ N(√(p¹¹) + 1)²`, `t(p)` the number of `D16⁺`-neighbours
of `E8 ⊕ E8` over 405. -/
theorem deligne_at_iff_count_window {nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ} (hW : WardBalanced16 nbrOdd)
    (hC : CountCL nbrOdd) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    |(tau p : ℝ)| ≤ 2 * (p : ℝ) ^ ((11 : ℝ) / 2) ↔
      (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 ≤ 691 * (cuspT nbrOdd p : ℝ) ∧
        691 * (cuspT nbrOdd p : ℝ) ≤ (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) + 1) ^ 2 := by
  have hg := (RH.D16Rung.countCL_iff_gap nbrOdd hW).1 hC p hp hp2
  have hgr : (691 * (cuspT nbrOdd p : ℝ)) = ((gap16 p : ℚ) : ℝ) := by
    rw [← hg]
    push_cast
    ring
  rw [hgr]
  exact deligne_at_iff_window p

/-- **Lehmer at an odd `p` is the count off the centre**: under `WardBalanced16` and `CountCL`, `τ(p) ≠ 0` exactly when
`691 t(p) ≠ N(1 + p¹¹)`. -/
theorem lehmer_at_iff_count {nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ} (hW : WardBalanced16 nbrOdd)
    (hC : CountCL nbrOdd) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    tau p ≠ 0 ↔ 691 * (cuspT nbrOdd p : ℚ) ≠ (1 + p + p ^ 2 + p ^ 3) * (1 + (p : ℚ) ^ 11) := by
  rw [(RH.D16Rung.countCL_iff_gap nbrOdd hW).1 hC p hp hp2]
  exact lehmer_at_iff_centre p

end Count

end RH.SpectralShtuka
