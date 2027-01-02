import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Dec14.AlphaDigits.AlphaDigits
import Vendor.Whole.Dec31.ThesisCh4.Cascade

/-!
# Thesis chapter 6 (September text), §6.4.2 and §6.4.6: why the digits are what they are

**α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹; the table was chosen with the value of 2018 in view, so its agreement with that value is no test. Items 89, 92, 93, 129 and 133 of `dag/plans/2026-12-31_thesis_ch6_lean_todo.md`.
Everything is stated on the tree's digit system `RH.AlphaDigits` (`cornerA`, `corner`, `digits`, `rhs`, `gval`, `mod3`)
and proved from `RH.AlphaDigits.cornerA_eq`, `cornerA_mulVec`, `digits_solve`; nothing is recomputed by Sage.

* **The corner kernel (§6.4.2, receipt 174).** The six corner rows `g(±1)`, `Re g(i)`, `Im g(i)` and the two mod-3 sums
  see the digit polynomial only modulo `Q(z) = (z⁴ − 1)(z² + z + 1) = Φ₁Φ₂Φ₃Φ₄`: the integer vectors with the thesis's six
  corner values are exactly `c + zQ(z)(a + bz)`, `a, b ∈ ℤ` (`corner_kernel`). Along that family the two derivative rows
  move by `g′(1) ↦ g′(1) + 12(a + b)`, `g′(−1) ↦ g′(−1) + 4(a − b)` (`kernel_moments`), so the derivative moments
  `243, −625` are what close it.
* **The depth closure (§6.4.2, receipts 175–176).** On the kernel `Δc₅ = a`, `Δc₈ = b`; so the six corner values with
  `c₅ = −97` and `c₈ = −26` fix the whole vector, and both derivative moments `243, −625` follow, without being supplied
  (`depth_closure`). The value `c₈ = −26 = 2n_e − 240` with `n_e = 2 tr B₂(197)² + tr B₂(197) = 107`, read off the tree's
  certificate at 197 (`c8_is_depth`).
* **The 4 × 3 table (§6.4.6, receipt 101).** Since `ℤ/12 = ℤ/4 × ℤ/3`, the slot `k` is the cell `(k mod 4, k mod 3)`; the
  eight slots miss the cells `(0,0), (1,0), (2,1), (3,2)` (`table_cells`). The time-corner rows are the `ℤ/4` Fourier
  transform of the row sums, the space-corner rows are the column sums (`rows_are_margins`, for every digit vector), and for
  the thesis digits `R = (−34, −96, 111, 51)`, `C = (129, 28, −125)` (`margins`).
* **The η direction (§6.4.6).** `⟨c, v_η⟩ = c₁ − c₅ − c₇ = 63` with `v_η = (12/n)` (the Kronecker character of
  `ℚ(√3)`: `+1` at `1, 11`, `−1` at `5, 7`), and it is a fixed combination `u·(A c)` of all eight rows (`eta_functional`).

**Physics logic (the chapter's; speculative reading, beyond the derivation).** The eight rows are two corners of the modular curve: the time corner (`i`, the photon
and the gauge scalar, as row sums) and the space corner (`ρ`, colour, as column sums), with the two moments on what the
corners share. What the rows do not fix is the right side: "seven margins and two moments" stay underived (§6.10).
-/

set_option autoImplicit false

namespace RH.ThesisCh6.Digits

open Matrix RH.AlphaDigits

/-- The kernel direction `zQ(z)(a + bz)`, `Q = (z⁴ − 1)(z² + z + 1)`, as coefficients of `z, …, z⁸`. -/
def kerVec (a b : ℤ) : Fin 8 → ℤ := ![-a, -a - b, -a - b, -b, a, a + b, a + b, b]

/-- `A` applied to the kernel direction: zero on the six corner rows, `12(a + b)` and `4(a − b)` on the moments. -/
theorem cornerA_kerVec (a b : ℤ) : cornerA *ᵥ kerVec a b = ![0, 0, 12 * (a + b), 4 * (a - b), 0, 0, 0, 0] := by
  rw [cornerA_eq]
  ext i
  fin_cases i <;> simp [kerVec, mulVec, dotProduct, Fin.sum_univ_eight] <;> ring

/-- The six corner rows of `A c` (all but the two derivative rows `2, 3`). -/
def six (v : Fin 8 → ℤ) : Fin 6 → ℤ := ![v 0, v 1, v 4, v 5, v 6, v 7]

/-- **The corner kernel.** An integer vector has the thesis's six corner values iff it is `c + zQ(z)(a + bz)`. -/
theorem corner_kernel (x : Fin 8 → ℤ) :
    six (cornerA *ᵥ x) = six rhs ↔ ∃ a b : ℤ, x = digits + kerVec a b := by
  constructor
  · intro h
    rw [rhs_eq, cornerA_eq] at *
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    have h3 := congrFun h 3; have h4 := congrFun h 4; have h5 := congrFun h 5
    simp [six, mulVec, dotProduct, Fin.sum_univ_eight] at h0 h1 h2 h3 h4 h5
    refine ⟨x 4 + 97, x 7 + 26, ?_⟩
    ext i
    fin_cases i <;> simp [kerVec, digits] <;> omega
  · rintro ⟨a, b, rfl⟩
    rw [mulVec_add, digits_solve, cornerA_kerVec]
    ext i
    fin_cases i <;> simp [six]

/-- **Along the kernel the moments move by `12(a + b)` and `4(a − b)`.** -/
theorem kernel_moments (a b : ℤ) :
    (cornerA *ᵥ (digits + kerVec a b)) 2 = 243 + 12 * (a + b) ∧
      (cornerA *ᵥ (digits + kerVec a b)) 3 = -625 + 4 * (a - b) := by
  rw [mulVec_add, digits_solve, cornerA_kerVec, rhs_eq]
  constructor <;> simp <;> ring

/-- **The depth closure.** The six corner values with `c₅ = −97` and `c₈ = −26` determine the digits, and the derivative
moments `g′(1) = 243`, `g′(−1) = −625` then follow: they are not supplied. -/
theorem depth_closure (x : Fin 8 → ℤ) (h6 : six (cornerA *ᵥ x) = six rhs) (h5 : x 4 = -97) (h8 : x 7 = -26) :
    x = digits ∧ (cornerA *ᵥ x) 2 = 243 ∧ (cornerA *ᵥ x) 3 = -625 := by
  obtain ⟨a, b, rfl⟩ := (corner_kernel x).1 h6
  have ha : a = 0 := by simp [kerVec, digits] at h5; omega
  have hb : b = 0 := by simp [kerVec, digits] at h8; omega
  subst ha; subst hb
  have hz : kerVec 0 0 = 0 := by ext i; fin_cases i <;> simp [kerVec]
  rw [hz, add_zero, digits_solve, rhs_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- **`c₈ = 2n_e − 240`** with `n_e = 2 tr B₂(197)² + tr B₂(197) = 107`, on the tree's certificate `c197`. -/
theorem c8_is_depth :
    2 * ((RH.ThesisCh4.Cascade.Bm RH.FillM8.c197) ^ 2).trace + (RH.ThesisCh4.Cascade.Bm RH.FillM8.c197).trace = 107 ∧
      digits 7 = 2 * 107 - 240 := by
  constructor
  · decide +kernel
  · decide

/-! ## The 4 × 3 table -/

/-- The slot `k = 1, …, 8` sits in the cell `(k mod 4, k mod 3)`; the map is injective and misses exactly
`(0,0), (1,0), (2,1), (3,2)` (the slots `0, 9, 10, 11` of `ℤ/12`). -/
theorem table_cells :
    (List.range 8).map (fun k => ((k + 1) % 4, (k + 1) % 3)) =
      [(1, 1), (2, 2), (3, 0), (0, 1), (1, 2), (2, 0), (3, 1), (0, 2)] ∧
    ((List.range 12).filter fun k => k = 0 ∨ 9 ≤ k).map (fun k => (k % 4, k % 3)) = [(0, 0), (1, 0), (2, 1), (3, 2)] := by
  decide

/-- Row sum `R_a` of the table: the digits in slots `k ≡ a (mod 4)`. -/
def R (c : Fin 8 → ℤ) (a : ℕ) : ℤ := ∑ k : Fin 8, if (k.val + 1) % 4 = a then c k else 0

/-- **The rows of `A` are the margins of the table.** For every digit vector: `g(1) = ΣR`, `g(−1) = R₀ − R₁ + R₂ − R₃`,
`Re g(i) = R₀ − R₂`, `Im g(i) = R₁ − R₃` (the `ℤ/4` Fourier transform of the row sums), and the mod-3 rows are the column
sums. -/
theorem rows_are_margins (c : Fin 8 → ℤ) :
    (cornerA *ᵥ c) 0 = R c 0 + R c 1 + R c 2 + R c 3 ∧
      (cornerA *ᵥ c) 1 = R c 0 - R c 1 + R c 2 - R c 3 ∧
      (cornerA *ᵥ c) 4 = R c 0 - R c 2 ∧ (cornerA *ᵥ c) 5 = R c 1 - R c 3 ∧
      (cornerA *ᵥ c) 6 = mod3 c 1 ∧ (cornerA *ᵥ c) 7 = mod3 c 2 := by
  rw [cornerA_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [R, mod3, mulVec, dotProduct, Fin.sum_univ_eight] <;> ring

/-- **The thesis margins**: `R = (−34, −96, 111, 51)`, `C = (129, 28, −125)`; `R₀ = −σ₃`. -/
theorem margins :
    (R digits 0, R digits 1, R digits 2, R digits 3) = (-34, -96, 111, 51) ∧
      (mod3 digits 0, mod3 digits 1, mod3 digits 2) = ((129 : ℤ), (28 : ℤ), (-125 : ℤ)) ∧ R digits 0 = -sigma 3 := by
  refine ⟨by decide, by decide, ?_⟩
  rw [sigma_three]; decide

/-- **The η direction**: `c₁ − c₅ − c₇ = 63`, and the functional `c ↦ c₁ − c₅ − c₇` is
`u·(A c)` with `u = (1/8, −7/8, −1/6, −1/4, −1/4, −1/4, 2/3, 1/3)`, so `63 = u·rhs`: all eight rows fix it. -/
theorem eta_functional :
    digits 0 - digits 4 - digits 6 = 63 ∧
      (∀ c : Fin 8 → ℚ, (1/8 : ℚ) * (cornerA.map (Int.cast : ℤ → ℚ) *ᵥ c) 0 - 7/8 * (cornerA.map (Int.cast) *ᵥ c) 1
        - 1/6 * (cornerA.map (Int.cast) *ᵥ c) 2 - 1/4 * (cornerA.map (Int.cast) *ᵥ c) 3
        - 1/4 * (cornerA.map (Int.cast) *ᵥ c) 4 - 1/4 * (cornerA.map (Int.cast) *ᵥ c) 5
        + 2/3 * (cornerA.map (Int.cast) *ᵥ c) 6 + 1/3 * (cornerA.map (Int.cast) *ᵥ c) 7 = c 0 - c 4 - c 6) ∧
      (1/8 : ℚ) * 32 - 7/8 * 122 - 1/6 * 243 - 1/4 * (-625) - 1/4 * (-145) - 1/4 * (-147) + 2/3 * 28 + 1/3 * (-125)
        = 63 := by
  refine ⟨by decide, fun c => ?_, by norm_num⟩
  rw [cornerA_eq]
  simp [mulVec, dotProduct, Fin.sum_univ_eight]
  ring

end RH.ThesisCh6.Digits
