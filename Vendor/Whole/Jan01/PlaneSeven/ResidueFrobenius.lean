import Vendor.Whole.Jan01.PlaneSeven.FrobeniusTwo

/-!
# The reduction of `π` at 167 is the shtuka's Frobenius

Tom, 2027-01-01: "prove the reduction of π at 167 is the shtuka's Frobenius".

The lattice `O` of cell 12 is the endomorphism ring of the `−7` curve in characteristic 167 (`cell_twelve_is_cm7`), and the curve's Frobenius at 167 is `±π`,
`π = (−1, 0, 1, 2)`, `π² = −167` (`frobenius_is_pi`). The shtuka's Frobenius ideal, the kernel ideal of the Frobenius in the Čerednik–Drinfeld matching, is `πO = Oπ`
(`shtuka_ideal`, `frobenius_ideal`). Its residue ring `O/πO` is the field `𝔽_{167²} = 𝔽₁₆₇[r]/(r² − r + 2)`, and `π` acts on it, by conjugation, as the Frobenius `z ↦ z¹⁶⁷`.

**Used by name.** `RH.PlaneSeven.frobenius_is_pi`, `shtuka_ideal`, `frobenius_ideal`, `dvd_ab`, `qf_split`, `qf_nZ`, `frobenius_167`, `emb_mul`, `emb_injective`, `mem_O12`.

**Proved here.**
* `F167 = 𝔽₁₆₇[X]/(X² − X + 2)`, `rr` its root; `char167`: `167 = 0`; **`rr_pow_167`**: `r¹⁶⁷ = 1 − r`, by eleven squarings and products, each an exact
  combination of `r² − r + 2` and `167`.
* **`rho`**: the residue map `O → F167`, `x ↦ c + d r` with `d = 24B`, `c = 84(A − 24B)`, `A = −2x₀ − x₁ − x₃`, `B = 7x₁ − 2x₂ + x₃` (24 and 84 are `7⁻¹` and `2⁻¹`
  modulo 167). **`rho_mul`**, `rho_add`, `rho_one`: a map of rings; `rho_loop`: the loop `λ` goes to `r`.
* **`rho_eq_zero`**: `ρ x = 0` exactly when `x ∈ πO`: the kernel of the residue map is the shtuka's Frobenius ideal.
* **`pi_conj`**: `π x = x^σ π` with `x^σ = (x₀ + x₁, −x₁, −x₂ + x₃, x₃)`, and it is the only such element (`conj_unique`). **`residue_frobenius`**: `ρ(x^σ) = ρ(x)¹⁶⁷`.
* **`frobenius_acts_as_frobenius`**: for the curve's Frobenius `F` and every pair of endomorphisms with `F φ = φ' F` (`φ'` is `φ` with its coefficients raised to the power 167),
  under every map of rings `θ` onto `O`, `ρ(θ φ') = ρ(θ φ)¹⁶⁷`; and `ρ(θ φ) = 0` exactly when `θ φ` lies in the image of the kernel ideal of the Frobenius.
  **`reduction_is_shtuka_frobenius`** gathers them.

**What it means.** The Frobenius of the curve, as an element of the quaternion order, generates the shtuka's ideal at 167, and conjugation by it is the Frobenius of the residue
field `𝔽_{167²}`: the geometric Frobenius acts on its own residue field as the arithmetic one. On `ℤ[λ]` it is the complex conjugation `λ ↦ λ̄` (`frobenius_reverses_loop`), which
modulo the inert prime 167 is `z ↦ z¹⁶⁷`. This is the local picture at a prime of ramification of the quaternion algebra: the uniformiser `π`, `O/πO = 𝔽_{p²}`, and `π` acting as
the Frobenius of `𝔽_{p²}/𝔽_p`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open Polynomial QuaternionAlgebra RH.LevelTheta WeierstrassCurve
open scoped Quaternion

instance fact167 : Fact (Nat.Prime 167) := ⟨by norm_num⟩

/-! ## The residue field `𝔽_{167²}` -/

/-- `𝔽_{167²} = 𝔽₁₆₇[X]/(X² − X + 2)`. -/
abbrev F167 : Type := AdjoinRoot (X ^ 2 - X + 2 : (ZMod 167)[X])

/-- The root `r`, the image of the loop. -/
def rr : F167 := AdjoinRoot.root _

theorem rr_sq : rr ^ 2 - rr + 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - X + 2 : (ZMod 167)[X])
  simpa [rr] using h

theorem char167 : (167 : F167) = 0 := by
  have : ((167 : ℕ) : F167) = 0 := by
    rw [← map_natCast (algebraMap (ZMod 167) F167), ZMod.natCast_self, map_zero]
  exact_mod_cast this

theorem f167_degree : (X ^ 2 - X + 2 : (ZMod 167)[X]).degree = 2 := by compute_degree!

instance f167_nontrivial : Nontrivial F167 := AdjoinRoot.nontrivial _ (by rw [f167_degree]; decide)

instance f167_char : CharP F167 167 := charP_of_injective_algebraMap (algebraMap (ZMod 167) F167).injective 167

theorem rr_pow_1' : rr ^ 1 = 0 + 1 * rr := by ring

theorem rr_pow_2 : rr ^ 2 = 165 + 1 * rr := by
  rw [show rr ^ 2 = rr ^ 1 * rr ^ 1 from pow_add rr 1 1, rr_pow_1']
  linear_combination (1 : F167) * rr_sq + ((-1 : F167) + (0 : F167) * rr) * char167

theorem rr_pow_4 : rr ^ 4 = 2 + 164 * rr := by
  rw [show rr ^ 4 = rr ^ 2 * rr ^ 2 from pow_add rr 2 2, rr_pow_2]
  linear_combination (1 : F167) * rr_sq + ((163 : F167) + (1 : F167) * rr) * char167

theorem rr_pow_8 : rr ^ 8 = 153 + 164 * rr := by
  rw [show rr ^ 8 = rr ^ 4 * rr ^ 4 from pow_add rr 4 4, rr_pow_4]
  linear_combination (26896 : F167) * rr_sq + ((-323 : F167) + (164 : F167) * rr) * char167

theorem rr_pow_16 : rr ^ 16 = 11 + 93 * rr := by
  rw [show rr ^ 16 = rr ^ 8 * rr ^ 8 from pow_add rr 8 8, rr_pow_8]
  linear_combination (26896 : F167) * rr_sq + ((-182 : F167) + (461 : F167) * rr) * char167

theorem rr_pow_32 : rr ^ 32 = 24 + 7 * rr := by
  rw [show rr ^ 32 = rr ^ 16 * rr ^ 16 from pow_add rr 16 16, rr_pow_16]
  linear_combination (8649 : F167) * rr_sq + ((-103 : F167) + (64 : F167) * rr) * char167

theorem rr_pow_64 : rr ^ 64 = 144 + 51 * rr := by
  rw [show rr ^ 64 = rr ^ 32 * rr ^ 32 from pow_add rr 32 32, rr_pow_32]
  linear_combination (49 : F167) * rr_sq + ((2 : F167) + (2 : F167) * rr) * char167

theorem rr_pow_128 : rr ^ 128 = 3 + 88 * rr := by
  rw [show rr ^ 128 = rr ^ 64 * rr ^ 64 from pow_add rr 64 64, rr_pow_64]
  linear_combination (2601 : F167) * rr_sq + ((93 : F167) + (103 : F167) * rr) * char167

theorem rr_pow_160 : rr ^ 160 = 9 + 77 * rr := by
  rw [show rr ^ 160 = rr ^ 128 * rr ^ 32 from pow_add rr 128 32, rr_pow_128, rr_pow_32]
  linear_combination (616 : F167) * rr_sq + ((-7 : F167) + (16 : F167) * rr) * char167

theorem rr_pow_164 : rr ^ 164 = 146 + 63 * rr := by
  rw [show rr ^ 164 = rr ^ 160 * rr ^ 4 from pow_add rr 160 4, rr_pow_160, rr_pow_4]
  linear_combination (12628 : F167) * rr_sq + ((-152 : F167) + (85 : F167) * rr) * char167

theorem rr_pow_166 : rr ^ 166 = 83 + 83 * rr := by
  rw [show rr ^ 166 = rr ^ 164 * rr ^ 2 from pow_add rr 164 2, rr_pow_164, rr_pow_2]
  linear_combination (63 : F167) * rr_sq + ((143 : F167) + (63 : F167) * rr) * char167

theorem rr_pow_167 : rr ^ 167 = 1 + 166 * rr := by
  rw [show rr ^ 167 = rr ^ 166 * rr ^ 1 from pow_add rr 166 1, rr_pow_166, rr_pow_1']
  linear_combination (83 : F167) * rr_sq + ((-1 : F167) + (0 : F167) * rr) * char167

theorem intCast_pow167 (n : ℤ) : (n : F167) ^ 167 = n := by
  rw [← map_intCast (algebraMap (ZMod 167) F167), ← map_pow, ZMod.pow_card]

/-- The Frobenius of `F167` on `c + d r`. -/
theorem frob_F (c d : ℤ) : ((c : F167) + (d : F167) * rr) ^ 167 = (c : F167) + (d : F167) * rr ^ 167 := by
  rw [add_pow_char, mul_pow, intCast_pow167, intCast_pow167]

/-- `c + d r = 0` only if `167 ∣ c` and `167 ∣ d`. -/
theorem F167_eq_zero {c d : ℤ} (h : (c : F167) + (d : F167) * rr = 0) : (167 : ℤ) ∣ c ∧ (167 : ℤ) ∣ d := by
  have e : (c : F167) + (d : F167) * rr = AdjoinRoot.mk _ (C (c : ZMod 167) + C (d : ZMod 167) * X) := by
    simp [rr, AdjoinRoot.mk_X, map_intCast]
  rw [e, AdjoinRoot.mk_eq_zero] at h
  have hdeg : (C (c : ZMod 167) + C (d : ZMod 167) * X).degree < (X ^ 2 - X + 2 : (ZMod 167)[X]).degree := by
    rw [f167_degree]
    exact lt_of_le_of_lt (by compute_degree) (by decide)
  have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt h hdeg
  have h1 : (C (c : ZMod 167) + C (d : ZMod 167) * X).coeff 0 = (0 : (ZMod 167)[X]).coeff 0 := by rw [h0]
  have h2 : (C (c : ZMod 167) + C (d : ZMod 167) * X).coeff 1 = (0 : (ZMod 167)[X]).coeff 1 := by rw [h0]
  rw [coeff_add, coeff_C_zero, coeff_C_mul, coeff_X_zero, mul_zero, add_zero, coeff_zero] at h1
  rw [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C, if_neg one_ne_zero, zero_add, coeff_zero] at h2
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ 167).1 h1, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 167).1 h2⟩

/-! ## The residue map of the lattice of cell 12 -/

/-- `A = −2x₀ − x₁ − x₃`. -/
def cA (x : Fin 4 → ℤ) : ℤ := -2 * x 0 - x 1 - x 3

/-- `B = 7x₁ − 2x₂ + x₃`. -/
def cB (x : Fin 4 → ℤ) : ℤ := 7 * x 1 - 2 * x 2 + x 3

/-- **The residue map** `O → 𝔽_{167²}`. -/
def rho (x : Fin 4 → ℤ) : F167 := ((84 * (cA x - 24 * cB x) : ℤ) : F167) + ((24 * cB x : ℤ) : F167) * rr

theorem rho_one : rho ![-1, 0, 0, 0] = 1 := by
  simp only [rho, cA, cB]
  simp
  linear_combination char167

theorem rho_loop : rho lamv = rr := by
  simp only [rho, cA, cB, lamv]
  simp
  linear_combination (rr - 84) * char167

theorem rho_add (x y : Fin 4 → ℤ) : rho (x + y) = rho x + rho y := by
  simp only [rho, cA, cB, Pi.add_apply]
  push_cast
  ring

/-- **The residue map is multiplicative.** -/
theorem rho_mul (x y : Fin 4 → ℤ) : rho (prod12 x y) = rho x * rho y := by
  simp [rho, cA, cB, prod12]
  linear_combination (-((24 * (7 * (x 1 : F167) - 2 * (x 2 : F167) + (x 3 : F167))) * (24 * (7 * (y 1 : F167) - 2 * (y 2 : F167) + (y 3 : F167))))) * rr_sq +
    ((-168*(x 0 : F167)*(y 0 : F167) - 14196*(x 0 : F167)*(y 1 : F167) + 4032*(x 0 : F167)*(y 2 : F167) - 2100*(x 0 : F167)*(y 3 : F167) - 14196*(x 1 : F167)*(y 0 : F167) - 1206324*(x 1 : F167)*(y 1 : F167) + 342636*(x 1 : F167)*(y 2 : F167) - 178416*(x 1 : F167)*(y 3 : F167) + 4032*(x 2 : F167)*(y 0 : F167) + 342636*(x 2 : F167)*(y 1 : F167) - 97344*(x 2 : F167)*(y 2 : F167) + 52704*(x 2 : F167)*(y 3 : F167) - 2100*(x 3 : F167)*(y 0 : F167) - 178416*(x 3 : F167)*(y 1 : F167) + 48672*(x 3 : F167)*(y 2 : F167) - 26436*(x 3 : F167)*(y 3 : F167)) + (168*(x 0 : F167)*(y 1 : F167) - 48*(x 0 : F167)*(y 2 : F167) + 24*(x 0 : F167)*(y 3 : F167) + 168*(x 1 : F167)*(y 0 : F167) + 28392*(x 1 : F167)*(y 1 : F167) - 8088*(x 1 : F167)*(y 2 : F167) + 4128*(x 1 : F167)*(y 3 : F167) - 48*(x 2 : F167)*(y 0 : F167) - 8088*(x 2 : F167)*(y 1 : F167) + 2304*(x 2 : F167)*(y 2 : F167) - 1200*(x 2 : F167)*(y 3 : F167) + 24*(x 3 : F167)*(y 0 : F167) + 4128*(x 3 : F167)*(y 1 : F167) - 1152*(x 3 : F167)*(y 2 : F167) + 600*(x 3 : F167)*(y 3 : F167)) * rr) * char167

/-- **The kernel of the residue map is `πO`, the shtuka's Frobenius ideal.** -/
theorem rho_eq_zero (x : Fin 4 → ℤ) : rho x = 0 ↔ ∃ y, emb x = emb piv * emb y := by
  rw [← (frobenius_ideal x).1]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := F167_eq_zero h
    have hB : (167 : ℤ) ∣ cB x := by omega
    have hA : (167 : ℤ) ∣ cA x := by omega
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    have hs := qf_split x
    rw [qf_nZ] at hs
    simp only [cA, cB] at ha hb
    have h28 : (167 : ℤ) ∣ 28 * nZ x :=
      ⟨7 * 167 * a ^ 2 + 167 * b ^ 2 + 7 * x 3 ^ 2 + (x 3 - 2 * x 2) ^ 2, by rw [ha, hb] at hs; linear_combination hs⟩
    rcases (Int.prime_iff_natAbs_prime.2 (by norm_num : Nat.Prime (167 : ℤ).natAbs)).dvd_or_dvd h28 with h | h
    · exact absurd h (by norm_num)
    · exact h
  · intro h
    obtain ⟨hA, hB⟩ := dvd_ab h
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    simp only [rho, cA, cB]
    rw [ha, hb]
    push_cast
    linear_combination (84 * a - 84 * 24 * b + 24 * b * rr) * char167

/-! ## Conjugation by `π` -/

/-- `x^σ = π x π⁻¹`. -/
def conjv (x : Fin 4 → ℤ) : Fin 4 → ℤ := ![x 0 + x 1, -x 1, -x 2 + x 3, x 3]

theorem pi_conj (x : Fin 4 → ℤ) : emb piv * emb x = emb (conjv x) * emb piv := by
  ext <;> simp [emb, piv, conjv] <;> ring

theorem pp (z : Fin 4 → ℤ) : prod12 (prod12 z piv) piv = fun i => -167 * z i := by
  funext i
  fin_cases i <;> simp [prod12, piv] <;> ring

/-- `π x = y π` only for `y = x^σ`. -/
theorem conj_unique {x y : Fin 4 → ℤ} (h : emb piv * emb x = emb y * emb piv) : y = conjv x := by
  rw [pi_conj, emb_mul, emb_mul] at h
  have h' : prod12 (prod12 (conjv x) piv) piv = prod12 (prod12 y piv) piv := by rw [emb_injective h]
  rw [pp, pp] at h'
  funext i
  have := congrFun h' i
  omega

/-- **Conjugation by `π` is the Frobenius of the residue field**: `ρ(π x π⁻¹) = ρ(x)¹⁶⁷`. -/
theorem residue_frobenius (x : Fin 4 → ℤ) : rho (conjv x) = rho x ^ 167 := by
  simp only [rho]
  rw [frob_F, rr_pow_167]
  simp [cA, cB, conjv]
  linear_combination ((168 * (x 1 : F167) - 48 * (x 2 : F167) + 24 * (x 3 : F167)) -
    24 * (7 * (x 1 : F167) - 2 * (x 2 : F167) + (x 3 : F167)) * rr) * char167

/-- The loop and its reverse: `λ^σ = λ̄`, and `ρ(λ̄) = r¹⁶⁷ = 1 − r`. -/
theorem loop_frobenius : conjv lamv = lamBar ∧ rho lamBar = rr ^ 167 ∧ rr ^ 167 = 1 - rr := by
  refine ⟨by decide, ?_, by rw [rr_pow_167]; linear_combination rr * char167⟩
  rw [← rho_loop, ← residue_frobenius, show conjv lamv = lamBar by decide]

/-! ## The curve's Frobenius -/

section curve

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ 167]

/-- **The curve's Frobenius acts on the residue field of the shtuka's ideal as the Frobenius**: if `F φ = φ' F`, then `ρ(θ φ') = ρ(θ φ)¹⁶⁷`. -/
theorem frobenius_acts_as_frobenius (θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm7 κ)) →+* ℍ[ℚ, -7, -167])
    (hθ : Function.Injective θ) (hr : Set.range θ = (O12 : Set ℍ[ℚ, -7, -167]))
    (φ φ' : ↥(rationalEndSubring κ (RH.OggShtuka.cm7 κ))) (hφ : ⟨frob7, frob7_mem⟩ * φ = φ' * ⟨frob7, frob7_mem⟩)
    {x y : Fin 4 → ℤ} (hx : θ φ = emb x) (hy : θ φ' = emb y) : rho y = rho x ^ 167 := by
  have h := congrArg θ hφ
  rw [map_mul, map_mul, hx, hy] at h
  have hpi : emb piv * emb x = emb y * emb piv := by
    rcases frobenius_is_pi θ hθ hr with e | e
    · rwa [e] at h
    · rw [e, neg_mul, mul_neg, neg_inj] at h
      exact h
  rw [conj_unique hpi, residue_frobenius]

/-- **The kernel of `ρ ∘ θ` is the shtuka's Frobenius ideal.** -/
theorem rho_kernel_is_shtuka (θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm7 κ)) →+* ℍ[ℚ, -7, -167])
    (hθ : Function.Injective θ) (hr : Set.range θ = (O12 : Set ℍ[ℚ, -7, -167])) (x : Fin 4 → ℤ) :
    rho x = 0 ↔ emb x ∈ θ '' WeierstrassCurve.kernelIdealSet κ (RH.OggShtuka.cm7 κ) ((RH.OggShtuka.cm7 κ).map (frobenius κ 167))
        (WeierstrassCurve.ratPointHom (frobenius κ 167) (W₀ := RH.OggShtuka.cm7 κ)) := by
  rw [shtuka_ideal θ hθ hr, rho_eq_zero]
  rfl

end curve

/-- **The reduction of `π` at 167 is the shtuka's Frobenius.** The residue map `ρ : O → 𝔽_{167²}` is a map of rings sending the loop to `r`; its kernel is `πO`, the
shtuka's Frobenius ideal; conjugation by `π` is `z ↦ z¹⁶⁷` on it, with `r¹⁶⁷ = 1 − r`; and the curve's Frobenius, which is `±π`, acts so under every map of rings onto `O`. -/
theorem reduction_is_shtuka_frobenius :
    (rho ![-1, 0, 0, 0] = 1 ∧ rho lamv = rr ∧ (∀ x y, rho (x + y) = rho x + rho y) ∧ (∀ x y, rho (prod12 x y) = rho x * rho y)) ∧
    (∀ x, rho x = 0 ↔ ∃ y, emb x = emb piv * emb y) ∧
    (∀ x, emb piv * emb x = emb (conjv x) * emb piv ∧ rho (conjv x) = rho x ^ 167) ∧
    rr ^ 167 = 1 - rr ∧
    (∀ (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ] [CharP κ 167]
      (θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm7 κ)) →+* ℍ[ℚ, -7, -167]), Function.Injective θ →
      Set.range θ = (O12 : Set ℍ[ℚ, -7, -167]) →
      ∀ (φ φ' : ↥(rationalEndSubring κ (RH.OggShtuka.cm7 κ))), ⟨frob7, frob7_mem⟩ * φ = φ' * ⟨frob7, frob7_mem⟩ →
        ∀ {x y : Fin 4 → ℤ}, θ φ = emb x → θ φ' = emb y → rho y = rho x ^ 167) :=
  ⟨⟨rho_one, rho_loop, rho_add, rho_mul⟩, rho_eq_zero, fun x => ⟨pi_conj x, residue_frobenius x⟩, loop_frobenius.2.2,
    fun _ _ _ _ _ θ hθ hr φ φ' hφ _ _ hx hy => frobenius_acts_as_frobenius θ hθ hr φ φ' hφ hx hy⟩

end RH.PlaneSeven
