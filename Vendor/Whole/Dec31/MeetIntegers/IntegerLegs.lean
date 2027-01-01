import Vendor.Whole.Dec31.MeetIntegers.Degrees
import Vendor.Whole.Dec20.BsdRank.QuotientShtuka
import Vendor.Whole.Dec24.SpectralShtuka.SpectralShtuka

/-!
# The four closing steps are changes of Arakelov degree

Tom, 2026-12-31: "did you read where this wires into my work", then "Join them here".

The storyboard's "four proofs turn at the same place" (zeros, abc/Frey, Beal, the rank): each of them closes on the
`degChange` of a lattice modification (`RH.AbsoluteShtuka.LegModification`). The modifications there are of `ℤ` and `ℤ²`:
`freyMod` (abc, `frey_szpiro_legs`), `flagMod` (Beal, `flagMod_degChange`), `quotMod` (the rank, `quotMod_degChange_eq_sum`).
`RH.MeetIntegers.ArakelovDegrees.arDeg_modification` says `degChange` is the change of Arakelov degree for lattices of `ℝⁿ`.
Here the two are joined: `ℤⁿ` is sent into `ℝⁿ` (`castZn`, BsdRank's `castZ` and `realLatZ` for every `n`), and

* **`degChange_eq_arDeg`**: every modification `E` of `ℤⁿ` whose `L` has finite index has
  `arDeg (L' ⊗ ℝ) − arDeg (L ⊗ ℝ) = degChange E`.

So the closing step of each proof is a statement about Arakelov degree:

* **`flag_arakelov`** (Beal): the flag lattice at `p`, depth `k`, has Arakelov degree `k log p` below `ℤ²`.
* **`quot_arakelov`** (the rank): the common quotient mod `N` has Arakelov degree `log N` below `ℤ²`, the sum of
  `v_p(N) log p` over the primes of `N`.
* **`frey_arakelov`** (abc, in `ℤ¹` through `oneZ`): `ℤ` lies `log (16 (ABC)²)` above the Frey lattice `16 (ABC)² ℤ` in Arakelov degree, and that is at most
  `(6 + ε)` times the degree of the legs plus a constant: Szpiro's inequality, read as Arakelov degree.

**Triviality check.** The content is in `arDeg_modification` (Mathlib's covolume of a sublattice, through `L ∩ L'`) and in
`mapLeg` keeping the indices (BsdRank, CdShtuka). The bounds themselves are the tree's `frey_szpiro_legs`, `flagMod_degChange` and
`quotMod_degChange_eq_sum`, used by name.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers.IntegerLegs

open RH.MeetIntegers RH.MeetIntegers.ArakelovTime RH.MeetIntegers.ArakelovDegrees RH.CdBalance RH.AbsoluteShtuka

variable {n : ℕ}

/-- `ℤⁿ → ℝⁿ`. -/
def castZn (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℝ) := AddMonoidHom.compLeft (Int.castAddHom ℝ) (Fin n)

theorem castZn_apply (x : Fin n → ℤ) (i : Fin n) : castZn n x i = (x i : ℝ) := rfl

theorem castZn_injective : Function.Injective (castZn n) := fun x y h => funext fun i => by
  have := congrFun h i
  rw [castZn_apply, castZn_apply] at this
  exact_mod_cast this

/-- The real lattice `H ⊗ ℝ ⊂ ℝⁿ` of a subgroup `H` of `ℤⁿ`. -/
def realLat (H : AddSubgroup (Fin n → ℤ)) : Submodule ℤ (Fin n → ℝ) := AddSubgroup.toIntSubmodule (H.map (castZn n))

theorem disc_realLat (H : AddSubgroup (Fin n → ℤ)) : DiscreteTopology (realLat H) := by
  refine discreteTopology_of_int n 1 one_pos _ fun x hx => ?_
  rw [realLat, ← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe, AddSubgroup.mem_map] at hx
  obtain ⟨u, -, rfl⟩ := hx
  exact ⟨u, fun i => by simp [castZn_apply]⟩

theorem span_realLat {H : AddSubgroup (Fin n → ℤ)} (h : H.index ≠ 0) :
    Submodule.span ℝ ((realLat H : Submodule ℤ (Fin n → ℝ)) : Set (Fin n → ℝ)) = ⊤ := by
  refine span_top_of_smul_single n _ (H.index : ℝ) (by exact_mod_cast h) fun i => ?_
  rw [realLat, ← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe, AddSubgroup.mem_map]
  refine ⟨H.index • Pi.single i 1, H.nsmul_index_mem _, ?_⟩
  funext j
  rw [castZn_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij]

theorem zlat_realLat {H : AddSubgroup (Fin n → ℤ)} (h : H.index ≠ 0) :
    @IsZLattice ℝ _ _ _ _ (realLat H) (disc_realLat _) :=
  @IsZLattice.mk ℝ _ _ _ _ _ (disc_realLat _) (span_realLat h)

/-- If `L` has finite index in `ℤⁿ`, so does `L'`: `L ∩ L'` has finite index in `L`. -/
theorem index_L'_ne_zero (E : LegModification (Fin n → ℤ)) (hL : E.L.index ≠ 0) : E.L'.index ≠ 0 := by
  have h1 : (E.L ⊓ E.L').index ≠ 0 := by
    rw [← AddSubgroup.relIndex_mul_index (inf_le_left : E.L ⊓ E.L' ≤ E.L)]
    exact mul_ne_zero E.down_ne_zero hL
  exact fun h0 => h1 (Nat.eq_zero_of_zero_dvd (h0 ▸ AddSubgroup.index_dvd_of_le inf_le_right))

/-- **A modification of `ℤⁿ` as one of `ℝⁿ`**, with the form at `∞` unchanged. -/
def realInf (E : LegModification (Fin n → ℤ)) (hL : E.L.index ≠ 0) : InfModification (Fin n) where
  toLegModification := mapLeg E (castZn n) castZn_injective
  Lz := realLat E.L
  L'z := realLat E.L'
  discL := disc_realLat _
  zlatL := zlat_realLat hL
  discL' := disc_realLat _
  zlatL' := zlat_realLat (index_L'_ne_zero E hL)
  L_eq := (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  L'_eq := (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  scale := 1
  scale_pos := one_pos

/-- **The shtuka's change of degree is the change of Arakelov degree, on `ℤⁿ`.** -/
theorem degChange_eq_arDeg (E : LegModification (Fin n → ℤ)) (hL : E.L.index ≠ 0) :
    arDeg (realLat E.L') - arDeg (realLat E.L) = E.degChange := by
  have h := arDeg_modification (realInf E hL)
  change _ = Real.log ((mapLeg E (castZn n) castZn_injective).up : ℝ) -
    Real.log ((mapLeg E (castZn n) castZn_injective).down : ℝ) at h
  rw [mapLeg_up, mapLeg_down] at h
  exact h

/-- **Beal's closing step as Arakelov degree.** The flag lattice at `p`, depth `k`, lies `k log p` below `ℤ²`. -/
theorem flag_arakelov (F : OAI.NumberTheory.Beal.Spectral.Flag) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    arDeg (realLat (RH.SpectralShtuka.flagLattice F p k)) - arDeg (realLat (⊤ : AddSubgroup (Fin 2 → ℤ))) =
      -(k * Real.log p) := by
  have h := degChange_eq_arDeg (RH.SpectralShtuka.flagMod F hp k) (by
    show (⊤ : AddSubgroup (Fin 2 → ℤ)).index ≠ 0
    rw [AddSubgroup.index_top]; exact one_ne_zero)
  rw [RH.SpectralShtuka.flagMod_degChange] at h
  exact h

/-- **The rank's closing step as Arakelov degree.** The common quotient mod `N` lies `Σ_{p ∣ N} v_p(N) log p` below `ℤ²`. -/
theorem quot_arakelov {N : ℕ} (hN : 0 < N) :
    arDeg (realLat (RH.BsdRank.quotN N)) - arDeg (realLat (⊤ : AddSubgroup (Fin 2 → ℤ))) =
      ∑ p ∈ N.primeFactors, -((N.factorization p : ℝ) * Real.log p) := by
  have h := degChange_eq_arDeg (RH.BsdRank.quotMod hN) (by
    show (⊤ : AddSubgroup (Fin 2 → ℤ)).index ≠ 0
    rw [AddSubgroup.index_top]; exact one_ne_zero)
  rw [RH.BsdRank.quotMod_degChange_eq_sum] at h
  exact h

/-- `ℤ = ℤ¹`. -/
def oneZ : ℤ →+ (Fin 1 → ℤ) := (AddEquiv.funUnique (Fin 1) ℤ).symm.toAddMonoidHom

theorem oneZ_injective : Function.Injective oneZ := (AddEquiv.funUnique (Fin 1) ℤ).symm.injective

/-- The Frey modification of `A + B = C`, in `ℤ¹`. -/
def freyZ (A B C : ℕ) (hA : 0 < A) (hB : 0 < B) (h : A + B = C) : LegModification (Fin 1 → ℤ) :=
  mapLeg (freyMod A B C hA hB h) oneZ oneZ_injective

theorem freyZ_index (A B C : ℕ) (hA : 0 < A) (hB : 0 < B) (h : A + B = C) : (freyZ A B C hA hB h).L.index ≠ 0 := by
  show ((freyMod A B C hA hB h).L.map oneZ).index ≠ 0
  rw [show oneZ = ((AddEquiv.funUnique (Fin 1) ℤ).symm : ℤ →+ (Fin 1 → ℤ)) from rfl, AddSubgroup.index_map_equiv]
  show (AddSubgroup.zmultiples ((16 * (A * B * C) ^ 2 : ℕ) : ℤ)).index ≠ 0
  rw [Int.index_zmultiples, Int.natAbs_natCast]
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Nat.pos_iff_ne_zero.1 (by
    have := Nat.mul_pos (Nat.mul_pos hA hB) (show 0 < C by omega); exact this)))

/-- **abc's closing step as Arakelov degree.** For `ε > 0` there is `K > 0` such that for every coprime positive `A + B = C`, the
Frey lattice `16 (ABC)² ℤ` lies below `ℤ` in Arakelov degree by at most `(6 + ε) Σ_{p ∣ ABC} log p + log K`: Szpiro's inequality
(`frey_szpiro_legs`, from OpenAI's abc) as a bound on Arakelov degree. -/
theorem frey_arakelov (ε : ℝ) (hε : 0 < ε) : ∃ K : ℝ, 0 < K ∧
    ∀ (A B C : ℕ) (hA : 0 < A) (hB : 0 < B), Nat.Coprime A B → ∀ (h : A + B = C),
      arDeg (realLat (freyZ A B C hA hB h).L') - arDeg (realLat (freyZ A B C hA hB h).L) ≤
        (6 + ε) * ∑ p ∈ (A * B * C).primeFactors, Real.log p + Real.log K := by
  obtain ⟨K, hK, hb⟩ := frey_szpiro_legs ε hε
  refine ⟨K, hK, fun A B C hA hB hAB h => ?_⟩
  rw [degChange_eq_arDeg _ (freyZ_index A B C hA hB h)]
  have e : (freyZ A B C hA hB h).degChange = (freyMod A B C hA hB h).degChange := by
    rw [LegModification.degChange, LegModification.degChange, freyZ, mapLeg_up, mapLeg_down]
  rw [e]
  exact hb A B C hA hB hAB h

end RH.MeetIntegers.IntegerLegs
