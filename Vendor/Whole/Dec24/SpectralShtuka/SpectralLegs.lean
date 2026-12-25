import Vendor.Whole.Dec24.SpectralShtuka.SpectralShtuka
import Vendor.Whole.Dec20.BsdRank.QuotientShtuka

/-!
# SpectralLegs: Beal's flags as one modification, every line, and `∞`

Continues `SpectralShtuka.lean` (Tom: "so chase it futher we have this"), with the tree's pieces for the three things
that file left out: the index of a sublattice of `ℤ` (`Int.index_zmultiples`), finite intersections of the leg lattices,
and `∞` as a leg (`RH.CdBalance.InfModification`, `RH.BsdRank.realLatZ`, the pattern of `RH.BsdRank.quotInf`).

* **Every line, exactly.** For any integer `z`, the line `ℤz` keeps the index `p^k / gcd(p^k, cross z)` in the flag's
  lattice (`lineLattice_eq_zmultiples`, `index_lineLattice_mul_gcd`), so its change of degree is
  `log gcd(p^k, cross z) − k log p` (`lineMod_degChange`), and Beal's stability term is the slope deficit plus
  `log gcd(p^k, cross z)` off the flag line, plus nothing on it (`stable_summand_general`): the part of the line's
  closeness to the flag at `p`, up to the level `k`, that Beal's exact test `cross z = 0` does not see.
* **All the flags as one modification.** Over a finite set `S` of places of `ℚ`, the intersection of the flags' lattices
  has index `∏ p_v^{k_v}` (`index_flagsLattice`, pairwise coprime indices multiply: `index_finset_inf`); it is one
  `LegModification` with legs the primes of `S` and change of degree `−Σ k_v log p_v` (`flagsMod`, `flagsMod_degChange`),
  the sum of the one-leg changes (`flagsMod_degChange_eq_sum`); a line meets it in the intersection of its one-leg
  lattices (`linesLattice_eq_inf`), again one modification, the sum of the one-leg ones (`linesMod_degChange_eq_sum`).
  Beal's stability sum at any integer `z` is the slope deficit of `ℤz` in this one modification plus the closeness terms
  (`stable_sum_flagsMod`).
* **`∞` as a leg.** In `ℝ²` with the form at `∞` scaled by `c > 0` it is an `InfModification` (`flagsInf`) with change
  of degree `−Σ k_v log p_v − log c` (`flagsInf_degChangeInf`), balanced exactly when `c = exp(−Σ_v w_v)`, the
  exponential of minus Beal's weights (`flagsInf_balancedInf_iff`), which is `1/∏ p_v^{k_v}` (`exp_neg_weights`), as
  BSD's common quotient is balanced at `1/N` (`RH.BsdRank.quotInf_balancedInf_iff`).
-/

set_option autoImplicit false

namespace RH.SpectralShtuka

open RH.AbsoluteShtuka RH.CdBalance RH.BsdRank OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith

/-! ## 6. Every line, exactly -/

section AnyLine

/-- `m ∣ n c` exactly when `m / gcd(m, c) ∣ n`, for `m > 0`. -/
theorem dvd_mul_iff_div_gcd {m : ℤ} (hm : 0 < m) (c n : ℤ) : m ∣ n * c ↔ m / (Int.gcd m c : ℤ) ∣ n := by
  set g : ℤ := (Int.gcd m c : ℤ) with hgdef
  have hg : 0 < Int.gcd m c := Int.gcd_pos_of_ne_zero_left c hm.ne'
  have hg0 : g ≠ 0 := by rw [hgdef]; exact_mod_cast hg.ne'
  obtain ⟨m', hm'⟩ : g ∣ m := Int.gcd_dvd_left m c
  obtain ⟨c', hc'⟩ : g ∣ c := Int.gcd_dvd_right m c
  have hmd : m / g = m' := by rw [hm']; exact Int.mul_ediv_cancel_left _ hg0
  have hcd : c / g = c' := by rw [hc']; exact Int.mul_ediv_cancel_left _ hg0
  have hcop : IsCoprime m' c' := by
    rw [Int.isCoprime_iff_gcd_eq_one, ← hmd, ← hcd]
    exact Int.gcd_div_gcd_div_gcd hg
  have key : n * c = g * (n * c') := by rw [hc']; ring
  rw [hmd]
  constructor
  · intro h
    have h' : g * m' ∣ g * (n * c') := by rw [← hm', ← key]; exact h
    exact hcop.dvd_of_dvd_mul_right ((mul_dvd_mul_iff_left hg0).1 h')
  · intro h
    have h' : g * m' ∣ g * (n * c') := mul_dvd_mul_left g (Dvd.dvd.mul_right h c')
    rw [← hm', ← key] at h'
    exact h'

variable (F : Spectral.Flag)

/-- The line keeps `(p^k / gcd(p^k, cross z)) ℤ`. -/
theorem lineLattice_eq_zmultiples {p : ℕ} (hp : p.Prime) (k : ℕ) (z : Fin 2 → ℤ) :
    lineLattice F p k z =
      AddSubgroup.zmultiples (((p ^ k : ℕ) : ℤ) / (Int.gcd ((p ^ k : ℕ) : ℤ) (F.cross z) : ℤ)) := by
  have hm : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  ext n
  rw [mem_lineLattice, Int.mem_zmultiples_iff, dvd_mul_iff_div_gcd hm]

/-- **The line's index times its closeness to the flag is `p^k`**: `[ℤz : ℤz ⊓ flagLattice] · gcd(p^k, cross z) = p^k`. -/
theorem index_lineLattice_mul_gcd {p : ℕ} (hp : p.Prime) (k : ℕ) (z : Fin 2 → ℤ) :
    (lineLattice F p k z).index * Int.gcd ((p ^ k : ℕ) : ℤ) (F.cross z) = p ^ k := by
  have hm : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hgd : (Int.gcd ((p ^ k : ℕ) : ℤ) (F.cross z) : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := Int.gcd_dvd_left _ _
  have hg : 0 < Int.gcd ((p ^ k : ℕ) : ℤ) (F.cross z) := Int.gcd_pos_of_ne_zero_left _ hm.ne'
  have hq : 0 ≤ ((p ^ k : ℕ) : ℤ) / (Int.gcd ((p ^ k : ℕ) : ℤ) (F.cross z) : ℤ) :=
    Int.ediv_nonneg hm.le (by positivity)
  rw [lineLattice_eq_zmultiples F hp k z, Int.index_zmultiples]
  have h1 : (((((p ^ k : ℕ) : ℤ) / (Int.gcd ((p ^ k : ℕ) : ℤ) (F.cross z) : ℤ)).natAbs : ℕ) : ℤ) *
      (Int.gcd ((p ^ k : ℕ) : ℤ) (F.cross z) : ℤ) = ((p ^ k : ℕ) : ℤ) := by
    rw [Int.natAbs_of_nonneg hq]
    exact Int.ediv_mul_cancel hgd
  exact_mod_cast h1

/-- **The change of degree of any line**: `log gcd(p^k, cross z) − k log p`. -/
theorem lineMod_degChange {p : ℕ} (hp : p.Prime) (k : ℕ) (z : Fin 2 → ℤ) :
    (lineMod F hp k z).degChange = Real.log (Int.gcd ((p ^ k : ℕ) : ℤ) (F.cross z)) - k * Real.log p := by
  have h := index_lineLattice_mul_gcd F hp k z
  have hm : (0 : ℤ) < ((p ^ k : ℕ) : ℤ) := by exact_mod_cast pow_pos hp.pos k
  have hg : (0 : ℝ) < Int.gcd ((p ^ k : ℕ) : ℤ) (F.cross z) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_left _ hm.ne'
  have hi : (0 : ℝ) < (lineLattice F p k z).index := by
    have : 0 < (lineLattice F p k z).index := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_mul] at h; exact pow_ne_zero k hp.ne_zero h.symm
    exact_mod_cast this
  have hlog : Real.log ((lineLattice F p k z).index : ℝ) + Real.log (Int.gcd ((p ^ k : ℕ) : ℤ) (F.cross z) : ℝ) =
      k * Real.log p := by
    rw [← Real.log_mul hi.ne' hg.ne', ← Nat.cast_mul, h, Nat.cast_pow, Real.log_pow]
  rw [LegModification.degChange, lineMod_down, lineMod_up, Nat.cast_one, Real.log_one]
  linarith

/-- **Beal's stability term for every line.** With `w = k log p`, Beal's term is the line's slope deficit
`degChange(flagMod)/2 − degChange(lineMod)` plus `log gcd(p^k, cross z)` off the flag line, plus nothing on it. -/
theorem stable_summand_general {p : ℕ} (hp : p.Prime) (k : ℕ) (hw : F.w = k * Real.log p) (z : Fin 2 → ℤ) :
    (if F.cross (fun i => (z i : ℚ)) = 0 then -F.w / 2 else F.w / 2) =
      (flagMod F hp k).degChange / 2 - (lineMod F hp k z).degChange +
        (if F.cross z = 0 then 0 else Real.log (Int.gcd ((p ^ k : ℕ) : ℤ) (F.cross z))) := by
  rw [flagMod_degChange, lineMod_degChange, hw]
  by_cases h : F.cross z = 0
  · rw [if_pos (by rw [cross_cast, h, Int.cast_zero]), if_pos h, h, Int.gcd_zero_right, Int.natAbs_natCast]
    push_cast
    rw [Real.log_pow]
    ring
  · rw [if_neg (by rw [cross_cast]; exact_mod_cast h), if_neg h]
    ring

end AnyLine

/-! ## 7. All the flags as one modification -/

section Indices

theorem mem_finset_inf {G ι : Type*} [AddGroup G] (H : ι → AddSubgroup G) (s : Finset ι) (x : G) :
    x ∈ s.inf H ↔ ∀ i ∈ s, x ∈ H i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.inf_insert, AddSubgroup.mem_inf, ih]

theorem index_inf_le_prod {G ι : Type*} [AddGroup G] (H : ι → AddSubgroup G) (s : Finset ι) :
    (s.inf H).index ≤ ∏ i ∈ s, (H i).index := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, Finset.prod_insert ha]
    exact AddSubgroup.index_inf_le.trans (Nat.mul_le_mul_left _ ih)

theorem index_finset_inf_ne_zero {G ι : Type*} [AddGroup G] (H : ι → AddSubgroup G) (s : Finset ι)
    (h : ∀ i ∈ s, (H i).index ≠ 0) : (s.inf H).index ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert]
    exact AddSubgroup.index_inf_ne_zero (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Pairwise coprime finite indices multiply.** -/
theorem index_finset_inf {G ι : Type*} [AddGroup G] (H : ι → AddSubgroup G) (s : Finset ι)
    (h0 : ∀ i ∈ s, (H i).index ≠ 0)
    (hc : (s : Set ι).Pairwise fun i j => Nat.Coprime (H i).index (H j).index) :
    (s.inf H).index = ∏ i ∈ s, (H i).index := by
  refine le_antisymm (index_inf_le_prod H s)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (index_finset_inf_ne_zero H s h0)) ?_)
  have hz : ((∏ i ∈ s, (H i).index : ℕ) : ℤ) ∣ ((s.inf H).index : ℤ) := by
    push_cast
    refine Finset.prod_dvd_of_coprime ?_ fun i hi => ?_
    · intro i hi j hj hij
      exact Nat.isCoprime_iff_coprime.2 (hc hi hj hij)
    · exact_mod_cast AddSubgroup.index_dvd_of_le (Finset.inf_le hi)
  exact_mod_cast hz

end Indices

section Legs

/-- The prime below a place of `ℚ`. -/
noncomputable abbrev pr (v : FinPlace ℚ) : ℕ := v.resPrime.val

theorem pr_prime (v : FinPlace ℚ) : (pr v).Prime := v.resPrime.property

/-- Distinct places of `ℚ` lie over distinct primes. -/
theorem pr_injective : Function.Injective pr := fun _ _ h =>
  FinPlace.resPrime_injective (Module.finrank_self ℚ) (Subtype.ext h)

theorem coprime_pow_pr {v w : FinPlace ℚ} (h : v ≠ w) (a b : ℕ) : Nat.Coprime (pr v ^ a) (pr w ^ b) :=
  Nat.coprime_pow_primes a b (pr_prime v) (pr_prime w) fun e => h (pr_injective e)

variable (flag : FinPlace ℚ → Spectral.Flag) (k : FinPlace ℚ → ℕ) (S : Finset (FinPlace ℚ))

/-- **The flags' lattice**: the intersection over `S` of the one-leg lattices. -/
noncomputable def flagsLattice : AddSubgroup (Fin 2 → ℤ) := S.inf fun v => flagLattice (flag v) (pr v) (k v)

/-- The level `∏_{v ∈ S} p_v^{k_v}`. -/
noncomputable def level : ℕ := ∏ v ∈ S, pr v ^ k v

theorem level_pos : 0 < level k S := Finset.prod_pos fun v _ => pow_pos (pr_prime v).pos _

theorem mem_flagsLattice {z : Fin 2 → ℤ} :
    z ∈ flagsLattice flag k S ↔ ∀ v ∈ S, ((pr v ^ k v : ℕ) : ℤ) ∣ (flag v).cross z := by
  rw [flagsLattice, mem_finset_inf]
  exact forall₂_congr fun v _ => mem_flagLattice (flag v)

/-- **The flags' lattice has index `∏ p_v^{k_v}`.** -/
theorem index_flagsLattice : (flagsLattice flag k S).index = level k S := by
  rw [flagsLattice, index_finset_inf]
  · exact Finset.prod_congr rfl fun v _ => index_flagLattice _ _ _
  · intro v _
    rw [index_flagLattice]
    exact pow_ne_zero _ (pr_prime v).ne_zero
  · intro v _ w _ hvw
    simp only [index_flagLattice]
    exact coprime_pow_pr hvw _ _

theorem primeFactors_level : (level k S).primeFactors ⊆ S.image pr := by
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  rw [level] at hqd
  obtain ⟨v, hv, hdv⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).1 hqd
  exact Finset.mem_image.2
    ⟨v, hv, ((Nat.prime_dvd_prime_iff_eq hqp (pr_prime v)).1 (hqp.dvd_of_dvd_pow hdv)).symm⟩

/-- **All the flags as one modification** `ℤ² ⊇ flagsLattice`, legs the primes of `S`. -/
noncomputable def flagsMod : LegModification (Fin 2 → ℤ) where
  L := ⊤
  L' := flagsLattice flag k S
  legs := S.image pr
  legs_prime := fun q hq => by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hq
    exact pr_prime v
  down_ne_zero := by
    rw [top_inf_eq, AddSubgroup.relIndex_top_right, index_flagsLattice]; exact (level_pos k S).ne'
  up_ne_zero := by rw [top_inf_eq, AddSubgroup.relIndex_self]; exact one_ne_zero
  down_legs := by
    rw [top_inf_eq, AddSubgroup.relIndex_top_right, index_flagsLattice]; exact primeFactors_level k S
  up_legs := by rw [top_inf_eq, AddSubgroup.relIndex_self]; simp

theorem flagsMod_down : (flagsMod flag k S).down = level k S := by
  change (⊤ ⊓ flagsLattice flag k S).relIndex ⊤ = _
  rw [top_inf_eq, AddSubgroup.relIndex_top_right, index_flagsLattice]

theorem flagsMod_up : (flagsMod flag k S).up = 1 := by
  change (⊤ ⊓ flagsLattice flag k S).relIndex (flagsLattice flag k S) = 1
  rw [top_inf_eq, AddSubgroup.relIndex_self]

theorem log_level : Real.log (level k S) = ∑ v ∈ S, (k v : ℝ) * Real.log (pr v) := by
  rw [level, Nat.cast_prod, Real.log_prod]
  · exact Finset.sum_congr rfl fun v _ => by rw [Nat.cast_pow, Real.log_pow]
  · intro v _
    exact_mod_cast (pow_pos (pr_prime v).pos (k v)).ne'

/-- **The flags' change of degree is `−Σ k_v log p_v`.** -/
theorem flagsMod_degChange : (flagsMod flag k S).degChange = -∑ v ∈ S, (k v : ℝ) * Real.log (pr v) := by
  rw [LegModification.degChange, flagsMod_down, flagsMod_up, Nat.cast_one, Real.log_one, log_level]
  ring

/-- **The one modification is the sum of the one-leg ones.** -/
theorem flagsMod_degChange_eq_sum :
    (flagsMod flag k S).degChange = ∑ v ∈ S, (flagMod (flag v) (pr_prime v) (k v)).degChange := by
  rw [flagsMod_degChange, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun v _ => (flagMod_degChange _ _ _).symm

/-- The line `ℤz` met with the flags' lattice, in the line's coordinate. -/
noncomputable def linesLattice (z : Fin 2 → ℤ) : AddSubgroup ℤ :=
  (flagsLattice flag k S).comap (zmultiplesHom (Fin 2 → ℤ) z)

/-- **The line meets the flags' lattice in the intersection of its one-leg lattices.** -/
theorem linesLattice_eq_inf (z : Fin 2 → ℤ) :
    linesLattice flag k S z = S.inf fun v => lineLattice (flag v) (pr v) (k v) z := by
  ext n
  rw [linesLattice, AddSubgroup.mem_comap, flagsLattice, mem_finset_inf, mem_finset_inf]
  rfl

theorem index_lineLattice_ne_zero (v : FinPlace ℚ) (z : Fin 2 → ℤ) :
    (lineLattice (flag v) (pr v) (k v) z).index ≠ 0 := fun h =>
  pow_ne_zero (k v) (pr_prime v).ne_zero (Nat.eq_zero_of_zero_dvd (h ▸ index_lineLattice_dvd _ _ _ z))

theorem index_linesLattice (z : Fin 2 → ℤ) :
    (linesLattice flag k S z).index = ∏ v ∈ S, (lineLattice (flag v) (pr v) (k v) z).index := by
  rw [linesLattice_eq_inf]
  refine index_finset_inf _ S (fun v _ => index_lineLattice_ne_zero flag k v z) ?_
  intro v _ w _ hvw
  exact ((coprime_pow_pr hvw (k v) (k w)).coprime_dvd_left (index_lineLattice_dvd _ _ _ z)).coprime_dvd_right
    (index_lineLattice_dvd _ _ _ z)

theorem index_linesLattice_dvd (z : Fin 2 → ℤ) : (linesLattice flag k S z).index ∣ level k S := by
  rw [index_linesLattice, level]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun v _ => index_lineLattice_dvd _ _ _ z

/-- **The line's modification in the flags' lattice**, legs the primes of `S`. -/
noncomputable def linesMod (z : Fin 2 → ℤ) : LegModification ℤ where
  L := ⊤
  L' := linesLattice flag k S z
  legs := S.image pr
  legs_prime := fun q hq => by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hq
    exact pr_prime v
  down_ne_zero := by
    rw [top_inf_eq, AddSubgroup.relIndex_top_right]
    exact fun h => (level_pos k S).ne' (Nat.eq_zero_of_zero_dvd (h ▸ index_linesLattice_dvd flag k S z))
  up_ne_zero := by rw [top_inf_eq, AddSubgroup.relIndex_self]; exact one_ne_zero
  down_legs := by
    rw [top_inf_eq, AddSubgroup.relIndex_top_right]
    exact (Nat.primeFactors_mono (index_linesLattice_dvd flag k S z) (level_pos k S).ne').trans
      (primeFactors_level k S)
  up_legs := by rw [top_inf_eq, AddSubgroup.relIndex_self]; simp

/-- **The line's one modification is the sum of its one-leg ones.** -/
theorem linesMod_degChange_eq_sum (z : Fin 2 → ℤ) :
    (linesMod flag k S z).degChange = ∑ v ∈ S, (lineMod (flag v) (pr_prime v) (k v) z).degChange := by
  have hd : (linesMod flag k S z).down = (linesLattice flag k S z).index := by
    change (⊤ ⊓ linesLattice flag k S z).relIndex ⊤ = _
    rw [top_inf_eq, AddSubgroup.relIndex_top_right]
  have hu : (linesMod flag k S z).up = 1 := by
    change (⊤ ⊓ linesLattice flag k S z).relIndex (linesLattice flag k S z) = 1
    rw [top_inf_eq, AddSubgroup.relIndex_self]
  rw [LegModification.degChange, hd, hu, index_linesLattice, Nat.cast_one, Real.log_one, Nat.cast_prod,
    Real.log_prod fun v _ => by exact_mod_cast index_lineLattice_ne_zero flag k v z, zero_sub,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [LegModification.degChange, lineMod_down, lineMod_up, Nat.cast_one, Real.log_one, zero_sub]

/-- **Beal's stability sum is the slope deficit in one modification.** With the flags trivial off `S` and of weight
`w_v = k_v log p_v` on it, for every integer `z` the sum in Beal's `Stable` is
`degChange(flagsMod)/2 − degChange(linesMod z)` plus, at each leg off the flag line, `log gcd(p_v^{k_v}, cross_v z)`. -/
theorem stable_sum_flagsMod (hS : ∀ v ∉ S, (flag v).w = 0)
    (hw : ∀ v ∈ S, (flag v).w = k v * Real.log (pr v)) (z : Fin 2 → ℤ) :
    ∑ᶠ v, v.place.weight *
        (if (flag v).cross (fun i => (z i : ℚ)) = 0 then -(flag v).w / 2 else (flag v).w / 2) =
      (flagsMod flag k S).degChange / 2 - (linesMod flag k S z).degChange +
        ∑ v ∈ S, (if (flag v).cross z = 0 then 0 else Real.log (Int.gcd ((pr v ^ k v : ℕ) : ℤ) ((flag v).cross z))) := by
  rw [finsum_eq_sum_of_support_subset _ (s := S) ?_]
  · rw [flagsMod_degChange_eq_sum, linesMod_degChange_eq_sum, Finset.sum_div, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [weight_rat, one_mul]
    exact stable_summand_general (flag v) (pr_prime v) (k v) (hw v hv) z
  · intro v hv
    by_contra hvS
    apply hv
    simp [hS v hvS]

/-! ## 8. `∞` as a leg -/

theorem smul_single_mem_flagsLattice (i : Fin 2) :
    ((level k S : ℕ) : ℤ) • (Pi.single i 1 : Fin 2 → ℤ) ∈ flagsLattice flag k S := by
  rw [mem_flagsLattice]
  intro v hv
  rw [cross_zsmul]
  exact Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ hv)) _

theorem span_realLatZ_flags :
    Submodule.span ℝ ((realLatZ (flagsLattice flag k S) : Submodule ℤ (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) = ⊤ := by
  refine span_top_of_smul_single 2 _ (level k S : ℝ) (by exact_mod_cast (level_pos k S).ne') fun i => ?_
  rw [realLatZ, ← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe, AddSubgroup.mem_map]
  refine ⟨((level k S : ℕ) : ℤ) • Pi.single i 1, smul_single_mem_flagsLattice flag k S i, ?_⟩
  funext j
  rw [castZ_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij]

/-- **The flags' modification in `ℝ²`, with `∞` as a leg at scale `c`.** -/
noncomputable def flagsInf (c : ℝ) (hc : 0 < c) : InfModification (Fin 2) where
  toLegModification := mapLeg (flagsMod flag k S) castZ castZ_injective
  Lz := realLatZ ⊤
  L'z := realLatZ (flagsLattice flag k S)
  discL := disc_realLatZ _
  zlatL := zlat_realLatZ_top
  discL' := disc_realLatZ _
  zlatL' := @IsZLattice.mk ℝ _ _ _ _ _ (disc_realLatZ _) (span_realLatZ_flags flag k S)
  L_eq := (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  L'_eq := (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  scale := c
  scale_pos := hc

/-- **The change of degree with `∞` as a leg**: `−Σ k_v log p_v − log c`. -/
theorem flagsInf_degChangeInf (c : ℝ) (hc : 0 < c) :
    degChangeInf (flagsInf flag k S c hc).toLegModification 2 c = -∑ v ∈ S, (k v : ℝ) * Real.log (pr v) - Real.log c := by
  have h := flagsMod_degChange flag k S
  rw [LegModification.degChange] at h
  rw [degChangeInf, LegModification.degChange]
  change Real.log ((mapLeg (flagsMod flag k S) castZ castZ_injective).up : ℝ) -
    Real.log ((mapLeg (flagsMod flag k S) castZ castZ_injective).down : ℝ) - _ = _
  rw [mapLeg_up, mapLeg_down, h]
  ring

/-- **Beal's weights fix the metric at `∞`.** With `w_v = k_v log p_v`, the flags' modification with `∞` as a leg is
balanced exactly at the scale `c = exp(−Σ_v w_v)`. -/
theorem flagsInf_balancedInf_iff (hw : ∀ v ∈ S, (flag v).w = k v * Real.log (pr v)) (c : ℝ) (hc : 0 < c) :
    (flagsInf flag k S c hc).BalancedInf ↔ c = Real.exp (-∑ v ∈ S, (flag v).w) := by
  rw [InfModification.balancedInf_iff]
  change degChangeInf (flagsInf flag k S c hc).toLegModification (Fintype.card (Fin 2)) c = 0 ↔ _
  rw [Fintype.card_fin, flagsInf_degChangeInf, Finset.sum_congr rfl hw]
  constructor
  · intro h
    rw [← Real.exp_log hc]
    congr 1
    linarith
  · rintro rfl
    rw [Real.log_exp]
    ring

/-- The balancing scale is `1/∏ p_v^{k_v}`, as for BSD's common quotient at `1/N`. -/
theorem exp_neg_weights (hw : ∀ v ∈ S, (flag v).w = k v * Real.log (pr v)) :
    Real.exp (-∑ v ∈ S, (flag v).w) = ((level k S : ℕ) : ℝ)⁻¹ := by
  rw [Finset.sum_congr rfl hw, ← log_level, Real.exp_neg, Real.exp_log (by exact_mod_cast level_pos k S)]

end Legs

end RH.SpectralShtuka
