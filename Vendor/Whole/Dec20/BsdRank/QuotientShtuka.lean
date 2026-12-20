import Mathlib
import Vendor.Whole.Dec20.BsdRank.FrobeniusGraphs
import Vendor.Whole.Dec14.CdBalance.CdShtuka

/-!
# All the primes as one modification, balanced with `∞` as a leg

OpenAI's rank proof sums a saving `k log p` over common quotients of restrictions at many primes, each weighted by
`p^{−k/2}`. On the record's objects: for any modulus `N ≥ 1`, the pairs of `ℤ²` that agree mod `N` (the joint image of
`(u, v) ↦ (u, u + N v)`) form one lattice modification of `ℤ² ⊆ ℝ²` whose legs are the primes of `N`.

* `quotMod N`: that `LegModification`, with step down `N`, step up `1` (`quotMod_down`, `quotMod_up`); its change of
  degree is the sum over its legs of the local changes `−v_p(N) log p` (`quotMod_localChange`,
  `quotMod_degChange_eq_sum`), the product formula for the paper's sum of savings.
* `quotInf N c`: the same in `ℝ²` with the form at `∞` scaled by `c > 0`, a `RH.CdBalance.InfModification (Fin 2)`;
  it is balanced with `∞` as a leg exactly at `c = 1/N` (`quotInf_balancedInf_iff`), as the Čerednik–Drinfeld shift is
  at `1/q`.
* At the balanced scale the length factor at `∞` is `√(1/N) = ∏_{p ∣ N} p^{−v_p(N)/2}` (`sqrt_inv_eq_prod`), the
  product of the paper's weights, one per leg; at `N = pʲ` it turns the exponent ladder into the Frobenius graph
  numbers, `√(1/pʲ) · (αʲ + βʲ) = graphNum ((α + β)/√p) j` (`balanced_weight_pw`).
* `quotShtuka`: at `N = pᵏ`, `k ≥ 1`, the balanced modification is a `RH.CdBalance.AbsShtukaInf (Fin 2)` with leg `p`
  as soon as a moduli with a counted `p`-step and a Frobenius equation is given; the moduli is the input.

On the proof path: the paper's local savings and their weights are one balanced modification with `∞` as a leg, the
same kind of object as the record's Čerednik–Drinfeld and `E8` shtukas with `∞` as a leg; the open part is the moduli
that carries the Frobenius equation for an elliptic curve.
-/

set_option autoImplicit false

namespace RH.BsdRank

open RH.AbsoluteShtuka RH.CdBalance

/-- `x ↦ x₁ − x₀ mod N` on `ℤ²`. -/
def diffModN (N : ℕ) : (Fin 2 → ℤ) →+ ZMod N where
  toFun x := ((x 1 - x 0 : ℤ) : ZMod N)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply]; push_cast; ring

/-- The pairs of `ℤ²` that agree mod `N`. -/
def quotN (N : ℕ) : AddSubgroup (Fin 2 → ℤ) := (diffModN N).ker

theorem mem_quotN_iff (N : ℕ) (x : Fin 2 → ℤ) : x ∈ quotN N ↔ (N : ℤ) ∣ x 1 - x 0 := by
  rw [quotN, AddMonoidHom.mem_ker]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _

/-- It is the joint image of `(u, v) ↦ (u, u + N v)`. -/
theorem mem_quotN_iff_image (N : ℕ) (x : Fin 2 → ℤ) : x ∈ quotN N ↔ ∃ u v : ℤ, x = ![u, u + N * v] := by
  rw [mem_quotN_iff]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨x 0, v, funext fun i => ?_⟩
    fin_cases i
    · rfl
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
  · rintro ⟨u, v, rfl⟩
    exact ⟨v, by simp⟩

theorem index_quotN {N : ℕ} (hN : 0 < N) : (quotN N).index = N := by
  have : NeZero N := ⟨hN.ne'⟩
  have hs : Function.Surjective (diffModN N) := fun z => ⟨![0, (z.cast : ℤ)], by simp [diffModN]⟩
  rw [quotN, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hs, AddSubgroup.card_top, Nat.card_zmod]

/-- **The common quotient mod `N` as one leg modification**, legs the primes of `N`. -/
noncomputable def quotMod {N : ℕ} (hN : 0 < N) : LegModification (Fin 2 → ℤ) where
  L := ⊤
  L' := quotN N
  legs := N.primeFactors
  legs_prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  down_ne_zero := by rw [top_inf_eq, AddSubgroup.relIndex_top_right, index_quotN hN]; exact hN.ne'
  up_ne_zero := by rw [top_inf_eq, AddSubgroup.relIndex_self]; exact one_ne_zero
  down_legs := by rw [top_inf_eq, AddSubgroup.relIndex_top_right, index_quotN hN]
  up_legs := by rw [top_inf_eq, AddSubgroup.relIndex_self]; simp

theorem quotMod_down {N : ℕ} (hN : 0 < N) : (quotMod hN).down = N := by
  change (⊤ ⊓ quotN N).relIndex ⊤ = N
  rw [top_inf_eq, AddSubgroup.relIndex_top_right, index_quotN hN]

theorem quotMod_up {N : ℕ} (hN : 0 < N) : (quotMod hN).up = 1 := by
  change (⊤ ⊓ quotN N).relIndex (quotN N) = 1
  rw [top_inf_eq, AddSubgroup.relIndex_self]

/-- **The saving at each leg:** the local change at `p` is `−v_p(N) log p`. -/
theorem quotMod_localChange {N : ℕ} (hN : 0 < N) (p : ℕ) :
    (quotMod hN).localChange p = -((N.factorization p : ℝ) * Real.log p) := by
  rw [LegModification.localChange, quotMod_down, quotMod_up, localDeg, localDeg]
  simp

/-- **The product formula for the savings:** the change of degree, `−log N`, is the sum over the legs of
`−v_p(N) log p`. -/
theorem quotMod_degChange_eq_sum {N : ℕ} (hN : 0 < N) :
    (quotMod hN).degChange = ∑ p ∈ N.primeFactors, -((N.factorization p : ℝ) * Real.log p) := by
  rw [(quotMod hN).degChange_eq_sum]
  exact Finset.sum_congr rfl fun p _ => quotMod_localChange hN p

theorem quotMod_degChange {N : ℕ} (hN : 0 < N) : (quotMod hN).degChange = -Real.log N := by
  rw [LegModification.degChange, quotMod_down, quotMod_up]
  simp

section Real

/-- `ℤ² → ℝ²`. -/
def castZ : (Fin 2 → ℤ) →+ (Fin 2 → ℝ) := AddMonoidHom.compLeft (Int.castAddHom ℝ) (Fin 2)

theorem castZ_apply (x : Fin 2 → ℤ) (i : Fin 2) : castZ x i = (x i : ℝ) := rfl

theorem castZ_injective : Function.Injective castZ := fun x y h => funext fun i => by
  have := congrFun h i
  rw [castZ_apply, castZ_apply] at this
  exact_mod_cast this

/-- The real lattice of a subgroup of `ℤ²`. -/
def realLatZ (H : AddSubgroup (Fin 2 → ℤ)) : Submodule ℤ (Fin 2 → ℝ) := AddSubgroup.toIntSubmodule (H.map castZ)

theorem disc_realLatZ (H : AddSubgroup (Fin 2 → ℤ)) : DiscreteTopology (realLatZ H) := by
  refine discreteTopology_of_int 2 1 one_pos _ fun x hx => ?_
  rw [realLatZ, ← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe, AddSubgroup.mem_map] at hx
  obtain ⟨u, -, rfl⟩ := hx
  exact ⟨u, fun i => by simp [castZ_apply]⟩

theorem span_realLatZ_quotN {N : ℕ} (hN : 0 < N) :
    Submodule.span ℝ ((realLatZ (quotN N) : Submodule ℤ (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) = ⊤ := by
  refine span_top_of_smul_single 2 _ (N : ℝ) (by exact_mod_cast hN.ne') fun i => ?_
  rw [realLatZ, ← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe, AddSubgroup.mem_map]
  refine ⟨(N : ℤ) • Pi.single i 1, ?_, ?_⟩
  · rw [mem_quotN_iff]
    fin_cases i <;> simp
  · funext j
    rw [castZ_apply]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]

theorem realLatZ_top_eq : realLatZ ⊤ = realLatZ (quotN 1) := by
  congr 1
  ext x
  simp [mem_quotN_iff]

theorem zlat_realLatZ_quotN {N : ℕ} (hN : 0 < N) :
    @IsZLattice ℝ _ _ _ _ (realLatZ (quotN N)) (disc_realLatZ _) :=
  @IsZLattice.mk ℝ _ _ _ _ _ (disc_realLatZ _) (span_realLatZ_quotN hN)

theorem zlat_realLatZ_top : @IsZLattice ℝ _ _ _ _ (realLatZ ⊤) (disc_realLatZ _) := by
  refine @IsZLattice.mk ℝ _ _ _ _ _ (disc_realLatZ _) ?_
  rw [realLatZ_top_eq]
  exact span_realLatZ_quotN one_pos

/-- **The common quotient mod `N` in `ℝ²`, with `∞` as a leg at scale `c`.** -/
noncomputable def quotInf {N : ℕ} (hN : 0 < N) (c : ℝ) (hc : 0 < c) : InfModification (Fin 2) where
  toLegModification := mapLeg (quotMod hN) castZ castZ_injective
  Lz := realLatZ ⊤
  L'z := realLatZ (quotN N)
  discL := disc_realLatZ _
  zlatL := zlat_realLatZ_top
  discL' := disc_realLatZ _
  zlatL' := zlat_realLatZ_quotN hN
  L_eq := (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  L'_eq := (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  scale := c
  scale_pos := hc

theorem quotInf_legs {N : ℕ} (hN : 0 < N) (c : ℝ) (hc : 0 < c) : (quotInf hN c hc).legs = N.primeFactors := rfl

theorem quotInf_degChangeInf {N : ℕ} (hN : 0 < N) (c : ℝ) (hc : 0 < c) :
    degChangeInf (quotInf hN c hc).toLegModification 2 c = -Real.log N - Real.log c := by
  rw [degChangeInf, LegModification.degChange]
  change Real.log ((mapLeg (quotMod hN) castZ castZ_injective).up : ℝ) -
    Real.log ((mapLeg (quotMod hN) castZ castZ_injective).down : ℝ) - _ = _
  rw [mapLeg_up, mapLeg_down, quotMod_up, quotMod_down]
  simp

/-- **Balanced with `∞` as a leg exactly at `c = 1/N`.** -/
theorem quotInf_balancedInf_iff {N : ℕ} (hN : 0 < N) (c : ℝ) (hc : 0 < c) :
    (quotInf hN c hc).BalancedInf ↔ c = (N : ℝ)⁻¹ := by
  rw [InfModification.balancedInf_iff]
  change degChangeInf (quotInf hN c hc).toLegModification (Fintype.card (Fin 2)) c = 0 ↔ _
  rw [Fintype.card_fin, quotInf_degChangeInf]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · intro h
    have hlog : Real.log c = Real.log (N : ℝ)⁻¹ := by rw [Real.log_inv]; linarith
    exact Real.log_injOn_pos (Set.mem_Ioi.2 hc) (Set.mem_Ioi.2 (inv_pos.2 hN')) hlog
  · rintro rfl
    rw [Real.log_inv]
    ring

theorem quotInf_balanced {N : ℕ} (hN : 0 < N) :
    (quotInf hN (N : ℝ)⁻¹ (inv_pos.2 (by exact_mod_cast hN))).BalancedInf :=
  (quotInf_balancedInf_iff hN _ _).2 rfl

end Real

/-- **The length factor at `∞` is the product of the paper's weights:** `√(1/N) = ∏_{p ∣ N} p^{−v_p(N)/2}`. -/
theorem sqrt_inv_eq_prod {N : ℕ} (hN : 0 < N) :
    Real.sqrt (N : ℝ)⁻¹ = ∏ p ∈ N.primeFactors, (p : ℝ) ^ (-(N.factorization p : ℝ) / 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : 0 < ∏ p ∈ N.primeFactors, (p : ℝ) ^ (-(N.factorization p : ℝ) / 2) :=
    Finset.prod_pos fun p hp => Real.rpow_pos_of_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _
  refine Real.log_injOn_pos (Set.mem_Ioi.2 (Real.sqrt_pos.2 (inv_pos.2 hN'))) (Set.mem_Ioi.2 hpos) ?_
  rw [Real.log_sqrt (inv_pos.2 hN').le, Real.log_inv, Real.log_prod (fun p hp => (Real.rpow_pos_of_pos
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _).ne')]
  have hlog : Real.log N = ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * Real.log p :=
    log_eq_sum_localDeg (subset_refl _)
  rw [hlog, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Real.log_rpow (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)]
  ring

/-- **At the balanced scale the weight turns the exponent ladder into the graph numbers:** at `N = pʲ`,
`√(1/pʲ) · (αʲ + βʲ) = graphNum ((α + β)/√p) j` for Frobenius roots `αβ = p`. -/
theorem balanced_weight_pw {p : ℕ} (hp : 0 < p) {α β : ℂ} (hαβ : α * β = p) (j : ℕ) :
    ((Real.sqrt ((p ^ j : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) * RH.ExponentLadder.pw α β j =
      graphNum ((α + β) / (Real.sqrt p : ℂ)) j := by
  rw [graphNum_frobenius hp hαβ, Nat.cast_pow, Real.sqrt_inv, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm (j : ℝ), Real.rpow_mul (by positivity),
    Real.rpow_natCast]
  push_cast
  ring

/-- **The one-leg case is an absolute shtuka with `∞` as a leg**, given its moduli: at `N = pᵏ`, `k ≥ 1`, balanced at
scale `p^{−k}`, with leg `p`, from a moduli in which `L'` is a counted `p`-step of `L` and which satisfies the
Frobenius equation. -/
noncomputable def quotShtuka {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) (M : LegModuli)
    (cls : AddSubgroup (Fin 2 → ℝ) → M.X)
    (hcount : 0 < M.hecke p (cls (quotInf (pow_pos hp.pos k) ((p ^ k : ℕ) : ℝ)⁻¹
      (inv_pos.2 (by exact_mod_cast pow_pos hp.pos k))).L)
      (cls (quotInf (pow_pos hp.pos k) ((p ^ k : ℕ) : ℝ)⁻¹ (inv_pos.2 (by exact_mod_cast pow_pos hp.pos k))).L'))
    (hfrob : M.FrobeniusEquation) : AbsShtukaInf (Fin 2) :=
  AbsShtukaInf.ofInf (quotInf (pow_pos hp.pos k) _ _) p
    (by rw [quotInf_legs, Nat.primeFactors_pow _ hk.ne', hp.primeFactors])
    (quotInf_balanced _) M cls hcount hfrob

/-- The shtuka of `quotShtuka` has `degChangeInf = 0`, with leg `p`. -/
theorem quotShtuka_balanced {p : ℕ} (hp : p.Prime) {k : ℕ} (hk : 0 < k) (M : LegModuli)
    (cls : AddSubgroup (Fin 2 → ℝ) → M.X) (hcount) (hfrob : M.FrobeniusEquation) :
    (quotShtuka hp hk M cls hcount hfrob).leg = p ∧
      degChangeInf (quotShtuka hp hk M cls hcount hfrob).toLegModification (Fintype.card (Fin 2))
        (quotShtuka hp hk M cls hcount hfrob).scale = 0 :=
  ⟨rfl, (quotShtuka hp hk M cls hcount hfrob).degChangeInf_eq_zero⟩

end RH.BsdRank
