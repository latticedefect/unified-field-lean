import Mathlib
import Vendor.Whole.Dec24.D16Rung.Rank18
import Vendor.Whole.Dec24.PlaneJoins.LeechPlane
import Vendor.Nov02.CascadeBridge
import Vendor.Whole.Dec18.TurokCmHartnollMp.E8HarmonicTheta

set_option autoImplicit false

namespace RH.PlaneJoins

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.CodeLadder RH.LeechLattice

/-! ## 1. The shells of a Construction A lattice -/

section Shells

variable {n k : ℕ}

/-- The `m`-th shell of Construction A for the form `½ x · y`: the vectors with `½ x · x = 2m` (the roots are `m = 1`). -/
def shellA (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (m : ℕ) : Set (Fin n → ℚ) :=
  {x | x ∈ latA gen ∧ halfDot n x x = 2 * (m : ℚ)}

/-- The shell count `r_L(m)`, the number of vectors of `L = latA gen` with `½ x · x = 2m`. -/
noncomputable def rA (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (m : ℕ) : ℕ := (shellA gen m).ncard

/-- The shells in integer coordinates: `y · y = 4m`. -/
theorem rA_eq_int (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (m : ℕ) :
    rA gen m = {y : Fin n → ℤ | y ∈ constrA gen ∧ y ⬝ᵥ y = 4 * (m : ℤ)}.ncard := by
  rw [rA, ← Set.ncard_image_of_injective _ (toQ_injective (n := n))]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, h⟩
    refine ⟨y, ⟨hy, ?_⟩, rfl⟩
    rw [halfDot_toQ] at h
    have h' : ((y ⬝ᵥ y : ℤ) : ℚ) = ((4 * m : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h'
  · rintro ⟨y, ⟨hy, h⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rw [halfDot_toQ, h]
    push_cast
    ring

/-! ## 2. The formal theta map: `Σ_N #{y ∈ L : y · y = N} X^N = W_C(E, O)` -/

/-- The integers of class `a` mod 2 with square `N`. -/
noncomputable def cls (a : ZMod 2) (N : ℕ) : Finset ℤ :=
  (Finset.Icc (-(N : ℤ)) N).filter fun j => (j : ZMod 2) = a ∧ j * j = N

theorem abs_le_of_sq {j : ℤ} {N : ℕ} (h : j * j ≤ N) : j ∈ Finset.Icc (-(N : ℤ)) N := by
  rw [Finset.mem_Icc]
  constructor <;> nlinarith [sq_nonneg (j + 1), sq_nonneg (j - 1), sq_nonneg j, Int.le_self_sq j, Int.le_self_sq (-j)]

theorem mem_cls {a : ZMod 2} {N : ℕ} {j : ℤ} : j ∈ cls a N ↔ (j : ZMod 2) = a ∧ j * j = N := by
  rw [cls, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨abs_le_of_sq h.2.le, h⟩⟩

/-- `Σ_{j ≡ a (2)} X^{j²}`: for `a = 0` the even theta `1 + 2X⁴ + 2X¹⁶ + ⋯`, for `a = 1` the odd one `2X + 2X⁹ + ⋯`. -/
noncomputable def clsPS (a : ZMod 2) : PowerSeries ℤ := PowerSeries.mk fun N => ((cls a N).card : ℤ)

/-- The integer vectors with reduction `w` and `y · y = N`. -/
noncomputable def cosetF (w : Fin n → ZMod 2) (N : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N).filter fun y => redN n y = w ∧ y ⬝ᵥ y = N

theorem mem_cosetF {w : Fin n → ZMod 2} {N : ℕ} {y : Fin n → ℤ} :
    y ∈ cosetF w N ↔ redN n y = w ∧ y ⬝ᵥ y = N := by
  rw [cosetF, Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Fintype.mem_piFinset.2 fun i => abs_le_of_sq ?_, h⟩⟩
  rw [← h.2]
  exact Finset.single_le_sum (f := fun i => y i * y i) (fun i _ => mul_self_nonneg (y i)) (Finset.mem_univ i)

/-- **A coset is a product**: the vectors `≡ w (mod 2)` of norm `N` are counted by `∏ᵢ clsPS (wᵢ)`. -/
theorem card_cosetF (w : Fin n → ZMod 2) (N : ℕ) :
    ((cosetF w N).card : ℤ) = PowerSeries.coeff N (∏ i, clsPS (w i)) := by
  classical
  rw [PowerSeries.coeff_prod]
  let sq : (Fin n → ℤ) → (Fin n →₀ ℕ) := fun y => Finsupp.equivFunOnFinite.symm fun i => (y i * y i).toNat
  have hsq : ∀ y i, ((sq y i : ℕ) : ℤ) = y i * y i := fun y i => Int.toNat_of_nonneg (mul_self_nonneg _)
  have hmaps : ∀ y ∈ cosetF w N, sq y ∈ Finset.finsuppAntidiag Finset.univ N := by
    intro y hy
    rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, Finset.subset_univ _⟩
    have h := (mem_cosetF.1 hy).2
    have h' : ((∑ i, sq y i : ℕ) : ℤ) = N := by
      rw [← h, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => hsq y i
    exact_mod_cast h'
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hfib : (cosetF w N).filter (fun y => sq y = l) = Fintype.piFinset fun i => cls (w i) (l i) := by
    ext y
    rw [Finset.mem_filter, Fintype.mem_piFinset, mem_cosetF]
    constructor
    · rintro ⟨⟨hw, -⟩, rfl⟩ i
      exact mem_cls.2 ⟨congrFun hw i, (hsq y i).symm⟩
    · intro h
      have hl' := (Finset.mem_finsuppAntidiag.1 hl).1
      refine ⟨⟨funext fun i => (mem_cls.1 (h i)).1, ?_⟩, ?_⟩
      · rw [← hl', Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ => (mem_cls.1 (h i)).2
      · ext i
        have := hsq y i
        rw [(mem_cls.1 (h i)).2] at this
        exact_mod_cast this
  rw [hfib, Fintype.card_piFinset, Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ => by rw [clsPS, PowerSeries.coeff_mk]

theorem ite_cls {M : Type*} (F : ZMod 2 → M) (a : ZMod 2) : (if a = 0 then F 0 else F 1) = F a := by
  rcases zmod2_cases a with rfl | rfl <;> simp

/-- **The theta map on formal series (Broué–Enguehard).** For independent generators, the number of vectors of
Construction A with `y · y = N` is the coefficient of `X^N` in the weight enumerator `W_C(E, O)`, `E = clsPS 0`,
`O = clsPS 1`. -/
theorem ncard_constrA (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (hinj : Function.Injective fun v => v ᵥ* gen) (N : ℕ) :
    ({y : Fin n → ℤ | y ∈ constrA gen ∧ y ⬝ᵥ y = N}.ncard : ℤ) =
      PowerSeries.coeff N (wEnum gen (clsPS 0) (clsPS 1)) := by
  classical
  have hset : {y : Fin n → ℤ | y ∈ constrA gen ∧ y ⬝ᵥ y = N} =
      ((Finset.univ.biUnion fun v : Fin k → ZMod 2 => cosetF (v ᵥ* gen) N : Finset (Fin n → ℤ)) :
        Set (Fin n → ℤ)) := by
    ext y
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, mem_cosetF, Finset.mem_univ, Set.mem_ofPred_eq,
      exists_prop, true_and]
    constructor
    · rintro ⟨⟨v, hv⟩, h⟩
      exact ⟨v, hv.symm, h⟩
    · rintro ⟨v, hv, h⟩
      exact ⟨⟨v, hv.symm⟩, h⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion, wEnum, map_sum, Nat.cast_sum]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [card_cosetF]
    simp only [ite_cls clsPS]
  · intro v _ v' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy hy'
    exact hne (hinj ((mem_cosetF.1 hy).1.symm.trans (mem_cosetF.1 hy').1))

theorem rA_eq_coeff (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (hinj : Function.Injective fun v => v ᵥ* gen) (m : ℕ) :
    (rA gen m : ℤ) = PowerSeries.coeff (4 * m) (wEnum gen (clsPS 0) (clsPS 1)) := by
  rw [← ncard_constrA gen hinj, rA_eq_int]
  push_cast
  rfl

/-- **Equal weight enumerators give equal shell counts, in every shell.** -/
theorem rA_eq_of_wcount {k' : ℕ} {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {gen' : Matrix (Fin k') (Fin n) (ZMod 2)}
    (hinj : Function.Injective fun v => v ᵥ* gen) (hinj' : Function.Injective fun v => v ᵥ* gen')
    (h : ∀ t, wcount gen t = wcount gen' t) (m : ℕ) : rA gen m = rA gen' m := by
  have : (rA gen m : ℤ) = rA gen' m := by
    rw [rA_eq_coeff gen hinj, rA_eq_coeff gen' hinj', wEnum_eq_sum, wEnum_eq_sum]
    simp only [h]
  exact_mod_cast this

/-! ## 3. The first two shells -/

theorem clsPS_zero_dvd : (PowerSeries.X : PowerSeries ℤ) ^ 9 ∣ clsPS 0 - (1 + 2 * PowerSeries.X ^ 4) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  have h : ∀ m < 9, (cls 0 m).card = (if m = 0 then 1 else 0) + 2 * (if m = 4 then 1 else 0) := by decide +kernel
  rw [map_sub, map_add, clsPS, PowerSeries.coeff_mk, h m hm, PowerSeries.coeff_one,
    show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  push_cast
  ring

theorem clsPS_one_dvd : (PowerSeries.X : PowerSeries ℤ) ^ 9 ∣ clsPS 1 - 2 * PowerSeries.X := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  have h : ∀ m < 9, (cls 1 m).card = 2 * (if m = 1 then 1 else 0) := by decide +kernel
  rw [map_sub, clsPS, PowerSeries.coeff_mk, h m hm,
    show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  push_cast
  ring

/-- `E^a = 1 + 2a X⁴ + 2a(a − 1) X⁸ + O(X⁹)`. -/
theorem clsPS_zero_pow_dvd (a : ℕ) : (PowerSeries.X : PowerSeries ℤ) ^ 9 ∣
    clsPS 0 ^ a - (1 + PowerSeries.C (2 * a : ℤ) * PowerSeries.X ^ 4 +
      PowerSeries.C (2 * a * (a - 1) : ℤ) * PowerSeries.X ^ 8) := by
  induction a with
  | zero => simp
  | succ a ih =>
    obtain ⟨R, hR⟩ := clsPS_zero_dvd
    obtain ⟨S, hS⟩ := ih
    have hR' := sub_eq_iff_eq_add.1 hR
    have hS' := sub_eq_iff_eq_add.1 hS
    refine ⟨S * clsPS 0 + (1 + PowerSeries.C (2 * a : ℤ) * PowerSeries.X ^ 4 +
      PowerSeries.C (2 * a * (a - 1) : ℤ) * PowerSeries.X ^ 8) * R +
      PowerSeries.C (4 * a * (a - 1) : ℤ) * PowerSeries.X ^ 3, ?_⟩
    rw [pow_succ, hS', add_mul, hR']
    simp only [map_mul, map_sub, map_add, map_one, map_ofNat, Nat.cast_add, Nat.cast_one, map_natCast]
    ring

/-- The coefficients of `E^a O^t` below degree 9. -/
theorem coeff_clsPS_mul (a t N : ℕ) (hN : N < 9) :
    PowerSeries.coeff N (clsPS 0 ^ a * clsPS 1 ^ t) =
      if t ≤ N then 2 ^ t * ((if N - t = 0 then 1 else 0) + 2 * (a : ℤ) * (if N - t = 4 then 1 else 0) +
        2 * a * (a - 1) * (if N - t = 8 then 1 else 0)) else 0 := by
  obtain ⟨R, hR⟩ := clsPS_zero_pow_dvd a
  obtain ⟨S, hS⟩ := clsPS_one_dvd.trans (sub_dvd_pow_sub_pow (clsPS 1) (2 * PowerSeries.X) t)
  have hd : (PowerSeries.X : PowerSeries ℤ) ^ 9 ∣ clsPS 0 ^ a * clsPS 1 ^ t -
      PowerSeries.C (2 ^ t : ℤ) * ((1 + PowerSeries.C (2 * a : ℤ) * PowerSeries.X ^ 4 +
        PowerSeries.C (2 * a * (a - 1) : ℤ) * PowerSeries.X ^ 8) * PowerSeries.X ^ t) := by
    refine ⟨R * clsPS 1 ^ t + (1 + PowerSeries.C (2 * a : ℤ) * PowerSeries.X ^ 4 +
        PowerSeries.C (2 * a * (a - 1) : ℤ) * PowerSeries.X ^ 8) * S, ?_⟩
    have hC : (2 * PowerSeries.X : PowerSeries ℤ) ^ t = PowerSeries.C (2 ^ t : ℤ) * PowerSeries.X ^ t := by
      rw [mul_pow, map_pow, map_ofNat]
    rw [hC] at hS
    linear_combination clsPS 1 ^ t * hR + (1 + PowerSeries.C (2 * a : ℤ) * PowerSeries.X ^ 4 +
      PowerSeries.C (2 * a * (a - 1) : ℤ) * PowerSeries.X ^ 8) * hS
  have h := PowerSeries.X_pow_dvd_iff.1 hd N hN
  rw [map_sub, sub_eq_zero] at h
  rw [h, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', mul_ite, mul_zero, map_add, map_add,
    PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
    PowerSeries.coeff_X_pow]

theorem wcount_zero {gen : Matrix (Fin k) (Fin n) (ZMod 2)} (hinj : Function.Injective fun v => v ᵥ* gen) :
    wcount gen 0 = 1 := by
  rw [wcount, Finset.card_eq_one]
  refine ⟨0, Finset.ext fun v => ?_⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨-, h⟩
    exact hinj (by simpa using eq_zero_of_wt _ h)
  · rintro rfl
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [zero_vecMul]
    simp [wt]

theorem wcount_eq_zero_of_not_dvd {gen : Matrix (Fin k) (Fin n) (ZMod 2)} (hd : ∀ w ∈ rowCode gen, 4 ∣ wt w) {t : ℕ}
    (ht : ¬ 4 ∣ t) : wcount gen t = 0 := by
  rw [wcount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro v - rfl
  exact ht (hd _ ⟨v, rfl⟩)

theorem wcount_eq_zero_of_lt (gen : Matrix (Fin k) (Fin n) (ZMod 2)) {t : ℕ} (ht : n < t) : wcount gen t = 0 := by
  rw [wcount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro v - rfl
  exact absurd (wt_le _) (not_le.2 ht)

theorem coeff_wEnum_cls (gen : Matrix (Fin k) (Fin n) (ZMod 2)) {N : ℕ} (hN : N < 9) :
    PowerSeries.coeff N (wEnum gen (clsPS 0) (clsPS 1)) =
      ∑ t ∈ Finset.range 9, (wcount gen t : ℤ) * PowerSeries.coeff N (clsPS 0 ^ (n - t) * clsPS 1 ^ t) := by
  have hterm : ∀ t, PowerSeries.coeff N ((wcount gen t : PowerSeries ℤ) * (clsPS 0 ^ (n - t) * clsPS 1 ^ t)) =
      (wcount gen t : ℤ) * PowerSeries.coeff N (clsPS 0 ^ (n - t) * clsPS 1 ^ t) := by
    intro t
    rw [← map_natCast (PowerSeries.C (R := ℤ)), PowerSeries.coeff_C_mul]
  rw [wEnum_eq_sum, map_sum]
  simp only [hterm]
  have h1 := Finset.sum_subset (Finset.range_subset_range.2 (le_max_left (n + 1) 9))
    (f := fun t => (wcount gen t : ℤ) * PowerSeries.coeff N (clsPS 0 ^ (n - t) * clsPS 1 ^ t)) (fun t _ ht => by
      rw [wcount_eq_zero_of_lt gen (by simpa using ht), Nat.cast_zero, zero_mul])
  have h2 := Finset.sum_subset (Finset.range_subset_range.2 (le_max_right (n + 1) 9))
    (f := fun t => (wcount gen t : ℤ) * PowerSeries.coeff N (clsPS 0 ^ (n - t) * clsPS 1 ^ t)) (fun t _ ht => by
      have : 9 ≤ t := by simpa using ht
      rw [coeff_clsPS_mul _ _ _ hN, if_neg (by omega), mul_zero])
  rw [h1, h2]

/-- **The roots, from the code**: `r(1) = 2n + 16 A₄` for every doubly-even code with independent generators (`±2eᵢ`, and
the 16 sign choices on each word of weight 4). -/
theorem rA_one {gen : Matrix (Fin k) (Fin n) (ZMod 2)} (hinj : Function.Injective fun v => v ᵥ* gen)
    (hd : ∀ w ∈ rowCode gen, 4 ∣ wt w) : rA gen 1 = 2 * n + 16 * wcount gen 4 := by
  have h : (rA gen 1 : ℤ) = ((2 * n + 16 * wcount gen 4 : ℕ) : ℤ) := by
    rw [rA_eq_coeff gen hinj, coeff_wEnum_cls gen (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_clsPS_mul _ _ (4 * 1) (by norm_num),
      wcount_zero hinj, wcount_eq_zero_of_not_dvd hd (show ¬ 4 ∣ 1 by norm_num),
      wcount_eq_zero_of_not_dvd hd (show ¬ 4 ∣ 2 by norm_num), wcount_eq_zero_of_not_dvd hd (show ¬ 4 ∣ 3 by norm_num)]
    norm_num
    ring
  exact_mod_cast h

/-- **The second shell, from the code**: `r(2) = 2n(n − 1) + 32(n − 4) A₄ + 256 A₈` (two coordinates `±2`; a word of weight
4 with signs and one more `±2`; a word of weight 8 with signs). -/
theorem rA_two {gen : Matrix (Fin k) (Fin n) (ZMod 2)} (hinj : Function.Injective fun v => v ᵥ* gen)
    (hd : ∀ w ∈ rowCode gen, 4 ∣ wt w) :
    rA gen 2 = 2 * n * (n - 1) + 32 * (n - 4) * wcount gen 4 + 256 * wcount gen 8 := by
  have hn : ((n * (n - 1) : ℕ) : ℤ) = n * (n - 1) := by
    cases n <;> simp
  have h : (rA gen 2 : ℤ) = ((2 * (n * (n - 1)) + 32 * (n - 4) * wcount gen 4 + 256 * wcount gen 8 : ℕ) : ℤ) := by
    rw [rA_eq_coeff gen hinj, coeff_wEnum_cls gen (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_clsPS_mul _ _ (4 * 2) (by norm_num),
      wcount_zero hinj, wcount_eq_zero_of_not_dvd hd (show ¬ 4 ∣ 1 by norm_num),
      wcount_eq_zero_of_not_dvd hd (show ¬ 4 ∣ 2 by norm_num), wcount_eq_zero_of_not_dvd hd (show ¬ 4 ∣ 3 by norm_num),
      wcount_eq_zero_of_not_dvd hd (show ¬ 4 ∣ 5 by norm_num), wcount_eq_zero_of_not_dvd hd (show ¬ 4 ∣ 6 by norm_num),
      wcount_eq_zero_of_not_dvd hd (show ¬ 4 ∣ 7 by norm_num)]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul 2, hn]
    norm_num
    ring
  rw [mul_assoc 2 n]
  exact_mod_cast h

end Shells

/-! ## 4. The theta function: `Θ_L(τ) = W_C(θ₃(2τ), θ₂(2τ))` -/

section Theta

open Complex RH.E8Modular
open scoped Real MatrixGroups ModularForm

variable {n k : ℕ}

/-- The theta function of Construction A for the form `½ x · y`: `Θ_L(τ) = Σ_{x ∈ L} e^{πiτ (½ x · x)}`. -/
noncomputable def thetaA (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (τ : ℂ) : ℂ :=
  ∑' x : latA gen, cexp (π * I * τ * ((halfDot n x x : ℚ) : ℂ))

/-- `e^{πiτ j²/2}` on the integers of class `a` mod 2, and 0 off it. -/
noncomputable def clsT (τ : ℂ) (a : ZMod 2) (j : ℤ) : ℂ :=
  if (j : ZMod 2) = a then cexp (π * I * τ * (j : ℂ) ^ 2 / 2) else 0

theorem two_mul_im_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (2 * τ).im := by
  simpa using hτ

theorem half_im_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (τ / 2).im := by
  simpa using hτ

/-- The even class sums to `θ₃(2τ)`. -/
theorem hasSum_clsT_zero {τ : ℂ} (hτ : 0 < τ.im) : HasSum (clsT τ 0) (th3 (2 * τ)) := by
  have hinj : Function.Injective fun m : ℤ => 2 * m := fun a b h => by
    simp only at h
    omega
  refine (hinj.hasSum_iff fun j hj => ?_).1 ?_
  · rw [clsT, if_neg]
    intro h
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd j 2).1 h
    exact hj ⟨m, by push_cast at hm; exact hm.symm⟩
  · refine (hasSum_jacobiTheta₂_term 0 (two_mul_im_pos hτ)).congr_fun fun m => ?_
    have h2 : ((2 * m : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨m, by push_cast; ring⟩
    rw [Function.comp_apply, clsT, if_pos h2, jacobiTheta₂_term]
    congr 1
    push_cast
    ring

/-- The odd class sums to `θ₂(2τ)`. -/
theorem hasSum_clsT_one {τ : ℂ} (hτ : 0 < τ.im) : HasSum (clsT τ 1) (th2 (2 * τ)) := by
  have hinj : Function.Injective fun m : ℤ => 2 * m + 1 := fun a b h => by
    simp only at h
    omega
  refine (hinj.hasSum_iff fun j hj => ?_).1 ?_
  · rw [clsT, if_neg]
    intro h
    have h' : ((j - 1 : ℤ) : ZMod 2) = 0 := by
      push_cast
      rw [h, sub_self]
    obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h'
    exact hj ⟨m, by push_cast at hm; simp only; omega⟩
  · refine ((hasSum_jacobiTheta₂_term (2 * τ / 2) (two_mul_im_pos hτ)).mul_left
      (cexp (π * I * (2 * τ) / 4))).congr_fun fun m => ?_
    have h2 : ((2 * m + 1 : ℤ) : ZMod 2) = 1 := by
      have : ((2 * m : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨m, by push_cast; ring⟩
      rw [Int.cast_add, this, zero_add, Int.cast_one]
    rw [Function.comp_apply, clsT, if_pos h2, jacobiTheta₂_term, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- The two sums, in one name. -/
noncomputable def clsTh (τ : ℂ) (a : ZMod 2) : ℂ := if a = 0 then th3 (2 * τ) else th2 (2 * τ)

theorem hasSum_clsT {τ : ℂ} (hτ : 0 < τ.im) (a : ZMod 2) : HasSum (clsT τ a) (clsTh τ a) := by
  rcases zmod2_cases a with rfl | rfl
  · exact hasSum_clsT_zero hτ
  · exact hasSum_clsT_one hτ

/-- One coset: the product of the class terms is the exponential on the coset of `w`, and 0 off it. -/
theorem prod_clsT (τ : ℂ) (w : Fin n → ZMod 2) (y : Fin n → ℤ) :
    ∏ i, clsT τ (w i) (y i) = if redN n y = w then cexp (π * I * τ * ((y ⬝ᵥ y : ℤ) : ℂ) / 2) else 0 := by
  split_ifs with h
  · have hi : ∀ i, clsT τ (w i) (y i) = cexp (π * I * τ * (y i : ℂ) ^ 2 / 2) := fun i => by
      rw [clsT, if_pos (congrFun h i)]
    simp only [hi]
    rw [← Complex.exp_sum]
    congr 1
    rw [dotProduct]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  · obtain ⟨i, hi⟩ : ∃ i, redN n y i ≠ w i := by
      by_contra hne
      push Not at hne
      exact h (funext hne)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- **The theta map (Broué–Enguehard).** For independent generators and `τ` in the upper half plane, the lattice sum of
Construction A converges to the weight enumerator at Jacobi's thetas: `Θ_L(τ) = W_C(θ₃(2τ), θ₂(2τ))`. -/
theorem hasSum_constrA (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (hinj : Function.Injective fun v => v ᵥ* gen) {τ : ℂ}
    (hτ : 0 < τ.im) : HasSum (fun y : constrA gen => cexp (π * I * τ * (((y : Fin n → ℤ) ⬝ᵥ (y : Fin n → ℤ) : ℤ) : ℂ) / 2))
      (wEnum gen (th3 (2 * τ)) (th2 (2 * τ))) := by
  classical
  have h1 : ∀ v : Fin k → ZMod 2, HasSum (fun y : Fin n → ℤ => ∏ i, clsT τ ((v ᵥ* gen) i) (y i))
      (∏ i, clsTh τ ((v ᵥ* gen) i)) := by
    intro v
    have h := (RH.E8Harmonic.hasSum_prod_pi (fun i => clsT τ ((v ᵥ* gen) i)) fun i =>
      (hasSum_clsT hτ _).summable.norm).2
    simpa only [(hasSum_clsT hτ _).tsum_eq] using h
  have h2 := hasSum_sum (s := Finset.univ) fun v _ => h1 v
  have h3 : HasSum ((constrA gen : Set (Fin n → ℤ)).indicator
      fun y => cexp (π * I * τ * ((y ⬝ᵥ y : ℤ) : ℂ) / 2)) (wEnum gen (th3 (2 * τ)) (th2 (2 * τ))) := by
    refine h2.congr_fun fun y => ?_
    simp only [prod_clsT]
    by_cases hy : y ∈ constrA gen
    · rw [Set.indicator_of_mem (show y ∈ (constrA gen : Set (Fin n → ℤ)) from hy)]
      obtain ⟨v, hv⟩ := hy
      rw [Finset.sum_eq_single v, if_pos hv.symm]
      · intro v' _ hne
        exact if_neg fun h => hne (hinj (h.symm.trans hv.symm))
      · exact fun h => absurd (Finset.mem_univ v) h
    · rw [Set.indicator_of_notMem (show y ∉ (constrA gen : Set (Fin n → ℤ)) from hy)]
      exact (Finset.sum_eq_zero fun v _ => if_neg fun h => hy ⟨v, h.symm⟩).symm
  exact hasSum_subtype_iff_indicator.2 h3

/-- `constrA gen` and `latA gen` as the index of the sum. -/
noncomputable def latEquiv (gen : Matrix (Fin k) (Fin n) (ZMod 2)) : constrA gen ≃ latA gen :=
  ((constrA gen).equivMapOfInjective (RH.D16Rung.toQ n) toQ_injective).toEquiv

theorem latEquiv_coe (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (y : constrA gen) :
    (latEquiv gen y : Fin n → ℚ) = RH.D16Rung.toQ n y := rfl

theorem latEquiv_exp (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (τ : ℂ) (y : constrA gen) :
    cexp (π * I * τ * ((halfDot n (latEquiv gen y) (latEquiv gen y) : ℚ) : ℂ)) =
      cexp (π * I * τ * (((y : Fin n → ℤ) ⬝ᵥ (y : Fin n → ℤ) : ℤ) : ℂ) / 2) := by
  rw [latEquiv_coe, halfDot_toQ]
  congr 1
  push_cast
  ring

theorem hasSum_thetaA (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (hinj : Function.Injective fun v => v ᵥ* gen) {τ : ℂ}
    (hτ : 0 < τ.im) : HasSum (fun x : latA gen => cexp (π * I * τ * ((halfDot n x x : ℚ) : ℂ)))
      (wEnum gen (th3 (2 * τ)) (th2 (2 * τ))) := by
  rw [← (latEquiv gen).hasSum_iff]
  exact (hasSum_constrA gen hinj hτ).congr_fun fun y => latEquiv_exp gen τ y

/-- **`Θ_L(τ) = W_C(θ₃(2τ), θ₂(2τ))`**, the statement `RH.CodeLadder` cites as Broué–Enguehard's. -/
theorem thetaA_eq_wEnum (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (hinj : Function.Injective fun v => v ᵥ* gen) {τ : ℂ}
    (hτ : 0 < τ.im) : thetaA gen τ = wEnum gen (th3 (2 * τ)) (th2 (2 * τ)) :=
  (hasSum_thetaA gen hinj hτ).tsum_eq

/-- **The `q`-expansion of `Θ_L` is the series of shell counts**, for every doubly-even code. -/
theorem hasSum_thetaA_q (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (hinj : Function.Injective fun v => v ᵥ* gen)
    (hd : ∀ w ∈ rowCode gen, 4 ∣ wt w) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun m : ℕ => (rA gen m : ℂ) • Function.Periodic.qParam 1 τ ^ m) (thetaA gen τ) := by
  let f : constrA gen → ℕ := fun y => (((y : Fin n → ℤ) ⬝ᵥ (y : Fin n → ℤ)) / 4).toNat
  have hf : ∀ y : constrA gen, (y : Fin n → ℤ) ⬝ᵥ (y : Fin n → ℤ) = 4 * (f y : ℤ) := by
    intro y
    have h4 := constrA_even_of_doublyEven gen hd y.2
    have h0 : 0 ≤ (y : Fin n → ℤ) ⬝ᵥ (y : Fin n → ℤ) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    show _ = 4 * ((((y : Fin n → ℤ) ⬝ᵥ (y : Fin n → ℤ)) / 4).toNat : ℤ)
    omega
  have h := hasSum_constrA gen hinj hτ
  rw [← thetaA_eq_wEnum gen hinj hτ] at h
  have h' : HasSum (fun y : constrA gen => (fun m : ℕ => Function.Periodic.qParam 1 τ ^ m) (f y)) (thetaA gen τ) := by
    refine h.congr_fun fun y => ?_
    simp only [Function.Periodic.qParam]
    rw [hf y, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine (RH.CascadeBridge.D16Rung.hasSum_fibre_gen f _ h').congr_fun fun m => ?_
  rw [smul_eq_mul]
  congr 2
  rw [rA_eq_int, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ⟨fun y => ⟨⟨y.1, y.2.1⟩, ?_⟩, fun y => ⟨y.1.1, y.1.2, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · have h1 := hf ⟨y.1, y.2.1⟩
    have h2 := y.2.2
    show f _ = m
    simp only at h1
    omega
  · have h1 := hf y.1
    have h2 : f y.1 = m := y.2
    rw [h1, h2]

/-! ## 5. MacWilliams, and the theta function of a self-dual code as a modular form -/

/-- A doubly-even self-dual (Type II) code of length `8l`, by independent generators. -/
structure TypeII (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (l : ℕ) : Prop where
  orth : gen * genᵀ = 0
  rinv : ∃ R : Matrix (Fin n) (Fin k) (ZMod 2), gen * R = 1
  len : n = 8 * l
  dim : k = 4 * l
  rows : ∀ i, 4 ∣ wt (gen i)

namespace TypeII

variable {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {l : ℕ}

theorem inj (h : TypeII gen l) : Function.Injective fun v => v ᵥ* gen := by
  obtain ⟨R, hR⟩ := h.rinv
  exact vecMul_injective gen R hR

theorem dbl (h : TypeII gen l) : ∀ w ∈ rowCode gen, 4 ∣ wt w := fun _ hw => doublyEven_of_rows gen h.orth h.rows hw

theorem ker (h : TypeII gen l) : rowCode gen = LinearMap.ker (Matrix.mulVecLin gen) := by
  obtain ⟨R, hR⟩ := h.rinv
  exact rowCode_eq_ker gen R h.orth hR (by rw [h.len, h.dim]; ring)

end TypeII

/-- The sign character of `ZMod 2`. -/
def sgC (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

theorem sgC_add (a b : ZMod 2) : sgC (a + b) = sgC a * sgC b := by
  have h : (1 : ZMod 2) + 1 = 0 := rfl
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp [sgC, h]

theorem sgC_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) : sgC (∑ i ∈ s, f i) = ∏ i ∈ s, sgC (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgC]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, sgC_add, ih]

/-- The character sum over `𝔽₂ᵏ`. -/
theorem sum_sgC (u : Fin k → ZMod 2) : ∑ v : Fin k → ZMod 2, sgC (v ⬝ᵥ u) = if u = 0 then 2 ^ k else 0 := by
  split_ifs with h
  · subst h
    simp [sgC]
  · obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra hne
      push Not at hne
      exact h (funext hne)
    have hi1 : u i = 1 := (zmod2_cases (u i)).resolve_left hi
    have hs : ∑ v : Fin k → ZMod 2, sgC (v ⬝ᵥ u) = ∑ v : Fin k → ZMod 2, sgC ((v + Pi.single i 1) ⬝ᵥ u) :=
      (Fintype.sum_equiv (Equiv.addRight (Pi.single i 1)) _ _ fun v => rfl).symm
    have h1 : ∀ v : Fin k → ZMod 2, sgC ((v + Pi.single i 1) ⬝ᵥ u) = -sgC (v ⬝ᵥ u) := by
      intro v
      rw [add_dotProduct, single_dotProduct, hi1, mul_one, sgC_add]
      simp [sgC]
    simp only [h1, Finset.sum_neg_distrib] at hs
    linear_combination hs / 2

/-- **MacWilliams for a self-dual code**: `W(x + y, x − y) = 2^k W(x, y)`. -/
theorem macwilliams_selfDual {gen : Matrix (Fin k) (Fin n) (ZMod 2)} (hinj : Function.Injective fun v => v ᵥ* gen)
    (hker : rowCode gen = LinearMap.ker (Matrix.mulVecLin gen)) (x y : ℂ) :
    wEnum gen (x + y) (x - y) = 2 ^ k * wEnum gen x y := by
  classical
  let g : ZMod 2 → ℂ := fun b => if b = 0 then x else y
  have h1 : ∀ a : ZMod 2, (if a = 0 then x + y else x - y) = ∑ b : ZMod 2, sgC (a * b) * g b := by
    intro a
    have : ∑ b : ZMod 2, sgC (a * b) * g b = sgC (a * 0) * g 0 + sgC (a * 1) * g 1 := Fin.sum_univ_two _
    rw [this]
    rcases zmod2_cases a with rfl | rfl
    · simp [sgC, g]
    · simp [sgC, g]
      ring
  have h2 : ∀ v : Fin k → ZMod 2, (∏ i, if (v ᵥ* gen) i = 0 then x + y else x - y) =
      ∑ u : Fin n → ZMod 2, sgC (v ⬝ᵥ (gen *ᵥ u)) * ∏ i, g (u i) := by
    intro v
    simp only [h1]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.prod_mul_distrib, ← sgC_sum, Matrix.dotProduct_mulVec]
    rfl
  rw [wEnum]
  simp only [h2]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, sum_sgC, ite_mul, zero_mul]
  rw [← Finset.sum_filter, wEnum, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun v _ => v ᵥ* gen) (fun v _ => ?_) (fun v _ v' _ h => hinj h) (fun u hu => ?_)
    fun v _ => rfl
  · rw [Finset.mem_filter]
    have : v ᵥ* gen ∈ rowCode gen := ⟨v, rfl⟩
    rw [hker] at this
    exact ⟨Finset.mem_univ _, this⟩
  · have : u ∈ LinearMap.ker (Matrix.mulVecLin gen) := (Finset.mem_filter.1 hu).2
    rw [← hker] at this
    obtain ⟨v, hv⟩ := this
    exact ⟨v, Finset.mem_univ _, hv⟩

theorem wEnum_smul (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (c x y : ℂ) :
    wEnum gen (c * x) (c * y) = c ^ n * wEnum gen x y := by
  rw [wEnum, wEnum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have : ∀ i, (if (v ᵥ* gen) i = 0 then c * x else c * y) = c * if (v ᵥ* gen) i = 0 then x else y := fun i => by
    split_ifs <;> rfl
  simp only [this]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `θ₃(τ/2) = θ₃(2τ) + θ₂(2τ)`: the integers are the even and the odd ones. -/
theorem th3_half {τ : ℂ} (hτ : 0 < τ.im) : th3 (τ / 2) = th3 (2 * τ) + th2 (2 * τ) := by
  refine (hasSum_jacobiTheta₂_term 0 (half_im_pos hτ)).unique
    (((hasSum_clsT_zero hτ).add (hasSum_clsT_one hτ)).congr_fun fun j => ?_)
  rw [jacobiTheta₂_term, clsT, clsT]
  rcases zmod2_cases (j : ZMod 2) with h | h
  · rw [if_pos h, if_neg (by rw [h]; decide), add_zero]
    congr 1
    ring
  · rw [if_neg (by rw [h]; decide), if_pos h, zero_add]
    congr 1
    ring

/-- `θ₄(τ/2) = θ₃(2τ) − θ₂(2τ)`. -/
theorem th4_half {τ : ℂ} (hτ : 0 < τ.im) : th4 (τ / 2) = th3 (2 * τ) - th2 (2 * τ) := by
  refine (hasSum_jacobiTheta₂_term (1 / 2) (half_im_pos hτ)).unique
    (((hasSum_clsT_zero hτ).sub (hasSum_clsT_one hτ)).congr_fun fun j => ?_)
  rw [jacobiTheta₂_term, clsT, clsT, show 2 * (π : ℂ) * I * j * (1 / 2) + π * I * (j : ℂ) ^ 2 * (τ / 2) =
    π * I * j + π * I * τ * (j : ℂ) ^ 2 / 2 by ring, Complex.exp_add, exp_pi_I_int]
  rcases zmod2_cases (j : ZMod 2) with h | h
  · rw [if_pos ((ZMod.intCast_zmod_eq_zero_iff_dvd j 2).1 h |> fun ⟨m, hm⟩ => ⟨m, by push_cast at hm; omega⟩), if_pos h,
      if_neg (by rw [h]; decide), one_mul, sub_zero]
  · have hne : ¬ (j : ZMod 2) = 0 := by rw [h]; decide
    rw [if_neg fun he => hne ((ZMod.intCast_zmod_eq_zero_iff_dvd j 2).2 (by exact_mod_cast he.two_dvd)), if_neg hne,
      if_pos h]
    ring

/-- **The `S` law**: `Θ_L(−1/τ) = τ^{4l} Θ_L(τ)` for a Type II code of length `8l`. -/
theorem thetaA_S {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {l : ℕ} (h : TypeII gen l) {τ : ℂ} (hτ : 0 < τ.im) :
    thetaA gen (-1 / τ) = τ ^ (4 * l) * thetaA gen τ := by
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  have hτ2 : τ / 2 ≠ 0 := div_ne_zero hτ0 two_ne_zero
  have e : 2 * (-1 / τ) = -1 / (τ / 2) := by field_simp
  rw [thetaA_eq_wEnum gen h.inj (RH.E8Harmonic.im_neg_inv_pos hτ), thetaA_eq_wEnum gen h.inj hτ, e, th3_S hτ2,
    th2_S hτ2, th3_half hτ, th4_half hτ, wEnum_smul, macwilliams_selfDual h.inj h.ker, ← mul_assoc]
  congr 1
  rw [h.len, pow_mul, cpow_half_pow_eight, h.dim, pow_mul 2, ← mul_pow, pow_mul τ]
  congr 1
  rw [mul_pow, neg_pow, I_pow_four]
  ring

/-- **The `T` law**: `Θ_L(τ + 1) = Θ_L(τ)` for a doubly-even code. -/
theorem thetaA_T {gen : Matrix (Fin k) (Fin n) (ZMod 2)} (hinj : Function.Injective fun v => v ᵥ* gen)
    (hd : ∀ w ∈ rowCode gen, 4 ∣ wt w) {τ : ℂ} (hτ : 0 < τ.im) : thetaA gen (τ + 1) = thetaA gen τ := by
  have h1 := hasSum_thetaA_q gen hinj hd (τ := τ + 1) (by simpa using hτ)
  have hq : Function.Periodic.qParam 1 (τ + 1) = Function.Periodic.qParam 1 τ := by
    simpa using Function.Periodic.qParam_periodic 1 τ
  rw [hq] at h1
  exact h1.unique (hasSum_thetaA_q gen hinj hd hτ)

/-- `Θ_L` on the upper half plane. -/
noncomputable def thetaAH (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (τ : UpperHalfPlane) : ℂ := thetaA gen τ

theorem thetaAH_slash_T {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {l : ℕ} (h : TypeII gen l) (w : ℤ) :
    thetaAH gen ∣[w] ModularGroup.T = thetaAH gen := by
  funext τ
  rw [ModularForm.slash_action_eq'_iff, thetaAH, thetaAH, UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
  have h10 : ((ModularGroup.T 1 0 : ℤ) : ℂ) = 0 := by simp [ModularGroup.T]
  have h11 : ((ModularGroup.T 1 1 : ℤ) : ℂ) = 1 := by simp [ModularGroup.T]
  rw [h10, h11]
  push_cast
  rw [add_comm, thetaA_T h.inj h.dbl τ.im_pos]
  simp

theorem thetaAH_slash_S {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {l : ℕ} (h : TypeII gen l) {w : ℤ} (hw : w = 4 * l) :
    thetaAH gen ∣[w] ModularGroup.S = thetaAH gen := by
  funext τ
  rw [ModularForm.slash_action_eq'_iff, thetaAH, thetaAH, UpperHalfPlane.modular_S_smul, UpperHalfPlane.coe_mk]
  have h10 : ((ModularGroup.S 1 0 : ℤ) : ℂ) = 1 := by simp [ModularGroup.S]
  have h11 : ((ModularGroup.S 1 1 : ℤ) : ℂ) = 0 := by simp [ModularGroup.S]
  rw [h10, h11, show (-(τ : ℂ))⁻¹ = -1 / τ by rw [inv_neg, neg_div, one_div], thetaA_S h τ.im_pos, hw, one_mul, add_zero]
  norm_cast

theorem thetaAH_slash {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {l : ℕ} (h : TypeII gen l) {w : ℤ} (hw : w = 4 * l)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : thetaAH gen ∣[w] γ = thetaAH gen :=
  SlashInvariantForm.slash_action_generators_SL2Z (thetaAH_slash_S h hw) (thetaAH_slash_T h w) γ

theorem differentiableAt_wEnum (gen : Matrix (Fin k) (Fin n) (ZMod 2)) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (fun t => wEnum gen (th3 (2 * t)) (th2 (2 * t))) τ := by
  have h2τ := two_mul_im_pos hτ
  have hd : DifferentiableAt ℂ (fun t : ℂ => 2 * t) τ := by fun_prop
  have h3 : DifferentiableAt ℂ (fun t => th3 (2 * t)) τ :=
    DifferentiableAt.comp (g := th3) τ (differentiableAt_jacobiTheta₂_snd 0 h2τ) hd
  have hJ : DifferentiableAt ℂ (fun t : ℂ => jacobiTheta₂ (2 * t / 2) (2 * t)) τ := by
    have hp : DifferentiableAt ℂ (fun t : ℂ => (2 * t / 2, 2 * t)) τ := by fun_prop
    exact DifferentiableAt.comp (g := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2) (f := fun t : ℂ => (2 * t / 2, 2 * t)) τ
      (hasFDerivAt_jacobiTheta₂ (2 * τ / 2) h2τ).differentiableAt hp
  have h2 : DifferentiableAt ℂ (fun t => th2 (2 * t)) τ :=
    (by fun_prop : DifferentiableAt ℂ (fun t : ℂ => cexp (π * I * (2 * t) / 4)) τ).mul hJ
  simp only [wEnum_eq_sum]
  exact DifferentiableAt.fun_sum fun t _ => ((h3.pow _).mul (h2.pow _)).const_mul _

/-- **The theta function of every Type II code is a modular form**: for a doubly-even self-dual code of length `8l`,
`Θ_L` is a modular form of weight `4l` for `SL₂(ℤ)`. -/
noncomputable def thetaMF {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {l : ℕ} (h : TypeII gen l) {w : ℤ} (hw : w = 4 * l) :
    ModularForm 𝒮ℒ w where
  toFun := thetaAH gen
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact thetaAH_slash h hw A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine DifferentiableOn.congr (f := fun t => wEnum gen (th3 (2 * t)) (th2 (2 * t)))
      (fun z hz => (differentiableAt_wEnum gen hz).differentiableWithinAt) fun z hz => ?_
    rw [← thetaA_eq_wEnum gen h.inj hz]
    simp [thetaAH, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [thetaAH_slash h hw γ]
    exact UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos
      fun τ => hasSum_thetaA_q gen h.inj h.dbl τ.im_pos

theorem thetaMF_apply {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {l : ℕ} (h : TypeII gen l) {w : ℤ} (hw : w = 4 * l)
    (τ : UpperHalfPlane) : thetaMF h hw τ = thetaA gen τ := rfl

/-- Its `q`-expansion coefficients are the shell counts. -/
theorem thetaMF_coeff {gen : Matrix (Fin k) (Fin n) (ZMod 2)} {l : ℕ} (h : TypeII gen l) {w : ℤ} (hw : w = 4 * l)
    (m : ℕ) : (UpperHalfPlane.qExpansion 1 (thetaMF h hw)).coeff m = (rA gen m : ℂ) :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL (f := thetaMF h hw)
    (fun τ => hasSum_thetaA_q gen h.inj h.dbl τ.im_pos) m).symm

end Theta

end RH.PlaneJoins
