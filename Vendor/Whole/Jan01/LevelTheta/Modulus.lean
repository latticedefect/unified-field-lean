import Vendor.Whole.Jan01.LevelTheta.Collapse
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The modulus of the lattice Gauss sum, by orthogonality

Tom, 2027-01-01: "Go on" (the level-`N` theta build, `dag/plans/2027-01-01_level_N_theta_plan.md`, G3, the modulus).

* **`sum_fin_char`**: `∑_{j < c} e^{2πijt/c} = c` if `c ∣ t`, else `0` (Mathlib's `geom_sum_eq`).
* **`sum_char_L`**: for `v` with `⟨L, v⟩ ⊆ ℤ`, `∑_{x ∈ L/cL} e^{2πi⟨x, v⟩/c} = c^r` if `⟨L, v⟩ ⊆ cℤ`, else `0`
  (`r` the rank): the sum factors over a basis.
* **`gauss_modulus`**: for `L` even and integral, `ad − bc = 1`, and the level dividing `c`,
  `|G_c(a, 0)|² = c^r · #{x ∈ L/cL : x/c ∈ L*}`. Writing `x = y + z`, `|G|² = ∑_z e^{πi(a/c)|z|²} ∑_y e^{2πia⟨y,z⟩/c}`;
  the inner sum is `c^r` exactly when `z/c ∈ L*` (`a` is prime to `c`), and there `e^{πi(a/c)|z|²} = 1` by the level.
  The count is `|L*/L|` (`z ↦ z/c`), so `|G_c(a, 0)|² = c^r |L*/L|`.
-/

set_option autoImplicit false

open Complex MeasureTheory Module
open SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify

namespace RH.LevelTheta

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- `∑_{j < c} e^{2πijt/c} = c` if `c ∣ t`, else `0`. -/
theorem sum_fin_char (c : ℕ) [NeZero c] (t : ℤ) :
    ∑ j : Fin c, cexp (2 * Real.pi * I * (((j : ℕ) : ℂ) * t / c)) = if (c : ℤ) ∣ t then (c : ℂ) else 0 := by
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  set ζ := cexp (2 * Real.pi * I * ((t : ℂ) / c)) with hζ
  have hterm : ∀ j : ℕ, cexp (2 * Real.pi * I * ((j : ℂ) * t / c)) = ζ ^ j := fun j => by
    rw [hζ, ← Complex.exp_nat_mul]; congr 1; ring
  rw [Fin.sum_univ_eq_sum_range (fun j => cexp (2 * Real.pi * I * ((j : ℂ) * t / c))) c]
  simp only [hterm]
  split_ifs with h
  · obtain ⟨s, rfl⟩ := h
    have : ζ = 1 := by
      rw [hζ, show ((((c : ℤ) * s : ℤ) : ℂ) / c) = (s : ℂ) by push_cast; field_simp]
      exact exp_two_pi_int s
    simp [this]
  · have h1 : ζ ≠ 1 := by
      intro h1
      obtain ⟨k, hk⟩ := exp_two_pi_eq_one (t := (t : ℝ) / c) (by rw [← h1, hζ]; push_cast; rfl)
      apply h
      refine ⟨k, ?_⟩
      have : (t : ℝ) = c * k := by field_simp at hk; linarith
      exact_mod_cast this
    rw [geom_sum_eq h1]
    have : ζ ^ c = 1 := by
      rw [hζ, ← Complex.exp_nat_mul, show (c : ℂ) * (2 * Real.pi * I * (t / c)) = 2 * Real.pi * I * t by
        field_simp]
      exact exp_two_pi_int t
    simp [this]

/-- The inner product against `v` in the coordinates of the basis. -/
theorem inner_basis (L : Submodule ℤ ℝⁿ) [Module.Free ℤ L] [Module.Finite ℤ L] (v : ℝⁿ)
    (t : Module.Free.ChooseBasisIndex ℤ L → ℤ) (ht : ∀ i, inner ℝ ((bas L i : L) : ℝⁿ) v = t i) (ℓ : L) :
    inner ℝ (ℓ : ℝⁿ) v = ∑ i, ((bas L).repr ℓ i : ℝ) * t i := by
  conv_lhs => rw [← (bas L).sum_repr ℓ]
  rw [Submodule.coe_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, ht i]

/-- **Orthogonality on `L/cL`**: `∑_x e^{2πi⟨x, v⟩/c} = c^r` if `⟨L, v⟩ ⊆ cℤ`, else `0`, for `⟨L, v⟩ ⊆ ℤ`. -/
theorem sum_char_L (L : Submodule ℤ ℝⁿ) [Module.Free ℤ L] [Module.Finite ℤ L] (c : ℕ) [NeZero c] (v : ℝⁿ)
    (hv : ∀ ℓ : L, ∃ k : ℤ, inner ℝ (ℓ : ℝⁿ) v = k) [Decidable (∀ ℓ : L, ∃ k : ℤ, inner ℝ (ℓ : ℝⁿ) v = c * k)] :
    ∑ k : Module.Free.ChooseBasisIndex ℤ L → Fin c,
        cexp (2 * Real.pi * I * ((inner ℝ ((rep L c k : L) : ℝⁿ) v : ℝ) : ℂ) / c) =
      if (∀ ℓ : L, ∃ k : ℤ, inner ℝ (ℓ : ℝⁿ) v = c * k) then
        (c : ℂ) ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ L) else 0 := by
  classical
  choose t ht using fun i => hv (bas L i)
  have hrep : ∀ k : Module.Free.ChooseBasisIndex ℤ L → Fin c,
      inner ℝ ((rep L c k : L) : ℝⁿ) v = ∑ i, ((k i : ℕ) : ℝ) * t i := fun k => by
    simp only [rep, Submodule.coe_sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left, ht i]
    simp
  have hterm : ∀ k : Module.Free.ChooseBasisIndex ℤ L → Fin c,
      cexp (2 * Real.pi * I * ((inner ℝ ((rep L c k : L) : ℝⁿ) v : ℝ) : ℂ) / c) =
        ∏ i, cexp (2 * Real.pi * I * ((((k i : Fin c) : ℕ) : ℂ) * t i / c)) := fun k => by
    rw [hrep k, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [hterm]
  rw [← Fintype.prod_sum (fun i (j : Fin c) => cexp (2 * Real.pi * I * (((j : ℕ) : ℂ) * t i / c)))]
  simp only [sum_fin_char]
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, true_implies, Finset.prod_const, Finset.card_univ]
  have hiff : (∀ i, (c : ℤ) ∣ t i) ↔ ∀ ℓ : L, ∃ k : ℤ, inner ℝ (ℓ : ℝⁿ) v = c * k := by
    constructor
    · intro h ℓ
      choose s hs using h
      refine ⟨∑ i, (bas L).repr ℓ i * s i, ?_⟩
      rw [inner_basis L v t ht ℓ]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hs i]; push_cast; ring
    · intro h i
      obtain ⟨k, hk⟩ := h (bas L i)
      refine ⟨k, ?_⟩
      rw [ht i] at hk
      exact_mod_cast hk
  by_cases hC : ∀ ℓ : L, ∃ k : ℤ, inner ℝ (ℓ : ℝⁿ) v = c * k
  · rw [if_pos (hiff.2 hC), if_pos hC]
  · rw [if_neg (fun h => hC (hiff.1 h)), if_neg hC]

/-- **The modulus of the Gauss sum**: `|G_c(a, 0)|² = c^r · #{x ∈ L/cL : ⟨L, x⟩ ⊆ cℤ}`, for `L` even and integral,
`ad − bc = 1`, and the level dividing `c`. -/
theorem gauss_modulus (L : Submodule ℤ ℝⁿ) [Module.Free ℤ L] [Module.Finite ℤ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    (c : ℕ) [NeZero c] (a b d : ℤ) (hdet : a * d - b * c = 1)
    (hlev : ∀ w ∈ DualLattice L, (c : ℝ) • w ∈ L ∧ ∃ k : ℤ, (c : ℝ) * ‖w‖ ^ 2 = 2 * k)
    [DecidablePred fun k : Module.Free.ChooseBasisIndex ℤ L → Fin c =>
      ∀ ℓ : L, ∃ j : ℤ, inner ℝ (ℓ : ℝⁿ) ((rep L c k : L) : ℝⁿ) = c * j] :
    gaussSumL L c a 0 * (starRingEnd ℂ) (gaussSumL L c a 0) =
      (c : ℂ) ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ L) *
        ((Finset.univ.filter fun k : Module.Free.ChooseBasisIndex ℤ L → Fin c =>
          ∀ ℓ : L, ∃ j : ℤ, inner ℝ (ℓ : ℝⁿ) ((rep L c k : L) : ℝⁿ) = c * j).card : ℂ) := by
  classical
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  set q : ℝⁿ → ℂ := fun x => cexp ((Real.pi : ℂ) * I * ((a : ℂ) / c) * ((‖x‖ ^ 2 : ℝ) : ℂ)) with hqdef
  have hq : ∀ x : ℝⁿ, gaussTerm c a 0 x = q x := fun x => by simp [gaussTerm, q]
  have hG : gaussSumL L c a 0 = ∑ k, q ((rep L c k : L) : ℝⁿ) := by rw [gaussSumL_eq]; simp only [hq]
  have h0 : ∀ ℓ : L, ∃ k : ℤ, inner ℝ (ℓ : ℝⁿ) (0 : ℝⁿ) = k := fun ℓ => ⟨0, by simp⟩
  have hcos : ∀ x ℓ : L, q ((x + (c : ℤ) • ℓ : L) : ℝⁿ) = q (x : ℝⁿ) := fun x ℓ => by
    rw [← hq, ← hq]; exact gaussTerm_coset L hint hev c a 0 h0 x ℓ
  have hpair : ∀ x y : ℝⁿ, q (x + y) * (starRingEnd ℂ) (q y) =
      q x * cexp (2 * Real.pi * I * ((inner ℝ y ((a : ℝ) • x) : ℝ) : ℂ) / c) := fun x y => by
    simp only [q]
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm x y]
    simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_intCast, map_natCast]
    push_cast
    field_simp
    ring
  rw [hG, map_sum, Finset.mul_sum]
  have step : ∀ y : Module.Free.ChooseBasisIndex ℤ L → Fin c,
      (∑ x, q ((rep L c x : L) : ℝⁿ)) * (starRingEnd ℂ) (q ((rep L c y : L) : ℝⁿ)) =
        ∑ x, q ((rep L c x : L) : ℝⁿ) *
          cexp (2 * Real.pi * I * ((inner ℝ ((rep L c y : L) : ℝⁿ) ((a : ℝ) • ((rep L c x : L) : ℝⁿ)) : ℝ) : ℂ) / c) := by
    intro y
    have ht := sum_translate L c (fun x : L => q (x : ℝⁿ)) hcos (rep L c y)
    rw [← ht, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Submodule.coe_add]
    exact hpair _ _
  simp only [step]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have hv : ∀ (x : Module.Free.ChooseBasisIndex ℤ L → Fin c) (ℓ : L),
      ∃ k : ℤ, inner ℝ (ℓ : ℝⁿ) ((a : ℝ) • ((rep L c x : L) : ℝⁿ)) = k := fun x ℓ => by
    obtain ⟨k, hk⟩ := hint ℓ (rep L c x)
    exact ⟨a * k, by rw [real_inner_smul_right, hk]; push_cast; ring⟩
  have hcop : IsCoprime (c : ℤ) a := ⟨-b, d, by linear_combination hdet⟩
  rw [Finset.natCast_card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_char_L L c _ (hv x)]
  set z : ℝⁿ := ((rep L c x : L) : ℝⁿ)
  by_cases hD : ∀ ℓ : L, ∃ j : ℤ, inner ℝ (ℓ : ℝⁿ) z = c * j
  · have hC : ∀ ℓ : L, ∃ j : ℤ, inner ℝ (ℓ : ℝⁿ) ((a : ℝ) • z) = c * j := fun ℓ => by
      obtain ⟨j, hj⟩ := hD ℓ
      exact ⟨a * j, by rw [real_inner_smul_right, hj]; push_cast; ring⟩
    rw [if_pos hC, if_pos hD]
    -- `z/c ∈ L*`, so the level makes `e^{πi(a/c)|z|²} = 1`.
    have hw : (1 / (c : ℝ)) • z ∈ DualLattice L := (mem_dual_iff L _).2 fun y hy => by
      obtain ⟨j, hj⟩ := hD ⟨y, hy⟩
      refine ⟨j, ?_⟩
      rw [real_inner_smul_left, real_inner_comm, hj]; field_simp
    obtain ⟨k', hk'⟩ := (hlev _ hw).2
    have hz : ‖z‖ ^ 2 = 2 * c * k' := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hk'
      field_simp at hk'
      linear_combination hk'
    have hq1 : q z = 1 := by
      simp only [q]
      rw [hz]
      have : (Real.pi : ℂ) * I * ((a : ℂ) / c) * (((2 * c * k' : ℝ)) : ℂ) = 2 * Real.pi * I * ((a * k' : ℤ) : ℂ) := by
        push_cast; field_simp
      rw [this, exp_two_pi_int]
    rw [hq1]; ring
  · have hC : ¬ ∀ ℓ : L, ∃ j : ℤ, inner ℝ (ℓ : ℝⁿ) ((a : ℝ) • z) = c * j := fun hC => hD fun ℓ => by
      obtain ⟨m, hm⟩ := hint ℓ (rep L c x)
      obtain ⟨j, hj⟩ := hC ℓ
      rw [real_inner_smul_right] at hj
      change inner ℝ (ℓ : ℝⁿ) z = m at hm
      rw [hm] at hj
      have hdvd : (c : ℤ) ∣ m * a := ⟨j, by rw [mul_comm]; exact_mod_cast hj⟩
      obtain ⟨j', hj'⟩ := hcop.dvd_of_dvd_mul_right hdvd
      exact ⟨j', by rw [hm, hj']; push_cast; ring⟩
    rw [if_neg hC, if_neg hD]; ring

/-- **The count is `|L*/L|`**: when `cL* ⊆ L`, `x ↦ x/c` is a bijection from the classes `x ∈ L/cL` with `⟨L, x⟩ ⊆ cℤ`
onto `L*/L`. -/
theorem count_eq_disc (L : Submodule ℤ ℝⁿ) [Module.Free ℤ L] [Module.Finite ℤ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (c : ℕ) [NeZero c]
    (hlev : ∀ w ∈ DualLattice L, (c : ℝ) • w ∈ L)
    [DecidablePred fun k : Module.Free.ChooseBasisIndex ℤ L → Fin c =>
      ∀ ℓ : L, ∃ j : ℤ, inner ℝ (ℓ : ℝⁿ) ((rep L c k : L) : ℝⁿ) = c * j] :
    (Finset.univ.filter fun k : Module.Free.ChooseBasisIndex ℤ L → Fin c =>
      ∀ ℓ : L, ∃ j : ℤ, inner ℝ (ℓ : ℝⁿ) ((rep L c k : L) : ℝⁿ) = c * j).card = Nat.card (DiscriminantGroup L) := by
  classical
  have hc : (c : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne c
  set D := fun k : Module.Free.ChooseBasisIndex ℤ L → Fin c =>
    ∀ ℓ : L, ∃ j : ℤ, inner ℝ (ℓ : ℝⁿ) ((rep L c k : L) : ℝⁿ) = c * j with hDdef
  have hw : ∀ k, D k → (1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ) ∈ DualLattice L := fun k hk =>
    (mem_dual_iff L _).2 fun y hy => by
      obtain ⟨j, hj⟩ := hk ⟨y, hy⟩
      refine ⟨j, ?_⟩
      rw [real_inner_smul_left, real_inner_comm, hj]; field_simp
  let φ : {k // D k} → DiscriminantGroup L := fun k => Submodule.Quotient.mk ⟨_, hw k.1 k.2⟩
  have hinj : Function.Injective φ := by
    rintro ⟨k, hk⟩ ⟨k', hk'⟩ h
    rw [mk_eq_mk_iff_sub_mem, mem_latticeInDual_iff] at h
    simp only [Submodule.coe_sub] at h
    apply Subtype.ext
    apply rep_congr L c ⟨_, h⟩
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_smul, smul_sub, smul_smul]
    rw [mul_one_div_cancel hc, one_smul, one_smul]; abel
  have hsurj : Function.Surjective φ := by
    intro X
    induction X using Submodule.Quotient.induction_on with
    | H w =>
    have hcw : (c : ℝ) • (w : ℝⁿ) ∈ L := hlev w w.2
    obtain ⟨⟨k, μ⟩, hkμ⟩ := (cosetEquiv L c).surjective ⟨_, hcw⟩
    have hrep : ((rep L c k : L) : ℝⁿ) = (c : ℝ) • ((w : ℝⁿ) - (μ : ℝⁿ)) := by
      have := congrArg (fun z : L => (z : ℝⁿ)) hkμ
      simp only [cosetEquiv, Equiv.coe_fn_mk, Submodule.coe_add, Submodule.coe_smul_of_tower, zsmul_eq_smul] at this
      rw [smul_sub, ← this]; abel
    have hμ : (μ : ℝⁿ) ∈ DualLattice L := (mem_dual_iff L _).2 fun y hy => hint μ ⟨y, hy⟩
    have hwμ : (w : ℝⁿ) - (μ : ℝⁿ) ∈ DualLattice L := (DualLattice L).sub_mem w.2 hμ
    have hk : D k := fun ℓ => by
      obtain ⟨j, hj⟩ := (mem_dual_iff L _).1 hwμ ℓ ℓ.2
      exact ⟨j, by rw [hrep, real_inner_smul_right, real_inner_comm, hj]⟩
    refine ⟨⟨k, hk⟩, ?_⟩
    simp only [φ]
    rw [mk_eq_mk_iff_sub_mem, mem_latticeInDual_iff]
    have : (1 / (c : ℝ)) • ((rep L c k : L) : ℝⁿ) = (w : ℝⁿ) - (μ : ℝⁿ) := by
      rw [hrep, smul_smul, one_div_mul_cancel hc, one_smul]
    simp only [Submodule.coe_sub, this, sub_sub_cancel_left]
    exact L.neg_mem μ.2
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)

/-- **G3, the modulus**: `|G_c(a, 0)|² = c^r |L*/L|` for `L` even and integral, `ad − bc = 1`, and the level dividing
`c`. -/
theorem gauss_abs_sq (L : Submodule ℤ ℝⁿ) [Module.Free ℤ L] [Module.Finite ℤ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    (c : ℕ) [NeZero c] (a b d : ℤ) (hdet : a * d - b * c = 1)
    (hlev : ∀ w ∈ DualLattice L, (c : ℝ) • w ∈ L ∧ ∃ k : ℤ, (c : ℝ) * ‖w‖ ^ 2 = 2 * k) :
    Complex.normSq (gaussSumL L c a 0) =
      (c : ℝ) ^ Fintype.card (Module.Free.ChooseBasisIndex ℤ L) * Nat.card (DiscriminantGroup L) := by
  classical
  have h := gauss_modulus L hint hev c a b d hdet hlev
  rw [count_eq_disc L hint c fun w hw => (hlev w hw).1, Complex.mul_conj] at h
  exact_mod_cast h

end RH.LevelTheta
