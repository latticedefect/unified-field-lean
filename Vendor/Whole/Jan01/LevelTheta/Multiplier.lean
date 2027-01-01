import Vendor.Whole.Jan01.LevelTheta.LocalPrime
import Vendor.Whole.Dec24.WittSixteen.RankEight.SPn.DualCovolume
import Formalism.LatticeSlopes.LatticeSlopesProofs.CovolEqGram
import Formalism.LatticeSlopes.LatticeSlopesProofs.CovolEqCovolume
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The theta multiplier on `Γ₀(N)`

Tom, 2027-01-01: "Go on" (the phase of `G_c(a, 0)`, `dag/plans/2027-01-01_level_N_theta_plan.md`, 4c–4f).

**`theta_multiplier`**: for `L ⊂ ℝⁿ` a full lattice, even and integral, `n = 2k`, `γ = (a b; c d)` with `ad − bc = 1`,
`c ≥ 1` and the level dividing `c` (every `w ∈ L*` has `cw ∈ L`, `c|w|² ∈ 2ℤ`), and `p` any odd prime with `p ≡ a (mod c)`,
`p ∤ c`:

  `Θ_L((aτ + b)/(cτ + d)) = ((−1)^k |L*/L| / p) (cτ + d)^k Θ_L(τ)`.

Such `p` exist by Dirichlet (Mathlib's `Nat.forall_exists_prime_gt_and_eq_mod`), so the multiplier of `Θ_L` on `Γ₀(N)` is the
quadratic character `χ_L(a) = ((−1)^k |L*/L| / a)`, read at a prime in the class of `a`.

The route. `γ ↦ Tᵐγ` turns `a` into `p` and leaves `Θ_L(γτ)` alone (`theta_add_int`). `theta_level` gives
`Θ_L(γτ) = covol(L)⁻¹((τ + d/c)/i)^k G^L_c(p, 0) Θ_L(τ)`; reciprocity (`gauss_reciprocity_dual`) moves the Gauss sum to the
modulus `p` on `M = √c L*`, where it is `((−1)^k det M / p) p^k` (`gauss_prime`). The constants close by
`covol(M) = c^k covol(L*)` (a scaled basis, `covol_eq_gram` of Alpöge's lattice-slopes port), `covol(L*) = covol(L)⁻¹`
(Mathlib's `covolume_div_covolume_eq_relIndex'` with the tree's `card_discriminantGroup_eq_covolume_sq`), so
`det M · |L*/L| = c^{2k}` and `(det M / p) = (|L*/L| / p)`.
-/

set_option autoImplicit false

open Complex MeasureTheory Module
open SPPort.SpherePacking.RankN.Uniqueness.RigidityClassify

namespace RH.LevelTheta

variable {n : ℕ}

local notation "ℝⁿ" => EuclideanSpace ℝ (Fin n)

/-- `Θ_L(τ + m) = Θ_L(τ)` for `L` even. -/
theorem theta_add_int (L : Submodule ℤ ℝⁿ) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k) (τ : ℂ) (m : ℤ) :
    thetaSeries L (τ + m) = thetaSeries L τ := by
  unfold thetaSeries
  refine tsum_congr fun z => ?_
  obtain ⟨j, hj⟩ := hev z
  simp only [thetaTerm]
  rw [show (Real.pi : ℂ) * I * ((‖(z : ℝⁿ)‖ ^ 2 : ℝ) : ℂ) * (τ + m) =
      (Real.pi : ℂ) * I * ((‖(z : ℝⁿ)‖ ^ 2 : ℝ) : ℂ) * τ + 2 * Real.pi * I * ((j * m : ℤ) : ℂ) by
    rw [hj]; push_cast; ring, Complex.exp_add, exp_two_pi_int, mul_one]

/-- The rank of a full lattice in `ℝⁿ` is `n`. -/
theorem card_basis (K : Submodule ℤ ℝⁿ) [DiscreteTopology K] [IsZLattice ℝ K] :
    Fintype.card (Module.Free.ChooseBasisIndex ℤ K) = n := by
  rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ K, finrank_euclideanSpace_fin]

/-- The covolume squared is the Gram determinant (Alpöge's `covol_eq_gram`, `covol_eq_covolume'`). -/
theorem covolume_sq_gram (K : Submodule ℤ ℝⁿ) [DiscreteTopology K] [IsZLattice ℝ K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ K) :
    ZLattice.covolume K volume ^ 2 = (Matrix.gram ℝ fun i => ((b i : K) : ℝⁿ)).det := by
  have h1 := Formalism.F.covol_eq_gram ℝⁿ K ι b
  have h2 := Formalism.F.covol_eq_covolume' ℝⁿ K
  have hpos := ZLattice.covolume_pos K volume
  rw [← h2, h1] at hpos ⊢
  have : 0 ≤ (Matrix.gram ℝ fun i => ((b i : K) : ℝⁿ)).det := by
    by_contra h
    rw [Real.sqrt_eq_zero'.2 (le_of_lt (not_le.1 h))] at hpos
    exact lt_irrefl _ hpos
  exact Real.sq_sqrt this

theorem gram_gramZ (M : Submodule ℤ ℝⁿ) [Module.Free ℤ M] [Module.Finite ℤ M]
    (hint : ∀ x y : M, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) :
    (Matrix.gram ℝ fun i => ((bas M i : M) : ℝⁿ)).det = ((gramZ M hint).det : ℝ) := by
  rw [Int.cast_det]
  congr 1
  ext i j
  rw [Matrix.gram_apply, Matrix.map_apply, ← gramZ_spec M hint i j]

/-- `K ≃ₗ[ℤ] sK`. -/
noncomputable def scaledLin (K : Submodule ℤ ℝⁿ) (s : ℝ) (hs : s ≠ 0) : K ≃ₗ[ℤ] scaled K s hs :=
  { scaledEquiv K s hs with
    map_add' := fun x y => by ext1; simp [scaledEquiv, smul_add]
    map_smul' := fun r x => by ext1; simp [scaledEquiv, smul_comm s (r : ℤ)] }

/-- `covol(sK) = s^n covol(K)` for `s > 0`, by a scaled basis. -/
theorem covolume_scaled (K : Submodule ℤ ℝⁿ) [DiscreteTopology K] [IsZLattice ℝ K] (s : ℝ) (hs : 0 < s) :
    ZLattice.covolume (scaled K s hs.ne') volume = s ^ n * ZLattice.covolume K volume := by
  let b := (bas K).map (scaledLin K s hs.ne')
  have h1 := covolume_sq_gram (scaled K s hs.ne') b
  have h2 := covolume_sq_gram K (bas K)
  have hg : (Matrix.gram ℝ fun i => ((b i : scaled K s hs.ne') : ℝⁿ)) =
      (s ^ 2) • Matrix.gram ℝ fun i => ((bas K i : K) : ℝⁿ) := by
    ext i j
    simp only [b, Basis.map_apply, scaledLin, scaledEquiv, Matrix.gram_apply, Matrix.smul_apply, smul_eq_mul]
    change inner ℝ (s • ((bas K i : K) : ℝⁿ)) (s • ((bas K j : K) : ℝⁿ)) = _
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [hg, Matrix.det_smul, card_basis K, ← h2] at h1
  have hp1 := ZLattice.covolume_pos (scaled K s hs.ne') volume
  have hp2 := ZLattice.covolume_pos K volume
  have : ZLattice.covolume (scaled K s hs.ne') volume ^ 2 = (s ^ n * ZLattice.covolume K volume) ^ 2 := by
    rw [h1]; ring
  exact (pow_left_inj₀ hp1.le (by positivity) two_ne_zero).1 this

/-- `covol(L*) = covol(L)⁻¹` for `L` integral. -/
theorem covolume_dual (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L] (hLD : L ≤ DualLattice L) :
    haveI : DiscreteTopology (DualLattice L) := discreteTopology_dualLattice L
    haveI : IsZLattice ℝ (DualLattice L) := isZLattice_dualLattice L
    ZLattice.covolume (DualLattice L) volume = (ZLattice.covolume L volume)⁻¹ := by
  haveI : DiscreteTopology (DualLattice L) := discreteTopology_dualLattice L
  haveI : IsZLattice ℝ (DualLattice L) := isZLattice_dualLattice L
  have h1 := ZLattice.covolume_div_covolume_eq_relIndex' L (DualLattice L) hLD
  have h2 := card_discriminantGroup_eq_covolume_sq L hLD
  have h3 := relIndex_eq_card_discriminantGroup L
  rw [h3, h2] at h1
  have hp := ZLattice.covolume_pos L volume
  have hq := ZLattice.covolume_pos (DualLattice L) volume
  field_simp at h1 ⊢
  nlinarith [h1]

/-- **The constant of `theta_level` at a prime `a = p`**: `covol(L)⁻¹ ((τ + d/c)/i)^k G^L_c(p, 0) = ((−1)^k |L*/L| / p)(cτ + d)^k`.
-/
theorem gauss_level_value (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    (k : ℕ) (hn : n = 2 * k) (c : ℕ) [NeZero c]
    (hlev : ∀ w ∈ DualLattice L, (c : ℝ) • w ∈ L ∧ ∃ k : ℤ, (c : ℝ) * ‖w‖ ^ 2 = 2 * k)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpc : ¬ p ∣ c) (b' d : ℤ) (hdet' : (p : ℤ) * d - b' * c = 1) (τ : ℂ) :
    1 / (ZLattice.covolume L volume : ℂ) * ((τ + d / c) / I) ^ k * gaussSumL L c (p : ℤ) 0 =
      chiC (ZMod p) ((-1) ^ k * (Nat.card (DiscriminantGroup L) : ZMod p)) * ((c : ℂ) * τ + d) ^ k := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  haveI : DiscreteTopology (DualLattice L) := discreteTopology_dualLattice L
  haveI : IsZLattice ℝ (DualLattice L) := isZLattice_dualLattice L
  have hcR : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hcR.ne'
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hLD : L ≤ DualLattice L := fun ℓ hℓ => (mem_dual_iff L ℓ).2 fun y hy => hint ⟨ℓ, hℓ⟩ ⟨y, hy⟩
  set M := scaled (DualLattice L) (Real.sqrt c) (sqrt_ne c)
  have hintM := dualScaled_int L c hlev
  have hevM := dualScaled_even L c hlev
  -- Step 3: reciprocity and the local value.
  have hR := gauss_reciprocity_dual L hint hev k hn p c b' d hdet' hlev
  have hkM : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = 2 * k := by rw [card_basis M, hn]
  -- The determinant of `M` and the discriminant of `L`.
  have hcovM : ZLattice.covolume M volume = (Real.sqrt c) ^ n * (ZLattice.covolume L volume)⁻¹ := by
    rw [covolume_scaled (DualLattice L) (Real.sqrt c) (Real.sqrt_pos.2 hcR), covolume_dual L hLD]
  have hsqrt : (Real.sqrt c) ^ n = (c : ℝ) ^ k := by
    rw [hn, pow_mul, Real.sq_sqrt hcR.le]
  have hDM : ((gramZ M hintM).det : ℝ) * (Nat.card (DiscriminantGroup L) : ℝ) = (c : ℝ) ^ (2 * k) := by
    rw [← gram_gramZ M hintM, ← covolume_sq_gram M (bas M), card_discriminantGroup_eq_covolume_sq L hLD, hcovM,
      hsqrt]
    have := ZLattice.covolume_pos L volume
    field_simp
    ring
  have hDMZ : (gramZ M hintM).det * (Nat.card (DiscriminantGroup L) : ℤ) = (c : ℤ) ^ (2 * k) := by
    exact_mod_cast hDM
  have hcp : ((c : ℤ) : ZMod p) ≠ 0 := by
    intro h
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h
    exact hpc h
  have hDMp : ((gramZ M hintM).det : ZMod p) * ((Nat.card (DiscriminantGroup L) : ℤ) : ZMod p) =
      (((c : ℤ) : ZMod p) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2]; exact_mod_cast congrArg (fun z : ℤ => (z : ZMod p)) hDMZ
  have hdetM : ((gramZ M hintM).det : ZMod p) ≠ 0 := by
    intro h; rw [h, zero_mul] at hDMp; exact pow_ne_zero _ (pow_ne_zero _ hcp) hDMp.symm
  have hm1 : ((-1 : ℤ) : ZMod p) ≠ 0 := by simp
  have hP := gauss_prime M hintM hevM p hp2 k hkM (-1) hm1 hdetM
  -- `χ(det M) = χ(|L*/L|)`.
  have hchi : chiC (ZMod p) ((-1) ^ k * ((gramZ M hintM).det : ZMod p)) =
      chiC (ZMod p) ((-1) ^ k * (Nat.card (DiscriminantGroup L) : ZMod p)) := by
    have hdis : ((Nat.card (DiscriminantGroup L) : ℤ) : ZMod p) ≠ 0 := by
      intro h; rw [h, mul_zero] at hDMp; exact pow_ne_zero _ (pow_ne_zero _ hcp) hDMp.symm
    have h1 := congrArg (chiC (ZMod p)) hDMp
    rw [map_mul, chiC_sq (pow_ne_zero _ hcp)] at h1
    have hsq : chiC (ZMod p) ((Nat.card (DiscriminantGroup L) : ℤ) : ZMod p) ^ 2 = 1 := by
      rw [← map_pow, chiC_sq hdis]
    rw [map_mul, map_mul]
    congr 1
    have e : ((Nat.card (DiscriminantGroup L) : ℤ) : ZMod p) = (Nat.card (DiscriminantGroup L) : ZMod p) := by
      push_cast; rfl
    rw [← e]
    linear_combination (chiC (ZMod p) ((Nat.card (DiscriminantGroup L) : ℤ) : ZMod p)) * h1 -
      (chiC (ZMod p) ((gramZ M hintM).det : ZMod p)) * hsq
  rw [hR, hP, hchi, hcovM, hsqrt]
  have hcov := ZLattice.covolume_pos L volume
  have hcovC : (ZLattice.covolume L volume : ℂ) ≠ 0 := by exact_mod_cast hcov.ne'
  push_cast
  have hI : I ≠ 0 := I_ne_zero
  have hrew : ((τ + d / c) / I) ^ k * (I * (c : ℂ) ^ 2 / p) ^ k * (p : ℂ) ^ k = ((c : ℂ) * τ + d) ^ k * (c : ℂ) ^ k := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    congr 1
    field_simp
  generalize chiC (ZMod p) ((-1) ^ k * (Nat.card (DiscriminantGroup L) : ZMod p)) = χ
  generalize (ZLattice.covolume L volume : ℂ) = v at hcovC ⊢
  have hck : (c : ℂ) ^ k ≠ 0 := pow_ne_zero _ hcC
  rw [mul_inv, inv_inv]
  calc 1 / v * ((τ + d / c) / I) ^ k * (((c : ℂ) ^ k)⁻¹ * v * (I * (c : ℂ) ^ 2 / p) ^ k * (χ * (p : ℂ) ^ k))
      = (((τ + d / c) / I) ^ k * (I * (c : ℂ) ^ 2 / p) ^ k * (p : ℂ) ^ k) * ((c : ℂ) ^ k)⁻¹ * χ *
          (v * (1 / v)) := by ring
    _ = (((c : ℂ) * τ + d) ^ k * (c : ℂ) ^ k) * ((c : ℂ) ^ k)⁻¹ * χ * 1 := by
          rw [hrew, mul_one_div_cancel hcovC]
    _ = χ * ((c : ℂ) * τ + d) ^ k := by field_simp


/-- **The theta multiplier on `Γ₀(N)`**: `Θ_L(γτ) = ((−1)^k |L*/L| / p) (cτ + d)^k Θ_L(τ)` for any odd prime
`p ≡ a (mod c)`, `p ∤ c`. -/
theorem theta_multiplier (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    (k : ℕ) (hn : n = 2 * k) (a b d : ℤ) (c : ℕ) [NeZero c] (hdet : a * d - b * c = 1)
    (hlev : ∀ w ∈ DualLattice L, (c : ℝ) • w ∈ L ∧ ∃ k : ℤ, (c : ℝ) * ‖w‖ ^ 2 = 2 * k)
    (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hpc : ¬ p ∣ c) (m : ℤ) (hpa : (p : ℤ) = a + m * c)
    (τ : ℂ) (hτ : 0 < τ.im) :
    thetaSeries L ((a * τ + b) / (c * τ + d)) =
      chiC (ZMod p) ((-1) ^ k * (Nat.card (DiscriminantGroup L) : ZMod p)) * ((c : ℂ) * τ + d) ^ k *
        thetaSeries L τ := by
  classical
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  haveI : DiscreteTopology (DualLattice L) := discreteTopology_dualLattice L
  haveI : IsZLattice ℝ (DualLattice L) := isZLattice_dualLattice L
  have hcR : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c)
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hcR.ne'
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hLD : L ≤ DualLattice L := fun ℓ hℓ => (mem_dual_iff L ℓ).2 fun y hy => hint ⟨ℓ, hℓ⟩ ⟨y, hy⟩
  set M := scaled (DualLattice L) (Real.sqrt c) (sqrt_ne c)
  have hintM := dualScaled_int L c hlev
  have hevM := dualScaled_even L c hlev
  -- Step 1: `a ↦ p` by `Tᵐ`.
  set b' : ℤ := b + m * d
  have hdet' : (p : ℤ) * d - b' * c = 1 := by rw [hpa]; simp only [b']; linear_combination hdet
  have hden : (c : ℂ) * τ + d ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    rcases this with h | h
    · exact hcR.ne' (by exact_mod_cast h)
    · exact hτ.ne' h
  have hT : thetaSeries L ((a * τ + b) / (c * τ + d)) = thetaSeries L (((p : ℤ) * τ + b') / (c * τ + d)) := by
    rw [← theta_add_int L hev ((a * τ + b) / (c * τ + d)) m]
    congr 1
    rw [hpa]; simp only [b']; push_cast
    rw [eq_div_iff hden, add_mul, div_mul_cancel₀ _ hden]
    ring
  -- Step 2: `theta_level` at `a = p`.
  rw [hT, theta_level L hint hev (p : ℤ) b' d c hdet' hlev τ hτ, cpow_half k hn]
  have hv := gauss_level_value L hint hev k hn c hlev p hp2 hpc b' d hdet' τ
  linear_combination (thetaSeries L τ) * hv

/-- **With Dirichlet's theorem**: for every `γ = (a b; c d)` with `ad − bc = 1`, `c ≥ 1` and the level dividing `c`, there is a
prime `p ≡ a (mod c)`, `p > max(2, c)`, and for every such `p`, `Θ_L(γτ) = ((−1)^k |L*/L| / p)(cτ + d)^k Θ_L(τ)`. -/
theorem theta_multiplier_dirichlet (L : Submodule ℤ ℝⁿ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hint : ∀ x y : L, ∃ k : ℤ, inner ℝ (x : ℝⁿ) (y : ℝⁿ) = k) (hev : ∀ x : L, ∃ k : ℤ, ‖(x : ℝⁿ)‖ ^ 2 = 2 * k)
    (k : ℕ) (hn : n = 2 * k) (a b d : ℤ) (c : ℕ) [NeZero c] (hdet : a * d - b * c = 1)
    (hlev : ∀ w ∈ DualLattice L, (c : ℝ) • w ∈ L ∧ ∃ k : ℤ, (c : ℝ) * ‖w‖ ^ 2 = 2 * k) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ c < p ∧ p ≡ a [ZMOD c] ∧ ∀ (hp : Fact p.Prime) (τ : ℂ), 0 < τ.im →
      thetaSeries L ((a * τ + b) / (c * τ + d)) =
        chiC (ZMod p) ((-1) ^ k * (Nat.card (DiscriminantGroup L) : ZMod p)) * ((c : ℂ) * τ + d) ^ k *
          thetaSeries L τ := by
  have hcop : IsCoprime a (c : ℤ) := ⟨d, -b, by linear_combination hdet⟩
  obtain ⟨p, hpn, hpp, hpa⟩ := Nat.forall_exists_prime_gt_and_zmodEq (max 2 c) (NeZero.ne c) hcop
  refine ⟨p, hpp, lt_of_le_of_lt (le_max_left _ _) hpn, lt_of_le_of_lt (le_max_right _ _) hpn, hpa, ?_⟩
  intro hp τ hτ
  have hp2 : p ≠ 2 := by have := lt_of_le_of_lt (le_max_left 2 c) hpn; omega
  have hpc : ¬ p ∣ c := fun h => by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne c)) h
    have := lt_of_le_of_lt (le_max_right 2 c) hpn
    omega
  obtain ⟨m, hm⟩ := (Int.modEq_iff_dvd.1 hpa.symm)
  exact theta_multiplier L hint hev k hn a b d c hdet hlev p hp2 hpc m (by linear_combination hm) τ hτ

end RH.LevelTheta
