import Vendor.Whole.Jan01.ZerosBalance.Hecke
import Vendor.Whole.Dec14.CdBalance.CdClassOne
import Theorems.Thm_RH_MaximalLam1_isMaximalOrder_Lam1

/-!
# The supersingular network at `11`: two classes, the ideals of norm `2` between them, and no finite potential

Tom, 2027-01-01: "Build several classes".

`Hecke.lean` left open the network of the supersingular curves with several classes as lattices: the tree had the one-class
algebras as lattices and the Brandt matrices of the others only as tables, and `RH.PlaneJoins.OrderSteps` says there is no
map from FLT's class sets to lattice classes. Here is the first case with two classes, built as lattices.

**The algebra.** `ℍ(−1, −11)` (`RH.Thesis.Ricci.CMOrders.BB 2`), ramified at `11` and `∞`, with its maximal order
`O = ⟨1, i, (1 + j)/2, (i + k)/2⟩` (`Lam1 2`, maximal by `RH.MaximalLam1.isMaximalOrder_Lam1`). The supersingular curves in
characteristic `11` are two, `j = 0` and `j = 1728`, and so are the classes of right ideals of `O`
(`RH.PlaneJoins.classSet_ssPlaces`).

**The two classes.** `O`, and the right ideal `I = ⟨½ + ½j + k, ½i + j + 3/2 k, 2j, 2k⟩` of norm `2`: it lies in `O`
(`I_sub_O`) and is a right `O`-ideal (`I_ideal`). It is not principal (`two_classes`): a generator would be an element of `I` of
reduced norm `2`; the only elements of `O` of norm `2` are `±1 ± i` (`no_norm_two`), and the form `−re − 2 imI + imJ` is even
on `I` (`even_on_I`) and odd on them.

**The arrows at `2`.** For each class `x` and each arrow `e` out of it, a right ideal `J = γ_e · I_{y}` of `I_x` of index `4`
(`g_mem`, `g_idx`): one loop at `O` (`γ = −1 − i`), two arrows `O → I` (`nrd γ = 1`), three arrows `I → O` (`nrd γ = 4`).
The arrow counts are the Brandt matrix `[[1, 2], [3, 0]]` at `2` (`brandt`). Each arrow is a step of the shtuka with `∞`
as a leg (`stepMod`): `L` the lattice of `I_x`, `L'` that of `γ I_y`, one leg `2`, `down = 4`, `up = 1`, and the scale
`1/nrd γ` at `∞`, at which `√c · L'` has the covolume of `I_y` (`stepMod_finish`).

* **`eleven`**: the network is a `HeckeNetwork` (`net`): the degrees of the two classes differ by `log 4`
  (`deg_diff`); round every circulation the changes with `∞` add to zero (`kirchhoff`); every arrow loses `log 4` at its
  finite leg; and round the circulation `O → I → O` the finite changes add to `−2 log 4`, so **no function on the two
  classes has the finite changes as its differences** (`no_finite_potential`). Infinity, at the scales `1/nrd γ`,
  carries the flux.

**Triviality check.** The ideal and the arrows are checked by integer certificates (each product a sum of basis
elements with integer coefficients, found with Sage and checked here). `two_classes` is a real argument: the covolume
forces `nrd γ = 2`, and a parity form rules out `±1 ± i`.

**Not here.** That the three arrows out of each class are all its sub-ideals of index `4` (their number, `ℓ + 1`, is FLT's
column sum `RH.PlaneJoins.classSetHecke_col_sum`, not joined to these lattices), and that they are distinct. Other primes
`ℓ`. The identification of the two classes with the curves `j = 0, 1728`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

noncomputable section

namespace RH.ZerosBalance.Eleven

open RH.CdBalance RH.ZerosBalance.Hecke RH.ClosedSums RH.MeetIntegers.ArakelovTime RH.Thesis.Ricci.CMOrders QuaternionAlgebra
  Finset
open scoped Quaternion

/-! ## 1. A step from one lattice of the quaternions to a shift of another -/

section Step

variable {a b : ℚ} (ha : a < 0) (hb : b < 0)

theorem step_le (v w : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0) (γ : ℍ[ℚ, a, b])
    (hγw : (coordMatrix fun k => γ * w k).det ≠ 0) (hmem : ∀ k, γ * w k ∈ Submodule.span ℤ (Set.range v)) :
    Submodule.span ℤ (Set.range (realBasis ha hb (fun k => γ * w k) hγw)) ≤
      Submodule.span ℤ (Set.range (realBasis ha hb v hv)) := by
  rw [Submodule.span_le, range_realBasis, range_realBasis]
  rintro _ ⟨k, rfl⟩
  exact realEmb_mem_span v (hmem k)

theorem step_relIndex (v w : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0) (γ : ℍ[ℚ, a, b])
    (hγw : (coordMatrix fun k => γ * w k).det ≠ 0) (hmem : ∀ k, γ * w k ∈ Submodule.span ℤ (Set.range v)) (q : ℕ)
    (hidx : |(coordMatrix fun k => γ * w k).det| = (q : ℚ) ^ 2 * |(coordMatrix v).det|) :
    (Submodule.span ℤ (Set.range (realBasis ha hb (fun k => γ * w k) hγw))).toAddSubgroup.relIndex
      (Submodule.span ℤ (Set.range (realBasis ha hb v hv))).toAddSubgroup = q ^ 2 := by
  have h := ZLattice.covolume_div_covolume_eq_relIndex _ _ (step_le ha hb v w hv γ hγw hmem)
  rw [covolume_realBasis, covolume_realBasis] at h
  have hab : (0 : ℝ) < (a : ℝ) * b := by
    have : (a : ℝ) < 0 := by exact_mod_cast ha
    have : (b : ℝ) < 0 := by exact_mod_cast hb
    nlinarith
  have hv' : (0 : ℝ) < |((coordMatrix v).det : ℝ)| := abs_pos.2 (by exact_mod_cast hv)
  have hidx' : |((coordMatrix fun k => γ * w k).det : ℝ)| = (q : ℝ) ^ 2 * |((coordMatrix v).det : ℝ)| := by
    have := congrArg (fun r : ℚ => (r : ℝ)) hidx
    simp only [Rat.cast_abs, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] at this
    exact this
  rw [hidx'] at h
  have hab0 : (a : ℝ) * b ≠ 0 := hab.ne'
  have hv0 : |((coordMatrix v).det : ℝ)| ≠ 0 := hv'.ne'
  have h3 : (q : ℝ) ^ 2 * |((coordMatrix v).det : ℝ)| * ((a : ℝ) * b) / (|((coordMatrix v).det : ℝ)| * ((a : ℝ) * b)) =
      (q : ℝ) ^ 2 := by
    rw [mul_assoc, mul_div_assoc, div_self (mul_ne_zero hv0 hab0), mul_one]
  rw [h3] at h
  exact_mod_cast h.symm

/-- **A step of the shtuka between two lattices of the quaternions**: `L` the lattice of `v`, `L'` that of `γ · w`, inside it at
index `q²`, one leg `q`, and the scale `1/nrd γ` at `∞`. -/
def stepMod (v w : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0) (hw : (coordMatrix w).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hγ : 0 < nrd γ) (hmem : ∀ k, γ * w k ∈ Submodule.span ℤ (Set.range v)) (q : ℕ) [hp : Fact q.Prime]
    (hidx : |(coordMatrix fun k => γ * w k).det| = (q : ℚ) ^ 2 * |(coordMatrix v).det|) : InfModification (Fin 4) where
  L := (Submodule.span ℤ (Set.range (realBasis ha hb v hv))).toAddSubgroup
  L' := (Submodule.span ℤ (Set.range (realBasis ha hb (fun k => γ * w k)
    (det_coordMatrix_mulLeft_ne_zero w hw γ hγ.ne')))).toAddSubgroup
  legs := {q}
  legs_prime p hp' := by
    rw [Finset.mem_singleton] at hp'
    rw [hp']
    exact hp.out
  down_ne_zero := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (step_le ha hb v w hv γ _ hmem)),
      step_relIndex ha hb v w hv γ _ hmem q hidx]
    exact pow_ne_zero 2 hp.out.ne_zero
  up_ne_zero := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (step_le ha hb v w hv γ _ hmem)), AddSubgroup.relIndex_self]
    exact one_ne_zero
  down_legs := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (step_le ha hb v w hv γ _ hmem)),
      step_relIndex ha hb v w hv γ _ hmem q hidx, Nat.primeFactors_pow _ two_ne_zero, hp.out.primeFactors]
  up_legs := by
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (step_le ha hb v w hv γ _ hmem)), AddSubgroup.relIndex_self]
    simp
  Lz := Submodule.span ℤ (Set.range (realBasis ha hb v hv))
  L'z := Submodule.span ℤ (Set.range (realBasis ha hb (fun k => γ * w k)
    (det_coordMatrix_mulLeft_ne_zero w hw γ hγ.ne')))
  L_eq := rfl
  L'_eq := rfl
  scale := ((nrd γ : ℚ) : ℝ)⁻¹
  scale_pos := inv_pos.mpr (by exact_mod_cast hγ)

theorem stepMod_down_up (v w : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0) (hw : (coordMatrix w).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hγ : 0 < nrd γ) (hmem : ∀ k, γ * w k ∈ Submodule.span ℤ (Set.range v)) (q : ℕ) [Fact q.Prime]
    (hidx : |(coordMatrix fun k => γ * w k).det| = (q : ℚ) ^ 2 * |(coordMatrix v).det|) :
    (stepMod ha hb v w hv hw γ hγ hmem q hidx).down = q ^ 2 ∧ (stepMod ha hb v w hv hw γ hγ hmem q hidx).up = 1 := by
  constructor
  · dsimp only [RH.AbsoluteShtuka.LegModification.down, stepMod]
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (step_le ha hb v w hv γ _ hmem)),
      step_relIndex ha hb v w hv γ _ hmem q hidx]
  · dsimp only [RH.AbsoluteShtuka.LegModification.up, stepMod]
    rw [inf_eq_right.mpr (Submodule.toAddSubgroup_mono (step_le ha hb v w hv γ _ hmem)), AddSubgroup.relIndex_self]

/-- **At the scale `1/nrd γ`, the end of the step has the degree of `w`'s lattice.** -/
theorem stepMod_finish (v w : Fin 4 → ℍ[ℚ, a, b]) (hv : (coordMatrix v).det ≠ 0) (hw : (coordMatrix w).det ≠ 0)
    (γ : ℍ[ℚ, a, b]) (hγ : 0 < nrd γ) (hmem : ∀ k, γ * w k ∈ Submodule.span ℤ (Set.range v)) (q : ℕ) [Fact q.Prime]
    (hidx : |(coordMatrix fun k => γ * w k).det| = (q : ℚ) ^ 2 * |(coordMatrix v).det|) :
    arDeg (endLattice (stepMod ha hb v w hv hw γ hγ hmem q hidx)) =
      arDeg (Submodule.span ℤ (Set.range (realBasis ha hb w hw))) := by
  have hn : (0 : ℝ) < ((nrd γ : ℚ) : ℝ) := by exact_mod_cast hγ
  rw [arDeg, arDeg, endLattice]
  congr 2
  rw [covolume_scaleLattice]
  change |Real.sqrt (((nrd γ : ℚ) : ℝ))⁻¹| ^ Fintype.card (Fin 4) *
    ZLattice.covolume (Submodule.span ℤ (Set.range (realBasis ha hb (fun k => γ * w k)
      (det_coordMatrix_mulLeft_ne_zero w hw γ hγ.ne')))) = _
  have hs : |Real.sqrt (((nrd γ : ℚ) : ℝ))⁻¹| ^ Fintype.card (Fin 4) = ((((nrd γ : ℚ) : ℝ)) ^ 2)⁻¹ := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Fintype.card_fin, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
      Real.sq_sqrt (inv_pos.2 hn).le, inv_pow]
  rw [hs, covolume_realBasis_mulLeft ha hb w γ hw, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hn.ne'), one_mul]

end Step

/-! ## 2. The algebra `ℍ(−1, −11)`, its maximal order and the second class -/

/-- `ℍ(−1, −11)`. -/
abbrev B := BB 2

theorem ha : (-1 : ℚ) < 0 := by norm_num
theorem hb : (-(4 * ((2 : ℤ) : ℚ) + 3)) < 0 := by norm_num

/-- The maximal order `O = ⟨1, i, (1 + j)/2, (i + k)/2⟩`. -/
def vO : Fin 4 → B := vLam1 2

/-- The right ideal `I` of norm `2`. -/
def vI : Fin 4 → B := ![⟨1 / 2, 0, 1 / 2, 1⟩, ⟨0, 1 / 2, 1, 3 / 2⟩, ⟨0, 0, 2, 0⟩, ⟨0, 0, 0, 2⟩]

theorem det_vO : (coordMatrix vO).det = 1 / 4 := by
  rw [Matrix.det_of_lowerTriangular _ (fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
      simp [coordMatrix, repr_basisOneIJK, vO, vLam1, f0, f1, f2, f3])]
  simp [Fin.prod_univ_four, coordMatrix, repr_basisOneIJK, vO, vLam1, f0, f1, f2, f3]
  all_goals norm_num

theorem det_vI : (coordMatrix vI).det = 1 := by
  rw [Matrix.det_of_upperTriangular (fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [coordMatrix, repr_basisOneIJK, vI])]
  simp [Fin.prod_univ_four, coordMatrix, repr_basisOneIJK, vI]
  all_goals norm_num

theorem maximal : IsMaximalOrder (Lam1 2) := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact RH.MaximalLam1.isMaximalOrder_Lam1 (m := 2) 11 (by norm_num)

/-- A sum of basis elements with integer coefficients lies in their span. -/
theorem mem_of_cert {v : Fin 4 → B} {x : B} (c : Fin 4 → ℤ) (h : x = ∑ m, (c m : ℚ) • v m) :
    x ∈ Submodule.span ℤ (Set.range v) := by
  rw [h]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-- The coefficients of `I` in `O`. -/
def subCert : Fin 4 → Fin 4 → ℤ := ![![0, (-1), 1, 2], ![(-1), (-1), 2, 3], ![(-2), 0, 4, 0], ![0, (-2), 0, 4]]

/-- The coefficients of `I_m · O_n` in `I`. -/
def idealCert : Fin 4 → Fin 4 → Fin 4 → ℤ := ![![![1, 0, 0, 0], ![0, 1, 0, (-1)], ![(-5), (-11), 7, 11], ![(-11), 6, 0, 1]],
    ![![0, 1, 0, 0], ![(-1), 0, 1, 0], ![(-11), (-16), 11, 18], ![(-17), 11, (-1), 0]],
    ![![0, 0, 1, 0], ![0, 0, 0, (-1)], ![(-22), 0, 6, 11], ![0, 22, (-11), (-17)]],
    ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, (-22), 11, 17], ![(-22), 0, 6, 11]]]

theorem I_sub_O (m : Fin 4) : vI m ∈ Submodule.span ℤ (Set.range vO) := by
  refine mem_of_cert (subCert m) ?_
  fin_cases m <;> ext <;> simp [Fin.sum_univ_four, vI, vO, vLam1, f0, f1, f2, f3, subCert] <;> norm_num

/-- **`I` is a right ideal of `O`.** -/
theorem I_ideal (m n : Fin 4) : vI m * vO n ∈ Submodule.span ℤ (Set.range vI) := by
  refine mem_of_cert (idealCert m n) ?_
  fin_cases m <;> fin_cases n <;> ext <;> simp [Fin.sum_univ_four, vI, vO, vLam1, f0, f1, f2, f3, idealCert] <;> norm_num

/-! ## 3. Two classes -/

theorem coords_of_mem {v : Fin 4 → B} {x : B} (hx : x ∈ Submodule.span ℤ (Set.range v)) :
    ∃ c : Fin 4 → ℤ, x = ∑ m, (c m : ℚ) • v m := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  exact ⟨c, by rw [← hc]; simp only [Int.cast_smul_eq_zsmul]⟩

/-- **A parity on `I`**: `−re − 2 imI + imJ` is even. -/
theorem even_on_I {x : B} (hx : x ∈ Submodule.span ℤ (Set.range vI)) : ∃ n : ℤ, -x.re - 2 * x.imI + x.imJ = 2 * n := by
  obtain ⟨c, rfl⟩ := coords_of_mem hx
  refine ⟨c 2, ?_⟩
  simp [Fin.sum_univ_four, vI]
  ring

/-- **The elements of `O` of reduced norm `2` are `±1 ± i`, and the parity of `I` is odd on them.** -/
theorem no_norm_two {x : B} (hx : x ∈ Submodule.span ℤ (Set.range vI)) : nrd x ≠ 2 := by
  intro h2
  obtain ⟨n, hn⟩ := even_on_I hx
  have hxO : x ∈ Submodule.span ℤ (Set.range vO) :=
    (Submodule.span_le.2 (by rintro _ ⟨m, rfl⟩; exact I_sub_O m)) hx
  obtain ⟨c, rfl⟩ := coords_of_mem hxO
  rw [nrd_eq_def] at h2
  simp [Fin.sum_univ_four, vO, vLam1, f0, f1, f2, f3] at h2 hn
  have e1 : (((2 * c 0 + c 2) ^ 2 + (2 * c 1 + c 3) ^ 2 + 11 * (c 2 ^ 2 + c 3 ^ 2) : ℤ) : ℚ) = 8 := by
    push_cast; linear_combination 4 * h2
  have e2 : ((-c 0 - 2 * c 1 - c 3 : ℤ) : ℚ) = 2 * n := by push_cast; linear_combination hn
  have e1' : (2 * c 0 + c 2) ^ 2 + (2 * c 1 + c 3) ^ 2 + 11 * (c 2 ^ 2 + c 3 ^ 2) = 8 := by exact_mod_cast e1
  have e2' : -c 0 - 2 * c 1 - c 3 = 2 * n := by exact_mod_cast e2
  have hs : c 2 ^ 2 + c 3 ^ 2 ≤ 0 := by nlinarith [sq_nonneg (2 * c 0 + c 2), sq_nonneg (2 * c 1 + c 3)]
  have h2' : c 2 = 0 := by nlinarith [sq_nonneg (c 2), sq_nonneg (c 3)]
  have h3' : c 3 = 0 := by nlinarith [sq_nonneg (c 2), sq_nonneg (c 3)]
  rw [h2', h3'] at e1'
  rw [h3'] at e2'
  have hb0 : c 0 ≤ 1 := by nlinarith [sq_nonneg (c 1)]
  have hb0' : -1 ≤ c 0 := by nlinarith [sq_nonneg (c 1)]
  have hb1 : c 1 ≤ 1 := by nlinarith [sq_nonneg (c 0)]
  have hb1' : -1 ≤ c 1 := by nlinarith [sq_nonneg (c 0)]
  interval_cases (c 0) <;> interval_cases (c 1) <;> omega

theorem vO_zero : vO 0 = 1 := by ext <;> simp [vO, vLam1, f0]

theorem real_span (f : Fin 4 → B) :
    Submodule.span ℤ (Set.range fun i => realEmb (f i)) = (Submodule.span ℤ (Set.range f)).map realEmbHom.toIntLinearMap := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

theorem covolume_congr {L₁ L₂ : Submodule ℤ (Fin 4 → ℝ)} (h : L₁ = L₂) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] : ZLattice.covolume L₁ = ZLattice.covolume L₂ := by
  subst h; rfl

/-- **Two classes**: `I` is not `γ · O` for any `γ`. -/
theorem two_classes : ¬ ∃ γ : B, Submodule.span ℤ (Set.range fun m => γ * vO m) = Submodule.span ℤ (Set.range vI) := by
  rintro ⟨γ, hγ⟩
  have hγI : γ ∈ Submodule.span ℤ (Set.range vI) := by
    rw [← hγ]
    exact Submodule.subset_span ⟨0, by show γ * vO 0 = γ; rw [vO_zero, mul_one]⟩
  have hnn : 0 ≤ nrd γ := by
    rw [nrd_eq_def]; simp only [neg_mul, one_mul, neg_neg]; push_cast; nlinarith [sq_nonneg γ.re, sq_nonneg γ.imI,
      sq_nonneg γ.imJ, sq_nonneg γ.imK]
  by_cases h0 : nrd γ = 0
  · have hz : γ = 0 := by
      rw [nrd_eq_def] at h0
      push_cast at h0
      have h1 : γ.re = 0 := by nlinarith [sq_nonneg γ.re, sq_nonneg γ.imI, sq_nonneg γ.imJ, sq_nonneg γ.imK]
      have h2 : γ.imI = 0 := by nlinarith [sq_nonneg γ.re, sq_nonneg γ.imI, sq_nonneg γ.imJ, sq_nonneg γ.imK]
      have h3 : γ.imJ = 0 := by nlinarith [sq_nonneg γ.re, sq_nonneg γ.imI, sq_nonneg γ.imJ, sq_nonneg γ.imK]
      have h4 : γ.imK = 0 := by nlinarith [sq_nonneg γ.re, sq_nonneg γ.imI, sq_nonneg γ.imJ, sq_nonneg γ.imK]
      ext <;> simp [h1, h2, h3, h4]
    have hmem : vI 0 ∈ Submodule.span ℤ (Set.range fun m => γ * vO m) := hγ ▸ Submodule.subset_span ⟨0, rfl⟩
    simp only [hz, zero_mul] at hmem
    have : vI 0 = 0 := by
      have hsub : Set.range (fun _ : Fin 4 => (0 : B)) ⊆ {0} := by rintro _ ⟨_, rfl⟩; rfl
      have := Submodule.span_mono hsub hmem
      rwa [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this
    have := congrArg QuaternionAlgebra.re this
    simp [vI] at this
  · have hO : (coordMatrix vO).det ≠ 0 := by rw [det_vO]; norm_num
    have hI : (coordMatrix vI).det ≠ 0 := by rw [det_vI]; norm_num
    have hd := det_coordMatrix_mulLeft_ne_zero vO hO γ h0
    have hsp : Submodule.span ℤ (Set.range (realBasis ha hb (fun m => γ * vO m) hd)) =
        Submodule.span ℤ (Set.range (realBasis ha hb vI hI)) := by
      rw [range_realBasis, range_realBasis, real_span, real_span, hγ]
    have hc := covolume_congr hsp
    rw [covolume_realBasis, covolume_realBasis, det_coordMatrix_mulLeft, det_vO, det_vI] at hc
    have hab : (0 : ℝ) < ((-1 : ℚ) : ℝ) * ((-(4 * ((2 : ℤ) : ℚ) + 3) : ℚ) : ℝ) := by norm_num
    have hc' : |(((1 / 4 : ℚ) * nrd γ ^ 2 : ℚ) : ℝ)| = 1 := by
      have := mul_right_cancel₀ hab.ne' hc
      simpa using this
    have h4 : (nrd γ) ^ 2 = 4 := by
      have : |((1 / 4 : ℚ) * nrd γ ^ 2)| = 1 := by exact_mod_cast hc'
      rw [abs_of_nonneg (by positivity)] at this
      linarith
    have h2 : nrd γ = 2 := by nlinarith
    exact no_norm_two hγI h2

/-! ## 4. The arrows at `2` and the network -/

/-- The lattices of the two classes. -/
def bas : Fin 2 → Fin 4 → B := ![vO, vI]

theorem det_bas (x : Fin 2) : (coordMatrix (bas x)).det = ![1 / 4, 1] x := by
  fin_cases x
  · exact det_vO
  · exact det_vI

theorem hbas (x : Fin 2) : (coordMatrix (bas x)).det ≠ 0 := by
  rw [det_bas]; fin_cases x <;> norm_num

/-- The six `γ`: one loop at `O`, two arrows `O → I`, three arrows `I → O`. -/
def g : Fin 6 → B := ![⟨-1, -1, 0, 0⟩, ⟨-1 / 2, -1 / 4, 0, 1 / 4⟩, ⟨-1 / 4, -1 / 2, 1 / 4, 0⟩, ⟨-2, 0, 0, 0⟩,
  ⟨-1, 1 / 2, 0, -1 / 2⟩, ⟨-1, -1 / 2, 0, 1 / 2⟩]

def src : Fin 6 → Fin 2 := ![0, 0, 0, 1, 1, 1]
def tgt : Fin 6 → Fin 2 := ![0, 1, 1, 0, 0, 0]

/-- **The Brandt matrix at `2`**: `[[1, 2], [3, 0]]`. -/
theorem brandt : (fun x y => (univ.filter fun e => src e = x ∧ tgt e = y).card) = ![![1, 2], ![3, 0]] := by
  funext x y; fin_cases x <;> fin_cases y <;> decide

theorem g_pos (e : Fin 6) : 0 < nrd (g e) := by
  fin_cases e <;> simp [g, nrd_eq_def] <;> norm_num

/-- The coefficients of `γ_e · I_{tgt e}` in `I_{src e}`. -/
def arrCert : Fin 6 → Fin 4 → Fin 4 → ℤ := ![![![(-1), (-1), 0, 0], ![1, (-1), 0, 0], ![0, 0, (-1), (-1)], ![0, 0, 1, (-1)]],
    ![![(-3), (-1), 0, (-1)], ![(-4), (-2), 0, (-2)], ![1, (-5), (-2), (-1)], ![(-6), 1, 1, (-2)]],
    ![![(-2), 3, 1, (-1)], ![(-3), 5, 1, (-2)], ![(-5), 1, (-1), (-2)], ![(-1), 6, 2, (-1)]],
    ![![(-4), 0, 1, 2], ![0, (-4), 2, 3], ![(-2), 0, 0, 1], ![0, (-2), 1, 1]],
    ![![(-2), 1, 0, 0], ![(-1), (-2), 1, 2], ![(-1), 6, (-3), (-4)], ![5, (-1), (-1), (-2)]],
    ![![(-2), (-1), 1, 2], ![1, (-2), 1, 1], ![(-1), (-6), 3, 5], ![(-5), (-1), 2, 3]]]

/-- **Each `γ_e · I_{tgt e}` lies in `I_{src e}`.** -/
theorem g_mem (e : Fin 6) (k : Fin 4) : g e * bas (tgt e) k ∈ Submodule.span ℤ (Set.range (bas (src e))) := by
  refine mem_of_cert (arrCert e k) ?_
  fin_cases e <;> fin_cases k <;> ext <;>
    simp [Fin.sum_univ_four, g, bas, src, tgt, vI, vO, vLam1, f0, f1, f2, f3, arrCert] <;> norm_num

/-- **At index `4`.** -/
theorem g_idx (e : Fin 6) : |(coordMatrix fun k => g e * bas (tgt e) k).det| = ((2 : ℕ) : ℚ) ^ 2 * |(coordMatrix (bas (src e))).det| := by
  rw [det_coordMatrix_mulLeft, det_bas, det_bas]
  fin_cases e <;> simp [g, src, tgt, nrd_eq_def] <;> norm_num

/-- The arrow `e` as a step of the shtuka with `∞` as a leg. -/
def arrow (e : Fin 6) : InfModification (Fin 4) :=
  stepMod ha hb (bas (src e)) (bas (tgt e)) (hbas _) (hbas _) (g e) (g_pos e) (g_mem e) 2 (g_idx e)

/-- **The supersingular network at `11`, as lattices.** -/
def net : HeckeNetwork (Fin 4) (Fin 2) (Fin 6) where
  src := src
  tgt := tgt
  lat x := Submodule.span ℤ (Set.range (realBasis ha hb (bas x) (hbas x)))
  arrow := arrow
  start _ := rfl
  finish e := stepMod_finish ha hb _ _ _ _ _ _ _ _ _

theorem arrow_down_up (e : Fin 6) : (arrow e).down = 4 ∧ (arrow e).up = 1 :=
  stepMod_down_up ha hb _ _ _ _ _ _ _ _ _

theorem arrow_degChange (e : Fin 6) : (arrow e).degChange = -Real.log 4 := by
  rw [RH.AbsoluteShtuka.LegModification.degChange, (arrow_down_up e).1, (arrow_down_up e).2]
  simp

theorem arrow_scale (e : Fin 6) : (arrow e).scale = ((nrd (g e) : ℚ) : ℝ)⁻¹ := rfl

/-- **The two classes differ in degree by `log 4`.** -/
theorem deg_diff : net.deg 1 - net.deg 0 = -Real.log 4 := by
  have hab : (0 : ℝ) < ((-1 : ℚ) : ℝ) * ((-(4 * ((2 : ℤ) : ℚ) + 3) : ℚ) : ℝ) := by norm_num
  have h1 : ZLattice.covolume (net.lat 1) = |(((coordMatrix (bas 1)).det : ℚ) : ℝ)| * (((-1 : ℚ) : ℝ) * ((-(4 * ((2 : ℤ) : ℚ) + 3) : ℚ) : ℝ)) :=
    covolume_realBasis ha hb (bas 1) (hbas 1)
  have h0 : ZLattice.covolume (net.lat 0) = |(((coordMatrix (bas 0)).det : ℚ) : ℝ)| * (((-1 : ℚ) : ℝ) * ((-(4 * ((2 : ℤ) : ℚ) + 3) : ℚ) : ℝ)) :=
    covolume_realBasis ha hb (bas 0) (hbas 0)
  rw [det_bas] at h0 h1
  simp only [HeckeNetwork.deg, arDeg, h0, h1]
  have e1 : |(((![1 / 4, 1] : Fin 2 → ℚ) 1 : ℚ) : ℝ)| = 4 * |(((![1 / 4, 1] : Fin 2 → ℚ) 0 : ℚ) : ℝ)| := by norm_num
  rw [e1, mul_assoc, Real.log_mul (by norm_num) (mul_ne_zero (by norm_num) hab.ne')]
  ring

/-- The circulation `O → I → O`. -/
def cyc : Fin 6 → ℝ := ![0, 1, 0, 1, 0, 0]

theorem div_cyc : div net.src net.tgt cyc = 0 := by
  funext x
  fin_cases x <;> simp [div, Fin.sum_univ_succ, net, src, tgt, cyc]

/-- **The supersingular network at `11`.** -/
theorem eleven :
    IsMaximalOrder (Lam1 2) ∧ (∀ m, vI m ∈ Submodule.span ℤ (Set.range vO)) ∧
      (∀ m n, vI m * vO n ∈ Submodule.span ℤ (Set.range vI)) ∧
      (¬ ∃ γ : B, Submodule.span ℤ (Set.range fun m => γ * vO m) = Submodule.span ℤ (Set.range vI)) ∧
      (fun x y => (univ.filter fun e => src e = x ∧ tgt e = y).card) = ![![1, 2], ![3, 0]] ∧
      (∀ e, (net.arrow e).degChange = -Real.log 4) ∧ net.deg 1 - net.deg 0 = -Real.log 4 ∧
      (∀ n : Fin 6 → ℝ, div net.src net.tgt n = 0 → ∑ e, n e * net.change e = 0) ∧
      ∑ e, cyc e * (net.arrow e).degChange = -2 * Real.log 4 ∧
      ¬ ∃ φ : Fin 2 → ℝ, ∀ e, (net.arrow e).degChange = φ (net.tgt e) - φ (net.src e) := by
  refine ⟨maximal, I_sub_O, I_ideal, two_classes, brandt, arrow_degChange, deg_diff, fun n hn => kirchhoff net n hn, ?_, ?_⟩
  · simp only [Fin.sum_univ_six, cyc]
    change _ * (arrow 0).degChange + _ * (arrow 1).degChange + _ * (arrow 2).degChange + _ * (arrow 3).degChange +
      _ * (arrow 4).degChange + _ * (arrow 5).degChange = _
    simp only [arrow_degChange]
    simp
    ring
  · refine no_finite_potential net cyc div_cyc ?_
    simp only [Fin.sum_univ_six, cyc]
    change _ * Real.log (arrow 0).scale + _ * Real.log (arrow 1).scale + _ * Real.log (arrow 2).scale +
      _ * Real.log (arrow 3).scale + _ * Real.log (arrow 4).scale + _ * Real.log (arrow 5).scale ≠ 0
    simp only [arrow_scale]
    simp [g, nrd_eq_def]
    norm_num

end RH.ZerosBalance.Eleven
