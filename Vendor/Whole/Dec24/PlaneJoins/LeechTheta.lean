import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.ThetaPair
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Rigidity.Classify.Niemeier.RootlessCase.ThetaMF
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Uniqueness.Rigidity.Classify.Niemeier.FullRank.UnimodularIsZLattice

/-!
# The theta function of the Leech lattice, and of every even unimodular lattice of `ℝ²⁴`

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree" (item 6, continued: the
functions behind the counts of `RH.PlaneJoins.theta_contrast`).

**Any two lattices.** For `L ⊂ ℝ²⁴` even and unimodular (the Sphere-Packing corpus's `EvenNormSq`, `Unimodular`; discreteness
and full rank follow: `discrete_of_even`, `isZLattice_of_unimodular_work`), `rR L m` counts the vectors with `‖v‖² = 2m`.
* `hasSum_theta_real`, `latMF`, `latMF_coeff`: the corpus's `thetaSeriesUHP L` is a modular form of weight 12
  (`thetaSeries_is_modularForm_weight12`, used by name) whose coefficients are the counts.
* **`lattice_theta`**: `Θ_L = Θ_Λ + r_L(1) Δ`, with `Θ_Λ = RH.LeechLock.ThetaLeech`.
* **`lattice_theta_sub`**, **`lattice_theta_isCuspForm`**: the difference of two such theta series is `(r_L(1) − r_L'(1)) Δ`, a
  cusp form. `lattice_count`, `lattice_count_of_roots`: the number of roots decides every shell.
* **`lattice_shell_two`**: `r(2) + 24 r(1) = 196560`.

**The rank-24 table.** `theta24_first`: the first coefficient of each of the 24 classes of `RH.ShtukaThree.theta24` is its root
count, `24 h` (`RH.Rank24Ladder.niemeier_roots`). **`theta24_iff_roots`**: the entries of class `i` below 12 count the vectors of
`L` exactly when `L` has `24 hᵢ` roots. **`ten_classes`**: ten of the 24 root counts (`D24`, `D16E8`, `E8³`, `D12²`, `D10E7²`, `D8³`,
`D6⁴`, `D4⁶`, `A1²⁴`, Leech) on lattices: Construction A of nine Type II codes, eight of them written here with kernel checks
(`typeII_codeG`, `codeG_roots`), and `leechQ`.

**One Leech lattice.** `toR24`: `q ↦ q/√2`. **`mem_leech_iff`**, **`leech_identification`**: it carries `leechQ` onto `RH.LeechLattice.Λ`,
which is the port's `LeechLattice`, and `½ x · y` to the inner product; no other isometry is needed.

**Its theta function.** **`theta_leechQ`**: `Σ_{x ∈ leechQ} e^{πiτ (½ x · x)} = ThetaLeech(τ) = E₄(τ)³ − 720 Δ(τ)`.
**`leechQ_shell`**, `leechQ_shell_sigma`: in every shell the count is the coefficient, `(65520/691)(σ₁₁(m) − τ(m))`.
**`leech_theta_contrast`**: `Λ` and `N(A₁²⁴)` are one lattice at rank 26, not isometric at rank 24, and their theta functions
differ by `48 Δ` at every point of the upper half plane.

Why it is here: `RH.LeechLattice` cites as not proved that `E₁₂ − (65520/691) Δ` is the theta series of its `Λ`, and
`RH.ShtukaThree` that `θ_L = Θ_Λ + r_L Δ`; these are those statements.

Not here: the other fourteen root counts of the table on lattices (they are not Construction A of a doubly-even binary code
in this file's list); that an even unimodular lattice of `ℝ²⁴` must have one of the 24 root counts (Niemeier); that the ten
lattices are the Niemeier lattices of those names, which is a statement about their root systems, not their counts.
-/

set_option autoImplicit false

namespace RH.PlaneJoins

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.CodeLadder RH.LeechLattice
open SPPort.SpherePacking.Dim24.Uniqueness.RigidityClassify
open SPPort.SpherePacking.Dim24 (EvenNormSq Unimodular leech_evenNormSq leech_unimodular)

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-! ## 1. Any even unimodular lattice of `ℝ²⁴` -/

section Real24

open Complex UpperHalfPlane
open scoped Real MatrixGroups ModularForm

/-- An even lattice is discrete: two of its points are at distance at least 1. -/
theorem discrete_of_even {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) : DiscreteTopology L := by
  refine DiscreteTopology.of_forall_le_dist (r := 1) one_pos fun x y hxy => ?_
  obtain ⟨n, hn⟩ := hE _ (L.sub_mem x.2 y.2)
  have hne : (x : ℝ²⁴) - y ≠ 0 := sub_ne_zero.2 fun h => hxy (Subtype.ext h)
  have hpos : 0 < ‖(x : ℝ²⁴) - y‖ := norm_pos_iff.2 hne
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp only [Nat.cast_zero, mul_zero] at hn
      nlinarith
    · exact h
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [Subtype.dist_eq, dist_eq_norm]
  nlinarith

/-- The number of vectors of norm `2m` of a lattice in `ℝ²⁴`: the corpus's `thetaShell`, counted. -/
noncomputable def rR (L : Submodule ℤ ℝ²⁴) (m : ℕ) : ℕ := (thetaShell L m).ncard

theorem rR_eq_thetaCoeff (L : Submodule ℤ ℝ²⁴) [DiscreteTopology L] (m : ℕ) : rR L m = thetaCoeff L m :=
  Set.ncard_eq_toFinset_card _ (finite_thetaShell (L := L) m)

theorem rR_zero {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) : rR L 0 = 1 := by
  have := discrete_of_even hE
  rw [rR_eq_thetaCoeff, thetaCoeff_zero]

/-- **The `q`-expansion of the corpus's theta series is the series of shell counts**, for every even lattice that spans. -/
theorem hasSum_theta_real {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L) (τ : UpperHalfPlane) :
    HasSum (fun m : ℕ => (rR L m : ℂ) • Function.Periodic.qParam 1 (τ : ℂ) ^ m) (thetaSeriesUHP L τ) := by
  have := discrete_of_even hE
  have : IsZLattice ℝ L := IsZLatticeOfUnimodular.isZLattice_of_unimodular_work (L := L) hU
  choose f hf using fun x : L => hE x x.2
  have h := (summable_thetaTerm (L := L) τ.im_pos).hasSum
  have h' : HasSum (fun x : L => (fun m : ℕ => Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f x)) (thetaSeriesUHP L τ) := by
    refine h.congr_fun fun x => ?_
    simp only [Function.Periodic.qParam, thetaTerm]
    rw [hf x, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine (RH.CascadeBridge.D16Rung.hasSum_fibre_gen f _ h').congr_fun fun m => ?_
  rw [smul_eq_mul]
  congr 2
  rw [rR, ← Nat.card_coe_set_eq]
  refine Nat.card_congr ⟨fun y => ⟨⟨y.1, y.2.1⟩, ?_⟩, fun y => ⟨y.1.1, y.1.2, ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · have h1 := (hf ⟨y.1, y.2.1⟩).symm.trans y.2.2
    have h2 : (f ⟨y.1, y.2.1⟩ : ℝ) = m := by linarith
    exact_mod_cast h2
  · have h1 := hf y.1
    have h2 : f y.1 = m := y.2
    rw [h1, h2]

/-- The corpus's modularity (`thetaSeries_is_modularForm_weight12`), on `𝒮ℒ` and with no instance hypotheses. -/
theorem exists_thetaForm {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L) :
    ∃ F : ModularForm 𝒮ℒ 12, ∀ τ : UpperHalfPlane, F τ = thetaSeriesUHP L τ := by
  have := discrete_of_even hE
  have : IsZLattice ℝ L := IsZLatticeOfUnimodular.isZLattice_of_unimodular_work (L := L) hU
  have h := NiemeierRootless.thetaSeries_is_modularForm_weight12 (L := L) hE hU
  rwa [CongruenceSubgroup.Gamma_one_coe_eq_SL] at h

/-- **The theta form of an even unimodular lattice of `ℝ²⁴`.** -/
noncomputable def latMF {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L) : ModularForm 𝒮ℒ 12 :=
  (exists_thetaForm hE hU).choose

theorem latMF_apply {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L) (τ : UpperHalfPlane) :
    latMF hE hU τ = thetaSeriesUHP L τ := (exists_thetaForm hE hU).choose_spec τ

theorem latMF_coeff {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L) (m : ℕ) :
    (qExpansion 1 (latMF hE hU)).coeff m = (rR L m : ℂ) :=
  (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL (f := latMF hE hU)
    (fun τ => by rw [latMF_apply]; exact hasSum_theta_real hE hU τ) m).symm

/-- **`Θ_L = Θ_Λ + r_L(1) Δ` for every even unimodular lattice of `ℝ²⁴`**, `Θ_Λ` the tree's `RH.LeechLock.ThetaLeech`. -/
theorem lattice_theta {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L) (τ : UpperHalfPlane) :
    thetaSeriesUHP L τ = RH.LeechLock.ThetaLeech τ + (rR L 1 : ℂ) * ModularForm.discriminant τ := by
  have h1 := weight_twelve_sub (latMF hE hU) RH.LeechLock.ThetaLeech
    (by rw [latMF_coeff, rR_zero hE, RH.LeechLock.leech_coeff_zero, Nat.cast_one]) τ
  rw [latMF_coeff, RH.LeechLock.leech_coeff_one, sub_zero, latMF_apply] at h1
  linear_combination h1

/-- **The difference of two theta series is the difference of the root counts times `Δ`**, for any two even unimodular
lattices of `ℝ²⁴`. -/
theorem lattice_theta_sub {L L' : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L) (hE' : EvenNormSq L')
    (hU' : Unimodular L') (τ : UpperHalfPlane) :
    thetaSeriesUHP L τ - thetaSeriesUHP L' τ = ((rR L 1 : ℂ) - rR L' 1) * ModularForm.discriminant τ := by
  rw [lattice_theta hE hU, lattice_theta hE' hU']
  ring

/-- **The difference is a cusp form.** -/
theorem lattice_theta_isCuspForm {L L' : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L)
    (hE' : EvenNormSq L') (hU' : Unimodular L') : ModularForm.IsCuspForm (latMF hE hU - latMF hE' hU') := by
  rw [ModularForm.isCuspForm_iff_coeffZero_eq_zero, FunLike.coe_sub,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub, latMF_coeff, latMF_coeff, rR_zero hE,
    rR_zero hE', sub_self]

/-- In every shell: `r_L(m) = r_Λ(m) + r_L(1) τ(m)`. -/
theorem lattice_count {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L) (m : ℕ) :
    (rR L m : ℂ) = (qExpansion 1 RH.LeechLock.ThetaLeech).coeff m + (rR L 1 : ℂ) * RH.LeechLock.tau m := by
  have hfun : ⇑(latMF hE hU - RH.LeechLock.ThetaLeech) = (rR L 1 : ℂ) • ModularForm.discriminant := by
    funext τ
    have := lattice_theta hE hU τ
    show latMF hE hU τ - RH.LeechLock.ThetaLeech τ = (rR L 1 : ℂ) * ModularForm.discriminant τ
    rw [latMF_apply]
    linear_combination this
  have hsmul : qExpansion 1 ((rR L 1 : ℂ) • ModularForm.discriminant) =
      (rR L 1 : ℂ) • qExpansion 1 (ModularForm.discriminant) := by
    simpa using ModularForm.qExpansion_smul (Γ := 𝒮ℒ) (k := 12) one_pos one_mem_strictPeriods_SL (rR L 1 : ℂ)
      CuspForm.discriminant
  have hq : qExpansion 1 ⇑(latMF hE hU) - qExpansion 1 ⇑RH.LeechLock.ThetaLeech =
      (rR L 1 : ℂ) • qExpansion 1 (ModularForm.discriminant) := by
    rw [← hsmul, ← hfun, FunLike.coe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL]
  have hc := congrArg (PowerSeries.coeff m) hq
  rw [map_sub, latMF_coeff, map_smul, smul_eq_mul] at hc
  have ht : RH.LeechLock.tau m = (qExpansion 1 (ModularForm.discriminant)).coeff m := rfl
  rw [ht]
  linear_combination hc

/-- **The number of roots decides the theta series**: equal root counts, equal counts in every shell. -/
theorem lattice_count_of_roots {L L' : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L)
    (hE' : EvenNormSq L') (hU' : Unimodular L') (h : rR L 1 = rR L' 1) (m : ℕ) : rR L m = rR L' m := by
  have : (rR L m : ℂ) = rR L' m := by rw [lattice_count hE hU, lattice_count hE' hU', h]
  exact_mod_cast this

/-- **`r(2) + 24 r(1) = 196560`** for every even unimodular lattice of `ℝ²⁴`; with no roots this is the corpus's
`thetaCoeff_two_eq_196560_of_even_unimodular_rootless`. -/
theorem lattice_shell_two {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L) :
    rR L 2 + 24 * rR L 1 = 196560 := by
  have h := lattice_count hE hU 2
  have ht : RH.LadderRing.tauc 2 = -24 := by decide +kernel
  rw [RH.LeechLock.leech_coeff_thermo47.2.1, RH.LeechLock.tau_eq_tauc (by norm_num), ht] at h
  have h' : ((rR L 2 + 24 * rR L 1 : ℕ) : ℂ) = ((196560 : ℕ) : ℂ) := by
    push_cast at h ⊢
    linear_combination h
  exact_mod_cast h'

/-! ## 2. The rank-24 genus table -/

/-- The first coefficient of each class of the table is its root count, `24 h` (`RH.Rank24Ladder.niemeier_roots`). -/
theorem theta24_first (i : Fin 24) : RH.ShtukaThree.theta24 i 1 = (RH.Rank24Ladder.niemeier.get i).rootCount ∧
    RH.ShtukaThree.theta24 i 1 = 24 * (RH.Rank24Ladder.niemeier.get i).coxeter :=
  ⟨RH.ShtukaThree.theta24_one i, (RH.ShtukaThree.theta24_one i).trans
    (RH.Rank24Ladder.niemeier_roots _ (List.get_mem _ _))⟩

/-- **The table is the theta series of any lattice with that many roots**: for an even unimodular `L ⊂ ℝ²⁴` and a class
`i` of the 24, the entries `theta24 i m`, `m < 12`, count the vectors of `L` exactly when `L` has `24 hᵢ` roots. -/
theorem theta24_iff_roots {L : Submodule ℤ ℝ²⁴} (hE : EvenNormSq L) (hU : Unimodular L) (i : Fin 24) :
    (∀ m < 12, RH.ShtukaThree.theta24 i m = rR L m) ↔ rR L 1 = 24 * (RH.Rank24Ladder.niemeier.get i).coxeter := by
  constructor
  · intro h
    rw [← h 1 (by norm_num), (theta24_first i).2]
  · intro h m hm
    have hr : RH.ShtukaThree.roots24 i = rR L 1 := by
      rw [h, ← (theta24_first i).2, RH.ShtukaThree.theta24_one]
    have : (RH.ShtukaThree.theta24 i m : ℂ) = rR L m := by
      rw [RH.ShtukaThree.theta24_eq_leech i hm, lattice_count hE hU, hr]
    exact_mod_cast this

end Real24

/-! ## 3. `leechQ` is the corpus's Leech lattice -/

/-- `ℚ²⁴ → ℝ²⁴`, `q ↦ q/√2`. -/
noncomputable def toR24 (q : Fin 24 → ℚ) : ℝ²⁴ := (Real.sqrt 2)⁻¹ • WithLp.toLp 2 fun i => (q i : ℝ)

/-- **It is an isometry for `½ x · y`.** -/
theorem inner_toR24 (q q' : Fin 24 → ℚ) : inner ℝ (toR24 q) (toR24 q') = ((halfDot 24 q q' : ℚ) : ℝ) := by
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  unfold toR24
  rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct, ← mul_assoc, h2,
    halfDot_apply]
  simp only [star_trivial, dotProduct]
  push_cast
  rw [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem norm_sq_toR24 (q : Fin 24 → ℚ) : ‖toR24 q‖ ^ 2 = ((halfDot 24 q q : ℚ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_toR24]

theorem toR24_injective : Function.Injective toR24 := by
  intro q q' h
  have h0 : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.2 (by norm_num))
  have h1 := smul_right_injective ℝ²⁴ h0 h
  funext i
  have h2 := congrArg (fun v : ℝ²⁴ => v i) h1
  simpa using h2

/-- The two coordinates agree: `x/2 ↦ x/√8`. -/
theorem toR24_leech (x : Fin 24 → ℤ) : toR24 ((2 : ℚ)⁻¹ • RH.D16Rung.toQ 24 x) = leechVec x := by
  have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ext i
  simp only [toR24, leechVec, h8, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, toQ_apply]
  push_cast
  rw [mul_inv]
  ring

/-- **`leechQ` is the Leech lattice of the tree and of the corpus**: `q ↦ q/√2` carries it onto `Λ`, the port's
`LeechLattice`. -/
theorem mem_leech_iff (v : ℝ²⁴) : v ∈ Λ ↔ ∃ q ∈ leechQ, toR24 q = v := by
  rw [mem_Λ_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, mem_leechQ.2 ⟨x, hx, rfl⟩, toR24_leech x⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_leechQ.1 hq
    exact ⟨x, hx, toR24_leech x⟩

/-- The bijection. -/
noncomputable def leechEquiv : leechQ ≃ Λ :=
  Equiv.ofBijective (fun q => ⟨toR24 q, (mem_leech_iff _).2 ⟨q, q.2, rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (toR24_injective (congrArg Subtype.val h)), fun v => by
      obtain ⟨q, hq, h⟩ := (mem_leech_iff v).1 v.2
      exact ⟨⟨q, hq⟩, Subtype.ext h⟩⟩

theorem leechEquiv_coe (q : leechQ) : (leechEquiv q : ℝ²⁴) = toR24 q := rfl

/-- **One object**: additive, onto, and `⟨·, ·⟩` on `Λ` is `½ x · y` on `leechQ`. -/
theorem leech_identification :
    (∀ q q' : leechQ, leechEquiv (q + q') = leechEquiv q + leechEquiv q') ∧
      ∀ q q' : leechQ, inner ℝ (leechEquiv q : ℝ²⁴) (leechEquiv q') = ((halfDot 24 q q' : ℚ) : ℝ) := by
  refine ⟨fun q q' => Subtype.ext ?_, fun q q' => inner_toR24 q q'⟩
  show toR24 (q + q') = toR24 q + toR24 q'
  unfold toR24
  rw [← smul_add]
  congr 1
  ext i
  simp

/-- The shells correspond. -/
theorem rL_leechQ_eq (m : ℕ) : rL leechQ m = rR Λ m := by
  rw [rL, rR, ← Set.ncard_image_of_injective _ toR24_injective]
  congr 1
  ext v
  constructor
  · rintro ⟨q, ⟨hq, h⟩, rfl⟩
    refine ⟨(mem_leech_iff _).2 ⟨q, hq, rfl⟩, ?_⟩
    rw [norm_sq_toR24, h]
    push_cast
    rfl
  · rintro ⟨hv, h⟩
    obtain ⟨q, hq, rfl⟩ := (mem_leech_iff v).1 hv
    refine ⟨q, ⟨hq, ?_⟩, rfl⟩
    rw [norm_sq_toR24] at h
    exact_mod_cast h

/-! ## 4. The theta function of the Leech lattice -/

section LeechTheta

open Complex UpperHalfPlane
open scoped Real MatrixGroups ModularForm

/-- `Λ` has no roots, by `leechQ_shell_one`. -/
theorem rR_leech_one : rR Λ 1 = 0 := by rw [← rL_leechQ_eq, leechQ_shell_one]

/-- The theta function of a lattice in `ℚⁿ` for `½ x · y`; on `latA gen` it is `thetaA gen`. -/
noncomputable def thetaL {n : ℕ} (L : AddSubgroup (Fin n → ℚ)) (τ : ℂ) : ℂ :=
  ∑' x : L, cexp (π * Complex.I * τ * ((halfDot n x x : ℚ) : ℂ))

theorem thetaL_latA {n k : ℕ} (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (τ : ℂ) : thetaL (latA gen) τ = thetaA gen τ :=
  rfl

/-- The lattice sum over `leechQ` is the corpus's theta series of `LeechLattice`. -/
theorem thetaL_leechQ_eq (τ : UpperHalfPlane) : thetaL leechQ τ = thetaSeriesUHP Λ τ := by
  show _ = ∑' z : Λ, thetaTerm Λ τ z
  rw [thetaL, ← leechEquiv.tsum_eq]
  refine tsum_congr fun q => ?_
  rw [thetaTerm, leechEquiv_coe, norm_sq_toR24]
  congr 1
  push_cast
  ring

/-- **`Θ_{leechQ} = ThetaLeech = E₄³ − 720 Δ`**, as functions on the upper half plane. -/
theorem theta_leechQ (τ : UpperHalfPlane) :
    thetaL leechQ τ = RH.LeechLock.ThetaLeech τ ∧
      thetaL leechQ τ = (ModularForm.E₄ : ModularForm 𝒮ℒ 4) τ ^ 3 - 720 * ModularForm.discriminant τ := by
  have h1 : thetaL leechQ τ = RH.LeechLock.ThetaLeech τ := by
    rw [thetaL_leechQ_eq, lattice_theta leech_evenNormSq leech_unimodular, rR_leech_one]
    simp
  refine ⟨h1, h1.trans ?_⟩
  rw [← RH.LeechLock.leechForm_eq_thetaLeech, RH.LadderRing.leechForm_apply_vendored,
    RH.DLadder.thetaE8MF_eq_E4_vendored]

/-- **In every shell `leechQ` has as many vectors as the coefficient of `ThetaLeech`.** -/
theorem leechQ_shell (m : ℕ) : (rL leechQ m : ℂ) = (qExpansion 1 RH.LeechLock.ThetaLeech).coeff m := by
  rw [rL_leechQ_eq, lattice_count leech_evenNormSq leech_unimodular, rR_leech_one]
  simp

/-- `691 r_Λ(m) = 65520 (σ₁₁(m) − τ(m))`. -/
theorem leechQ_shell_sigma {m : ℕ} (hm : m ≠ 0) :
    691 * (rL leechQ m : ℂ) = 65520 * ((ArithmeticFunction.sigma 11 m : ℂ) - RH.LeechLock.tau m) := by
  rw [leechQ_shell, RH.LeechLock.leech_coeff hm]
  ring

/-- **The contrast at rank 24, on functions**: `Λ` and `N(A₁²⁴)` are one lattice at rank 26 and not isometric; their theta
functions differ by `48 Δ`, the 48 roots, and `Δ` has no zero. -/
theorem leech_theta_contrast :
    IsIsomU (halfDot 24) leechQ (latA golayLeech) ∧ ¬ IsIsom (latA golayLeech) leechQ ∧
      ∀ τ : UpperHalfPlane, thetaL (latA golayLeech) τ - thetaL leechQ τ = 48 * ModularForm.discriminant τ ∧
        thetaL (latA golayLeech) τ ≠ thetaL leechQ τ := by
  refine ⟨leech_one_lattice.1, leech_one_lattice.2.2, fun τ => ?_⟩
  have h : thetaL (latA golayLeech) τ - thetaL leechQ τ = 48 * ModularForm.discriminant τ := by
    rw [thetaL_latA, theta_twentyfour typeII_golay, (theta_leechQ τ).1, roots_twentyfour.1]
    push_cast
    ring
  refine ⟨h, fun h0 => ?_⟩
  rw [h0, sub_self] at h
  exact mul_ne_zero (by norm_num) (ModularForm.discriminant_ne_zero τ) h.symm

end LeechTheta

/-! ## 5. Ten classes of the table on lattices -/

/-- Bases, as bit masks, of eight Type II codes of length 24 with weight-4 words spanning `d₂₄`, `d₁₆ ⊕ e₈`, `e₈³`, `d₁₂²`,
`d₁₀ ⊕ e₇²`, `d₈³`, `d₆⁴`, `d₄⁶`. -/
def codeM : Fin 8 → Fin 12 → ℕ := ![
  ![11184809, 6990506, 12582924, 12582960, 12583104, 12583680, 12585984, 12595200, 12632064, 12779520, 13369344, 15728640],
  ![43689, 27306, 49164, 49200, 49344, 49920, 52224, 61440, 6881280, 11141120, 13369344, 15728640],
  ![105, 170, 204, 240, 26880, 43520, 52224, 61440, 6881280, 11141120, 13369344, 15728640],
  ![6990505, 12585642, 11182092, 11182128, 11182272, 11182848, 11185152, 12595200, 12632064, 12779520, 13369344, 15728640],
  ![53929, 6816426, 6869004, 6869040, 6869184, 6869760, 87040, 104448, 122880, 11141120, 13369344, 15728640],
  ![12632233, 11141290, 6995980, 6996016, 6996160, 11184384, 11168256, 52224, 61440, 12779520, 13369344, 15728640],
  ![7012393, 12689450, 11182092, 11182128, 11209280, 12757632, 6923008, 6925312, 208896, 245760, 13369344, 15728640],
  ![6971401, 13410314, 10928140, 13287568, 6725792, 11296960, 7129344, 13003264, 11185152, 61440, 983040, 15728640]]

/-- Their pivot columns. -/
def codePiv : Fin 8 → Fin 12 → ℕ := ![
  ![0, 1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20], ![0, 1, 2, 4, 6, 8, 10, 12, 16, 17, 18, 20],
  ![0, 1, 2, 4, 8, 9, 10, 12, 16, 17, 18, 20], ![0, 1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20],
  ![0, 1, 2, 4, 6, 8, 10, 11, 13, 17, 18, 20], ![0, 1, 2, 4, 6, 8, 9, 10, 12, 16, 18, 20],
  ![0, 1, 2, 4, 6, 7, 8, 10, 12, 14, 18, 20], ![0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 16, 20]]

/-- The class of the table with the same number of roots. -/
def codeIdx : Fin 8 → Fin 24 := ![0, 1, 2, 4, 6, 8, 13, 18]

/-- The generator matrices. -/
def codeG (c : Fin 8) : Matrix (Fin 12) (Fin 24) (ZMod 2) := maskGen 24 (codeM c)

theorem codeG_orth : ∀ c, codeG c * (codeG c)ᵀ = 0 := by decide +kernel

theorem codeG_R : ∀ c, codeG c * (Matrix.of fun (j : Fin 24) (i : Fin 12) =>
    if (j : ℕ) = codePiv c i then (1 : ZMod 2) else 0) = 1 := by decide +kernel

theorem codeG_rows : ∀ c i, 4 ∣ wt (codeG c i) := by decide +kernel

theorem typeII_codeG (c : Fin 8) : TypeII (codeG c) 3 :=
  ⟨codeG_orth c, ⟨_, codeG_R c⟩, rfl, rfl, codeG_rows c⟩

theorem codeG_count : ∀ c, (Finset.filter (fun a => popCount 24 (spanMask 12 (codeM c) a) = 4) (Finset.range (2 ^ 12))).card =
    (![66, 42, 42, 30, 24, 18, 12, 6] : Fin 8 → ℕ) c := by decide +kernel

/-- **Their roots**: `48 + 16 A₄`, the root count of the class. -/
theorem codeG_roots (c : Fin 8) : rA (codeG c) 1 = RH.ShtukaThree.roots24 (codeIdx c) := by
  rw [rA_one (typeII_codeG c).inj (typeII_codeG c).dbl, codeG, wcount_maskGen, codeG_count]
  revert c
  decide +kernel

/-- **Eight classes of the table are theta series of lattices**: with `theta24_real` (`N(A₁²⁴)`) and `theta24_leechQ`, ten. -/
theorem theta24_codeG (c : Fin 8) {m : ℕ} (hm : m < 12) :
    RH.ShtukaThree.theta24 (codeIdx c) m = rL (latA (codeG c)) m := by
  have h : (RH.ShtukaThree.theta24 (codeIdx c) m : ℂ) = (rA (codeG c) m : ℂ) := by
    rw [RH.ShtukaThree.theta24_eq_leech _ hm, rA_twentyfour (typeII_codeG c), codeG_roots]
  exact_mod_cast h

/-- The Leech class. -/
theorem theta24_leechQ {m : ℕ} (hm : m < 12) : RH.ShtukaThree.theta24 23 m = rL leechQ m := by
  have h : (RH.ShtukaThree.theta24 23 m : ℂ) = (rL leechQ m : ℂ) := by
    rw [RH.ShtukaThree.theta24_leech hm, leechQ_shell]
  exact_mod_cast h

/-- `leechQ` is integral and even for `½ x · y`. -/
theorem leechQ_even : IsIntegral (halfDot 24) leechQ ∧ IsEven (halfDot 24) leechQ := by
  constructor
  · intro x hx y hy
    obtain ⟨m, hm⟩ := SPPort.SpherePacking.Dim24.leech_integral _ _ ((mem_leech_iff _).2 ⟨x, hx, rfl⟩)
      ((mem_leech_iff _).2 ⟨y, hy, rfl⟩)
    refine ⟨m, ?_⟩
    rw [inner_toR24] at hm
    exact_mod_cast hm
  · intro x hx
    obtain ⟨m, hm⟩ := leech_evenNormSq _ ((mem_leech_iff _).2 ⟨x, hx, rfl⟩)
    refine ⟨m, ?_⟩
    rw [norm_sq_toR24] at hm
    exact_mod_cast hm

/-- **Ten of the 24 root counts on lattices**: for the classes of `D24`, `D16E8`, `E8³`, `D12²`, `D10E7²`, `D8³`, `D6⁴`, `D4⁶`,
`A1²⁴` and Leech there is an integral even lattice of `ℚ²⁴` with `24 h` roots whose shells below 12 are the table's. -/
theorem ten_classes (i : Fin 24) (hi : i ∈ ({0, 1, 2, 4, 6, 8, 13, 18, 22, 23} : Finset (Fin 24))) :
    ∃ L : AddSubgroup (Fin 24 → ℚ), IsIntegral (halfDot 24) L ∧ IsEven (halfDot 24) L ∧
      rL L 1 = 24 * (RH.Rank24Ladder.niemeier.get i).coxeter ∧
      ∀ m < 12, RH.ShtukaThree.theta24 i m = rL L m := by
  have hcases : (∃ c, i = codeIdx c) ∨ i = 22 ∨ i = 23 := by
    revert i
    decide
  have key : ∀ L : AddSubgroup (Fin 24 → ℚ), IsIntegral (halfDot 24) L ∧ IsEven (halfDot 24) L →
      (∀ m < 12, RH.ShtukaThree.theta24 i m = rL L m) → ∃ L : AddSubgroup (Fin 24 → ℚ),
      IsIntegral (halfDot 24) L ∧ IsEven (halfDot 24) L ∧
      rL L 1 = 24 * (RH.Rank24Ladder.niemeier.get i).coxeter ∧ ∀ m < 12, RH.ShtukaThree.theta24 i m = rL L m :=
    fun L h h' => ⟨L, h.1, h.2, (h' 1 (by norm_num)).symm.trans (theta24_first i).2, h'⟩
  have hcode : ∀ {gen : Matrix (Fin 12) (Fin 24) (ZMod 2)}, TypeII gen 3 →
      IsIntegral (halfDot 24) (latA gen) ∧ IsEven (halfDot 24) (latA gen) := fun h =>
    ⟨latA_integral h.orth, latA_even fun _ hy => constrA_even_of_doublyEven _ h.dbl hy⟩
  have hc : ∀ c : Fin 8, i = codeIdx c → _ := fun c h =>
    key (latA (codeG c)) (hcode (typeII_codeG c)) fun m hm => by rw [h]; exact theta24_codeG c hm
  rcases hcases with ⟨c, h⟩ | h | h
  · exact hc c h
  · exact key (latA golayLeech) (hcode typeII_golay) fun m hm => by rw [h]; exact (theta24_real hm).2
  · exact key leechQ leechQ_even fun m hm => by rw [h]; exact theta24_leechQ hm

end RH.PlaneJoins

#print axioms RH.PlaneJoins.discrete_of_even
#print axioms RH.PlaneJoins.hasSum_theta_real
#print axioms RH.PlaneJoins.exists_thetaForm
#print axioms RH.PlaneJoins.latMF_coeff
#print axioms RH.PlaneJoins.lattice_theta
#print axioms RH.PlaneJoins.lattice_theta_sub
#print axioms RH.PlaneJoins.lattice_theta_isCuspForm
#print axioms RH.PlaneJoins.lattice_count
#print axioms RH.PlaneJoins.lattice_count_of_roots
#print axioms RH.PlaneJoins.lattice_shell_two
#print axioms RH.PlaneJoins.theta24_first
#print axioms RH.PlaneJoins.theta24_iff_roots
#print axioms RH.PlaneJoins.inner_toR24
#print axioms RH.PlaneJoins.mem_leech_iff
#print axioms RH.PlaneJoins.leech_identification
#print axioms RH.PlaneJoins.rL_leechQ_eq
#print axioms RH.PlaneJoins.thetaL_leechQ_eq
#print axioms RH.PlaneJoins.theta_leechQ
#print axioms RH.PlaneJoins.leechQ_shell
#print axioms RH.PlaneJoins.leechQ_shell_sigma
#print axioms RH.PlaneJoins.leech_theta_contrast
#print axioms RH.PlaneJoins.typeII_codeG
#print axioms RH.PlaneJoins.codeG_roots
#print axioms RH.PlaneJoins.theta24_codeG
#print axioms RH.PlaneJoins.theta24_leechQ
#print axioms RH.PlaneJoins.leechQ_even
#print axioms RH.PlaneJoins.ten_classes
