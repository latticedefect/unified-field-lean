import Vendor.Whole.Dec24.TwoDTransfer.SeriesKernel
import Vendor.Whole.Dec18.SethWilsonNotes.MigdalJoin

/-!
# The transfer operator of 2D SU(2) lattice Yang–Mills

A slice is `L` spatial links on a periodic chain (`YMCentre.Toy2D.Slice L`, product Haar measure `sliceHaar L`). One time
step of the Wilson cylinder (`YMCentre.Toy2D.rowWeight`) with its `L` time links integrated out is a continuous kernel on
pairs of slices, `sliceKer L β`, and its operator on the real `L²(sliceHaar L)` is `RH.TransferOperator.kerOp`.

* `hasSum_sliceKer`: `K(s, s') = ∑ₖ (κₖ Z_β)^L χₖ(hol s) χₖ(hol s')` for `β > 0`, so `seriesKernel_sliceKer`.
* `sliceKer_hasRatio`, `sliceKer_ratio_attained`, `uniformGap2D`: the operator has the ratio `ĉ₁^L`, reached at
  `χ₁ ∘ hol`, and one `δ > 0` serves every `L`.
* `iter_sliceKer`, `torusZ_eq_cyclic`, `torusZ_spectrum`: the untwisted torus `torusZ m n β 0` is the cyclic integral of
  `n + 1` kernels, and for `n ≥ 1` the sum of the `(n + 1)`-th powers of the eigenvalues of the operator.
* `cyl_eq_chainZ`, `cylZ_eq_inner`, `cylNum_eq_inner`: the cylinder of extent `n` is `n` steps of the chain.
* `hasRatio_of_oneSided`, `toyS_hasRatio`, `toy_uniformGap`: the ℓ² toy operator `toyS` in the same notion.
* `toyEmbed`, `kerOp_toyEmbed`: `eⱼ ↦ χ_{2j} ∘ hol` is an isometry `ℓ² → L²(slice)` carrying `Z_β^L toyS` to the operator.

Why it is here: the 4D open input `RH.TransferOperator.UniformGap` is a statement about `HasRatio` of a kernel operator on
slices. This is the same operator built from the 2D Wilson weight, where the ratio is computed exactly for every `L`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwoDTransfer

open MeasureTheory StatementsV3 YMCentre.Toy2D
open RH.TransferOperator (L2 kerOp cls HasRatio)

/-! ## The kernel -/

theorem continuous_rowIntegrand (L : ℕ) [NeZero L] (β : ℝ) :
    Continuous fun q : (Slice L × Slice L) × Slice L => rowWeight L β q.1.1 (q.2, q.1.2) := by
  have hg : Continuous fun q : (Slice L × Slice L) × Slice L => (q.1.1, (q.2, q.1.2)) := by fun_prop
  have h := (continuous_rowWeight L β).comp hg
  exact h

/-- **The 2D Wilson transfer kernel**: `K(s, s') = ∫ rowWeight(s, (u, s')) du`, the weight of one row of `L` plaquettes
between the slices `s` and `s'` with its `L` time links `u` integrated out. -/
def sliceKer (L : ℕ) [NeZero L] (β : ℝ) : C(Slice L × Slice L, ℝ) :=
  ⟨fun p => ∫ u, rowWeight L β p.1 (u, p.2) ∂(sliceHaar L), by
    have h := continuous_parametric_integral_of_continuous (μ := sliceHaar L) (s := Set.univ)
      (f := fun (p : Slice L × Slice L) (u : Slice L) => rowWeight L β p.1 (u, p.2))
      (continuous_rowIntegrand L β) isCompact_univ
    simpa using h⟩

theorem sliceKer_apply (L : ℕ) [NeZero L] (β : ℝ) (s s' : Slice L) :
    sliceKer L β (s, s') = ∫ u, rowWeight L β s (u, s') ∂(sliceHaar L) := rfl

/-- The character `χₖ` of the holonomy of a slice. -/
def slChar (L k : ℕ) : C(Slice L, ℝ) :=
  ⟨fun s => chiK k (holonomy s), (continuous_chiK k).comp (continuous_holonomy L)⟩

theorem slChar_apply (L k : ℕ) (s : Slice L) : slChar L k s = chiK k (holonomy s) := rfl

theorem slChar_zero (L : ℕ) : slChar L 0 = 1 := by
  ext s
  rw [slChar_apply, chiK_zero]
  rfl

/-- **The characters of the holonomy are orthonormal on a slice.** -/
theorem orthoFamily_slChar (m : ℕ) : OrthoFamily (sliceHaar (m + 1)) (slChar (m + 1)) fun k => (3 : ℝ) ^ k where
  bound k s := abs_chiK_le k (holonomy s)
  one_le k := one_le_pow₀ (by norm_num)
  orth j l := by
    show ∫ s, chiK j (holonomy s) * chiK l (holonomy s) ∂(Measure.pi fun _ => sunHaar 2) = _
    refine (integral_holonomy (m := m) (fun U => chiK j U * chiK l U)
      ((continuous_chiK j).mul (continuous_chiK l))).trans ?_
    exact char_orthonormal openSU2CharacterStatements j l

/-! ## The coefficients -/

theorem cHat_antitone {β : ℝ} (hβ : 0 < β) {j k : ℕ} (h : j ≤ k) : cHat β k ≤ cHat β j := by
  rw [cHat_eq hβ, cHat_eq hβ]
  exact div_le_div_of_nonneg_right ((antitone_nat_of_succ_le (J_succ_le hβ.le)) (Nat.succ_le_succ h)) (J_pos hβ 1).le

theorem cHat_le_one {β : ℝ} (hβ : 0 < β) (k : ℕ) : cHat β k ≤ 1 :=
  (cHat_antitone hβ (Nat.zero_le k)).trans (cHat_zero hβ).le

theorem cHat_one_lt_one {β : ℝ} (hβ : 0 < β) : cHat β 1 < 1 := by
  rw [RH.MigdalJoin.cHat_eq_decayRatio hβ]
  exact RH.ClassGaugeBridge.r1_lt_one (β / 2)

theorem summable_ev {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    Summable fun k => |(kappa β k * Zβ β) ^ (m + 1)| * ((3 : ℝ) ^ k) ^ 2 := by
  have hZ := Zβ_pos β
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((Real.summable_pow_div_factorial (9 * β / 2)).mul_left (Zβ β ^ (m + 1)))
  rw [kappa_eq_cHat openSU2CharacterStatements]
  have h0 := (cHat_pos hβ k).le
  have h1 := cHat_le_one hβ k
  have h2 := cHat_le_factorial hβ k
  have hf : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ k)
  have h3 : (β / 2) ^ k / ((k + 1).factorial : ℝ) ≤ (β / 2) ^ k / (k.factorial : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.factorial_pos k) hf
  have h9 : ((3 : ℝ) ^ k) ^ 2 = 9 ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have h4 : (9 * β / 2) ^ k / (k.factorial : ℝ) = 9 ^ k * ((β / 2) ^ k / (k.factorial : ℝ)) := by
    rw [mul_div_assoc, mul_pow, mul_div_assoc]
  rw [abs_of_nonneg (by positivity), mul_pow, h9, h4]
  calc cHat β k ^ (m + 1) * Zβ β ^ (m + 1) * 9 ^ k ≤ cHat β k * Zβ β ^ (m + 1) * 9 ^ k := by
        gcongr
        exact pow_le_of_le_one h0 h1 (Nat.succ_ne_zero m)
    _ ≤ (β / 2) ^ k / (k.factorial : ℝ) * Zβ β ^ (m + 1) * 9 ^ k := by gcongr; exact h2.trans h3
    _ = Zβ β ^ (m + 1) * (9 ^ k * ((β / 2) ^ k / (k.factorial : ℝ))) := by ring

/-! ## The character series of the kernel -/

/-- **The character series of the transfer kernel** (`β > 0`, `L = m + 1`):
`K(s, s') = ∑ₖ (κₖ Z_β)^L χₖ(hol s) χₖ(hol s')`. -/
theorem hasSum_sliceKer {β : ℝ} (hβ : 0 < β) (m : ℕ) (s s' : Slice (m + 1)) :
    HasSum (fun k => (kappa β k * Zβ β) ^ (m + 1) * (chiK k (holonomy s) * chiK k (holonomy s')))
      (sliceKer (m + 1) β (s, s')) := by
  have hPc : Continuous fun u : Slice (m + 1) => ∏ x : Fin m, plaqWeight β (plaq (m + 1) s (u, s') x.castSucc) := by
    refine continuous_finsetProd _ fun x _ => (continuous_plaqWeight β).comp ?_
    unfold plaq
    fun_prop
  have hQc : Continuous fun u : Slice (m + 1) => plaq (m + 1) s (u, s') (Fin.last m) := by
    unfold plaq
    fun_prop
  obtain ⟨M, hM⟩ := (isCompact_univ.image hPc).isBounded.exists_norm_le
  have hM' : ∀ u : Slice (m + 1), ‖∏ x : Fin m, plaqWeight β (plaq (m + 1) s (u, s') x.castSucc)‖ ≤ M :=
    fun u => hM _ ⟨u, Set.mem_univ _, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' s)
  have hI : ∀ k, Integrable (fun u : Slice (m + 1) => aW β k * ((∏ x : Fin m,
      plaqWeight β (plaq (m + 1) s (u, s') x.castSucc)) * chiK k (plaq (m + 1) s (u, s') (Fin.last m))))
      (sliceHaar (m + 1)) := fun k =>
    integrable_of_continuous_of_compact _ (continuous_const.mul (hPc.mul ((continuous_chiK k).comp hQc)))
  have hb : ∀ k (u : Slice (m + 1)), ‖aW β k * ((∏ x : Fin m, plaqWeight β (plaq (m + 1) s (u, s') x.castSucc)) *
      chiK k (plaq (m + 1) s (u, s') (Fin.last m)))‖ ≤ |aW β k| * 3 ^ k * M := fun k u => by
    rw [norm_mul, norm_mul, Real.norm_eq_abs (aW β k), Real.norm_eq_abs (chiK k _)]
    calc |aW β k| * (‖∏ x : Fin m, plaqWeight β (plaq (m + 1) s (u, s') x.castSucc)‖ *
          |chiK k (plaq (m + 1) s (u, s') (Fin.last m))|) ≤ |aW β k| * (M * 3 ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hM' u) (abs_chiK_le k _) (abs_nonneg _) hM0) (abs_nonneg _)
      _ = |aW β k| * 3 ^ k * M := by ring
  have hS : Summable fun k => ∫ u, ‖aW β k * ((∏ x : Fin m, plaqWeight β (plaq (m + 1) s (u, s') x.castSucc)) *
      chiK k (plaq (m + 1) s (u, s') (Fin.last m)))‖ ∂(sliceHaar (m + 1)) :=
    Summable.of_nonneg_of_le (fun k => integral_nonneg fun u => norm_nonneg _)
      (fun k => integral_norm_le_of_le _ (hb k)) ((summable_aW hβ).mul_right M)
  have h := hasSum_integral_of_summable_integral_norm hI hS
  have e1 : ∀ k, ∫ u, aW β k * ((∏ x : Fin m, plaqWeight β (plaq (m + 1) s (u, s') x.castSucc)) *
      chiK k (plaq (m + 1) s (u, s') (Fin.last m))) ∂(sliceHaar (m + 1)) =
      (kappa β k * Zβ β) ^ (m + 1) * (chiK k (holonomy s) * chiK k (holonomy s')) := fun k => by
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [integral_const_mul, ring_insert, aW_eq_kappa]
    field_simp
    ring
  have e2 : ∀ u : Slice (m + 1), ∑' k, aW β k * ((∏ x : Fin m, plaqWeight β (plaq (m + 1) s (u, s') x.castSucc)) *
      chiK k (plaq (m + 1) s (u, s') (Fin.last m))) = rowWeight (m + 1) β s (u, s') := fun u => by
    rw [rowWeight, Fin.prod_univ_castSucc]
    exact (((hasSum_plaqWeight hβ (plaq (m + 1) s (u, s') (Fin.last m))).mul_left
      (∏ x : Fin m, plaqWeight β (plaq (m + 1) s (u, s') x.castSucc))).congr_fun fun k => by ring).tsum_eq
  simp only [e1, e2] at h
  exact h

/-- **The transfer kernel is a series kernel in the characters of the holonomy.** -/
theorem seriesKernel_sliceKer {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    SeriesKernel (slChar (m + 1)) (fun k => (3 : ℝ) ^ k) (fun k => (kappa β k * Zβ β) ^ (m + 1))
      (sliceKer (m + 1) β) where
  summable := summable_ev hβ m
  hasSum s s' := hasSum_sliceKer hβ m s s'

/-- **The transfer kernel is symmetric.** -/
theorem sliceKer_symm {β : ℝ} (hβ : 0 < β) (m : ℕ) (s s' : Slice (m + 1)) :
    sliceKer (m + 1) β (s, s') = sliceKer (m + 1) β (s', s) :=
  (seriesKernel_sliceKer hβ m).symm s s'

/-- **The characters of the holonomy are the eigenvectors**: `T χₖ = (κₖ Z_β)^L χₖ`. -/
theorem kerOp_slChar {β : ℝ} (hβ : 0 < β) (m k : ℕ) :
    kerOp (sliceHaar (m + 1)) (sliceKer (m + 1) β) (cls (sliceHaar (m + 1)) (slChar (m + 1) k)) =
      (kappa β k * Zβ β) ^ (m + 1) • cls (sliceHaar (m + 1)) (slChar (m + 1) k) :=
  (seriesKernel_sliceKer hβ m).kerOp_cls (orthoFamily_slChar m) k

/-! ## The gap -/

/-- **The exact gap of the 2D transfer operator** (`β > 0`, `L = m + 1`): the top eigenvector is the constant function,
with eigenvalue `Z_β^L`, and off it `‖T f‖ ≤ ĉ₁^L Z_β^L ‖f‖`. The ratio is reached at `χ₁ ∘ hol` (`kerOp_slChar`). -/
theorem sliceKer_hasRatio {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    HasRatio (kerOp (sliceHaar (m + 1)) (sliceKer (m + 1) β)) (cHat β 1 ^ (m + 1)) := by
  refine (seriesKernel_sliceKer hβ m).hasRatio (orthoFamily_slChar m) ?_ fun k hk => ?_
  · show 0 < (kappa β 0 * Zβ β) ^ (m + 1)
    rw [kappa_zero, one_mul]
    exact pow_pos (Zβ_pos β) _
  · show |(kappa β k * Zβ β) ^ (m + 1)| ≤ cHat β 1 ^ (m + 1) * (kappa β 0 * Zβ β) ^ (m + 1)
    have hZ := Zβ_pos β
    rw [kappa_zero, one_mul, kappa_eq_cHat openSU2CharacterStatements, ← mul_pow,
      abs_of_nonneg (pow_nonneg (mul_nonneg (cHat_pos hβ k).le hZ.le) _)]
    exact pow_le_pow_left₀ (mul_nonneg (cHat_pos hβ k).le hZ.le)
      (mul_le_mul_of_nonneg_right (cHat_antitone hβ (Nat.one_le_iff_ne_zero.2 hk)) hZ.le) _

/-- **The ratio is attained**: `χ₁ ∘ hol` is a unit vector orthogonal to the constant function, with
`T (χ₁ ∘ hol) = ĉ₁^L Z_β^L (χ₁ ∘ hol)`, so no ratio below `ĉ₁^L` holds with the constant function as top vector. -/
theorem sliceKer_ratio_attained {β : ℝ} (hβ : 0 < β) (m : ℕ) :
    ‖cls (sliceHaar (m + 1)) (slChar (m + 1) 1)‖ = 1 ∧
      inner ℝ (cls (sliceHaar (m + 1)) 1) (cls (sliceHaar (m + 1)) (slChar (m + 1) 1)) = 0 ∧
      kerOp (sliceHaar (m + 1)) (sliceKer (m + 1) β) (cls (sliceHaar (m + 1)) (slChar (m + 1) 1)) =
        (cHat β 1 ^ (m + 1) * Zβ β ^ (m + 1)) • cls (sliceHaar (m + 1)) (slChar (m + 1) 1) := by
  have hon := (orthoFamily_slChar m).orthonormal
  refine ⟨hon.1 1, ?_, ?_⟩
  · rw [← slChar_zero]
    exact hon.2 (by norm_num : (0 : ℕ) ≠ 1)
  · rw [kerOp_slChar hβ, kappa_eq_cHat openSU2CharacterStatements, mul_pow]

/-- **One gap for every side**: there is `δ > 0` with `HasRatio (T_L) (e^{−δ})` for every `L ≥ 1`, the 2D instance of
the shape of `RH.TransferOperator.UniformGap`; `δ = −log ĉ₁`. -/
theorem uniformGap2D {β : ℝ} (hβ : 0 < β) : ∃ δ : ℝ, 0 < δ ∧ ∀ (L : ℕ) [NeZero L],
    HasRatio (kerOp (sliceHaar L) (sliceKer L β)) (Real.exp (-δ)) := by
  have h0 := cHat_pos hβ 1
  have h1 := cHat_one_lt_one hβ
  refine ⟨-Real.log (cHat β 1), by linarith [Real.log_neg h0 h1], fun L _ => ?_⟩
  rw [neg_neg, Real.exp_log h0]
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne L)).symm⟩
  exact (sliceKer_hasRatio hβ m).mono (pow_le_of_le_one h0.le h1.le (Nat.succ_ne_zero m))

/-! ## The torus is the trace -/

/-- **The iterated kernel** (`n + 1` rows): `Kⁿ⁺¹(s, s') = ∑ₖ (κₖ Z_β)^{L(n+1)} χₖ(hol s) χₖ(hol s')`. -/
theorem iter_sliceKer {β : ℝ} (hβ : 0 < β) (m n : ℕ) (s s' : Slice (m + 1)) :
    HasSum (fun k => (kappa β k * Zβ β) ^ ((m + 1) * (n + 1)) * (chiK k (holonomy s) * chiK k (holonomy s')))
      (RH.TransferOperator.iter (sliceHaar (m + 1)) (sliceKer (m + 1) β) n (s, s')) := by
  refine (((seriesKernel_sliceKer hβ m).kerIter (orthoFamily_slChar m) n).hasSum s s').congr_fun fun k => ?_
  rw [pow_mul]
  rfl

/-- **The 2D partition function is the trace of the transfer operator**: the untwisted `(m + 1) × (n + 1)` lattice torus
is the cyclic integral of `n + 1` transfer kernels. -/
theorem torusZ_eq_cyclic {β : ℝ} (hβ : 0 < β) (m n : ℕ) :
    torusZ m n β 0 = RH.TransferOperator.cyclic (sliceHaar (m + 1)) (sliceKer (m + 1) β) (n + 1) := by
  have h1 := torusZ_hasSum m n hβ 0
  have h2 := (seriesKernel_sliceKer hβ m).hasSum_cyclic (orthoFamily_slChar m) n
  refine h1.unique (h2.congr_fun fun k => ?_)
  rw [ZMod.val_zero, mul_zero, pow_zero, one_mul, pow_mul]

/-- **The torus partition function is the spectral sum**: one Hilbert basis of eigenvectors of the transfer operator has
`torusZ m (n + 1) β 0 = ∑ᵢ λᵢⁿ⁺²` for every `n`. -/
theorem torusZ_spectrum {β : ℝ} (hβ : 0 < β) (m : ℕ) : ∃ (ι : Type) (_ : Countable ι)
    (e : HilbertBasis ι ℝ (L2 (sliceHaar (m + 1)))) (lam : ι → ℝ),
    (∀ i, kerOp (sliceHaar (m + 1)) (sliceKer (m + 1) β) (e i) = lam i • e i) ∧
      ∀ n : ℕ, HasSum (fun i => lam i ^ (n + 2)) (torusZ m (n + 1) β 0) := by
  obtain ⟨ι, hι, e, lam, he, hs⟩ :=
    RH.TransferOperator.hasSum_eigenvalues (sliceHaar (m + 1)) (sliceKer_symm hβ m)
  refine ⟨ι, hι, e, lam, he, fun n => ?_⟩
  rw [torusZ_eq_cyclic hβ m (n + 1)]
  exact hs n

/-! ## The cylinder is the chain -/

/-- Integrating one row against a function of the next slice is one step of the chain. -/
theorem integral_row_act (L : ℕ) [NeZero L] (β : ℝ) (s : Slice L) (b : C(Slice L, ℝ)) :
    ∫ r, rowWeight L β s r * b r.2 ∂(rowHaar L) = RH.TransferOperator.act (sliceHaar L) (sliceKer L β) b s := by
  have hr : Continuous fun r : Row L => (s, r) := continuous_const.prodMk continuous_id
  have h1 := (continuous_rowWeight L β).comp hr
  have hc : Continuous fun r : Row L => rowWeight L β s r * b r.2 := h1.mul (b.continuous.comp continuous_snd)
  rw [RH.TransferOperator.act_apply, rowHaar, integral_prod_symm _ (integrable_of_continuous_of_compact _ hc)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s' => ?_)
  dsimp only
  rw [sliceKer_apply, integral_mul_const]

/-- **The cylinder of extent `n` is `n` steps of the transfer chain**: for continuous `a`, `b` on slices,
`∫ a(slice 0) b(top slice) boltz = chainZ (sliceHaar L) (sliceKer L β) n a b`. -/
theorem cyl_eq_chainZ (β : ℝ) (L : ℕ) [NeZero L] (n : ℕ) (a b : C(Slice L, ℝ)) :
    ∫ c, a (sliceAt L n c 0) * b (top L n c) * boltz L β n c ∂(cylHaar L n) =
      RH.TransferOperator.chainZ (sliceHaar L) (sliceKer L β) n a b := by
  induction n generalizing b with
  | zero =>
    rw [RH.TransferOperator.chainZ_zero]
    show ∫ c : Slice L, a c * b c * 1 ∂(sliceHaar L) = _
    simp only [mul_one]
  | succ n ih =>
    rw [RH.TransferOperator.chainZ_succ, ← ih]
    change ∫ p : CylConfig L n × Row L, a (sliceAt L (n + 1) p 0) * b (top L (n + 1) p) * boltz L β (n + 1) p
      ∂((cylHaar L n).prod (rowHaar L)) = _
    have ht : ∀ p : CylConfig L n × Row L, top L (n + 1) p = p.2.2 := fun p => rfl
    simp only [sliceAt, boltz, cylSplit_prod, if_pos (Nat.zero_le n), ht]
    have hp : Continuous fun p : CylConfig L n × Row L => (top L n p.1, p.2) :=
      ((continuous_top L n).comp continuous_fst).prodMk continuous_snd
    have hw := (continuous_rowWeight L β).comp hp
    have ha : Continuous fun p : CylConfig L n × Row L => a (sliceAt L n p.1 0) :=
      a.continuous.comp ((continuous_sliceAt L 0 n).comp continuous_fst)
    have hb : Continuous fun p : CylConfig L n × Row L => b p.2.2 :=
      b.continuous.comp (continuous_snd.comp continuous_snd)
    have hB : Continuous fun p : CylConfig L n × Row L => boltz L β n p.1 :=
      (continuous_boltz L β n).comp continuous_fst
    have hc : Continuous fun p : CylConfig L n × Row L =>
        a (sliceAt L n p.1 0) * b p.2.2 * (boltz L β n p.1 * rowWeight L β (top L n p.1) p.2) :=
      (ha.mul hb).mul (hB.mul hw)
    rw [integral_prod _ (integrable_of_continuous_of_compact _ hc)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
    dsimp only
    calc ∫ r, a (sliceAt L n c 0) * b r.2 * (boltz L β n c * rowWeight L β (top L n c) r) ∂(rowHaar L)
        = ∫ r, (a (sliceAt L n c 0) * boltz L β n c) * (rowWeight L β (top L n c) r * b r.2) ∂(rowHaar L) :=
          integral_congr_ae (Filter.Eventually.of_forall fun r => by ring)
      _ = _ := by rw [integral_const_mul, integral_row_act]; ring

/-- **The cylinder partition function is a matrix element of a power of the transfer operator**:
`cylZ L β n = ⟪1, Tⁿ 1⟫`. -/
theorem cylZ_eq_inner (β : ℝ) (L : ℕ) [NeZero L] (n : ℕ) :
    cylZ L β n = inner ℝ (cls (sliceHaar L) 1)
      ((kerOp (sliceHaar L) (sliceKer L β) ^ n) (cls (sliceHaar L) 1)) := by
  rw [← RH.TransferOperator.chainZ_eq_inner, ← cyl_eq_chainZ]
  unfold cylZ
  simp only [ContinuousMap.one_apply, one_mul]

/-- **The cylinder correlator across its whole extent** is a matrix element of the `n`-th power of the transfer operator:
`cylNum L β n n f g = ⟪f ∘ hol, Tⁿ (g ∘ hol)⟫`. -/
theorem cylNum_eq_inner (β : ℝ) (L : ℕ) [NeZero L] (n : ℕ) {f g : SUN 2 → ℝ} (hf : Continuous f)
    (hg : Continuous g) :
    cylNum L β n n f g = inner ℝ (cls (sliceHaar L) ⟨fun s => f (holonomy s), hf.comp (continuous_holonomy L)⟩)
      ((kerOp (sliceHaar L) (sliceKer L β) ^ n)
        (cls (sliceHaar L) ⟨fun s => g (holonomy s), hg.comp (continuous_holonomy L)⟩)) := by
  rw [← RH.TransferOperator.chainZ_eq_inner, ← cyl_eq_chainZ]
  unfold cylNum
  refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
  simp only [ContinuousMap.coe_mk, sliceAt_self]

/-! ## The ℓ² toy in the same notion -/

/-- **Seth's one-sided interface gives a ratio**: the hypotheses of `discrete_gap_of_oneSided` with a unit `Ω` give
`HasRatio S (e^{−Δ})` with eigenvalue `1`. -/
theorem hasRatio_of_oneSided {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (Ω : E) (hΩ : ‖Ω‖ = 1)
    {S : E →L[ℝ] E} (hS : ∀ x y : E, inner ℝ (S x) y = inner ℝ x (S y)) (hSΩ : S Ω = Ω) (D : Set E)
    (hDΩ : ∀ ψ ∈ D, inner ℝ Ω ψ = 0) (hDdense : ∀ φ, inner ℝ Ω φ = 0 → φ ∈ closure D) {Δ : ℝ}
    (h : OneSidedGramDecay S Ω D Δ) : HasRatio S (Real.exp (-Δ)) :=
  ⟨1, Ω, one_pos, hΩ, by rw [one_smul]; exact hSΩ, fun f hf => by
    have h1 := discrete_gap_of_oneSided Ω hS hSΩ D hDΩ hDdense h 1 f hf
    simpa using h1⟩

/-- **The toy's gap as a ratio**: `HasRatio (toyS L) (ĉ₁^L)` with `ĉ₁ = cHat β 2`, vacuum `e₀`, eigenvalue `1`. -/
theorem toyS_hasRatio {β : ℝ} (hβ : 0 < β) (L : ℕ) [NeZero L] : HasRatio (toyS L hβ) (cHat β 2 ^ L) :=
  ⟨1, vacuum, one_pos, by rw [vacuum, lp.norm_single (by norm_num)]; simp, by
    rw [one_smul]; exact diag_vacuum _ _ (by simp [toyLam, cHat_zero hβ]), fun f hf => by
    simpa using toy2D_vacuum_gap_one_unconditional hβ L f hf⟩

/-- **One toy gap for every side**: `δ = −log cHat β 2`. -/
theorem toy_uniformGap {β : ℝ} (hβ : 0 < β) : ∃ δ : ℝ, 0 < δ ∧ ∀ (L : ℕ) [NeZero L],
    HasRatio (toyS L hβ) (Real.exp (-δ)) := by
  have h0 := cHat_pos hβ 2
  have h1 := cHat_two_lt_one hβ
  refine ⟨-Real.log (cHat β 2), by linarith [Real.log_neg h0 h1], fun L _ => ?_⟩
  rw [neg_neg, Real.exp_log h0]
  exact (toyS_hasRatio hβ L).mono (pow_le_of_le_one h0.le h1.le (NeZero.ne L))

/-! ## The toy is the centre-even part of the operator -/

theorem two_mul_injective : Function.Injective fun j : ℕ => 2 * j := fun _ _ h => by simpa using h

/-- **The toy's Hilbert space in the slice**: the isometry `ℓ² → L²(sliceHaar L)`, `eⱼ ↦ χ_{2j} ∘ hol`. -/
def toyEmbed (m : ℕ) : Ell2 →ₗᵢ[ℝ] L2 (sliceHaar (m + 1)) :=
  (orthoFamily_slChar m).embed (fun j => 2 * j) two_mul_injective

/-- The toy's vacuum goes to the constant function. -/
theorem toyEmbed_vacuum (m : ℕ) : toyEmbed m vacuum = cls (sliceHaar (m + 1)) 1 := by
  rw [toyEmbed, vacuum, OrthoFamily.embed_single, one_smul, mul_zero, slChar_zero]

/-- **The toy operator is the transfer operator on the centre-even characters**:
`T (ι f) = Z_β^L ι (toyS L f)` for every `f ∈ ℓ²`, `L = m + 1`. -/
theorem kerOp_toyEmbed {β : ℝ} (hβ : 0 < β) (m : ℕ) (f : Ell2) :
    kerOp (sliceHaar (m + 1)) (sliceKer (m + 1) β) (toyEmbed m f) =
      Zβ β ^ (m + 1) • toyEmbed m (toyS (m + 1) hβ f) := by
  rw [← LinearIsometry.map_smul]
  refine (seriesKernel_sliceKer hβ m).kerOp_embed (orthoFamily_slChar m) _ _ f _ fun j => ?_
  show Zβ β ^ (m + 1) * (toyLam (m + 1) β j * f j) = (kappa β (2 * j) * Zβ β) ^ (m + 1) * f j
  rw [toyLam, kappa_eq_cHat openSU2CharacterStatements, mul_pow]
  ring

end RH.TwoDTransfer
