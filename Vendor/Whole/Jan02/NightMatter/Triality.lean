import Vendor.Whole.Dec23.ChemicalPotential.ColourCharge

/-!
# Quarks close exactly when three divides their number

The tree had one half: `RH.ChemicalPotential.neutral_charge`, an average of `a` quarks and `b` antiquarks over `SU(N)` that is not zero has
`N ∣ a − b`, and three cases in `SU(3)`: `RH.ColourGlue.meson`, `no_diquark`, `baryon`. This is the other half, for every `N`.

* `average_is_count`: the average of the trace of a representation is the number of independent things it leaves alone.
* `epsilon_kept`: `N` colours leave the determinant alone. `pair_kept`: a colour and its anticolour leave their pairing alone.
* `ways`: the average of `a` quarks and `b` antiquarks is a whole number, and it is positive exactly when `N ∣ a − b`.
* **`closes_iff`**: the average is not zero if and only if `N ∣ a − b`.
* **`closes_iff_integral`**: in `SU(3)`, quarks of electric charge `2/3` and `−1/3` can close their colour if and only if their total electric
  charge is a whole number. `RH.ChemicalPotential.electric_integral` was one half.

What it teaches: the centre of the colour group is the only thing that can forbid a closed combination. Every number of quarks that passes the
centre does close, out of mesons and baryons alone.

What it is not: no confinement is proved here, only which combinations have a colourless state. The charges `2/3` and `−1/3` are put in. It
is not trivial: a zero average does not follow from the centre alone, and the positive half needs the invariants to be there.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightMatter.Triality

open MeasureTheory StatementsV3 RH.ColourGlue RH.ChemicalPotential
open scoped Matrix Kronecker

variable {N : ℕ}

/-! ## 1. The average counts what is left alone -/

section Count

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- What a representation leaves alone. -/
def kept (R : SUN N →* Matrix ι ι ℂ) : Submodule ℂ (ι → ℂ) where
  carrier := {v | ∀ U, R U *ᵥ v = v}
  zero_mem' := fun U => Matrix.mulVec_zero _
  add_mem' := fun {v w} hv hw U => by rw [Matrix.mulVec_add, hv U, hw U]
  smul_mem' := fun c v hv U => by rw [Matrix.mulVec_smul, hv U]

/-- The average of a representation, entry by entry. -/
def mean (R : SUN N →* Matrix ι ι ℂ) : Matrix ι ι ℂ := fun i j => ∫ U, R U i j ∂sunHaar N

theorem rep_mul_mean (R : SUN N →* Matrix ι ι ℂ) (hR : ∀ i j, Continuous fun U => R U i j) (V : SUN N) : R V * mean R = mean R := by
  ext i k
  simp only [Matrix.mul_apply, mean, ← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (integrable_haar (hR j k)).const_mul _,
    ← integral_mul_left_eq_self (μ := sunHaar N) (fun U => R U i k) V]
  exact integral_congr_ae (ae_of_all _ fun U => by simp only [map_mul, Matrix.mul_apply])

theorem mean_mulVec (R : SUN N →* Matrix ι ι ℂ) (hR : ∀ i j, Continuous fun U => R U i j) {v : ι → ℂ} (hv : v ∈ kept R) :
    mean R *ᵥ v = v := by
  funext i
  simp only [Matrix.mulVec, dotProduct, mean, ← integral_mul_const]
  rw [← integral_finsetSum _ fun j _ => (integrable_haar (hR i j)).mul_const _]
  have h : ∀ U, ∑ j, R U i j * v j = v i := fun U => congrFun (hv U) i
  simp only [h, integral_const, probReal_univ, one_smul]

/-- **The average of the trace is the number of independent things left alone.** -/
theorem average_is_count (R : SUN N →* Matrix ι ι ℂ) (hR : ∀ i j, Continuous fun U => R U i j) :
    ∫ U, (R U).trace ∂sunHaar N = Module.finrank ℂ (kept R) := by
  have hp : LinearMap.IsProj (kept R) (Matrix.toLin' (mean R)) :=
    ⟨fun v U => by rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, rep_mul_mean R hR], fun v hv => by
      rw [Matrix.toLin'_apply, mean_mulVec R hR hv]⟩
  rw [← hp.trace, Matrix.trace_toLin'_eq]
  simp only [Matrix.trace, Matrix.diag, mean]
  exact integral_finsetSum _ fun i _ => integrable_haar (hR i i)

end Count

/-! ## 2. Combinations that close -/

/-- `f` is the trace of a continuous representation that leaves something other than zero alone. -/
def Closes (f : SUN N → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (R : SUN N →* Matrix ι ι ℂ),
    (∀ i j, Continuous fun U => R U i j) ∧ (∀ U, (R U).trace = f U) ∧ ∃ v ≠ 0, v ∈ kept R

theorem Closes.count {f : SUN N → ℂ} (h : Closes f) : ∃ n : ℕ, 0 < n ∧ ∫ U, f U ∂sunHaar N = n := by
  obtain ⟨ι, _, _, R, hR, ht, v, hv, hk⟩ := h
  refine ⟨Module.finrank ℂ (kept R), ?_, ?_⟩
  · have : Nontrivial (kept R) := ⟨⟨⟨v, hk⟩, 0, fun e => hv (congrArg Subtype.val e)⟩⟩
    exact Module.finrank_pos
  · rw [← average_is_count R hR]
    exact integral_congr_ae (ae_of_all _ fun U => (ht U).symm)

theorem closes_one : Closes (N := N) fun _ => 1 :=
  ⟨Unit, inferInstance, inferInstance, 1, fun _ _ => continuous_const, fun _ => by simp, fun _ => 1,
    fun h => one_ne_zero (congrFun h ()), fun U => by rw [MonoidHom.one_apply, Matrix.one_mulVec]⟩

/-- **Two combinations that close, side by side, close.** -/
theorem Closes.mul {f g : SUN N → ℂ} (hf : Closes f) (hg : Closes g) : Closes fun U => f U * g U := by
  obtain ⟨ι, _, _, R, hR, ht, v, hv, hk⟩ := hf
  obtain ⟨κ, _, _, S, hS, hs, w, hw, hl⟩ := hg
  refine ⟨ι × κ, inferInstance, inferInstance,
    { toFun := fun U => R U ⊗ₖ S U
      map_one' := by rw [map_one, map_one, Matrix.one_kronecker_one]
      map_mul' := fun U V => by rw [map_mul, map_mul, Matrix.mul_kronecker_mul] },
    fun i j => (hR i.1 j.1).mul (hS i.2 j.2), fun U => ?_, fun p => v p.1 * w p.2, ?_, fun U => ?_⟩
  · show (R U ⊗ₖ S U).trace = _
    rw [Matrix.trace_kronecker, ht, hs]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hw
    exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩
  · funext p
    have h1 : ∑ i, R U p.1 i * v i = v p.1 := congrFun (hk U) p.1
    have h2 : ∑ j, S U p.2 j * w j = w p.2 := congrFun (hl U) p.2
    show ∑ q : ι × κ, R U p.1 q.1 * S U p.2 q.2 * (v q.1 * w q.2) = v p.1 * w p.2
    rw [← h1, ← h2, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem Closes.pow {f : SUN N → ℂ} (hf : Closes f) (n : ℕ) : Closes fun U => f U ^ n := by
  induction n with
  | zero => simpa using closes_one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

/-- **A flux and its opposite leave their pairing alone.** -/
theorem pair_kept (r : Flux N) : Closes fun U => r.char U * r.bar.char U := by
  refine ⟨Fin r.dim × Fin r.dim, inferInstance, inferInstance,
    { toFun := fun U => r.rep U ⊗ₖ (r.rep U⁻¹)ᵀ
      map_one' := by rw [inv_one, map_one, Matrix.transpose_one, Matrix.one_kronecker_one]
      map_mul' := fun U V => by rw [mul_inv_rev, map_mul, map_mul, Matrix.transpose_mul, Matrix.mul_kronecker_mul] },
    fun i j => (r.continuous_entry i.1 j.1).mul ((r.continuous_entry j.2 i.2).comp continuous_inv), fun U => ?_,
    fun p => if p.1 = p.2 then 1 else 0, ?_, fun U => ?_⟩
  · show (r.rep U ⊗ₖ (r.rep U⁻¹)ᵀ).trace = _
    rw [Matrix.trace_kronecker]; rfl
  · exact Function.ne_iff.2 ⟨(⟨0, r.dim_pos⟩, ⟨0, r.dim_pos⟩), by simp⟩
  · funext p
    have h : (r.rep U * r.rep U⁻¹) p.1 p.2 = (1 : Matrix (Fin r.dim) (Fin r.dim) ℂ) p.1 p.2 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    show ∑ q : Fin r.dim × Fin r.dim, r.rep U p.1 q.1 * r.rep U⁻¹ q.2 p.2 * (if q.1 = q.2 then 1 else 0) = if p.1 = p.2 then 1 else 0
    rw [Fintype.sum_prod_type]
    simpa using h

/-- The unit vectors `g 0, g 1, …` as the rows of a matrix. -/
def rows (g : Fin N → Fin N) : Matrix (Fin N) (Fin N) ℂ := fun i => Pi.single (g i) 1

/-- **`N` colours leave the determinant alone.** -/
theorem epsilon_kept (M : SUN N →* Matrix (Fin N) (Fin N) ℂ) (hM : ∀ i j, Continuous fun U => M U i j) (hd : ∀ U, (M U).det = 1) :
    Closes fun U => (M U).trace ^ N := by
  refine ⟨Fin N → Fin N, inferInstance, inferInstance,
    { toFun := fun U f g => ∏ i, M U (f i) (g i)
      map_one' := ?_
      map_mul' := fun U V => ?_ }, fun f g => ?_, fun U => ?_, fun g => (rows g).det, ?_, fun U => ?_⟩
  · ext f g
    rw [map_one]
    simp only [Matrix.one_apply]
    by_cases h : f = g
    · subst h; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  · ext f g
    show ∏ i, M (U * V) (f i) (g i) = ∑ h : Fin N → Fin N, (∏ i, M U (f i) (h i)) * ∏ i, M V (h i) (g i)
    rw [map_mul]
    simp only [Matrix.mul_apply, Finset.prod_univ_sum, Finset.prod_mul_distrib, Fintype.piFinset_univ]
  · show Continuous fun U => ∏ i, M U (f i) (g i)
    exact continuous_finsetProd _ fun i _ => hM (f i) (g i)
  · show ∑ f : Fin N → Fin N, ∏ i, M U (f i) (f i) = (∑ k, M U k k) ^ N
    have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (Fin N))) (fun _ k => M U k k)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.piFinset_univ] at h
    exact h.symm
  · refine Function.ne_iff.2 ⟨id, ?_⟩
    have h : rows (id : Fin N → Fin N) = 1 := by
      ext i j; simp [rows, Matrix.one_apply, Pi.single_apply, eq_comm]
    show (rows id).det ≠ 0
    rw [h, Matrix.det_one]; exact one_ne_zero
  · funext f
    show ∑ g : Fin N → Fin N, (∏ i, M U (f i) (g i)) * (rows g).det = (rows f).det
    have h1 : (rows f * M U) = fun i => ∑ j, M U (f i) j • (Pi.single j 1 : Fin N → ℂ) := by
      funext i k
      simp [rows, Matrix.mul_apply, Pi.single_apply, Finset.sum_apply]
    have h2 : (rows f * M U).det = ∑ g : Fin N → Fin N, (∏ i, M U (f i) (g i)) * (rows g).det := by
      rw [h1]
      show Matrix.detRowAlternating.toMultilinearMap _ = _
      rw [MultilinearMap.map_sum]
      exact Finset.sum_congr rfl fun g _ => MultilinearMap.map_smul_univ _ _ _
    rw [← h2, Matrix.det_mul, hd, mul_one]

/-! ## 3. Triality both ways -/

variable [NeZero N]

theorem closes_quarks : Closes fun U => (quark N).char U ^ N :=
  epsilon_kept (quark N).rep (quark N).continuous_entry fun U => (Matrix.mem_specialUnitaryGroup_iff.1 U.2).2

theorem closes_antiquarks : Closes fun U => (quark N).bar.char U ^ N :=
  epsilon_kept (quark N).bar.rep (quark N).bar.continuous_entry fun U => by
    show ((((U⁻¹ : SUN N) : Matrix (Fin N) (Fin N) ℂ))ᵀ).det = 1
    rw [Matrix.det_transpose]
    exact (Matrix.mem_specialUnitaryGroup_iff.1 (U⁻¹).2).2

/-- **Every number of quarks that passes the centre closes**, out of pairs and of `N`-fold baryons. -/
theorem closes_of_dvd {a b : ℕ} (h : (N : ℤ) ∣ (a : ℤ) - b) : Closes fun U => (quark N).char U ^ a * (quark N).bar.char U ^ b := by
  rcases le_total b a with hab | hab
  · obtain ⟨k, hk⟩ : N ∣ a - b := by
      rw [← Nat.cast_sub hab] at h; exact Int.natCast_dvd_natCast.1 h
    have e : a = b + N * k := by omega
    have := ((pair_kept (quark N)).pow b).mul (closes_quarks.pow k)
    refine (congrArg Closes (funext fun U => ?_)).mp this
    rw [e]; ring
  · obtain ⟨k, hk⟩ : N ∣ b - a := by
      rw [← Int.dvd_neg, neg_sub, ← Nat.cast_sub hab] at h; exact Int.natCast_dvd_natCast.1 h
    have e : b = a + N * k := by omega
    have := ((pair_kept (quark N)).pow a).mul (closes_antiquarks.pow k)
    refine (congrArg Closes (funext fun U => ?_)).mp this
    rw [e]; ring

/-- **The average is a whole number, the number of ways to close, and it is positive exactly when `N ∣ a − b`.** -/
theorem ways (a b : ℕ) : ∃ n : ℕ, ∫ U, (quark N).char U ^ a * (quark N).bar.char U ^ b ∂sunHaar N = n ∧ (0 < n ↔ (N : ℤ) ∣ (a : ℤ) - b) := by
  by_cases h : (N : ℤ) ∣ (a : ℤ) - b
  · obtain ⟨n, hn, e⟩ := (closes_of_dvd h).count
    exact ⟨n, e, iff_of_true hn h⟩
  · refine ⟨0, ?_, iff_of_false (lt_irrefl 0) h⟩
    rw [Nat.cast_zero]
    exact by_contra fun h0 => h (neutral_charge a b h0)

/-- **Triality both ways**: `a` quarks and `b` antiquarks of `SU(N)` have a colourless state if and only if `N ∣ a − b`. -/
theorem closes_iff (a b : ℕ) : ∫ U, (quark N).char U ^ a * (quark N).bar.char U ^ b ∂sunHaar N ≠ 0 ↔ (N : ℤ) ∣ (a : ℤ) - b := by
  obtain ⟨n, e, hn⟩ := ways (N := N) a b
  rw [e, Nat.cast_ne_zero, ← hn, Nat.pos_iff_ne_zero]

/-- **Colour can close if and only if the electric charge is whole**: `u, d` quarks and `u', d'` antiquarks of `SU(3)`, of charges `±2/3`, `∓1/3`. -/
theorem closes_iff_integral (u d u' d' : ℕ) :
    ∫ U, (quark 3).char U ^ (u + d) * (quark 3).bar.char U ^ (u' + d') ∂sunHaar 3 ≠ 0 ↔
      ∃ k : ℤ, (2 / 3 : ℚ) * (u - u') + (-1 / 3 : ℚ) * (d - d') = k := by
  refine ⟨electric_integral u d u' d', fun ⟨k, hk⟩ => (closes_iff _ _).2 ⟨(u : ℤ) - u' - k, ?_⟩⟩
  have h : ((u : ℚ) + d) - (u' + d') = 3 * ((u : ℚ) - u' - k) := by rw [← hk]; ring
  push_cast
  exact_mod_cast h

end RH.NightMatter.Triality

#print axioms RH.NightMatter.Triality.average_is_count
#print axioms RH.NightMatter.Triality.ways
#print axioms RH.NightMatter.Triality.closes_iff
#print axioms RH.NightMatter.Triality.closes_iff_integral
