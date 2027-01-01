import Vendor.Whole.Dec31.MeetIntegers.HNAllRanks
import Vendor.Whole.Dec31.EveryLeg.Counts

/-!
# The tree's shtuka moves between two semistable lattices of the same slope

Tom, 2027-01-01: "keep chasing arakelov".

**The Arakelov meaning.** A lattice `Λ` in a euclidean space is a hermitian vector bundle over `Spec ℤ`; its degree is
`deg Λ = −log covol Λ`, its slope `μ(Λ) = deg Λ / rk Λ`, and `μ_max(Λ)` is the largest slope of a nonzero sublattice
(Stuhler, Grayson). `Λ` is **semistable** when `μ_max(Λ) = μ(Λ)`: no sublattice is steeper than the whole. This is the
first step of the Harder–Narasimhan filtration: a semistable lattice has the trivial one. The filtration is gln's
`GaussianFoundations.HarderNarasimhanLattice` (constantterm/gln, `Challenge.lean` line 12298), joined to Alpöge's slopes
in every rank in `HNAllRanks.lean` (`allSubHN`).

**The result.** An even unimodular lattice for `½ x·y` is semistable of slope `−½ log 2`:

* **`covol_ge_of_even`**: if `x·y ∈ 2ℤ` on `L`, every sublattice `N` has `covol N ≥ 2^(rk N / 2)`. A basis of `N` has Gram
  matrix `2M` with `M` an integer matrix of positive determinant, so `det ≥ 2^r`.
* **`covol_eq_of_evenUnimodular`**: for `L` even unimodular, `covol L = 2^(n/2)`. Self-duality puts the dual basis
  `2 G⁻¹ b` back in `L`, so `2 G⁻¹ = M⁻¹` is an integer matrix and `det M = 1`. Self-duality also makes `L` span `ℝⁿ`: a
  vector orthogonal to `L` is in `L` with all its real multiples, against `|x|² ≥ 2`.
* **`semistable_of_evenUnimodular`**: so every nonzero sublattice has slope `≤ −½ log 2 = μ(L)`, and `μ_max(L) = μ(L)`.
* **`rung_semistable`**: the legged lattice `realMany k S` for every finite set `S` of primes, at every rank `8(k + 1)`, is
  semistable of slope `−½ log 2`; `S = ∅` is `E8^{k+1}` (`rungAll_L`).
* **`rungAll_semistable`**: both ends `L = E8^{k+1}` and `L'` of the tree's shtuka `rungAll k S` are semistable of the same
  slope `−½ log 2`.

So the tree's shtuka moves between two semistable lattices of the same slope: its Harder–Narasimhan filtration is trivial at
both ends, and every leg stays inside the semistable locus.

Credit: Levent Alpöge's lattice-slopes Lean, in the tree as the row0b port (`Ports/AlpogeRow0b/Formalism/LatticeSlopes`):
`covol` as a Gram determinant (`covol_eq_gram`), `covol_pos`, `covolEqCovolume`; the tree's `RH.EveryLeg.real_evenUnimodular`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers.Semistable

open Formalism.HN RH.MeetIntegers.HNAllRanks RH.GlobalShtuka

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `Λ` is even for `½ x·y`: `x·y ∈ 2ℤ` on `Λ`. -/
def IsEvenSub (Λ : Submodule ℤ E) : Prop := ∀ x ∈ Λ, ∀ y ∈ Λ, ∃ z : ℤ, inner ℝ x y = 2 * z

/-- `Λ` contains its dual for `½ x·y`. -/
def IsSelfDualHalf (Λ : Submodule ℤ E) : Prop := ∀ x : E, (∀ y ∈ Λ, ∃ z : ℤ, inner ℝ x y = 2 * z) → x ∈ Λ

omit [FiniteDimensional ℝ E] in
theorem IsEvenSub.mono {Λ N : Submodule ℤ E} (hΛ : IsEvenSub Λ) (hN : N ≤ Λ) : IsEvenSub N :=
  fun x hx y hy => hΛ x (hN hx) y (hN hy)

omit [FiniteDimensional ℝ E] in
/-- A nonzero vector of an even lattice has `|x|² ≥ 2`. -/
theorem two_le_norm_sq {Λ : Submodule ℤ E} (hΛ : IsEvenSub Λ) {x : E} (hx : x ∈ Λ) (h0 : x ≠ 0) : 2 ≤ ‖x‖ ^ 2 := by
  obtain ⟨z, hz⟩ := hΛ x hx x hx
  rw [real_inner_self_eq_norm_sq] at hz
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  have hz0 : (0 : ℝ) < z := by linarith
  have hz1 : (1 : ℤ) ≤ z := Int.cast_pos.1 hz0
  have : (1 : ℝ) ≤ z := by exact_mod_cast hz1
  linarith

omit [FiniteDimensional ℝ E] in
/-- An even lattice is discrete. -/
theorem discrete_of_even {Λ : Submodule ℤ E} (hΛ : IsEvenSub Λ) : DiscreteTopology Λ := by
  refine discreteTopology_of_isOpen_singleton_zero (Metric.isOpen_singleton_iff.2 ⟨1, one_pos, fun y hy => ?_⟩)
  by_contra h
  have h0 : (y : E) ≠ 0 := fun e => h (Subtype.ext e)
  have h2 := two_le_norm_sq hΛ y.2 h0
  rw [dist_zero_right, Submodule.coe_norm] at hy
  nlinarith [norm_nonneg (y : E)]

omit [FiniteDimensional ℝ E] in
/-- The Gram matrix of a family in an even lattice is twice an integer matrix. -/
theorem gram_eq_two_smul {Λ : Submodule ℤ E} (hΛ : IsEvenSub Λ) {ι : Type*} [Fintype ι] (v : ι → E)
    (hv : ∀ i, v i ∈ Λ) : ∃ M : Matrix ι ι ℤ, Matrix.gram ℝ v = (2 : ℝ) • M.map (Int.cast : ℤ → ℝ) := by
  choose z hz using fun i j => hΛ (v i) (hv i) (v j) (hv j)
  exact ⟨Matrix.of z, by ext i j; simp [Matrix.gram_apply, hz]⟩

/-- The Gram determinant of the chosen basis is positive. -/
theorem det_gram_pos (N : Submodule ℤ E) [DiscreteTopology N] :
    0 < (Matrix.gram ℝ (fun i => ((Module.finBasis ℤ N i : N) : E))).det := by
  have h := Formalism.F.covol_pos N
  rw [Formalism.F.covol_eq_gram E N _ (Module.finBasis ℤ N)] at h
  exact Real.sqrt_pos.1 h

/-- **`det ≥ 2^r`** for an even lattice. -/
theorem two_pow_le_det {N : Submodule ℤ E} (hN : IsEvenSub N) [DiscreteTopology N] :
    (2 : ℝ) ^ Formalism.F.rk N ≤ (Matrix.gram ℝ (fun i => ((Module.finBasis ℤ N i : N) : E))).det := by
  obtain ⟨M, hM⟩ := gram_eq_two_smul hN (fun i => ((Module.finBasis ℤ N i : N) : E)) fun i => (Module.finBasis ℤ N i).2
  have hp := det_gram_pos N
  rw [hM, Matrix.det_smul, Fintype.card_fin, ← Int.cast_det] at hp ⊢
  have h2 : (0 : ℝ) < 2 ^ Module.finrank ℤ N := by positivity
  have hd : (0 : ℝ) < M.det := pos_of_mul_pos_right hp h2.le
  have hd1 : (1 : ℝ) ≤ M.det := by exact_mod_cast (Int.cast_pos.1 hd : (0 : ℤ) < M.det)
  rw [Formalism.F.rk]
  nlinarith

theorem sqrt_two_pow (r : ℕ) : Real.sqrt ((2 : ℝ) ^ r) = (2 : ℝ) ^ ((r : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  ring_nf

/-- **An even lattice has `covol ≥ 2^(rk / 2)`.** -/
theorem covol_ge_even {N : Submodule ℤ E} (hN : IsEvenSub N) :
    (2 : ℝ) ^ ((Formalism.F.rk N : ℝ) / 2) ≤ Formalism.F.covol N := by
  have := discrete_of_even hN
  rw [Formalism.F.covol_eq_gram E N _ (Module.finBasis ℤ N), ← sqrt_two_pow]
  exact Real.sqrt_le_sqrt (two_pow_le_det hN)

/-- `deg N ≤ −(rk N / 2) log 2` for an even lattice. -/
theorem deg_le_even {N : Submodule ℤ E} (hN : IsEvenSub N) :
    Formalism.F.deg N ≤ -((Formalism.F.rk N : ℝ) / 2) * Real.log 2 := by
  have h := covol_ge_even hN
  have hp : (0 : ℝ) < 2 ^ ((Formalism.F.rk N : ℝ) / 2) := by positivity
  have hl := Real.log_le_log hp h
  rw [Real.log_rpow (by norm_num)] at hl
  rw [Formalism.F.deg]
  linarith

/-- **Self-duality pins the determinant.** For an even lattice containing its dual, the Gram determinant is `2^r`. -/
theorem det_eq_of_selfDual {Λ : Submodule ℤ E} (hΛ : IsEvenSub Λ) (hd : IsSelfDualHalf Λ) [DiscreteTopology Λ] :
    (Matrix.gram ℝ (fun i => ((Module.finBasis ℤ Λ i : Λ) : E))).det = 2 ^ Formalism.F.rk Λ := by
  set b := Module.finBasis ℤ Λ
  set v : Fin (Module.finrank ℤ Λ) → E := fun i => ((b i : Λ) : E) with hv
  set G := Matrix.gram ℝ v with hG
  obtain ⟨M, hM⟩ := gram_eq_two_smul hΛ v fun i => (b i).2
  have hGp : 0 < G.det := det_gram_pos Λ
  have hu : IsUnit G.det := hGp.ne'.isUnit
  -- the dual basis `w i = ∑ⱼ (2 G⁻¹) i j • v j`
  set P : Matrix _ _ ℝ := (2 : ℝ) • G⁻¹
  set w : Fin (Module.finrank ℤ Λ) → E := fun i => ∑ j, P i j • v j
  have hPG : P * G = (2 : ℝ) • (1 : Matrix _ _ ℝ) := by
    rw [Matrix.smul_mul, Matrix.nonsing_inv_mul G hu]
  have hwv : ∀ i k, inner ℝ (w i) (v k) = 2 * (1 : Matrix _ _ ℝ) i k := by
    intro i k
    have := congrFun (congrFun hPG i) k
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    rw [← this, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, hG, Matrix.gram_apply]
  -- expand a vector of `Λ` in the basis
  have hexp : ∀ y : Λ, (y : E) = ∑ k, ((b.repr y k : ℤ) : ℝ) • v k := by
    intro y
    conv_lhs => rw [← b.sum_repr y]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_smul, Int.cast_smul_eq_zsmul]
  have hwmem : ∀ i, w i ∈ Λ := by
    intro i
    refine hd _ fun y hy => ⟨b.repr ⟨y, hy⟩ i, ?_⟩
    conv_lhs => rw [show y = ((⟨y, hy⟩ : Λ) : E) from rfl, hexp]
    rw [inner_sum]
    simp_rw [real_inner_smul_right, hwv, Matrix.one_apply]
    simp [mul_comm]
  -- the dual basis is an integer combination: `C G = 2`
  set C : Matrix (Fin (Module.finrank ℤ Λ)) (Fin (Module.finrank ℤ Λ)) ℤ :=
    Matrix.of fun i j => b.repr ⟨w i, hwmem i⟩ j
  have hCG : C.map (Int.cast : ℤ → ℝ) * G = (2 : ℝ) • (1 : Matrix _ _ ℝ) := by
    ext i k
    rw [Matrix.smul_apply, smul_eq_mul, ← hwv, Matrix.mul_apply,
      show w i = ((⟨w i, hwmem i⟩ : Λ) : E) from rfl, hexp, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, hG, Matrix.gram_apply]
    rfl
  have hdet := congrArg Matrix.det hCG
  rw [Matrix.det_mul, hG, hM, Matrix.det_smul, Matrix.det_smul, Matrix.det_one, ← Int.cast_det, ← Int.cast_det,
    Fintype.card_fin] at hdet
  have h2 : (0 : ℝ) < 2 ^ Module.finrank ℤ Λ := by positivity
  have hCM : ((C.det * M.det : ℤ) : ℝ) = 1 := by
    rw [Int.cast_mul]
    have : (C.det : ℝ) * M.det * 2 ^ Module.finrank ℤ Λ = 1 * 2 ^ Module.finrank ℤ Λ := by linear_combination hdet
    exact mul_right_cancel₀ h2.ne' this
  have hCM' : C.det * M.det = 1 := by exact_mod_cast hCM
  have hMp : (0 : ℝ) < M.det := by
    have := hGp
    rw [hG, hM, Matrix.det_smul, Fintype.card_fin, ← Int.cast_det] at this
    exact pos_of_mul_pos_right this h2.le
  have hM1 : M.det = 1 := Int.eq_one_of_mul_eq_one_left (Int.cast_pos.1 hMp).le hCM'
  rw [hG, hM, Matrix.det_smul, Fintype.card_fin, ← Int.cast_det, hM1, Int.cast_one, mul_one, Formalism.F.rk]

/-- **An even lattice containing its dual has `covol = 2^(rk / 2)`.** -/
theorem covol_eq_selfDual {Λ : Submodule ℤ E} (hΛ : IsEvenSub Λ) (hd : IsSelfDualHalf Λ) :
    Formalism.F.covol Λ = (2 : ℝ) ^ ((Formalism.F.rk Λ : ℝ) / 2) := by
  have := discrete_of_even hΛ
  rw [Formalism.F.covol_eq_gram E Λ _ (Module.finBasis ℤ Λ), det_eq_of_selfDual hΛ hd, sqrt_two_pow]

/-- **Self-duality makes the lattice span.** A vector orthogonal to `Λ` lies in `Λ` with all its real multiples. -/
theorem span_eq_top {Λ : Submodule ℤ E} (hΛ : IsEvenSub Λ) (hd : IsSelfDualHalf Λ) :
    Submodule.span ℝ (Λ : Set E) = ⊤ := by
  by_contra hne
  have hb : (Submodule.span ℝ (Λ : Set E))ᗮ ≠ ⊥ := fun h => hne (Submodule.orthogonal_eq_bot_iff.1 h)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  set t : ℝ := ‖x‖⁻¹
  have hn : ‖t • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0)]
  have hmem : t • x ∈ Λ := hd _ fun y hy => ⟨0, by
    rw [real_inner_smul_left, (Submodule.mem_orthogonal' _ _).1 hx y (Submodule.subset_span hy)]; simp⟩
  have h0 : t • x ≠ 0 := fun e => by rw [e, norm_zero] at hn; exact zero_ne_one hn
  have := two_le_norm_sq hΛ hmem h0
  rw [hn] at this
  norm_num at this

/-- An even lattice containing its dual has full rank. -/
theorem rk_eq_selfDual {Λ : Submodule ℤ E} (hΛ : IsEvenSub Λ) (hd : IsSelfDualHalf Λ) :
    Formalism.F.rk Λ = Module.finrank ℝ E := by
  have := discrete_of_even hΛ
  have : IsZLattice ℝ Λ := ⟨span_eq_top hΛ hd⟩
  exact ZLattice.rank ℝ Λ

/-- A nonzero lattice has positive rank. -/
theorem rk_pos {N : Submodule ℤ E} [DiscreteTopology N] (h : N ≠ ⊥) : 0 < Formalism.F.rk N := by
  have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.2 h
  exact Module.finrank_pos

/-- **Every nonzero sublattice of an even lattice has slope `≤ −½ log 2`.** -/
theorem slope_le_even {N : Submodule ℤ E} (hN : IsEvenSub N) (h : N ≠ ⊥) :
    Formalism.F.slope N ≤ -(1 / 2) * Real.log 2 := by
  have := discrete_of_even hN
  have hr : (0 : ℝ) < Formalism.F.rk N := by exact_mod_cast rk_pos h
  rw [Formalism.F.slope, div_le_iff₀ hr]
  have := deg_le_even hN
  linarith

/-- An even lattice containing its dual, in a space of dimension `≥ 1`, has slope `−½ log 2`. -/
theorem slope_eq_selfDual {Λ : Submodule ℤ E} (hΛ : IsEvenSub Λ) (hd : IsSelfDualHalf Λ)
    (hE : 0 < Module.finrank ℝ E) : Formalism.F.slope Λ = -(1 / 2) * Real.log 2 := by
  have hr : (0 : ℝ) < Formalism.F.rk Λ := by rw [rk_eq_selfDual hΛ hd]; exact_mod_cast hE
  rw [Formalism.F.slope, Formalism.F.deg, covol_eq_selfDual hΛ hd, Real.log_rpow (by norm_num)]
  field_simp

/-- **Semistable.** An even lattice containing its dual: every nonzero sublattice has slope at most the lattice's,
`−½ log 2`, and `μ_max = μ`. -/
theorem semistable_selfDual {Λ : Submodule ℤ E} (hΛ : IsEvenSub Λ) (hd : IsSelfDualHalf Λ)
    (hE : 0 < Module.finrank ℝ E) :
    (∀ N : Submodule ℤ E, N ≤ Λ → N ≠ ⊥ → Formalism.F.slope N ≤ Formalism.F.slope Λ) ∧
    Formalism.F.slope Λ = -(1 / 2) * Real.log 2 ∧ Formalism.F.muMax Λ = Formalism.F.slope Λ := by
  have hs := slope_eq_selfDual hΛ hd hE
  have hup : ∀ N : Submodule ℤ E, N ≤ Λ → N ≠ ⊥ → Formalism.F.slope N ≤ Formalism.F.slope Λ :=
    fun N hN h => hs ▸ slope_le_even (hΛ.mono hN) h
  refine ⟨hup, hs, ?_⟩
  have hne : Λ ≠ ⊥ := by
    intro h
    have := discrete_of_even hΛ
    have := rk_eq_selfDual hΛ hd
    rw [h, Formalism.F.rk, finrank_bot] at this
    omega
  refine IsGreatest.csSup_eq ⟨⟨Λ, le_rfl, hne, rfl⟩, ?_⟩
  rintro _ ⟨N, hN, h, rfl⟩
  exact hup N hN h

end General

section Euclid

variable {n : ℕ}

theorem inner_euc (x y : Fin n → ℝ) : inner ℝ (euc (Fin n) x) (euc (Fin n) y) = x ⬝ᵥ y := by
  simp [euc, dotProduct, PiLp.inner_apply, mul_comm]

theorem mem_zl_euc (L : AddSubgroup (Fin n → ℝ)) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ zl (euc (Fin n)) L.toIntSubmodule ↔ (EuclideanSpace.equiv (Fin n) ℝ) v ∈ L := by
  rw [zl_euc]; rfl

theorem euc_equiv (v : EuclideanSpace ℝ (Fin n)) : euc (Fin n) ((EuclideanSpace.equiv (Fin n) ℝ) v) = v := by
  simp [euc]

/-- `L` read in `EuclideanSpace` through `euc` is even when `x·y ∈ 2ℤ` on `L`. -/
theorem isEvenSub_euc (L : AddSubgroup (Fin n → ℝ)) (hL : ∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z) :
    IsEvenSub (zl (euc (Fin n)) L.toIntSubmodule) := by
  intro a ha b hb
  rw [mem_zl_euc] at ha hb
  rw [← euc_equiv a, ← euc_equiv b, inner_euc]
  exact hL _ ha _ hb

theorem even_of_evenUnimodular {L : AddSubgroup (Fin n → ℝ)} (hL : IsEvenUnimodular L) :
    ∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z :=
  fun x hx y hy => (hL.2 x).2 hx y hy

theorem isSelfDualHalf_euc {L : AddSubgroup (Fin n → ℝ)} (hL : IsEvenUnimodular L) :
    IsSelfDualHalf (zl (euc (Fin n)) L.toIntSubmodule) := by
  intro v hv
  rw [mem_zl_euc]
  refine (hL.2 _).1 fun y hy => ?_
  have := hv (euc (Fin n) y) ((mem_zl_euc L _).2 hy)
  rwa [← euc_equiv v, inner_euc] at this

/-- **Result 1.** If `x·y ∈ 2ℤ` on `L`, every sublattice `N` of `L` has `covol N ≥ 2^(rk N / 2)`. -/
theorem covol_ge_of_even (L : AddSubgroup (Fin n → ℝ)) (hL : ∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z)
    (N : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hN : N ≤ zl (euc (Fin n)) L.toIntSubmodule) :
    (2 : ℝ) ^ ((Formalism.F.rk N : ℝ) / 2) ≤ Formalism.F.covol N :=
  covol_ge_even ((isEvenSub_euc L hL).mono hN)

/-- Result 1 as a degree: `deg N ≤ −(rk N / 2) log 2`. -/
theorem deg_le_of_even (L : AddSubgroup (Fin n → ℝ)) (hL : ∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, x ⬝ᵥ y = 2 * z)
    (N : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hN : N ≤ zl (euc (Fin n)) L.toIntSubmodule) :
    Formalism.F.deg N ≤ -((Formalism.F.rk N : ℝ) / 2) * Real.log 2 :=
  deg_le_even ((isEvenSub_euc L hL).mono hN)

/-- An even unimodular lattice of `ℝⁿ` has rank `n`. -/
theorem rk_of_evenUnimodular {L : AddSubgroup (Fin n → ℝ)} (hL : IsEvenUnimodular L) :
    Formalism.F.rk (zl (euc (Fin n)) L.toIntSubmodule) = n := by
  rw [rk_eq_selfDual (isEvenSub_euc L (even_of_evenUnimodular hL)) (isSelfDualHalf_euc hL), finrank_euclideanSpace_fin]

/-- **Result 2.** An even unimodular lattice of `ℝⁿ` has covolume `2^(n/2)`. -/
theorem covol_eq_of_evenUnimodular {L : AddSubgroup (Fin n → ℝ)} (hL : IsEvenUnimodular L) :
    Formalism.F.covol (zl (euc (Fin n)) L.toIntSubmodule) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [covol_eq_selfDual (isEvenSub_euc L (even_of_evenUnimodular hL)) (isSelfDualHalf_euc hL),
    rk_of_evenUnimodular hL]

/-- Result 2 with Mathlib's covolume, on `ℝⁿ` itself. -/
theorem covolume_eq_of_evenUnimodular {L : AddSubgroup (Fin n → ℝ)} (hL : IsEvenUnimodular L)
    [DiscreteTopology L.toIntSubmodule] [IsZLattice ℝ L.toIntSubmodule] :
    ZLattice.covolume L.toIntSubmodule = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [← covol_eq_of_evenUnimodular hL, zl_euc,
    Formalism.F.covolEqCovolume (EuclideanSpace ℝ (Fin n))
      (ZLattice.comap ℝ L.toIntSubmodule (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap),
    ZLattice.covolume_comap L.toIntSubmodule MeasureTheory.volume MeasureTheory.volume
      (PiLp.volume_preserving_ofLp (Fin n))]

/-- **Result 3. An even unimodular lattice is semistable of slope `−½ log 2`.** Every nonzero sublattice has slope at
most `−½ log 2`, which is the lattice's slope, and `μ_max` is the slope. -/
theorem semistable_of_evenUnimodular {L : AddSubgroup (Fin n → ℝ)} (hL : IsEvenUnimodular L) (hn : 1 ≤ n) :
    (∀ N : Submodule ℤ (EuclideanSpace ℝ (Fin n)), N ≤ zl (euc (Fin n)) L.toIntSubmodule → N ≠ ⊥ →
      Formalism.F.slope N ≤ -(1 / 2) * Real.log 2) ∧
    Formalism.F.slope (zl (euc (Fin n)) L.toIntSubmodule) = -(1 / 2) * Real.log 2 ∧
    Formalism.F.muMax (zl (euc (Fin n)) L.toIntSubmodule) =
      Formalism.F.slope (zl (euc (Fin n)) L.toIntSubmodule) := by
  obtain ⟨h1, h2, h3⟩ := semistable_selfDual (isEvenSub_euc L (even_of_evenUnimodular hL)) (isSelfDualHalf_euc hL)
    (by rw [finrank_euclideanSpace_fin]; omega)
  exact ⟨fun N hN h => h2 ▸ h1 N hN h, h2, h3⟩

end Euclid

section Rung

open RH.EveryLeg

variable (k : ℕ) {S : Finset ℕ}

/-- The bottom of `rungAll k S` is `E8^{k+1}`, the configuration with no legs. -/
theorem rungAll_L (hS : ∀ p ∈ S, p.Prime) : (rungAll k S hS).L = realMany k ∅ := by
  rw [realMany, rungMany, many_empty]; rfl

/-- **Result 4. The legged lattice is semistable of slope `−½ log 2`**, at every rank `8(k + 1)` and for every finite set
`S` of primes; `S = ∅` is `E8^{k+1}`. -/
theorem rung_semistable (hS : ∀ p ∈ S, p.Prime) :
    (∀ N : Submodule ℤ (EuclideanSpace ℝ (Fin (8 * (k + 1)))),
      N ≤ zl (euc (Fin (8 * (k + 1)))) (realMany k S).toIntSubmodule → N ≠ ⊥ →
      Formalism.F.slope N ≤ -(1 / 2) * Real.log 2) ∧
    Formalism.F.slope (zl (euc (Fin (8 * (k + 1)))) (realMany k S).toIntSubmodule) = -(1 / 2) * Real.log 2 ∧
    Formalism.F.muMax (zl (euc (Fin (8 * (k + 1)))) (realMany k S).toIntSubmodule) =
      Formalism.F.slope (zl (euc (Fin (8 * (k + 1)))) (realMany k S).toIntSubmodule) :=
  semistable_of_evenUnimodular (real_evenUnimodular k hS) (by omega)

/-- **Both ends of the tree's shtuka are semistable of the same slope.** For `rungAll k S`, the bundle `L = E8^{k+1}` and
the legged `L'` each have `μ_max = μ = −½ log 2`: the Harder–Narasimhan filtration is trivial at both ends. -/
theorem rungAll_semistable (hS : ∀ p ∈ S, p.Prime) :
    (∀ N : Submodule ℤ (EuclideanSpace ℝ (Fin (8 * (k + 1)))),
      N ≤ zl (euc (Fin (8 * (k + 1)))) (rungAll k S hS).L.toIntSubmodule → N ≠ ⊥ →
      Formalism.F.slope N ≤ -(1 / 2) * Real.log 2) ∧
    (∀ N : Submodule ℤ (EuclideanSpace ℝ (Fin (8 * (k + 1)))),
      N ≤ zl (euc (Fin (8 * (k + 1)))) (rungAll k S hS).L'.toIntSubmodule → N ≠ ⊥ →
      Formalism.F.slope N ≤ -(1 / 2) * Real.log 2) ∧
    Formalism.F.slope (zl (euc (Fin (8 * (k + 1)))) (rungAll k S hS).L.toIntSubmodule) =
      Formalism.F.slope (zl (euc (Fin (8 * (k + 1)))) (rungAll k S hS).L'.toIntSubmodule) ∧
    Formalism.F.muMax (zl (euc (Fin (8 * (k + 1)))) (rungAll k S hS).L.toIntSubmodule) = -(1 / 2) * Real.log 2 ∧
    Formalism.F.muMax (zl (euc (Fin (8 * (k + 1)))) (rungAll k S hS).L'.toIntSubmodule) = -(1 / 2) * Real.log 2 := by
  have h0 : ∀ p ∈ (∅ : Finset ℕ), p.Prime := fun p hp => absurd hp (Finset.notMem_empty p)
  obtain ⟨a1, a2, a3⟩ := rung_semistable k h0
  obtain ⟨b1, b2, b3⟩ := rung_semistable k hS
  rw [rungAll_L k hS, rungAll_L' k hS]
  exact ⟨a1, b1, a2.trans b2.symm, a3.trans a2, b3.trans b2⟩

end Rung

end RH.MeetIntegers.Semistable
