import Vendor.Whole.Dec23.CubeGlue.CubeFlux

/-!
# Colour flux: the irreducible representations of `SU(N)` and how they glue

* `Flux N`: an irreducible continuous representation of `SU(N)`, a colour flux; `char` its character; `Flux.bar` the opposite flux, with
  `χ_{r̄}(U) = χ_r(U⁻¹)`: a face read the other way round carries the opposite colour.
* **`glue_same`**, **`glue_apart`**: Schur's orthogonality. Two faces that share a link carry the same flux when it is integrated, and become one
  face, over the dimension of the flux; two inequivalent fluxes integrate to zero.
* `nality`: the centre of `SU(N)` acts on a flux by a power `n` of `e^{2πi/N}` (triality for `N = 3`). `apart_of_nality`: fluxes of different
  `N`-ality are inequivalent. **`neutral`**: fluxes combine to nothing at a face only if their `N`-alities add to a multiple of `N`.
* `quark N`, `vacuum N`: the defining representation (`quark_irr`: only scalars commute with `SU(N)`) and the trivial one; `colours` is the family
  `1, 3, 3̄` of `SU(3)`, pairwise inequivalent (`colours_apart`).
* **`meson`**, **`no_diquark`**, **`baryon`**: in `SU(3)` a colour and its anticolour combine to nothing in one way, two equal colours in none, and three
  equal colours in one.

Why it is here: `RH.CubeGlue.cube_flux` is for `SU(2)`, where a flux is its own opposite. The colour group has a direction of flux and a charge modulo
three; this is what its cube gluing (`RH.ColourGlue.cube_colour`) runs on.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourGlue

open MeasureTheory StatementsV3
open scoped Matrix

variable {N : ℕ}

/-! ## Colour fluxes -/

/-- A colour flux of `SU(N)`: a continuous representation on `ℂ^dim` such that only the scalars commute with it. -/
structure Flux (N : ℕ) where
  dim : ℕ
  dim_pos : 0 < dim
  rep : SUN N →* Matrix (Fin dim) (Fin dim) ℂ
  cont : Continuous rep
  irr : ∀ M : Matrix (Fin dim) (Fin dim) ℂ, (∀ U, rep U * M = M * rep U) → ∃ c : ℂ, M = c • (1 : Matrix (Fin dim) (Fin dim) ℂ)

namespace Flux

/-- The character of a flux. -/
def char (r : Flux N) (U : SUN N) : ℂ := (r.rep U).trace

theorem continuous_char (r : Flux N) : Continuous r.char := r.cont.matrix_trace

theorem char_one (r : Flux N) : r.char 1 = r.dim := by rw [char, map_one, Matrix.trace_one, Fintype.card_fin]

theorem char_mul_comm (r : Flux N) (U V : SUN N) : r.char (U * V) = r.char (V * U) := by
  rw [char, char, map_mul, map_mul, Matrix.trace_mul_comm]

theorem char_conj (r : Flux N) (g U : SUN N) : r.char (g * U * g⁻¹) = r.char U := by rw [char_mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]

theorem dim_ne (r : Flux N) : (r.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r.dim_pos.ne'

theorem continuous_entry (r : Flux N) (i j : Fin r.dim) : Continuous fun U => r.rep U i j := r.cont.matrix_elem i j

/-- The opposite flux. -/
def bar (r : Flux N) : Flux N where
  dim := r.dim
  dim_pos := r.dim_pos
  rep :=
    { toFun := fun U => (r.rep U⁻¹)ᵀ
      map_one' := by simp
      map_mul' := fun U V => by rw [mul_inv_rev, map_mul, Matrix.transpose_mul] }
  cont := (r.cont.comp continuous_inv).matrix_transpose
  irr M hM := by
    obtain ⟨c, hc⟩ := r.irr Mᵀ fun U => by
      have h := congrArg Matrix.transpose (hM U⁻¹)
      simpa [Matrix.transpose_mul] using h.symm
    exact ⟨c, by rw [← Matrix.transpose_transpose M, hc]; simp⟩

theorem char_bar (r : Flux N) (U : SUN N) : r.bar.char U = r.char U⁻¹ := Matrix.trace_transpose _

end Flux

open Flux

theorem integrable_haar {f : SUN N → ℂ} (hf : Continuous f) : Integrable f (sunHaar N) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ## Schur's orthogonality -/

/-- Two fluxes are inequivalent: no matrix intertwines them. -/
def Apart (r s : Flux N) : Prop := ∀ T : Matrix (Fin r.dim) (Fin s.dim) ℂ, (∀ U, r.rep U * T = T * s.rep U) → T = 0

/-- The average of `r(U) E_{jk} s(U)⁻¹`. -/
def avg (r s : Flux N) (j : Fin r.dim) (k : Fin s.dim) : Matrix (Fin r.dim) (Fin s.dim) ℂ :=
  fun i l => ∫ U, r.rep U i j * s.rep U⁻¹ k l ∂sunHaar N

theorem continuous_pair (r s : Flux N) (i j : Fin r.dim) (k l : Fin s.dim) : Continuous fun U => r.rep U i j * s.rep U⁻¹ k l :=
  (r.continuous_entry i j).mul ((s.continuous_entry k l).comp continuous_inv)

/-- The average intertwines the two fluxes. -/
theorem avg_intertwines (r s : Flux N) (j : Fin r.dim) (k : Fin s.dim) (V : SUN N) : r.rep V * avg r s j k = avg r s j k * s.rep V := by
  ext i l
  have h1 : (r.rep V * avg r s j k) i l = ∫ U, r.rep (V * U) i j * s.rep U⁻¹ k l ∂sunHaar N := by
    simp only [Matrix.mul_apply, avg, ← integral_const_mul]
    rw [← integral_finsetSum _ fun m _ => (integrable_haar (continuous_pair r s m j k l)).const_mul _]
    exact integral_congr_ae (ae_of_all _ fun U => by simp only [map_mul, Matrix.mul_apply, Finset.sum_mul, mul_assoc])
  have h2 : (avg r s j k * s.rep V) i l = ∫ U, r.rep U i j * s.rep (U⁻¹ * V) k l ∂sunHaar N := by
    simp only [Matrix.mul_apply, avg, ← integral_mul_const]
    rw [← integral_finsetSum _ fun m _ => (integrable_haar (continuous_pair r s i j k m)).mul_const _]
    exact integral_congr_ae (ae_of_all _ fun U => by simp only [map_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc])
  rw [h1, h2, ← integral_mul_left_eq_self (μ := sunHaar N) (fun U => r.rep U i j * s.rep (U⁻¹ * V) k l) V]
  exact integral_congr_ae (ae_of_all _ fun U => by simp only; rw [show (V * U)⁻¹ * V = U⁻¹ by group])

/-- **Schur's orthogonality for the entries of one flux.** -/
theorem entry_same (r : Flux N) (i j k l : Fin r.dim) :
    ∫ U, r.rep U i j * r.rep U⁻¹ k l ∂sunHaar N = if i = l ∧ j = k then (1 : ℂ) / r.dim else 0 := by
  obtain ⟨c, hc⟩ := r.irr _ (avg_intertwines r r j k)
  have h1 : ∀ i l, ∫ U, r.rep U i j * r.rep U⁻¹ k l ∂sunHaar N = if i = l then c else 0 := fun i l => by
    have := congrFun (congrFun hc i) l
    simpa [avg, Matrix.smul_apply, Matrix.one_apply] using this
  have h2 : (r.dim : ℂ) * c = if j = k then 1 else 0 := by
    have h3 : ∑ i, ∫ U, r.rep U i j * r.rep U⁻¹ k i ∂sunHaar N = ∑ _i : Fin r.dim, c := Finset.sum_congr rfl fun i _ => by rw [h1, if_pos rfl]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← integral_finsetSum _ fun i _ => integrable_haar (continuous_pair r r i j k i)] at h3
    rw [← h3]
    have h4 : ∀ U : SUN N, ∑ i, r.rep U i j * r.rep U⁻¹ k i = if j = k then 1 else 0 := fun U => by
      have h5 : (r.rep U⁻¹ * r.rep U) k j = (1 : Matrix (Fin r.dim) (Fin r.dim) ℂ) k j := by rw [← map_mul, inv_mul_cancel, map_one]
      rw [Matrix.mul_apply, Matrix.one_apply] at h5
      simp only [mul_comm (r.rep U _ j), h5, eq_comm]
    simp only [h4, integral_const, probReal_univ, one_smul]
  rw [h1]
  by_cases hil : i = l <;> by_cases hjk : j = k
  · rw [if_pos hil, if_pos ⟨hil, hjk⟩, eq_div_iff r.dim_ne, mul_comm, h2, if_pos hjk]
  · rw [if_neg hjk] at h2
    rw [if_pos hil, if_neg fun e => hjk e.2, (mul_eq_zero.1 h2).resolve_left r.dim_ne]
  · rw [if_neg hil, if_neg fun e => hil e.1]
  · rw [if_neg hil, if_neg fun e => hil e.1]

theorem entry_apart {r s : Flux N} (h : Apart r s) (i j : Fin r.dim) (k l : Fin s.dim) : ∫ U, r.rep U i j * s.rep U⁻¹ k l ∂sunHaar N = 0 :=
  congrFun (congrFun (h _ (avg_intertwines r s j k)) i) l

theorem char_mul_entries (r : Flux N) (U V : SUN N) : r.char (U * V) = ∑ i, ∑ j, r.rep U i j * r.rep V j i := by
  rw [char, map_mul]; rfl

/-- Two characters that share a link, by entries. -/
theorem char_mul_char (r s : Flux N) (A B g : SUN N) : r.char (g * A) * s.char (g⁻¹ * B)
    = ∑ i, ∑ j, ∑ k, ∑ l, r.rep A j i * s.rep B l k * (r.rep g i j * s.rep g⁻¹ k l) := by
  rw [char_mul_entries, char_mul_entries, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem integral_char_mul_char (r s : Flux N) (A B : SUN N) : ∫ g, r.char (g * A) * s.char (g⁻¹ * B) ∂sunHaar N
    = ∑ i, ∑ j, ∑ k, ∑ l, r.rep A j i * s.rep B l k * ∫ g, r.rep g i j * s.rep g⁻¹ k l ∂sunHaar N := by
  have hc : ∀ i j k l, Continuous fun g => r.rep A j i * s.rep B l k * (r.rep g i j * s.rep g⁻¹ k l) := fun i j k l =>
    continuous_const.mul (continuous_pair r s i j k l)
  simp only [char_mul_char]
  rw [integral_finsetSum _ fun i _ => integrable_haar (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ => hc i j k l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrable_haar (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ => hc i j k l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => integrable_haar (continuous_finsetSum _ fun l _ => hc i j k l)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun l _ => integrable_haar (hc i j k l)]
  exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

/-- **One flux across a shared link.** -/
theorem glue_same (r : Flux N) (A B : SUN N) : ∫ g, r.char (g * A) * r.char (g⁻¹ * B) ∂sunHaar N = r.char (B * A) / r.dim := by
  rw [integral_char_mul_char]
  simp only [entry_same, ite_and, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [char_mul_entries, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Inequivalent fluxes do not glue.** -/
theorem glue_apart {r s : Flux N} (h : Apart r s) (A B : SUN N) : ∫ g, r.char (g * A) * s.char (g⁻¹ * B) ∂sunHaar N = 0 := by
  rw [integral_char_mul_char]
  simp only [entry_apart h, mul_zero, Finset.sum_const_zero]

/-! ## The charge under the centre -/

section Centre

variable [NeZero N]

/-- The root of unity `e^{2πi/N}`. -/
def root (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

theorem root_primitive : IsPrimitiveRoot (root N) N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)

theorem root_ne_zero : root N ≠ 0 := Complex.exp_ne_zero _

/-- The generator `e^{2πi/N} · 1` of the centre of `SU(N)`. -/
def centre (N : ℕ) [NeZero N] : SUN N := ⟨root N • 1, by
  have h1 : ‖root N‖ = 1 := (root_primitive (N := N)).norm'_eq_one (NeZero.ne N)
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, star_smul, star_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
    Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  refine ⟨?_, (root_primitive (N := N)).pow_eq_one⟩
  have h2 : root N * star (root N) = 1 := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
  rw [h2, one_smul]⟩

theorem centre_comm (U : SUN N) : centre N * U = U * centre N := Subtype.ext (by simp [centre])

theorem centre_pow : centre N ^ N = 1 := Subtype.ext (by
  rw [SubmonoidClass.coe_pow]
  simp only [centre, smul_pow, one_pow, (root_primitive (N := N)).pow_eq_one, one_smul]; rfl)

/-- The centre acts on `r` by the `n`-th power of `e^{2πi/N}`: the flux has `N`-ality `n`. -/
def Nality (r : Flux N) (n : ℕ) : Prop := r.rep (centre N) = root N ^ n • (1 : Matrix (Fin r.dim) (Fin r.dim) ℂ)

/-- Every flux has an `N`-ality. -/
theorem exists_nality (r : Flux N) : ∃ n < N, Nality r n := by
  obtain ⟨c, hc⟩ := r.irr (r.rep (centre N)) fun U => by rw [← map_mul, ← map_mul, centre_comm]
  haveI : NeZero r.dim := ⟨r.dim_pos.ne'⟩
  have h1 : c ^ N = 1 := by
    have h := congrArg r.rep (centre_pow (N := N))
    rw [map_pow, map_one, hc, smul_pow, one_pow] at h
    have := congrFun (congrFun h 0) 0
    simpa using this
  obtain ⟨n, hn, hn'⟩ := (root_primitive (N := N)).eq_pow_of_pow_eq_one h1
  exact ⟨n, hn, by rw [Nality, hc, hn']⟩

theorem char_centre {r : Flux N} {n : ℕ} (h : Nality r n) (U : SUN N) : r.char (centre N * U) = root N ^ n * r.char U := by
  rw [char, map_mul, h, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]; rfl

/-- **Fluxes of different `N`-ality are inequivalent.** -/
theorem apart_of_nality {r s : Flux N} {n m : ℕ} (hr : Nality r n) (hs : Nality s m) (h : root N ^ n ≠ root N ^ m) : Apart r s := by
  intro T hT
  have h1 := hT (centre N)
  rw [hr, hs, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h1
  have h2 : (root N ^ n - root N ^ m) • T = 0 := by rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h)

/-- **Colour neutrality**: fluxes combine to nothing at a face only if their `N`-alities add to a multiple of `N`. -/
theorem neutral {J : Type*} [Fintype J] (r : J → Flux N) (n : J → ℕ) (hr : ∀ j, Nality (r j) (n j))
    (h : ∫ g, ∏ j, (r j).char g ∂sunHaar N ≠ 0) : N ∣ ∑ j, n j := by
  have h1 : ∫ g, ∏ j, (r j).char g ∂sunHaar N = root N ^ (∑ j, n j) * ∫ g, ∏ j, (r j).char g ∂sunHaar N := by
    rw [← integral_const_mul, ← integral_mul_left_eq_self (μ := sunHaar N) (fun g => ∏ j, (r j).char g) (centre N)]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [char_centre (hr _), Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine ((root_primitive (N := N)).pow_eq_one_iff_dvd _).1 ?_
  exact mul_right_cancel₀ h (by rw [one_mul]; exact h1.symm)

theorem nality_bar {r : Flux N} {n : ℕ} (h : Nality r n) (hn : n ≤ N) : Nality r.bar (N - n) := by
  have h1 : r.rep (centre N) * r.rep (centre N)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [h, Matrix.smul_mul, Matrix.one_mul] at h1
  have h2 : root N ^ (N - n) * root N ^ n = 1 := by rw [← pow_add, Nat.sub_add_cancel hn, (root_primitive (N := N)).pow_eq_one]
  have h3 : r.rep (centre N)⁻¹ = root N ^ (N - n) • (1 : Matrix (Fin r.dim) (Fin r.dim) ℂ) := by
    rw [← h1, smul_smul, h2, one_smul]
  show (r.rep (centre N)⁻¹)ᵀ = _
  rw [h3, Matrix.transpose_smul, Matrix.transpose_one]; rfl

end Centre

/-! ## Colour and the vacuum -/

/-- Every unitary matrix is a scalar times an element of `SU(N)`. -/
theorem exists_su [NeZero N] {W : Matrix (Fin N) (Fin N) ℂ} (hW : W ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ g : SUN N, (g : Matrix (Fin N) (Fin N) ℂ) = c • W := by
  have h1 : W * star W = 1 := Matrix.mem_unitaryGroup_iff.1 hW
  have h2 : ‖W.det‖ = 1 := by
    have h := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose, Matrix.det_one, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h)
  have h3 : W.det ≠ 0 := fun h => by rw [h, norm_zero] at h2; exact zero_ne_one h2
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (W.det)⁻¹ (NeZero.pos N)
  have h4 : ‖c‖ = 1 := by
    have h := congrArg norm hc
    rw [norm_pow, norm_inv, h2, inv_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg c) (NeZero.ne N)).1 h
  have h5 : c * star c = 1 := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h4]; simp
  refine ⟨c, fun h => by rw [h, norm_zero] at h4; exact zero_ne_one h4, ⟨c • W, ?_⟩, rfl⟩
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, star_smul, Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul, h5, one_smul,
    Matrix.det_smul, Fintype.card_fin, hc]
  exact ⟨rfl, inv_mul_cancel₀ h3⟩

/-- **Only the scalars commute with `SU(N)`.** -/
theorem quark_irr [NeZero N] (M : Matrix (Fin N) (Fin N) ℂ) (hM : ∀ U : SUN N, (U : Matrix (Fin N) (Fin N) ℂ) * M = M * U) :
    ∃ c : ℂ, M = c • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have h : ∀ W ∈ Matrix.unitaryGroup (Fin N) ℂ, W * M = M * W := fun W hW => by
    obtain ⟨c, hc, g, hg⟩ := exists_su hW
    have h1 := hM g
    rw [hg, Matrix.smul_mul, Matrix.mul_smul] at h1
    exact smul_right_injective _ hc h1
  have hdiag : ∀ i j, i ≠ j → M i j = 0 := fun i j hij => by
    have hD : Matrix.diagonal (fun k : Fin N => if k = i then (-1 : ℂ) else 1) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext k; by_cases hk : k = i <;> simp [hk]
    have e := congrFun (congrFun (h _ hD) i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, if_true, hij.symm, if_false] at e
    linear_combination (-(1 : ℂ) / 2) * e
  have heq : ∀ i j, M i i = M j j := fun i j => by
    have hP : (Equiv.swap i j).permMatrix ℂ ∈ Matrix.unitaryGroup (Fin N) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
        Matrix.permMatrix_one]
    have e := congrFun (congrFun (h _ hP) i) j
    rw [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv] at e
    simp only [Matrix.submatrix_apply, id, Equiv.swap_apply_left, Equiv.symm_swap, Equiv.swap_apply_right] at e
    exact e.symm
  refine ⟨M 0 0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij; simp [heq i 0]
  · simp [hdiag i j hij, Matrix.one_apply_ne hij]

/-- One unit of colour: the defining representation of `SU(N)`. -/
def quark (N : ℕ) [NeZero N] : Flux N where
  dim := N
  dim_pos := NeZero.pos N
  rep := (Matrix.specialUnitaryGroup (Fin N) ℂ).subtype
  cont := continuous_subtype_val
  irr M hM := quark_irr M hM

/-- No flux: the trivial representation. -/
def vacuum (N : ℕ) : Flux N where
  dim := 1
  dim_pos := one_pos
  rep := 1
  cont := continuous_const
  irr M _ := ⟨M 0 0, by ext i j; fin_cases i; fin_cases j; simp⟩

theorem char_quark [NeZero N] (U : SUN N) : (quark N).char U = (U : Matrix (Fin N) (Fin N) ℂ).trace := rfl

theorem char_vacuum (U : SUN N) : (vacuum N).char U = 1 := by
  show (1 : Matrix (Fin 1) (Fin 1) ℂ).trace = 1
  simp

theorem nality_quark [NeZero N] : Nality (quark N) 1 := by rw [Nality, pow_one]; rfl

theorem nality_vacuum [NeZero N] : Nality (vacuum N) 0 := by rw [Nality, pow_zero, one_smul]; rfl

/-- The fluxes `1, 3, 3̄` of `SU(3)`. -/
def colours : Fin 3 → Flux 3 := ![vacuum 3, quark 3, (quark 3).bar]

theorem nality_colours (a : Fin 3) : Nality (colours a) a := by
  fin_cases a
  · exact nality_vacuum
  · exact nality_quark
  · exact nality_bar nality_quark (by norm_num)

/-- **Colour, anticolour and the vacuum are inequivalent.** -/
theorem colours_apart (a b : Fin 3) (h : a ≠ b) : Apart (colours a) (colours b) :=
  apart_of_nality (nality_colours a) (nality_colours b) fun e => h (Fin.ext ((root_primitive (N := 3)).pow_inj a.2 b.2 e))

/-! ## Mesons and baryons -/

/-- **A flux and its opposite combine to nothing in one way.** -/
theorem meson (r : Flux N) : ∫ g, r.char g * r.bar.char g ∂sunHaar N = 1 := by
  have h := glue_same r 1 1
  simp only [mul_one, char_one, div_self r.dim_ne] at h
  simpa only [char_bar] using h

/-- **Two equal colours of `SU(3)` do not combine to nothing.** -/
theorem no_diquark : ∫ g, (quark 3).char g * (quark 3).char g ∂sunHaar 3 = 0 := by
  by_contra h
  have := neutral (fun _ : Fin 2 => quark 3) (fun _ => 1) (fun _ => nality_quark) (by simp only [Fin.prod_univ_two]; exact h)
  norm_num at this

/-- The element of `SU(3)` with a given matrix. -/
def su3 (M : Matrix (Fin 3) (Fin 3) ℂ) (h : M * star M = 1) (hd : M.det = 1) : SUN 3 :=
  ⟨M, Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 h, hd⟩⟩

/-- **Three equal colours combine to nothing in one way**: `∫ (tr U)³ dU = 1` over `SU(3)`. -/
theorem baryon : ∫ g, (quark 3).char g * (quark 3).char g * (quark 3).char g ∂sunHaar 3 = 1 := by
  let f : SUN 3 → ℂ := fun U => U.1 0 0 * U.1 1 1 * U.1 2 2
  let t : SUN 3 → ℂ := fun U => (U.1 0 0 + U.1 1 1 + U.1 2 2) ^ 3
  have he : ∀ i j, Continuous fun U : SUN 3 => U.1 i j := fun i j => continuous_subtype_val.matrix_elem i j
  have hf : Continuous f := ((he 0 0).mul (he 1 1)).mul (he 2 2)
  have ht : Continuous t := (((he 0 0).add (he 1 1)).add (he 2 2)).pow 3
  have avg : ∀ {F : SUN 3 → ℂ} (_ : Continuous F) {n : ℕ} (g : Fin n → SUN 3), ∫ U, ∑ j, F (g j * U) ∂sunHaar 3 = n * ∫ U, F U ∂sunHaar 3 := by
    intro F hF n g
    rw [integral_finsetSum (f := fun j U => F (g j * U)) _ fun j _ => integrable_haar (hF.comp (continuous_const.mul continuous_id))]
    simp only [integral_mul_left_eq_self F, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- signs on the diagonal leave only the product of the three diagonal entries
  let D₁ := su3 !![-1, 0, 0; 0, -1, 0; 0, 0, 1] (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]) (by simp [Matrix.det_fin_three])
  let D₂ := su3 !![-1, 0, 0; 0, 1, 0; 0, 0, -1] (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]) (by simp [Matrix.det_fin_three])
  let D₃ := su3 !![1, 0, 0; 0, -1, 0; 0, 0, -1] (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]) (by simp [Matrix.det_fin_three])
  have h1 : ∀ U : SUN 3, ∑ j, t ((![1, D₁, D₂, D₃] : Fin 4 → SUN 3) j * U) = 24 * f U := fun U => by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val, one_mul, t, f, D₁, D₂, D₃, su3, coe_mul_SUN, Matrix.mul_apply, Fin.sum_univ_three]
    simp; ring
  -- signed permutations of the rows run through the terms of the determinant
  let S₁ := su3 !![0, -1, 0; 1, 0, 0; 0, 0, 1] (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]) (by simp [Matrix.det_fin_three])
  let S₂ := su3 !![0, 0, -1; 0, 1, 0; 1, 0, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]) (by simp [Matrix.det_fin_three])
  let S₃ := su3 !![1, 0, 0; 0, 0, -1; 0, 1, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]) (by simp [Matrix.det_fin_three])
  let S₄ := su3 !![0, 1, 0; 0, 0, 1; 1, 0, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]) (by simp [Matrix.det_fin_three])
  let S₅ := su3 !![0, 0, 1; 1, 0, 0; 0, 1, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]) (by simp [Matrix.det_fin_three])
  have h2 : ∀ U : SUN 3, ∑ j, f ((![1, S₁, S₂, S₃, S₄, S₅] : Fin 6 → SUN 3) j * U) = 1 := fun U => by
    have hd : (U : Matrix (Fin 3) (Fin 3) ℂ).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 U.2).2
    rw [Matrix.det_fin_three] at hd
    rw [Fin.sum_univ_six]
    simp only [Matrix.cons_val, one_mul, f, S₁, S₂, S₃, S₄, S₅, su3, coe_mul_SUN, Matrix.mul_apply, Fin.sum_univ_three]
    simp; linear_combination hd
  have i1 := avg ht ![1, D₁, D₂, D₃]
  have i2 := avg hf ![1, S₁, S₂, S₃, S₄, S₅]
  simp only [h1, h2, integral_const_mul, integral_const, probReal_univ, one_smul] at i1 i2
  push_cast at i1 i2
  have h4 : ∀ U : SUN 3, (quark 3).char U * (quark 3).char U * (quark 3).char U = t U := fun U => by
    simp only [char_quark, Matrix.trace_fin_three, t]; ring
  simp only [h4]
  linear_combination -i1 / 4 - i2

end RH.ColourGlue
