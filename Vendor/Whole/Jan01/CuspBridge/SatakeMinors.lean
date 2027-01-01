import Vendor.Whole.Jan01.CuspBridge.Cartan

/-!
# Cusp bridge, part B5c: minors and the dominance order of double cosets

Tom, 2027-01-01: "keep going". Plan: `dag/plans/2027-01-01_cusp_bridge_plan.md`, part B5.

The ingredient of Satake's generation theorem that neither the tree nor Alpöge's port has: the support of
`1_{K₀ t_r K₀} ⋆ 1_{K₀ ϖ^μ K₀}` lies in double cosets `K₀ ϖ^ν K₀` with `ν ≤ μ + ω_r` in the dominance order. Alpöge's
`cartan_decomposition_unique_holds` (`Ports/AlpogeRow0b/Formalism/SatakeDualWeyl/AdelicIwasawaHecke/Cartan.lean`) is proved
by a pigeonhole on the determinant and gives no dominance. Here, over any nontrivially normed ultrametric field `K` with a
uniformizer:

* `det_mul_expand`: `det (P Q) = ∑_h (∏_i P i (h i)) · det (Q.submatrix h id)` for `P : k × n`, `Q : n × k` (multilinearity of
  the determinant in the rows); with the ultrametric inequality this bounds the `k × k` minors of `P Q` by those of `Q`
  when `P` is integral (`minorBd_left`), and of `Q P` (`minorBd_right`).
* `Sk ν k`, the sum of the last `k` entries; `Sk_le_sum` (exchange): for antitone `ν` every `k` entries sum to at least `Sk ν k`.
* `minorBd_iff`: for `z = k₁ ϖ^ν k₂`, `k₁, k₂ ∈ GL_n(O)`, `ν` antitone, all `k × k` minors of `z` have norm `≤ c` iff
  `‖ϖ‖^{Sk ν k} ≤ c`.
* `dominance` (main): if `a t_r b ϖ^μ c = k₁ ϖ^ν k₂` (all `a, b, c, k₁, k₂ ∈ GL_n(O)`, `μ, ν` antitone), then
  `Sk (μ + ω_r) k ≤ Sk ν k` for every `k ≤ n`, and the totals agree (`total_eq`).
* `eq_of_Sk`: the `Sk` determine `ν`.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands
open scoped Matrix

namespace RH.CuspBridge

namespace Minors

/-! ## 1. Expansion of the determinant of a product -/

theorem det_mul_expand {R : Type*} [CommRing R] {k n : ℕ} (P : Matrix (Fin k) (Fin n) R)
    (Q : Matrix (Fin n) (Fin k) R) :
    (P * Q).det = ∑ h : Fin k → Fin n, (∏ i, P i (h i)) * (Q.submatrix h id).det := by
  have hrow : P * Q = Matrix.of fun i => ∑ j, P i j • Q j := by
    ext i l; simp [Matrix.mul_apply, Finset.sum_apply]
  rw [hrow]
  change (Matrix.detRowAlternating : (Fin k → R) [⋀^Fin k]→ₗ[R] R).toMultilinearMap
    (fun i => ∑ j, P i j • Q j) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

/-! ## 2. Minor bounds -/

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}

/-- All `k × k` minors of `M` have norm at most `c`. -/
def MinorBd (M : Matrix (Fin n) (Fin n) K) (k : ℕ) (c : ℝ) : Prop :=
  ∀ f g : Fin k → Fin n, ‖(M.submatrix f g).det‖ ≤ c

theorem norm_det_le_one {m : ℕ} (M : Matrix (Fin m) (Fin m) K) (hM : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  let M' : Matrix (Fin m) (Fin m) (integers K) := Matrix.of fun i j => ⟨M i j, (mem_integers_iff_norm _).2 (hM i j)⟩
  have h : (integers K).subtype.mapMatrix M' = M := by ext i j; rfl
  rw [← h, ← RingHom.map_det]
  exact norm_coe_le_one _

theorem det_submatrix_eq_zero {k : ℕ} (M : Matrix (Fin n) (Fin n) K) {f : Fin k → Fin n}
    (hf : ¬ Function.Injective f) (g : Fin k → Fin n) : (M.submatrix f g).det = 0 := by
  simp only [Function.Injective, not_forall] at hf
  obtain ⟨i, j, hij, hne⟩ := hf
  exact Matrix.det_zero_of_row_eq hne (by ext l; simp [Matrix.submatrix_apply, hij])

theorem minorBd_left {P Q : Matrix (Fin n) (Fin n) K} (hP : ∀ i j, ‖P i j‖ ≤ 1) {k : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (hQ : MinorBd Q k c) : MinorBd (P * Q) k c := by
  intro f g
  have e : (P * Q).submatrix f g = P.submatrix f id * Q.submatrix id g := by
    ext i j; simp [Matrix.mul_apply]
  rw [e, det_mul_expand]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun h _ => ?_
  rw [norm_mul, norm_prod]
  have h1 : ∏ i, ‖P.submatrix f id i (h i)‖ ≤ 1 :=
    Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => hP _ _)
  have h2 : ‖((Q.submatrix id g).submatrix h id).det‖ ≤ c := by
    simp only [Matrix.submatrix_submatrix, Function.id_comp, Function.comp_id]
    exact hQ h g
  calc (∏ i, ‖P.submatrix f id i (h i)‖) * ‖((Q.submatrix id g).submatrix h id).det‖ ≤ 1 * c :=
        mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = c := one_mul c

theorem minorBd_transpose {M : Matrix (Fin n) (Fin n) K} {k : ℕ} {c : ℝ} (h : MinorBd M k c) :
    MinorBd Mᵀ k c := by
  intro f g
  rw [← Matrix.transpose_submatrix, Matrix.det_transpose]
  exact h g f

theorem minorBd_right {P Q : Matrix (Fin n) (Fin n) K} (hP : ∀ i j, ‖P i j‖ ≤ 1) {k : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (hQ : MinorBd Q k c) : MinorBd (Q * P) k c := by
  have := minorBd_left (P := Pᵀ) (fun i j => hP j i) hc (minorBd_transpose hQ)
  rw [← Matrix.transpose_mul] at this
  have h2 := minorBd_transpose this
  rwa [Matrix.transpose_transpose] at h2

theorem det_diag_mul_submatrix {k : ℕ} (d : Fin n → K) (M : Matrix (Fin n) (Fin n) K) (f g : Fin k → Fin n) :
    ((Matrix.diagonal d * M).submatrix f g).det = (∏ i, d (f i)) * (M.submatrix f g).det := by
  have e : (Matrix.diagonal d * M).submatrix f g = Matrix.diagonal (d ∘ f) * M.submatrix f g := by
    ext i j; simp [Matrix.diagonal_mul]
  rw [e, Matrix.det_mul, Matrix.det_diagonal]
  rfl

/-! ## 3. Sums of the last `k` entries -/

/-- The sum of the last `k` entries. -/
def Sk (ν : Fin n → ℤ) (k : ℕ) : ℤ := ∑ i : Fin n, if n ≤ i.val + k then ν i else 0

/-- The last `k` indices. -/
def lastK (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n => n ≤ i.val + k

/-- The embedding of `Fin k` onto the last `k` indices. -/
def eK {k : ℕ} (hk : k ≤ n) : Fin k ↪ Fin n :=
  ⟨fun j => ⟨n - k + j, by omega⟩, fun a b h => by
    have := congrArg Fin.val h
    simp only at this
    exact Fin.ext (by omega)⟩

theorem lastK_eq_map {k : ℕ} (hk : k ≤ n) : lastK n k = Finset.univ.map (eK hk) := by
  ext i
  simp only [lastK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  constructor
  · intro h
    have hi := i.isLt
    exact ⟨⟨i.val - (n - k), by omega⟩, Fin.ext (show n - k + (i.val - (n - k)) = i.val by omega)⟩
  · rintro ⟨j, -, rfl⟩
    have hj := j.isLt
    show n ≤ n - k + j.val + k
    omega

theorem card_lastK {k : ℕ} (hk : k ≤ n) : (lastK n k).card = k := by
  rw [lastK_eq_map hk, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem Sk_eq_sum (ν : Fin n → ℤ) (k : ℕ) : Sk ν k = ∑ i ∈ lastK n k, ν i := by
  rw [Sk, lastK, Finset.sum_filter]

theorem Sk_eq_sum_eK (ν : Fin n → ℤ) {k : ℕ} (hk : k ≤ n) : Sk ν k = ∑ j, ν (eK hk j) := by
  rw [Sk_eq_sum, lastK_eq_map hk, Finset.sum_map]

theorem Sk_add (μ ω : Fin n → ℤ) (k : ℕ) : Sk (μ + ω) k = Sk μ k + Sk ω k := by
  simp only [Sk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem Sk_n (ν : Fin n → ℤ) : Sk ν n = ∑ i, ν i := by
  simp only [Sk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [if_pos (by omega)]

theorem Sk_succ_sub (ν : Fin n → ℤ) {k : ℕ} (hk : k < n) :
    Sk ν (k + 1) - Sk ν k = ν ⟨n - 1 - k, by omega⟩ := by
  simp only [Sk, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single ⟨n - 1 - k, by omega⟩]
  · rw [if_pos (by simp; omega), if_neg (by simp; omega), sub_zero]
  · intro b _ hb
    have : b.val ≠ n - 1 - k := fun h => hb (Fin.ext h)
    split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The `Sk` determine the exponents.** -/
theorem eq_of_Sk {ν ν' : Fin n → ℤ} (h : ∀ k ≤ n, Sk ν k = Sk ν' k) : ν = ν' := by
  funext i
  have hi0 := i.isLt
  have hk : n - 1 - i.val < n := by omega
  have e1 := Sk_succ_sub ν hk
  have e2 := Sk_succ_sub ν' hk
  rw [h (n - 1 - i.val + 1) (by omega), h (n - 1 - i.val) (by omega)] at e1
  have hi : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i :=
    Fin.ext (show n - 1 - (n - 1 - i.val) = i.val by omega)
  rw [hi] at e1 e2
  rw [← e1, ← e2]

/-- **Exchange.** For antitone `ν`, any `k` distinct entries sum to at least the last `k`. -/
theorem Sk_le_sum {ν : Fin n → ℤ} (hν : Antitone ν) (S : Finset (Fin n)) {k : ℕ} (hS : S.card = k) :
    Sk ν k ≤ ∑ i ∈ S, ν i := by
  classical
  have hk : k ≤ n := by
    have := Finset.card_le_univ S; rw [Fintype.card_fin] at this; omega
  set T := lastK n k with hT
  have hTc : T.card = k := card_lastK hk
  rw [Sk_eq_sum, ← Finset.sum_inter_add_sum_sdiff S T, ← Finset.sum_inter_add_sum_sdiff T S,
    Finset.inter_comm T S]
  have hc1 := Finset.card_sdiff_add_card_inter S T
  have hc2 := Finset.card_sdiff_add_card_inter T S
  rw [Finset.inter_comm T S] at hc2
  have hcard : (T \ S).card = (S \ T).card := by omega
  have key : ∀ a ∈ S \ T, ∀ b ∈ T \ S, ν b ≤ ν a := by
    intro a ha b hb
    simp only [Finset.mem_sdiff, hT, lastK, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hν (Fin.le_def.2 (by omega))
  suffices h : ∑ i ∈ T \ S, ν i ≤ ∑ i ∈ S \ T, ν i by linarith
  by_cases hne : (S \ T).Nonempty
  · obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image (S \ T) ν hne
    calc ∑ i ∈ T \ S, ν i ≤ (T \ S).card • ν a₀ :=
          Finset.sum_le_card_nsmul _ _ _ fun b hb => key a₀ ha₀ b hb
      _ = (S \ T).card • ν a₀ := by rw [hcard]
      _ ≤ ∑ i ∈ S \ T, ν i := Finset.card_nsmul_le_sum _ _ _ fun a ha => hmin a ha
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have : T \ S = ∅ := by rw [← Finset.card_eq_zero, hcard, hne, Finset.card_empty]
    rw [hne, this]

/-! ## 4. Minors of `k₁ ϖ^ν k₂` -/

theorem prod_zpow_eq {ι : Type*} (a : ℝ) (ha : a ≠ 0) (s : Finset ι) (e : ι → ℤ) :
    ∏ i ∈ s, a ^ e i = a ^ ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ ha, ih]

theorem norm_unit_zpow (ϖ : Kˣ) (m : ℤ) : ‖((ϖ ^ m : Kˣ) : K)‖ = ‖(ϖ : K)‖ ^ m := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow]

/-- The norm of `∏ ϖ^{ν (f i)}` over an injective `f`. -/
theorem norm_prod_diag_le (ϖ : Kˣ) (hϖ : IsUnif ϖ) {ν : Fin n → ℤ} (hν : Antitone ν) {k : ℕ}
    {f : Fin k → Fin n} (hf : Function.Injective f) :
    ‖∏ i, ((ϖ ^ ν (f i) : Kˣ) : K)‖ ≤ ‖(ϖ : K)‖ ^ Sk ν k := by
  classical
  have hpos := unif_norm_pos ϖ
  rw [norm_prod]
  simp only [norm_unit_zpow]
  rw [prod_zpow_eq _ hpos.ne']
  apply zpow_le_zpow_right_of_le_one₀ hpos hϖ.lt_one.le
  have hs : ∑ i, ν (f i) = ∑ a ∈ Finset.univ.image f, ν a := by
    rw [Finset.sum_image fun a _ b _ h => hf h]
  rw [hs]
  exact Sk_le_sum hν _ (by rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin])

theorem minorBd_diag (ϖ : Kˣ) (hϖ : IsUnif ϖ) {ν : Fin n → ℤ} (hν : Antitone ν) (k : ℕ) :
    MinorBd (diagPow ϖ ν).val k (‖(ϖ : K)‖ ^ Sk ν k) := by
  classical
  intro f g
  have hpos := unif_norm_pos ϖ
  by_cases hf : Function.Injective f
  · rw [diagPow_val, show (Matrix.diagonal fun i => ((ϖ ^ ν i : Kˣ) : K)) =
        Matrix.diagonal (fun i => ((ϖ ^ ν i : Kˣ) : K)) * 1 from (Matrix.mul_one _).symm,
      det_diag_mul_submatrix, norm_mul]
    have h1 : ‖((1 : Matrix (Fin n) (Fin n) K).submatrix f g).det‖ ≤ 1 := by
      refine norm_det_le_one _ fun i j => ?_
      simp only [Matrix.submatrix_apply, Matrix.one_apply]
      split_ifs <;> simp
    calc ‖∏ i, ((ϖ ^ ν (f i) : Kˣ) : K)‖ * ‖((1 : Matrix (Fin n) (Fin n) K).submatrix f g).det‖
        ≤ ‖(ϖ : K)‖ ^ Sk ν k * 1 :=
          mul_le_mul (norm_prod_diag_le ϖ hϖ hν hf) h1 (norm_nonneg _) (zpow_pos hpos _).le
      _ = _ := mul_one _
  · rw [det_submatrix_eq_zero _ hf, norm_zero]
    exact (zpow_pos hpos _).le

theorem minor_diag_attained (ϖ : Kˣ) (ν : Fin n → ℤ) {k : ℕ} (hk : k ≤ n) :
    ‖((diagPow ϖ ν).val.submatrix (eK hk) (eK hk)).det‖ = ‖(ϖ : K)‖ ^ Sk ν k := by
  classical
  rw [diagPow_val, Matrix.submatrix_diagonal_embedding, Matrix.det_diagonal, norm_prod]
  simp only [Function.comp_apply, norm_unit_zpow]
  rw [prod_zpow_eq _ (unif_norm_pos ϖ).ne', Sk_eq_sum_eK ν hk]

theorem integral_val {g : MGL n K} (hg : g ∈ K0 K n) : ∀ i j, ‖g.val i j‖ ≤ 1 :=
  ((mem_K0_iff g).1 hg).1

theorem integral_inv_val {g : MGL n K} (hg : g ∈ K0 K n) : ∀ i j, ‖(g⁻¹).val i j‖ ≤ 1 :=
  ((mem_K0_iff g).1 hg).2

/-- **Minors of `k₁ ϖ^ν k₂`.** -/
theorem minorBd_iff (ϖ : Kˣ) (hϖ : IsUnif ϖ) {ν : Fin n → ℤ} (hν : Antitone ν) {k₁ k₂ : MGL n K}
    (h₁ : k₁ ∈ K0 K n) (h₂ : k₂ ∈ K0 K n) {k : ℕ} (hk : k ≤ n) (c : ℝ) :
    MinorBd (k₁ * diagPow ϖ ν * k₂).val k c ↔ ‖(ϖ : K)‖ ^ Sk ν k ≤ c := by
  have hpos := unif_norm_pos ϖ
  constructor
  · intro h
    have hc : 0 ≤ c := le_trans (norm_nonneg _) (h (eK hk) (eK hk))
    have hD : (diagPow ϖ ν).val = (k₁⁻¹).val * (k₁ * diagPow ϖ ν * k₂).val * (k₂⁻¹).val := by
      simp only [Units.val_mul, ← mul_assoc, Units.inv_mul, one_mul]
      rw [mul_assoc, Units.mul_inv, mul_one]
    have hD' : MinorBd (diagPow ϖ ν).val k c := by
      rw [hD]
      exact minorBd_right (integral_inv_val h₂) hc (minorBd_left (integral_inv_val h₁) hc h)
    have := hD' (eK hk) (eK hk)
    rwa [minor_diag_attained] at this
  · intro h
    have hc : 0 ≤ c := le_trans (zpow_pos hpos _).le h
    have hD : MinorBd (diagPow ϖ ν).val k c := fun f g => le_trans (minorBd_diag ϖ hϖ hν k f g) h
    rw [Units.val_mul, Units.val_mul]
    exact minorBd_right (integral_val h₂) hc (minorBd_left (integral_val h₁) hc hD)

/-! ## 5. Dominance for `t_r ⋆ ϖ^μ` -/

/-- `ω_r`: one on the first `r` coordinates. -/
def omega (n r : ℕ) : Fin n → ℤ := fun i => if i.val < r then 1 else 0

theorem omega_antitone (n r : ℕ) : Antitone (omega n r) := by
  intro i j hij
  simp only [omega]
  split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; exact h2 (lt_of_le_of_lt (Fin.le_def.1 hij) h1)) |
    norm_num

theorem norm_det_K0 {g : MGL n K} (hg : g ∈ K0 K n) : ‖g.val.det‖ = 1 := by
  have h1 := norm_det_le_one _ (integral_val hg)
  have h2 := norm_det_le_one _ (integral_inv_val hg)
  have h3 : g.val.det * (g⁻¹).val.det = 1 := by rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  have h4 : ‖g.val.det‖ * ‖(g⁻¹).val.det‖ = 1 := by rw [← norm_mul, h3, norm_one]
  nlinarith [norm_nonneg g.val.det, norm_nonneg (g⁻¹).val.det]

theorem norm_det_diagPow (ϖ : Kˣ) (ν : Fin n → ℤ) :
    ‖(diagPow ϖ ν).val.det‖ = ‖(ϖ : K)‖ ^ ∑ i, ν i := by
  rw [diagPow_val, Matrix.det_diagonal, norm_prod]
  simp only [norm_unit_zpow]
  rw [prod_zpow_eq _ (unif_norm_pos ϖ).ne']

/-- **Totals agree.** -/
theorem total_eq (ϖ : Kˣ) (hϖ : IsUnif ϖ) {r : ℕ} {μ ν : Fin n → ℤ} {a b c k₁ k₂ : MGL n K}
    (ha : a ∈ K0 K n) (hb : b ∈ K0 K n) (hc : c ∈ K0 K n) (h₁ : k₁ ∈ K0 K n) (h₂ : k₂ ∈ K0 K n)
    (h : a * diagPow ϖ (omega n r) * b * diagPow ϖ μ * c = k₁ * diagPow ϖ ν * k₂) :
    ∑ i, ν i = ∑ i, (μ + omega n r) i := by
  have hpos := unif_norm_pos ϖ
  have e := congrArg (fun z : MGL n K => ‖z.val.det‖) h
  simp only [Units.val_mul, Matrix.det_mul, norm_mul, norm_det_K0 ha, norm_det_K0 hb, norm_det_K0 hc,
    norm_det_K0 h₁, norm_det_K0 h₂, norm_det_diagPow, one_mul, mul_one] at e
  rw [← zpow_add₀ hpos.ne'] at e
  have := zpow_right_injective₀ hpos (ne_of_lt hϖ.lt_one) e
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  linarith

/-- **Dominance.** If `a t_r b ϖ^μ c = k₁ ϖ^ν k₂` with all five in `GL_n(O)` and `μ, ν` antitone, then
`Sk (μ + ω_r) k ≤ Sk ν k` for every `k ≤ n`. -/
theorem dominance (ϖ : Kˣ) (hϖ : IsUnif ϖ) {r : ℕ} {μ ν : Fin n → ℤ} (hμ : Antitone μ) (hν : Antitone ν)
    {a b c k₁ k₂ : MGL n K} (ha : a ∈ K0 K n) (hb : b ∈ K0 K n) (hc : c ∈ K0 K n) (h₁ : k₁ ∈ K0 K n)
    (h₂ : k₂ ∈ K0 K n) (h : a * diagPow ϖ (omega n r) * b * diagPow ϖ μ * c = k₁ * diagPow ϖ ν * k₂)
    {k : ℕ} (hk : k ≤ n) : Sk (μ + omega n r) k ≤ Sk ν k := by
  classical
  have hpos := unif_norm_pos ϖ
  have hM : MinorBd (b * diagPow ϖ μ * c).val k (‖(ϖ : K)‖ ^ Sk μ k) :=
    (minorBd_iff ϖ hϖ hμ hb hc hk _).2 le_rfl
  have hc0 : (0 : ℝ) ≤ ‖(ϖ : K)‖ ^ Sk (μ + omega n r) k := (zpow_pos hpos _).le
  have hT : MinorBd ((diagPow ϖ (omega n r)).val * (b * diagPow ϖ μ * c).val) k
      (‖(ϖ : K)‖ ^ Sk (μ + omega n r) k) := by
    intro f g
    rw [diagPow_val, det_diag_mul_submatrix, norm_mul]
    by_cases hf : Function.Injective f
    · rw [Sk_add, add_comm (Sk μ k), zpow_add₀ hpos.ne']
      exact mul_le_mul (norm_prod_diag_le ϖ hϖ (omega_antitone n r) hf) (hM f g) (norm_nonneg _)
        (zpow_pos hpos _).le
    · rw [det_submatrix_eq_zero _ hf, norm_zero, mul_zero]; exact hc0
  have hz : MinorBd (k₁ * diagPow ϖ ν * k₂).val k (‖(ϖ : K)‖ ^ Sk (μ + omega n r) k) := by
    rw [← h]
    have e : (a * diagPow ϖ (omega n r) * b * diagPow ϖ μ * c).val =
        a.val * ((diagPow ϖ (omega n r)).val * (b * diagPow ϖ μ * c).val) := by
      simp only [Units.val_mul, mul_assoc]
    rw [e]
    exact minorBd_left (integral_val ha) hc0 hT
  have := (minorBd_iff ϖ hϖ hν h₁ h₂ hk _).1 hz
  exact (zpow_le_zpow_iff_right_of_lt_one₀ hpos hϖ.lt_one).1 this

end Minors

end RH.CuspBridge

#print axioms RH.CuspBridge.Minors.det_mul_expand
#print axioms RH.CuspBridge.Minors.Sk_le_sum
#print axioms RH.CuspBridge.Minors.minorBd_iff
#print axioms RH.CuspBridge.Minors.eq_of_Sk
#print axioms RH.CuspBridge.Minors.total_eq
#print axioms RH.CuspBridge.Minors.dominance
