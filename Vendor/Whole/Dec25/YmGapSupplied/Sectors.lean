import Vendor.Whole.Dec23.OneBox.FluxThree

/-!
# The flux sectors, the spatial chessboard and the kernel floor, on the tree's own 4D SU(2) lattice

Three of ym_gap's inputs are structures with parameters, assumed by the theorems that use them:
* `YangMills.FluxDefect.Sectors a b e₀` (`.lake/ym_gap/YMGap/FluxDefect.lean:88`, 14 theorems): weights of the electric flux sectors
  at the periods `n` and `2n`, nonnegative, each squaring, `e₀` the largest;
* `YangMills.ThermalContraction.Chess` (`ThermalContraction.lean:63`, 3 theorems): `Z_{2L}(M) ≤ Z_L(M)⁸`;
* `YangMills.PositiveEigenfunction.Doeblin k d c` (`PositiveEigenfunction.lean:47`, 13 theorems): `c d⊗d ≤ k ≤ d⊗d`.

All three hold for the 4D Wilson lattice of the tree (`RH.OneBox`, `Vendor/Whole/Dec23/OneBox/`), at every coupling `β ≥ 0`:
* **`sectors_box`**: the eight sectors of electric flux of the slice `a × b × c` (`Twist3.leafB`) are `Sectors`, for `SU(N)` with a
  central element of square one. So ym_gap's flux split is a theorem about `SU(2)` with nothing assumed:
  **`su2_flux_split`**, `Φ ≤ D ≤ D₀ − 2 log(1 − Φ)`, `D` the time defect of the box, `D₀` that of the states with no flux, `Φ` the
  weight of the states with some flux.
* **`box_chess`**: `Z(M, 2L, 2L, 2L) ≤ Z(M, L, L, L)⁸` for `L ≥ 2`, every `M`, every `SU(N)`.
* **`exists_doeblin`**: every positive continuous kernel on a compact space has a floor, so `Doeblin` is no hypothesis on a kernel, only
  a choice of constants; `siteKernel_doeblin` is the transfer kernel. The constant found depends on the volume.

None of this is a gap: `D₀` and `Φ` are bounded by nothing here at large `β`.

Used by name: `RH.OneBox.Twist3.leafB_nonneg`, `leafB_le`, `spectral_leaf`, `sum_leafB`, `Spectral.sq_le`, `noFlux3Z_pos`,
`box_boxZ`, `siteKernel_pos`. The definitions and the algebra of `Sectors` (section `Algebra`) are ym_gap's, statement and proof,
copied because `YMGap/FluxDefect.lean` is not in the build. New: the four theorems named above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.YmGapSupplied.FluxDefect

open MeasureTheory Finset

section Algebra

variable {E : Type*} [Fintype E] (a b : E → ℝ) (e₀ : E)

/-- **Sectors at the periods `n` and `2n`**: nonnegative, each squaring, `e₀` the largest, positive totals and a
positive `b e₀`. -/
structure Sectors : Prop where
  a_nonneg : ∀ e, 0 ≤ a e
  b_nonneg : ∀ e, 0 ≤ b e
  sq : ∀ e, b e ≤ a e ^ 2
  top : ∀ e, a e ≤ a e₀
  posA : 0 < ∑ e, a e
  posb : 0 < b e₀

/-- The defect `2 log A − log B`. -/
def D : ℝ := 2 * Real.log (∑ e, a e) - Real.log (∑ e, b e)

/-- The defect of the sector `e₀`. -/
def D₀ : ℝ := 2 * Real.log (a e₀) - Real.log (b e₀)

/-- The share of the other sectors: the deficit. -/
def deficit : ℝ := 1 - a e₀ / ∑ e, a e

variable {a b e₀}

lemma Sectors.posB (h : Sectors a b e₀) : 0 < ∑ e, b e :=
  lt_of_lt_of_le h.posb (Finset.single_le_sum (fun e _ => h.b_nonneg e) (Finset.mem_univ e₀))

lemma Sectors.pos_a₀ (h : Sectors a b e₀) : 0 < a e₀ := by
  have hb := h.posb
  have := h.sq e₀
  by_contra hc
  have h0 : a e₀ = 0 := le_antisymm (not_lt.mp hc) (h.a_nonneg e₀)
  rw [h0] at this
  linarith

lemma Sectors.a₀_le (h : Sectors a b e₀) : a e₀ ≤ ∑ e, a e :=
  Finset.single_le_sum (fun e _ => h.a_nonneg e) (Finset.mem_univ e₀)

/-- `B ≤ Σ a² ≤ a₀ A`. -/
lemma Sectors.B_le (h : Sectors a b e₀) : ∑ e, b e ≤ a e₀ * ∑ e, a e := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => (h.sq e).trans ?_
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right (h.top e) (h.a_nonneg e)

lemma Sectors.exp_neg_D (h : Sectors a b e₀) :
    Real.exp (-D a b) = (∑ e, b e) / (∑ e, a e) ^ 2 := by
  unfold D
  rw [show -(2 * Real.log (∑ e, a e) - Real.log (∑ e, b e))
      = Real.log (∑ e, b e) - 2 * Real.log (∑ e, a e) by ring, Real.exp_sub, Real.exp_log h.posB,
    show 2 * Real.log (∑ e, a e) = Real.log ((∑ e, a e) ^ 2) by rw [Real.log_pow]; push_cast; ring,
    Real.exp_log (by have := h.posA; positivity)]

/-- **The deficit is at most `1 − e^{−D}`.** -/
theorem deficit_le (h : Sectors a b e₀) : deficit a e₀ ≤ 1 - Real.exp (-D a b) := by
  rw [h.exp_neg_D]
  unfold deficit
  have hA := h.posA
  have hB := h.B_le
  have : (∑ e, b e) / (∑ e, a e) ^ 2 ≤ a e₀ / ∑ e, a e := by
    rw [div_le_div_iff₀ (by positivity) hA]
    nlinarith
  linarith

/-- **The deficit is at most the defect.** -/
theorem deficit_le_defect (h : Sectors a b e₀) : deficit a e₀ ≤ D a b := by
  have h1 := deficit_le h
  have h2 := Real.add_one_le_exp (-D a b)
  linarith

/-- **The defect is nonnegative**: `D ≥ log(A/a₀) ≥ 0`. -/
theorem defect_nonneg (h : Sectors a b e₀) : 0 ≤ D a b := by
  have h1 := deficit_le h
  have h2 : 0 ≤ deficit a e₀ := by
    unfold deficit
    rw [sub_nonneg, div_le_one h.posA]
    exact h.a₀_le
  have h3 : Real.exp (-D a b) ≤ 1 := by linarith
  have := Real.exp_le_one_iff.mp h3
  linarith

/-- **The defect is at most the no-flux defect plus the cost of the deficit**: `D ≤ D₀ − 2 log(1 − Φ)`. -/
theorem defect_le (h : Sectors a b e₀) : D a b ≤ D₀ a b e₀ - 2 * Real.log (1 - deficit a e₀) := by
  have hA := h.posA
  have ha₀ := h.pos_a₀
  have hb₀ := h.posb
  have hB := h.posB
  have e1 : 1 - deficit a e₀ = a e₀ / ∑ e, a e := by unfold deficit; ring
  rw [e1, Real.log_div ha₀.ne' hA.ne']
  unfold D D₀
  have hbB : Real.log (b e₀) ≤ Real.log (∑ e, b e) :=
    Real.log_le_log hb₀ (Finset.single_le_sum (fun e _ => h.b_nonneg e) (Finset.mem_univ e₀))
  linarith

/-- The flux share at `2n` is at most `Φ e^D`. -/
lemma Sectors.flux_share_le (h : Sectors a b e₀) :
    1 - b e₀ / ∑ e, b e ≤ deficit a e₀ * Real.exp (D a b) := by
  classical
  have hA := h.posA
  have ha₀ := h.pos_a₀
  have hB := h.posB
  have hexp : Real.exp (D a b) = (∑ e, a e) ^ 2 / ∑ e, b e := by
    have := h.exp_neg_D
    rw [Real.exp_neg] at this
    have hpos : 0 < (∑ e, b e) / (∑ e, a e) ^ 2 := by positivity
    rw [← inv_inv (Real.exp (D a b)), this, inv_div]
  -- B − b₀ = Σ_{e ≠ e₀} b ≤ Σ_{e ≠ e₀} a² ≤ a₀ (A − a₀)
  have hrest : ∑ e, b e - b e₀ ≤ a e₀ * (∑ e, a e - a e₀) := by
    have eb := Finset.sum_erase_add (s := Finset.univ) (f := fun e => b e) (Finset.mem_univ e₀)
    have ea := Finset.sum_erase_add (s := Finset.univ) (f := fun e => a e) (Finset.mem_univ e₀)
    rw [← eb, ← ea]
    simp only [add_sub_cancel_right]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => (h.sq e).trans ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (h.top e) (h.a_nonneg e)
  rw [hexp]
  unfold deficit
  have key : 1 - b e₀ / ∑ e, b e = (∑ e, b e - b e₀) / ∑ e, b e := by field_simp
  rw [key, div_le_iff₀ hB]
  have e2 : (1 - a e₀ / ∑ e, a e) * ((∑ e, a e) ^ 2 / ∑ e, b e) * ∑ e, b e
      = (∑ e, a e - a e₀) * ∑ e, a e := by field_simp
  rw [e2]
  have : a e₀ * (∑ e, a e - a e₀) ≤ (∑ e, a e - a e₀) * ∑ e, a e := by
    have hd : 0 ≤ ∑ e, a e - a e₀ := sub_nonneg.mpr h.a₀_le
    nlinarith [h.a₀_le]
  linarith

/-- **The no-flux defect is at most the defect plus the flux at `2n`**: `D₀ ≤ D − log(1 − D e^D)` when
`D e^D < 1`. -/
theorem noFlux_le (h : Sectors a b e₀) (hsmall : D a b * Real.exp (D a b) < 1) :
    D₀ a b e₀ ≤ D a b - Real.log (1 - D a b * Real.exp (D a b)) := by
  have hA := h.posA
  have ha₀ := h.pos_a₀
  have hb₀ := h.posb
  have hB := h.posB
  have hshare := h.flux_share_le
  have hΦ := deficit_le_defect h
  have hpos : 0 < 1 - D a b * Real.exp (D a b) := by linarith
  have hw : 1 - D a b * Real.exp (D a b) ≤ b e₀ / ∑ e, b e := by
    have : deficit a e₀ * Real.exp (D a b) ≤ D a b * Real.exp (D a b) :=
      mul_le_mul_of_nonneg_right hΦ (Real.exp_pos _).le
    linarith
  have hlog := Real.log_le_log hpos hw
  rw [Real.log_div hb₀.ne' hB.ne'] at hlog
  have ha : Real.log (a e₀) ≤ Real.log (∑ e, a e) := Real.log_le_log ha₀ h.a₀_le
  unfold D₀
  unfold D at hlog ⊢
  linarith

/-- `−log(1 − x) ≤ 2x` on `[0, 1/2]`. -/
lemma neg_log_one_sub_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : -Real.log (1 - x) ≤ 2 * x := by
  have hpos : 0 < 1 - x := by linarith
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hl
  have hq : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [inv_eq_one_div, div_sub_one hpos.ne', div_le_iff₀ hpos]
    nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 / 2 - x)]
  linarith

theorem deficit_nonneg (h : Sectors a b e₀) : 0 ≤ deficit a e₀ := by
  unfold deficit
  rw [sub_nonneg, div_le_one h.posA]
  exact h.a₀_le

/-- **A small defect bounds the no-flux defect linearly**: `D ≤ 1/6 ⇒ D₀ ≤ 4D`. -/
theorem noFlux_le_four (h : Sectors a b e₀) (hD : D a b ≤ 1 / 6) : D₀ a b e₀ ≤ 4 * D a b := by
  have h0 := defect_nonneg h
  have hexp : Real.exp (D a b) ≤ 6 / 5 := by
    have h1 := Real.add_one_le_exp (-D a b)
    have h2 : Real.exp (D a b) * Real.exp (-D a b) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (D a b)]
  have hx0 : 0 ≤ D a b * Real.exp (D a b) := mul_nonneg h0 (Real.exp_pos _).le
  have hx1 : D a b * Real.exp (D a b) ≤ D a b * (6 / 5) := mul_le_mul_of_nonneg_left hexp h0
  have hlog := neg_log_one_sub_le hx0 (by linarith)
  have hno := noFlux_le h (by linarith)
  linarith

/-- **A small deficit bounds the defect linearly**: `Φ ≤ 1/2 ⇒ D ≤ D₀ + 4Φ`. -/
theorem defect_le_four (h : Sectors a b e₀) (hΦ : deficit a e₀ ≤ 1 / 2) :
    D a b ≤ D₀ a b e₀ + 4 * deficit a e₀ := by
  have h1 := defect_le h
  have h2 := neg_log_one_sub_le (deficit_nonneg h) hΦ
  linarith

end Algebra

/-! ## The sectors of the tree's lattice -/

open StatementsV3 RH.TransferOperator RH.OneBox

/-- **The eight flux sectors of a box are `Sectors`**, at every coupling `β ≥ 0` and period `n ≥ 2`. -/
theorem sectors_box {N : ℕ} {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n)
    (a b c : ℕ) :
    Sectors (fun e => (boxTwist3 N hz hz2 β a b c).leafB e n) (fun e => (boxTwist3 N hz hz2 β a b c).leafB e (2 * n))
      (true, true, true) where
  a_nonneg e := (boxTwist3 N hz hz2 β a b c).leafB_nonneg (siteKernel_symm _ β) (siteKernel_nonneg _ hβ) e hn
  b_nonneg e := (boxTwist3 N hz hz2 β a b c).leafB_nonneg (siteKernel_symm _ β) (siteKernel_nonneg _ hβ) e (by omega)
  sq e := ((boxTwist3 N hz hz2 β a b c).spectral_leaf (siteKernel_symm _ β) (siteKernel_nonneg _ hβ) (Twist3.sgn_sq _)
    (Twist3.sgn_sq _) (Twist3.sgn_sq _)).sq_le hn
  top e := (boxTwist3 N hz hz2 β a b c).leafB_le (siteKernel_pos β) e n
  posA := by
    have : NeZero n := ⟨by omega⟩
    rw [Twist3.sum_leafB, ← boxZ_eq_trZ]
    exact siteZ_pos _ β
  posb := noFlux3Z_pos (by omega) a b c

/-- The weight of the states of the box `n × a × b × c` of `SU(2)` with electric flux in some direction. -/
def fluxShare (β : ℝ) (n a b c : ℕ) : ℝ :=
  1 - noFlux3Z 2 negOne_central negOne_sq β n a b c / boxZ 2 β n a b c

/-- **The flux split of `SU(2)`, with nothing assumed.** At every `β ≥ 0`, period `n ≥ 2` and slice `a × b × c`, the time defect
`D = 2 log Z(n) − log Z(2n)` lies between the weight `Φ` of the states with flux and `D₀ − 2 log(1 − Φ)`, `D₀` the defect of the
states with none. -/
theorem su2_flux_split {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 2 ≤ n) (a b c : ℕ) :
    0 ≤ fluxShare β n a b c ∧
    fluxShare β n a b c ≤ 2 * Real.log (boxZ 2 β n a b c) - Real.log (boxZ 2 β (2 * n) a b c) ∧
    2 * Real.log (boxZ 2 β n a b c) - Real.log (boxZ 2 β (2 * n) a b c) ≤
      (2 * Real.log (noFlux3Z 2 negOne_central negOne_sq β n a b c)
        - Real.log (noFlux3Z 2 negOne_central negOne_sq β (2 * n) a b c)) - 2 * Real.log (1 - fluxShare β n a b c) := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  have h := sectors_box negOne_central negOne_sq hβ hn a b c
  have h1 := deficit_nonneg h
  have h2 := deficit_le_defect h
  have h3 := defect_le h
  simp only [deficit, D, D₀, Twist3.sum_leafB, ← boxZ_eq_trZ] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ## The chessboard in space -/

/-- **The spatial chessboard bound**: `Z(M, 2L, 2L, 2L) ≤ Z(M, L, L, L)⁸` for every positive function of four periods that is
symmetric and a sum of powers in each (`RH.OneBox.Box`). -/
theorem chess_of_box {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (h : Box Z) (M : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    Z M (2 * L) (2 * L) (2 * L) ≤ Z M L L L ^ 8 := by
  have d1 : ∀ b c, Z M (2 * L) b c ≤ Z M L b c ^ 2 := fun b c => by
    rw [h.swap₁ M (2 * L), h.swap₁ M L]; exact (h.spec M b c).sq_le hL
  have d2 : ∀ a c, Z M a (2 * L) c ≤ Z M a L c ^ 2 := fun a c => by
    rw [h.swap₂ M a (2 * L), h.swap₂ M a L]; exact d1 a c
  have d3 : ∀ a b, Z M a b (2 * L) ≤ Z M a b L ^ 2 := fun a b => by
    rw [h.swap₃ M a b (2 * L), h.swap₃ M a b L]; exact d2 a b
  calc Z M (2 * L) (2 * L) (2 * L) ≤ Z M L (2 * L) (2 * L) ^ 2 := d1 _ _
    _ ≤ (Z M L L (2 * L) ^ 2) ^ 2 := pow_le_pow_left₀ (h.pos _ _ _ _).le (d2 _ _) 2
    _ ≤ ((Z M L L L ^ 2) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (h.pos _ _ _ _).le (d3 _ _) 2) 2
    _ = _ := by ring

/-- ym_gap's `Chess` for the 4D Wilson lattice of `SU(N)`, at every coupling and every period. -/
theorem box_chess (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (M : ℕ) {L : ℕ} (hL : 2 ≤ L) :
    boxZ N β M (2 * L) (2 * L) (2 * L) ≤ boxZ N β M L L L ^ 8 :=
  chess_of_box (box_boxZ N hβ) M hL

/-! ## The floor of a kernel -/

/-- ym_gap's `PositiveEigenfunction.Doeblin` (`PositiveEigenfunction.lean:47`). -/
structure Doeblin {S : Type*} [TopologicalSpace S] (k : C(S × S, ℝ)) (d : C(S, ℝ)) (c : ℝ) : Prop where
  d_pos : ∀ x, 0 < d x
  c_pos : 0 < c
  c_le : c ≤ 1
  lower : ∀ x y, c * (d x * d y) ≤ k (x, y)
  upper : ∀ x y, k (x, y) ≤ d x * d y

/-- **Every positive continuous kernel on a compact space has a Doeblin floor**: `d = √(max k)`, `c = min k / max k`. -/
theorem exists_doeblin {S : Type*} [TopologicalSpace S] [CompactSpace S] [Nonempty S] (k : C(S × S, ℝ))
    (hk : ∀ p, 0 < k p) : ∃ (d : C(S, ℝ)) (c : ℝ), Doeblin k d c := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty k.continuous.continuousOn
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty k.continuous.continuousOn
  have hmin : ∀ r, k p ≤ k r := fun r => hp (Set.mem_univ r)
  have hmax : ∀ r, k r ≤ k q := fun r => hq (Set.mem_univ r)
  have e : Real.sqrt (k q) * Real.sqrt (k q) = k q := Real.mul_self_sqrt (hk q).le
  refine ⟨ContinuousMap.const S (Real.sqrt (k q)), k p / k q, fun _ => Real.sqrt_pos.mpr (hk q), div_pos (hk p) (hk q),
    (div_le_one (hk q)).mpr (hmin q), fun x y => ?_, fun x y => ?_⟩
  · show k p / k q * (Real.sqrt (k q) * Real.sqrt (k q)) ≤ _
    rw [e, div_mul_cancel₀ _ (hk q).ne']
    exact hmin _
  · show _ ≤ Real.sqrt (k q) * Real.sqrt (k q)
    rw [e]
    exact hmax _

/-- The transfer kernel of the 4D `SU(N)` lattice on any finite slice has a floor, at every coupling. -/
theorem siteKernel_doeblin (N : ℕ) {S : Type} [Fintype S] (sh : Fin 3 → S → S) (β : ℝ) :
    ∃ (d : C(Links N S, ℝ)) (c : ℝ), Doeblin (siteKernel N sh β) d c :=
  exists_doeblin _ (siteKernel_pos β)

end RH.YmGapSupplied.FluxDefect

#print axioms RH.YmGapSupplied.FluxDefect.sectors_box
#print axioms RH.YmGapSupplied.FluxDefect.su2_flux_split
#print axioms RH.YmGapSupplied.FluxDefect.box_chess
#print axioms RH.YmGapSupplied.FluxDefect.siteKernel_doeblin
