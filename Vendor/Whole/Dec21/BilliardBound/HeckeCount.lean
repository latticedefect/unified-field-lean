import Vendor.Whole.Dec21.BilliardBound.Fold
import Vendor.Whole.Dec21.BilliardBound.Kernel

/-!
# Upper-triangular maps of the half plane, and how often one folds the table

`gen a d b z = (az + b)/d` for positive integers `a`, `d`: the action of `[[a, b], [0, d]] ∈ GL₂(ℝ)`.

* `coe_gen`, `uu_gen`: the formula, and the point-pair invariant `uu` is unchanged by the map.
* `card_meet`: for an integer matrix `A` of determinant `n > 0` acting as `α`, at most `n⁴` elements `g` of `W` put
  `α⁻¹ g⁻¹ x` in the tile. Two of them with the same residue mod `n` differ by a matrix `B ≡ 1` mod `n`; then
  `α⁻¹ B α` is integral and moves a point of the tile into the tile, so it is `±1`.
* `lintegral_comp_le`: `∫_tile G(α z) dμ ≤ n⁴ ∫_tile G dμ` for `G ≥ 0` invariant under `W`.

On the proof path: the Hecke operators are sums of these maps; this bound makes them bounded operators on the table, in
`RH.BilliardBound.Hop`.
-/

set_option autoImplicit false

namespace RH.BilliardBound

open MeasureTheory Set UpperHalfPlane

open scoped ENNReal MatrixGroups

/-! ## 1. The maps -/

/-- `[[a, b], [0, d]]` as an integer matrix. -/
def amat (a d : ℕ+) (b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![(a : ℤ), b; 0, (d : ℤ)]

theorem amat_det (a d : ℕ+) (b : ℤ) : (amat a d b).det = ((a * d : ℕ+) : ℕ) := by
  simp [amat, Matrix.det_fin_two_of]

/-- `[[a, b], [0, d]]` in `GL₂(ℝ)`. -/
noncomputable def agl (a d : ℕ+) (b : ℤ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : ℝ), (b : ℝ); 0, (d : ℝ)] (by
    rw [Matrix.det_fin_two_of]; simp)

theorem agl_val (a d : ℕ+) (b : ℤ) : (agl a d b).val = (amat a d b).map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [agl, amat]

theorem agl_det (a d : ℕ+) (b : ℤ) : 0 < (agl a d b).det.val := by
  simp [agl, Matrix.det_fin_two_of]

/-- `(az + b)/d`. -/
noncomputable def gen (a d : ℕ+) (b : ℤ) (z : ℍ) : ℍ := agl a d b • z

theorem coe_gen (a d : ℕ+) (b : ℤ) (z : ℍ) : (gen a d b z : ℂ) = ((a : ℂ) * z + b) / d := by
  rw [gen, coe_smul_of_det_pos (agl_det a d b)]
  simp [num, denom, agl]

theorem gen_ext {a d : ℕ+} {b : ℤ} {z w : ℍ} (h : (w : ℂ) = ((a : ℂ) * z + b) / d) : gen a d b z = w :=
  UpperHalfPlane.ext (by rw [coe_gen, h])

theorem continuous_gen (a d : ℕ+) (b : ℤ) : Continuous (gen a d b) := continuous_const_smul (agl a d b)

theorem gen_split (a d : ℕ+) (b : ℤ) (z : ℂ) :
    ((a : ℂ) * z + b) / d = (((a : ℝ) / d : ℝ) : ℂ) * z + (((b : ℝ) / d : ℝ) : ℂ) := by
  have hd : ((d : ℕ) : ℂ) ≠ 0 := by exact_mod_cast d.ne_zero
  push_cast
  field_simp

theorem im_gen (a d : ℕ+) (b : ℤ) (z : ℍ) : (gen a d b z : ℂ).im = (a : ℝ) / d * (z : ℂ).im := by
  rw [coe_gen, gen_split]
  simp

/-- **The point-pair invariant is unchanged.** -/
theorem uu_gen (a d : ℕ+) (b : ℤ) (z w : ℍ) : uu (gen a d b z) (gen a d b w) = uu z w := by
  have hc : (0 : ℝ) < (a : ℝ) / d := by positivity
  have e : (gen a d b z : ℂ) - gen a d b w = (((a : ℝ) / d : ℝ) : ℂ) * ((z : ℂ) - w) := by
    rw [coe_gen, coe_gen, gen_split, gen_split]; ring
  unfold uu
  rw [e, Complex.normSq_mul, Complex.normSq_ofReal, im_gen, im_gen]
  have h1 := z.im_pos
  have h2 := w.im_pos
  field_simp

/-! ## 2. Counting -/

/-- A matrix of `GL₂(ℤ)` that induces `g`. -/
noncomputable def rep (g : W) : GL (Fin 2) ℤ := Classical.choose g.2

theorem rho_rep (g : W) : rho (rep g) = g := Classical.choose_spec g.2

theorem rep_smul (g : W) (z : ℍ) : rho (rep g) z = g • z := by rw [rho_rep, W_smul]

/-- A matrix `B ≡ 1` mod `n` conjugated by `A` of determinant `n` is integral. -/
theorem conj_integral (A : Matrix (Fin 2) (Fin 2) ℤ) {n : ℕ} (hn : 0 < n) (hA : A.det = n)
    (B : GL (Fin 2) ℤ) (hB : ∀ i j, (n : ℤ) ∣ (B.val - 1) i j) : ∃ B' : GL (Fin 2) ℤ, A * B'.val = B.val * A := by
  choose X hX using hB
  set Xm : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of X with hXm
  have hBX : B.val = 1 + (n : ℤ) • Xm := by
    ext i j
    have h := hX i j
    simp only [Matrix.sub_apply] at h
    simp only [Matrix.add_apply, Matrix.smul_apply, hXm, Matrix.of_apply, smul_eq_mul]
    linarith
  set M : Matrix (Fin 2) (Fin 2) ℤ := 1 + A.adjugate * Xm * A with hM
  have hAM : A * M = B.val * A := by
    rw [hM, hBX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, Matrix.mul_adjugate, hA, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul]
  have hdet : M.det = B.val.det := by
    have h := congrArg Matrix.det hAM
    rw [Matrix.det_mul, Matrix.det_mul, hA] at h
    have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    exact mul_left_cancel₀ hn0 (by rw [h, mul_comm])
  have hu : IsUnit M.det := by
    rw [hdet]; exact (Matrix.isUnit_iff_isUnit_det _).1 B.isUnit
  exact ⟨Matrix.nonsingInvUnit M hu, hAM⟩

theorem toR_val (B : GL (Fin 2) ℤ) : (toR B).val = B.val.map (Int.castRingHom ℝ) := rfl

/-- **At most `n⁴` elements of `W` put `α⁻¹ g⁻¹ x` in the tile.** -/
theorem card_meet (A : Matrix (Fin 2) (Fin 2) ℤ) {n : ℕ} (hn : 0 < n) (hA : A.det = n) (α : GL (Fin 2) ℝ)
    (hα : α.val = A.map (Int.castRingHom ℝ)) (x : ℍ) :
    ∃ s : Finset W, s.card ≤ n ^ 4 ∧ ∀ g : W, α⁻¹ • (g⁻¹ • x) ∈ tile → g ∈ s := by
  classical
  haveI : NeZero n := ⟨hn.ne'⟩
  let φ : W → Fin 2 → Fin 2 → ZMod n := fun g i j => (((rep g⁻¹).val i j : ℤ) : ZMod n)
  let S : Set W := {g | α⁻¹ • (g⁻¹ • x) ∈ tile}
  have hinj : Set.InjOn φ S := by
    intro g hg g' hg' he
    set A₁ := rep g⁻¹ with hA₁
    set A₂ := rep g'⁻¹ with hA₂
    have hdvd : ∀ i j, (n : ℤ) ∣ A₂.val i j - A₁.val i j := fun i j =>
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrFun he i) j)
    set B : GL (Fin 2) ℤ := A₂ * A₁⁻¹ with hB
    have hB1 : ∀ i j, (n : ℤ) ∣ (B.val - 1) i j := by
      have e : B.val - 1 = (A₂.val - A₁.val) * (A₁⁻¹).val := by
        rw [hB, Units.val_mul, Matrix.sub_mul, ← Units.val_mul A₁, mul_inv_cancel, Units.val_one]
      intro i j
      rw [e, Matrix.mul_apply]
      exact Finset.dvd_sum fun k _ => Dvd.dvd.mul_right (by simpa [Matrix.sub_apply] using hdvd i k) _
    obtain ⟨B', hB'⟩ := conj_integral A hn hA B hB1
    have hrel : α * toR B' = toR B * α := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hα, toR_val, toR_val, ← Matrix.map_mul, ← Matrix.map_mul, hB']
    have hrel' : toR B' * α⁻¹ = α⁻¹ * toR B := by
      calc toR B' * α⁻¹ = α⁻¹ * (α * toR B') * α⁻¹ := by group
        _ = α⁻¹ * (toR B * α) * α⁻¹ := by rw [hrel]
        _ = α⁻¹ * toR B := by group
    have hx1 : g⁻¹ • x = rho A₁ x := (rep_smul g⁻¹ x).symm
    have hx2 : g'⁻¹ • x = rho A₂ x := (rep_smul g'⁻¹ x).symm
    have hmove : rho B' (α⁻¹ • (g⁻¹ • x)) = α⁻¹ • (g'⁻¹ • x) := by
      rw [rho_apply, smul_smul, hrel', mul_smul, hx1, hx2, ← rho_apply, hB, map_mul, map_inv,
        Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    have hpm := tile_rigid (show α⁻¹ • (g⁻¹ • x) ∈ tile from hg) (by rw [hmove]; exact hg')
    have htoR : toR B = 1 ∨ toR B = -1 := by
      have e : toR B = α * toR B' * α⁻¹ := by rw [hrel]; group
      rcases hpm with h | h
      · left; rw [e, h, map_one, mul_one, mul_inv_cancel]
      · right; rw [e, h, toR_neg, map_one, mul_neg, neg_mul, mul_one, mul_inv_cancel]
    have hrhoB : rho B = 1 := by
      ext z
      rw [rho_apply]
      rcases htoR with h | h
      · rw [h, one_smul]; rfl
      · rw [h, UpperHalfPlane.neg_smul, one_smul]; rfl
    have h12 : rho A₂ = rho A₁ := by
      rw [hB, map_mul, map_inv, mul_inv_eq_one] at hrhoB
      exact hrhoB
    have hinv : g'⁻¹ = g⁻¹ := Subtype.ext (by rw [← rho_rep g'⁻¹, ← rho_rep g⁻¹, ← hA₁, ← hA₂, h12])
    exact (inv_inj.1 hinv).symm
  have hS : S.Finite := Set.Finite.of_finite_image (Set.toFinite _) hinj
  refine ⟨hS.toFinset, ?_, fun g hg => hS.mem_toFinset.2 hg⟩
  calc hS.toFinset.card = (hS.toFinset.image φ).card :=
        (Finset.card_image_of_injOn (by rwa [Set.Finite.coe_toFinset])).symm
    _ ≤ (Finset.univ : Finset (Fin 2 → Fin 2 → ZMod n)).card := Finset.card_le_univ _
    _ = n ^ 4 := by simp [Finset.card_univ, Fintype.card_fun, ZMod.card]; ring

/-- **An image of the tile meets at most `n⁴` copies of it**: `∫_tile G(α z) dμ ≤ n⁴ ∫_tile G dμ`. -/
theorem lintegral_comp_le (A : Matrix (Fin 2) (Fin 2) ℤ) {n : ℕ} (hn : 0 < n) (hA : A.det = n)
    (α : GL (Fin 2) ℝ) (hα : α.val = A.map (Int.castRingHom ℝ)) {G : ℍ → ℝ≥0∞} (hG : Measurable G)
    (hGi : ∀ (g : W) z, G (g • z) = G z) :
    ∫⁻ z in tile, G (α • z) ≤ (n ^ 4 : ℕ) * ∫⁻ z in tile, G z := by
  classical
  have hmp := measurePreserving_smul α (volume : Measure ℍ)
  have hemb : MeasurableEmbedding fun z : ℍ => α • z := (MeasurableEquiv.smul α).measurableEmbedding
  set S : Set ℍ := (fun x : ℍ => α⁻¹ • x) ⁻¹' tile with hS
  have hSm : MeasurableSet S := (measurable_const_smul α⁻¹) measurableSet_tile
  have hpre : (fun z : ℍ => α • z) ⁻¹' S = tile := by
    ext z; simp [hS]
  have hc : ∀ g : W, Measurable (((fun x : ℍ => α⁻¹ • g⁻¹ • x) ⁻¹' tile).indicator (1 : ℍ → ℝ≥0∞)) := fun g =>
    measurable_one.indicator (((measurable_const_smul α⁻¹).comp (measurable_const_smul g⁻¹)) measurableSet_tile)
  calc ∫⁻ z in tile, G (α • z) = ∫⁻ x in S, G x := by
        rw [← hpre]; exact hmp.setLIntegral_comp_preimage_emb hemb G S
    _ = ∫⁻ x, S.indicator G x := (lintegral_indicator hSm G).symm
    _ = ∑' g : W, ∫⁻ x in tile, S.indicator G (g⁻¹ • x) := isFundamentalDomain_tile.lintegral_eq_tsum' _
    _ = ∑' g : W, ∫⁻ x in tile, ((fun x : ℍ => α⁻¹ • g⁻¹ • x) ⁻¹' tile).indicator 1 x * G x := by
        refine tsum_congr fun g => lintegral_congr fun x => ?_
        by_cases h : α⁻¹ • g⁻¹ • x ∈ tile
        · rw [indicator_of_mem (show g⁻¹ • x ∈ S from h), indicator_of_mem (show x ∈ _ from h), hGi]
          simp
        · rw [indicator_of_notMem (show g⁻¹ • x ∉ S from h), indicator_of_notMem (show x ∉ _ from h), zero_mul]
    _ = ∫⁻ x in tile, ∑' g : W, ((fun x : ℍ => α⁻¹ • g⁻¹ • x) ⁻¹' tile).indicator 1 x * G x := by
        rw [lintegral_tsum]
        intro g
        exact ((hc g).mul hG).aemeasurable
    _ ≤ ∫⁻ x in tile, (n ^ 4 : ℕ) * G x := by
        refine lintegral_mono fun x => ?_
        rw [ENNReal.tsum_mul_right]
        gcongr
        obtain ⟨s, hs, hmem⟩ := card_meet A hn hA α hα x
        rw [tsum_eq_sum (s := s) fun g hg => indicator_of_notMem (show x ∉ _ from fun h => hg (hmem g h)) _]
        calc ∑ g ∈ s, ((fun x : ℍ => α⁻¹ • g⁻¹ • x) ⁻¹' tile).indicator (1 : ℍ → ℝ≥0∞) x
            ≤ ∑ g ∈ s, (1 : ℝ≥0∞) := Finset.sum_le_sum fun g _ => indicator_le_self' (fun _ _ => zero_le_one) x
          _ = s.card := by simp
          _ ≤ (n ^ 4 : ℕ) := by exact_mod_cast hs
    _ = (n ^ 4 : ℕ) * ∫⁻ x in tile, G x := lintegral_const_mul _ hG

end RH.BilliardBound
