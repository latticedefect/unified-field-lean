import Vendor.Whole.Dec31.CurvatureGap.OneLink
import Vendor.Whole.Dec31.CurvatureGap.SlabFlips

/-!
# One layer of time links: two columns forget each other, and the centre makes what is left small

Hold the space links. The time links between two slices `U`, `V` are then a chain on the sites of a slice with the weight `chainW ω U V`
(`timeW`), one bond for each plaquette: six neighbours for each link. This is the reduction of Durhuus and Fröhlich.

* `touch`, `other`, `chain_lipMoves`, `chain_row`: the one-link laws and their row sums, `τ (4 + 2s)` with the weight `s` to the distance
  in one direction.
* `chain_decay`: the mean of one link, given another at the distance `r`, moves by at most `4√N s^{−r}`.
* `chain_centre`: the layer does not see a turn of all its links by a central element `ζ`. So the mean of a link given another is within
  `4√N s^{−r}` of itself turned by `ζ`, and is small.
* **`pair_bound`**: `|∫ ⟨W_q B W_p⁻¹, D⟩| ≤ (4√N/(|1 − ζ| s^r)) ‖B‖ ‖D‖ ∫`, whatever the slices.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CurvatureGap

open MeasureTheory StatementsV3 Matrix RH.SpectralWeight RH.HurwitzGauge RH.TransferOperator Function
open scoped Matrix.Norms.Frobenius

variable {N L : ℕ}

/-! ## Bonds -/

/-- A bond of the chain: a site and a direction. -/
abbrev Bd (L : ℕ) : Type := SliceSite L × Fin 3

/-- The far end of a bond. -/
def far (p : Bd L) : SliceSite L := sliceShift p.1 p.2

/-- The end of a bond that is not `i`. -/
def other (p : Bd L) (i : SliceSite L) : SliceSite L := if i = p.1 then far p else p.1

/-- The factor that a bond gives the link `i`. -/
def stapleT (U V : SliceConfig N L) (p : Bd L) (i : SliceSite L) (W : SliceSite L → SUN N) : SUN N :=
  if i = p.1 then V p.1 p.2 * (W (far p))⁻¹ * (U p.1 p.2)⁻¹ else (V p.1 p.2)⁻¹ * (W p.1)⁻¹ * U p.1 p.2

theorem gd_stapleT (U V : SliceConfig N L) (p : Bd L) (i : SliceSite L) (z z' : SliceSite L → SUN N) :
    gd (stapleT U V p i z) (stapleT U V p i z') = gd (z (other p i)) (z' (other p i)) := by
  unfold stapleT other
  split_ifs
  · rw [gd_mul_right, gd_mul_left, gd_inv]
  · rw [gd_mul_right, gd_mul_left, gd_inv]

variable [NeZero L] (ω : PlaqWeight N)

theorem far_ne (hL : 2 ≤ L) (p : Bd L) : far p ≠ p.1 := shift_ne hL _ _

/-- The bonds at a site. -/
def touch (i : SliceSite L) : Finset (Bd L) := Finset.univ.filter fun p => i = p.1 ∨ i = far p

/-- The weight of the chain. -/
def chainW (U V : SliceConfig N L) (W : SliceSite L → SUN N) : ℝ := ∏ p : Bd L, ω.w (timePlaquette U W V p.1 p.2)

theorem timeW_eq_chainW (U V : SliceConfig N L) (W : SliceGauge N L) : timeW ω U W V = chainW ω U V W := by
  unfold timeW chainW; rw [Fintype.prod_prod_type]

theorem continuous_chainW (U V : SliceConfig N L) : Continuous (chainW ω U V) := by
  unfold chainW timePlaquette
  exact continuous_finsetProd _ fun p _ => ω.cont.comp (by fun_prop)

theorem chainW_pos (U V : SliceConfig N L) (W : SliceSite L → SUN N) : 0 < chainW ω U V W := Finset.prod_pos fun _ _ => ω.w_pos _

theorem w_stapleT (hL : 2 ≤ L) (U V : SliceConfig N L) {p : Bd L} {i : SliceSite L} (hi : p ∈ touch i) (W : SliceSite L → SUN N)
    (g : SUN N) : ω.w (timePlaquette U (update W i g) V p.1 p.2) = ω.w (g * stapleT U V p i W) := by
  have hne := far_ne hL p
  unfold stapleT timePlaquette
  change ω.w (update W i g p.1 * V p.1 p.2 * (update W i g (far p))⁻¹ * (U p.1 p.2)⁻¹) = _
  split_ifs with h
  · subst h
    rw [update_self, update_of_ne hne]; simp only [mul_assoc]
  · have h2 : i = far p := (Finset.mem_filter.1 hi).2.resolve_left h
    subst h2
    rw [update_self, update_of_ne hne.symm, ← ω.inv,
      show (W p.1 * V p.1 p.2 * g⁻¹ * (U p.1 p.2)⁻¹)⁻¹ = U p.1 p.2 * (g * ((V p.1 p.2)⁻¹ * (W p.1)⁻¹)) by group, w_comm]
    simp only [mul_assoc]

/-- A sum over the bonds at a site: one going out and one coming in for each direction. -/
theorem touch_sum (i : SliceSite L) {f : Bd L → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ∑ p ∈ touch i, f p ≤ ∑ k : Fin 3, (f (i, k) + f (i - Pi.single k 1, k)) := by
  classical
  have hsub : touch i ⊆ (Finset.univ.image fun k : Fin 3 => ((i, k) : Bd L)) ∪
      Finset.univ.image fun k : Fin 3 => ((i - Pi.single k 1, k) : Bd L) := by
    rintro ⟨x, k⟩ hp
    rcases (Finset.mem_filter.1 hp).2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, by rw [h]⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, ?_⟩)
      rw [h]; simp [far, sliceShift]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf p).trans ?_
  have hu : ∀ s t : Finset (Bd L), ∑ p ∈ s ∪ t, f p ≤ ∑ p ∈ s, f p + ∑ p ∈ t, f p := fun s t => by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => hf p)
  refine (hu _ _).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_image fun a _ b _ h => (Prod.ext_iff.1 h).2]
  · rw [Finset.sum_image fun a _ b _ h => (Prod.ext_iff.1 h).2]

theorem card_touch_le (i : SliceSite L) : (touch i).card ≤ 6 := by
  have h := touch_sum i (f := fun _ => 1) fun _ => zero_le_one
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have h2 : ((touch i).card : ℝ) ≤ (6 : ℕ) := h.trans (by norm_num)
  exact_mod_cast h2

/-- The influences in a layer. -/
def chC (τ : ℝ) (i j : SliceSite L) : ℝ := τ * ((touch i).filter fun p => other p i = j).card

theorem chC_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (i j : SliceSite L) : 0 ≤ chC τ i j := by unfold chC; positivity

/-- **The one-link laws of a layer.** -/
theorem chain_lipMoves (hL : 2 ≤ L) {τ : ℝ} (hτ : LipInfl ω τ) (U V : SliceConfig N L) (J : Finset (SliceSite L)) :
    LipMoves (chainW ω U V) J (chC τ) := by
  classical
  intro i _ j _ z z' hzz φ d hd hφ
  have hfac : ∀ y : SliceSite L → SUN N, ∃ A : ℝ, 0 < A ∧
      ∀ g, chainW ω U V (update y i g) = A * ∏ p ∈ touch i, ω.w (g * stapleT U V p i y) := fun y => by
    refine ⟨∏ p ∈ Finset.univ.filter (fun p : Bd L => ¬(i = p.1 ∨ i = far p)), ω.w (timePlaquette U y V p.1 p.2),
      Finset.prod_pos fun _ _ => ω.w_pos _, fun g => ?_⟩
    unfold chainW
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Bd L => i = p.1 ∨ i = far p), mul_comm]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp => ?_) (Finset.prod_congr rfl fun p hp => ?_)
    · have h := (Finset.mem_filter.1 hp).2
      push Not at h
      unfold timePlaquette
      change ω.w (update y i g p.1 * V p.1 p.2 * (update y i g (far p))⁻¹ * (U p.1 p.2)⁻¹) = _
      rw [update_of_ne h.1.symm, update_of_ne h.2.symm]; rfl
    · exact w_stapleT ω hL U V hp y g
  obtain ⟨A, hA, hA'⟩ := hfac z
  obtain ⟨B, hB, hB'⟩ := hfac z'
  simp only [hA', hB']
  rw [mean_const_mul _ _ _ hA.ne', mean_const_mul _ _ _ hB.ne']
  have h1 : OneInfl ω φ (τ * d) := fun l hl a b => hτ.2 l hl a b φ d hd hφ
  refine (h1.many (card_touch_le i) (fun p => stapleT U V p i z) fun p => stapleT U V p i z').trans ?_
  unfold chC
  rw [show τ * (((touch i).filter fun p => other p i = j).card : ℝ) * d * gd (z j) (z' j) =
    τ * d * ((((touch i).filter fun p => other p i = j).card : ℝ) * gd (z j) (z' j)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hτ.1 hd)
  rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [gd_stapleT]
  split_ifs with h
  · rw [h]
  · rw [hzz _ h, gd_self]

/-! ## Weights by the distance in one direction -/

/-- The distance of a residue from `0` round the circle. -/
def cd (z : ZMod L) : ℕ := z.valMinAbs.natAbs

theorem cd_one_le : cd (1 : ZMod L) ≤ 1 := by
  unfold cd
  rw [ZMod.valMinAbs_natAbs_eq_min]
  refine (min_le_left _ _).trans ?_
  have : ((1 : ℕ) : ZMod L).val ≤ 1 := by rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  simpa using this

theorem cd_add_le (a b : ZMod L) : cd (a + b) ≤ cd a + cd b :=
  (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)

theorem cd_neg (a : ZMod L) : cd (-a) = cd a := ZMod.natAbs_valMinAbs_neg a

theorem cd_natCast {R : ℕ} (hR : 2 * R ≤ L) : cd ((R : ℕ) : ZMod L) = R := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  unfold cd
  rw [ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

theorem cd_zero : cd (0 : ZMod L) = 0 := by simp [cd]

/-- `s` to the distance from `q` in the direction `μ`. -/
def wq (s : ℝ) (q : SliceSite L) (μ : Fin 3) (x : SliceSite L) : ℝ := s ^ cd (x μ - q μ)

theorem wq_step {s : ℝ} (hs : 1 ≤ s) (q : SliceSite L) (μ : Fin 3) (x e : SliceSite L) (k : Fin 3)
    (he : e = Pi.single k 1 ∨ e = -Pi.single k 1) : wq s q μ (x + e) ≤ (if k = μ then s else 1) * wq s q μ x := by
  have hs0 : 0 ≤ s := by linarith
  unfold wq
  have e1 : (x + e) μ - q μ = (x μ - q μ) + e μ := by rw [Pi.add_apply]; ring
  rw [e1]
  split_ifs with h
  · subst h
    have h2 : cd (e k) ≤ 1 := by
      rcases he with rfl | rfl
      · rw [Pi.single_eq_same]; exact cd_one_le
      · rw [Pi.neg_apply, Pi.single_eq_same, cd_neg]; exact cd_one_le
    calc _ ≤ s ^ (cd (x k - q k) + 1) := pow_le_pow_right₀ hs ((cd_add_le _ _).trans (Nat.add_le_add_left h2 _))
      _ = _ := by rw [pow_succ]; ring
  · have h2 : e μ = 0 := by
      rcases he with rfl | rfl
      · rw [Pi.single_eq_of_ne (Ne.symm h)]
      · rw [Pi.neg_apply, Pi.single_eq_of_ne (Ne.symm h), neg_zero]
    rw [h2, add_zero, one_mul]

/-- **The row sums of a layer**: four neighbours at the same distance, two one step away. -/
theorem chain_row (hL : 2 ≤ L) {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 1 ≤ s) (q : SliceSite L) (μ : Fin 3) (i : SliceSite L) :
    ∑ j, chC τ i j * wq s q μ j ≤ τ * (4 + 2 * s) * wq s q μ i := by
  classical
  have hw : ∀ j, 0 ≤ wq s q μ j := fun j => pow_nonneg (by linarith) _
  have e : ∑ j, chC τ i j * wq s q μ j = τ * ∑ p ∈ touch i, wq s q μ (other p i) := by
    have e1 : ∀ j, chC τ i j * wq s q μ j = τ * ∑ p ∈ touch i, if other p i = j then wq s q μ j else 0 := fun j => by
      unfold chC
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    simp only [e1]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by rw [Finset.sum_ite_eq]; simp
  rw [e, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((touch_sum i fun p => hw _).trans ?_) hτ
  have h1 : ∀ k : Fin 3, wq s q μ (other ((i, k) : Bd L) i) + wq s q μ (other ((i - Pi.single k 1, k) : Bd L) i) ≤
      2 * ((if k = μ then s else 1) * wq s q μ i) := fun k => by
    have a1 : other ((i, k) : Bd L) i = i + Pi.single k 1 := by unfold other far sliceShift; rw [if_pos rfl]
    have a2 : other ((i - Pi.single k 1, k) : Bd L) i = i + -Pi.single k 1 := by
      unfold other
      have : i ≠ i - Pi.single k 1 := fun h => by
        refine shift_ne hL (i - Pi.single k 1) k ?_
        unfold sliceShift; rw [sub_add_cancel]; exact h
      rw [if_neg this, sub_eq_add_neg]
    rw [a1, a2]
    linarith [wq_step hs q μ i _ k (Or.inl rfl), wq_step hs q μ i _ k (Or.inr rfl)]
  refine (Finset.sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_)
  rw [Fin.sum_univ_three]
  fin_cases μ <;> simp <;> ring

/-! ## The mean of one link given another -/

variable {ω}

/-- **Given another link at the distance `r`, the mean of a link moves by at most `4√N s^{−r}`.** -/
theorem chain_decay (hL : 2 ≤ L) {τ s : ℝ} (hτ : LipInfl ω τ) (hs : 1 ≤ s) (hα : τ * (4 + 2 * s) < 1) (U V : SliceConfig N L)
    (p q : SliceSite L) (μ : Fin 3) (D : Mat N) (y y' : SliceSite L → SUN N) :
    |endMean (chainW ω U V) (Finset.univ.erase p) y (fun W => ip (W q : Mat N) D) -
      endMean (chainW ω U V) (Finset.univ.erase p) y' fun W => ip (W q : Mat N) D| ≤ 4 * Real.sqrt N * ‖D‖ / s ^ cd (p μ - q μ) := by
  classical
  have hs0 : 0 < s := by linarith
  have hip : ∀ A B : Mat N, ip A D - ip B D = ip (A - B) D := fun A B => by
    rw [ip_comm A, ip_comm B, ip_comm (A - B), ip_sub_right]
  have hc : Continuous fun W : SliceSite L → SUN N => ip (W q : Mat N) D := by
    have h0 : Continuous fun g : SUN N => ip (g : Mat N) D := cont_of_gd (C := ‖D‖) fun g g₀ => by
      rw [hip, mul_comm]; exact abs_ip_le _ _
    exact h0.comp (continuous_apply q)
  have hlip : LipBound (fun W : SliceSite L → SUN N => ip (W q : Mat N) D) fun k => if k = q then ‖D‖ else 0 := fun i z z' hz => by
    show |ip (z q : Mat N) D - ip (z' q : Mat N) D| ≤ (if i = q then ‖D‖ else 0) * gd (z i) (z' i)
    split_ifs with h
    · subst h; rw [hip, mul_comm]; exact abs_ip_le _ _
    · rw [hz q (Ne.symm h), sub_self, abs_zero, zero_mul]
  have h1 := lip_decay (continuous_chainW ω U V) (chainW_pos ω U V) (chain_lipMoves ω hL hτ U V (Finset.univ.erase p))
    (chC_nonneg hτ.1) (w := wq s q μ) (fun j _ => one_le_pow₀ hs) (pow_pos hs0 (cd (p μ - q μ)))
    (fun j hj => by
      have : j = p := by by_contra h; exact hj (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)
      rw [this]; exact le_rfl)
    (mul_nonneg hτ.1 (by linarith)) hα (fun i _ => chain_row hL hτ.1 hs q μ i) hc hlip
    (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) y y'
  refine h1.trans (le_of_eq ?_)
  have hm : SpectralWeight.mass (wq s q μ) (fun k => if k = q then ‖D‖ else 0) = ‖D‖ := by
    unfold SpectralWeight.mass
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    unfold wq; rw [sub_self, cd_zero, pow_zero, one_mul]
  rw [hm]; ring

/-! ## The centre -/

theorem ip_sub_left (A B D : Mat N) : ip (A - B) D = ip A D - ip B D := by
  rw [ip_comm A, ip_comm B, ip_comm (A - B), ip_sub_right]

theorem continuous_ip_coe (D : Mat N) : Continuous fun g : SUN N => ip (g : Mat N) D := cont_of_gd (C := ‖D‖) fun g g₀ => by
  rw [← ip_sub_left, mul_comm]; exact abs_ip_le _ _

/-- A complex number passes to the other side as its conjugate. -/
theorem ip_smul_complex (c : ℂ) (A D : Mat N) : ip (c • A) D = ip A (star c • D) := by
  unfold ip
  rw [conjTranspose_smul, star_star, smul_mul_assoc, mul_smul_comm]

/-- **A layer does not see a turn of all its links by a central element.** -/
theorem chainW_centre (U V : SliceConfig N L) {ζ : SUN N} (hζ : ∀ g, ζ * g = g * ζ) (W : SliceSite L → SUN N) :
    chainW ω U V (fun x => ζ * W x) = chainW ω U V W := by
  unfold chainW timePlaquette
  refine Finset.prod_congr rfl fun p _ => ?_
  congr 1
  rw [_root_.mul_inv_rev, show ζ * W p.1 * V p.1 p.2 * ((W (sliceShift p.1 p.2))⁻¹ * ζ⁻¹) * (U p.1 p.2)⁻¹ =
    ζ * (W p.1 * V p.1 p.2 * (W (sliceShift p.1 p.2))⁻¹) * ζ⁻¹ * (U p.1 p.2)⁻¹ by group, hζ]
  group

theorem endMean_centre (U V : SliceConfig N L) {ζ : SUN N} (hζ : ∀ g, ζ * g = g * ζ) (J : Finset (SliceSite L))
    (y : SliceSite L → SUN N) (φ : (SliceSite L → SUN N) → ℝ) :
    endMean (chainW ω U V) J (fun x => ζ * y x) φ = endMean (chainW ω U V) J y fun W => φ fun x => ζ * W x := by
  have hov : ∀ z : SliceSite L → SUN N, ov J (fun x => ζ * y x) (fun x => ζ * z x) = fun x => ζ * ov J y z x := fun z => by
    funext x; unfold ov; split_ifs <;> rfl
  have hmp := gaugeHaar_mul_left (N := N) (L := L) fun _ => ζ
  have hint : ∀ F : (SliceSite L → SUN N) → ℝ, ∫ z, F (fun x => ζ * z x) ∂(Measure.pi fun _ : SliceSite L => sunHaar N) =
      ∫ z, F z ∂(Measure.pi fun _ : SliceSite L => sunHaar N) := fun F =>
    hmp.integral_comp' (f := leftEquiv fun _ => ζ) F
  unfold endMean mean
  rw [← hint fun z => φ (ov J (fun x => ζ * y x) z) * chainW ω U V (ov J (fun x => ζ * y x) z),
    ← hint fun z => chainW ω U V (ov J (fun x => ζ * y x) z)]
  simp only [hov, chainW_centre U V hζ]

theorem endMean_sub (U V : SliceConfig N L) (J : Finset (SliceSite L)) (y : SliceSite L → SUN N) {φ ψ : (SliceSite L → SUN N) → ℝ}
    (hφ : Continuous φ) (hψ : Continuous ψ) :
    endMean (chainW ω U V) J y (fun W => φ W - ψ W) = endMean (chainW ω U V) J y φ - endMean (chainW ω U V) J y ψ := by
  have c0 := continuous_ov (G := SUN N) J y
  have cρ := (continuous_chainW ω U V).comp c0
  have c1 : Continuous fun z => φ (ov J y z) * chainW ω U V (ov J y z) := (hφ.comp c0).mul cρ
  have c2 : Continuous fun z => ψ (ov J y z) * chainW ω U V (ov J y z) := (hψ.comp c0).mul cρ
  have e : ∀ z, (φ (ov J y z) - ψ (ov J y z)) * chainW ω U V (ov J y z) =
      φ (ov J y z) * chainW ω U V (ov J y z) - ψ (ov J y z) * chainW ω U V (ov J y z) := fun z => sub_mul _ _ _
  unfold endMean mean
  simp only [e]
  rw [integral_sub (integrable_cont _ c1) (integrable_cont _ c2), sub_div]

/-- **Given another link at the distance `r`, the mean of a link is at most `4√N/(|1 − ζ| s^r)`.** -/
theorem chain_centre (hL : 2 ≤ L) {τ s : ℝ} (hτ : LipInfl ω τ) (hs : 1 ≤ s) (hα : τ * (4 + 2 * s) < 1) (U V : SliceConfig N L)
    (p q : SliceSite L) (μ : Fin 3) {ζ : SUN N} {c : ℂ} (hc : (ζ : Mat N) = c • (1 : Mat N)) (hc1 : 1 - star c ≠ 0) (D : Mat N)
    (y : SliceSite L → SUN N) :
    |endMean (chainW ω U V) (Finset.univ.erase p) y fun W => ip (W q : Mat N) D| ≤
      4 * Real.sqrt N / (‖1 - star c‖ * s ^ cd (p μ - q μ)) * ‖D‖ := by
  have hs0 : 0 < s := by linarith
  have hζ : ∀ g : SUN N, ζ * g = g * ζ := fun g => Subtype.ext (by
    rw [coe_mul_sun, coe_mul_sun, hc, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
  have hcont : ∀ E : Mat N, Continuous fun W : SliceSite L → SUN N => ip (W q : Mat N) E := fun E =>
    (continuous_ip_coe E).comp (continuous_apply q)
  set E := (1 - star c)⁻¹ • D with hE
  have hD : (1 - star c) • E = D := by rw [hE, smul_smul, mul_inv_cancel₀ hc1, one_smul]
  have hEn : ‖E‖ = ‖D‖ / ‖1 - star c‖ := by rw [hE, norm_smul, norm_inv]; ring
  have h1 := chain_decay hL hτ hs hα U V p q μ E y fun x => ζ * y x
  have hcont2 : Continuous fun W : SliceSite L → SUN N => ip ((ζ * W q : SUN N) : Mat N) E :=
    (continuous_ip_coe E).comp (continuous_const.mul (continuous_apply q))
  rw [endMean_centre U V hζ, ← endMean_sub U V _ y (hcont E) hcont2] at h1
  have e : ∀ W : SliceSite L → SUN N, ip (W q : Mat N) E - ip ((ζ * W q : SUN N) : Mat N) E = ip (W q : Mat N) D := fun W => by
    rw [coe_mul_sun, hc, smul_mul_assoc, one_mul, ip_smul_complex, ← ip_sub_right]
    congr 1
    rw [← hD, sub_smul, one_smul]
  simp only [e] at h1
  refine h1.trans (le_of_eq ?_)
  rw [hEn]
  have : 0 < ‖1 - star c‖ := norm_pos_iff.2 hc1
  field_simp

/-! ## The two columns together -/

theorem integral_split_at (p : SliceSite L) {F : (SliceSite L → SUN N) → ℝ} (hF : Continuous F) :
    ∫ W, F W ∂(Measure.pi fun _ : SliceSite L => sunHaar N) =
      ∫ g, ∫ z, F (ov (Finset.univ.erase p) (fun _ => g) z) ∂(Measure.pi fun _ : SliceSite L => sunHaar N) ∂sunHaar N := by
  rw [YMIRBasin.ConcreteLink.integral_pi_update (fun _ : SliceSite L => sunHaar N) F (integrable_cont _ hF) p]
  have e : ∀ (z : SliceSite L → SUN N) (g : SUN N), update z p g = ov (Finset.univ.erase p) (fun _ => g) z := fun z g => by
    funext x
    unfold ov
    by_cases hx : x = p
    · subst hx; simp
    · simp [hx]
  simp only [e]
  refine integral_integral_swap (f := fun z g => F (ov (Finset.univ.erase p) (fun _ => g) z)) ?_
  refine integrable_cont _ (hF.comp ?_)
  refine continuous_pi fun x => ?_
  unfold ov
  by_cases hx : x ∈ Finset.univ.erase p
  · simp only [hx, if_true]; fun_prop
  · simp only [hx, if_false]; fun_prop

/-- The layer with the link at `p` held at `g`. -/
def held (p : SliceSite L) (g : SUN N) (z : SliceSite L → SUN N) : SliceSite L → SUN N := ov (Finset.univ.erase p) (fun _ => g) z

theorem held_self (p : SliceSite L) (g : SUN N) (z : SliceSite L → SUN N) : held p g z p = g := by unfold held ov; simp

theorem continuous_held (p : SliceSite L) : Continuous (uncurry (held (N := N) p)) := by
  refine continuous_pi fun x => ?_
  show Continuous fun a : SUN N × (SliceSite L → SUN N) => if x ∈ Finset.univ.erase p then a.2 x else a.1
  split_ifs
  · exact (continuous_apply x).comp continuous_snd
  · exact continuous_fst

theorem continuous_held_right (p : SliceSite L) (g : SUN N) : Continuous (held (N := N) p g) := (continuous_held p).comp (Continuous.prodMk_right g)

/-- What stands between the two links goes to the other side. -/
theorem ip_between (B D X G : Mat N) : ip (X * B * Gᴴ) D = ip X (D * G * Bᴴ) := by
  unfold ip
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  congr 2; noncomm_ring

theorem column_bound (hL : 2 ≤ L) {τ s : ℝ} (hτ : LipInfl ω τ) (hs : 1 ≤ s) (hα : τ * (4 + 2 * s) < 1) (U V : SliceConfig N L)
    (p q : SliceSite L) (μ : Fin 3) {ζ : SUN N} {c : ℂ} (hc : (ζ : Mat N) = c • (1 : Mat N)) (hc1 : 1 - star c ≠ 0)
    (B D : Mat N) (g : SUN N) :
    |∫ z, ip ((held p g z q : Mat N) * B * (held p g z p : Mat N)ᴴ) D * chainW ω U V (held p g z)
        ∂(Measure.pi fun _ : SliceSite L => sunHaar N)| ≤
      4 * Real.sqrt N / (‖1 - star c‖ * s ^ cd (p μ - q μ)) * ‖B‖ * ‖D‖ *
        ∫ z, chainW ω U V (held p g z) ∂(Measure.pi fun _ : SliceSite L => sunHaar N) := by
  have hs0 : 0 < s := by linarith
  have hZ : 0 < ∫ z, chainW ω U V (held p g z) ∂(Measure.pi fun _ : SliceSite L => sunHaar N) :=
    int_pos _ ((continuous_chainW ω U V).comp (continuous_held_right p g)) fun _ => chainW_pos ω U V _
  have h1 := chain_centre hL hτ hs hα U V p q μ hc hc1 (D * (g : Mat N) * Bᴴ) fun _ => g
  have e0 : endMean (chainW ω U V) (Finset.univ.erase p) (fun _ => g) (fun W => ip (W q : Mat N) (D * (g : Mat N) * Bᴴ)) =
      (∫ z, ip (held p g z q : Mat N) (D * (g : Mat N) * Bᴴ) * chainW ω U V (held p g z) ∂(Measure.pi fun _ : SliceSite L => sunHaar N)) /
        ∫ z, chainW ω U V (held p g z) ∂(Measure.pi fun _ : SliceSite L => sunHaar N) := rfl
  rw [e0, abs_div, abs_of_pos hZ, div_le_iff₀ hZ] at h1
  have e : ∀ z : SliceSite L → SUN N, ip ((held p g z q : Mat N) * B * (held p g z p : Mat N)ᴴ) D =
      ip (held p g z q : Mat N) (D * (g : Mat N) * Bᴴ) := fun z => by rw [held_self, ip_between]
  simp only [e]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hZ.le)
  have h2 : ‖D * (g : Mat N) * Bᴴ‖ ≤ ‖B‖ * ‖D‖ := by
    refine (norm_mul_le _ _).trans (le_of_eq ?_)
    rw [norm_mul_unitary, frobenius_norm_conjTranspose, mul_comm]
  have h3 : 0 ≤ 4 * Real.sqrt N / (‖1 - star c‖ * s ^ cd (p μ - q μ)) := by positivity
  refine (mul_le_mul_of_nonneg_left h2 h3).trans (le_of_eq ?_)
  ring

theorem continuous_columns (p q : SliceSite L) (B D : Mat N) :
    Continuous fun W : SliceSite L → SUN N => ip ((W q : Mat N) * B * (W p : Mat N)ᴴ) D := by
  have h1 : Continuous fun W : SliceSite L → SUN N => (W q : Mat N) := continuous_subtype_val.comp (continuous_apply q)
  have h2 : Continuous fun W : SliceSite L → SUN N => ((W p : Mat N))ᴴ :=
    (continuous_subtype_val.comp (continuous_apply p)).matrix_conjTranspose
  unfold ip
  exact Complex.continuous_re.comp ((((h1.mul continuous_const).mul h2).mul continuous_const).matrix_trace)

/-- **Two columns of one layer**: whatever the slices, and whatever `B` between them,
`|∫ ⟨W_q B W_p⁻¹, D⟩| ≤ (4√N/(|1 − ζ| s^r)) ‖B‖ ‖D‖ ∫`. -/
theorem pair_bound (hL : 2 ≤ L) {τ s : ℝ} (hτ : LipInfl ω τ) (hs : 1 ≤ s) (hα : τ * (4 + 2 * s) < 1) (U V : SliceConfig N L)
    (p q : SliceSite L) (μ : Fin 3) {ζ : SUN N} {c : ℂ} (hc : (ζ : Mat N) = c • (1 : Mat N)) (hc1 : 1 - star c ≠ 0)
    (B D : Mat N) :
    |∫ W, ip ((W q : Mat N) * B * (W p : Mat N)ᴴ) D * chainW ω U V W ∂(Measure.pi fun _ : SliceSite L => sunHaar N)| ≤
      4 * Real.sqrt N / (‖1 - star c‖ * s ^ cd (p μ - q μ)) * ‖B‖ * ‖D‖ *
        ∫ W, chainW ω U V W ∂(Measure.pi fun _ : SliceSite L => sunHaar N) := by
  have cρ := continuous_chainW ω U V
  have c2 : Continuous fun W : SliceSite L → SUN N => ip ((W q : Mat N) * B * (W p : Mat N)ᴴ) D * chainW ω U V W :=
    (continuous_columns p q B D).mul cρ
  have e1 := integral_split_at p c2
  have e2 := integral_split_at p cρ
  have cZ : Continuous fun g : SUN N => ∫ z, chainW ω U V (held p g z) ∂(Measure.pi fun _ : SliceSite L => sunHaar N) := by
    have hu : Continuous (uncurry fun (g : SUN N) (z : SliceSite L → SUN N) => chainW ω U V (held p g z)) := cρ.comp (continuous_held p)
    have := continuous_parametric_integral_of_continuous (μ := Measure.pi fun _ : SliceSite L => sunHaar N) hu isCompact_univ
    simpa using this
  rw [e1, e2, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
    (integrable_cont _ (continuous_const.mul cZ)) (Filter.Eventually.of_forall fun g => ?_))
  exact column_bound hL hτ hs hα U V p q μ hc hc1 B D g

/-- A bounded real-linear function on matrices is the product with one matrix. -/
theorem exists_riesz {l : Mat N → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : Lin l C) : ∃ X : Mat N, (∀ D, l D = ip X D) ∧ ‖X‖ ≤ C := by
  have e : ∀ D, l D = ip (∑ a : Dir N, l (unitE a) • unitE a) D := fun D => by
    conv_lhs => rw [← sum_unitE D, h.sum]
    rw [ip_comm, ip_sum_right]
    exact Finset.sum_congr rfl fun a _ => by rw [h.smul, ip_smul_right]; ring
  refine ⟨_, e, ?_⟩
  set X := ∑ a : Dir N, l (unitE a) • unitE a with hX
  have h1 : ‖X‖ ^ 2 ≤ C * ‖X‖ := by rw [← ip_self, ← e X]; exact (le_abs_self _).trans (h.bd X)
  rcases (norm_nonneg X).eq_or_lt with h0 | h0
  · rw [← h0]; exact hC
  · nlinarith

end RH.CurvatureGap

end
