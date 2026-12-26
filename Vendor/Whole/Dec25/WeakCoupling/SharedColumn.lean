import Vendor.Whole.Dec25.WeakCoupling.SharedFrame

/-!
# A column of links in one colour: the floor of its drop, at every length and every coupling

Tom, 2026-12-25: "every site has own color frame but could compress a section to one color based on the orientation of the time crystal vs. the 111 direction".

Take `n` parallel links one above the other along a direction `τ`, and carry one colour from the first to the others along `τ`. Along one line there is one way to carry it, so the frames
agree exactly.

* **`col_cost`**: turning the column costs at most `4n + 2` plaquettes, not `6n`: the plaquettes between its links cost nothing.
* **`column_fraction`**: averaging the column removes at least the fraction `1/((2n+1)β + 1)` of the variance of its current in one colour.
* `column_sq_ge`: that variance is not small, from turning the column of links behind it.
* **`columnDrop_ge`**: the drop of a column is at least `m²n²/((4n+2)(2n+1+1/β))`, `m` the mean plaquette, for every length `n < L`, every `β > 0` and every size `L`. It grows with the
  length, from `m²/(18 + 6/β)` for one link (`DropSquare`) towards `m²/8`. `columnDrop_uniform`: at least `1/73` for `β ≥ 256`.

What is not here: a sheet or a cube of links, where the ways to carry a colour go round loops and the frames disagree by the flux through them (`SharedFrame.edgeCost`); so nothing yet on a
block with all its sides growing, and no gap follows.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset
open YMCentre.StrongCoupling (updateLink staple forwardStaple backwardStaple shiftBack shiftBack_ne_self otherDir otherDir_ne latticeShift_shiftBack shiftBack_latticeShift)
open YMIRBasin.ConcreteLink (latticeShift_ne_self one_ne_zero_zmod Link)
open RH.WeakCoupling (lineHol continuous_lineHol along along_shift)

lemma ad_mul (A B : SUN 2) (w : Fin 3 → ℝ) (j : Fin 3) : ad (A * B) w j = ad A (ad B w) j := by
  fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> colours <;> ring

lemma edgeCost_zero_right (P D : SUN 2) (p : Fin 3 → ℝ) : edgeCost P D p (fun _ => 0) = c0 P * ∑ i, p i ^ 2 := by simp [edgeCost, ad]
lemma edgeCost_zero_left (P D : SUN 2) (w : Fin 3 → ℝ) : edgeCost P D (fun _ => 0) w = c0 P * ∑ i, w i ^ 2 := by
  rw [← ad_norm D w]; simp [edgeCost]

section Lattice

variable {L : ℕ} [NeZero L] {β : ℝ} {d τ σ : Fin 4} {n : ℕ} {y : LatticeSite L} {m : MeasurableSpace (LatticeConfig 2 L)}

/-! ### The column -/

/-- The start of the link of the column whose end is `t` steps along `τ` from `y`. -/
def colSite (y : LatticeSite L) (τ d : Fin 4) (t : ℕ) : LatticeSite L := shiftBack (along y τ t) d
/-- The height of a site over `y`. -/
def colT (y : LatticeSite L) (τ : Fin 4) (z : LatticeSite L) : ℕ := (z τ - y τ).val
/-- The links of the column. -/
def InCol (y : LatticeSite L) (τ d : Fin 4) (n : ℕ) (z : LatticeSite L) : Prop := colT y τ z < n ∧ z = colSite y τ d (colT y τ z)

instance : DecidablePred (InCol y τ d n) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

lemma colSite_end (t : ℕ) : latticeShift (colSite y τ d t) d = along y τ t := latticeShift_shiftBack _ _

lemma colSite_tau (hτ : τ ≠ d) (t : ℕ) : colSite y τ d t τ = y τ + t := by
  simp [colSite, shiftBack, along, Pi.single_eq_of_ne hτ]

lemma colT_site (hτ : τ ≠ d) {t : ℕ} (ht : t < L) : colT y τ (colSite y τ d t) = t := by
  rw [colT, colSite_tau hτ, add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt ht]

lemma inCol_site (hτ : τ ≠ d) (hn : n ≤ L) {t : ℕ} (ht : t < n) : InCol y τ d n (colSite y τ d t) := by
  have h := colT_site (y := y) hτ (lt_of_lt_of_le ht hn)
  exact ⟨by rw [h]; exact ht, by rw [h]⟩

/-- A sum over the column. -/
lemma sum_col (hτ : τ ≠ d) (hn : n ≤ L) (g : ℕ → LatticeSite L → ℝ) :
    ∑ z, (if InCol y τ d n z then g (colT y τ z) z else 0) = ∑ t ∈ range n, g t (colSite y τ d t) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun z _ => colT y τ z) (fun t _ => colSite y τ d t) ?_ ?_ ?_ ?_ ?_
  · intro z hz; exact mem_range.mpr (mem_filter.mp hz).2.1
  · intro t ht; exact mem_filter.mpr ⟨mem_univ _, inCol_site hτ hn (mem_range.mp ht)⟩
  · intro z hz; exact (mem_filter.mp hz).2.2.symm
  · intro t ht; exact colT_site hτ (lt_of_lt_of_le (mem_range.mp ht) hn)
  · intro z hz
    have h := (mem_filter.mp hz).2.2
    show g _ z = g _ (colSite y τ d (colT y τ z))
    rw [← h]

lemma step_up (t : ℕ) (hτ : τ ≠ d) : latticeShift (colSite y τ d t) τ = colSite y τ d (t + 1) := by
  funext i
  simp only [latticeShift, colSite, shiftBack, along, Pi.add_apply, Pi.sub_apply, Function.update_apply]
  by_cases hi : i = τ
  · subst hi; simp [Pi.single_eq_of_ne hτ]; ring
  · simp [hi]

/-- Two links of the column are neighbours only along `τ`, one step apart. -/
lemma nb_iff (hL : 2 ≤ L) (hτ : τ ≠ d) (hn : n < L) {z : LatticeSite L} (hz : InCol y τ d n z) (hσ : σ ≠ d) :
    InCol y τ d n (latticeShift z σ) ↔ σ = τ ∧ colT y τ z + 1 < n := by
  constructor
  · intro h
    have hst : σ = τ := by
      by_contra hne
      have h1 := congrFun hz.2 σ
      have h2 := congrFun h.2 σ
      simp only [colSite, shiftBack, along, Pi.sub_apply, Function.update_apply, hne, if_false, Pi.single_eq_of_ne hσ, sub_zero] at h1 h2
      rw [latticeShift, Pi.add_apply, Pi.single_eq_same, h1] at h2
      exact one_ne_zero_zmod hL (by simpa using h2)
    subst hst
    refine ⟨rfl, ?_⟩
    have e : latticeShift z σ = colSite y σ d (colT y σ z + 1) := by rw [← step_up _ hτ, ← hz.2]
    have h3 := h.1
    rwa [e, colT_site hτ (by have := hz.1; omega)] at h3
  · rintro ⟨rfl, h⟩
    rw [hz.2, step_up _ hτ]
    exact inCol_site hτ hn.le h

/-- The field that turns every link of the column about one colour `h`, carried from `y` along the column. -/
def colP (y : LatticeSite L) (τ d : Fin 4) (n : ℕ) (h : Fin 3 → LatticeConfig 2 L → ℝ) (z : LatticeSite L) (i : Fin 3) (U : LatticeConfig 2 L) : ℝ :=
  if InCol y τ d n z then ad (lineHol U τ (colT y τ z) y)⁻¹ (fun j => h j U) i else 0

/-- **The cost of a column in one frame**: `4n + 2` plaquettes, not `6n`. The plaquettes between the links of the column cost nothing. -/
theorem col_cost (hL : 2 ≤ L) (hτ : τ ≠ d) (hn0 : 1 ≤ n) (hn : n < L) (h : Fin 3 → LatticeConfig 2 L → ℝ) (U : LatticeConfig 2 L) :
    ∑ z, ∑ k, edgeCost (pf d z k U) (join d z k U) (fun i => colP y τ d n h z i U) (fun i => colP y τ d n h (latticeShift z (otherDir d k)) i U) ≤
      (4 * n + 2) * ∑ j, h j U ^ 2 := by
  set H := ∑ j, h j U ^ 2 with hH
  have H0 : 0 ≤ H := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hin : ∀ z, InCol y τ d n z → ∑ i, colP y τ d n h z i U ^ 2 = H := fun z hz => by
    simp only [colP, if_pos hz]; exact ad_norm _ _
  have hout : ∀ z, ¬ InCol y τ d n z → (fun i => colP y τ d n h z i U) = fun _ => 0 := fun z hz => by funext i; simp only [colP, if_neg hz]
  set I : LatticeSite L → ℝ := fun z => if InCol y τ d n z then 1 else 0 with hI
  set J : LatticeSite L → Fin 3 → ℝ := fun z k => if InCol y τ d n z ∧ (otherDir d k = τ ∧ colT y τ z + 1 < n) then 1 else 0 with hJ
  have key : ∀ z k, edgeCost (pf d z k U) (join d z k U) (fun i => colP y τ d n h z i U) (fun i => colP y τ d n h (latticeShift z (otherDir d k)) i U) ≤
      H * (I z + I (latticeShift z (otherDir d k)) - 2 * J z k) := fun z k => by
    have hk := otherDir_ne d k
    by_cases h1 : InCol y τ d n z
    · have hiff := nb_iff hL hτ hn h1 hk
      by_cases h2 : InCol y τ d n (latticeShift z (otherDir d k))
      · obtain ⟨e, ht⟩ := hiff.mp h2
        have hz : edgeCost (pf d z k U) (join d z k U) (fun i => colP y τ d n h z i U) (fun i => colP y τ d n h (latticeShift z (otherDir d k)) i U) = 0 := by
          refine edgeCost_aligned _ _ _ _ fun i => ?_
          have e2 : latticeShift z (otherDir d k) = colSite y τ d (colT y τ z + 1) := by rw [e, ← step_up _ hτ, ← h1.2]
          have e3 : colT y τ (latticeShift z (otherDir d k)) = colT y τ z + 1 := by rw [e2, colT_site hτ (by omega)]
          have e4 : join d z k U = U (along y τ (colT y τ z)) τ := by
            unfold join; rw [e]; congr 1
            conv_lhs => rw [h1.2]
            exact colSite_end _
          simp only [colP, if_pos h1, if_pos h2, e3]
          rw [← ad_mul, e4, lineHol_add]
          congr 1
          simp [lineHol]
        have i1 : I z = 1 := if_pos h1
        have i2 : I (latticeShift z (otherDir d k)) = 1 := if_pos h2
        have i3 : J z k = 1 := if_pos ⟨h1, e, ht⟩
        rw [hz, i1, i2, i3]; linarith
      · have hj : J z k = 0 := by simp only [hJ]; rw [if_neg fun hc => h2 (hiff.mpr hc.2)]
        rw [hout _ h2, edgeCost_zero_right, hin z h1, hj]
        simp only [hI, if_pos h1, if_neg h2]
        nlinarith [c0_le_one (pf d z k U)]
    · have hj : J z k = 0 := by simp only [hJ]; rw [if_neg fun hc => h1 hc.1]
      by_cases h2 : InCol y τ d n (latticeShift z (otherDir d k))
      · rw [hout _ h1, edgeCost_zero_left, hin _ h2, hj]
        simp only [hI, if_neg h1, if_pos h2]
        nlinarith [c0_le_one (pf d z k U)]
      · rw [hout _ h1, hout _ h2, edgeCost_zero_right, hj]
        simp [hI, h1, h2]
  refine (Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun k _ => key z k).trans (le_of_eq ?_)
  have s1 : ∑ z, I z = n := by
    have := sum_col (y := y) hτ hn.le fun _ _ => (1 : ℝ)
    simpa [hI] using this
  obtain ⟨κ, hκ⟩ : ∃ κ, otherDir d κ = τ := Fin.exists_succAbove_eq hτ
  have s2 : ∑ z, ∑ k, J z k = n - 1 := by
    have e : ∀ z, ∑ k, J z k = if InCol y τ d n z then (if colT y τ z + 1 < n then (1 : ℝ) else 0) else 0 := fun z => by
      rw [Finset.sum_eq_single κ (fun k _ hk => ?_) (fun hc => absurd (mem_univ κ) hc)]
      · simp only [hJ, hκ, true_and]
        by_cases h1 : InCol y τ d n z <;> by_cases h2 : colT y τ z + 1 < n <;> simp [h1, h2]
      · have : otherDir d k ≠ τ := fun hc => hk (Fin.succAbove_right_injective (p := d) (hc.trans hκ.symm))
        simp [hJ, this]
    simp only [e]
    rw [sum_col (y := y) hτ hn.le fun t _ => if t + 1 < n then (1 : ℝ) else 0]
    obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ, if_neg (by omega), add_zero, Finset.sum_congr rfl fun t ht => if_pos (by have := mem_range.mp ht; omega)]
    simp
  have s3 : ∑ z, ∑ k, I (latticeShift z (otherDir d k)) = 3 * n := by
    rw [Finset.sum_comm]; simp only [sum_shift I, s1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have s4 : ∑ z, ∑ _k : Fin 3, I z = 3 * n := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, s1]; norm_num
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, s2, s3, s4]
  ring

/-! ### What is held -/

/-- What the links outside a set `S` show. -/
@[instance_reducible] def off (S : Set (Link L)) : MeasurableSpace (LatticeConfig 2 L) :=
  MeasurableSpace.comap (fun (U : LatticeConfig 2 L) (l : {l : Link L // l ∉ S}) => U l.1.1 l.1.2) inferInstance

lemma off_le (S : Set (Link L)) : off S ≤ MeasurableSpace.pi := by
  refine Measurable.comap_le (measurable_pi_lambda _ fun l => ?_)
  exact (continuous_link l.1.1 l.1.2).measurable

lemma off_blind {S : Set (Link L)} {z : LatticeSite L} {ρ : Fin 4} (h : (z, ρ) ∈ S) : Blind (off S) z ρ := by
  rintro _ ⟨T, -, rfl⟩ U g
  have e : (fun l : {l : Link L // l ∉ S} => updateLink U z ρ g l.1.1 l.1.2) = fun l => U l.1.1 l.1.2 := by
    funext l
    exact updateLink_of_ne U g fun hc => l.2 (by rw [show l.1 = (z, ρ) from Prod.ext hc.1 hc.2]; exact h)
  simp only [Set.mem_preimage]
  rw [e]

lemma off_link {S : Set (Link L)} {z : LatticeSite L} {ρ : Fin 4} (h : (z, ρ) ∉ S) : Measurable[off S] fun U : LatticeConfig 2 L => U z ρ :=
  fun t ht => ⟨(fun f : {l : Link L // l ∉ S} → SUN 2 => f ⟨(z, ρ), h⟩) ⁻¹' t, measurable_pi_apply _ ht, rfl⟩

lemma off_turn (S : Set (Link L)) : Measurable[off S, off S] (gaugeTransform fun _ => turn : LatticeConfig 2 L → LatticeConfig 2 L) := by
  have hc : Measurable fun u : SUN 2 => turn * u * turn⁻¹ := ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hφ : Measurable fun (V : {l : Link L // l ∉ S} → SUN 2) (l : {l : Link L // l ∉ S}) => turn * V l * turn⁻¹ :=
    measurable_pi_lambda _ fun l => hc.comp (measurable_pi_apply l)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨_, hφ ht, rfl⟩

/-- The links of the column. -/
def colLinks (y : LatticeSite L) (τ d : Fin 4) (n : ℕ) : Set (Link L) := {l | l.2 = d ∧ InCol y τ d n l.1}

lemma line_off (hτ : τ ≠ d) (t : ℕ) (y' : LatticeSite L) : Measurable[off (colLinks y τ d n)] fun U : LatticeConfig 2 L => lineHol U τ t y' := by
  induction t generalizing y' with
  | zero => exact measurable_const
  | succ t ih => exact (off_link fun hc => hτ hc.1).mul (ih (latticeShift y' τ))

lemma colP_seen (hτ : τ ≠ d) {h : Fin 3 → LatticeConfig 2 L → ℝ} (hh : ∀ j, StronglyMeasurable[off (colLinks y τ d n)] (h j)) (z : LatticeSite L) (i : Fin 3) :
    StronglyMeasurable[off (colLinks y τ d n)] (colP y τ d n h z i) := by
  unfold colP
  by_cases hz : InCol y τ d n z
  · simp only [if_pos hz, ad]
    refine Finset.stronglyMeasurable_fun_sum _ fun a _ => (hh a).mul ?_
    refine Measurable.stronglyMeasurable ?_
    have hc : Measurable fun W : SUN 2 => cv i (W⁻¹ * unit a * W⁻¹⁻¹) :=
      ((continuous_cv i).comp ((continuous_inv.mul continuous_const).mul continuous_inv.inv)).measurable
    exact hc.comp (line_off hτ _ _)
  · simp only [if_neg hz]; exact stronglyMeasurable_const

lemma colP_bdd {h : Fin 3 → LatticeConfig 2 L → ℝ} {C : ℝ} (hC0 : 0 ≤ C) {U : LatticeConfig 2 L} (hC : ∀ j, |h j U| ≤ C) (z : LatticeSite L) (i : Fin 3) :
    |colP y τ d n h z i U| ≤ 2 * C := by
  unfold colP
  split_ifs
  · refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 := ad_norm (lineHol U τ (colT y τ z) y)⁻¹ fun j => h j U
    have h2 : ad (lineHol U τ (colT y τ z) y)⁻¹ (fun j => h j U) i ^ 2 ≤ ∑ j, ad (lineHol U τ (colT y τ z) y)⁻¹ (fun j => h j U) j ^ 2 :=
      Finset.single_le_sum (f := fun j => ad (lineHol U τ (colT y τ z) y)⁻¹ (fun j => h j U) j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
    have h3 : ∑ j, h j U ^ 2 ≤ ∑ _j : Fin 3, C ^ 2 := Finset.sum_le_sum fun j _ => sq_le_sq' (abs_le.mp (hC j)).1 (abs_le.mp (hC j)).2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
    push_cast at h3
    nlinarith
  · simpa using hC0

/-! ### The current of the column in one colour -/

lemma cv_lin (M N V : SUN 2) (h : c0 V = 0) (j : Fin 3) : ∑ a, cv a V * cv j (M * unit a * N) = cv j (M * V * N) := by
  have e : cv j (M * V * N) = c0 V * cv j (M * N) + ∑ a, cv a V * cv j (M * unit a * N) := by
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> colours <;> ring
  rw [e, h, zero_mul, zero_add]

lemma c0_unit_conj (W : SUN 2) (b : Fin 3) : c0 (W * unit b * W⁻¹) = 0 := by
  fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> colours <;> ring

/-- A turn carried to its place, read back at the start of the column: from the right of a plaquette. -/
lemma frame_right (W Q : SUN 2) (h : Fin 3 → ℝ) (j : Fin 3) : ∑ a, ad W⁻¹ h a * cv j (W * (Q * unit a) * W⁻¹) = ∑ b, h b * cv j (W * Q * W⁻¹ * unit b) := by
  simp only [ad, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 := cv_lin (W * Q) W⁻¹ (W⁻¹ * unit b * W⁻¹⁻¹) (c0_unit_conj _ b) j
  have e : W * Q * (W⁻¹ * unit b * W⁻¹⁻¹) * W⁻¹ = W * Q * W⁻¹ * unit b := by group
  rw [e] at h1
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc]; congr 3; group

/-- And from the left. -/
lemma frame_left (W Q : SUN 2) (h : Fin 3 → ℝ) (j : Fin 3) : ∑ a, ad W⁻¹ h a * cv j (W * (unit a * Q) * W⁻¹) = ∑ b, h b * cv j (unit b * (W * Q * W⁻¹)) := by
  simp only [ad, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 := cv_lin W (Q * W⁻¹) (W⁻¹ * unit b * W⁻¹⁻¹) (c0_unit_conj _ b) j
  have e : W * (W⁻¹ * unit b * W⁻¹⁻¹) * (Q * W⁻¹) = unit b * (W * Q * W⁻¹) := by group
  rw [e] at h1
  rw [← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_assoc]; congr 3; group

/-- **The twist current of the column in one colour `c`**, in the plane of `d` and its `k`-th other direction: every plaquette is carried to `y` along the column. -/
def colCur (c : SUN 2 → ℝ) (y : LatticeSite L) (τ d : Fin 4) (k : Fin 3) (n : ℕ) (U : LatticeConfig 2 L) : ℝ :=
  ∑ t ∈ range n, (c (lineHol U τ t y * pf d (colSite y τ d t) k U * (lineHol U τ t y)⁻¹) - c (lineHol U τ t y * pb d (colSite y τ d t) k U * (lineHol U τ t y)⁻¹))

lemma continuous_pf (z : LatticeSite L) (k : Fin 3) : Continuous (pf (L := L) d z k) := (continuous_forward z d _).mul (continuous_link z d)
lemma continuous_pb (z : LatticeSite L) (k : Fin 3) : Continuous (pb (L := L) d z k) := (continuous_backward z d _).mul (continuous_link z d)

lemma continuous_colCur {c : SUN 2 → ℝ} (hc : Continuous c) (k : Fin 3) : Continuous (colCur (L := L) c y τ d k n) :=
  continuous_finsetSum _ fun t _ => (hc.comp (((continuous_lineHol τ t y).mul (continuous_pf _ k)).mul (continuous_lineHol τ t y).inv)).sub
    (hc.comp (((continuous_lineHol τ t y).mul (continuous_pb _ k)).mul (continuous_lineHol τ t y).inv))

lemma line_turn (hτ : τ ≠ d) (z : LatticeSite L) (a : Axis3) (s : ℝ) (t : ℕ) (y' : LatticeSite L) (U : LatticeConfig 2 L) :
    lineHol (turnR z d a s U) τ t y' = lineHol U τ t y' := lineHol_update U _ τ t y' fun _ _ hc => hτ hc.2

lemma pf_self (hL : 2 ≤ L) (z : LatticeSite L) (k : Fin 3) (a : Axis3) (s : ℝ) (U : LatticeConfig 2 L) : pf d z k (turnR z d a s U) = pf d z k U * rot a s := by
  simp only [pf, turnR]; rw [forward_update hL U z (otherDir_ne d k), updateLink_same]; group
lemma pb_self (hL : 2 ≤ L) (z : LatticeSite L) (k : Fin 3) (a : Axis3) (s : ℝ) (U : LatticeConfig 2 L) : pb d z k (turnR z d a s U) = pb d z k U * rot a s := by
  simp only [pb, turnR]; rw [backward_update hL U z (otherDir_ne d k), updateLink_same]; group
lemma pf_far {z z' : LatticeSite L} (k : Fin 3) (h1 : z ≠ z') (h2 : latticeShift z (otherDir d k) ≠ z') (a : Axis3) (s : ℝ) (U : LatticeConfig 2 L) :
    pf d z k (turnR z' d a s U) = pf d z k U := by
  have hk := otherDir_ne d k
  simp only [pf, turnR, forwardStaple]
  rw [updateLink_of_ne U _ (fun hc => hk hc.2), updateLink_of_ne U _ (fun hc => hk hc.2), updateLink_of_ne U _ (fun hc => h1 hc.1), updateLink_of_ne U _ (fun hc => h2 hc.1)]
lemma pb_far {z z' : LatticeSite L} (k : Fin 3) (h1 : z ≠ z') (h2 : shiftBack z (otherDir d k) ≠ z') (a : Axis3) (s : ℝ) (U : LatticeConfig 2 L) :
    pb d z k (turnR z' d a s U) = pb d z k U := by
  have hk := otherDir_ne d k
  simp only [pb, turnR, backwardStaple]
  rw [updateLink_of_ne U _ (fun hc => hk hc.2), updateLink_of_ne U _ (fun hc => hk hc.2), updateLink_of_ne U _ (fun hc => h1 hc.1), updateLink_of_ne U _ (fun hc => h2 hc.1)]

/-- The derivatives of the column's current when a link of the column turns. -/
def colCur' (j : Fin 3) (y : LatticeSite L) (τ d : Fin 4) (k : Fin 3) (z : LatticeSite L) (a : Fin 3) (U : LatticeConfig 2 L) : ℝ :=
  cv j (lineHol U τ (colT y τ z) y * (pf d z k U * unit a) * (lineHol U τ (colT y τ z) y)⁻¹) -
    cv j (lineHol U τ (colT y τ z) y * (pb d z k U * unit a) * (lineHol U τ (colT y τ z) y)⁻¹)

lemma colCur_turn (hL : 2 ≤ L) (hτ : τ ≠ d) (hn : n < L) {k : Fin 3} (hk : otherDir d k ≠ τ) (j : Fin 3) {z : LatticeSite L} (hz : InCol y τ d n z) (a : Fin 3)
    (U : LatticeConfig 2 L) : HasDerivAt (fun s => colCur (cv j) y τ d k n (turnR z d (axis a) s U)) (colCur' j y τ d k z a U) 0 := by
  have hkd := otherDir_ne d k
  set T := colT y τ z with hT
  have hTn : T ∈ range n := mem_range.mpr hz.1
  have h : ∀ t ∈ range n, HasDerivAt (fun s => cv j (lineHol (turnR z d (axis a) s U) τ t y * pf d (colSite y τ d t) k (turnR z d (axis a) s U) * (lineHol (turnR z d (axis a) s U) τ t y)⁻¹) -
      cv j (lineHol (turnR z d (axis a) s U) τ t y * pb d (colSite y τ d t) k (turnR z d (axis a) s U) * (lineHol (turnR z d (axis a) s U) τ t y)⁻¹))
      (if t = T then colCur' j y τ d k z a U else 0) 0 := fun t ht => by
    have ht' := mem_range.mp ht
    simp only [line_turn hτ]
    by_cases e : t = T
    · rw [if_pos e]
      have e1 : colSite y τ d t = z := by rw [e]; exact hz.2.symm
      simp only [e1, pf_self hL, pb_self hL]
      have d1 := (deriv_mid j a (lineHol U τ t y * pf d z k U) (lineHol U τ t y)⁻¹).fun_sub (deriv_mid j a (lineHol U τ t y * pb d z k U) (lineHol U τ t y)⁻¹)
      refine (d1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp only [mul_assoc]
      · rw [colCur', ← hT, ← e]; simp only [mul_assoc]
    · rw [if_neg e]
      have hs := inCol_site (y := y) hτ hn.le ht'
      have n1 : colSite y τ d t ≠ z := fun hc => e (by rw [hT, ← hc, colT_site hτ (lt_trans ht' hn)])
      have n2 : latticeShift (colSite y τ d t) (otherDir d k) ≠ z := fun hc => hk ((nb_iff hL hτ hn hs hkd).mp (hc ▸ hz)).1
      have n3 : shiftBack (colSite y τ d t) (otherDir d k) ≠ z := fun hc => by
        have hc' : latticeShift z (otherDir d k) = colSite y τ d t := by rw [← hc, latticeShift_shiftBack]
        exact hk ((nb_iff hL hτ hn hz hkd).mp (hc' ▸ hs)).1
      simp only [pf_far k n1 n2, pb_far k n1 n3]
      exact hasDerivAt_const _ _
  have hs := HasDerivAt.fun_sum h
  rw [Finset.sum_ite_eq' (range n) T, if_pos hTn] at hs
  exact hs

lemma continuous_colCur' (j : Fin 3) (k : Fin 3) (z : LatticeSite L) (a : Fin 3) : Continuous (colCur' (L := L) j y τ d k z a) :=
  ((continuous_cv j).comp (((continuous_lineHol τ _ y).mul ((continuous_pf z k).mul continuous_const)).mul (continuous_lineHol τ _ y).inv)).sub
    ((continuous_cv j).comp (((continuous_lineHol τ _ y).mul ((continuous_pb z k).mul continuous_const)).mul (continuous_lineHol τ _ y).inv))

/-- The current turned about the colour `h`: the column's current in the two other colours. -/
lemma colCur_turned (hτ : τ ≠ d) (hn : n ≤ L) (k : Fin 3) (g2 g3 : LatticeConfig 2 L → ℝ) (U : LatticeConfig 2 L) :
    ∑ z, ∑ a, colP y τ d n ![fun _ => 0, g3, fun U => -g2 U] z a U * colCur' 0 y τ d k z a U = g3 U * colCur c3 y τ d k n U + g2 U * colCur c2 y τ d k n U := by
  set F : ℕ → LatticeSite L → ℝ := fun t z =>
    g3 U * (c3 (lineHol U τ t y * pf d z k U * (lineHol U τ t y)⁻¹) - c3 (lineHol U τ t y * pb d z k U * (lineHol U τ t y)⁻¹)) +
      g2 U * (c2 (lineHol U τ t y * pf d z k U * (lineHol U τ t y)⁻¹) - c2 (lineHol U τ t y * pb d z k U * (lineHol U τ t y)⁻¹)) with hF
  have e : ∀ z, ∑ a, colP y τ d n ![fun _ => 0, g3, fun U => -g2 U] z a U * colCur' 0 y τ d k z a U = if InCol y τ d n z then F (colT y τ z) z else 0 := fun z => by
    by_cases hz : InCol y τ d n z
    · simp only [colP, if_pos hz, colCur', mul_sub, Finset.sum_sub_distrib, frame_right, hF]
      generalize lineHol U τ (colT y τ z) y * pf d z k U * (lineHol U τ (colT y τ z) y)⁻¹ = A
      generalize lineHol U τ (colT y τ z) y * pb d z k U * (lineHol U τ (colT y τ z) y)⁻¹ = B
      colours; ring
    · simp only [colP, if_neg hz, zero_mul, Finset.sum_const_zero]
  refine (Finset.sum_congr rfl fun z _ => e z).trans ((sum_col hτ hn F).trans ?_)
  rw [colCur, colCur, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- An integral is at most that of a nonnegative integrable bound. -/
lemma integral_le_bound {f g : LatticeConfig 2 L → ℝ} (hg : Integrable g (wilsonLaw L β)) (hg0 : ∀ U, 0 ≤ g U) (h : ∀ U, f U ≤ g U) :
    ∫ U, f U ∂(wilsonLaw L β) ≤ ∫ U, g U ∂(wilsonLaw L β) := by
  by_cases hf : Integrable f (wilsonLaw L β)
  · exact integral_mono hf hg h
  · rw [integral_undef hf]; exact integral_nonneg hg0

/-! ### The three colours of the column are alike -/

lemma c0_conj (W Q : SUN 2) : c0 (W * Q * W⁻¹) = c0 Q := by
  have h := sum_sq W
  simp only [c0_mul, c1_mul, c2_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv]
  linear_combination c0 Q * h

lemma colCur_gauge {f f' : SUN 2 → ℝ} (h : ∀ Q, f (turn * Q * turn⁻¹) = f' Q) (k : Fin 3) (U : LatticeConfig 2 L) :
    colCur f y τ d k n (gaugeTransform (fun _ => turn) U) = colCur f' y τ d k n U := by
  unfold colCur
  refine Finset.sum_congr rfl fun t _ => ?_
  have e1 : lineHol (gaugeTransform (fun _ => turn) U) τ t y = turn * lineHol U τ t y * turn⁻¹ := lineHol_gauge _ U τ t y
  have e2 : pf d (colSite y τ d t) k (gaugeTransform (fun _ => turn) U) = turn * pf d (colSite y τ d t) k U * turn⁻¹ := by
    unfold pf forwardStaple gaugeTransform; group
  have e3 : pb d (colSite y τ d t) k (gaugeTransform (fun _ => turn) U) = turn * pb d (colSite y τ d t) k U * turn⁻¹ := by
    unfold pb backwardStaple gaugeTransform; group
  have g : ∀ W Q : SUN 2, turn * W * turn⁻¹ * (turn * Q * turn⁻¹) * (turn * W * turn⁻¹)⁻¹ = turn * (W * Q * W⁻¹) * turn⁻¹ := fun W Q => by group
  rw [e1, e2, e3, g, g, h, h]

lemma col_sq_turn {f f' : SUN 2 → ℝ} (h : ∀ Q, f (turn * Q * turn⁻¹) = f' Q) (k : Fin 3) :
    ∫ U, colCur f' y τ d k n U ^ 2 ∂(wilsonLaw L β) = ∫ U, colCur f y τ d k n U ^ 2 ∂(wilsonLaw L β) := by
  rw [wilsonLaw_mean, wilsonLaw_mean, ← wilsonExpectation_gaugeTransform 2 L β (fun _ => turn) (fun U => colCur f y τ d k n U ^ 2)]
  simp only [colCur_gauge h]

lemma col_var_turn (S : Set (Link L)) {f f' : SUN 2 → ℝ} (hf : Continuous f) (hf' : Continuous f') (h : ∀ Q, f (turn * Q * turn⁻¹) = f' Q) (k : Fin 3) :
    ∫ U, (Var[colCur f' y τ d k n; wilsonLaw L β | off S]) U ∂(wilsonLaw L β) ≤ ∫ U, (Var[colCur f y τ d k n; wilsonLaw L β | off S]) U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  set T : LatticeConfig 2 L → LatticeConfig 2 L := gaugeTransform fun _ => turn with hT
  have hTp : MeasurePreserving T (wilsonLaw L β) (wilsonLaw L β) :=
    tilted_preserving (measurePreserving_gaugeTransform 2 L _) (wilsonAction_continuous 2 L β).neg.measurable fun U => by simp only [wilsonAction_gaugeTransform]
  have cf : Continuous (colCur (L := L) f y τ d k n) := continuous_colCur hf k
  have cf' : Continuous (colCur (L := L) f' y τ d k n) := continuous_colCur hf' k
  have e : ∀ U, colCur f' y τ d k n U = colCur f y τ d k n (T U) := fun U => (colCur_gauge h k U).symm
  set g := (wilsonLaw L β)[colCur f y τ d k n | off S] with hg
  have mg : MemLp g 2 (wilsonLaw L β) := (memLp_cfg cf).condExp one_le_two
  have sg : StronglyMeasurable[off S] (g ∘ T) := stronglyMeasurable_condExp.comp_measurable (off_turn S)
  refine (condVar_le_of_fit (off_le S) (memLp_cfg cf') (mg.comp_measurePreserving hTp) sg).trans ?_
  rw [integral_condVar_eq (off_le S)]
  have h1 : ∫ U, (colCur f' y τ d k n U - (g ∘ T) U) ^ 2 ∂(wilsonLaw L β) = ∫ U, (fun V => (colCur f y τ d k n V - g V) ^ 2) (T U) ∂(wilsonLaw L β) := by
    congr 1; ext U; simp only [Function.comp, e]
  rw [h1, wilsonLaw_mean, wilsonExpectation_gaugeTransform 2 L β (fun _ => turn) (fun V => (colCur f y τ d k n V - g V) ^ 2), ← wilsonLaw_mean]

/-- **Averaging a column of `n` links removes at least the fraction `1/((2n+1)β + 1)`** of the variance of its current in one colour: half of the `4n + 2` plaquettes that the common turn
costs. -/
theorem column_fraction (hL : 2 ≤ L) (hτ : τ ≠ d) (hn0 : 1 ≤ n) (hn : n < L) (hβ : 0 < β) {k : Fin 3} (hk : otherDir d k ≠ τ) :
    ∫ U, colCur c1 y τ d k n U ^ 2 ∂(wilsonLaw L β) ≤
      ((2 * n + 1) * β + 1) * ∫ U, (Var[colCur c1 y τ d k n; wilsonLaw L β | off (colLinks y τ d n)]) U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  set μ := wilsonLaw L β with hμ
  set m := off (colLinks y τ d n) with hm
  have hmle : m ≤ MeasurableSpace.pi := off_le _
  have x1 : Continuous (colCur (L := L) c1 y τ d k n) := continuous_colCur continuous_c1 k
  have x2 : Continuous (colCur (L := L) c2 y τ d k n) := continuous_colCur continuous_c2 k
  have x3 : Continuous (colCur (L := L) c3 y τ d k n) := continuous_colCur continuous_c3 k
  set g2 := μ[colCur c2 y τ d k n | m] with hg2
  set g3 := μ[colCur c3 y τ d k n | m] with hg3
  have s2 : StronglyMeasurable[m] g2 := stronglyMeasurable_condExp
  have s3 : StronglyMeasurable[m] g3 := stronglyMeasurable_condExp
  obtain ⟨C2, p2, b2⟩ := cond_bdd (β := β) (m := m) x2
  obtain ⟨C3, p3, b3⟩ := cond_bdd (β := β) (m := m) x3
  set h : Fin 3 → LatticeConfig 2 L → ℝ := ![fun _ => 0, g3, fun U => -g2 U] with hh
  have sh : ∀ j, StronglyMeasurable[m] (h j) := fun j => by fin_cases j; exacts [stronglyMeasurable_const, s3, s2.neg]
  have bh : ∀ᵐ U ∂μ, ∀ j, |h j U| ≤ C2 + C3 := by
    filter_upwards [b2, b3] with U u2 u3 j
    fin_cases j
    · simpa [hh] using add_nonneg p2 p3
    · show |g3 U| ≤ C2 + C3; linarith
    · show |-g2 U| ≤ C2 + C3; rw [abs_neg]; linarith
  have key := many_links (β := β) (d := d) (m := m) hL hβ hmle (p := colP y τ d n h) (C := 2 * (C2 + C3)) (fun z i => colP_seen hτ sh z i)
    (fun z i => by filter_upwards [bh] with U hU; exact colP_bdd (add_nonneg p2 p3) hU z i) (A := InCol y τ d n) (fun z hz => off_blind ⟨rfl, hz⟩)
    (fun z hz i U => by simp only [colP, if_neg hz]) (X := colCur (cv 0) y τ d k n) (X' := colCur' 0 y τ d k) x1 (fun z a => continuous_colCur' 0 k z a)
    (fun z hz a U => colCur_turn hL hτ hn hk 0 hz a U)
  have i2 : Integrable (fun U => g2 U ^ 2) μ := ((memLp_cfg x2).condExp one_le_two).integrable_sq
  have i3 : Integrable (fun U => g3 U ^ 2) μ := ((memLp_cfg x3).condExp one_le_two).integrable_sq
  set q := ∫ U, g3 U ^ 2 ∂μ + ∫ U, g2 U ^ 2 ∂μ with hq
  have q0 : 0 ≤ q := add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have l1 : ∫ U, ∑ z, ∑ a, colP y τ d n h z a U * colCur' 0 y τ d k z a U ∂μ = q := by
    simp only [hh, colCur_turned hτ hn.le]
    have j3 : Integrable (fun U => g3 U * colCur c3 y τ d k n U) μ := (ic x3).bdd_mul (s3.mono hmle).aestronglyMeasurable b3
    have j2 : Integrable (fun U => g2 U * colCur c2 y τ d k n U) μ := (ic x2).bdd_mul (s2.mono hmle).aestronglyMeasurable b2
    rw [integral_add j3 j2, pull hmle s3 b3 x3, pull hmle s2 b2 x2, hq]
    congr 1 <;> (congr 1; ext U; rw [sq])
  have l2 : ∫ U, ∑ z, ∑ k, edgeCost (pf d z k U) (join d z k U) (fun i => colP y τ d n h z i U) (fun i => colP y τ d n h (latticeShift z (otherDir d k)) i U) ∂μ ≤
      (4 * n + 2) * q := by
    have e : ∀ U, ∑ j, h j U ^ 2 = g3 U ^ 2 + g2 U ^ 2 := fun U => by simp [hh, Fin.sum_univ_three]
    have ib : Integrable (fun U => (4 * (n : ℝ) + 2) * (g3 U ^ 2 + g2 U ^ 2)) μ := (i3.add i2).const_mul _
    refine (integral_le_bound ib (fun U => by positivity) fun U => ?_).trans (le_of_eq ?_)
    · rw [← e]; exact col_cost hL hτ hn0 hn h U
    · rw [integral_const_mul, integral_add i3 i2]
  set V := ∫ U, (Var[colCur c1 y τ d k n; μ | m]) U ∂μ with hV
  have V0 : 0 ≤ V := condVar_integral_nonneg _
  have k1 : q ^ 2 ≤ β * ((4 * n + 2) * q) * V := by
    rw [l1] at key
    exact key.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l2 hβ.le) V0)
  have k2 : q ≤ β * (4 * n + 2) * V := by
    rcases q0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right (by linarith : q * q ≤ β * (4 * n + 2) * V * q) h0
  have r2 := seen_sq (β := β) (m := m) hmle x2
  have r3 := seen_sq (β := β) (m := m) hmle x3
  have b12 : ∫ U, colCur c2 y τ d k n U ^ 2 ∂μ = ∫ U, colCur c1 y τ d k n U ^ 2 ∂μ := col_sq_turn turn_c1 k
  have b23 : ∫ U, colCur c3 y τ d k n U ^ 2 ∂μ = ∫ U, colCur c2 y τ d k n U ^ 2 ∂μ := col_sq_turn turn_c2 k
  have v12 : ∫ U, (Var[colCur c2 y τ d k n; μ | m]) U ∂μ ≤ V := col_var_turn _ continuous_c1 continuous_c2 turn_c1 k
  have v23 : ∫ U, (Var[colCur c3 y τ d k n; μ | m]) U ∂μ ≤ ∫ U, (Var[colCur c2 y τ d k n; μ | m]) U ∂μ := col_var_turn _ continuous_c2 continuous_c3 turn_c2 k
  have hq' : q = ∫ U, colCur c3 y τ d k n U ^ 2 ∂μ - ∫ U, (Var[colCur c3 y τ d k n; μ | m]) U ∂μ +
      (∫ U, colCur c2 y τ d k n U ^ 2 ∂μ - ∫ U, (Var[colCur c2 y τ d k n; μ | m]) U ∂μ) := by rw [hq, r3, r2]
  linarith

/-! ### The current of the column is not small -/

/-- Turning the links behind the column, which end where its links end, changes only the plaquettes behind it. -/
lemma colCur_turn_behind (hL : 2 ≤ L) (hτ : τ ≠ d) (hn : n < L) {k : Fin 3} (hk : otherDir d k ≠ τ) {z : LatticeSite L} (hz : InCol y τ (otherDir d k) n z) (a : Fin 3)
    (U : LatticeConfig 2 L) : HasDerivAt (fun s => colCur c1 y τ d k n (turnR z (otherDir d k) (axis a) s U))
      (cv 0 (lineHol U τ (colT y τ z) y * (unit a * pb d (colSite y τ d (colT y τ z)) k U) * (lineHol U τ (colT y τ z) y)⁻¹)) 0 := by
  have hkd := otherDir_ne d k
  set σ := otherDir d k with hσ
  set T := colT y τ z with hT
  have hTn : T ∈ range n := mem_range.mpr hz.1
  have one0 := one_ne_zero_zmod hL
  have zσ : z σ = y σ - 1 := by have := congrFun hz.2 σ; simpa [colSite, shiftBack, along, Function.update_apply, hk] using this
  have zd : z d = y d := by have := congrFun hz.2 d; simpa [colSite, shiftBack, along, Function.update_apply, hτ.symm, Pi.single_eq_of_ne hkd.symm] using this
  have h : ∀ t ∈ range n, HasDerivAt (fun s => c1 (lineHol (turnR z σ (axis a) s U) τ t y * pf d (colSite y τ d t) k (turnR z σ (axis a) s U) * (lineHol (turnR z σ (axis a) s U) τ t y)⁻¹) -
      c1 (lineHol (turnR z σ (axis a) s U) τ t y * pb d (colSite y τ d t) k (turnR z σ (axis a) s U) * (lineHol (turnR z σ (axis a) s U) τ t y)⁻¹))
      (if t = T then cv 0 (lineHol U τ T y * (unit a * pb d (colSite y τ d T) k U) * (lineHol U τ T y)⁻¹) else 0) 0 := fun t ht => by
    have ht' := mem_range.mp ht
    simp only [line_turn hk.symm]
    have sσ : colSite y τ d t σ = y σ := by simp [colSite, shiftBack, along, hk, Pi.single_eq_of_ne hkd]
    have sd : colSite y τ d t d = y d - 1 := by simp [colSite, shiftBack, along, hτ.symm]
    have f1 : latticeShift (colSite y τ d t) d ≠ z := fun hc => by
      have h1 := congrFun hc σ
      rw [latticeShift, Pi.add_apply, Pi.single_eq_of_ne hkd, add_zero, sσ, zσ] at h1
      exact one0 (by linear_combination h1)
    have f2 : colSite y τ d t ≠ z := fun hc => by
      have h1 := congrFun hc σ; rw [sσ, zσ] at h1; exact one0 (by linear_combination h1)
    have f3 : shiftBack (colSite y τ d t) σ ≠ z := fun hc => by
      have h1 := congrFun hc d
      rw [shiftBack, Pi.sub_apply, Pi.single_eq_of_ne hkd.symm, sub_zero, sd, zd] at h1
      exact one0 (by linear_combination -h1)
    have f4 : latticeShift (shiftBack (colSite y τ d t) σ) d = colSite y τ σ t := by
      unfold colSite latticeShift shiftBack; abel
    have hf : ∀ s, pf d (colSite y τ d t) k (turnR z σ (axis a) s U) = pf d (colSite y τ d t) k U := fun s => by
      simp only [pf, turnR, forwardStaple, ← hσ]
      rw [updateLink_of_ne U _ (fun hc => f1 hc.1), updateLink_of_ne U _ (fun hc => hkd hc.2.symm), updateLink_of_ne U _ (fun hc => f2 hc.1),
        updateLink_of_ne U _ (fun hc => hkd hc.2.symm)]
    simp only [hf]
    by_cases e : t = T
    · rw [if_pos e]
      have e1 : colSite y τ σ t = z := by rw [e]; exact hz.2.symm
      have hb : ∀ s, pb d (colSite y τ d t) k (turnR z σ (axis a) s U) = (rot (axis a) s)⁻¹ * pb d (colSite y τ d t) k U := fun s => by
        simp only [pb, turnR, backwardStaple, ← hσ]
        rw [f4, e1, updateLink_same, updateLink_of_ne U _ (fun hc => hkd hc.2.symm), updateLink_of_ne U _ (fun hc => f3 hc.1), updateLink_of_ne U _ (fun hc => hkd hc.2.symm)]
        group
      simp only [hb]
      have d1 := (deriv_mid_inv 0 a (lineHol U τ t y) (pb d (colSite y τ d t) k U * (lineHol U τ t y)⁻¹)).const_sub (c1 (lineHol U τ t y * pf d (colSite y τ d t) k U * (lineHol U τ t y)⁻¹))
      refine (d1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · show _ - c1 _ = _ - c1 _
        simp only [mul_assoc]
      · rw [neg_neg, ← e]; simp only [mul_assoc]
    · rw [if_neg e]
      have f5 : colSite y τ σ t ≠ z := fun hc => e (by rw [hT, ← hc, colT_site hk.symm (lt_trans ht' hn)])
      have hb : ∀ s, pb d (colSite y τ d t) k (turnR z σ (axis a) s U) = pb d (colSite y τ d t) k U := fun s => by
        simp only [pb, turnR, backwardStaple, ← hσ]
        rw [f4, updateLink_of_ne U _ (fun hc => f5 hc.1), updateLink_of_ne U _ (fun hc => hkd hc.2.symm), updateLink_of_ne U _ (fun hc => f3 hc.1),
          updateLink_of_ne U _ (fun hc => hkd hc.2.symm)]
      simp only [hb]
      exact hasDerivAt_const _ _
  have hs := HasDerivAt.fun_sum h
  rw [Finset.sum_ite_eq' (range n) T, if_pos hTn] at hs
  exact hs

lemma mean_pb (z : LatticeSite L) (k : Fin 3) : ∫ U, c0 (pb d z k U) ∂(wilsonLaw L β) = meanFull L β 0 0 1 := by
  rw [← meanFull_eq β (shiftBack z (otherDir d k)) (otherDir_ne d k).symm, meanFull]
  congr 1; ext U
  have e : pb d z k U = (join d (shiftBack z (otherDir d k)) k U)⁻¹ * (pf d (shiftBack z (otherDir d k)) k U)⁻¹ * (join d (shiftBack z (otherDir d k)) k U)⁻¹⁻¹ := by
    conv_lhs => rw [← latticeShift_shiftBack z (otherDir d k)]
    rw [pb_shift, inv_inv]
  rw [e, c0_conj, c0_inv, pf, half_comm]
  congr 1
  unfold plaquetteHolonomy forwardStaple; group

/-- `(n m)² ≤ β (4n + 2) E[X²]`: turning the links behind the column moves its current by the mean plaquette at every one of its `n` links together. -/
theorem column_sq_ge (hL : 2 ≤ L) (hτ : τ ≠ d) (hn0 : 1 ≤ n) (hn : n < L) (hβ : 0 < β) {k : Fin 3} (hk : otherDir d k ≠ τ) :
    (n * meanFull L β 0 0 1) ^ 2 ≤ β * (4 * n + 2) * ∫ U, colCur c1 y τ d k n U ^ 2 ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  set σ := otherDir d k with hσ
  set m := off (colLinks y τ σ n) with hm
  have hmle : m ≤ MeasurableSpace.pi := off_le _
  have x1 : Continuous (colCur (L := L) c1 y τ d k n) := continuous_colCur continuous_c1 k
  set h : Fin 3 → LatticeConfig 2 L → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0] with hh
  have sh : ∀ j, StronglyMeasurable[m] (h j) := fun j => by fin_cases j <;> exact stronglyMeasurable_const
  have bh : ∀ U, ∀ j, |h j U| ≤ 1 := fun U j => by fin_cases j <;> simp [hh]
  set X' : LatticeSite L → Fin 3 → LatticeConfig 2 L → ℝ := fun z a U =>
    cv 0 (lineHol U τ (colT y τ z) y * (unit a * pb d (colSite y τ d (colT y τ z)) k U) * (lineHol U τ (colT y τ z) y)⁻¹) with hX'
  have key := many_links (β := β) (d := σ) (m := m) hL hβ hmle (p := colP y τ σ n h) (C := 2 * 1) (fun z i => colP_seen hk.symm sh z i)
    (fun z i => Eventually.of_forall fun U => colP_bdd zero_le_one (bh U) z i) (A := InCol y τ σ n) (fun z hz => off_blind ⟨rfl, hz⟩)
    (fun z hz i U => by simp only [colP, if_neg hz]) (X := colCur c1 y τ d k n) (X' := X') x1
    (fun z a => (continuous_cv 0).comp (((continuous_lineHol τ _ y).mul (continuous_const.mul (continuous_pb _ k))).mul (continuous_lineHol τ _ y).inv))
    (fun z hz a U => colCur_turn_behind hL hτ hn hk hz a U)
  have l1 : ∫ U, ∑ z, ∑ a, colP y τ σ n h z a U * X' z a U ∂(wilsonLaw L β) = n * meanFull L β 0 0 1 := by
    have e : ∀ U, ∑ z, ∑ a, colP y τ σ n h z a U * X' z a U = ∑ t ∈ range n, c0 (pb d (colSite y τ d t) k U) := fun U => by
      have e1 : ∀ z, ∑ a, colP y τ σ n h z a U * X' z a U = if InCol y τ σ n z then (fun t (_ : LatticeSite L) => c0 (pb d (colSite y τ d t) k U)) (colT y τ z) z else 0 := fun z => by
        by_cases hz : InCol y τ σ n z
        · simp only [colP, if_pos hz, hX', frame_left]
          rw [← c0_conj (lineHol U τ (colT y τ z) y) (pb d (colSite y τ d (colT y τ z)) k U)]
          generalize lineHol U τ (colT y τ z) y * pb d (colSite y τ d (colT y τ z)) k U * (lineHol U τ (colT y τ z) y)⁻¹ = A
          simp only [hh]; colours; ring
        · simp only [colP, if_neg hz, zero_mul, Finset.sum_const_zero]
      exact (Finset.sum_congr rfl fun z _ => e1 z).trans (sum_col hk.symm hn.le fun t _ => c0 (pb d (colSite y τ d t) k U))
    simp only [e]
    have ip : ∀ t ∈ range n, Integrable (fun U => c0 (pb d (colSite y τ d t) k U)) (wilsonLaw L β) := fun t _ => ic (continuous_c0.comp (continuous_pb _ k))
    rw [integral_finsetSum _ ip]
    simp only [mean_pb, sum_const, card_range, nsmul_eq_mul]
  have l2 : ∫ U, ∑ z, ∑ k', edgeCost (pf σ z k' U) (join σ z k' U) (fun i => colP y τ σ n h z i U) (fun i => colP y τ σ n h (latticeShift z (otherDir σ k')) i U) ∂(wilsonLaw L β) ≤
      4 * n + 2 := by
    refine (integral_le_bound (integrable_const (4 * (n : ℝ) + 2)) (fun _ => by positivity) fun U => ?_).trans (le_of_eq (by simp))
    refine (col_cost hL hk.symm hn0 hn h U).trans (le_of_eq ?_)
    simp [hh, Fin.sum_univ_three]
  have l3 : ∫ U, (Var[colCur c1 y τ d k n; wilsonLaw L β | m]) U ∂(wilsonLaw L β) ≤ ∫ U, colCur c1 y τ d k n U ^ 2 ∂(wilsonLaw L β) := by
    refine (condVar_le_of_fit hmle (memLp_cfg x1) (g := fun _ => 0) (memLp_const 0) stronglyMeasurable_const).trans (le_of_eq ?_)
    simp
  rw [l1] at key
  have V0 : 0 ≤ ∫ U, (Var[colCur c1 y τ d k n; wilsonLaw L β | m]) U ∂(wilsonLaw L β) := condVar_integral_nonneg _
  calc _ ≤ _ := key
    _ ≤ β * (4 * n + 2) * ∫ U, (Var[colCur c1 y τ d k n; wilsonLaw L β | m]) U ∂(wilsonLaw L β) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l2 hβ.le) V0
    _ ≤ _ := mul_le_mul_of_nonneg_left l3 (by positivity)

/-- **The drop of a column**: the part of the variance of `β` times its current that averaging its `n` links removes. -/
def columnDrop (β : ℝ) (y : LatticeSite L) (τ d : Fin 4) (k : Fin 3) (n : ℕ) : ℝ :=
  β ^ 2 * ∫ U, (Var[colCur c1 y τ d k n; wilsonLaw L β | off (colLinks y τ d n)]) U ∂(wilsonLaw L β)

/-- **The floor for a column of any length, at every coupling and size**: `m² n² / ((4n + 2)(2n + 1 + 1/β))`, `m` the mean plaquette. It grows with the length, from `m²/(18 + 6/β)` for one
link towards `m²/8`. -/
theorem columnDrop_ge (hL : 2 ≤ L) (hτ : τ ≠ d) (hn0 : 1 ≤ n) (hn : n < L) (hβ : 0 < β) {k : Fin 3} (hk : otherDir d k ≠ τ) :
    (n * meanFull L β 0 0 1) ^ 2 / ((4 * n + 2) * (2 * n + 1 + 1 / β)) ≤ columnDrop β y τ d k n := by
  have h1 := column_sq_ge (y := y) hL hτ hn0 hn hβ hk
  have h2 := column_fraction (y := y) hL hτ hn0 hn hβ hk
  rw [div_le_iff₀ (by positivity), columnDrop]
  set V := ∫ U, (Var[colCur c1 y τ d k n; wilsonLaw L β | off (colLinks y τ d n)]) U ∂(wilsonLaw L β)
  calc _ ≤ _ := h1
    _ ≤ β * (4 * n + 2) * (((2 * n + 1) * β + 1) * V) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp

/-- At `β ≥ 256`, for every length and every size of lattice: at least `1/73`. -/
theorem columnDrop_uniform (hL : 2 ≤ L) (hτ : τ ≠ d) (hn0 : 1 ≤ n) (hn : n < L) (hβ : 256 ≤ β) {k : Fin 3} (hk : otherDir d k ≠ τ) : 1 / 73 ≤ columnDrop β y τ d k n := by
  have hβ0 : 0 < β := by linarith
  refine le_trans ?_ (columnDrop_ge hL hτ hn0 hn hβ0 hk)
  have hm := half_le_meanPlaquette (L := L) hβ 0 (show (0 : Fin 4) ≠ 1 by decide)
  have hq : 1 / β ≤ 1 / 256 := one_div_le_one_div_of_le (by norm_num) hβ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  have k1 : (n : ℝ) ^ 2 / 4 ≤ (n * meanFull L β 0 0 1) ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg (n : ℝ), mul_nonneg (sq_nonneg (n : ℝ)) (show (0 : ℝ) ≤ meanFull L β 0 0 1 ^ 2 - 1 / 4 by nlinarith)]
  have k2 : (4 * (n : ℝ) + 2) * (2 * n + 1 + 1 / β) ≤ (4 * n + 2) * (2 * n + 1 + 1 / 256) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

end Lattice

end RH.SharedLink

end
