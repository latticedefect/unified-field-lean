import Vendor.Whole.Dec27.WallDrop.Corner

/-!
# The wall twist's own drop, at every doubling

Tom, 2026-12-27: "Start the wall twist. Prove its drop at the fourth doubling; the full 4β count stays open".

The wall twist of `RH.SharedLink.WallTwist` turns the links of direction `d` on the slice `y τ = 0` all alike, each in the colour frame of its own end. Its current is `β · flux a τ d κ 0`, derived from Wilson's action, **one current for all doublings**.

* `mean_flip`, `cond_flip`: turning the frame at one site changes the sign of what is read there and of nothing else, so different corners do not interact, and a corner that is not on the coarse lattice is not seen.
* **`wall_drop`**: at the doubling `2ᵏ → 2ᵏ⁺¹` the drop is at least `(L/2ᵏ⁺¹)³ · M²/(36 (1 − M²))`, `M` the mean of `½tr` over the big plaquette of side `2ᵏ`: a fixed amount for each block of the wall, for every coupling and every `L`. The trial function is the sum over the corners that
  the doubling loses of their six big plaquettes (`Corner.corner_flux`).

**Triviality check.** Light has this drop too: the proof uses only the integration by parts at one link and the symmetries. It is what the thin lines of the coarse lattice miss. The part that light has not is in `SlipDrop.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.WallDrop

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit RH.SharedLink Filter Topology Finset
open YMCentre.StrongCoupling (updateLink otherDir otherDir_ne exists_otherDir shiftBack)
open YMIRBasin.ConcreteLink (Link)
open RH.WeakCoupling (lineHol continuous_lineHol along along_shift)

section Lattice

variable {L : ℕ} [NeZero L] {β : ℝ} {d σ ρ τ : Fin 4} {n : ℕ}

/-! ### Turning the frame at one site -/

/-- The turn `g` at the site `z` only. -/
def spot (g : SUN 2) (z : LatticeSite L) : LatticeSite L → SUN 2 := fun y => if y = z then g else 1

/-- A half turn that changes the sign of the colour `a`. -/
def fl (a : Fin 3) : SUN 2 := unit (if a = 0 then 1 else 0)

lemma fl_cv (a : Fin 3) (Q : SUN 2) : cv a (fl a * Q * (fl a)⁻¹) = -cv a Q := by
  fin_cases a
  · show cv 0 (unit 1 * Q * (unit 1)⁻¹) = -cv 0 Q
    colours; ring
  · show cv 1 (unit 0 * Q * (unit 0)⁻¹) = -cv 1 Q
    colours; ring
  · show cv 2 (unit 0 * Q * (unit 0)⁻¹) = -cv 2 Q
    colours; ring

lemma along_comm (x : LatticeSite L) (μ ν : Fin 4) (s t : ℕ) : along (along x μ s) ν t = along (along x ν t) μ s := by
  funext i
  by_cases h1 : i = μ <;> by_cases h2 : i = ν
  · subst h1; subst h2; simp only [along_self]; ring
  · subst h1; rw [along_ne _ h2, along_self, along_self, along_ne _ h2]
  · subst h2; rw [along_self, along_ne _ h1, along_ne _ h1, along_self]
  · rw [along_ne _ h2, along_ne _ h1, along_ne _ h1, along_ne _ h2]

lemma bigF_gauge (g : LatticeSite L → SUN 2) (x : LatticeSite L) (U : LatticeConfig 2 L) : bigF x ρ σ n (gaugeTransform g U) = g (along x ρ n) * bigF x ρ σ n U * (g (along x ρ n))⁻¹ := by
  simp only [bigF, lineHol_gauge, along_comm x ρ σ n n]; group

lemma bigB_gauge (hn : n ≤ L) (g : LatticeSite L → SUN 2) (x : LatticeSite L) (U : LatticeConfig 2 L) : bigB x ρ σ n (gaugeTransform g U) = g (along x ρ n) * bigB x ρ σ n U * (g (along x ρ n))⁻¹ := by
  simp only [bigB, lineHol_gauge, along_comm (back x σ n) ρ σ n n, back_along hn]; group

lemma side_gauge (hn : n ≤ L) (g : LatticeSite L → SUN 2) (b : Bool) (y : LatticeSite L) (U : LatticeConfig 2 L) : side b y d σ n (gaugeTransform g U) = g y * side b y d σ n U * (g y)⁻¹ := by
  cases b
  · show bigB _ d σ n _ = _; rw [bigB_gauge hn, back_along hn]; rfl
  · show bigF _ d σ n _ = _; rw [bigF_gauge, back_along hn]; rfl

lemma side_spot_self (hn : n ≤ L) (a : Fin 3) (b : Bool) (y : LatticeSite L) (U : LatticeConfig 2 L) : cv a (side b y d σ n (gaugeTransform (spot (fl a) y) U)) = -cv a (side b y d σ n U) := by
  rw [side_gauge hn, show spot (fl a) y y = fl a from if_pos rfl, fl_cv]

lemma side_spot_ne (hn : n ≤ L) (g : SUN 2) (b : Bool) {y z : LatticeSite L} (h : y ≠ z) (U : LatticeConfig 2 L) : side b y d σ n (gaugeTransform (spot g z) U) = side b y d σ n U := by
  rw [side_gauge hn, show spot g z y = 1 from if_neg h]; group

lemma six_spot_self (hn : n ≤ L) (a : Fin 3) (y : LatticeSite L) (U : LatticeConfig 2 L) : six y d (cv a) n (gaugeTransform (spot (fl a) y) U) = -six y d (cv a) n U := by
  rw [six, six, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [side_spot_self hn, side_spot_self hn]; split_ifs <;> ring

lemma six_spot_ne (hn : n ≤ L) (g : SUN 2) (c : SUN 2 → ℝ) {y z : LatticeSite L} (h : y ≠ z) (U : LatticeConfig 2 L) : six y d c n (gaugeTransform (spot g z) U) = six y d c n U := by
  simp only [six, side_spot_ne hn g _ h]

/-- What does not notice the frame at a site has no correlation with what changes its sign. -/
lemma mean_flip (g : LatticeSite L → SUN 2) {F G : LatticeConfig 2 L → ℝ} (hF : ∀ U, F (gaugeTransform g U) = F U) (hG : ∀ U, G (gaugeTransform g U) = -G U) :
    ∫ U, F U * G U ∂(wilsonLaw L β) = 0 := by
  have h := wilsonExpectation_gaugeTransform 2 L β g (fun U => F U * G U)
  simp only [hF, hG, mul_neg] at h
  rw [← wilsonLaw_mean, ← wilsonLaw_mean, integral_neg] at h
  linarith

/-- The coarse lattice does not notice the frame at a site that is not coarse. -/
lemma grid_spot {r : ℕ} (hr : r ∣ L) {z : LatticeSite L} (hz : ¬ Coarse r z) (g : SUN 2) {s : Set (LatticeConfig 2 L)} (hs : MeasurableSet[grid L r] s) (U : LatticeConfig 2 L) :
    gaugeTransform (spot g z) U ∈ s ↔ U ∈ s := by
  obtain ⟨T, -, rfl⟩ := hs
  have e : (fun l : {x : LatticeSite L // Coarse r x} × Fin 4 => lineHol (gaugeTransform (spot g z) U) l.2 r l.1.1) = fun l => lineHol U l.2 r l.1.1 := by
    funext l
    have a1 : l.1.1 ≠ z := fun h => hz (h ▸ l.1.2)
    have a2 : along l.1.1 l.2 r ≠ z := fun h => hz (h ▸ coarse_along hr l.1.2 l.2)
    rw [lineHol_gauge, show spot g z l.1.1 = 1 from if_neg a1, show spot g z (along l.1.1 l.2 r) = 1 from if_neg a2, one_mul, inv_one, mul_one]
  simp only [Set.mem_preimage]
  rw [e]

/-- **What changes its sign with the frame at a site that is not coarse is not seen.** -/
theorem cond_flip {r : ℕ} (hr : r ∣ L) {z : LatticeSite L} (hz : ¬ Coarse r z) (g : SUN 2) {G : LatticeConfig 2 L → ℝ} (hG : ∀ U, G (gaugeTransform (spot g z) U) = -G U)
    {s : Set (LatticeConfig 2 L)} (hs : MeasurableSet[grid L r] s) : ∫ U, s.indicator (fun _ => (1 : ℝ)) U * G U ∂(wilsonLaw L β) = 0 :=
  mean_flip (spot g z) (fun U => by
    by_cases hU : U ∈ s
    · simp [hU, (grid_spot hr hz g hs U).mpr hU]
    · simp [hU, mt (grid_spot hr hz g hs U).mp hU]) hG

/-! ### The corners that a doubling loses -/

/-- The corners of the wall that are on the lattice of spacing `r` and not on that of spacing `2r`. -/
def lost (L : ℕ) [NeZero L] (τ : Fin 4) (r : ℕ) : Finset (LatticeSite L) := univ.filter fun y => y τ = 0 ∧ Coarse r y ∧ ¬ Coarse (2 * r) y

/-- At least one for each block of side `2r` of the wall. -/
theorem lost_card {r : ℕ} (hr : 2 * r ∣ L) (hτ : d ≠ τ) : (L / (2 * r)) ^ 3 ≤ (lost L τ r).card := by
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hR0 : 0 < 2 * r := Nat.pos_of_dvd_of_pos hr hL0
  obtain ⟨j₀, hj₀⟩ := exists_otherDir hτ
  set m := L / (2 * r) with hm
  have hmL : 2 * r * m = L := Nat.mul_div_cancel' hr
  let v : (Fin 3 → Fin m) → Fin 3 → ℕ := fun g j => 2 * r * (g j : ℕ) + if j = j₀ then r else 0
  have hv : ∀ g j, v g j < L := fun g j => by
    have h1 : (g j : ℕ) + 1 ≤ m := (g j).isLt
    have h2 := Nat.mul_le_mul_left (2 * r) h1
    rw [hmL, mul_add] at h2
    show 2 * r * (g j : ℕ) + (if j = j₀ then r else 0) < L
    split_ifs <;> omega
  let f : (Fin 3 → Fin m) → LatticeSite L := fun g => Fin.insertNth (α := fun _ => ZMod L) τ (0 : ZMod L) fun j => ((v g j : ℕ) : ZMod L)
  have f0 : ∀ g, f g τ = 0 := fun g => Fin.insertNth_apply_same (α := fun _ => ZMod L) τ _ _
  have f1 : ∀ g j, f g (otherDir τ j) = ((v g j : ℕ) : ZMod L) := fun g j => Fin.insertNth_apply_succAbove (α := fun _ => ZMod L) τ _ _ j
  have fv : ∀ g j, (f g (otherDir τ j)).val = v g j := fun g j => by rw [f1, ZMod.val_natCast, Nat.mod_eq_of_lt (hv g j)]
  have h := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin 3 → Fin m))) (t := lost L τ r) f (fun g _ => ?_) fun g _ g' _ hgg => ?_
  · simpa using h
  · refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨mem_univ _, f0 g, fun i => ?_, fun hc => ?_⟩)
    · by_cases hi : i = τ
      · subst hi; rw [f0]; simp
      · obtain ⟨j, rfl⟩ := exists_otherDir hi
        rw [fv]
        show r ∣ 2 * r * (g j : ℕ) + if j = j₀ then r else 0
        refine dvd_add ⟨2 * (g j : ℕ), by ring⟩ ?_
        split_ifs <;> simp
    · have h1 := hc (otherDir τ j₀)
      rw [fv] at h1
      have h2 : 2 * r ∣ 2 * r * (g j₀ : ℕ) + r := by simpa [v] using h1
      have h3 := (Nat.dvd_add_right ⟨(g j₀ : ℕ), rfl⟩).mp h2
      have := Nat.le_of_dvd (by omega) h3
      omega
  · funext j
    have h1 : v g j = v g' j := by rw [← fv, ← fv, hgg]
    have h2 : 2 * r * (g j : ℕ) = 2 * r * (g' j : ℕ) := by simpa [v] using h1
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hR0 h2)

/-! ### The wall -/

/-- The current of the wall twist, corner by corner. -/
lemma flux_wall (hL : 1 ≤ L) (a κ : Fin 3) (U : LatticeConfig 2 L) : flux a τ d κ 0 U = ∑ y : LatticeSite L, if y τ = 0 then cv a (side true y d (otherDir d κ) 1 U) else 0 := by
  refine Finset.sum_congr rfl fun y _ => ?_
  have h0 : along y τ 0 = y := by funext i; by_cases h : i = τ; exacts [by subst h; simp [along], by simp [along, h]]
  have h1 : colSite y τ d 0 = back y d 1 := by rw [colSite, h0, back_one hL]
  rw [h1, pf_side]
  simp [carry, lineHol]

/-- **The wall twist's drop at the doubling from `2ᵏ` to `2ᵏ⁺¹`**: `(L/2ᵏ⁺¹)³ M² ≤ 36 (1 − M²) · drop`, `M` the mean of `½tr` over the big plaquette of side `2ᵏ`. The current is the same for every `k`. -/
theorem wall_drop {k : ℕ} (hL : 2 ^ (k + 1) ∣ L) (hτ : d ≠ τ) (a κ : Fin 3) :
    ((L / 2 ^ (k + 1) : ℕ) : ℝ) ^ 3 * bigMean L β (2 ^ k) ^ 2 ≤ 36 * (1 - bigMean L β (2 ^ k) ^ 2) * drop (wilsonLaw L β) (fun j => grid L (2 ^ j)) (fun U => β * flux a τ d κ 0 U) k := by
  have := wilsonLaw_prob (L := L) β
  set μ := wilsonLaw L β with hμ
  have hk : 2 ^ k ∣ L := (pow_dvd_pow 2 k.le_succ).trans hL
  have r0 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hR : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  set r := 2 ^ k with hr
  rw [hR] at hL ⊢
  have hLe : 2 * r ≤ L := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne L)) hL
  have hL2 : 2 ≤ L := by omega
  have hrL : r < L := by omega
  set M := bigMean L β r with hM
  set D := lost L τ r with hD
  have hDm : ∀ y ∈ D, y τ = 0 ∧ Coarse r y ∧ ¬ Coarse (2 * r) y := fun y hy => (Finset.mem_filter.1 hy).2
  set X : LatticeConfig 2 L → ℝ := fun U => β * flux a τ d κ 0 U with hX
  set Z : LatticeConfig 2 L → ℝ := fun U => ∑ y ∈ D, six y d (cv a) r U with hZ
  have cs : ∀ y, Continuous (six (L := L) y d (cv a) r) := fun y => continuous_six (continuous_cv a) y
  have ct : ∀ y : LatticeSite L, Continuous fun U => cv a (side true y d (otherDir d κ) 1 U) := fun y => (continuous_cv a).comp (continuous_side _ y)
  have cX : Continuous X := continuous_const.mul (continuous_flux a κ 0)
  have cZ : Continuous Z := continuous_finsetSum _ fun y _ => cs y
  -- the trial function is seen before the doubling and not after it
  have sZ : Measurable[grid L r] Z := by
    refine Finset.measurable_sum _ fun y hy => ?_
    have hy' := (hDm y hy).2.1
    have hb := coarse_back (σ := d) hk hy'
    refine Finset.measurable_sum _ fun σ _ => ?_
    split_ifs
    · exact measurable_const
    · have mF : Measurable[grid L r] (side true y d σ r) :=
        (((line_seen (coarse_along hk hb d) σ).mul (line_seen (coarse_along hk hb σ) d).inv).mul (line_seen hb σ).inv).mul (line_seen hb d)
      have mB : Measurable[grid L r] (side false y d σ r) := bigB_seen hk hb
      exact ((continuous_cv a).measurable.comp mF).add ((continuous_cv a).measurable.comp mB)
  have hZ0 : μ[Z | grid L (2 * r)] =ᵐ[μ] 0 := by
    refine cond_zero (grid_le _) cZ fun s hs => ?_
    have im : ∀ y, Integrable (fun U => s.indicator (fun _ => (1 : ℝ)) U * six y d (cv a) r U) μ := fun y =>
      (ic (cs y)).bdd_mul (c := 1) (stronglyMeasurable_const.indicator (grid_le _ s hs)).aestronglyMeasurable (Eventually.of_forall fun U => by by_cases hU : U ∈ s <;> simp [hU])
    simp only [hZ, Finset.mul_sum]
    rw [integral_finsetSum _ fun y _ => im y]
    exact Finset.sum_eq_zero fun y hy => cond_flip hL (hDm y hy).2.2 (fl a) (six_spot_self hrL.le a y) hs
  have key := trial_le (μ := μ) (grid_double hk) (grid_le r) (memLp_cfg cX) (memLp_cfg cZ) sZ.aestronglyMeasurable hZ0
  -- against the current: one mean of a big plaquette for each corner
  have e1 : ∫ U, X U * Z U ∂μ = D.card * M := by
    have e2 : ∀ U, X U * Z U = ∑ y' ∈ D, ∑ y : LatticeSite L, if y τ = 0 then β * (cv a (side true y d (otherDir d κ) 1 U) * six y' d (cv a) r U) else 0 := fun U => by
      simp only [hX, hZ]
      rw [flux_wall (by omega), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
    have i1 : ∀ y y' : LatticeSite L, Integrable (fun U => if y τ = 0 then β * (cv a (side true y d (otherDir d κ) 1 U) * six y' d (cv a) r U) else 0) μ := fun y y' => by
      split_ifs; exacts [ic (continuous_const.mul ((ct y).mul (cs y'))), integrable_const _]
    simp only [e2]
    rw [integral_finsetSum _ fun y' _ => integrable_finsetSum _ fun y _ => i1 y y']
    have e3 : ∀ y' ∈ D, ∫ U, ∑ y : LatticeSite L, (if y τ = 0 then β * (cv a (side true y d (otherDir d κ) 1 U) * six y' d (cv a) r U) else 0) ∂μ = M := fun y' hy' => by
      rw [integral_finsetSum _ fun y _ => i1 y y', Finset.sum_eq_single y' (fun y _ hne => ?_) fun h => absurd (mem_univ _) h]
      · simp only [if_pos (hDm y' hy').1]
        rw [integral_const_mul]; exact corner_flux hL2 r0 hrL y' (otherDir_ne d κ) true a
      · split_ifs
        · rw [integral_const_mul, mean_flip (spot (fl a) y') (fun U => by rw [side_spot_ne (by omega) _ _ hne]) (six_spot_self hrL.le a y'), mul_zero]
        · simp
    rw [Finset.sum_congr rfl e3, Finset.sum_const, nsmul_eq_mul]
  -- its own size
  have e4 : ∫ U, Z U ^ 2 ∂μ ≤ D.card * (36 * (1 - M ^ 2)) := by
    have e5 : ∀ U, Z U ^ 2 = ∑ y ∈ D, ∑ y' ∈ D, six y d (cv a) r U * six y' d (cv a) r U := fun U => by simp only [hZ]; rw [sq, Finset.sum_mul_sum]
    have i2 : ∀ y y' : LatticeSite L, Integrable (fun U => six y d (cv a) r U * six y' d (cv a) r U) μ := fun y y' => ic ((cs y).mul (cs y'))
    simp only [e5]
    rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun y' _ => i2 y y', ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun y hy => ?_
    rw [integral_finsetSum _ fun y' _ => i2 y y', Finset.sum_eq_single y (fun y' _ hne => mean_flip (spot (fl a) y') (fun U => six_spot_ne hrL.le _ _ hne.symm U) (six_spot_self hrL.le a y')) fun h => absurd hy h]
    refine le_trans (le_of_eq ?_) (six_sq_le (d := d) (β := β) hrL.le y a)
    congr 1; ext U; ring
  -- together
  have eD : drop μ (fun j => grid L (2 ^ j)) X k = ∫ U, (Var[μ[X | grid L r]; μ | grid L (2 * r)]) U ∂μ := by simp only [drop, hR]; rfl
  rw [e1, ← eD] at key
  set V := drop μ (fun j => grid L (2 ^ j)) X k with hV
  have V0 : 0 ≤ V := drop_nonneg _ _
  have hM1 : 0 ≤ 1 - M ^ 2 := by
    have h1 := six_sq_le (d := d) (β := β) hrL.le (0 : LatticeSite L) a
    have h2 : 0 ≤ ∫ U, six (0 : LatticeSite L) d (cv a) r U ^ 2 ∂(wilsonLaw L β) := integral_nonneg fun U => sq_nonneg _
    linarith
  have hc : ((L / (2 * r) : ℕ) : ℝ) ^ 3 ≤ D.card := by exact_mod_cast lost_card (r := r) hL hτ
  have h6 : (D.card : ℝ) * ((D.card : ℝ) * M ^ 2) ≤ (D.card : ℝ) * (36 * (1 - M ^ 2) * V) := by
    calc _ = ((D.card : ℝ) * M) ^ 2 := by ring
      _ ≤ _ := key
      _ ≤ V * ((D.card : ℝ) * (36 * (1 - M ^ 2))) := mul_le_mul_of_nonneg_left e4 V0
      _ = _ := by ring
  rcases (Nat.cast_nonneg D.card : (0 : ℝ) ≤ D.card).eq_or_lt with h0 | h0
  · have : ((L / (2 * r) : ℕ) : ℝ) ^ 3 * M ^ 2 ≤ 0 := by rw [← h0] at hc; exact mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _)
    exact this.trans (by positivity)
  · exact (mul_le_mul_of_nonneg_right hc (sq_nonneg M)).trans (le_of_mul_le_mul_left h6 h0)

end Lattice

end RH.WallDrop

end
