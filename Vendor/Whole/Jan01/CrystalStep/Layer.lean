import Vendor.Whole.Jan01.CrystalStep.Colours
import Vendor.Whole.Jan01.CrystalStep.Vacua

/-!
# One step of the crystal, seen from the flux

The field of one layer is four links `U i`. The faces between a layer `U` and the next one `V` cost `st U V = ∑_{i<j} (3 − Re tr (z_ij U_i V_j V_i⁻¹ U_j⁻¹))`.

* `uX U`, `uY V`: three group elements for each layer, relative to the flux: what is left of the four links when the change of axes at the outer end of each layer is taken off.
* **`st_eq`**: the cost is `sQ (uX U) (uY V)`, half a sum of squares of matrices.
* `ga g u`: a change of axes at the layer between. **`sQ_ga`**: it changes nothing. `trn z u`: a turn of the links by numbers of the centre; `sQ_trn`: nor does this.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open Matrix StatementsV3 RH.ColourLattice RH.WallFlux RH.HeckeGauge
open scoped ComplexConjugate

/-- The links of one layer. -/
abbrev Lay := Fin 4 → SUN 3
/-- The three relative ones. -/
abbrev Q3 := Fin 3 → SUN 3

/-- The cost of the faces between two layers. -/
def st (U V : Lay) : ℝ := ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j), (3 - (Matrix.trace ((zz i j * (U i * V j * (V i)⁻¹ * (U j)⁻¹) : SUN 3) : M3)).re)

/-! ## Central elements -/

/-- The centre of `SU(3)`. -/
def ce (k : ZMod 3) : SUN 3 := RH.ColourGlue.centre 3 ^ k.val

theorem ce_comm (k : ZMod 3) (g : SUN 3) : ce k * g = g * ce k := (show Commute (RH.ColourGlue.centre 3) g from centre_comm g).pow_left k.val

theorem ce_add (k l : ZMod 3) : ce (k + l) = ce k * ce l := by
  unfold ce
  rw [← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ (RH.ColourGlue.centre_pow (N := 3))]

theorem ce_inv (k : ZMod 3) : (ce k)⁻¹ = ce (-k) := by
  have h0 : ce 0 = 1 := by unfold ce; simp
  rw [inv_eq_iff_mul_eq_one, ← ce_add, add_neg_cancel, h0]

theorem ce_zero : ce 0 = 1 := by unfold ce; simp

theorem ce_coe (k : ZMod 3) : ((ce k : SUN 3) : M3) = om ^ k.val • 1 := coe_centre_pow k.val

theorem zz_ce (i j : Fin 4) : ∃ k, zz i j = ce k := by
  obtain ⟨k, hk⟩ := zz_centre i j
  refine ⟨(k : ZMod 3), ?_⟩
  unfold ce
  rw [hk, ZMod.val_natCast, ← pow_eq_pow_mod _ (RH.ColourGlue.centre_pow (N := 3))]

theorem zz_comm (i j : Fin 4) (g : SUN 3) : zz i j * g = g * zz i j := by
  obtain ⟨k, hk⟩ := zz_ce i j; rw [hk, ce_comm]

/-! ## The relative links -/

/-- Conjugation by a relative link of the flux. -/
def ta (i : Fin 4) (g : SUN 3) : SUN 3 := Ar i * g * (Ar i)⁻¹

theorem ta_mul (i : Fin 4) (g h : SUN 3) : ta i (g * h) = ta i g * ta i h := by unfold ta; group
theorem ta_inv (i : Fin 4) (g : SUN 3) : ta i g⁻¹ = (ta i g)⁻¹ := by unfold ta; group
theorem ta_one (i : Fin 4) : ta i 1 = 1 := by unfold ta; group
theorem Ar_zero : Ar 0 = 1 := by unfold Ar; group
theorem ta_zero (g : SUN 3) : ta 0 g = g := by unfold ta; rw [Ar_zero]; group

/-- The first link passes each of the others up to the flux. -/
theorem pass (k : Fin 4) : (W 0)⁻¹ * W k = zz 0 k * (W k * (W 0)⁻¹) := by
  have h : W k * W 0 = zz 0 k * (W 0 * W k) := by unfold zz; group
  have h2 : (W 0)⁻¹ * (W k * W 0) * (W 0)⁻¹ = (W 0)⁻¹ * (zz 0 k * (W 0 * W k)) * (W 0)⁻¹ := by rw [h]
  rw [← mul_assoc ((W 0)⁻¹) (zz 0 k), ← zz_comm 0 k] at h2
  calc (W 0)⁻¹ * W k = (W 0)⁻¹ * (W k * W 0) * (W 0)⁻¹ := by group
    _ = _ := by rw [h2]; group

/-- The relative links commute up to the flux. -/
theorem Ar_flux (i j : Fin 4) : zz i j * (zz 0 j)⁻¹ * zz 0 i * (Ar i * Ar j) = Ar j * Ar i := by
  have key : ∀ i j, zz 0 i * (Ar i * Ar j) = (W 0)⁻¹ * (W 0)⁻¹ * (W i * W j) := fun i j => by
    unfold Ar
    calc zz 0 i * ((W 0)⁻¹ * W i * ((W 0)⁻¹ * W j)) = zz 0 i * (W 0)⁻¹ * (W i * (W 0)⁻¹) * W j := by group
      _ = (W 0)⁻¹ * (zz 0 i * (W i * (W 0)⁻¹)) * W j := by rw [zz_comm]; group
      _ = _ := by rw [← pass]; group
  have h1 : zz 0 j * (Ar j * Ar i) = zz i j * (zz 0 i * (Ar i * Ar j)) := by
    rw [key, key, ← mul_assoc (zz i j), zz_comm i j, mul_assoc _ (zz i j)]
    congr 1
    unfold zz; group
  have hinv : ∀ g, (zz 0 j)⁻¹ * g = g * (zz 0 j)⁻¹ := fun g => by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, zz_comm 0 j g, mul_assoc, mul_inv_cancel, mul_one]
  calc zz i j * (zz 0 j)⁻¹ * zz 0 i * (Ar i * Ar j) = (zz 0 j)⁻¹ * (zz i j * (zz 0 i * (Ar i * Ar j))) := by rw [← hinv]; group
    _ = _ := by rw [← h1]; group

/-! ## The cost as a sum of squares -/

/-- The entries of an element. -/
def ent (g : SUN 3) : FF := fun i j => (g : M3) i j

theorem nsq_diff (P R : SUN 3) : 3 - (Matrix.trace ((P * R⁻¹ : SUN 3) : M3)).re = 1 / 2 * nsq (ent P - ent R) := by
  have hP : (P : M3) * (P : M3)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 P.2).1)
  have hR : (R : M3) * (R : M3)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 R.2).1)
  have h1 : (nsq (ent P - ent R) : ℂ) = Matrix.trace (((P : M3) - (R : M3)) * ((P : M3) - (R : M3))ᴴ) := by
    rw [nsq_c, Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [conjTranspose_apply]; rfl
  have h2 : ((P * R⁻¹ : SUN 3) : M3) = (P : M3) * (R : M3)ᴴ := rfl
  have h3 : Matrix.trace ((R : M3) * (P : M3)ᴴ) = conj (Matrix.trace ((P : M3) * (R : M3)ᴴ)) := by
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP, hR, trace_sub, trace_sub, trace_sub, h3, trace_one, Fintype.card_fin] at h1
  have h4 := congrArg Complex.re h1
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.conj_re] at h4
  rw [h2, h4]; norm_num; ring

/-- The three relative elements with `1` in front. -/
def ex (u : Q3) : Lay := Fin.cons 1 u

/-- What the face of the moves `i, j` opens by. -/
def fc (u v : Q3) (i j : Fin 4) : FF := ent (ex u i * ta i (ex v j)) - ent (ex u j * ta j (ex v i))

/-- The cost in the relative elements. -/
def sQ (u v : Q3) : ℝ := 1 / 2 * ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j), nsq (fc u v i j)

/-- The relative elements of a layer, seen from its outer end. -/
def uX (U : Lay) : Q3 := fun j => (U 0)⁻¹ * U j.succ * (Ar j.succ)⁻¹
/-- And of the next layer. -/
def uY (V : Lay) : Q3 := fun j => zz 0 j.succ * (V j.succ * (V 0)⁻¹) * (Ar j.succ)⁻¹

theorem zz_self (i : Fin 4) : zz i i = 1 := by unfold zz; group

theorem ex_uX (U : Lay) (i : Fin 4) : ex (uX U) i = (U 0)⁻¹ * U i * (Ar i)⁻¹ := by
  refine Fin.cases ?_ (fun j => rfl) i
  show (1 : SUN 3) = _; rw [Ar_zero]; group

theorem ex_uY (V : Lay) (i : Fin 4) : ex (uY V) i = zz 0 i * (V i * (V 0)⁻¹) * (Ar i)⁻¹ := by
  refine Fin.cases ?_ (fun j => rfl) i
  show (1 : SUN 3) = _; rw [Ar_zero, zz_self]; group

theorem nsq_nonneg (M : FF) : 0 ≤ nsq M := by unfold nsq; positivity

/-- **The cost of the faces between two layers is half a sum of squares.** -/
theorem st_eq (U V : Lay) : st U V = sQ (uX U) (uY V) := by
  unfold st sQ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold fc
  rw [← nsq_diff]
  congr 2
  -- the two products are conjugate by `U 0`
  set P := ex (uX U) i * ta i (ex (uY V) j) with hP
  set R := ex (uX U) j * ta j (ex (uY V) i) with hR
  have hzi : ∀ k g, (zz 0 k) * g = g * zz 0 k := fun k g => zz_comm 0 k g
  have p1 : P = zz 0 j * ((U 0)⁻¹ * U i * (V j * (V 0)⁻¹)) * ((Ar j)⁻¹ * (Ar i)⁻¹) := by
    rw [hP, ex_uX, ex_uY]; unfold ta
    calc _ = (U 0)⁻¹ * U i * (zz 0 j * (V j * (V 0)⁻¹)) * ((Ar j)⁻¹ * (Ar i)⁻¹) := by group
      _ = _ := by rw [hzi j, ← mul_assoc ((U 0)⁻¹ * U i), ← hzi j]
  have r1 : R = zz 0 i * ((U 0)⁻¹ * U j * (V i * (V 0)⁻¹)) * ((Ar i)⁻¹ * (Ar j)⁻¹) := by
    rw [hR, ex_uX, ex_uY]; unfold ta
    calc _ = (U 0)⁻¹ * U j * (zz 0 i * (V i * (V 0)⁻¹)) * ((Ar i)⁻¹ * (Ar j)⁻¹) := by group
      _ = _ := by rw [hzi i, ← mul_assoc ((U 0)⁻¹ * U j), ← hzi i]
  have hA := Ar_flux i j
  have hq : (Ar j)⁻¹ * (Ar i)⁻¹ * ((Ar i)⁻¹ * (Ar j)⁻¹)⁻¹ = zz i j * (zz 0 j)⁻¹ * zz 0 i := by
    have : zz i j * (zz 0 j)⁻¹ * zz 0 i = Ar j * Ar i * (Ar i * Ar j)⁻¹ := by rw [← hA]; group
    rw [this]
    -- a central element is the same on either side
    have h2 : Ar j * Ar i * (Ar i * Ar j)⁻¹ = (Ar i * Ar j)⁻¹ * (Ar j * Ar i) := by
      rw [← this]
      have hc : ∀ g, (zz i j * (zz 0 j)⁻¹ * zz 0 i) * g = g * (zz i j * (zz 0 j)⁻¹ * zz 0 i) := fun g => by
        obtain ⟨a, ha⟩ := zz_ce i j
        obtain ⟨b, hb⟩ := zz_ce 0 j
        obtain ⟨c, hc⟩ := zz_ce 0 i
        rw [ha, hb, hc, ce_inv, ← ce_add, ← ce_add, ce_comm]
      rw [← hA, hc]; group
    rw [h2]; group
  have e : U 0 * (P * R⁻¹) * (U 0)⁻¹ = zz i j * (U i * V j * (V i)⁻¹ * (U j)⁻¹) := by
    have hinv : ∀ k g, (zz 0 k)⁻¹ * g = g * (zz 0 k)⁻¹ := fun k g => by rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, zz_comm 0 k g, mul_assoc, mul_inv_cancel, mul_one]
    rw [p1, r1]
    have h1 : zz 0 j * ((U 0)⁻¹ * U i * (V j * (V 0)⁻¹)) * ((Ar j)⁻¹ * (Ar i)⁻¹) * (zz 0 i * ((U 0)⁻¹ * U j * (V i * (V 0)⁻¹)) * ((Ar i)⁻¹ * (Ar j)⁻¹))⁻¹ =
        zz 0 j * ((U 0)⁻¹ * U i * (V j * (V 0)⁻¹)) * ((Ar j)⁻¹ * (Ar i)⁻¹ * ((Ar i)⁻¹ * (Ar j)⁻¹)⁻¹) * ((U 0)⁻¹ * U j * (V i * (V 0)⁻¹))⁻¹ * (zz 0 i)⁻¹ := by group
    rw [h1, hq]
    obtain ⟨a, ha⟩ := zz_ce i j
    obtain ⟨b, hb⟩ := zz_ce 0 j
    obtain ⟨c, hc⟩ := zz_ce 0 i
    rw [ha, hb, hc]
    have hai := ce_comm a
    have hbi : ∀ g, (ce b)⁻¹ * g = g * (ce b)⁻¹ := fun g => by rw [← hb]; exact hinv j g
    have hci := ce_comm c
    set x := (U 0)⁻¹ * U i * (V j * (V 0)⁻¹)
    set y := ((U 0)⁻¹ * U j * (V i * (V 0)⁻¹))⁻¹ with hy
    have h2 : ce b * x * (ce a * (ce b)⁻¹ * ce c) * y * (ce c)⁻¹ = ce a * (x * y) := by
      rw [ce_inv, ce_inv, ← ce_add, ← ce_add]
      calc ce b * x * ce (a + -b + c) * y * ce (-c) = ce b * (x * ce (a + -b + c)) * (y * ce (-c)) := by group
        _ = ce b * (ce (a + -b + c) * x) * (ce (-c) * y) := by rw [← ce_comm (a + -b + c) x, ← ce_comm (-c) y]
        _ = ce b * ce (a + -b + c) * (x * ce (-c)) * y := by group
        _ = ce b * ce (a + -b + c) * (ce (-c) * x) * y := by rw [← ce_comm (-c) x]
        _ = ce (b + (a + -b + c) + -c) * (x * y) := by rw [ce_add (b + (a + -b + c)), ce_add b]; group
        _ = ce a * (x * y) := by rw [show b + (a + -b + c) + -c = a by ring]
    rw [h2]
    calc U 0 * (ce a * (x * y)) * (U 0)⁻¹ = ce a * (U 0 * (x * y)) * (U 0)⁻¹ := by rw [← mul_assoc (U 0), ← hai, mul_assoc (ce a)]
      _ = _ := by rw [hy]; simp only [x]; group
  rw [← e, trace_conj_SUN]

/-! ## The symmetries -/

/-- A change of axes at the layer between. -/
def ga (g : SUN 3) (u : Q3) : Q3 := fun j => g * u j * (ta j.succ g)⁻¹

theorem ex_ga (g : SUN 3) (u : Q3) (i : Fin 4) : ex (ga g u) i = g * ex u i * (ta i g)⁻¹ := by
  refine Fin.cases ?_ (fun j => rfl) i
  show (1 : SUN 3) = g * 1 * (ta 0 g)⁻¹; rw [ta_zero]; group

/-- The conjugations by two relative links commute. -/
theorem ta_ta (i j : Fin 4) (g : SUN 3) : ta i (ta j g) = ta j (ta i g) := by
  obtain ⟨k, hk⟩ : ∃ k, Ar j * Ar i = ce k * (Ar i * Ar j) := by
    have h := Ar_flux i j
    obtain ⟨a, ha⟩ := zz_ce i j
    obtain ⟨b, hb⟩ := zz_ce 0 j
    obtain ⟨c, hc⟩ := zz_ce 0 i
    have hneg : (ce b)⁻¹ = ce (-b) := by rw [inv_eq_iff_mul_eq_one, ← ce_add, add_neg_cancel, ce_zero]
    exact ⟨a + -b + c, by rw [← h, ha, hb, hc, hneg, ce_add, ce_add]⟩
  unfold ta
  have e1 : Ar i * (Ar j * g * (Ar j)⁻¹) * (Ar i)⁻¹ = (Ar i * Ar j) * g * (Ar i * Ar j)⁻¹ := by group
  have e2 : Ar j * (Ar i * g * (Ar i)⁻¹) * (Ar j)⁻¹ = (Ar j * Ar i) * g * (Ar j * Ar i)⁻¹ := by group
  rw [e1, e2, hk]
  calc _ = ce k * ((Ar i * Ar j) * g * (Ar i * Ar j)⁻¹) * (ce k)⁻¹ := by rw [ce_comm k]; group
    _ = _ := by group

/-- Multiplying a difference on the left and the right by group elements keeps its size. -/
theorem nsq_mul (g h P R : SUN 3) : nsq (ent (g * P * h) - ent (g * R * h)) = nsq (ent P - ent R) := by
  have h1 := nsq_diff (g * P * h) (g * R * h)
  have h2 := nsq_diff P R
  have h3 : g * P * h * (g * R * h)⁻¹ = g * (P * R⁻¹) * g⁻¹ := by group
  rw [h3, trace_conj_SUN] at h1
  linarith

/-- **A change of axes at the layer between costs nothing.** -/
theorem sQ_ga (g : SUN 3) (u v : Q3) : sQ (ga g u) (ga g v) = sQ u v := by
  unfold sQ
  refine congrArg (fun x : ℝ => 1 / 2 * x) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  have e : ∀ i j, ex (ga g u) i * ta i (ex (ga g v) j) = g * (ex u i * ta i (ex v j)) * (ta i (ta j g))⁻¹ := fun i j => by
    rw [ex_ga, ex_ga, ta_mul, ta_mul, ta_inv]; group
  unfold fc
  rw [e, e, ta_ta j i, nsq_mul]

theorem ga_ga (g h : SUN 3) (u : Q3) : ga g (ga h u) = ga (g * h) u := by funext j; unfold ga; rw [ta_mul]; group
theorem ga_one (u : Q3) : ga 1 u = u := by funext j; unfold ga; rw [ta_one]; group

/-- A turn of the links by numbers of the centre. -/
def trn (z : Fin 3 → ZMod 3) (u : Q3) : Q3 := fun j => ce (z j) * u j

theorem ta_ce (i : Fin 4) (k : ZMod 3) (g : SUN 3) : ta i (ce k * g) = ce k * ta i g := by
  unfold ta; rw [← mul_assoc, ← ce_comm k (Ar i)]; group

theorem ex_trn (z : Fin 3 → ZMod 3) (u : Q3) (i : Fin 4) : ex (trn z u) i = ce ((Fin.cons 0 z : Fin 4 → ZMod 3) i) * ex u i := by
  refine Fin.cases ?_ (fun j => rfl) i
  show (1 : SUN 3) = ce 0 * 1; rw [ce_zero, one_mul]

/-- **A turn by the centre costs nothing.** -/
theorem sQ_trn (z : Fin 3 → ZMod 3) (u v : Q3) : sQ (trn z u) (trn z v) = sQ u v := by
  unfold sQ
  refine congrArg (fun x : ℝ => 1 / 2 * x) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  have e : ∀ i j, ex (trn z u) i * ta i (ex (trn z v) j) = ce ((Fin.cons 0 z : Fin 4 → ZMod 3) i + (Fin.cons 0 z : Fin 4 → ZMod 3) j) * (ex u i * ta i (ex v j)) * 1 := fun i j => by
    rw [ex_trn, ex_trn, ta_ce, ce_add]
    calc _ = ce ((Fin.cons 0 z : Fin 4 → ZMod 3) i) * (ex u i * ce ((Fin.cons 0 z : Fin 4 → ZMod 3) j)) * ta i (ex v j) := by group
      _ = _ := by rw [← ce_comm]; group
  unfold fc
  rw [e, e, add_comm ((Fin.cons 0 z : Fin 4 → ZMod 3) _), nsq_mul]

theorem trn_ga (z : Fin 3 → ZMod 3) (g : SUN 3) (u : Q3) : trn z (ga g u) = ga g (trn z u) := by
  funext j; unfold trn ga; rw [← mul_assoc g, ← ce_comm (z j) g]; group

theorem sQ_nonneg (u v : Q3) : 0 ≤ sQ u v := by
  unfold sQ; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => nsq_nonneg _)

end RH.CrystalStep
