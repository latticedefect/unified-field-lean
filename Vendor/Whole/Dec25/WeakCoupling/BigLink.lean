import Vendor.Whole.Dec25.WeakCoupling.LinkAdd

/-!
# One big link: the current on the big plaquettes closes on itself

Wilson's SU(2) state on `(ℤ/L)⁴`, every plaquette in the weight. A big link is a straight line of `r < L` links, a big plaquette has four of them for sides.

* **`fraction_of_turn`**: a current whose three colours turn into each other loses at least the fraction `1/(3β + 1)` of its variance when what is left does not see the link that turns them.
* `bigF`, `bigB`, `bigCur`: the two big plaquettes of a plane at a big link, read at its end, and their twist current. `bigF_turn`, `bigB_turn`: turning the last fine link turns the big link.
* **`big_fraction`**, `big_sq_ge`, **`big_floor`**: so for any step that does not see that link the drop of `β` times the current is at least `M²/(18 + 6/β)`, `M` the mean of the big
  plaquette. At `r = 1` this is `DropSquare.linkDrop_ge_sq`.

Used in `NextSpacing`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open MeasureTheory ProbabilityTheory StatementsV3 YMCentre.Toy2D RH.ScaleSplit Filter Topology Finset
open YMCentre.StrongCoupling (updateLink)
open YMIRBasin.ConcreteLink (Link)
open RH.WeakCoupling (lineHol continuous_lineHol along along_shift)

section Lattice

variable {L : ℕ} [NeZero L] {β : ℝ} {x : LatticeSite L} {ρ σ : Fin 4} {r : ℕ}

/-! ### Three colours that turn into each other -/

lemma turn_mp : MeasurePreserving (gaugeTransform fun _ => turn : LatticeConfig 2 L → LatticeConfig 2 L) (wilsonLaw L β) (wilsonLaw L β) :=
  tilted_preserving (measurePreserving_gaugeTransform 2 L _) (wilsonAction_continuous 2 L β).neg.measurable fun U => by simp only [wilsonAction_gaugeTransform]

lemma var_turn_of {m : MeasurableSpace (LatticeConfig 2 L)} (hm : m ≤ MeasurableSpace.pi)
    (hT : Measurable[m, m] (gaugeTransform fun _ => turn : LatticeConfig 2 L → LatticeConfig 2 L)) {G G' : LatticeConfig 2 L → ℝ} (hG : Continuous G) (hG' : Continuous G')
    (h : ∀ U, G (gaugeTransform (fun _ => turn) U) = G' U) :
    ∫ U, (Var[G'; wilsonLaw L β | m]) U ∂(wilsonLaw L β) ≤ ∫ U, (Var[G; wilsonLaw L β | m]) U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  set T : LatticeConfig 2 L → LatticeConfig 2 L := gaugeTransform fun _ => turn with hTd
  set g := (wilsonLaw L β)[G | m] with hg
  have mg : MemLp g 2 (wilsonLaw L β) := (memLp_cfg hG).condExp one_le_two
  have sg : StronglyMeasurable[m] (g ∘ T) := stronglyMeasurable_condExp.comp_measurable hT
  refine (condVar_le_of_fit hm (memLp_cfg hG') (mg.comp_measurePreserving turn_mp) sg).trans ?_
  rw [integral_condVar_eq hm]
  have h1 : ∫ U, (G' U - (g ∘ T) U) ^ 2 ∂(wilsonLaw L β) = ∫ U, (fun V => (G V - g V) ^ 2) (T U) ∂(wilsonLaw L β) := by
    congr 1; ext U; simp only [Function.comp, ← h, hTd]
  rw [h1, wilsonLaw_mean, wilsonExpectation_gaugeTransform 2 L β (fun _ => turn) (fun V => (G V - g V) ^ 2), ← wilsonLaw_mean]

lemma sq_turn {G G' : LatticeConfig 2 L → ℝ} (h : ∀ U, G (gaugeTransform (fun _ => turn) U) = G' U) :
    ∫ U, G' U ^ 2 ∂(wilsonLaw L β) = ∫ U, G U ^ 2 ∂(wilsonLaw L β) := by
  rw [wilsonLaw_mean, wilsonLaw_mean, ← wilsonExpectation_gaugeTransform 2 L β (fun _ => turn) (fun U => G U ^ 2)]
  simp only [h]

/-- **A current whose three colours turn into each other loses at least the fraction `1/(3β + 1)` of its variance** when what is left does not see the link that turns them. -/
theorem fraction_of_turn {m : MeasurableSpace (LatticeConfig 2 L)} (hL : 2 ≤ L) (hβ : 0 < β) (hm : m ≤ MeasurableSpace.pi)
    (hT : Measurable[m, m] (gaugeTransform fun _ => turn : LatticeConfig 2 L → LatticeConfig 2 L)) {e : LatticeSite L} (hb : Blind m e ρ)
    {Z0 Z1 Z2 Z3 : LatticeConfig 2 L → ℝ} (c0' : Continuous Z0) (c1' : Continuous Z1) (c2' : Continuous Z2) (c3' : Continuous Z3)
    (h12 : ∀ U, Z1 (gaugeTransform (fun _ => turn) U) = Z2 U) (h23 : ∀ U, Z2 (gaugeTransform (fun _ => turn) U) = Z3 U)
    (hd : ∀ a U, HasDerivAt (fun s => Z1 (turnR e ρ (axis a) s U)) ((![Z0, Z3, fun U => -Z2 U] : Fin 3 → LatticeConfig 2 L → ℝ) a U) 0) :
    ∫ U, Z1 U ^ 2 ∂(wilsonLaw L β) ≤ (3 * β + 1) * ∫ U, (Var[Z1; wilsonLaw L β | m]) U ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  have h := drop_ge_square (β := β) (x := e) (ρ := ρ) hL hβ hm hb (X := Z1) (X' := ![Z0, Z3, fun U => -Z2 U]) c1'
    (fun a => by fin_cases a; exacts [c0', c3', c2'.neg]) hd
  have h' : 0 ≤ ∫ U, ((wilsonLaw L β)[Z0 | m]) U ^ 2 ∂(wilsonLaw L β) := integral_nonneg fun U => sq_nonneg _
  have n2 : ∫ U, ((wilsonLaw L β)[fun U => -Z2 U | m]) U ^ 2 ∂(wilsonLaw L β) = ∫ U, ((wilsonLaw L β)[Z2 | m]) U ^ 2 ∂(wilsonLaw L β) := by
    refine integral_congr_ae ?_
    filter_upwards [condExp_neg (μ := wilsonLaw L β) Z2 m] with U hU
    have hU' : ((wilsonLaw L β)[fun U => -Z2 U | m]) U = -((wilsonLaw L β)[Z2 | m]) U := hU
    simp only [hU', neg_sq]
  rw [Fin.sum_univ_three] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  rw [n2, seen_sq hm c3', seen_sq hm c2', sq_turn (β := β) h23, sq_turn (β := β) h12] at h
  have v1 := var_turn_of (β := β) hm hT c1' c2' h12
  have v2 := var_turn_of (β := β) hm hT c2' c3' h23
  linarith

/-! ### Big links and big plaquettes -/

/-- `r` steps back. -/
def back (x : LatticeSite L) (σ : Fin 4) (r : ℕ) : LatticeSite L := along x σ (L - r)

/-- The big plaquette ahead of the big link that starts at `x`, read at its end. -/
def bigF (x : LatticeSite L) (ρ σ : Fin 4) (r : ℕ) (U : LatticeConfig 2 L) : SUN 2 :=
  lineHol U σ r (along x ρ r) * (lineHol U ρ r (along x σ r))⁻¹ * (lineHol U σ r x)⁻¹ * lineHol U ρ r x

/-- The big plaquette behind it. -/
def bigB (x : LatticeSite L) (ρ σ : Fin 4) (r : ℕ) (U : LatticeConfig 2 L) : SUN 2 :=
  (lineHol U σ r (along (back x σ r) ρ r))⁻¹ * (lineHol U ρ r (back x σ r))⁻¹ * lineHol U σ r (back x σ r) * lineHol U ρ r x

/-- The twist current at the big link, in the colour `c`. -/
def bigCur (c : SUN 2 → ℝ) (x : LatticeSite L) (ρ σ : Fin 4) (r : ℕ) (U : LatticeConfig 2 L) : ℝ := c (bigF x ρ σ r U) - c (bigB x ρ σ r U)

lemma continuous_bigF : Continuous (bigF x ρ σ r) :=
  (((continuous_lineHol σ r _).mul (continuous_lineHol ρ r _).inv).mul (continuous_lineHol σ r _).inv).mul (continuous_lineHol ρ r _)
lemma continuous_bigB : Continuous (bigB x ρ σ r) :=
  (((continuous_lineHol σ r _).inv.mul (continuous_lineHol ρ r _).inv).mul (continuous_lineHol σ r _)).mul (continuous_lineHol ρ r _)
lemma continuous_bigCur {c : SUN 2 → ℝ} (hc : Continuous c) : Continuous (bigCur c x ρ σ r) := (hc.comp continuous_bigF).sub (hc.comp continuous_bigB)

/-- The last fine link of the big link. -/
def last (x : LatticeSite L) (ρ : Fin 4) (r : ℕ) : LatticeSite L := along x ρ (r - 1)

lemma along_self (x : LatticeSite L) (ν : Fin 4) (t : ℕ) : along x ν t ν = x ν + t := by simp [along]
lemma along_ne (x : LatticeSite L) {ν i : Fin 4} (h : i ≠ ν) (t : ℕ) : along x ν t i = x i := by simp [along, h]

lemma cast_ne_zero' {t : ℕ} (h0 : 0 < t) (ht : t < L) : (t : ZMod L) ≠ 0 := fun h => by
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd h0 h) (by omega)

lemma cast_inj' {s t : ℕ} (hs : s < L) (ht : t < L) (h : (s : ZMod L) = t) : s = t := by
  have := (ZMod.natCast_eq_natCast_iff' s t L).mp h
  rwa [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at this

lemma line_last (hr : 1 ≤ r) (hrL : r ≤ L) (y : LatticeSite L) (a : Axis3) (s : ℝ) (U : LatticeConfig 2 L) :
    lineHol (turnR (last y ρ r) ρ a s U) ρ r y = lineHol U ρ r y * rot a s := by
  obtain ⟨p, rfl⟩ : ∃ p, r = p + 1 := ⟨r - 1, by omega⟩
  have e0 : last y ρ (p + 1) = along y ρ p := rfl
  rw [lineHol_add, lineHol_add, e0]
  have h1 : lineHol (turnR (along y ρ p) ρ a s U) ρ p y = lineHol U ρ p y := lineHol_update U _ ρ p y fun t ht hc => by
    have h := congrFun hc.1 ρ
    rw [along_self, along_self, add_right_inj] at h
    exact absurd (cast_inj' (by omega) (by omega) h) (by omega)
  rw [h1]
  simp only [lineHol, mul_one, turnR, updateLink_same]; group

lemma line_far_dir {ν ρ : Fin 4} (h : ν ≠ ρ) (e : LatticeSite L) (a : Axis3) (s : ℝ) (k : ℕ) (y : LatticeSite L) (U : LatticeConfig 2 L) :
    lineHol (turnR e ρ a s U) ν k y = lineHol U ν k y := lineHol_update U _ ν k y fun _ _ hc => h hc.2

lemma line_far_site {i : Fin 4} (hi : i ≠ ρ) {e y : LatticeSite L} (h : y i ≠ e i) (a : Axis3) (s : ℝ) (k : ℕ) (U : LatticeConfig 2 L) :
    lineHol (turnR e ρ a s U) ρ k y = lineHol U ρ k y := lineHol_update U _ ρ k y fun t _ hc => h (by rw [← congrFun hc.1 i, along_ne _ hi])

lemma back_self (hr : r ≤ L) (x : LatticeSite L) (σ : Fin 4) : back x σ r σ = x σ - r := by
  rw [back, along_self, Nat.cast_sub hr, ZMod.natCast_self]; ring

lemma back_ne {i : Fin 4} (h : i ≠ σ) : back x σ r i = x i := along_ne x h _

lemma back_along (hr : r ≤ L) (x : LatticeSite L) (σ : Fin 4) : along (back x σ r) σ r = x := by
  funext i
  by_cases hi : i = σ
  · subst hi; rw [along_self, back_self hr]; ring
  · rw [along_ne _ hi, back_ne hi]

/-- Turning the last fine link turns the big link. -/
lemma bigF_turn (hσ : σ ≠ ρ) (hr : 1 ≤ r) (hrL : r < L) (a : Axis3) (s : ℝ) (U : LatticeConfig 2 L) :
    bigF x ρ σ r (turnR (last x ρ r) ρ a s U) = bigF x ρ σ r U * rot a s := by
  have h1 : (along x σ r) σ ≠ last x ρ r σ := by
    rw [along_self, last, along_ne _ hσ]; intro h; exact cast_ne_zero' (by omega) hrL (by linear_combination h)
  rw [bigF, line_far_dir hσ, line_far_dir hσ, line_far_site hσ h1, line_last hr hrL.le, bigF]; group

lemma bigB_turn (hσ : σ ≠ ρ) (hr : 1 ≤ r) (hrL : r < L) (a : Axis3) (s : ℝ) (U : LatticeConfig 2 L) :
    bigB x ρ σ r (turnR (last x ρ r) ρ a s U) = bigB x ρ σ r U * rot a s := by
  have h1 : (back x σ r) σ ≠ last x ρ r σ := by
    rw [back_self hrL.le, last, along_ne _ hσ]; intro h; exact cast_ne_zero' (by omega) hrL (by linear_combination -h)
  rw [bigB, line_far_dir hσ, line_far_dir hσ, line_far_site hσ h1, line_last hr hrL.le, bigB]; group

lemma bigCur_turn (hσ : σ ≠ ρ) (hr : 1 ≤ r) (hrL : r < L) (a : Fin 3) (U : LatticeConfig 2 L) :
    HasDerivAt (fun s => bigCur c1 x ρ σ r (turnR (last x ρ r) ρ (axis a) s U))
      ((![bigCur c0 x ρ σ r, bigCur c3 x ρ σ r, fun U => -bigCur c2 x ρ σ r U] : Fin 3 → LatticeConfig 2 L → ℝ) a U) 0 := by
  simp only [bigCur, bigF_turn hσ hr hrL, bigB_turn hσ hr hrL]
  have d1 := (deriv_mid 0 a (bigF x ρ σ r U) 1).fun_sub (deriv_mid 0 a (bigB x ρ σ r U) 1)
  simp only [mul_one] at d1
  refine d1.congr_deriv ?_
  fin_cases a
  · show cv 0 (bigF x ρ σ r U * unit 0) - cv 0 (bigB x ρ σ r U * unit 0) = c0 (bigF x ρ σ r U) - c0 (bigB x ρ σ r U)
    colours; ring
  · show cv 0 (bigF x ρ σ r U * unit 1) - cv 0 (bigB x ρ σ r U * unit 1) = c3 (bigF x ρ σ r U) - c3 (bigB x ρ σ r U)
    colours; ring
  · show cv 0 (bigF x ρ σ r U * unit 2) - cv 0 (bigB x ρ σ r U * unit 2) = -(c2 (bigF x ρ σ r U) - c2 (bigB x ρ σ r U))
    colours; ring

lemma bigCur_gauge {f f' : SUN 2 → ℝ} (h : ∀ Q, f (turn * Q * turn⁻¹) = f' Q) (U : LatticeConfig 2 L) :
    bigCur f x ρ σ r (gaugeTransform (fun _ => turn) U) = bigCur f' x ρ σ r U := by
  have g : ∀ ν (y : LatticeSite L), lineHol (gaugeTransform (fun _ => turn) U) ν r y = turn * lineHol U ν r y * turn⁻¹ := fun ν y => lineHol_gauge _ U ν r y
  have e1 : bigF x ρ σ r (gaugeTransform (fun _ => turn) U) = turn * bigF x ρ σ r U * turn⁻¹ := by simp only [bigF, g]; group
  have e2 : bigB x ρ σ r (gaugeTransform (fun _ => turn) U) = turn * bigB x ρ σ r U * turn⁻¹ := by simp only [bigB, g]; group
  rw [bigCur, e1, e2, h, h, bigCur]

/-- **The current at a big link**: whatever is left after a step that does not see the big link, the step removes at least the fraction `1/(3β + 1)`. -/
theorem big_fraction {m : MeasurableSpace (LatticeConfig 2 L)} (hL : 2 ≤ L) (hβ : 0 < β) (hm : m ≤ MeasurableSpace.pi)
    (hT : Measurable[m, m] (gaugeTransform fun _ => turn : LatticeConfig 2 L → LatticeConfig 2 L)) (hσ : σ ≠ ρ) (hr : 1 ≤ r) (hrL : r < L) (hb : Blind m (last x ρ r) ρ) :
    ∫ U, bigCur c1 x ρ σ r U ^ 2 ∂(wilsonLaw L β) ≤ (3 * β + 1) * ∫ U, (Var[bigCur c1 x ρ σ r; wilsonLaw L β | m]) U ∂(wilsonLaw L β) :=
  fraction_of_turn hL hβ hm hT hb (continuous_bigCur continuous_c0) (continuous_bigCur continuous_c1) (continuous_bigCur continuous_c2) (continuous_bigCur continuous_c3)
    (bigCur_gauge turn_c1) (bigCur_gauge turn_c2) (bigCur_turn hσ hr hrL)

/-! ### The current is not small -/

/-- The last fine link of the line that ends where the big link ends, behind it. -/
def behind (x : LatticeSite L) (ρ σ : Fin 4) (r : ℕ) : LatticeSite L := last (along (back x σ r) ρ r) σ r

lemma bigF_behind (hσ : σ ≠ ρ) (hr : 1 ≤ r) (hrL : r < L) (a : Axis3) (s : ℝ) (U : LatticeConfig 2 L) :
    bigF x ρ σ r (turnR (behind x ρ σ r) σ a s U) = bigF x ρ σ r U := by
  have eσ : behind x ρ σ r σ = x σ - 1 := by
    rw [behind, last, along_self, along_ne _ hσ, back_self hrL.le, Nat.cast_sub hr]; push_cast; ring
  have eρ : behind x ρ σ r ρ = x ρ + r := by rw [behind, last, along_ne _ hσ.symm, along_self, back_ne hσ.symm]
  have h1 : lineHol (turnR (behind x ρ σ r) σ a s U) σ r (along x ρ r) = lineHol U σ r (along x ρ r) := lineHol_update U _ σ r _ fun t ht hc => by
    have h := congrFun hc.1 σ
    rw [along_self, along_ne _ hσ, eσ] at h
    exact cast_ne_zero' (L := L) (t := t + 1) (by omega) (by omega) (by push_cast; linear_combination h)
  have h2 : x ρ ≠ behind x ρ σ r ρ := by rw [eρ]; intro h; exact cast_ne_zero' (by omega) hrL (by linear_combination -h)
  rw [bigF, h1, line_far_dir hσ.symm, line_far_dir hσ.symm, line_far_site hσ.symm h2, bigF]

lemma bigB_behind (hσ : σ ≠ ρ) (hr : 1 ≤ r) (hrL : r < L) (a : Axis3) (s : ℝ) (U : LatticeConfig 2 L) :
    bigB x ρ σ r (turnR (behind x ρ σ r) σ a s U) = (rot a s)⁻¹ * bigB x ρ σ r U := by
  have eρ : behind x ρ σ r ρ = x ρ + r := by rw [behind, last, along_ne _ hσ.symm, along_self, back_ne hσ.symm]
  have h2 : (back x σ r) ρ ≠ behind x ρ σ r ρ := by rw [eρ, back_ne hσ.symm]; intro h; exact cast_ne_zero' (by omega) hrL (by linear_combination -h)
  have h1 : lineHol (turnR (behind x ρ σ r) σ a s U) σ r (along (back x σ r) ρ r) = lineHol U σ r (along (back x σ r) ρ r) * rot a s := line_last hr hrL.le _ a s U
  rw [bigB, h1, line_far_dir hσ.symm, line_far_dir hσ.symm, line_far_site hσ.symm h2, bigB]; group

/-- The mean of the big plaquette, squared, is at most `6β` times the mean square of the current. -/
theorem big_sq_ge (hL : 2 ≤ L) (hβ : 0 < β) (hσ : σ ≠ ρ) (hr : 1 ≤ r) (hrL : r < L) :
    (∫ U, c0 (bigB x ρ σ r U) ∂(wilsonLaw L β)) ^ 2 ≤ 6 * β * ∫ U, bigCur c1 x ρ σ r U ^ 2 ∂(wilsonLaw L β) := by
  have := wilsonLaw_prob (L := L) β
  set e := behind x ρ σ r with he
  have cB : ∀ a, Continuous fun U : LatticeConfig 2 L => cv 0 (unit a * bigB x ρ σ r U) := fun a => (continuous_cv 0).comp (continuous_const.mul continuous_bigB)
  have hle : off ({(e, σ)} : Set (Link L)) ≤ MeasurableSpace.pi := off_le _
  have h := drop_ge_square (β := β) (x := e) (ρ := σ) hL hβ hle (off_blind (Set.mem_singleton _)) (X := bigCur c1 x ρ σ r)
    (X' := fun a U => cv 0 (unit a * bigB x ρ σ r U)) (continuous_bigCur continuous_c1) cB (fun a U => by
      simp only [bigCur, he, bigF_behind hσ hr hrL, bigB_behind hσ hr hrL]
      have d1 := (deriv_mid_inv 0 a 1 (bigB x ρ σ r U)).const_sub (c1 (bigF x ρ σ r U))
      simp only [one_mul, neg_neg] at d1
      exact d1)
  have hn : ∀ a, 0 ≤ ∫ U, ((wilsonLaw L β)[fun U => cv 0 (unit a * bigB x ρ σ r U) | off ({(e, σ)} : Set (Link L))]) U ^ 2 ∂(wilsonLaw L β) := fun a => integral_nonneg fun U => sq_nonneg _
  have h0 := (Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ (0 : Fin 3))).trans h
  set g := (wilsonLaw L β)[fun U => cv 0 (unit 0 * bigB x ρ σ r U) | off ({(e, σ)} : Set (Link L))] with hg
  have mg : MemLp g 2 (wilsonLaw L β) := (memLp_cfg (cB 0)).condExp one_le_two
  have e1 : ∫ U, g U ∂(wilsonLaw L β) = ∫ U, c0 (bigB x ρ σ r U) ∂(wilsonLaw L β) := by
    rw [hg, integral_condExp hle]; congr 1; ext U; colours; ring
  have cs := sq_integral_mul_le mg (memLp_const (μ := wilsonLaw L β) (p := 2) (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at cs
  have l3 : ∫ U, (Var[bigCur c1 x ρ σ r; wilsonLaw L β | off ({(e, σ)} : Set (Link L))]) U ∂(wilsonLaw L β) ≤ ∫ U, bigCur c1 x ρ σ r U ^ 2 ∂(wilsonLaw L β) := by
    refine (condVar_le_of_fit hle (memLp_cfg (continuous_bigCur continuous_c1)) (g := fun _ => 0) (memLp_const 0) stronglyMeasurable_const).trans (le_of_eq ?_)
    simp
  rw [← e1]
  exact cs.trans (h0.trans (mul_le_mul_of_nonneg_left l3 (by positivity)))

/-- **The floor for one big link**: `M²/(18 + 6/β)`, `M` the mean of the big plaquette, for any step that does not see it. -/
theorem big_floor {m : MeasurableSpace (LatticeConfig 2 L)} (hL : 2 ≤ L) (hβ : 0 < β) (hm : m ≤ MeasurableSpace.pi)
    (hT : Measurable[m, m] (gaugeTransform fun _ => turn : LatticeConfig 2 L → LatticeConfig 2 L)) (hσ : σ ≠ ρ) (hr : 1 ≤ r) (hrL : r < L) (hb : Blind m (last x ρ r) ρ) :
    (∫ U, c0 (bigB x ρ σ r U) ∂(wilsonLaw L β)) ^ 2 / (18 + 6 / β) ≤ β ^ 2 * ∫ U, (Var[bigCur c1 x ρ σ r; wilsonLaw L β | m]) U ∂(wilsonLaw L β) := by
  have h1 := big_sq_ge (x := x) hL hβ hσ hr hrL
  have h2 := big_fraction (x := x) hL hβ hm hT hσ hr hrL hb
  set V := ∫ U, (Var[bigCur c1 x ρ σ r; wilsonLaw L β | m]) U ∂(wilsonLaw L β)
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ _ := h1
    _ ≤ 6 * β * ((3 * β + 1) * V) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp; ring

end Lattice

end RH.SharedLink

end
