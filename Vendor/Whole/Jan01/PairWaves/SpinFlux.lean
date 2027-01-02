import Vendor.Whole.Jan01.PairWaves.FreeBody

/-!
# The turning of a body, read from outside

Tom, 2027-01-02: "Derive the spin". `Momentum.lean` reads the momentum of a body on a shell round it. Here its angular momentum is read there too.

* **`weigh_change`**: the balance of momentum with any weights that stand still. What goes round is seen only where the weights change.
* `turn F H n`: place times momentum in the shell, about the axis `n`, and one more term, the drag `h_0i` where the cutoff `F` changes. `twist`: place times what is left of Einstein's equations.
* `turn_alg`: with the place for the weight, what goes round is a sum of swirls `∂_jF ∂_r b − ∂_rF ∂_j b`. `swirl`: a swirl adds to nothing.
* **`turn_change`**: so the turning in the shell changes only at the rate of `twist`. Where the equations hold, it is kept.

**What it teaches.** Momentum and turning are two charges of one field equation: the weight 1 gives the first and the weight of the place the second. Both are kept because the flow is odd in its two directions.

**Triviality check.** That the first-order equations keep ten numbers of a shell, one for each motion of flat space, is classical (Arnowitt, Deser and Misner; Landau and Lifshitz). Here three of them are proved for the tree's `linRicci`, with a cutoff and no surface.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised
open scoped ContDiff

/-! ## 1. The balance with any weight -/

section weight
variable {f g : Coord 4 → ℝ} {H : MetricField 4} {F : Coord 4 → ℝ}

theorem src_sub (hf : Src f) (hg : Src g) : Src fun q => f q - g q := by simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem slice_sub (hf : Src f) (hg : Src g) (t : ℝ) : slice (fun q => f q - g q) t = slice f t - slice g t := integral_sub (slice_int hf t) (slice_int hg t)

/-- What is left of Einstein's equations at a place, twice. -/
def left (H : MetricField 4) (i j : Fin 4) (q : Coord 4) : ℝ := 2 * einS (fun k j => linRicci (eta 4) H k j q) i j

theorem Held.left_src (h : Held H) (i j : Fin 4) : Src (left H i j) := by
  have l : ∀ k j, Src fun q => linRicci (eta 4) H k j q := fun k j => by
    unfold linRicci
    refine Src.smul (Src.sum _ fun a _ => Src.sum _ fun b _ => Src.smul ?_ _) _
    exact src_sub (src_sub ((((h.src b j).d k).d a).add (((h.src b k).d j).d a)) (((h.src k j).d b).d a)) (((h.src a b).d j).d k)
  unfold left einS spur
  refine Src.smul (src_sub (l i j) ?_) 2
  split_ifs
  · have := (src_sub (((l 1 1).add (l 2 2)).add (l 3 3)) (l 0 0)).smul (1 / 2); exact (by simpa [div_eq_inv_mul] using this)
  · exact Src.zero

/-- The density of momentum changes by what goes round and by what is left of the equations. -/
theorem mom_d (h : Held H) {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (q : Coord 4) :
    coordPartial 0 (fun q => mom0 i j (jetOf H q)) q = left H i j q + ∑ k : Fin 3, coordPartial k.succ (fun q => momS i j k.succ (jetOf H q)) q := by
  rw [(mom0_linear i j).d h.jet_smooth]
  simp only [fun k : Fin 3 => (momS_linear i j k.succ).d h.jet_smooth k.succ q]
  have b := balance (D := fun x y a b => coordPartial x (coordPartial y fun q => H q a b) q)
    (fun x y a b => Covariance.coordPartial_comm (((h.src a b).smooth.contDiffAt (x := q)).of_le two_top) x y) (fun x y a b => by rw [show (fun q => H q a b) = fun q => H q b a from funext fun q => h.symm q a b]) hi hj
  have e : (fun k j => linRicci (eta 4) H k j q) = ricSum fun x y a b => coordPartial x (coordPartial y fun q => H q a b) q := by funext k j; exact congrFun (congrFun (congrFun (lin_ric H q) k) j) q
  rw [left, e, Fin.sum_univ_three]
  refine b.trans ?_
  rw [add_comm]; rfl

/-- **The balance of momentum with any weights** `w_j` that stand still: what goes round is seen only where the weights change. -/
theorem weigh_change (h : Held H) {w : Fin 3 → Coord 4 → ℝ} (hw : ∀ j, ContDiff ℝ ∞ (w j)) (still : ∀ j q, coordPartial 0 (w j) q = 0) {i : Fin 4} (hi : i ≠ 0) (t : ℝ) :
    HasDerivAt (slice fun q => ∑ j, w j q * mom0 i j.succ (jetOf H q)) (slice (fun q => ∑ j, w j q * left H i j.succ q) t - slice (fun q => ∑ j : Fin 3, ∑ k : Fin 3, coordPartial k.succ (w j) q * momS i j.succ k.succ (jetOf H q)) t) t := by
  have dw : ∀ j a, ContDiff ℝ ∞ (coordPartial a (w j)) := fun j a => ((hw j).fderiv_right (by simp)).clm_apply contDiff_const
  have M : ∀ j : Fin 3, Src fun q => w j q * mom0 i j.succ (jetOf H q) := fun j => (h.lin_src (mom0_linear i j.succ)).mul (hw j)
  have E : ∀ j : Fin 3, Src fun q => w j q * left H i j.succ q := fun j => (h.left_src i j.succ).mul (hw j)
  have S : ∀ j k : Fin 3, Src fun q => w j q * coordPartial k.succ (fun q => momS i j.succ k.succ (jetOf H q)) q := fun j k => ((h.lin_src (momS_linear i j.succ k.succ)).d k.succ).mul (hw j)
  have T : ∀ j k : Fin 3, Src fun q => coordPartial k.succ (w j) q * momS i j.succ k.succ (jetOf H q) := fun j k => (h.lin_src (momS_linear i j.succ k.succ)).mul (dw j k.succ)
  refine (hasDerivAt_slice (Src.sum Finset.univ fun j _ => M j) t).congr_deriv ?_
  have whole : coordPartial 0 (fun q => ∑ j, w j q * mom0 i j.succ (jetOf H q)) = fun q => ∑ j, (w j q * left H i j.succ q + ∑ k : Fin 3, w j q * coordPartial k.succ (fun q => momS i j.succ k.succ (jetOf H q)) q) := by
    funext q
    rw [coordPartial_sum Finset.univ (fun j _ => (M j).diff q) 0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Covariance.coordPartial_mul 0 ((hw j).differentiable (by simp) q) (((mom0_linear i j.succ).smooth h.jet_smooth).differentiable (by simp) q), still, zero_mul, zero_add, mom_d h hi (Fin.succ_ne_zero j), mul_add, Finset.mul_sum]
  rw [whole, slice_sum _ fun j _ => (E j).add (Src.sum _ fun k _ => S j k), slice_sum _ fun j _ => E j, slice_sum _ fun j _ => Src.sum _ fun k _ => T j k, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [slice_add (E j) (Src.sum _ fun k _ => S j k), slice_sum _ fun k _ => S j k, slice_sum _ fun k _ => T j k, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => slice_parts (h.lin_src (momS_linear i j.succ k.succ)) (hw j) k t
end weight

/-! ## 2. The balance of turning -/

/-- **The turning inside**, about the axis `n`: place times momentum, and the part that the drag at the shell adds. -/
def turn (F : Coord 4 → ℝ) (H : MetricField 4) (n : Fin 3) (q : Coord 4) : ℝ :=
  q (n + 1).succ * inside F H (n + 2).succ q - q (n + 2).succ * inside F H (n + 1).succ q + (coordPartial (n + 1).succ F q * H q (n + 2).succ 0 - coordPartial (n + 2).succ F q * H q (n + 1).succ 0)

/-- What changes it: place times push. -/
def twist (F : Coord 4 → ℝ) (H : MetricField 4) (n : Fin 3) (q : Coord 4) : ℝ := q (n + 1).succ * pushed F H (n + 2).succ q - q (n + 2).succ * pushed F H (n + 1).succ q

/-- **The algebra of it**: what goes round, weighted with the place, is a sum of swirls. -/
theorem turn_alg (f x : Fin 4 → ℝ) (ff : Fin 4 → Fin 4 → ℝ) (P : Jet1) (sf : ∀ a b, ff a b = ff b a) (sP : ∀ c a b, P c a b = P c b a) (n : Fin 3) :
    -(∑ j : Fin 3, ∑ k : Fin 3, ((if k = n + 1 then f j.succ else 0) + x (n + 1).succ * ff k.succ j.succ) * momS (n + 2).succ j.succ k.succ P) + (∑ j : Fin 3, ∑ k : Fin 3, ((if k = n + 2 then f j.succ else 0) + x (n + 2).succ * ff k.succ j.succ) * momS (n + 1).succ j.succ k.succ P) +
        (f (n + 1).succ * P 0 (n + 2).succ 0 - f (n + 2).succ * P 0 (n + 1).succ 0) =
      ∑ j : Fin 3, ((f j.succ * barS (P (n + 2).succ) (n + 1).succ j.succ - f (n + 2).succ * barS (P j.succ) (n + 1).succ j.succ) - (f j.succ * barS (P (n + 1).succ) (n + 2).succ j.succ - f (n + 1).succ * barS (P j.succ) (n + 2).succ j.succ)) := by
  obtain rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 := by fin_cases n <;> simp
  all_goals
    simp only [Fin.sum_univ_three, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
      show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl, momS, divS, barS, spur, Fin.reduceEq, if_true, if_false]
    simp only [sf 2 1, sf 3 1, sf 3 2, sP _ 1 0, sP _ 2 0, sP _ 3 0, sP _ 2 1, sP _ 3 1, sP _ 3 2]
    ring

section held
variable {H : MetricField 4} {F : Coord 4 → ℝ}

/-- A swirl adds to nothing. -/
theorem swirl {b : Coord 4 → ℝ} (hb : Src b) (hF : ContDiff ℝ ∞ F) (j r : Fin 3) (t : ℝ) : slice (fun q => coordPartial j.succ F q * coordPartial r.succ b q - coordPartial r.succ F q * coordPartial j.succ b q) t = 0 := by
  have dF : ∀ a, ContDiff ℝ ∞ (coordPartial a F) := fun a => (hF.fderiv_right (by simp)).clm_apply contDiff_const
  rw [slice_sub ((hb.d _).mul (dF _)) ((hb.d _).mul (dF _)), slice_parts hb (dF _), slice_parts hb (dF _)]
  have c : coordPartial r.succ (coordPartial j.succ F) = coordPartial j.succ (coordPartial r.succ F) := funext fun q => Covariance.coordPartial_comm ((hF.contDiffAt (x := q)).of_le two_top) _ _
  rw [c]; ring

/-- The entry of the field with half of its trace taken off. -/
theorem Held.bar_src (h : Held H) (i j : Fin 4) : Src fun q => barS (fun a b => H q a b) i j := by
  unfold barS spur
  refine src_sub (h.src i j) ?_
  split_ifs
  · have := (src_sub (((h.src 1 1).add (h.src 2 2)).add (h.src 3 3)) (h.src 0 0)).smul (1 / 2); exact (by simpa [div_eq_inv_mul] using this)
  · exact Src.zero

theorem Held.bar_d (h : Held H) (i j c : Fin 4) (q : Coord 4) : coordPartial c (fun q => barS (fun a b => H q a b) i j) q = barS (jetOf H q c) i j := by
  have d := fun a b => (h.src a b).diff q
  unfold barS spur
  split_ifs
  · have e : (fun q => H q i j - (H q 1 1 + H q 2 2 + H q 3 3 - H q 0 0) / 2) = fun q => H q i j - (1 / 2) * (H q 1 1 + H q 2 2 + H q 3 3 - H q 0 0) := funext fun q => by ring
    rw [e, coordPartial_sub (d i j) (((((d 1 1).fun_add (d 2 2)).fun_add (d 3 3)).fun_sub (d 0 0)).const_mul _), coordPartial_const_mul, coordPartial_sub (((d 1 1).fun_add (d 2 2)).fun_add (d 3 3)) (d 0 0), coordPartial_add ((d 1 1).fun_add (d 2 2)) (d 3 3), coordPartial_add (d 1 1) (d 2 2)]
    simp only [jetOf]; ring
  · simp only [sub_zero]; rfl

theorem turn_src (h : Held H) (hF : ContDiff ℝ ∞ F) (n : Fin 3) : Src (turn F H n) := by
  have dF : ∀ a, ContDiff ℝ ∞ (coordPartial a F) := fun a => (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have x : ∀ a : Fin 4, ContDiff ℝ ∞ fun q : Coord 4 => q a := fun a => contDiff_apply ℝ ℝ a
  exact (src_sub ((inside_src h hF _).mul (x _)) ((inside_src h hF _).mul (x _))).add (src_sub ((h.src _ _).mul (dF _)) ((h.src _ _).mul (dF _)))

/-- **The turning inside changes only by what is left of Einstein's equations.** -/
theorem turn_change (h : Held H) (hF : ContDiff ℝ ∞ F) (still : ∀ q, coordPartial 0 F q = 0) (n : Fin 3) (t : ℝ) : HasDerivAt (slice (turn F H n)) (slice (twist F H n) t) t := by
  have dF : ∀ a, ContDiff ℝ ∞ (coordPartial a F) := fun a => (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have x : ∀ a : Fin 4, ContDiff ℝ ∞ fun q : Coord 4 => q a := fun a => contDiff_apply ℝ ℝ a
  have cF : ∀ a b q, coordPartial a (coordPartial b F) q = coordPartial b (coordPartial a F) q := fun a b q => Covariance.coordPartial_comm ((hF.contDiffAt (x := q)).of_le two_top) a b
  have tF : ∀ b q, coordPartial 0 (coordPartial b F) q = 0 := fun b q => by
    rw [cF]; have : coordPartial 0 F = fun _ => 0 := funext still
    rw [this]; exact coordPartial_const _ _ _
  have dxF : ∀ (l j : Fin 3) (a : Fin 4) q, coordPartial a (fun q => q l.succ * coordPartial j.succ F q) q = (if a = l.succ then coordPartial j.succ F q else 0) + q l.succ * coordPartial a (coordPartial j.succ F) q := fun l j a q => by
    rw [Covariance.coordPartial_mul a ((x l.succ).differentiable (by simp) q) ((dF j.succ).differentiable (by simp) q), coordPartial_coord]; split_ifs <;> ring
  have wh : ∀ l i : Fin 3, HasDerivAt (slice fun q => q l.succ * inside F H i.succ q) (slice (fun q => q l.succ * pushed F H i.succ q) t - slice (fun q => ∑ j : Fin 3, ∑ k : Fin 3, ((if k = l then coordPartial j.succ F q else 0) + q l.succ * coordPartial k.succ (coordPartial j.succ F) q) * momS i.succ j.succ k.succ (jetOf H q)) t) t := fun l i => by
    have w := weigh_change h (w := fun j q => q l.succ * coordPartial j.succ F q) (fun j => (x l.succ).mul (dF j.succ)) (fun j q => by rw [dxF, tF, if_neg (Fin.succ_ne_zero l).symm]; ring) (Fin.succ_ne_zero i) t
    simp only [dxF, Fin.succ_inj] at w
    have e1 : (fun q => ∑ j : Fin 3, q l.succ * coordPartial j.succ F q * mom0 i.succ j.succ (jetOf H q)) = fun q => q l.succ * inside F H i.succ q := funext fun q => by rw [Fin.sum_univ_three, inside]; simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; ring_nf; rfl
    have e2 : (fun q => ∑ j : Fin 3, q l.succ * coordPartial j.succ F q * left H i.succ j.succ q) = fun q => q l.succ * pushed F H i.succ q := funext fun q => by rw [Fin.sum_univ_three, pushed]; simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, left]; ring_nf; rfl
    rw [e1, e2] at w; exact w
  have dr : ∀ p r : Fin 3, HasDerivAt (slice fun q => coordPartial p.succ F q * H q r.succ 0) (slice (fun q => coordPartial p.succ F q * jetOf H q 0 r.succ 0) t) t := fun p r => by
    refine (hasDerivAt_slice ((h.src r.succ 0).mul (dF p.succ)) t).congr_deriv ?_
    congr 1; funext q
    rw [Covariance.coordPartial_mul 0 ((dF p.succ).differentiable (by simp) q) ((h.src r.succ 0).diff q), tF, zero_mul, zero_add]; rfl
  have I : ∀ i, Src (inside F H i) := fun i => inside_src h hF i
  have X : ∀ l i : Fin 3, Src fun q => q l.succ * inside F H i.succ q := fun l i => (I i.succ).mul (x l.succ)
  have Y : ∀ p r : Fin 3, Src fun q => coordPartial p.succ F q * H q r.succ 0 := fun p r => (h.src r.succ 0).mul (dF p.succ)
  have sp : slice (turn F H n) = fun t => slice (fun q => q (n + 1).succ * inside F H (n + 2).succ q) t - slice (fun q => q (n + 2).succ * inside F H (n + 1).succ q) t + (slice (fun q => coordPartial (n + 1).succ F q * H q (n + 2).succ 0) t - slice (fun q => coordPartial (n + 2).succ F q * H q (n + 1).succ 0) t) := funext fun t => by
    unfold turn
    rw [slice_add (src_sub (X _ _) (X _ _)) (src_sub (Y _ _) (Y _ _)), slice_sub (X _ _) (X _ _), slice_sub (Y _ _) (Y _ _)]
  rw [sp]
  refine (((wh (n + 1) (n + 2)).fun_sub (wh (n + 2) (n + 1))).fun_add ((dr (n + 1) (n + 2)).fun_sub (dr (n + 2) (n + 1)))).congr_deriv ?_
  -- the pieces, as sources
  have ps : ∀ i : Fin 3, Src (pushed F H i.succ) := fun i => by
    have := Src.sum Finset.univ fun (j : Fin 3) _ => (h.left_src i.succ j.succ).mul (dF j.succ)
    simp only [Fin.sum_univ_three] at this; exact this
  have Z : ∀ l i : Fin 3, Src fun q => ∑ j : Fin 3, ∑ k : Fin 3, ((if k = l then coordPartial j.succ F q else 0) + q l.succ * coordPartial k.succ (coordPartial j.succ F) q) * momS i.succ j.succ k.succ (jetOf H q) := fun l i => by
    refine Src.sum _ fun j _ => Src.sum _ fun k _ => (h.lin_src (momS_linear _ _ _)).mul (ContDiff.add ?_ ((x _).mul ((((dF j.succ).fderiv_right (by simp)).clm_apply contDiff_const))))
    split_ifs
    · exact dF _
    · exact contDiff_const
  have N : ∀ p r : Fin 3, Src fun q => coordPartial p.succ F q * jetOf H q 0 r.succ 0 := fun p r => ((h.src r.succ 0).d 0).mul (dF p.succ)
  have tw : slice (twist F H n) t = slice (fun q => q (n + 1).succ * pushed F H (n + 2).succ q) t - slice (fun q => q (n + 2).succ * pushed F H (n + 1).succ q) t := slice_sub ((ps _).mul (x _)) ((ps _).mul (x _)) t
  rw [tw]
  have B : ∀ (i j c : Fin 3), Src fun q => barS (jetOf H q c.succ) i.succ j.succ := fun i j c => by
    have := (h.bar_src i.succ j.succ).d c.succ
    rwa [show coordPartial c.succ (fun q => barS (fun a b => H q a b) i.succ j.succ) = fun q => barS (jetOf H q c.succ) i.succ j.succ from funext fun q => h.bar_d _ _ _ q] at this
  have sw : ∀ i j r : Fin 3, slice (fun q => coordPartial j.succ F q * barS (jetOf H q r.succ) i.succ j.succ - coordPartial r.succ F q * barS (jetOf H q j.succ) i.succ j.succ) t = 0 := fun i j r => by
    have := swirl (h.bar_src i.succ j.succ) hF j r t
    simpa only [h.bar_d] using this
  have zero : slice (fun q => -(∑ j : Fin 3, ∑ k : Fin 3, ((if k = n + 1 then coordPartial j.succ F q else 0) + q (n + 1).succ * coordPartial k.succ (coordPartial j.succ F) q) * momS (n + 2).succ j.succ k.succ (jetOf H q)) +
      (∑ j : Fin 3, ∑ k : Fin 3, ((if k = n + 2 then coordPartial j.succ F q else 0) + q (n + 2).succ * coordPartial k.succ (coordPartial j.succ F) q) * momS (n + 1).succ j.succ k.succ (jetOf H q)) +
      (coordPartial (n + 1).succ F q * jetOf H q 0 (n + 2).succ 0 - coordPartial (n + 2).succ F q * jetOf H q 0 (n + 1).succ 0)) t = 0 := by
    rw [show (fun q => _) = _ from funext fun q => turn_alg (fun a => coordPartial a F q) q (fun a b => coordPartial a (coordPartial b F) q) (jetOf H q) (fun a b => cF a b q) (fun c a b => by unfold jetOf; rw [show (fun q => H q a b) = fun q => H q b a from funext fun q => h.symm q a b]) n]
    have s1 : ∀ i j r : Fin 3, Src fun q => coordPartial j.succ F q * barS (jetOf H q r.succ) i.succ j.succ - coordPartial r.succ F q * barS (jetOf H q j.succ) i.succ j.succ := fun i j r => src_sub ((B _ _ _).mul (dF _)) ((B _ _ _).mul (dF _))
    rw [slice_sum _ fun j _ => src_sub (s1 _ _ _) (s1 _ _ _)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [slice_sub (s1 _ _ _) (s1 _ _ _), sw, sw, sub_zero]
  have nn : ∀ {f : Coord 4 → ℝ}, Src f → Src fun q => -f q := fun hf => by simpa using hf.smul (-1)
  rw [slice_add ((nn (Z _ _)).add (Z _ _)) (src_sub (N _ _) (N _ _)), slice_add (nn (Z _ _)) (Z _ _), slice_neg, slice_sub (N _ _) (N _ _)] at zero
  linarith
end held

end RH.PairWaves

end

#print axioms RH.PairWaves.weigh_change
#print axioms RH.PairWaves.turn_change
