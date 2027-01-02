import Vendor.Whole.Jan01.PairWaves.SpinRead
import Vendor.Whole.Jan01.PairWaves.TideStress

/-!
# The push on a spin, read on a shell

**Draft of 2027-01-02, not built yet**: nothing here is proved until it compiles. It is not in `Vendor.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised
open scoped ContDiff

/-! ## 1. The tide of the others -/

/-- **The second changes of the metric of the others at the event**, for one who falls freely for a while: none of them in time; and no matter there, in the equations of time and space. -/
structure Tide (T : Fin 4 → Fin 4 → Mat4) : Prop where
  sym : ∀ c d a b, T c d a b = T c d b a
  comm : ∀ c d a b, T c d a b = T d c a b
  time : ∀ d a b, T 0 d a b = 0
  empty : ∀ j, j ≠ 0 → (T 1 j 0 1 - T 1 1 0 j) + (T 2 j 0 2 - T 2 2 0 j) + (T 3 j 0 3 - T 3 3 0 j) = 0

/-- The metric less the flat one, and its first changes, near the event. -/
def tide0 (T : Fin 4 → Fin 4 → Mat4) (q : Coord 4) : Mat4 := Matrix.of fun a b => 1 / 2 * ∑ c, ∑ d, T c d a b * (q c * q d)
def tide1 (T : Fin 4 → Fin 4 → Mat4) (q : Coord 4) (c : Fin 4) : Mat4 := Matrix.of fun a b => ∑ d, T c d a b * q d

section tide
variable {T : Fin 4 → Fin 4 → Mat4}

theorem tide1_d (c : Fin 4) (a b : Fin 4) (e : Fin 4) (q : Coord 4) : coordPartial e (fun q => tide1 T q c a b) q = T c e a b := by
  have d : ∀ i ∈ Finset.univ, DifferentiableAt ℝ (fun q : Coord 4 => T c i a b * q i) q := fun i _ => by fun_prop
  change coordPartial e (fun q : Coord 4 => ∑ d, T c d a b * q d) q = _
  rw [coordPartial_sum Finset.univ d e]
  simp only [coordPartial_const_mul, coordPartial_coord]; simp

theorem tide0_d (h : Tide T) (a b : Fin 4) (e : Fin 4) (q : Coord 4) : coordPartial e (fun q => tide0 T q a b) q = tide1 T q e a b := by
  have d2 : ∀ c, ∀ i ∈ Finset.univ, DifferentiableAt ℝ (fun q : Coord 4 => T c i a b * (q c * q i)) q := fun c i _ => by fun_prop
  have d1 : ∀ c ∈ Finset.univ, DifferentiableAt ℝ (fun q : Coord 4 => ∑ d, T c d a b * (q c * q d)) q := fun c _ => by fun_prop
  have m : ∀ c d, coordPartial e (fun q : Coord 4 => q c * q d) q = (if e = c then q d else 0) + if e = d then q c else 0 := fun c d => by
    rw [Covariance.coordPartial_mul e (by fun_prop) (by fun_prop), coordPartial_coord, coordPartial_coord]; split_ifs <;> ring
  change coordPartial e (fun q : Coord 4 => 1 / 2 * ∑ c, ∑ d, T c d a b * (q c * q d)) q = ∑ d, T e d a b * q d
  rw [coordPartial_const_mul, coordPartial_sum Finset.univ d1 e]
  simp only [fun c => coordPartial_sum Finset.univ (d2 c) e, coordPartial_const_mul, m, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [show ∑ d, T d e a b * q d = ∑ d, T e d a b * q d from Finset.sum_congr rfl fun d _ => by rw [h.comm]]; ring

theorem tide_smooth (a b : Fin 4) : ContDiff ℝ ∞ fun q => tide0 T q a b := by
  change ContDiff ℝ ∞ fun q : Coord 4 => 1 / 2 * ∑ c, ∑ d, T c d a b * (q c * q d)
  have := fun a : Fin 4 => place_smooth a
  fun_prop

theorem tide_still (h : Tide T) (q : Coord 4) : StillG (tide0 T q) (tide1 T q) T where
  sym0 a b := by simp only [tide0, Matrix.of_apply, h.sym _ _ a b]
  sym1 c a b := by simp only [tide1, Matrix.of_apply, h.sym _ _ a b]
  sym2 := h.sym
  comm := h.comm
  time1 a b := by simp only [tide1, Matrix.of_apply, h.time, zero_mul, Finset.sum_const_zero]
  time2 := h.time

/-- The metric of the others near the event does not change in time. -/
theorem tide_space (h : Tide T) (t : ℝ) (q : Coord 4) : tide0 T (ev t (space q)) = tide0 T q := by
  have z : ∀ d a b, T d 0 a b = 0 := fun d a b => by rw [h.comm, h.time]
  have e : ∀ i : Fin 3, ev t (space q) i.succ = q i.succ := fun i => by rw [ev_succ, space_apply]
  have e1 : ev t (space q) 1 = q 1 := e 0; have e2 : ev t (space q) 2 = q 2 := e 1; have e3 : ev t (space q) 3 = q 3 := e 2
  ext a b
  simp only [tide0, Matrix.of_apply, Fin.sum_univ_four, h.time, z, e1, e2, e3]; ring
end tide

/-! ## 2. A moment held still -/

/-- A field as it is at the time `t`, for all times. -/
def froz (t : ℝ) (f : Coord 4 → ℝ) (q : Coord 4) : ℝ := f (ev t (space q))

section froz
variable {f : Coord 4 → ℝ} {t : ℝ}

theorem froz_map_smooth (t : ℝ) : ContDiff ℝ ∞ fun q : Coord 4 => ev t (space q) := (ev_smooth t).comp space.contDiff

theorem froz_d (hf : ContDiff ℝ ∞ f) (c : Fin 4) (q : Coord 4) : coordPartial c (froz t f) q = if c = 0 then 0 else froz t (coordPartial c f) q := by
  have m : HasFDerivAt (fun q : Coord 4 => ev t (space q)) (inc.comp space) q := ((inc.comp space).hasFDerivAt (x := q)).const_add (t • Pi.single 0 1)
  have d := ((hf.differentiable (by simp) (ev t (space q))).hasFDerivAt.comp q m).fderiv
  have e : (inc.comp space) (Pi.single c 1) = if c = 0 then 0 else Pi.single c 1 := by
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · rw [ContinuousLinearMap.comp_apply, inc_zero]; split_ifs with h
      · rfl
      · rw [Pi.single_eq_of_ne (Ne.symm h)]
    · rw [ContinuousLinearMap.comp_apply, inc_succ, space_apply]; split_ifs with h
      · rw [h, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]; rfl
      · rfl
  change fderiv ℝ (f ∘ fun q : Coord 4 => ev t (space q)) q (Pi.single c 1) = _
  rw [d, ContinuousLinearMap.comp_apply, e]; split_ifs
  · rw [map_zero]
  · rfl

theorem froz_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (froz t f) := hf.comp (froz_map_smooth t)
theorem froz_src (hf : Src f) : Src (froz t f) := by
  obtain ⟨a, ha⟩ := hf.supp
  exact ⟨froz_smooth hf.smooth, a, fun q hq => by have := ha _ hq; rwa [space_ev] at this⟩
theorem froz_ev (s : ℝ) (y : Coord 3) : froz t f (ev s y) = f (ev t y) := by rw [froz, space_ev]
end froz

/-! ## 3. The product of two still drags pushes nothing -/

/-- A drag `W` near the body, as first and second changes in space alone. -/
def dr1 (W : Fin 4 → Coord 4 → ℝ) (q : Coord 4) (c a : Fin 4) : ℝ := if c = 0 then 0 else coordPartial c (W a) q
def dr2 (W : Fin 4 → Coord 4 → ℝ) (q : Coord 4) (c d a : Fin 4) : ℝ := if c = 0 then 0 else if d = 0 then 0 else coordPartial c (coordPartial d (W a)) q

/-- The field of the product. -/
def prodField (T : Fin 4 → Fin 4 → Mat4) (W : Fin 4 → Coord 4 → ℝ) (t : ℝ) : MetricField 4 := fun q => Matrix.of fun a b => if a = 0 then 0 else if b = 0 then 0 else tide0 T q 0 a * froz t (W b) q + tide0 T q 0 b * froz t (W a) q

section prod
variable {T : Fin 4 → Fin 4 → Mat4} {W : Fin 4 → Coord 4 → ℝ} {F : Coord 4 → ℝ} {t : ℝ}

theorem prod_held (hW : ∀ a, Src (W a)) : Held (prodField T W t) := by
  refine ⟨fun a b => ?_, fun q a b => ?_⟩
  · show Src fun q => if a = 0 then 0 else if b = 0 then 0 else tide0 T q 0 a * froz t (W b) q + tide0 T q 0 b * froz t (W a) q
    split_ifs
    · exact Src.zero
    · exact Src.zero
    · exact ((froz_src (hW b)).mul (tide_smooth 0 a)).add ((froz_src (hW a)).mul (tide_smooth 0 b))
  · show (if a = 0 then 0 else if b = 0 then 0 else _) = if b = 0 then 0 else if a = 0 then 0 else _
    split_ifs <;> first | rfl | ring

theorem prod_dd (h : Tide T) (hW : ∀ a, Src (W a)) (x y a b : Fin 4) (q : Coord 4) : coordPartial x (coordPartial y fun q => prodField T W t q a b) q =
    prodD (tide0 T q) (tide1 T q) T (fun a => W a (ev t (space q))) (dr1 W (ev t (space q))) (dr2 W (ev t (space q))) x y a b := by
  by_cases ha : a = 0
  · have e : (fun q => prodField T W t q a b) = fun _ => 0 := funext fun q => by show (if a = 0 then _ else _) = _; rw [if_pos ha]
    rw [e, show coordPartial y (fun _ : Coord 4 => (0 : ℝ)) = fun _ => 0 from funext fun q => coordPartial_const _ _ _, coordPartial_const, prodD, if_pos ha]
  by_cases hb : b = 0
  · have e : (fun q => prodField T W t q a b) = fun _ => 0 := funext fun q => by show (if a = 0 then _ else if b = 0 then _ else _) = _; rw [if_neg ha, if_pos hb]
    rw [e, show coordPartial y (fun _ : Coord 4 => (0 : ℝ)) = fun _ => 0 from funext fun q => coordPartial_const _ _ _, coordPartial_const, prodD, if_neg ha, if_pos hb]
  have e : (fun q => prodField T W t q a b) = fun q => tide0 T q 0 a * froz t (W b) q + tide0 T q 0 b * froz t (W a) q := funext fun q => by show (if a = 0 then _ else if b = 0 then _ else _) = _; rw [if_neg ha, if_neg hb]
  have A : ∀ a, ContDiff ℝ ∞ (froz t (W a)) := fun a => froz_smooth (hW a).smooth
  have G : ∀ a, ContDiff ℝ ∞ fun q => tide0 T q 0 a := fun a => tide_smooth 0 a
  have dA := fun a q => (A a).differentiable (by simp) q
  have dG := fun a q => (G a).differentiable (by simp) q
  have one : ∀ c a b q, coordPartial c (fun q => tide0 T q 0 a * froz t (W b) q) q = tide1 T q c 0 a * froz t (W b) q + tide0 T q 0 a * (if c = 0 then 0 else froz t (coordPartial c (W b)) q) := fun c a b q => by
    rw [Covariance.coordPartial_mul c (dG a q) (dA b q), tide0_d h, froz_d (hW b).smooth]
  have t1s : ∀ c a, ContDiff ℝ ∞ fun q => tide1 T q c 0 a := fun c a => by
    change ContDiff ℝ ∞ fun q : Coord 4 => ∑ d, T c d 0 a * q d
    have := fun a : Fin 4 => place_smooth a
    fun_prop
  have cs : ∀ c b, ContDiff ℝ ∞ fun q => if c = 0 then (0 : ℝ) else froz t (coordPartial c (W b)) q := fun c b => by
    split_ifs
    · exact contDiff_const
    · exact froz_smooth ((hW b).d c).smooth
  have cd : ∀ x c b q, coordPartial x (fun q => if c = 0 then (0 : ℝ) else froz t (coordPartial c (W b)) q) q = dr2 W (ev t (space q)) x c b := fun x c b q => by
    unfold dr2
    by_cases hc : c = 0
    · simp only [hc, if_true, coordPartial_const]; split_ifs <;> rfl
    · simp only [hc, if_false]; rw [froz_d ((hW b).d c).smooth]; rfl
  have two : ∀ x y a b q, coordPartial x (coordPartial y fun q => tide0 T q 0 a * froz t (W b) q) q = tide0 T q 0 a * dr2 W (ev t (space q)) x y b + tide1 T q x 0 a * dr1 W (ev t (space q)) y b + tide1 T q y 0 a * dr1 W (ev t (space q)) x b + T x y 0 a * W b (ev t (space q)) := fun x y a b q => by
    rw [show (coordPartial y fun q => tide0 T q 0 a * froz t (W b) q) = _ from funext fun q => one y a b q]
    rw [coordPartial_add (((t1s y a).mul (A b)).differentiable (by simp) q) (((G a).mul (cs y b)).differentiable (by simp) q), Covariance.coordPartial_mul x ((t1s y a).differentiable (by simp) q) (dA b q), Covariance.coordPartial_mul x (dG a q) ((cs y b).differentiable (by simp) q), tide1_d, tide0_d h, froz_d (hW b).smooth, cd, h.comm y x]
    simp only [dr1, froz]; ring
  rw [e, show (coordPartial y fun q => tide0 T q 0 a * froz t (W b) q + tide0 T q 0 b * froz t (W a) q) = fun q => coordPartial y (fun q => tide0 T q 0 a * froz t (W b) q) q + coordPartial y (fun q => tide0 T q 0 b * froz t (W a) q) q from funext fun q => coordPartial_add ((dG a q).fun_mul (dA b q)) ((dG b q).fun_mul (dA a q)) y]
  rw [coordPartial_add ((smooth_d ((G a).mul (A b)) y).differentiable (by simp) q) ((smooth_d ((G b).mul (A a)) y).differentiable (by simp) q), two, two, prodD, if_neg ha, if_neg hb]

/-- **The product pushes nothing**: a field that stands still has a momentum that stands still. -/
theorem prod_push (h : Tide T) (hW : ∀ a, Src (W a)) (hF : ContDiff ℝ ∞ F) (still : ∀ q, coordPartial 0 F q = 0) (i : Fin 3) :
    slice (fun q => ∑ j : Fin 3, coordPartial j.succ F q * (2 * einS (ricSum (prodD (tide0 T q) (tide1 T q) T (fun a => W a q) (dr1 W q) (dr2 W q))) i.succ j.succ)) t = 0 := by
  have H := prod_held (T := T) (t := t) hW
  have c := inside_change H hF still (Fin.succ_ne_zero i) t
  have fs : ∀ s y, F (ev s y) = F (ev t y) := fun s y => still_same hF still s t y
  have ds : ∀ (j : Fin 3) s y, coordPartial j.succ F (ev s y) = coordPartial j.succ F (ev t y) := fun j s y => still_same (smooth_d hF _) (still_d hF still _) s t y
  have hs : ∀ a b q, coordPartial 0 (fun q => prodField T W t q a b) q = 0 := fun a b q => by
    have sm := (H.src a b).smooth
    have e : (fun q => prodField T W t q a b) = froz 0 fun q => prodField T W t q a b := funext fun q => by
      show (if a = 0 then 0 else if b = 0 then 0 else _) = if a = 0 then 0 else if b = 0 then 0 else _
      simp only [froz, tide_space h, space_ev]
    rw [e, froz_d sm, if_pos rfl]
  have js : ∀ s y, jetOf (prodField T W t) (ev s y) = jetOf (prodField T W t) (ev t y) := fun s y => by
    funext x a b; exact still_same (smooth_d (H.src a b).smooth x) (still_d (H.src a b).smooth (hs a b) x) s t y
  have const : slice (inside F (prodField T W t) i.succ) = fun _ => slice (inside F (prodField T W t) i.succ) t := funext fun s => by
    simp only [slice, inside, js s, ds 0 s, show coordPartial 1 F (ev s _) = coordPartial 1 F (ev t _) from ds 0 s _, show ∀ y, coordPartial 1 F (ev s y) = coordPartial 1 F (ev t y) from ds 0 s, show ∀ y, coordPartial 2 F (ev s y) = coordPartial 2 F (ev t y) from ds 1 s, show ∀ y, coordPartial 3 F (ev s y) = coordPartial 3 F (ev t y) from ds 2 s]
  rw [const] at c
  have z := c.unique (hasDerivAt_const t _)
  rw [← z]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have l : (fun k j => linRicci (eta 4) (prodField T W t) k j (ev t y)) = ricSum (prodD (tide0 T (ev t y)) (tide1 T (ev t y)) T (fun a => W a (ev t y)) (dr1 W (ev t y)) (dr2 W (ev t y))) := by
    funext k j
    have := congrFun (congrFun (congrFun (lin_ric (prodField T W t) (ev t y)) k) j) (ev t y)
    rw [this]; congr 1; funext x y' a b
    rw [prod_dd h hW, space_ev]
  show ∑ j : Fin 3, _ = pushed F (prodField T W t) i.succ (ev t y)
  rw [pushed, l, Fin.sum_univ_three]; rfl
end prod

/-! ## 4. The curls push -/

/-- The slope of the curl of the drag of the others, at the event. -/
def slopeB (T : Fin 4 → Fin 4 → Mat4) (i l : Fin 3) : ℝ := T (i + 1).succ l.succ 0 (i + 2).succ - T (i + 2).succ l.succ 0 (i + 1).succ
/-- The curl itself, near the event. -/
def curlB (T : Fin 4 → Fin 4 → Mat4) (i : Fin 3) (q : Coord 4) : ℝ := ∑ l : Fin 3, slopeB T i l * q l.succ

/-- The drag of a spin `s`, with the distance `k` for `1/r`, for all four directions. -/
def dragK (s : Coord 3) (k : Coord 4 → ℝ) : Fin 4 → Coord 4 → ℝ := Fin.cases (fun _ => 0) fun i => whirl s k i
/-- What its curl is the slope of. -/
def potK (s : Coord 3) (k : Coord 4 → ℝ) (q : Coord 4) : ℝ := -2 * ∑ m : Fin 3, s m * coordPartial m.succ k q

section stress
variable {T : Fin 4 → Fin 4 → Mat4}

theorem slope_facts (h : Tide T) : slopeB T 0 1 = slopeB T 1 0 ∧ slopeB T 0 2 = slopeB T 2 0 ∧ slopeB T 1 2 = slopeB T 2 1 ∧ slopeB T 0 0 + slopeB T 1 1 + slopeB T 2 2 = 0 := by
  have e1 := h.empty 1 (by decide); have e2 := h.empty 2 (by decide); have e3 := h.empty 3 (by decide)
  have c := h.comm
  simp only [slopeB, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
    show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl]
  simp only [c 2 1, c 3 1, c 3 2] at e1 e2 e3 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem curlB_smooth (i : Fin 3) : ContDiff ℝ ∞ (curlB T i) := by
  have := fun a : Fin 4 => place_smooth a
  unfold curlB; fun_prop

theorem curlB_d (i k : Fin 3) (q : Coord 4) : coordPartial k.succ (curlB T i) q = slopeB T i k := by
  have d : ∀ l ∈ Finset.univ, DifferentiableAt ℝ (fun q : Coord 4 => slopeB T i l * q (Fin.succ l)) q := fun l _ => by fun_prop
  unfold curlB
  rw [coordPartial_sum Finset.univ d k.succ]
  simp only [coordPartial_const_mul, coordPartial_coord, Fin.succ_inj]; simp

section shell
variable {z : ℝ → Coord 3} {ρ τ t : ℝ}

/-- **The flux of the stress between the curl of the others and the field of a spin**: `8π` times the spin times the slope of that curl. -/
theorem stress_flux (h : Tide T) (hz : ContDiff ℝ ∞ z) (hρ : 0 < ρ) (ht : |t| < 2 * τ) (hτ : 0 < τ) (hp : ∀ s, |s| ≤ 3 * τ → ‖z s‖ ≤ 2 / 5 * ρ) (inside : ‖z t‖ ≤ 2 / 5 * ρ) (s : Coord 3) (i : Fin 3) :
    slice (fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (curlB T i q * coordPartial j.succ (potK s fun q => annul ρ τ q * farK z q) q + curlB T j q * coordPartial i.succ (potK s fun q => annul ρ τ q * farK z q) q -
      if i = j then ∑ k : Fin 3, curlB T k q * coordPartial k.succ (potK s fun q => annul ρ τ q * farK z q) q else 0)) t = 8 * Real.pi * ∑ l, s l * slopeB T i l := by
  have K : Src fun q => annul ρ τ q * farK z q := annul_src hρ hτ fun q h0 h1 _ => farK_smooth hz (far_ne fun e => by
    have := hp (q 0) h0; rw [← e] at this; linarith)
  obtain ⟨k, hk⟩ : ∃ k, k = fun q => annul ρ τ q * farK z q := ⟨_, rfl⟩
  have D := fun l b => dipole hz hρ ht hτ hp inside l b
  rw [← hk] at K ⊢; simp only [← hk] at D
  have X : Src (potK s k) := (Src.sum Finset.univ fun m _ => (K.d m.succ).smul (s m)).smul (-2)
  have F := lid_smooth ρ
  have dF := fun a => smooth_d F a
  have B := fun i => curlB_smooth (T := T) i
  have w1 : ∀ j : Fin 3, ContDiff ℝ ∞ fun q => coordPartial j.succ (lid ρ) q * curlB T i q := fun j => (dF _).mul (B i)
  have w2 : ∀ j : Fin 3, ContDiff ℝ ∞ fun q => coordPartial j.succ (lid ρ) q * curlB T j q := fun j => (dF _).mul (B j)
  have w3 : ∀ j : Fin 3, ContDiff ℝ ∞ fun q => coordPartial i.succ (lid ρ) q * curlB T j q := fun j => (dF _).mul (B j)
  have sA : ∀ {w : Coord 4 → ℝ} (_ : ContDiff ℝ ∞ w) (j : Fin 3), Src fun q => w q * coordPartial j.succ (potK s k) q := fun hw j => (X.d _).mul hw
  have sB : ∀ {w : Coord 4 → ℝ} (_ : ContDiff ℝ ∞ w) (j : Fin 3), Src fun q => coordPartial j.succ w q * potK s k q := fun hw j => X.mul (smooth_d hw _)
  have e : (fun q => ∑ j : Fin 3, coordPartial j.succ (lid ρ) q * (curlB T i q * coordPartial j.succ (potK s k) q + curlB T j q * coordPartial i.succ (potK s k) q - if i = j then ∑ k' : Fin 3, curlB T k' q * coordPartial k'.succ (potK s k) q else 0)) =
      fun q => ∑ j : Fin 3, ((coordPartial j.succ (lid ρ) q * curlB T i q * coordPartial j.succ (potK s k) q + coordPartial j.succ (lid ρ) q * curlB T j q * coordPartial i.succ (potK s k) q) - coordPartial i.succ (lid ρ) q * curlB T j q * coordPartial j.succ (potK s k) q) := funext fun q => by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
  rw [e, slice_sum _ fun j _ => src_sub ((sA (w1 j) j).add (sA (w2 j) i)) (sA (w3 j) j)]
  have one : ∀ j : Fin 3, slice (fun q => (coordPartial j.succ (lid ρ) q * curlB T i q * coordPartial j.succ (potK s k) q + coordPartial j.succ (lid ρ) q * curlB T j q * coordPartial i.succ (potK s k) q) - coordPartial i.succ (lid ρ) q * curlB T j q * coordPartial j.succ (potK s k) q) t =
      slice (fun q => -((coordPartial j.succ (fun q => coordPartial j.succ (lid ρ) q * curlB T i q) q * potK s k q + coordPartial i.succ (fun q => coordPartial j.succ (lid ρ) q * curlB T j q) q * potK s k q) - coordPartial j.succ (fun q => coordPartial i.succ (lid ρ) q * curlB T j q) q * potK s k q)) t := fun j => by
    rw [slice_sub ((sA (w1 j) j).add (sA (w2 j) i)) (sA (w3 j) j), slice_add (sA (w1 j) j) (sA (w2 j) i), slice_parts X (w1 j), slice_parts X (w2 j), slice_parts X (w3 j), slice_neg, slice_sub ((sB (w1 j) j).add (sB (w2 j) i)) (sB (w3 j) j), slice_add (sB (w1 j) j) (sB (w2 j) i)]; ring
  rw [Finset.sum_congr rfl fun j _ => one j]
  have nn : ∀ {f : Coord 4 → ℝ}, Src f → Src fun q => -f q := fun hf => by simpa using hf.smul (-1)
  rw [← slice_sum _ fun j _ => nn (src_sub ((sB (w1 j) j).add (sB (w2 j) i)) (sB (w3 j) j))]
  have lev : ∀ (m : Fin 3) q, lap3 (lever ρ m) q = lap3 (lid ρ) q * q m.succ + 2 * coordPartial m.succ (lid ρ) q := fun m q => by
    have d2 : ∀ j : Fin 3, coordPartial j.succ (coordPartial j.succ (lever ρ m)) q = coordPartial j.succ (coordPartial j.succ (lid ρ)) q * q m.succ + 2 * (coordPartial j.succ (lid ρ) q * if j = m then 1 else 0) := fun j => by
      rw [show coordPartial j.succ (lever ρ m) = fun q => coordPartial j.succ (lid ρ) q * q m.succ + (if j.succ = m.succ then (1 : ℝ) else 0) * lid ρ q from funext fun q => by rw [lever_d]; ring]
      have h1 := (dF j.succ).differentiable (by simp) q
      have h2 := (place_smooth m.succ).differentiable (by simp) q
      have h3 := F.differentiable (by simp) q
      rw [coordPartial_add (h1.fun_mul h2) (h3.const_mul _), Covariance.coordPartial_mul j.succ h1 h2, coordPartial_coord, coordPartial_const_mul]
      simp only [Fin.succ_inj]; ring
    unfold lap3
    simp only [d2, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  obtain ⟨b1, b2, b3, b4⟩ := slope_facts h
  have pt : (fun q => ∑ j : Fin 3, -((coordPartial j.succ (fun q => coordPartial j.succ (lid ρ) q * curlB T i q) q * potK s k q + coordPartial i.succ (fun q => coordPartial j.succ (lid ρ) q * curlB T j q) q * potK s k q) - coordPartial j.succ (fun q => coordPartial i.succ (lid ρ) q * curlB T j q) q * potK s k q)) =
      fun q => ∑ m : Fin 3, ∑ l : Fin 3, 2 * slopeB T i m * s l * (lap3 (lever ρ m) q * coordPartial l.succ k q) := funext fun q => by
    have m2 : ∀ (a c : Fin 4) (j : Fin 3), coordPartial c (fun q => coordPartial a (lid ρ) q * curlB T j q) q = coordPartial c (coordPartial a (lid ρ)) q * curlB T j q + coordPartial a (lid ρ) q * coordPartial c (curlB T j) q := fun a c j =>
      Covariance.coordPartial_mul c ((dF a).differentiable (by simp) q) ((B j).differentiable (by simp) q)
    have cm : ∀ a c, coordPartial a (coordPartial c (lid ρ)) q = coordPartial c (coordPartial a (lid ρ)) q := fun a c => congrFun (comm_d F a c) q
    simp only [m2, curlB_d, lev]
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    all_goals
      simp only [Fin.sum_univ_three, potK, curlB, lap3, show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl, cm 2 1, cm 3 1, cm 3 2, ← b1, ← b2, ← b3]
      have b5 : slopeB T 2 2 = -slopeB T 0 0 - slopeB T 1 1 := by linarith
      rw [b5]; ring
  have S : ∀ m l : Fin 3, Src fun q => 2 * slopeB T i m * s l * (lap3 (lever ρ m) q * coordPartial l.succ k q) := fun m l => by
    have ls : ContDiff ℝ ∞ (lap3 (lever ρ m)) := ContDiff.sum fun i _ => (((lever_src hρ m).d _).d _).smooth
    exact ((K.d _).mul ls).smul _
  rw [pt, slice_sum _ fun m _ => Src.sum _ fun l _ => S m l]
  simp only [fun m => slice_sum Finset.univ (fun l _ => S m l) t, slice_mul, D, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
end shell
end stress

end RH.PairWaves

end

#print axioms RH.PairWaves.tide0_d
#print axioms RH.PairWaves.froz_d
#print axioms RH.PairWaves.prod_dd
#print axioms RH.PairWaves.prod_push
#print axioms RH.PairWaves.stress_flux
