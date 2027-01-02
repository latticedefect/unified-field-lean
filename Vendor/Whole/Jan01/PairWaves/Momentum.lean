import Vendor.Whole.Jan01.PairWaves.Reaction
import Vendor.Whole.Jan01.PairWaves.NearEvent

/-!
# The momentum of a body, read from outside

Tom, 2027-01-02: "Derive it", how a body with a field of its own moves. Its momentum is a sum over a shell round it, as charge is in Gauss's law, and Einstein's equations outside the body say how that sum changes.

* `mom0 i j`, `momS i j k`: numbers that are linear in the first changes of the field. `momS_anti`: the second is odd in `j, k`.
* **`balance`**: twice the field equation `R_ij − ½δ_ij R` on flat space is `∂_0 (mom0 i j) − Σ_k ∂_k (momS i j k)`, for every field. So where the equations hold, the change in time is a flow along the shell, and round a whole shell that is nought.
* `inside F H i`: the density of the momentum `i`, with a cutoff `F` for the shell. **`inside_change`**: its sum over space changes at the rate of `pushed`, which has only what is left of the field equations.

**What it teaches.** The momentum of a body does not ask what is in the body: there can be a hole. It is a flux at a distance, and the law that it is kept is one of the field equations themselves.

**Triviality check.** The identity is that of the superpotentials of Freud (1939) and of Landau and Lifshitz, at the first order, and the use of it is that of Einstein, Infeld and Hoffmann (1938). Here it was found as an identity in all second changes and is proved as one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised
open scoped ContDiff

/-! ## 1. The linear numbers -/

/-- The first changes of a field at a place: in the direction `x`, of the entry `a b`. -/
abbrev Jet1 := Fin 4 → Fin 4 → Fin 4 → ℝ

/-- The sum of the entries of space, and of all with the sign of time. -/
def spur (A : Fin 4 → Fin 4 → ℝ) : ℝ := A 1 1 + A 2 2 + A 3 3

/-- The field in the form in which the equations are short: with half of its trace taken off. -/
def barS (A : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ := A i j - if i = j then (spur A - A 0 0) / 2 else 0

/-- How its entries of space change along space. -/
def divS (P : Jet1) (k : Fin 4) : ℝ := -P 0 k 0 + (barS (P 1) k 1 + barS (P 2) k 2 + barS (P 3) k 3)

/-- **The density of momentum**, and the part that goes round. -/
def mom0 (i j : Fin 4) (P : Jet1) : ℝ := barS (P 0) i j - P j i 0 + if i = j then -((spur (P 0) + P 0 0 0) / 2) + (P 1 0 1 + P 2 0 2 + P 3 0 3) else 0
def momS (i j k : Fin 4) (P : Jet1) : ℝ := barS (P k) i j - barS (P j) i k + (if i = j then divS P k else 0) - if i = k then divS P j else 0

theorem momS_anti (i j k : Fin 4) (P : Jet1) : momS i j k P = -momS i k j P := by unfold momS; ring

/-- What is left of Einstein's equations, to the first order: the tensor with its trace. -/
def einS (R : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : ℝ := R i j - if i = j then (spur R - R 0 0) / 2 else 0

/-- The first-order Ricci tensor from the second changes. -/
def ricSum (D : Fin 4 → Jet1) (k j : Fin 4) : ℝ := (1 / 2 : ℝ) * ∑ a, ∑ b, eta 4 a b * (D a k b j + D a j b k - D a b k j - D k j a b)

/-- **The balance of momentum**, as algebra: the density changes in time by what goes round and by what is left of the equations. -/
theorem balance {D : Fin 4 → Jet1} (sx : ∀ x y a b, D x y a b = D y x a b) (sa : ∀ x y a b, D x y a b = D x y b a) {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) :
    mom0 i j (D 0) = (momS i j 1 (D 1) + momS i j 2 (D 2) + momS i j 3 (D 3)) + 2 * einS (ricSum D) i j := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hi | exact absurd rfl hj | skip
  all_goals
    simp [mom0, momS, divS, barS, spur, einS, ricSum, Fin.sum_univ_four, eta, Matrix.diagonal_apply]
    simp only [sx 1 0, sx 2 0, sx 3 0, sx 2 1, sx 3 1, sx 3 2, sa _ _ 1 0, sa _ _ 2 0, sa _ _ 3 0, sa _ _ 2 1, sa _ _ 3 1, sa _ _ 3 2]
    ring

theorem lin_ric (h : MetricField 4) (q : Coord 4) : linRicci (eta 4) h = fun k j q => ricSum (fun x y a b => coordPartial x (coordPartial y fun q => h q a b) q) k j := by
  funext k j q; simp only [linRicci, ricSum, eta_inv]

/-! ## 2. Linear numbers pass through changes -/

section linear
variable {P : Coord 4 → Jet1}

/-- A number that is linear in the first changes. -/
structure Linear (L : Jet1 → ℝ) : Prop where
  add : ∀ P Q, L (P + Q) = L P + L Q
  mul : ∀ (c : ℝ) P, L (c • P) = c * L P

theorem barS_add (A B : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : barS (A + B) i j = barS A i j + barS B i j := by simp only [barS, spur, Pi.add_apply]; split_ifs <;> ring
theorem barS_mul (c : ℝ) (A : Fin 4 → Fin 4 → ℝ) (i j : Fin 4) : barS (c • A) i j = c * barS A i j := by simp only [barS, spur, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
theorem divS_add (P Q : Jet1) (k : Fin 4) : divS (P + Q) k = divS P k + divS Q k := by simp only [divS, Pi.add_apply, barS_add]; ring
theorem divS_mul (c : ℝ) (P : Jet1) (k : Fin 4) : divS (c • P) k = c * divS P k := by simp only [divS, Pi.smul_apply, barS_mul, smul_eq_mul]; ring

theorem mom0_linear (i j : Fin 4) : Linear (mom0 i j) where
  add P Q := by simp only [mom0, Pi.add_apply, barS_add, spur]; split_ifs <;> ring
  mul c P := by simp only [mom0, Pi.smul_apply, barS_mul, spur, smul_eq_mul]; split_ifs <;> ring
theorem momS_linear (i j k : Fin 4) : Linear (momS i j k) where
  add P Q := by simp only [momS, Pi.add_apply, barS_add, divS_add]; split_ifs <;> ring
  mul c P := by simp only [momS, Pi.smul_apply, barS_mul, divS_mul]; split_ifs <;> ring

/-- As a map. -/
def Linear.map {L : Jet1 → ℝ} (h : Linear L) : Jet1 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap { toFun := L, map_add' := h.add, map_smul' := fun c P => by rw [h.mul]; rfl }
theorem Linear.map_apply {L : Jet1 → ℝ} (h : Linear L) (P : Jet1) : h.map P = L P := rfl

theorem Linear.sub {L : Jet1 → ℝ} (h : Linear L) (P Q : Jet1) : L (P - Q) = L P - L Q := by rw [← h.map_apply, map_sub]; rfl

/-- And it is bounded by them. -/
theorem Linear.bound {L : Jet1 → ℝ} (h : Linear L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Jet1) (c : ℝ), 0 ≤ c → (∀ x a b, |P x a b| ≤ c) → |L P| ≤ C * c := by
  refine ⟨‖h.map‖, norm_nonneg _, fun P c c0 hP => ?_⟩
  have := h.map.le_opNorm P
  rw [h.map_apply, Real.norm_eq_abs] at this
  refine this.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (pi_norm_le_iff_of_nonneg c0).2 fun x => (pi_norm_le_iff_of_nonneg c0).2 fun a => (pi_norm_le_iff_of_nonneg c0).2 fun b => hP x a b

theorem Linear.smooth {L : Jet1 → ℝ} (h : Linear L) (hP : ∀ x a b, ContDiff ℝ ∞ fun q => P q x a b) : ContDiff ℝ ∞ fun q => L (P q) :=
  h.map.contDiff.comp (contDiff_pi.2 fun x => contDiff_pi.2 fun a => contDiff_pi.2 fun b => hP x a b)

theorem Linear.d {L : Jet1 → ℝ} (h : Linear L) (hP : ∀ x a b, ContDiff ℝ ∞ fun q => P q x a b) (y : Fin 4) (q : Coord 4) : coordPartial y (fun q => L (P q)) q = L fun x a b => coordPartial y (fun q => P q x a b) q := by
  have hp : HasFDerivAt P (ContinuousLinearMap.pi fun x => ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b => fderiv ℝ (fun q => P q x a b) q) q :=
    hasFDerivAt_pi.2 fun x => hasFDerivAt_pi.2 fun a => hasFDerivAt_pi.2 fun b => ((hP x a b).differentiable (by simp) q).hasFDerivAt
  have := (h.map.hasFDerivAt.comp q hp).fderiv
  change fderiv ℝ (h.map ∘ P) q _ = _
  rw [this]; rfl
end linear

/-! ## 3. The balance, at one time -/

/-- The first changes of a field. -/
def jetOf (H : MetricField 4) (q : Coord 4) : Jet1 := fun x a b => coordPartial x (fun q => H q a b) q

/-- A field that is smooth everywhere, and nought outside one bounded part of space. -/
structure Held (H : MetricField 4) : Prop where
  src : ∀ a b, Src fun q => H q a b
  symm : ∀ q a b, H q a b = H q b a

/-- **The momentum inside**, in the direction `i`: the density against the slope of a function `F` that is 1 inside and 0 far out. -/
def inside (F : Coord 4 → ℝ) (H : MetricField 4) (i : Fin 4) (q : Coord 4) : ℝ :=
  coordPartial 1 F q * mom0 i 1 (jetOf H q) + coordPartial 2 F q * mom0 i 2 (jetOf H q) + coordPartial 3 F q * mom0 i 3 (jetOf H q)

/-- What changes it. -/
def pushed (F : Coord 4 → ℝ) (H : MetricField 4) (i : Fin 4) (q : Coord 4) : ℝ :=
  coordPartial 1 F q * (2 * einS (fun k j => linRicci (eta 4) H k j q) i 1) + coordPartial 2 F q * (2 * einS (fun k j => linRicci (eta 4) H k j q) i 2) + coordPartial 3 F q * (2 * einS (fun k j => linRicci (eta 4) H k j q) i 3)

section held
variable {H : MetricField 4} {F : Coord 4 → ℝ}

theorem Held.jet_smooth (h : Held H) (x a b : Fin 4) : ContDiff ℝ ∞ fun q => jetOf H q x a b := ((h.src a b).d x).smooth

theorem Held.lin_src (h : Held H) {L : Jet1 → ℝ} (hL : Linear L) : Src fun q => L (jetOf H q) := by
  refine ⟨hL.smooth h.jet_smooth, ?_⟩
  choose r hr using fun x a b => ((h.src a b).d x).supp
  refine ⟨∑ x, ∑ a, ∑ b, |r x a b|, fun q hq => ?_⟩
  by_contra c; push Not at c
  have z : jetOf H q = 0 := by
    funext x a b
    by_contra n
    have := hr x a b q n
    refine absurd (this.trans ((le_abs_self _).trans ?_)) (not_le.2 c)
    refine (Finset.single_le_sum (f := fun b => |r x a b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)).trans ?_
    refine (Finset.single_le_sum (f := fun a => ∑ b, |r x a b|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans ?_
    exact Finset.single_le_sum (f := fun x => ∑ a, ∑ b, |r x a b|) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)
  rw [z] at hq
  exact hq (by have := hL.mul 0 0; rwa [zero_smul, zero_mul] at this)

theorem inside_src (h : Held H) (hF : ContDiff ℝ ∞ F) (i : Fin 4) : Src (inside F H i) := by
  have d : ∀ a, ContDiff ℝ ∞ (coordPartial a F) := fun a => (hF.fderiv_right (by simp)).clm_apply contDiff_const
  exact (((h.lin_src (mom0_linear i 1)).mul (d 1)).add ((h.lin_src (mom0_linear i 2)).mul (d 2))).add ((h.lin_src (mom0_linear i 3)).mul (d 3))

/-- **The momentum inside changes only by what is left of Einstein's equations.** -/
theorem inside_change (h : Held H) (hF : ContDiff ℝ ∞ F) (still : ∀ q, coordPartial 0 F q = 0) {i : Fin 4} (hi : i ≠ 0) (t : ℝ) : HasDerivAt (slice (inside F H i)) (slice (pushed F H i) t) t := by
  have dF : ∀ a, ContDiff ℝ ∞ (coordPartial a F) := fun a => (hF.fderiv_right (by simp)).clm_apply contDiff_const
  have ddF : ∀ a b, ContDiff ℝ ∞ (coordPartial a (coordPartial b F)) := fun a b => ((dF b).fderiv_right (by simp)).clm_apply contDiff_const
  refine (hasDerivAt_slice (inside_src h hF i) t).congr_deriv ?_
  have cF : ∀ a b q, coordPartial a (coordPartial b F) q = coordPartial b (coordPartial a F) q := fun a b q => Covariance.coordPartial_comm ((hF.contDiffAt (x := q)).of_le two_top) a b
  have tF : ∀ b q, coordPartial 0 (coordPartial b F) q = 0 := fun b q => by
    rw [cF]; have : coordPartial 0 F = fun _ => 0 := funext still
    rw [this]; exact coordPartial_const _ _ _
  have D : ∀ q x y a b, coordPartial x (fun q => jetOf H q y a b) q = coordPartial x (coordPartial y fun q => H q a b) q := fun _ _ _ _ _ => rfl
  -- the density's change, place by place
  have dm : ∀ (j : Fin 4) (_ : j ≠ 0) q, coordPartial 0 (fun q => coordPartial j F q * mom0 i j (jetOf H q)) q =
      coordPartial j F q * (2 * einS (fun k j => linRicci (eta 4) H k j q) i j) + (coordPartial j F q * coordPartial 1 (fun q => momS i j 1 (jetOf H q)) q + coordPartial j F q * coordPartial 2 (fun q => momS i j 2 (jetOf H q)) q + coordPartial j F q * coordPartial 3 (fun q => momS i j 3 (jetOf H q)) q) := fun j hj q => by
    rw [Covariance.coordPartial_mul 0 ((dF j).differentiable (by simp) q) (((mom0_linear i j).smooth h.jet_smooth).differentiable (by simp) q), tF, zero_mul, zero_add]
    rw [(mom0_linear i j).d h.jet_smooth, (momS_linear i j 1).d h.jet_smooth, (momS_linear i j 2).d h.jet_smooth, (momS_linear i j 3).d h.jet_smooth]
    have b := balance (D := fun x y a b => coordPartial x (coordPartial y fun q => H q a b) q)
      (fun x y a b => Covariance.coordPartial_comm (((h.src a b).smooth.contDiffAt (x := q)).of_le two_top) x y) (fun x y a b => by rw [show (fun q => H q a b) = fun q => H q b a from funext fun q => h.symm q a b]) hi hj
    have e : (fun k j => linRicci (eta 4) H k j q) = ricSum fun x y a b => coordPartial x (coordPartial y fun q => H q a b) q := by funext k j; exact congrFun (congrFun (congrFun (lin_ric H q) k) j) q
    have b' : mom0 i j (fun x a b => coordPartial 0 (fun q => jetOf H q x a b) q) = (momS i j 1 (fun x a b => coordPartial 1 (fun q => jetOf H q x a b) q) + momS i j 2 (fun x a b => coordPartial 2 (fun q => jetOf H q x a b) q) + momS i j 3 (fun x a b => coordPartial 3 (fun q => jetOf H q x a b) q)) +
        2 * einS (ricSum fun x y a b => coordPartial x (coordPartial y fun q => H q a b) q) i j := b
    rw [e]
    linear_combination (coordPartial j F q) * b'
  -- what goes round adds to nothing
  have S : ∀ j k, Src fun q => coordPartial j F q * coordPartial k (fun q => momS i j k (jetOf H q)) q := fun j k => ((h.lin_src (momS_linear i j k)).d k).mul (dF j)
  have T : ∀ j k, Src fun q => coordPartial k (coordPartial j F) q * momS i j k (jetOf H q) := fun j k => (h.lin_src (momS_linear i j k)).mul (ddF k j)
  have parts : ∀ (j k : Fin 4) (k' : Fin 3), k = k'.succ → slice (fun q => coordPartial j F q * coordPartial k (fun q => momS i j k (jetOf H q)) q) t = -slice (fun q => coordPartial k (coordPartial j F) q * momS i j k (jetOf H q)) t := fun j k k' hk => by
    subst hk; exact slice_parts (h.lin_src (momS_linear i j k'.succ)) (dF j) k' t
  have anti : ∀ j k, slice (fun q => coordPartial k (coordPartial j F) q * momS i j k (jetOf H q)) t = -slice (fun q => coordPartial j (coordPartial k F) q * momS i k j (jetOf H q)) t := fun j k => by
    rw [← slice_neg]; congr 1; funext q; rw [cF k j q, momS_anti i j k]; ring
  have E : ∀ j, Src fun q => coordPartial j F q * (2 * einS (fun k j => linRicci (eta 4) H k j q) i j) := fun j => by
    have l : ∀ k j, Src fun q => linRicci (eta 4) H k j q := fun k j => by
      unfold linRicci
      refine Src.smul (Src.sum _ fun a _ => Src.sum _ fun b _ => Src.smul ?_ _) _
      have n : ∀ {f g : Coord 4 → ℝ}, Src f → Src g → Src fun q => f q - g q := fun hf hg => by simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))
      exact n (n ((((h.src b j).d k).d a).add (((h.src b k).d j).d a)) (((h.src k j).d b).d a)) (((h.src a b).d j).d k)
    refine Src.mul ?_ (dF j)
    have n : ∀ {f g : Coord 4 → ℝ}, Src f → Src g → Src fun q => f q - g q := fun hf hg => by simpa [sub_eq_add_neg] using hf.add (hg.smul (-1))
    refine Src.smul ?_ 2
    unfold einS spur
    refine n (l i j) ?_
    split_ifs
    · have := ((n (((l 1 1).add (l 2 2)).add (l 3 3)) (l 0 0)).smul (1 / 2)); refine (by simpa [div_eq_inv_mul] using this)
    · exact Src.zero
  have whole : coordPartial 0 (inside F H i) = fun q => (coordPartial 1 F q * (2 * einS (fun k j => linRicci (eta 4) H k j q) i 1) + coordPartial 2 F q * (2 * einS (fun k j => linRicci (eta 4) H k j q) i 2) + coordPartial 3 F q * (2 * einS (fun k j => linRicci (eta 4) H k j q) i 3)) +
      ((coordPartial 1 F q * coordPartial 1 (fun q => momS i 1 1 (jetOf H q)) q + coordPartial 1 F q * coordPartial 2 (fun q => momS i 1 2 (jetOf H q)) q + coordPartial 1 F q * coordPartial 3 (fun q => momS i 1 3 (jetOf H q)) q) +
       (coordPartial 2 F q * coordPartial 1 (fun q => momS i 2 1 (jetOf H q)) q + coordPartial 2 F q * coordPartial 2 (fun q => momS i 2 2 (jetOf H q)) q + coordPartial 2 F q * coordPartial 3 (fun q => momS i 2 3 (jetOf H q)) q) +
       (coordPartial 3 F q * coordPartial 1 (fun q => momS i 3 1 (jetOf H q)) q + coordPartial 3 F q * coordPartial 2 (fun q => momS i 3 2 (jetOf H q)) q + coordPartial 3 F q * coordPartial 3 (fun q => momS i 3 3 (jetOf H q)) q)) := by
    funext q
    have m := fun j => (((h.lin_src (mom0_linear i j)).mul (dF j)).diff q)
    change coordPartial 0 (fun q => coordPartial 1 F q * mom0 i 1 (jetOf H q) + coordPartial 2 F q * mom0 i 2 (jetOf H q) + coordPartial 3 F q * mom0 i 3 (jetOf H q)) q = _
    rw [Calculus.coordPartial_add ((m 1).fun_add (m 2)) (m 3), Calculus.coordPartial_add (m 1) (m 2), dm 1 (by decide), dm 2 (by decide), dm 3 (by decide)]; ring
  rw [whole]
  have add := fun j => (((S j 1).add (S j 2)).add (S j 3))
  rw [slice_add (((E 1).add (E 2)).add (E 3)) (((add 1).add (add 2)).add (add 3)), slice_add ((add 1).add (add 2)) (add 3), slice_add (add 1) (add 2)]
  simp only [fun j => slice_add ((S j 1).add (S j 2)) (S j 3) t, fun j => slice_add (S j 1) (S j 2) t]
  simp only [parts _ 1 0 rfl, parts _ 2 1 rfl, parts _ 3 2 rfl]
  have a11 := anti 1 1; have a22 := anti 2 2; have a33 := anti 3 3; have a12 := anti 1 2; have a13 := anti 1 3; have a23 := anti 2 3
  change slice (pushed F H i) t + _ = _
  linarith
end held

end RH.PairWaves

end

#print axioms RH.PairWaves.balance
#print axioms RH.PairWaves.inside_change
