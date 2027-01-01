import Vendor.Whole.Dec31.LatticeWork.Clock
import Vendor.Whole.Dec29.HeckeUnfolded.Flow
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Why gravity adds up the `p + 1` covers: the labels of its torus force the Hecke sum

Tom, 2026-12-31: "Go after it", "they teach us connected".

**In plain words.** Near the singularity a Gowdy universe has a small torus at every point. In the time `log p` it passes to a torus `p` times as large, and there are `p + 1` ways to do so. Number theory adds the `p + 1` ways up, with equal weights: that is Hecke's operator `T_p`. What in
gravity does the adding? The torus has no preferred pair of axes: choosing other axes is a change of labels, an element of `SL₂(ℤ)`. Such a change shuffles the `p + 1` ways among themselves, and every way can be reached. So a rule that does not depend on the labels must weigh them all alike.

**What the tree had**, used by name. The `p + 1` covers of a Gowdy solution are solutions, `log p` earlier (`RH.GravityLaw.HoleLattice.deg_isGowdySolution`); their sum is `T_p` at the shapes `log p` later, at any number of points at once (`heckeDiag_covers`); on the lattice whose points
are relabelled together `T_p` commutes with the evolution (`exists_hecke_gowdyFlow`). `RH.GravityLaw.HoleLattice.cover_hecke` and the headers of `HoleLattice.lean`, `HoleCover.lean`, `TouchHeat.lean` name as missing what makes the sum.

* `Generic`: `z` solves no quadratic equation with whole coefficients. `exists_generic`: `2^{1/4} i` is one. **`ways_apart`**: at a generic shape no two of the `p + 1` covers have the same shape, up to labels.
* **`weights_equal`**: let `f ↦ ∑_k c_k f(α_k z)` carry functions of the shape that do not depend on the labels to such functions. Then all `c_k` are equal.
* **`hecke_forced`**: so that rule is `c · T_p`. `hecke_forced_many`: the same for any number of points whose labels are changed together.
* **`gravity_forces_hecke`**: at every prime, in the one step `log p` of the clock in which the light cones narrow by `p`: whatever weights one puts on the `p + 1` covers of a Gowdy universe, if what comes out does not depend on the labels it is a multiple of `T_p` at the universe `log p` later;
  and the quantised lattice has an evolution with which `T_p` commutes at all times.

**What it teaches.** The sum is not put in by hand, and it is not made by the evolution, which is one map. It is made by the symmetry: gravity does not know which of the `p + 1` covers it went to, and not knowing is adding. Number theory's step at a prime is gravity's step with the labels forgotten.

**Triviality check.** `weights_equal` is the transitivity of `SL₂(ℤ)` on the lines of `𝔽_p²`, known, used through the two moves `z ↦ z + 1` and `z ↦ −1/z`, with a shape at which the covers can be told apart. New is that it is the answer to the question named in `HoleLattice.lean`, in the case where
the points are relabelled together.

**What it is not.** The rule is asked to keep all functions that do not depend on the labels, not only smooth or square-integrable ones. The theorem says what a rule must be that forgets the labels, not that a measurement follows one. Where every point has labels of its own (the table lattice) the same
operator commutes with the evolution at no coupling (`RH.GravityLaw.ManyPoints.heckeAll_never_commutes`), and nothing here changes that. It says nothing on the size of the eigenvalues.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.LatticeWork

open UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root
open scoped MatrixGroups

/-! ## 1. Shapes at which the covers can be told apart -/

/-- The shape solves no quadratic equation with whole coefficients. -/
def Generic (z : ℍ) : Prop := ∀ a b c : ℤ, (a : ℂ) * (z : ℂ) ^ 2 + b * (z : ℂ) + c = 0 → a = 0 ∧ b = 0 ∧ c = 0

/-- A function of the shape that does not depend on the labels of the torus. -/
def NoLabels (f : ℍ → ℂ) : Prop := ∀ (γ : SL(2, ℤ)) (z : ℍ), f (γ • z) = f z

theorem coe_act (γ : SL(2, ℤ)) (z : ℍ) : ((γ • z : ℍ) : ℂ) = ((γ 0 0 : ℂ) * z + γ 0 1) / ((γ 1 0 : ℂ) * z + γ 1 1) := by
  rw [UpperHalfPlane.specialLinearGroup_apply]; simp

theorem den_ne (γ : SL(2, ℤ)) (z : ℍ) : ((γ 1 0 : ℂ) * z + γ 1 1) ≠ 0 := by
  have h := UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) z
  simpa [UpperHalfPlane.denom] using h

theorem det_int (γ : SL(2, ℤ)) : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := γ.det_coe
  rwa [Matrix.det_fin_two] at this

theorem exists_generic : ∃ z : ℍ, Generic z := by
  have hr : 0 < √(√2) := Real.sqrt_pos.2 (Real.sqrt_pos.2 two_pos)
  refine ⟨⟨⟨0, √(√2)⟩, hr⟩, fun a b c h => ?_⟩
  have hz : ((⟨⟨0, √(√2)⟩, hr⟩ : ℍ) : ℂ) = ((√(√2) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hz] at h
  have hs : ((√(√2) : ℝ) : ℂ) ^ 2 = ((√2 : ℝ) : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  have h' : (((c : ℝ) - a * √2 : ℝ) : ℂ) + ((b * √(√2) : ℝ) : ℂ) * Complex.I = 0 := by
    push_cast
    linear_combination h - (a : ℂ) * hs * Complex.I ^ 2 - (a : ℂ) * ((√2 : ℝ) : ℂ) * Complex.I_sq
  have hre := congrArg Complex.re h'
  have him := congrArg Complex.im h'
  simp at hre him
  have hb : b = 0 := by
    first
    | exact him
    | exact him.resolve_right hr.ne'
  have ha : a = 0 := by
    by_contra ha
    have ha' : (a : ℝ) ≠ 0 := Int.cast_ne_zero.2 ha
    refine irrational_sqrt_two ⟨(c : ℚ) / a, ?_⟩
    push_cast
    rw [div_eq_iff ha']; linarith
  refine ⟨ha, hb, ?_⟩
  rw [ha] at hre
  simp at hre
  exact_mod_cast hre

variable {p : ℕ} [hp : Fact p.Prime]

theorem coe_way {k : ℕ} (hk : k < p) (z : ℍ) : ((rgen p k z : ℍ) : ℂ) = ((z : ℂ) + k) / p := by
  rw [rgen, if_neg hk.ne, RH.HeckeTau.coe_down]; push_cast; rfl

theorem coe_way_top (z : ℍ) : ((rgen p p z : ℍ) : ℂ) = p * z := by
  rw [rgen, if_pos rfl, RH.HeckeTau.coe_up]

/-- **At a generic shape the covers can be told apart**: no change of labels carries one of the `p + 1` into another. -/
theorem ways_apart {z : ℍ} (hz : Generic z) {j k : ℕ} (hj : j ≤ p) (hk : k ≤ p) (γ : SL(2, ℤ)) (h : γ • rgen p j z = rgen p k z) : j = k := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h1 := congrArg (fun w : ℍ => (w : ℂ)) h
  beta_reduce at h1
  rw [coe_act, div_eq_iff (den_ne γ _)] at h1
  have hd := det_int γ
  generalize γ 0 0 = a at h1 hd
  generalize γ 0 1 = b at h1 hd
  generalize γ 1 0 = c at h1 hd
  generalize γ 1 1 = d at h1 hd
  have p2 : ∀ u v : ℤ, u * v = 1 → ∀ w : ℤ, u ≠ p ^ 2 * w := fun u v huv w he => by
    have : (p : ℤ) ∣ 1 := ⟨p * w * v, by rw [← huv, he]; ring⟩
    have := Int.natCast_dvd_natCast.1 (by exact_mod_cast this : ((p : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ))
    exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
  rcases hj.lt_or_eq with hj | rfl <;> rcases hk.lt_or_eq with hk | rfl
  · rw [coe_way hj, coe_way hk] at h1
    field_simp at h1
    obtain ⟨e1, e2, e3⟩ := hz c (c * j + d * p + k * c - a * p) (k * (c * j + d * p) - p * (a * j + b * p)) (by
      push_cast; linear_combination -h1)
    subst e1
    have e2' : d = a := mul_right_cancel₀ hpZ (by linear_combination e2)
    subst e2'
    have e3' : (k : ℤ) * d = d * j + b * p := mul_right_cancel₀ hpZ (by linear_combination e3)
    have hdd : d * d = 1 := by linear_combination hd
    have hdvd : (p : ℤ) ∣ (k : ℤ) - j := ⟨d * b, by linear_combination d * e3' - ((k : ℤ) - j) * hdd⟩
    have hm : (j : ℤ) ≡ k [ZMOD p] := (Int.modEq_iff_dvd).2 hdvd
    exact Nat.ModEq.eq_of_lt_of_lt ((Int.natCast_modEq_iff).1 hm) hj hk
  · exfalso
    rw [coe_way hj, coe_way_top] at h1
    field_simp at h1
    obtain ⟨e1, e2, -⟩ := hz (k * c) (k * (c * j + d * k) - a) (-(a * j + b * k)) (by push_cast; linear_combination -h1)
    have hc : c = 0 := (mul_eq_zero.1 e1).resolve_left hpZ
    subst hc
    exact p2 a d (by linear_combination hd) d (by linear_combination -e2)
  · exfalso
    rw [coe_way hk, coe_way_top] at h1
    field_simp at h1
    obtain ⟨e1, e2, -⟩ := hz (j * c) (d + k * (j * c) - j * (j * a)) (k * d - j * b) (by push_cast; linear_combination -h1)
    have hc : c = 0 := (mul_eq_zero.1 e1).resolve_left hpZ
    subst hc
    exact p2 d a (by linear_combination hd) a (by linear_combination e2)
  · rfl

/-! ## 2. The weights -/

/-- The two moves that change the labels. -/
theorem generic_T {z : ℍ} (hz : Generic z) : Generic (ModularGroup.T • z) := fun a b c h => by
  have e : ((ModularGroup.T • z : ℍ) : ℂ) = z + 1 := by rw [coe_act]; simp [ModularGroup.T]
  rw [e] at h
  obtain ⟨h1, h2, h3⟩ := hz a (2 * a + b) (a + b + c) (by push_cast; linear_combination h)
  refine ⟨h1, by omega, by omega⟩

theorem coe_S (z : ℍ) : ((ModularGroup.S • z : ℍ) : ℂ) = -1 / z := by rw [coe_act]; simp [ModularGroup.S]

theorem generic_S {z : ℍ} (hz : Generic z) : Generic (ModularGroup.S • z) := fun a b c h => by
  have h0 : (z : ℂ) ≠ 0 := z.ne_zero
  rw [coe_S] at h
  field_simp at h
  obtain ⟨h1, h2, h3⟩ := hz c (-b) a (by push_cast; linear_combination h)
  exact ⟨h3, by omega, h1⟩

open Classical in
/-- The function that is one on the shapes of one torus, in all its labels, and zero elsewhere. -/
def mark (w z : ℍ) : ℂ := if ∃ γ : SL(2, ℤ), γ • w = z then 1 else 0

theorem mark_noLabels (w : ℍ) : NoLabels (mark w) := fun γ z => by
  have : (∃ δ : SL(2, ℤ), δ • w = γ • z) ↔ ∃ δ : SL(2, ℤ), δ • w = z :=
    ⟨fun ⟨δ, h⟩ => ⟨γ⁻¹ * δ, by rw [mul_smul, h, inv_smul_smul]⟩, fun ⟨δ, h⟩ => ⟨γ * δ, by rw [mul_smul, h]⟩⟩
  simp only [mark, this]

/-- The weighted sum over the covers reads off one weight. -/
theorem sum_mark (c : ℕ → ℂ) {z : ℍ} (hz : Generic z) {j : ℕ} (hj : j ≤ p) {w : ℍ} {δ : SL(2, ℤ)} (h : δ • w = rgen p j z) :
    ∑ k ∈ Finset.range (p + 1), c k * mark w (rgen p k z) = c j := by
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 (Nat.lt_succ_of_le hj))]
  · rw [mark, if_pos ⟨δ, h⟩, mul_one]
  · intro k hk hkj
    rw [mark, if_neg, mul_zero]
    rintro ⟨η, hη⟩
    refine hkj (ways_apart hz hj (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) (η * δ⁻¹) ?_).symm
    rw [mul_smul, ← h, inv_smul_smul, hη]

/-- **A rule that forgets the labels weighs the `p + 1` covers alike.** -/
theorem weights_equal {c : ℕ → ℂ} (h : ∀ f, NoLabels f → NoLabels fun z => ∑ k ∈ Finset.range (p + 1), c k * f (rgen p k z)) {k : ℕ} (hk : k ≤ p) : c k = c 0 := by
  obtain ⟨z, hz⟩ := exists_generic
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have move : ∀ (γ δ : SL(2, ℤ)), Generic (γ • z) → ∀ {i j : ℕ}, i ≤ p → j ≤ p → δ • rgen p j z = rgen p i (γ • z) → c i = c j := fun γ δ hg i j hi hj e => by
    have h1 := h _ (mark_noLabels (rgen p j z)) γ z
    beta_reduce at h1
    rwa [sum_mark c hg hi e, sum_mark c hz hj (δ := 1) (one_smul _ _)] at h1
  have step : ∀ k, k < p → c k = c 0 := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk1
      have hk0 : k < p := Nat.lt_of_succ_lt hk1
      rw [← ih hk0]
      refine (move ModularGroup.T 1 (generic_T hz) hk0.le hk1.le ?_).symm
      rw [one_smul]
      apply UpperHalfPlane.ext
      rw [coe_way hk1, coe_way hk0, coe_act]
      simp [ModularGroup.T]; ring
  rcases hk.lt_or_eq with hk | rfl
  · exact step k hk
  · refine move ModularGroup.S ModularGroup.S (generic_S hz) le_rfl (Nat.zero_le _) ?_
    apply UpperHalfPlane.ext
    have h0 : (z : ℂ) ≠ 0 := z.ne_zero
    rw [coe_S, coe_way hp.out.pos, coe_way_top, coe_S]
    push_cast; field_simp; simp [h0]

/-- **Hecke's sum is forced**: the only rules on the `p + 1` covers that forget the labels are the multiples of `T_p`. -/
theorem hecke_forced {c : ℕ → ℂ} (h : ∀ f, NoLabels f → NoLabels fun z => ∑ k ∈ Finset.range (p + 1), c k * f (rgen p k z)) (f : ℍ → ℂ) (z : ℍ) :
    ∑ k ∈ Finset.range (p + 1), c k * f (rgen p k z) = c 0 * heckeOp p f z := by
  rw [heckeOp_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk => by rw [weights_equal h (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

/-- A function of the shapes at `M` points that does not change when the labels are changed at all the points together. -/
def NoLabelsN {M : ℕ} (G : (Fin M → ℍ) → ℂ) : Prop := ∀ (γ : SL(2, ℤ)) (z : Fin M → ℍ), G (fun i => γ • z i) = G z

/-- **The same at any number of points** whose labels are changed together. -/
theorem hecke_forced_many {M : ℕ} (hM : 0 < M) {c : ℕ → ℂ}
    (h : ∀ G : (Fin M → ℍ) → ℂ, NoLabelsN G → NoLabelsN fun z => ∑ k ∈ Finset.range (p + 1), c k * G fun i => rgen p k (z i)) (G : (Fin M → ℍ) → ℂ) (z : Fin M → ℍ) :
    ∑ k ∈ Finset.range (p + 1), c k * G (fun i => rgen p k (z i)) = c 0 * heckeDiag p G z := by
  have h1 : ∀ f, NoLabels f → NoLabels fun z => ∑ k ∈ Finset.range (p + 1), c k * f (rgen p k z) := fun f hf γ w =>
    h (fun z => f (z ⟨0, hM⟩)) (fun γ z => hf γ _) γ fun _ => w
  rw [heckeDiag_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk => by rw [weights_equal h1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]

/-! ## 3. On the universes of Gowdy, and on the quantised lattice -/

open RH.GravityLaw.HoleLattice (degP degQ deg_isGowdySolution gowdyPt_deg zoom)
open RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.HeckeUnfolded

/-- The fields of the cover number `k` of the `p + 1` covers of degree `p`. -/
def wayP (p : ℕ) (P : Coord 2 → ℝ) (k : ℕ) : Coord 2 → ℝ := if k = p then degP P p 1 else degP P 1 p
/-- The second field. -/
def wayQ (p : ℕ) (Q : Coord 2 → ℝ) (k : ℕ) : Coord 2 → ℝ := if k = p then degQ Q p 1 0 else degQ Q 1 p (k : ℝ)

/-- The shape of a cover is one of the `p + 1` points of Hecke at the shape of the universe, `log p` later. -/
theorem shape_way (P Q : Coord 2 → ℝ) (k : ℕ) (r : Coord 2) :
    gowdyPt (wayP p P k) (wayQ p Q k) r = rgen p k (gowdyPt P Q (zoom (Real.log p) r)) := by
  rw [wayP, wayQ, rgen]
  split_ifs with h
  · refine UpperHalfPlane.ext ?_
    rw [gowdyPt_deg P Q hp.out.pos one_pos, RH.HeckeTau.coe_up]
    simp
  · refine UpperHalfPlane.ext ?_
    rw [gowdyPt_deg P Q one_pos hp.out.pos, RH.HeckeTau.coe_down]
    simp

/-- Every cover is again a universe of Gowdy, `log p` earlier and on a circle `p` times as long. -/
theorem way_isGowdySolution {P Q : Coord 2 → ℝ} {T0 l : ℝ} (h : Gowdy.IsGowdySolution P Q T0 l) (k : ℕ) :
    Gowdy.IsGowdySolution (wayP p P k) (wayQ p Q k) (T0 - Real.log p) (p * l) := by
  rw [wayP, wayQ]
  split_ifs
  · simpa using deg_isGowdySolution h hp.out.pos one_pos 0
  · simpa using deg_isGowdySolution h one_pos hp.out.pos (k : ℝ)

/-- **Gravity forces Hecke's sum.** At every prime `p`, for the one step `log p` of the clock:
* the light cones of gravity narrow by `p`;
* each of the `p + 1` covers of a Gowdy universe is a Gowdy universe;
* whatever weights are put on them, if the rule does not depend on the labels of the torus, then the weighted sum of any function `G` of the shapes at any number of points over the covers is one number times `T_p G` at the universe `log p` later;
* and the quantised lattice whose points are relabelled together has a unitary evolution with which `T_p` commutes at all times. -/
theorem gravity_forces_hecke :
    (∀ τ σ, GowdyField.cone (τ + Real.log p) (σ + Real.log p) = GowdyField.cone τ σ / p) ∧
    (∀ {P Q : Coord 2 → ℝ} {T0 l : ℝ}, Gowdy.IsGowdySolution P Q T0 l → ∀ k, Gowdy.IsGowdySolution (wayP p P k) (wayQ p Q k) (T0 - Real.log p) (p * l)) ∧
    (∀ {M : ℕ}, 0 < M → ∀ c : ℕ → ℂ,
      (∀ G : (Fin M → ℍ) → ℂ, NoLabelsN G → NoLabelsN fun z => ∑ k ∈ Finset.range (p + 1), c k * G fun i => rgen p k (z i)) →
      ∀ (G : (Fin M → ℍ) → ℂ) (P Q : Coord 2 → ℝ) (r : Fin M → Coord 2),
        ∑ k ∈ Finset.range (p + 1), c k * G (fun i => gowdyPt (wayP p P k) (wayQ p Q k) (r i)) = c 0 * heckeDiag p G fun i => gowdyPt P Q (zoom (Real.log p) (r i))) ∧
    (∀ {Z : ℝ → ℕ → ℝ} {ħ L : ℝ} (n : ℕ), 0 < ħ * Z ħ n → 0 < L → ∃ V, IsUnfoldedFlow L (gRen Z ħ) (cCl ħ) n V ∧
      ∀ (τ σ : ℝ) (x : HU n), heckeU p n (V τ σ x) = V τ σ (heckeU p n x)) := by
  refine ⟨cone_step (Nat.cast_pos.2 hp.out.pos), fun h k => way_isGowdySolution h k, fun hM c h G P Q r => ?_, fun n hn hL => ?_⟩
  · simp only [shape_way]
    exact hecke_forced_many hM h G _
  · obtain ⟨V, h1, h2⟩ := exists_hecke_gowdyFlow n hn hL
    exact ⟨V, h1, h2 p⟩

end RH.LatticeWork

#print axioms RH.LatticeWork.exists_generic
#print axioms RH.LatticeWork.ways_apart
#print axioms RH.LatticeWork.weights_equal
#print axioms RH.LatticeWork.hecke_forced
#print axioms RH.LatticeWork.hecke_forced_many
#print axioms RH.LatticeWork.shape_way
#print axioms RH.LatticeWork.gravity_forces_hecke
