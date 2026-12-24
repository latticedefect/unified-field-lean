import Vendor.Whole.Dec23.RotorGap.SmallBox
import Vendor.Whole.Dec23.RotorLeeYang.RotorDecayProof

/-!
# The gap of two-dimensional rotors at zero field

Rotors with `m + 2` components on the torus `(ℤ/L)²`, coupled between nearest neighbours by `β` (`torusJ`), at zero field. `torusDist` is
the sum of the distances of the two coordinates on the circle `ℤ/L`.

* `RotorGap2D m`: for every `β ≥ 0` there are `A, μ > 0` such that for every `L` and all sites the two-point function is at most
  `A e^{-μ d}`, `d` the distance.
* `rotorDecayAt_of_smallBox`: `SmallBox m β` gives the decay at `β`; `rotorDecayAt_high`: so it holds for `β ≤ 1/162`, for every number
  of components, two included.
* **`rotorGap2D`**: `RotorGap2D (k + 1)`: every number of components from three on, every `β`.
* `rotorGap2D_ddlogZ`: the same for the truncated correlations `ddlogZ` of `RH.RotorLeeYang` at zero field.
* `plane_decay`: the same for every finite set of sites of `ℤ²` with free boundary and couplings in `[0, β]` between neighbours.

Why it is here: `RH.RotorLeeYang.rotorDecay` is the decay in a field with positive real part, on every graph; this is the decay with no
field, which holds in two dimensions for three components or more.
-/

set_option autoImplicit false

namespace RH.RotorGap

open RH.RotorLeeYang

/-! ## The torus -/

/-- Nearest neighbours on the torus. -/
def TorusAdj (L : ℕ) (x y : ZMod L × ZMod L) : Prop :=
  (y.1 = x.1 ∧ (y.2 = x.2 + 1 ∨ x.2 = y.2 + 1)) ∨ (y.2 = x.2 ∧ (y.1 = x.1 + 1 ∨ x.1 = y.1 + 1))

instance (L : ℕ) (x y : ZMod L × ZMod L) : Decidable (TorusAdj L x y) := by unfold TorusAdj; infer_instance

/-- The coupling `β` between nearest neighbours of the torus. -/
noncomputable def torusJ (L : ℕ) (β : ℝ) (x y : ZMod L × ZMod L) : ℝ := if TorusAdj L x y then β else 0

/-- The coordinates of `y` seen from `x`. -/
def torusPos (L : ℕ) (x y : ZMod L × ZMod L) : ℤ × ℤ := ((y.1 - x.1).valMinAbs, (y.2 - x.2).valMinAbs)

/-- The distance on the torus: the sum of the distances of the two coordinates. -/
def torusDist (L : ℕ) (x y : ZMod L × ZMod L) : ℤ := |(y.1 - x.1).valMinAbs| + |(y.2 - x.2).valMinAbs|

/-- Exponential decay of the two-point function of rotors with `m + 2` components at the coupling `β`, at zero field, uniformly in the
side `L` of the torus. -/
def RotorDecayAt (m : ℕ) (β : ℝ) : Prop :=
  ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (L : ℕ) [NeZero L] (x y : ZMod L × ZMod L), |twoPt m (torusJ L β) x y| ≤ A * Real.exp (-μ * torusDist L x y)

/-- **The gap of two-dimensional rotors with `m + 2` components at zero field**: at every coupling `β ≥ 0`, exponential decay of the
two-point function, with constants that do not depend on the side of the torus. -/
def RotorGap2D (m : ℕ) : Prop := ∀ β : ℝ, 0 ≤ β → RotorDecayAt m β

theorem TorusAdj.symm {L : ℕ} {x y : ZMod L × ZMod L} (h : TorusAdj L x y) : TorusAdj L y x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1.symm, h2.symm⟩
  · exact Or.inr ⟨h1.symm, h2.symm⟩

theorem torusJ_nonneg (L : ℕ) {β : ℝ} (hβ : 0 ≤ β) (x y : ZMod L × ZMod L) : 0 ≤ torusJ L β x y := by
  unfold torusJ; split_ifs; exacts [hβ, le_rfl]

theorem torusJ_symm (L : ℕ) (β : ℝ) (x y : ZMod L × ZMod L) : torusJ L β x y = torusJ L β y x := by
  unfold torusJ
  by_cases h : TorusAdj L x y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun h' => h h'.symm]

/-- A step of one on the circle is a step of one in the coordinate, away from the antipode. -/
theorem valMinAbs_step {L : ℕ} [NeZero L] {n : ℕ} (hL : 2 * (n + 1) < L) {a b : ZMod L} (ha : |a.valMinAbs| ≤ n)
    (h : b = a ∨ b = a + 1 ∨ a = b + 1) : |a.valMinAbs - b.valMinAbs| ≤ 1 := by
  rw [abs_le] at ha
  have key : ∀ δ : ℤ, |δ| ≤ 1 → b = a + (δ : ZMod L) → |a.valMinAbs - b.valMinAbs| ≤ 1 := by
    intro δ hδ hb
    have h1 : b.valMinAbs = a.valMinAbs + δ := by
      rw [ZMod.valMinAbs_spec]
      rw [abs_le] at hδ
      refine ⟨by push_cast; exact hb, ?_, ?_⟩
      · have : (2 * (n + 1) : ℤ) < L := by exact_mod_cast hL
        linarith [ha.1, hδ.1]
      · have : (2 * (n + 1) : ℤ) < L := by exact_mod_cast hL
        linarith [ha.2, hδ.2]
    rw [h1, show a.valMinAbs - (a.valMinAbs + δ) = -δ by ring, abs_neg]; exact hδ
  rcases h with h | h | h
  · exact key 0 (by simp) (by simp [h])
  · exact key 1 (by simp) (by simp [h])
  · exact key (-1) (by simp) (by rw [h]; push_cast; ring)

/-- Around each site a large torus is a piece of the square lattice. -/
theorem torus_loc {L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hL : 2 * (n + 1) < L) (x : ZMod L × ZMod L) :
    Loc (torusJ L β) β (torusPos L x) (n + 1) := by
  refine ⟨fun y z h => ?_, torusJ_symm L β, torusJ_nonneg L hβ, fun y z => ?_, fun y hy z _ hJ => ?_⟩
  · have h1 := ZMod.injective_valMinAbs (Prod.ext_iff.1 h).1
    have h2 := ZMod.injective_valMinAbs (Prod.ext_iff.1 h).2
    exact Prod.ext (sub_left_injective h1) (sub_left_injective h2)
  · unfold torusJ; split_ifs; exacts [le_rfl, hβ]
  · have hadj : TorusAdj L y z := by
      by_contra hc
      exact hJ (if_neg hc)
    push_cast at hy
    have hm : max |(y.1 - x.1).valMinAbs| |(y.2 - x.2).valMinAbs| < (n : ℤ) + 1 := hy
    have h1 : |(y.1 - x.1).valMinAbs| ≤ n := by have := le_max_left |(y.1 - x.1).valMinAbs| |(y.2 - x.2).valMinAbs|; omega
    have h2 : |(y.2 - x.2).valMinAbs| ≤ n := by have := le_max_right |(y.1 - x.1).valMinAbs| |(y.2 - x.2).valMinAbs|; omega
    rcases hadj with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ⟨valMinAbs_step hL h1 (Or.inl (by rw [e1])), valMinAbs_step hL h2 (by
        rcases e2 with e2 | e2
        · right; left; rw [e2]; ring
        · right; right; rw [e2]; ring)⟩
    · exact ⟨valMinAbs_step hL h1 (by
        rcases e2 with e2 | e2
        · right; left; rw [e2]; ring
        · right; right; rw [e2]; ring), valMinAbs_step hL h2 (Or.inl (by rw [e1]))⟩

theorem torus_tri (L : ℕ) (x c y : ZMod L × ZMod L) : rad (torusPos L x) y ≤ rad (torusPos L x) c + rad (torusPos L c) y := by
  have h : ∀ a b d : ZMod L, |(d - a).valMinAbs| ≤ |(b - a).valMinAbs| + |(d - b).valMinAbs| := by
    intro a b d
    have h1 := ZMod.natAbs_valMinAbs_add_le (b - a) (d - b)
    rw [show b - a + (d - b) = d - a by ring] at h1
    have h2 := abs_add_le (b - a).valMinAbs (d - b).valMinAbs
    rw [Int.abs_eq_natAbs] at h2 ⊢
    omega
  have h1 := h x.1 c.1 y.1
  have h2 := h x.2 c.2 y.2
  unfold rad torusPos
  refine max_le ?_ ?_
  · exact h1.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact h2.trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem torusDist_le (L : ℕ) (x y : ZMod L × ZMod L) : torusDist L x y ≤ 2 * rad (torusPos L x) y := by
  have h1 := le_max_left |(y.1 - x.1).valMinAbs| |(y.2 - x.2).valMinAbs|
  have h2 := le_max_right |(y.1 - x.1).valMinAbs| |(y.2 - x.2).valMinAbs|
  change |(y.1 - x.1).valMinAbs| + |(y.2 - x.2).valMinAbs| ≤ 2 * max |(y.1 - x.1).valMinAbs| |(y.2 - x.2).valMinAbs|
  omega

/-- **One box gives the decay on every torus.** -/
theorem rotorDecayAt_of_smallBox {m : ℕ} {β : ℝ} (hβ : 0 ≤ β) (H : SmallBox m β) : RotorDecayAt m β := by
  obtain ⟨n, μ, hn, hμ, hμn, h⟩ := decay_of_smallBox hβ H
  refine ⟨2 * (m + 2), μ / 2, by positivity, by positivity, fun L _ x y => ?_⟩
  have hdist : (torusDist L x y : ℝ) ≤ 2 * rad (torusPos L x) y := by exact_mod_cast torusDist_le L x y
  have hexp : Real.exp (-μ * rad (torusPos L x) y) ≤ Real.exp (-(μ / 2) * torusDist L x y) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hdist (div_pos hμ two_pos).le
    linarith
  by_cases hL : 2 * (n + 1) < L
  · have h1 := h (ZMod L × ZMod L) (torusJ L β) (torusPos L) (torus_loc hβ hL) (fun x => by simp [torusPos]) (torus_tri L) x y
    rw [abs_of_nonneg h1.1]
    exact h1.2.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  · -- a small torus
    have hr : rad (torusPos L x) y ≤ n + 1 := by
      have h1 := ZMod.natAbs_valMinAbs_le (y.1 - x.1)
      have h2 := ZMod.natAbs_valMinAbs_le (y.2 - x.2)
      unfold rad torusPos
      refine max_le ?_ ?_ <;> rw [Int.abs_eq_natAbs] <;> omega
    have hr' : (rad (torusPos L x) y : ℝ) ≤ n + 1 := by exact_mod_cast hr
    have h1 : (1 : ℝ) / 2 ≤ Real.exp (-μ * rad (torusPos L x) y) := by
      have e : (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log two_pos]; norm_num
      rw [e, ← hμn]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hr' hμ.le
      linarith
    refine (abs_twoPt_le_one _ x y).trans ?_
    have h2 := h1.trans hexp
    have h3 : (2 : ℝ) ≤ 2 * (m + 2) := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    nlinarith

/-- **High temperature**: the decay at `β ≤ 1/162`, for every number of components, two included. -/
theorem rotorDecayAt_high (m : ℕ) {β : ℝ} (hβ : 0 ≤ β) (h1 : β ≤ 1 / 162) : RotorDecayAt m β := rotorDecayAt_of_smallBox hβ (smallBox_high m h1)

/-- **The gap of two-dimensional rotors at zero field, for three components or more**: at every coupling `β ≥ 0` the two-point function on
the torus `(ℤ/L)²` is at most `A e^{-μ d}`, with `A, μ > 0` that do not depend on `L`. -/
theorem rotorGap2D (k : ℕ) : RotorGap2D (k + 1) := fun _ hβ => rotorDecayAt_of_smallBox hβ (smallBox k hβ)

/-! ## The truncated correlations -/

/-- Two different components are uncorrelated at zero field, for three components or more. -/
theorem ev_comp_ne {k : ℕ} {V : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ) {i j : Fin (k + 1 + 2)} (hij : i ≠ j) (x y : V) :
    ev (m := k + 1) J 0 (fun s => comp i (s x) * comp j (s y)) = 0 := by
  obtain ⟨l, hl⟩ : ∃ l, l ∉ ({i, j} : Finset (Fin (k + 1 + 2))) := by
    by_contra hc
    push_neg at hc
    have h1 : (Finset.univ : Finset (Fin (k + 1 + 2))).card ≤ ({i, j} : Finset (Fin (k + 1 + 2))).card := Finset.card_le_card fun l _ => hc l
    have h2 := Finset.card_le_two (a := i) (b := j)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
  have h := ev_twist (Ne.symm hl.1) J Real.pi (continuous_prod i j x y)
  have e : (fun s : V → Rotor (k + 1) => comp i (twist (Ne.symm hl.1) (fun _ => 1) Real.pi s x) * comp j (twist (Ne.symm hl.1) (fun _ => 1) Real.pi s y))
      = fun s => (-1) * (comp i (s x) * comp j (s y)) := by
    funext s
    simp only [twist, mul_one, comp_turn, if_true, if_neg hij.symm, if_neg (Ne.symm hl.1), if_neg (Ne.symm hl.2), Real.cos_pi, Real.sin_pi]; ring
  rw [e, ev_const_mul] at h
  linarith

/-- The truncated correlation at zero field, in terms of the two-point function. -/
theorem norm_ddlogZ_le {k : ℕ} {V : Type} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (x y : V) (i j : Fin (k + 1 + 2)) :
    ‖ddlogZ J (fun _ _ => 0) x i y j‖ ≤ |twoPt (k + 1) J x y| := by
  have e0 : (fun (_ : V) (_ : Fin (k + 1 + 2)) => (0 : ℂ)) = fun _ l => if l = 0 then ((0 : ℝ) : ℂ) else 0 := by funext _ l; simp
  rw [e0, ddlogZ_eq, deriv_cM_real, Complex.norm_real, Real.norm_eq_abs, covR, ev_comp, zero_div, zero_mul, sub_zero]
  by_cases hij : i = j
  · subst hij
    rw [ev_comp_eq, twoPt, ev_dotR, mul_div_assoc, abs_mul]
    refine le_mul_of_one_le_left (abs_nonneg _) ?_
    rw [abs_of_nonneg (by positivity)]
    push_cast
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  · rw [ev_comp_ne J hij, zero_div, abs_zero]; exact abs_nonneg _

/-- **The gap in the form of `RotorDecay`, at zero field**: the second derivatives of `log rotorZ` in the fields at `x` and `y`, at zero field,
decay exponentially in the distance on the torus, for three components or more and every `β ≥ 0`, uniformly in `L`. -/
theorem rotorGap2D_ddlogZ (k : ℕ) {β : ℝ} (hβ : 0 ≤ β) : ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (L : ℕ) [NeZero L] (x y : ZMod L × ZMod L)
    (i j : Fin (k + 1 + 2)), ‖ddlogZ (torusJ L β) (fun _ _ => 0) x i y j‖ ≤ A * Real.exp (-μ * torusDist L x y) := by
  obtain ⟨A, μ, hA, hμ, h⟩ := rotorGap2D k β hβ
  exact ⟨A, μ, hA, hμ, fun L _ x y i j => (norm_ddlogZ_le _ x y i j).trans (h L x y)⟩

/-! ## Free boundary -/

/-- **The decay with free boundary**: for three components or more and every `β ≥ 0` there are `A, μ > 0` such that for every finite set of
sites of `ℤ²` (`q` their positions) and all symmetric couplings in `[0, β]` between nearest neighbours,
`0 ≤ ⟨s x · s y⟩ ≤ A e^{-μ |q y - q x|}`. -/
theorem plane_decay (k : ℕ) {β : ℝ} (hβ : 0 ≤ β) : ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (q : V → ℤ × ℤ)
    (J : V → V → ℝ), Function.Injective q → (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y ∧ J x y ≤ β) →
      (∀ x y, x ≠ y → J x y ≠ 0 → |(q x).1 - (q y).1| + |(q x).2 - (q y).2| = 1) → ∀ x y,
        0 ≤ twoPt (k + 1) J x y ∧ twoPt (k + 1) J x y ≤ A * Real.exp (-μ * max |(q y).1 - (q x).1| |(q y).2 - (q x).2| : ℝ) := by
  obtain ⟨n, μ, _, hμ, _, h⟩ := decay_of_smallBox hβ (smallBox k hβ)
  refine ⟨2 * ((k + 1 : ℕ) + 2), μ, by positivity, hμ, fun V _ _ q J hq hs hJ hn x y => ?_⟩
  have h1 := h V J (fun x y => ((q y).1 - (q x).1, (q y).2 - (q x).2)) (fun x => ⟨fun y z hyz => hq (by
      have h1 := (Prod.ext_iff.1 hyz).1
      have h2 := (Prod.ext_iff.1 hyz).2
      simp only at h1 h2
      exact Prod.ext (by omega) (by omega)), hs, fun x y => (hJ x y).1, fun x y => (hJ x y).2, fun u _ v huv hJuv => by
      have h1 := hn u v huv hJuv
      have h2 := abs_nonneg ((q u).1 - (q v).1)
      have h3 := abs_nonneg ((q u).2 - (q v).2)
      simp only
      rw [show (q u).1 - (q x).1 - ((q v).1 - (q x).1) = (q u).1 - (q v).1 by ring, show (q u).2 - (q x).2 - ((q v).2 - (q x).2) = (q u).2 - (q v).2 by ring]
      constructor <;> omega⟩) (fun x => by simp) (fun x c y => by
      simp only [rad]
      refine max_le ?_ ?_
      · have := abs_add_le ((q c).1 - (q x).1) ((q y).1 - (q c).1)
        rw [show (q c).1 - (q x).1 + ((q y).1 - (q c).1) = (q y).1 - (q x).1 by ring] at this
        exact this.trans (add_le_add (le_max_left _ _) (le_max_left _ _))
      · have := abs_add_le ((q c).2 - (q x).2) ((q y).2 - (q c).2)
        rw [show (q c).2 - (q x).2 + ((q y).2 - (q c).2) = (q y).2 - (q x).2 by ring] at this
        exact this.trans (add_le_add (le_max_right _ _) (le_max_right _ _))) x y
  refine ⟨h1.1, h1.2.trans (le_of_eq ?_)⟩
  simp only [rad]

end RH.RotorGap
