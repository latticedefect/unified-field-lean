import Vendor.Whole.Dec25.AbcStacking.ColourFlip
import Vendor.Whole.Dec25.AbcStacking.Stacking
import Vendor.Whole.Dec25.HoleComplexTime.PenroseMean
import Vendor.Whole.Dec18.TurokCmHartnollMp.E8ThetaModular

/-!
# A spinning hole and an uneven universe are the sum over four coloured crystals

Tom, 2026-12-25: "3 is color … 111 is time and there we have likely our codes", "Push, keep chasing".

`ColourFlip.lean` put the three colours at a hole's complex time and said that the hole and the crystal share only the variable `y`. They share a function. Four close-packed crystals whose colours are glued by the
tetracode have the sum over states `fourSum y = ∑ e^{−πy|v|²}`; a hole has its mass, its spin and its scale; a closed universe has the unevenness of its three faces.

* **`glue_bijOn`**: the vectors of `E₈` are, one for one, the states of four crystals whose colours are a word of the tetracode (`RH.ColourGlue.roots_states` had it for the roots).
  `states_sum`: so `fourSum` is the sum over those states, and **`crystals_are_E8`**: it is the theta function of `E₈` at `iy`, `½(θ₂⁸ + θ₃⁸ + θ₄⁸)`.
* **`hole_is_four_crystals`**: for a hole of mass `M`, spin `a` and time `y`, `M⁴ − M²a² + a⁴ = c⁴ · fourSum y`, with the scale `c` the arithmetic–geometric mean of `M` and `√(M² − a²)`, the mean over the ergosurface
  (`RH.HoleComplexTime.ergo_mean`). **`every_hole_is_four_crystals`**: every hole has one such time, and the left side is `M⁴ − (aD)²`, `D = √(M² − a²)`: the spin and the gap enter only by their product.
* **`universe_is_four_crystals`**: for a closed universe with the faces `p > q > r`, whose hole has the time `y`, the height `|F|²` of the stacking peak `F = p + ωq + ω²r` (`RH.AbcStacking.factor`) is `c⁴ · fourSum y`.
  **`theta_universe_crystals`**, `modular_universe_crystals`: for the universe of the theta functions the unevenness `e₄` is `fourSum` itself, and for the modular ones it is `(m/T²)² fourSum` at their height.
* `golay_minus_cube`: the sum over twelve crystals glued by the Golay code is the cube of the sum over four less `24 b³(a³ − b³)³`, `a`, `b` the shares of no colour and of a colour.

**Triviality check.** The pieces are known: `E₈` from the tetracode, its theta function `E₄`, and `E₄ = θ₃⁸ − θ₃⁴θ₂⁴ + θ₂⁸`. What is new is that the third is a statement about a Kerr hole, by `DoublingHole.lean`, and
about a universe, by `UniverseCurve.lean`, so that the layers `ABC` of the universe's three faces and the layers `ABC` of the crystal, which had the same name, have the same number.

What is not here: a reason why a hole should count the states of a crystal; the left side is a polynomial in `M` and `a` whose only other meaning in the tree is the unevenness of the universe. The term `24 b³(a³ − b³)³` is
`648 Δ`, the square of the universe's handedness up to a factor: tested with numbers, not proved.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ColourStack

open RH.ColourGlue RH.GluedGenus RH.HoleComplexTime RH.HalphenFlow RH.GaussMean SPPort
open scoped Real

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] ZMod.decidableEq

/-! ## 1. The states of four crystals are the vectors of `E₈` -/

theorem word_pairing {x : Fin 8 → ℤ} (hx : InE8Dbl x) : word (pairing x) ∈ tetracode := by
  have e : word (pairing x) = fun i => slot i x := funext fun i => pairing_slot hx i
  rw [e]
  exact slots_mem x

/-- **The vectors of `E₈` are the states of four crystals glued by the tetracode.** -/
theorem glue_bijOn : Set.BijOn pairing {x | InE8Dbl x} {z | word z ∈ tetracode} := by
  refine ⟨fun x hx => word_pairing hx, fun x hx y hy hxy => ?_, fun d hd => ?_⟩
  · have hp : ∀ i a, ∑ k, x k * colourRoot i a k = ∑ k, y k * colourRoot i a k := fun i a => by
      have e := congrFun hxy i
      have e1 := pairing_spec hx i
      have e2 := pairing_spec hy i
      rw [e] at e1
      fin_cases a
      · exact e1.1.trans e2.1.symm
      · exact e1.2.trans e2.2.symm
    have e00 := hp 0 0; have e01 := hp 0 1; have e10 := hp 1 0; have e11 := hp 1 1
    have e20 := hp 2 0; have e21 := hp 2 1; have e30 := hp 3 0; have e31 := hp 3 1
    simp [colourRoot, Fin.sum_univ_eight] at e00 e01 e10 e11 e20 e21 e30 e31
    funext k
    fin_cases k <;> simp <;> omega
  · let y : Fin 8 → ℚ := fun k => ∑ i, ((2 * (d i).1 + (d i).2 : ℚ) / 3 * colourRoot i 0 k + ((d i).1 + 2 * (d i).2 : ℚ) / 3 * colourRoot i 1 k)
    have hy : ∀ i a, ∑ k, y k * colourRoot i a k = 4 * (((![(d i).1, (d i).2] : Fin 2 → ℤ) a : ℤ) : ℚ) := fun i a => by
      simp only [y, Fin.sum_univ_eight, Fin.sum_univ_four]
      fin_cases i <;> fin_cases a <;> simp [colourRoot] <;> ring
    obtain ⟨x, hE, hx⟩ := (e8_glue y).2 ⟨fun i => ![(d i).1, (d i).2], hy, hd⟩
    refine ⟨x, hE, funext fun i => ?_⟩
    have h1 := pairing_spec hE i
    have h2 := hy i 0
    have h4 := hy i 1
    simp only [← hx] at h2 h4
    have h5 : ∑ k, x k * colourRoot i 0 k = 4 * (d i).1 := by exact_mod_cast h2
    have h6 : ∑ k, x k * colourRoot i 1 k = 4 * (d i).2 := by exact_mod_cast h4
    exact Prod.ext (by linarith [h1.1]) (by linarith [h1.2])

theorem prod_cons {X : Type*} {n : ℕ} (f : Fin (n + 1) → X → ℝ) (p : X × (Fin n → X)) :
    ∏ i, f i (Fin.consEquiv (fun _ : Fin (n + 1) => X) p i) = f 0 p.1 * ∏ i, f i.succ (p.2 i) := by
  rw [Fin.prod_univ_succ]
  rfl

theorem prod_nn {n : ℕ} (g : Fin n → ℝ) (h : ∀ i, 0 ≤ g i) : 0 ≤ ∏ i, g i := Finset.prod_nonneg fun i _ => h i

theorem hasSum_cons {X : Type*} {n : ℕ} (f : X → ℝ) (g : (Fin n → X) → ℝ) {b : ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ z, 0 ≤ g z) (hs : Summable f) (h1 : HasSum g b) :
    HasSum (fun p : X × (Fin n → X) => f p.1 * g p.2) ((∑' x, f x) * b) :=
  hs.hasSum.mul h1 (hs.mul_of_nonneg h1.summable hf hg)

theorem hasSum_step {X : Type*} {n : ℕ} (f : X → ℝ) (g : Fin n → X → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ i x, 0 ≤ g i x) (hs : Summable f)
    (h1 : HasSum (fun z : Fin n → X => ∏ i, g i (z i)) (∏ i, ∑' x, g i x)) :
    HasSum (fun p : X × (Fin n → X) => f p.1 * ∏ i, g i (p.2 i)) ((∑' x, f x) * ∏ i, ∑' x, g i x) :=
  hasSum_cons f (fun z => ∏ i, g i (z i)) hf (fun z => prod_nn _ fun i => hg i (z i)) hs h1

theorem hasSum_split {X : Type*} {n : ℕ} (f : Fin (n + 1) → X → ℝ)
    (h : HasSum (fun p : X × (Fin n → X) => f 0 p.1 * ∏ i, f i.succ (p.2 i)) ((∑' x, f 0 x) * ∏ i : Fin n, ∑' x, f i.succ x)) :
    HasSum (fun z : Fin (n + 1) → X => ∏ i, f i (z i)) (∏ i, ∑' x, f i x) := by
  rw [Fin.prod_univ_succ, ← (Fin.consEquiv (fun _ : Fin (n + 1) => X)).hasSum_iff]
  exact h.congr_fun fun p => prod_cons f p

/-- A product of sums is the sum over the choices. -/
theorem hasSum_prod_pi {X : Type*} {n : ℕ} (f : Fin n → X → ℝ) (h0 : ∀ i x, 0 ≤ f i x) (hs : ∀ i, Summable (f i)) :
    HasSum (fun z : Fin n → X => ∏ i, f i (z i)) (∏ i, ∑' x, f i x) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_unique (fun _ : Fin 0 → X => (1 : ℝ))
  | succ n ih => exact hasSum_split f (hasSum_step (f 0) (fun i => f i.succ) (h0 0) (fun i => h0 i.succ) (hs 0) (ih _ (fun i => h0 i.succ) fun i => hs i.succ))

/-- The states with the colours `w`. -/
theorem word_sum {y : ℝ} (hy : 0 < y) (w : Fin 4 → ZMod 3) :
    HasSum (fun z : Fin 4 → ℤ × ℤ => if word z = w then ∏ i, heat y (z i) else 0) (∏ i, share (w i) y) := by
  have h0 : ∀ (i : Fin 4) (z : ℤ × ℤ), 0 ≤ (if tint z = w i then heat y z else 0) := fun i z => by
    split_ifs
    · exact (heat_pos y z).le
    · exact le_rfl
  have h1 := hasSum_prod_pi (fun (i : Fin 4) (z : ℤ × ℤ) => if tint z = w i then heat y z else 0) h0 fun i => summable_share hy (w i)
  have e : (fun z : Fin 4 → ℤ × ℤ => if word z = w then ∏ i, heat y (z i) else 0) = fun z => ∏ i, if tint (z i) = w i then heat y (z i) else 0 := by
    funext z
    rw [Finset.prod_ite_zero]
    have k : (∀ i ∈ Finset.univ, tint (z i) = w i) ↔ word z = w := ⟨fun k => funext fun i => k i (Finset.mem_univ i), fun k i _ => congrFun k i⟩
    simp only [k]
  rw [e]
  unfold share
  exact h1

/-- **`fourSum` is the sum over the states of the four crystals.** -/
theorem states_sum {y : ℝ} (hy : 0 < y) : HasSum (fun z : Fin 4 → ℤ × ℤ => if word z ∈ tetracode then ∏ i, heat y (z i) else 0) (fourSum y) := by
  have h2 := hasSum_sum (s := (Finset.univ : Finset (ZMod 3 × ZMod 3))) fun p _ => word_sum hy (RH.ColourGlue.word p.1 p.2)
  refine h2.congr_fun fun z => ?_
  by_cases hz : word z ∈ tetracode
  · rw [if_pos hz, Finset.sum_eq_single (word z 0, word z 1)]
    · rw [if_pos (eq_word hz)]
    · intro p _ hp
      refine if_neg fun k => hp ?_
      rw [k]
      rfl
    · intro k
      exact absurd (Finset.mem_univ _) k
  · rw [if_neg hz]
    refine (Finset.sum_eq_zero fun p _ => if_neg fun k => hz ?_).symm
    rw [k]
    exact word_mem _ _

theorem heat_prod {x : Fin 8 → ℤ} (hx : InE8Dbl x) (y : ℝ) : ∏ i, heat y (pairing x i) = Real.exp (-(π * y * (∑ k, x k ^ 2 : ℤ) / 4)) := by
  have h : (3 : ℝ) * (∑ k, x k ^ 2 : ℤ) = 8 * (∑ i, quad (pairing x i) : ℤ) := by exact_mod_cast norm_pairing hx
  unfold heat
  rw [← Real.exp_sum, ← Finset.mul_sum]
  congr 1
  push_cast at h ⊢
  linear_combination (π * y / 12) * h

/-- **The sum over four crystals is the theta function of `E₈`.** -/
theorem crystals_are_E8 {y : ℝ} (hy : 0 < y) : ((fourSum y : ℝ) : ℂ) = RH.E8Modular.thE8 (Complex.I * y) := by
  have hτ : 0 < (Complex.I * (y : ℂ)).im := by simpa using hy
  have h1 := RH.E8Modular.hasSum_e8Term hτ
  have h2 : HasSum (fun z : {z : Fin 4 → ℤ × ℤ | word z ∈ tetracode} => ∏ i, heat y (z.1 i)) (fourSum y) := by
    have e := (hasSum_subtype_iff_indicator (f := fun z : Fin 4 → ℤ × ℤ => ∏ i, heat y (z i)) (s := {z | word z ∈ tetracode}) (a := fourSum y)).2 ?_
    · exact e
    · refine (states_sum hy).congr_fun fun z => ?_
      rw [Set.indicator_apply]
      rfl
  have h3 := (glue_bijOn.equiv pairing).hasSum_iff.2 h2
  have h4 : HasSum (fun x : Fin 8 → ℤ => if InE8Dbl x then ∏ i, heat y (pairing x i) else 0) (fourSum y) := by
    have e := (hasSum_subtype_iff_indicator (f := fun x : Fin 8 → ℤ => ∏ i, heat y (pairing x i)) (s := {x | InE8Dbl x}) (a := fourSum y)).1 h3
    refine e.congr_fun fun x => ?_
    rw [Set.indicator_apply]
    rfl
  have h5 := (Complex.hasSum_ofReal.2 h4)
  refine h5.unique (h1.congr_fun fun x => ?_)
  unfold RH.E8Modular.e8Term
  by_cases hx : InE8Dbl x
  · rw [if_pos hx, if_pos (show RH.Thesis.PackingE8.InE8 x from hx), heat_prod hx, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (-(π * y * (∑ k, (x k : ℂ) ^ 2) / 4)) * Complex.I_sq
  · rw [if_neg hx, if_neg (show ¬RH.Thesis.PackingE8.InE8 x from hx), Complex.ofReal_zero]

/-! ## 2. The hole -/

/-- At the time `y`, in the mass and the spin of the hole there. -/
theorem crystals_axis {y : ℝ} (hy : 0 < y) : fourSum y = mY y ^ 4 - mY y ^ 2 * aY y ^ 2 + aY y ^ 4 := by
  obtain ⟨c3, c2, c4⟩ := coe_axis hy
  have h3 : RH.E8Modular.th3 (Complex.I * y) = Θ₃ (iy y hy) := (Θ₃_as_jacobiTheta₂ (iy y hy)).symm
  have h4 : RH.E8Modular.th4 (Complex.I * y) = Θ₄ (iy y hy) := (Θ₄_as_jacobiTheta₂ (iy y hy)).symm
  have h2 : RH.E8Modular.th2 (Complex.I * y) = Θ₂ (iy y hy) := (Θ₂_as_jacobiTheta₂ (iy y hy)).symm
  unfold massT at c3
  unfold spinT at c2
  unfold gapT at c4
  have ht := triple_axis hy
  have h := crystals_are_E8 hy
  have e : RH.E8Modular.thE8 (Complex.I * y) = (((aY y ^ 4 + mY y ^ 4 + dY y ^ 4) / 2 : ℝ) : ℂ) := by
    unfold RH.E8Modular.thE8
    rw [h2, h3, h4]
    push_cast
    rw [← c2, ← c3, ← c4]
    ring
  rw [e, Complex.ofReal_inj] at h
  rw [h]
  have hd : dY y ^ 2 = mY y ^ 2 - aY y ^ 2 := by linarith
  have hd4 : dY y ^ 4 = (mY y ^ 2 - aY y ^ 2) ^ 2 := by rw [← hd]; ring
  rw [hd4]
  ring

/-- **A spinning hole is the sum over four coloured crystals**, at its own time and scale. -/
theorem hole_is_four_crystals {M a y : ℝ} (ht : HasTime M a y) :
    M ^ 4 - M ^ 2 * a ^ 2 + a ^ 4 = mean (RH.KerrComplexTime.D M a) M ^ 4 * fourSum y := by
  obtain ⟨hy, c, hc, hM, ha'⟩ := ht
  have hs : mean (RH.KerrComplexTime.D M a) M = c := scale_is_agm hy hc hM ha'
  rw [hs, crystals_axis hy, hM, ha']
  ring

/-- **For every hole**: it has one time `y`, and there `M⁴ − (aD)²` is the sum over the crystals, `D = √(M² − a²)` the half gap of the horizons. The spin and the gap enter only by
their product, so the crystals cannot tell one from the other. -/
theorem every_hole_is_four_crystals {M a : ℝ} (h : a < M) (ha : 0 < a) :
    ∃! y : ℝ, HasTime M a y ∧ M ^ 4 - (a * RH.KerrComplexTime.D M a) ^ 2 = mean (RH.KerrComplexTime.D M a) M ^ 4 * fourSum y := by
  obtain ⟨y, hy, hu⟩ := hole_time h ha
  refine ⟨y, ⟨hy, ?_⟩, fun z hz => hu z hz.1⟩
  have hD : RH.KerrComplexTime.D M a ^ 2 = M ^ 2 - a ^ 2 := by
    unfold RH.KerrComplexTime.D
    exact Real.sq_sqrt (by nlinarith)
  rw [← hole_is_four_crystals hy, mul_pow, hD]
  ring

/-! ## 3. The universe -/

theorem peak_eq (p q r : ℝ) : Complex.normSq (RH.AbcStacking.factor p q r) = (p - r) ^ 2 - (p - r) * (p - q) + (p - q) ^ 2 := by
  have h := RH.AbcStacking.e4_eq_factor p q r
  unfold e4 at h
  linear_combination (-1 / 64) * h

/-- **The stacking peak of an uneven universe is the sum over four coloured crystals**, at the time of its hole. -/
theorem universe_is_four_crystals {p q r y : ℝ} (hpq : q < p) (hqr : r < q) (ht : HasTime (√(p - r)) (√(p - q)) y) :
    Complex.normSq (RH.AbcStacking.factor p q r) = mean (√(q - r)) (√(p - r)) ^ 4 * fourSum y := by
  obtain ⟨-, -, g3⟩ := universe_gap hpq hqr
  have h := hole_is_four_crystals ht
  have e1 : √(p - r) ^ 2 = p - r := Real.sq_sqrt (by linarith)
  have e2 : √(p - q) ^ 2 = p - q := Real.sq_sqrt (by linarith)
  have e3 : √(p - r) ^ 4 = (p - r) ^ 2 := by
    have k : √(p - r) ^ 4 = (√(p - r) ^ 2) ^ 2 := by ring
    rw [k, e1]
  have e4' : √(p - q) ^ 4 = (p - q) ^ 2 := by
    have k : √(p - q) ^ 4 = (√(p - q) ^ 2) ^ 2 := by ring
    rw [k, e2]
  rw [g3, e1, e2, e3, e4'] at h
  rw [peak_eq, h]

theorem e4_axis {y k p q r : ℝ} (hy : 0 < y) (h1 : p - q = k * (ax H₂ y / 8)) (h2 : q - r = k * (ax H₄ y / 8)) : e4 p q r = k ^ 2 * fourSum y := by
  obtain ⟨e2, e4', e3⟩ := sq_axis hy
  have ht := theta_sum hy
  rw [← e2, ← e4', ← e3] at ht
  have h3 : r - p = -(k * (mY y ^ 2 / 8)) := by rw [ht, e2, e4']; linarith
  rw [← e2] at h1
  rw [← e4'] at h2
  have hd : dY y ^ 2 = mY y ^ 2 - aY y ^ 2 := by linarith
  rw [e4, h1, h2, h3, hd, crystals_axis hy]
  ring

/-- **For the universe of the theta functions the unevenness is the sum over the four crystals itself.** -/
theorem theta_universe_crystals {u : ℝ} (hu : u < 0) : e4 (th0 u) (th1 u) (th2 u) = fourSum (-u / (2 * π)) := by
  have hy : 0 < -u / (2 * π) := div_pos (neg_pos.2 hu) (by have := Real.pi_pos; positivity)
  obtain ⟨-, -, h1, h2, -⟩ := theta_invariants hu
  rw [e4_axis (k := 1) hy (by rw [h2, one_mul]) (by rw [h1, one_mul])]
  ring

/-- For the modular universes, at their height. -/
theorem modular_universe_crystals {u₀ m T : ℝ} (hu : u₀ < 0) (hm : 0 < m) (hT : 0 < T) :
    e4 (uniFace th0 u₀ m T) (uniFace th1 u₀ m T) (uniFace th2 u₀ m T) = (m / T ^ 2) ^ 2 * fourSum (RH.HalphenFlow.height u₀ m T) := by
  have hpi := Real.pi_pos
  have hy : 0 < RH.HalphenFlow.height u₀ m T := div_pos (neg_pos.2 (time_neg hu hm hT)) (by positivity)
  obtain ⟨e1, e2, -, -⟩ := uni_uneven hu hm hT
  exact e4_axis hy e1 e2

/-! ## 4. Twelve crystals -/

/-- The sum over twelve crystals glued by the Golay code, and the cube of the sum over four. -/
theorem golay_minus_cube (y : ℝ) : twelveSum y = fourSum y ^ 3 - 24 * (share 1 y ^ 3 * (share 0 y ^ 3 - share 1 y ^ 3) ^ 3) := by
  rw [twelveSum_eq, fourSum_eq]
  ring

end RH.ColourStack

#print axioms RH.ColourStack.glue_bijOn
#print axioms RH.ColourStack.states_sum
#print axioms RH.ColourStack.crystals_are_E8
#print axioms RH.ColourStack.crystals_axis
#print axioms RH.ColourStack.hole_is_four_crystals
#print axioms RH.ColourStack.every_hole_is_four_crystals
#print axioms RH.ColourStack.universe_is_four_crystals
#print axioms RH.ColourStack.theta_universe_crystals
#print axioms RH.ColourStack.modular_universe_crystals
#print axioms RH.ColourStack.golay_minus_cube
