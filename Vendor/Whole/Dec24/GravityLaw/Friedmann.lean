import Vendor.Whole.Dec24.GravityLaw.Friedmann.Solutions
import Vendor.Whole.Dec18.TurokCmHartnollMp.SheetSwap

/-!
# Boyle and Turok's polynomial from Einstein's equations

For a universe `IsUniverse Λ K G ρ₀ a I` (the metric `a² (−dη² + γ_K)` solves Einstein's equations with cosmological constant
`Λ` and radiation `ρ₀/a⁴`), `a'² = turning Λ K r (a²)/3` with `r = 8πGρ₀` and `turning` the polynomial of `RH.SheetSwap`. Its
turning points are the positive roots of that polynomial. The three cases of `RH.SheetSwap` (close to flat, Einstein static,
far from flat), there statements about the horizon function of a Kerr hole, are here statements about the solutions of
Einstein's equations: no universe turns; a static universe exists; a universe bounces and another recollapses.

On the proof path: the tree's Friedmann polynomial, and with it the join of Boyle and Turok's universe to the Kerr horizons,
is derived from the field equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Friedmann

open scoped BigOperators Topology Matrix
open Filter Set RH.SheetSwap

/-- The radiation constant `r = 8πGρ₀`. -/
def radConst (G ρ₀ : ℝ) : ℝ := 8 * Real.pi * G * ρ₀

variable {Λ K G ρ₀ : ℝ} {a : ℝ → ℝ} {I : Set ℝ}

/-! ## The polynomial is the constraint -/

theorem constraint_iff_turning (Λ K r : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    Constraint Λ K r a t ↔ deriv a t ^ 2 = turning Λ K r (a t ^ 2) / 3 := by
  have h : Λ * a t ^ 4 - 3 * K * a t ^ 2 + r = turning Λ K r (a t ^ 2) := by unfold turning; ring
  rw [Constraint, h]

/-- **Einstein's equations are Boyle and Turok's equation**: for a scale factor that is constant on no interval, the metric with
radiation solves Einstein's equations iff `a'² = turning Λ K (8πGρ₀) (a²)/3`. -/
theorem einstein_iff_turning (h : IsScale a I) (hI : I ⊆ closure {s | s ∈ I ∧ deriv a s ≠ 0}) (Λ K G ρ₀ : ℝ) :
    EinsteinEquation (flrw a K) Λ (8 * Real.pi * G) (radiation a K ρ₀) (slab I K) ↔
      ∀ t ∈ I, deriv a t ^ 2 = turning Λ K (radConst G ρ₀) (a t ^ 2) / 3 :=
  (einstein_iff_constraint h hI K Λ _ ρ₀).trans (forall₂_congr fun t _ => constraint_iff_turning Λ K _ a t)

/-- For every universe, `a'² = turning Λ K (8πGρ₀) (a²)/3`. -/
theorem IsUniverse.deriv_sq (h : IsUniverse Λ K G ρ₀ a I) {t : ℝ} (ht : t ∈ I) :
    deriv a t ^ 2 = turning Λ K (radConst G ρ₀) (a t ^ 2) / 3 :=
  (constraint_iff_turning _ _ _ _ _).1 ((isUniverse_iff.1 h).2 t ht).1

/-- For every universe, `a'' = a (2 Λ a² − 3 K)/3`. -/
theorem IsUniverse.deriv_deriv (h : IsUniverse Λ K G ρ₀ a I) {t : ℝ} (ht : t ∈ I) :
    deriv (deriv a) t = a t * (2 * Λ * a t ^ 2 - 3 * K) / 3 := by
  rw [((isUniverse_iff.1 h).2 t ht).2]
  ring

/-- **The turning points of a universe are the roots of the tree's polynomial**: `a' = 0` iff `a²` is a root of
`turning Λ K (8πGρ₀)`. -/
theorem IsUniverse.turns_iff (h : IsUniverse Λ K G ρ₀ a I) {t : ℝ} (ht : t ∈ I) :
    deriv a t = 0 ↔ turning Λ K (radConst G ρ₀) (a t ^ 2) = 0 := by
  rw [← sq_eq_zero_iff, h.deriv_sq ht, div_eq_zero_iff, or_iff_left (by norm_num : ¬ (3 : ℝ) = 0)]

/-- **Every positive root is a turning point of a universe**, with `a''` read off from the root. -/
theorem exists_turning_universe {A : ℝ} (hA : 0 < A) (h0 : turning Λ K (radConst G ρ₀) A = 0) :
    ∃ a : ℝ → ℝ, ∃ ε > 0, IsUniverse Λ K G ρ₀ a (Ioo (-ε) ε) ∧ a 0 = √A ∧ deriv a 0 = 0 ∧
      deriv (deriv a) 0 = √A * (2 * Λ * A - 3 * K) / 3 := by
  have hs : √A ^ 2 = A := Real.sq_sqrt hA.le
  have h4 : √A ^ 4 = A ^ 2 := by
    calc _ = (√A ^ 2) ^ 2 := by ring
      _ = _ := by rw [hs]
  obtain ⟨a, ε, hε, hU, ha, hd⟩ := exists_universe (Λ := Λ) (K := K) (G := G) (ρ₀ := ρ₀) (x := √A) (y := 0)
    (Real.sqrt_pos.2 hA).ne' (by
      unfold turning radConst at h0
      rw [h4, hs]
      linear_combination -h0 / 3)
  refine ⟨a, ε, hε, hU, ha, hd, ?_⟩
  rw [hU.deriv_deriv ⟨by linarith, hε⟩, ha, hs]

/-! ## The three cases -/

/-- **The Einstein static universe.** For radiation `8πGρ₀ > 0`, some constant scale factor solves Einstein's equations iff
`Λ > 0`, `K > 0` and `(3K)² = 4 Λ · 8πGρ₀`, the vanishing of the discriminant of `turning`. -/
theorem static_universe_iff (hr : 0 < radConst G ρ₀) :
    (∃ c : ℝ, c ≠ 0 ∧ IsUniverse Λ K G ρ₀ (fun _ => c) univ) ↔
      0 < Λ ∧ 0 < K ∧ (3 * K) ^ 2 = 4 * Λ * radConst G ρ₀ := by
  have h1 : (∃ c : ℝ, c ≠ 0 ∧ IsUniverse Λ K G ρ₀ (fun _ => c) univ) ↔ ∃ c : ℝ, c ≠ 0 ∧
      EinsteinEquation (flrw (fun _ => c) K) Λ (8 * Real.pi * G) (radiation (fun _ => c) K ρ₀) (slab univ K) :=
    exists_congr fun c => and_congr_right fun hc => ⟨fun h => h.einstein, fun h => ⟨isScale_const hc, h⟩⟩
  rw [h1, exists_static_iff]
  change _ ^ 2 = 4 * Λ * radConst G ρ₀ ∧ (_ ∨ _ ∧ _ ∧ radConst G ρ₀ = 0) ↔ _
  constructor
  · rintro ⟨hD, hS | ⟨_, _, h⟩⟩
    · have hK : K ≠ 0 := by rintro rfl; simp at hS
      have hL : 0 < Λ := by
        have : 0 < Λ * radConst G ρ₀ := by nlinarith [sq_pos_of_ne_zero hK]
        exact (pos_iff_pos_of_mul_pos this).2 hr
      exact ⟨hL, (pos_iff_pos_of_mul_pos hS).1 hL, hD⟩
    · exact absurd h hr.ne'
  · rintro ⟨hL, hK, hD⟩
    exact ⟨hD, Or.inl (mul_pos hL hK)⟩

/-- The static scale factor is the double root: `c² = 3K/(2Λ)`. -/
theorem static_value {c : ℝ} (hL : Λ ≠ 0) (hc : c ≠ 0) (h : IsUniverse Λ K G ρ₀ (fun _ => c) univ) :
    c ^ 2 = 3 * K / (2 * Λ) := by
  have h1 := ((static_einstein_iff hc _ _ _ _).1 h.einstein).1
  field_simp
  linear_combination h1

/-- **The static universe is the extremal hole**: for `Λ, K, 8πGρ₀ > 0`, some constant scale factor solves Einstein's equations iff
the horizon function of the Kerr hole `M = 3K/(4Λ)`, `a = √(r/Λ)/2` is a perfect square. -/
theorem static_universe_iff_extremal (hL : 0 < Λ) (hK : 0 < K) (hr : 0 < radConst G ρ₀) :
    (∃ c : ℝ, c ≠ 0 ∧ IsUniverse Λ K G ρ₀ (fun _ => c) univ) ↔
      ∃ r₀ : ℝ, ∀ ρ, RH.HeckeHoles.kerrDelta ((3 * K / Λ) / 4) (√(radConst G ρ₀ / Λ) / 2) ρ = (ρ - r₀) ^ 2 := by
  rw [static_universe_iff hr, ← einstein_static_iff hL hr.le]
  exact ⟨fun h => h.2.2, fun h => ⟨hL, hK, h⟩⟩

/-- The two roots of `turning` when its discriminant is not negative. -/
theorem turning_root {r s : ℝ} (hL : Λ ≠ 0) (hs : s ^ 2 = (3 * K) ^ 2 - 4 * Λ * r) :
    turning Λ K r ((3 * K + s) / (2 * Λ)) = 0 := by
  unfold turning
  field_simp
  linear_combination hs

/-- **Close to flat: no universe turns.** For `Λ, K > 0`, `(3K)² < 4 Λ · 8πGρ₀` iff `a' ≠ 0` at every time of every
solution of Einstein's equations with these parameters. -/
theorem close_to_flat_universe_iff (hL : 0 < Λ) (hK : 0 < K) :
    (3 * K) ^ 2 < 4 * Λ * radConst G ρ₀ ↔
      ∀ (a : ℝ → ℝ) (I : Set ℝ), IsUniverse Λ K G ρ₀ a I → ∀ t ∈ I, deriv a t ≠ 0 := by
  constructor
  · intro hD a I hU t ht h0
    have h1 := (hU.turns_iff ht).1 h0
    unfold turning at h1
    nlinarith [sq_nonneg (2 * Λ * a t ^ 2 - 3 * K)]
  · intro H
    by_contra hD
    have hD' : 0 ≤ (3 * K) ^ 2 - 4 * Λ * radConst G ρ₀ := sub_nonneg.2 (not_lt.1 hD)
    have hs := Real.sq_sqrt hD'
    have hpos : 0 < (3 * K + √((3 * K) ^ 2 - 4 * Λ * radConst G ρ₀)) / (2 * Λ) := by positivity
    obtain ⟨a, ε, hε, hU, _, hd, _⟩ := exists_turning_universe hpos (turning_root hL.ne' hs)
    exact H a _ hU 0 ⟨by linarith, hε⟩ hd

/-- **No universe turns iff the hole has no horizon.** -/
theorem close_to_flat_universe_iff_no_horizon (hL : 0 < Λ) (hK : 0 < K) (hr : 0 ≤ radConst G ρ₀) :
    (∀ (a : ℝ → ℝ) (I : Set ℝ), IsUniverse Λ K G ρ₀ a I → ∀ t ∈ I, deriv a t ≠ 0) ↔
      ∀ ρ : ℝ, RH.HeckeHoles.kerrDelta ((3 * K / Λ) / 4) (√(radConst G ρ₀ / Λ) / 2) ρ ≠ 0 := by
  rw [← close_to_flat_universe_iff hL hK, close_to_flat_iff hL hr]

/-- A universe with a bounce: `a > 0`, `a' = 0` and `a'' > 0` at `η = 0`. -/
def Bounces (Λ K G ρ₀ : ℝ) : Prop :=
  ∃ a : ℝ → ℝ, ∃ ε > 0, IsUniverse Λ K G ρ₀ a (Ioo (-ε) ε) ∧ 0 < a 0 ∧ deriv a 0 = 0 ∧ 0 < deriv (deriv a) 0

/-- A universe that recollapses: `a > 0`, `a' = 0` and `a'' < 0` at `η = 0`. -/
def Recollapses (Λ K G ρ₀ : ℝ) : Prop :=
  ∃ a : ℝ → ℝ, ∃ ε > 0, IsUniverse Λ K G ρ₀ a (Ioo (-ε) ε) ∧ 0 < a 0 ∧ deriv a 0 = 0 ∧ deriv (deriv a) 0 < 0

/-- At a turning point with `a'' ≠ 0` the discriminant is positive. -/
theorem disc_pos_of_turn (h : IsUniverse Λ K G ρ₀ a I) {t : ℝ} (ht : t ∈ I) (h1 : deriv a t = 0)
    (h2 : deriv (deriv a) t ≠ 0) : 4 * Λ * radConst G ρ₀ < (3 * K) ^ 2 := by
  have h3 := (h.turns_iff ht).1 h1
  rw [h.deriv_deriv ht] at h2
  have h4 : 2 * Λ * a t ^ 2 - 3 * K ≠ 0 := fun h => h2 (by rw [h]; ring)
  unfold turning at h3
  have h5 : (2 * Λ * a t ^ 2 - 3 * K) ^ 2 = (3 * K) ^ 2 - 4 * Λ * radConst G ρ₀ := by linear_combination 4 * Λ * h3
  linarith [sq_pos_of_ne_zero h4]

/-- **Far from flat: one universe bounces and another recollapses.** For `Λ, K, 8πGρ₀ > 0`, each of the two exists iff
`4 Λ · 8πGρ₀ < (3K)²`. -/
theorem far_from_flat_universe_iff (hL : 0 < Λ) (hK : 0 < K) (hr : 0 < radConst G ρ₀) :
    (4 * Λ * radConst G ρ₀ < (3 * K) ^ 2 ↔ Bounces Λ K G ρ₀) ∧
      (4 * Λ * radConst G ρ₀ < (3 * K) ^ 2 ↔ Recollapses Λ K G ρ₀) := by
  have hroots : 4 * Λ * radConst G ρ₀ < (3 * K) ^ 2 →
      ∃ s, 0 < s ∧ s < 3 * K ∧ s ^ 2 = (3 * K) ^ 2 - 4 * Λ * radConst G ρ₀ := by
    intro hD
    refine ⟨√((3 * K) ^ 2 - 4 * Λ * radConst G ρ₀), Real.sqrt_pos.2 (sub_pos.2 hD), ?_, Real.sq_sqrt (sub_pos.2 hD).le⟩
    rw [Real.sqrt_lt' (by positivity)]
    have : 0 < 4 * Λ * radConst G ρ₀ := by positivity
    linarith
  refine ⟨⟨fun hD => ?_, ?_⟩, ⟨fun hD => ?_, ?_⟩⟩
  · obtain ⟨s, hs0, _, hs2⟩ := hroots hD
    have hpos : 0 < (3 * K + s) / (2 * Λ) := by positivity
    obtain ⟨a, ε, hε, hU, ha, hd, hdd⟩ := exists_turning_universe hpos (turning_root hL.ne' hs2)
    refine ⟨a, ε, hε, hU, ha ▸ Real.sqrt_pos.2 hpos, hd, ?_⟩
    have h1 : 2 * Λ * ((3 * K + s) / (2 * Λ)) - 3 * K = s := by field_simp; ring
    rw [hdd, h1]
    have := Real.sqrt_pos.2 hpos
    positivity
  · rintro ⟨a, ε, hε, hU, _, h1, h2⟩
    exact disc_pos_of_turn hU ⟨by linarith, hε⟩ h1 h2.ne'
  · obtain ⟨s, hs0, hs3, hs2⟩ := hroots hD
    have hpos : 0 < (3 * K + -s) / (2 * Λ) := div_pos (by linarith) (by positivity)
    obtain ⟨a, ε, hε, hU, ha, hd, hdd⟩ :=
      exists_turning_universe hpos (turning_root (s := -s) hL.ne' (by rw [neg_sq]; exact hs2))
    refine ⟨a, ε, hε, hU, ha ▸ Real.sqrt_pos.2 hpos, hd, ?_⟩
    have h1 : 2 * Λ * ((3 * K + -s) / (2 * Λ)) - 3 * K = -s := by field_simp; ring
    rw [hdd, h1]
    have := mul_pos (Real.sqrt_pos.2 hpos) hs0
    linarith
  · rintro ⟨a, ε, hε, hU, _, h1, h2⟩
    exact disc_pos_of_turn hU ⟨by linarith, hε⟩ h1 h2.ne

/-- **A universe bounces and another recollapses iff the hole has two horizons.** -/
theorem far_from_flat_universe_iff_two_horizons (hL : 0 < Λ) (hK : 0 < K) (hr : 0 < radConst G ρ₀) :
    (Bounces Λ K G ρ₀ ∧ Recollapses Λ K G ρ₀) ↔
      ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ RH.HeckeHoles.kerrDelta ((3 * K / Λ) / 4) (√(radConst G ρ₀ / Λ) / 2) r₁ = 0 ∧
        RH.HeckeHoles.kerrDelta ((3 * K / Λ) / 4) (√(radConst G ρ₀ / Λ) / 2) r₂ = 0 := by
  obtain ⟨h1, h2⟩ := far_from_flat_universe_iff (G := G) (ρ₀ := ρ₀) hL hK hr
  rw [← h1, ← h2, and_self, far_from_flat_iff hL hr.le]

/-- **The turning points are the horizons**: a universe turns at `η` iff half its `a²` is a horizon radius of the Kerr hole
`M = 3K/(4Λ)`, `a = √(r/Λ)/2`. -/
theorem IsUniverse.turns_iff_horizon (h : IsUniverse Λ K G ρ₀ a I) (hL : 0 < Λ) (hr : 0 ≤ radConst G ρ₀) {t : ℝ}
    (ht : t ∈ I) :
    deriv a t = 0 ↔ RH.HeckeHoles.kerrDelta ((3 * K / Λ) / 4) (√(radConst G ρ₀ / Λ) / 2) (a t ^ 2 / 2) = 0 := by
  have h1 := turning_kerr (κ := K) hL hr (a t ^ 2 / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h1
  rw [h.turns_iff ht, h1, mul_eq_zero, or_iff_right (by positivity)]

/-! ## The maps of Boyle and Turok -/

/-- **The sheet swap on universes**: `a(η) ↦ −a(−η)` keeps `Λ`, `K`, `G` and `ρ₀`. -/
theorem IsUniverse.sheetSwap (h : IsUniverse Λ K G ρ₀ a I) :
    IsUniverse Λ K G ρ₀ (fun t => -a (-t)) {t | -t ∈ I} :=
  ⟨h.scale.reverse.neg, (einstein_sheetSwap_iff h.scale _ _ _ _).2 h.einstein⟩

/-- **The inversion on universes**: `a ↦ 1/a` keeps `K` and `G` and exchanges `Λ` with `8πGρ₀`. -/
theorem IsUniverse.inversion (h : IsUniverse Λ K G ρ₀ a I) (hG : G ≠ 0) :
    IsUniverse (radConst G ρ₀) K G (Λ / (8 * Real.pi * G)) (fun t => 1 / a t) I ∧
      radConst G (Λ / (8 * Real.pi * G)) = Λ := by
  refine ⟨⟨h.scale.inv, (einstein_inversion_newton_iff h.scale K Λ ρ₀ hG).2 h.einstein⟩, ?_⟩
  unfold radConst
  have := Real.pi_ne_zero
  field_simp

/-- **The tree's duality is the constraint of the inverted universe**: along a universe,
`((1/a)')² = turning r K Λ (1/a²)/3`, and this is `a'²/a⁴` by `RH.SheetSwap.duality`. -/
theorem IsUniverse.duality (h : IsUniverse Λ K G ρ₀ a I) {t : ℝ} (ht : t ∈ I) :
    deriv (fun s => 1 / a s) t ^ 2 = turning (radConst G ρ₀) K Λ (1 / a t ^ 2) / 3 := by
  have ha := h.scale.ne_zero t ht
  have hd := RH.SheetSwap.duality (lam := Λ) (κ := K) (r := radConst G ρ₀) (pow_ne_zero 2 ha)
  rw [(hasDerivAt_inv_scale h.scale ht).deriv, div_pow, neg_sq, h.deriv_sq ht, hd]
  field_simp

end RH.GravityLaw.Friedmann
