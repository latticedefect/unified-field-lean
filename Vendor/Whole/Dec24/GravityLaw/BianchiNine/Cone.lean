import Vendor.Whole.Dec24.GravityLaw.BianchiNine.VolTime
import Vendor.Whole.Dec24.GravityLaw.BianchiNine.HalfPlane

/-!
# Billiards in the cone, in volume time, and their geodesic in the half-plane

* `ConeBilliard X`: a path with `∑ X = l`, `Xᵢ ≥ 0`, on null lines, reflected at `Xᵢ = 0` by the DeWitt reflection.
* `Flow.coneBilliard`: every limit of a mixmaster flow in volume time is a `ConeBilliard`.
* `ConeBilliard.corner`: a path that is at a corner of the triangle of directions was there at all earlier times.
* `ConeBilliard.unfold`: from a time inside the cone on, the path is one null line, folded by products of the three wall reflections.
* `ConeBilliard.geodesic`: its point of the half-plane is one geodesic, folded by the group of `wallRefl 0, 1, 2`.
* `foldPt`, `ConeBilliard.tile_geodesic`: with the scale factors in increasing order it is that geodesic folded by
  `RH.BilliardBound.W` into the closed tile.

On the proof path: it is the billiard of the record's table, obtained from Einstein's equations.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.BianchiNine

open RH.GravityLaw
open RH.GravityLaw.DeWittWave
open RH.GravityLaw.TwoDim (toCoord)
open RH.WallLattice (reflect3)
open RH.BilliardBound (W)
open Real (exp log)
open UpperHalfPlane Filter Set
open scoped BigOperators Topology

/-! ## 1. The billiard -/

/-- **A billiard in the cone, in volume time.** `∑ X = l` and `Xᵢ ≥ 0`; no scale factor grows faster than `l`; where all are positive the
path is a null line; where exactly one vanishes it goes over from the direction `v` to the direction of `reflect3 (curvWall i) v`. -/
structure ConeBilliard (X : Fin 3 → ℝ → ℝ) : Prop where
  volume : ∀ l, 0 < l → X 0 l + X 1 l + X 2 l = l
  nonneg : ∀ l, 0 < l → ∀ i, 0 ≤ X i l
  slope : ∀ s l, 0 < s → s ≤ l → ∀ i, X i l - X i s ≤ l - s
  free : ∀ l₀, 0 < l₀ → (∀ i, 0 < X i l₀) → ∃ ε > 0, ∃ v : Fin 3 → ℝ, dewitt v = 0 ∧ ∑ i, v i = 1 ∧
    ∀ l ∈ Icc (l₀ - ε) (l₀ + ε), ∀ i, X i l = X i l₀ + v i * (l - l₀)
  bounce : ∀ l₀, 0 < l₀ → ∀ i, X i l₀ = 0 → (∀ j, j ≠ i → 0 < X j l₀) → ∃ ε > 0, ∃ v : Fin 3 → ℝ, dewitt v = 0 ∧
    ∑ i, v i = 1 ∧ v i ≤ 0 ∧ 0 < 1 + 2 * v i ∧
    (∀ l ∈ Icc (l₀ - ε) l₀, ∀ j, X j l = X j l₀ + v j * (l - l₀)) ∧
      ∀ l ∈ Icc l₀ (l₀ + ε), ∀ j, X j l = X j l₀ + reflect3 (curvWall i) v j / (1 + 2 * v i) * (l - l₀)

/-- A line of `B` is a line of `X` when `X(l₁ ∑ B) = l₁ B`. -/
theorem line_transfer {X B : Fin 3 → ℝ → ℝ} {l₁ l₀ τ₀ α β : ℝ} (hl₁ : 0 < l₁)
    (key : ∀ τ, 0 ≤ τ → ∀ i, X i (l₁ * (B 0 τ + B 1 τ + B 2 τ)) = l₁ * B i τ)
    (h0 : l₁ * (B 0 τ₀ + B 1 τ₀ + B 2 τ₀) = l₀) (hα : 0 ≤ α) (hτ₀ : 0 ≤ τ₀) {w : Fin 3 → ℝ}
    (hw : ∀ τ ∈ Icc α β, ∀ j, B j τ = B j τ₀ + w j * (τ - τ₀)) (hW : 0 < ∑ i, w i) {l : ℝ}
    (hl : τ₀ + (l - l₀) / (l₁ * ∑ i, w i) ∈ Icc α β) (j : Fin 3) :
    X j l = X j l₀ + w j / (∑ i, w i) * (l - l₀) := by
  have hb := hw _ hl
  have hk := key _ (hα.trans hl.1) j
  have hk0 := key τ₀ hτ₀ j
  rw [h0] at hk0
  rw [Fin.sum_univ_three] at hW hb hk ⊢
  have hW' := hW.ne'
  have hl' := hl₁.ne'
  have e : l₁ * (B 0 (τ₀ + (l - l₀) / (l₁ * (w 0 + w 1 + w 2))) + B 1 (τ₀ + (l - l₀) / (l₁ * (w 0 + w 1 + w 2))) +
      B 2 (τ₀ + (l - l₀) / (l₁ * (w 0 + w 1 + w 2)))) = l := by
    rw [hb 0, hb 1, hb 2, ← h0]
    field_simp
    ring
  rw [e, hb j] at hk
  rw [hk, hk0]
  field_simp
  ring

theorem sum_reflect (i : Fin 3) (v : Fin 3 → ℝ) : ∑ j, reflect3 (curvWall i) v j = ∑ j, v j + 2 * v i := by
  rw [reflect_curvWall, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring

theorem reflect_smul (i : Fin 3) (c : ℝ) (v : Fin 3 → ℝ) (j : Fin 3) :
    reflect3 (curvWall i) (fun k => v k / c) j = reflect3 (curvWall i) v j / c := by
  rw [reflect_curvWall, reflect_curvWall]
  by_cases hj : j = i <;> simp only [hj, if_true, if_false] <;> ring

theorem dewitt_div (v : Fin 3 → ℝ) (c : ℝ) : dewitt (fun k => v k / c) = dewitt v / c ^ 2 := by
  rw [dewitt_eq, dewitt_eq]; ring

section

variable {b v : Fin 3 → ℝ → ℝ} {t₀ : ℝ} (h : Flow b v t₀) {ℓ : ℕ → ℝ} (hℓ : Tendsto ℓ atTop atTop) {X : Fin 3 → ℝ → ℝ}
  (hX : ∀ i, ∀ l, 0 < l → Tendsto (fun n => blow b t₀ (ℓ n) i l) atTop (𝓝 (X i l)))

include h hℓ hX

/-- **The limit near a time at which two walls are away**: a billiard in the time of the equations that does not stop there. -/
theorem Flow.limit_law {l₀ : ℝ} (hl₀ : 0 < l₀) {i j : Fin 3} (hij : i ≠ j) (hi : 0 < X i l₀) (hj : 0 < X j l₀) :
    ∃ (B : Fin 3 → ℝ → ℝ) (l₁ τ₀ η : ℝ), 0 < l₁ ∧ 0 < η ∧ η ≤ τ₀ ∧ IsBilliard B ∧
      (∀ τ, 0 ≤ τ → ∀ i, X i (l₁ * (B 0 τ + B 1 τ + B 2 τ)) = l₁ * B i τ) ∧
      l₁ * (B 0 τ₀ + B 1 τ₀ + B 2 τ₀) = l₀ ∧
      ∀ s t, 0 ≤ s → s ≤ t → t ≤ τ₀ + η → 1 / 4 * (t - s) ≤ (B 0 t + B 1 t + B 2 t) - (B 0 s + B 1 s + B 2 s) := by
  set K := velK b v (t₀ - 1) with hK
  have hK1 : 1 ≤ K := one_le_velK b v (t₀ - 1)
  set μ := min (X i l₀) (X j l₀) with hμ
  have hμ0 : 0 < μ := lt_min hi hj
  set m := μ / (4 * l₀) with hm
  have hm0 : 0 < m := by positivity
  set τm := m / (2 * (K + 1)) with hτm
  have hτm0 : 0 < τm := by positivity
  set θ := min (1 / 2) (min (μ / (2 * K * l₀)) (τm / 16)) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hθ1 : θ ≤ 1 / 2 := min_le_left _ _
  have hθ2 : K * (l₀ * θ) ≤ μ / 2 := by
    have h1 := mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _) : θ ≤ μ / (2 * K * l₀))
      (by positivity : 0 ≤ K * l₀)
    have h2 : K * l₀ * (μ / (2 * K * l₀)) = μ / 2 := by field_simp
    linarith
  have hθ3 : θ ≤ τm / 16 := (min_le_right _ _).trans (min_le_right _ _)
  set l₁ := l₀ * (1 - θ) with hl₁
  have hl₁0 : 0 < l₁ := mul_pos hl₀ (by linarith)
  have hl₁l : l₁ ≤ l₀ := by rw [hl₁]; nlinarith
  obtain ⟨u, w, L, B, hR, hB, hw0, hB0, hkey⟩ := h.restart hℓ hX hl₁0
  have key : ∀ τ, 0 ≤ τ → ∀ i, X i (l₁ * (B 0 τ + B 1 τ + B 2 τ)) = l₁ * B i τ := fun τ hτ => (hkey τ hτ).2
  have hBn : ∀ τ, 0 ≤ τ → ∀ i, 0 ≤ B i τ := fun τ hτ i => by
    have h1 := h.limit_nonneg hℓ hX (mul_pos hl₁0 (by linarith [(hkey τ hτ).1] : 0 < B 0 τ + B 1 τ + B 2 τ)) i
    rw [key τ hτ] at h1
    exact (mul_nonneg_iff_of_pos_left hl₁0).1 h1
  have hstart : ∀ k, μ ≤ X k l₀ → 2 * m ≤ B k 0 := fun k hk => by
    have h1 := key 0 le_rfl k
    rw [hB0, mul_one] at h1
    have h2 := (abs_le.1 (h.limit_lipschitz hℓ hX hl₁0 hl₀ k)).2
    have h3 : |l₀ - l₁| = l₀ * θ := by rw [hl₁, abs_of_nonneg (by nlinarith)]; ring
    rw [h3] at h2
    have h4 : μ / 2 ≤ l₁ * B k 0 := by linarith
    have h5 := mul_le_mul_of_nonneg_right hl₁l (hBn 0 le_rfl k)
    have h6 : 2 * m = μ / 2 / l₀ := by rw [hm]; field_simp; norm_num
    rw [h6, div_le_iff₀ hl₀]; linarith
  have hsp : ∀ s t, 0 ≤ s → s ≤ t → t ≤ τm → 1 / 4 * (t - s) ≤ (B 0 t + B 1 t + B 2 t) - (B 0 s + B 1 s + B 2 s) :=
    fun s t hs hst ht => hR.speed_start hB hw0 hm0 hij (hstart i (min_le_left _ _)) (hstart j (min_le_right _ _)) hs hst ht
  -- the time `τ₀`
  have hratio : 1 < l₀ / l₁ ∧ l₀ / l₁ ≤ 1 + τm / 8 := by
    constructor
    · rw [lt_div_iff₀ hl₁0, hl₁]; nlinarith
    · rw [div_le_iff₀ hl₁0, hl₁]
      have h1 : 1 ≤ (1 + τm / 8) * (1 - θ) := by nlinarith
      nlinarith
  have hcont : ContinuousOn (fun τ => B 0 τ + B 1 τ + B 2 τ) (Icc 0 τm) := by
    have hc : ∀ k, ContinuousOn (B k) (Icc 0 τm) := fun k => by
      have h1 : LipschitzOnWith (Real.toNNReal K) (B k) (Icc 0 τm) := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal K (by linarith), abs_sub_comm, abs_sub_comm x y]
        exact hR.lipB hB hx.1 hy.1 k
      exact h1.continuousOn
    exact ((hc 0).add (hc 1)).add (hc 2)
  have hend := hsp 0 τm le_rfl hτm0.le le_rfl
  obtain ⟨τ₀, hτ₀, hτe⟩ := intermediate_value_Icc hτm0.le hcont ⟨(by beta_reduce; linarith [hratio.1] :
    (fun τ => B 0 τ + B 1 τ + B 2 τ) 0 ≤ l₀ / l₁), by beta_reduce; linarith [hratio.2]⟩
  beta_reduce at hτe
  have hτ0 : 0 < τ₀ := lt_of_le_of_ne hτ₀.1 fun e => by rw [← e] at hτe; linarith [hratio.1]
  have hτ1 : τ₀ < τm := lt_of_le_of_ne hτ₀.2 fun e => by rw [e] at hτe; linarith [hratio.2]
  refine ⟨B, l₁, τ₀, min τ₀ (τm - τ₀), hl₁0, lt_min hτ0 (by linarith), min_le_left _ _, hR.isBilliard hB hBn, key, ?_,
    fun s t hs hst ht => hsp s t hs hst (by linarith [min_le_right τ₀ (τm - τ₀)])⟩
  rw [hτe]; field_simp

/-- **Every limit of a mixmaster flow in volume time is a billiard in the cone.** -/
theorem Flow.coneBilliard : ConeBilliard X where
  volume _ hl := h.limit_volume hℓ hX hl
  nonneg _ hl := h.limit_nonneg hℓ hX hl
  slope _ _ hs hsl i := h.limit_slope hℓ hX hs hsl i
  free l₀ hl₀ hpos := by
    obtain ⟨B, l₁, τ₀, η, hl₁, hη, hητ, hB, key, h0, hsp⟩ := h.limit_law hℓ hX hl₀ (show (0 : Fin 3) ≠ 1 by decide)
      (hpos 0) (hpos 1)
    have hτ₀ : 0 < τ₀ := hη.trans_le hητ
    have hBp : ∀ i, 0 < B i τ₀ := fun i => by
      have h1 := key τ₀ hτ₀.le i
      rw [h0] at h1
      exact (mul_pos_iff_of_pos_left hl₁).1 (h1 ▸ hpos i)
    obtain ⟨ε₁, hε₁, w, hw, hl⟩ := hB.free τ₀ hτ₀ hBp
    set ε := min ε₁ η with hε
    have hε0 : 0 < ε := lt_min hε₁ hη
    have e1 : ε ≤ ε₁ := min_le_left _ _
    have e2 : ε ≤ η := min_le_right _ _
    have hW : 0 < ∑ i, w i := by
      have h1 := hsp (τ₀ - ε) τ₀ (by linarith) (by linarith) (by linarith)
      have h2 := hl (τ₀ - ε) ⟨by linarith, by linarith⟩
      rw [h2 0, h2 1, h2 2] at h1
      rw [Fin.sum_univ_three]
      nlinarith
    refine ⟨l₁ * (∑ i, w i) * ε, by positivity, fun k => w k / ∑ i, w i, by rw [dewitt_div, hw, zero_div],
      by rw [← Finset.sum_div, div_self hW.ne'], fun l hl' j => ?_⟩
    refine line_transfer hl₁ key h0 (by linarith : 0 ≤ τ₀ - ε) hτ₀.le (β := τ₀ + ε)
      (fun τ hτ => hl τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩) hW ⟨?_, ?_⟩ j
    · have : -ε ≤ (l - l₀) / (l₁ * ∑ i, w i) := by rw [le_div_iff₀ (by positivity)]; linarith [hl'.1]
      linarith
    · have : (l - l₀) / (l₁ * ∑ i, w i) ≤ ε := by rw [div_le_iff₀ (by positivity)]; linarith [hl'.2]
      linarith
  bounce l₀ hl₀ i hi hj := by
    have htwo : ∀ i : Fin 3, ∃ p q : Fin 3, p ≠ q ∧ p ≠ i ∧ q ≠ i := by decide
    obtain ⟨p, q, hpq, hp, hq⟩ := htwo i
    obtain ⟨B, l₁, τ₀, η, hl₁, hη, hητ, hB, key, h0, hsp⟩ := h.limit_law hℓ hX hl₀ hpq (hj p hp) (hj q hq)
    have hτ₀ : 0 < τ₀ := hη.trans_le hητ
    have hBe : ∀ k, X k l₀ = l₁ * B k τ₀ := fun k => by rw [← key τ₀ hτ₀.le k, h0]
    have hBi : B i τ₀ = 0 := by
      have h1 := hBe i
      rw [hi] at h1
      exact (mul_eq_zero.1 h1.symm).resolve_left hl₁.ne'
    obtain ⟨ε₁, hε₁, w, hw, hwi, hl, hr⟩ := hB.bounce τ₀ hτ₀ i hBi fun k hk =>
      (mul_pos_iff_of_pos_left hl₁).1 (hBe k ▸ hj k hk)
    set ε := min ε₁ η with hε
    have hε0 : 0 < ε := lt_min hε₁ hη
    have e1 : ε ≤ ε₁ := min_le_left _ _
    have e2 : ε ≤ η := min_le_right _ _
    have hW : 0 < ∑ i, w i := by
      have h1 := hsp (τ₀ - ε) τ₀ (by linarith) (by linarith) (by linarith)
      have h2 := hl (τ₀ - ε) ⟨by linarith, by linarith⟩
      rw [h2 0, h2 1, h2 2] at h1
      rw [Fin.sum_univ_three]
      nlinarith
    have hW' : 0 < ∑ k, reflect3 (curvWall i) w k := by
      have h1 := hsp τ₀ (τ₀ + ε) hτ₀.le (by linarith) (by linarith)
      have h2 := hr (τ₀ + ε) ⟨by linarith, by linarith⟩
      rw [h2 0, h2 1, h2 2] at h1
      rw [Fin.sum_univ_three]
      nlinarith
    have hWe : 1 + 2 * (w i / ∑ k, w k) = (∑ k, reflect3 (curvWall i) w k) / ∑ k, w k := by
      rw [sum_reflect]; field_simp
    refine ⟨l₁ * min (∑ k, w k) (∑ k, reflect3 (curvWall i) w k) * ε, by positivity, fun k => w k / ∑ k, w k,
      by rw [dewitt_div, hw, zero_div], by rw [← Finset.sum_div, div_self hW.ne'],
      div_nonpos_of_nonpos_of_nonneg hwi hW.le, by rw [hWe]; positivity, fun l hl' j => ?_, fun l hl' j => ?_⟩
    · refine line_transfer hl₁ key h0 (by linarith : 0 ≤ τ₀ - ε) hτ₀.le (β := τ₀)
        (fun τ hτ => hl τ ⟨by linarith [hτ.1], hτ.2⟩) hW ⟨?_, ?_⟩ j
      · have : -ε ≤ (l - l₀) / (l₁ * ∑ i, w i) := by
          rw [le_div_iff₀ (by positivity)]
          have h3 : l₁ * min (∑ k, w k) (∑ k, reflect3 (curvWall i) w k) * ε ≤ l₁ * (∑ k, w k) * ε := by
            gcongr; exact min_le_left _ _
          linarith [hl'.1]
        linarith
      · have : (l - l₀) / (l₁ * ∑ i, w i) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hl'.2]) (by positivity)
        linarith
    · have h4 := line_transfer hl₁ key h0 hτ₀.le hτ₀.le (α := τ₀) (β := τ₀ + ε)
        (fun τ hτ => hr τ ⟨hτ.1, by linarith [hτ.2]⟩) hW' (l := l) ⟨?_, ?_⟩ j
      · rw [h4, reflect_smul, hWe]
        have := hW.ne'
        have := hW'.ne'
        field_simp
      · have : 0 ≤ (l - l₀) / (l₁ * ∑ k, reflect3 (curvWall i) w k) :=
          div_nonneg (by linarith [hl'.1]) (by positivity)
        linarith
      · have : (l - l₀) / (l₁ * ∑ k, reflect3 (curvWall i) w k) ≤ ε := by
          rw [div_le_iff₀ (by positivity)]
          have h3 : l₁ * min (∑ k, w k) (∑ k, reflect3 (curvWall i) w k) * ε ≤
              l₁ * (∑ k, reflect3 (curvWall i) w k) * ε := by
            gcongr; exact min_le_right _ _
          linarith [hl'.2]
        linarith

end

/-! ## 2. Products of wall reflections -/

/-- `R` is a product of wall reflections of the scale factors, `g` the same product of maps of the half-plane. -/
inductive WallWord : ((Fin 3 → ℝ) → Fin 3 → ℝ) → Equiv.Perm ℍ → Prop
  | one : WallWord id 1
  | step (i : Fin 3) {R : (Fin 3 → ℝ) → Fin 3 → ℝ} {g : Equiv.Perm ℍ} (h : WallWord R g) :
      WallWord (reflect3 (curvWall i) ∘ R) (wallRefl i * g)

theorem WallWord.single (i : Fin 3) : WallWord (reflect3 (curvWall i)) (wallRefl i) := by
  simpa using WallWord.step i WallWord.one

theorem WallWord.comp {R R' : (Fin 3 → ℝ) → Fin 3 → ℝ} {g g' : Equiv.Perm ℍ} (h : WallWord R g) (h' : WallWord R' g') :
    WallWord (R ∘ R') (g * g') := by
  induction h with
  | one => simpa using h'
  | step i _ ih => rw [Function.comp_assoc, mul_assoc]; exact WallWord.step i ih

theorem WallWord.mem {R : (Fin 3 → ℝ) → Fin 3 → ℝ} {g : Equiv.Perm ℍ} (h : WallWord R g) :
    g ∈ Subgroup.closure (Set.range wallRefl) := by
  induction h with
  | one => exact one_mem _
  | step i _ ih => exact mul_mem (Subgroup.subset_closure ⟨i, rfl⟩) ih

theorem WallWord.line {R : (Fin 3 → ℝ) → Fin 3 → ℝ} {g : Equiv.Perm ℍ} (h : WallWord R g) (a v : Fin 3 → ℝ) (x : ℝ) :
    R (fun i => a i + v i * x) = fun i => R a i + R v i * x := by
  induction h with
  | one => rfl
  | step i _ ih =>
    simp only [Function.comp, ih]
    rw [reflect_curvWall, reflect_curvWall, reflect_curvWall]
    funext j
    by_cases hj : j = i <;> simp only [hj, if_true, if_false] <;> ring

/-- `R` keeps the cone and its radius, and is `g` on the half-plane. -/
theorem WallWord.point {R : (Fin 3 → ℝ) → Fin 3 → ℝ} {g : Equiv.Perm ℍ} (h : WallWord R g) {u : Coord 3} (hu : u ∈ nappe) :
    R u ∈ nappe ∧ planePt (R u) = g (planePt u) ∧ sOf (R u) = sOf u := by
  induction h with
  | one => exact ⟨hu, rfl, rfl⟩
  | @step i R g _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e : reflect3 (curvWall i) (R u) = betaOf (sOf (R u)) (wallRefl i (planePt (R u))) := by
      rw [beta_wallRefl, betaOf_planePt h1]
    refine ⟨?_, ?_, ?_⟩
    · show reflect3 (curvWall i) (R u) ∈ nappe
      rw [e]; exact betaVec_mem (sOf_pos h1) (wallRefl i (planePt (R u))).im_pos
    · show planePt (reflect3 (curvWall i) (R u)) = wallRefl i (g (planePt u))
      rw [planePt_reflect h1, h2]
    · show sOf (reflect3 (curvWall i) (R u)) = sOf u
      rw [e, betaOf, sOf_betaVec (sOf_pos h1) (wallRefl i (planePt (R u))).im_pos, h3]

/-! ## 3. Unfolding -/

/-- Inside the cone at most one of the coordinates `≥ 0` vanishes. -/
theorem one_zero {x : Fin 3 → ℝ} (p : ∀ i, 0 ≤ x i) (hin : dewitt x < 0) {i : Fin 3} (hi : x i = 0) :
    ∀ j, j ≠ i → 0 < x j := by
  rw [dewitt_eq] at hin
  intro j hj
  refine lt_of_le_of_ne (p j) fun h0 => ?_
  have h0' : x j = 0 := h0.symm
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi h0' hj hin <;>
    first
    | exact hj rfl
    | (rw [hi, h0'] at hin; norm_num at hin)

section

variable {X : Fin 3 → ℝ → ℝ} (hX : ConeBilliard X)

include hX

/-- **The path moves deeper into the cone.** -/
theorem ConeBilliard.deeper {s l : ℝ} (hs : 0 < s) (hsl : s ≤ l) :
    dewitt (fun i => X i l) ≤ dewitt (fun i => X i s) := by
  have hl := hs.trans_le hsl
  have p := hX.nonneg s hs
  have q := hX.nonneg l hl
  have v1 := hX.volume s hs
  have v2 := hX.volume l hl
  have s0 := hX.slope s l hs hsl 0
  have s1 := hX.slope s l hs hsl 1
  have s2 := hX.slope s l hs hsl 2
  have h1 : X 0 s + X 1 s ≤ X 0 l + X 1 l := by linarith
  have h2 : X 1 s + X 2 s ≤ X 1 l + X 2 l := by linarith
  have h3 : X 2 s + X 0 s ≤ X 2 l + X 0 l := by linarith
  rw [dewitt_eq, dewitt_eq]
  linarith [mul_nonneg (add_nonneg (p 2) (q 2)) (sub_nonneg.2 h1), mul_nonneg (add_nonneg (p 0) (q 0)) (sub_nonneg.2 h2),
    mul_nonneg (add_nonneg (p 1) (q 1)) (sub_nonneg.2 h3)]

/-- **A corner is entered from the corner only**: where one scale factor carries the whole volume, it did so at all earlier times. -/
theorem ConeBilliard.corner {l₀ : ℝ} (hin : ¬ dewitt (fun i => X i l₀) < 0) (hl₀ : 0 < l₀) :
    ∃ k, ∀ l, 0 < l → l ≤ l₀ → X k l = l ∧ ∀ j, j ≠ k → X j l = 0 := by
  have p := hX.nonneg l₀ hl₀
  have v := hX.volume l₀ hl₀
  have hk : ∃ k, X k l₀ = l₀ := by
    rw [dewitt_eq] at hin
    have m0 := mul_nonneg (p 0) (p 1)
    have m1 := mul_nonneg (p 1) (p 2)
    have m2 := mul_nonneg (p 2) (p 0)
    have z0 : X 0 l₀ * X 1 l₀ = 0 := by linarith
    have z1 : X 1 l₀ * X 2 l₀ = 0 := by linarith
    have z2 : X 2 l₀ * X 0 l₀ = 0 := by linarith
    rcases mul_eq_zero.1 z0 with e | e
    · rcases mul_eq_zero.1 z1 with e' | e'
      · exact ⟨2, by linarith⟩
      · exact ⟨1, by linarith⟩
    · rcases mul_eq_zero.1 z2 with e' | e'
      · exact ⟨0, by linarith⟩
      · exact ⟨2, by linarith⟩
  obtain ⟨k, hk⟩ := hk
  refine ⟨k, fun l hl hll => ?_⟩
  have q := hX.nonneg l hl
  have v' := hX.volume l hl
  have s := hX.slope l l₀ hl hll k
  have q0 := q 0
  have q1 := q 1
  have q2 := q 2
  have hle : l ≤ X k l := by linarith
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hle ⊢ <;> refine ⟨by linarith, fun j hj => ?_⟩ <;>
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢ <;>
      first
      | exact absurd rfl hj
      | linarith

/-- The law at one time inside the cone: a null line comes in, and goes out after a product of wall reflections that fixes the point. -/
theorem ConeBilliard.law {l₀ : ℝ} (hl₀ : 0 < l₀) (hin : dewitt (fun i => X i l₀) < 0) :
    ∃ ε > 0, ∃ (v : Fin 3 → ℝ) (c : ℝ) (R : (Fin 3 → ℝ) → Fin 3 → ℝ) (g : Equiv.Perm ℍ), dewitt v = 0 ∧ ∑ i, v i = 1 ∧
      0 < c ∧ WallWord R g ∧
      (∀ l ∈ Icc (l₀ - ε) l₀, (fun i => X i l) = fun i => X i l₀ + v i * (l - l₀)) ∧
      ∀ l ∈ Icc l₀ (l₀ + ε), (fun i => X i l) = R fun i => X i l₀ + v i * (c * (l - l₀)) := by
  by_cases hz : ∃ i, X i l₀ = 0
  · obtain ⟨i, hi⟩ := hz
    obtain ⟨ε, hε, v, hv, hv1, -, hvc, hl, hr⟩ := hX.bounce l₀ hl₀ i hi (one_zero (hX.nonneg l₀ hl₀) hin hi)
    refine ⟨ε, hε, v, 1 / (1 + 2 * v i), _, _, hv, hv1, by positivity, WallWord.single i, fun l hl' => funext (hl l hl'),
      fun l hl' => ?_⟩
    rw [reflect_line i hi]
    funext j
    rw [hr l hl' j]
    ring
  · push Not at hz
    obtain ⟨ε, hε, v, hv, hv1, hl⟩ := hX.free l₀ hl₀ fun i => lt_of_le_of_ne (hX.nonneg l₀ hl₀ i) (hz i).symm
    refine ⟨ε, hε, v, 1, id, 1, hv, hv1, one_pos, WallWord.one, fun l hl' => funext (hl l ⟨hl'.1, by linarith [hl'.2]⟩),
      fun l hl' => ?_⟩
    funext i
    rw [hl l ⟨by linarith [hl'.1], hl'.2⟩ i, one_mul]; rfl

/-- **Unfolding**: from a time inside the cone on, the path is one null line, folded by products of the wall reflections. -/
theorem ConeBilliard.unfold {l₁ : ℝ} (hl₁ : 0 < l₁) (hin : dewitt (fun i => X i l₁) < 0) :
    ∃ v : Fin 3 → ℝ, dewitt v = 0 ∧ 0 < ∑ i, v i ∧ ∀ l, l₁ ≤ l → ∃ (R : (Fin 3 → ℝ) → Fin 3 → ℝ) (g : Equiv.Perm ℍ) (r : ℝ),
      WallWord R g ∧ 0 ≤ r ∧ (fun i => X i l) = R fun i => X i l₁ + v i * r := by
  -- the first line
  obtain ⟨v, hv, hv1, ε₁, hε₁, hfirst⟩ : ∃ v : Fin 3 → ℝ, dewitt v = 0 ∧ ∑ i, v i = 1 ∧ ∃ ε > 0, ∀ l ∈ Icc l₁ (l₁ + ε),
      (fun i => X i l) = fun i => X i l₁ + v i * (l - l₁) := by
    by_cases hz : ∃ i, X i l₁ = 0
    · obtain ⟨i, hi⟩ := hz
      obtain ⟨ε, hε, v, hv, hv1, -, hvc, -, hr⟩ := hX.bounce l₁ hl₁ i hi (one_zero (hX.nonneg l₁ hl₁) hin hi)
      refine ⟨fun j => reflect3 (curvWall i) v j / (1 + 2 * v i), ?_, ?_, ε, hε, fun l hl => funext (hr l hl)⟩
      · rw [dewitt_div]
        have : dewitt (reflect3 (curvWall i) v) = dewitt v := by
          rw [reflect_curvWall, dewitt_eq, dewitt_eq]
          fin_cases i <;> simp <;> ring
        rw [this, hv, zero_div]
      · rw [← Finset.sum_div, sum_reflect, hv1, div_self hvc.ne']
    · push Not at hz
      obtain ⟨ε, hε, v, hv, hv1, hl⟩ := hX.free l₁ hl₁ fun i => lt_of_le_of_ne (hX.nonneg l₁ hl₁ i) (hz i).symm
      exact ⟨v, hv, hv1, ε, hε, fun l hl' => funext (hl l ⟨by linarith [hl'.1], hl'.2⟩)⟩
  refine ⟨v, hv, by rw [hv1]; exact one_pos, ?_⟩
  -- the statement that is carried along: near the right of `l₂` the path is the folded line
  set Q : ℝ → Prop := fun l₂ => ∃ (R : (Fin 3 → ℝ) → Fin 3 → ℝ) (g : Equiv.Perm ℍ) (r c ε : ℝ), WallWord R g ∧ 0 ≤ r ∧
    0 < c ∧ 0 < ε ∧ ∀ l ∈ Icc l₂ (l₂ + ε), (fun i => X i l) = R fun i => X i l₁ + v i * (r + c * (l - l₂)) with hQ
  have hopen : ∀ l₂, Q l₂ → ∃ ε > 0, ∀ l ∈ Ico l₂ (l₂ + ε), Q l := by
    rintro l₂ ⟨R, g, r, c, ε, hR, hr, hc, hε, hl⟩
    refine ⟨ε, hε, fun l hl' => ⟨R, g, r + c * (l - l₂), c, l₂ + ε - l, hR,
      add_nonneg hr (mul_nonneg hc.le (by linarith [hl'.1])), hc, by linarith [hl'.2], fun l' hl'' => ?_⟩⟩
    rw [hl l' ⟨by linarith [hl'.1, hl''.1], by linarith [hl''.2]⟩]
    congr 1; funext i; ring
  have hstep : ∀ L, l₁ < L → (∀ l ∈ Ico l₁ L, Q l) → Q L := by
    intro L hL hall
    have hL0 := hl₁.trans hL
    obtain ⟨ε, hε, w, c₁, R₁, g₁, hw, -, hc₁, hR₁, hleft, hright⟩ :=
      hX.law hL0 ((hX.deeper hl₁ hL.le).trans_lt hin)
    set l₂ := max l₁ (L - ε) with hl₂
    have h2L : l₂ < L := max_lt hL (by linarith)
    obtain ⟨R, g, r, c, ε', hR, hr, hc, hε', hl⟩ := hall l₂ ⟨le_max_left _ _, h2L⟩
    set d := min ε' (L - l₂) with hd
    have hd0 : 0 < d := lt_min hε' (by linarith)
    have hd1 : d ≤ ε' := min_le_left _ _
    have hd2 : d ≤ L - l₂ := min_le_right _ _
    have h2ε : L - ε ≤ l₂ := le_max_right _ _
    -- the two descriptions of the path at `l₂` and `l₂ + d`
    have a1 := (hleft l₂ ⟨h2ε, h2L.le⟩).symm.trans (hl l₂ ⟨le_rfl, by linarith⟩)
    have a2 := (hleft (l₂ + d) ⟨by linarith, by linarith⟩).symm.trans (hl (l₂ + d) ⟨by linarith, by linarith⟩)
    rw [hR.line] at a1 a2
    have hslope : ∀ i, w i = c * R v i := fun i => by
      have b1 := congrFun a1 i
      have b2 := congrFun a2 i
      beta_reduce at b1 b2
      have b3 : d * (w i - c * R v i) = 0 := by linear_combination b2 - b1
      linarith [(mul_eq_zero.1 b3).resolve_left hd0.ne']
    have hpt : ∀ i, X i L = R (fun i => X i l₁) i + R v i * (r + c * (L - l₂)) := fun i => by
      have b1 := congrFun a1 i
      beta_reduce at b1
      have := hslope i
      linear_combination b1 + (L - l₂) * this
    refine ⟨R₁ ∘ R, g₁ * g, r + c * (L - l₂), c * c₁, ε, hR₁.comp hR,
      add_nonneg hr (mul_nonneg hc.le (by linarith)), mul_pos hc hc₁, hε, fun l hl' => ?_⟩
    rw [hright l hl', Function.comp, hR.line]
    congr 1; funext i
    rw [hpt i, hslope i]; ring
  have hall : ∀ l, l₁ ≤ l → Q l := by
    by_contra hc
    push Not at hc
    obtain ⟨l₂, h2, hbad⟩ := hc
    set S := {l | l₁ ≤ l ∧ ¬ Q l} with hS
    have hne : S.Nonempty := ⟨l₂, h2, hbad⟩
    have hbdd : BddBelow S := ⟨l₁, fun l hl => hl.1⟩
    have hinf : l₁ ≤ sInf S := le_csInf hne fun l hl => hl.1
    have hbefore : ∀ l ∈ Ico l₁ (sInf S), Q l := fun l hl => by
      by_contra hc
      exact absurd (csInf_le hbdd ⟨hl.1, hc⟩) (not_le.2 hl.2)
    have hQinf : Q (sInf S) := by
      rcases hinf.eq_or_lt with e | e
      · rw [← e]
        refine ⟨id, 1, 0, 1, ε₁, WallWord.one, le_rfl, one_pos, hε₁, fun l hl => ?_⟩
        rw [hfirst l hl]; funext i; simp
      · exact hstep _ e hbefore
    obtain ⟨ε, hε, hafter⟩ := hopen _ hQinf
    obtain ⟨l, hl, hlt⟩ := exists_lt_of_csInf_lt hne (by linarith : sInf S < sInf S + ε)
    exact hl.2 (hafter l ⟨csInf_le hbdd hl, hlt⟩)
  intro l hl
  obtain ⟨R, g, r, c, ε, hR, hr, -, hε, h1⟩ := hall l hl
  refine ⟨R, g, r, hR, hr, ?_⟩
  rw [h1 l ⟨le_rfl, by linarith⟩]; simp

/-- **The point of the billiard moves on one geodesic of the half-plane, folded by the reflections in the walls.** From a time `l₁` inside
the cone on there is one geodesic `γ` of `(dx² + dy²)/y²` of unit speed such that at each `l` the point is the image, under an element
of the group generated by `wallRefl 0, 1, 2`, of `γ` at the parameter `log s(l)`. -/
theorem ConeBilliard.geodesic {l₁ : ℝ} (hl₁ : 0 < l₁) (hin : dewitt (fun i => X i l₁) < 0) :
    ∃ γ : ℝ → Coord 2, UnitGeodesic γ ∧ ∀ l, l₁ ≤ l → ∃ g ∈ Subgroup.closure (Set.range wallRefl), ∃ z : ℍ,
      toCoord z = γ (log (sOf fun i => X i l)) ∧ planePt (fun i => X i l) = g z := by
  obtain ⟨v, hv, hs, hall⟩ := hX.unfold hl₁ hin
  obtain ⟨γ, hγ, h1, c, hc, hform⟩ := line_geodesic (A := fun i => X i l₁) (hX.nonneg l₁ hl₁) hin hv hs
  refine ⟨γ, hγ, fun l hl => ?_⟩
  obtain ⟨R, g, r, hR, hr, e⟩ := hall l hl
  have h2 : dewitt (fun i => X i l₁ + v i * r) < 0 := by
    rw [hform]
    have := mul_nonneg hc.le hr
    linarith
  obtain ⟨h3, h4⟩ := h1 r h2
  obtain ⟨-, h5, h6⟩ := hR.point h3
  exact ⟨g, hR.mem, _, by rw [e, h6]; exact h4, by rw [e]; exact h5⟩

end

/-! ## 4. In the tile -/

/-- The closed tile `0 ≤ x ≤ ½`, `x² + y² ≥ 1`. -/
def closedTile : Set ℍ := {z | 0 ≤ z.re ∧ z.re ≤ 1 / 2 ∧ 1 ≤ z.re ^ 2 + z.im ^ 2}

/-- The point of the scale factors taken in increasing order. -/
def foldPt (x : Fin 3 → ℝ) : ℍ := planePt fun i => x (Tuple.sort x i)

/-- **Ordering the axes folds the big table into the tile**, by an element of the relabelling group. -/
theorem foldPt_mem {x : Coord 3} (hx : ∀ i, 0 ≤ x i) (hin : dewitt x < 0) :
    foldPt x ∈ closedTile ∧ ∃ g ∈ relabelGroup, foldPt x = g (planePt x) := by
  have hn := mem_nappe_of_nonneg hx hin
  have hs := sOf_pos hn
  obtain ⟨g, hg, h⟩ := exists_relabel (Tuple.sort x)
  have hm : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
  have e : (fun i => x (Tuple.sort x i)) = betaOf (sOf x) (g (planePt x)) := by
    rw [h, betaOf_planePt hn]
  have ef : foldPt x = g (planePt x) := by rw [foldPt, e, planePt_betaOf hs]
  refine ⟨?_, g, hg, ef⟩
  rw [ef]
  set z := g (planePt x) with hz
  have h0 : 0 ≤ betaOf (sOf x) z 0 := by rw [← congrFun e 0]; exact hx _
  have h1 : betaOf (sOf x) z 0 ≤ betaOf (sOf x) z 1 := by
    rw [← congrFun e 0, ← congrFun e 1]; exact hm (by decide : (0 : Fin 3) ≤ 1)
  have h2 : betaOf (sOf x) z 1 ≤ betaOf (sOf x) z 2 := by
    rw [← congrFun e 1, ← congrFun e 2]; exact hm (by decide : (1 : Fin 3) ≤ 2)
  have hc : 0 < sOf x / z.im := div_pos hs z.im_pos
  have e0 : betaOf (sOf x) z 0 = sOf x / z.im * z.re := by show sOf x * z.re / z.im = _; ring
  have e1 : betaOf (sOf x) z 1 = sOf x / z.im * (1 - z.re) := by show sOf x * (1 - z.re) / z.im = _; ring
  have e2 : betaOf (sOf x) z 2 = sOf x / z.im * (z.re ^ 2 + z.im ^ 2 - z.re) := by
    show sOf x * (z.re * (z.re - 1) + z.im ^ 2) / z.im = _; ring
  rw [e0] at h0 h1
  rw [e1] at h1 h2
  rw [e2] at h2
  have k0 := (mul_nonneg_iff_of_pos_left hc).1 h0
  have k1 := le_of_mul_le_mul_left h1 hc
  have k2 := le_of_mul_le_mul_left h2 hc
  exact ⟨k0, by linarith, by linarith⟩

/-- The tile and the closed tile. -/
theorem tile_subset_closedTile : RH.BilliardBound.tile ⊆ closedTile := by
  rintro z ⟨h0, h1, h2⟩
  rw [Complex.normSq_apply] at h2
  have h2' : 1 < z.re * z.re + z.im * z.im := h2
  exact ⟨h0.le, h1.le, by nlinarith⟩

theorem wallGroup_le : Subgroup.closure (Set.range wallRefl) ≤ W := by
  rw [← closure_eq_W]
  exact Subgroup.closure_mono Set.subset_union_left

/-- **The billiard of the record's table**: with the scale factors in increasing order the point stays in the closed tile, and from a time
inside the cone on it is one geodesic of the half-plane, folded into the tile by elements of `RH.BilliardBound.W`. -/
theorem ConeBilliard.tile_geodesic {X : Fin 3 → ℝ → ℝ} (hX : ConeBilliard X) {l₁ : ℝ} (hl₁ : 0 < l₁)
    (hin : dewitt (fun i => X i l₁) < 0) :
    ∃ γ : ℝ → Coord 2, UnitGeodesic γ ∧ ∀ l, l₁ ≤ l → foldPt (fun i => X i l) ∈ closedTile ∧ ∃ g ∈ W, ∃ z : ℍ,
      toCoord z = γ (log (sOf fun i => X i l)) ∧ foldPt (fun i => X i l) = g z := by
  obtain ⟨γ, hγ, h⟩ := hX.geodesic hl₁ hin
  refine ⟨γ, hγ, fun l hl => ?_⟩
  obtain ⟨g, hg, z, hz, e⟩ := h l hl
  obtain ⟨h1, k, hk, e'⟩ := foldPt_mem (hX.nonneg l (hl₁.trans_le hl)) ((hX.deeper hl₁ hl).trans_lt hin)
  exact ⟨h1, k * g, mul_mem (relabelGroup_le hk) (wallGroup_le hg), z, hz, by rw [e', e]; rfl⟩

end RH.GravityLaw.BianchiNine
