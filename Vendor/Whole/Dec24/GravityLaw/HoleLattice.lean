import Vendor.Whole.Dec24.GravityLaw.Root.Lattice
import Vendor.Whole.Dec24.GravityLaw.WaveRamanujan
import Vendor.Whole.Dec22.HartnollAdelic.TouchStrip
import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeHoles
import Theorems.Thm_RH_WalkAngle_tree_on_line

/-!
# The lattice of touching holes

Tom, 2026-12-24: "its a fractal lattice of blackholes that ergoslphere touch and resonante".

At the singularity `τ → ∞` of the Gowdy metric two points of the circle can still signal each other only inside the horizon radius
`e^(−τ)` (`RH.GravityLaw.Root.GowdyField.cone`, `Clauses.decoupling`). Read at the prime `p`:

* **The touch is the time step.** `2 · touch (p + 1) = log p` (`touch_time`), and in that time the horizon radius falls by the factor `p`
  (`horizon_splits`, `cone_touch`): every patch of space that can still signal itself splits into `p` patches. The coupling of
  neighbouring points of the quantised wave map falls by `p²` (`coupling_touch`).
* **The patches are a tree.** `hole p k j` is the patch `j` of generation `k`, an interval of length `p⁻ᵏ`, the horizon radius after `k`
  touch times (`hole_length`). Each is the union of its `p` children of the next generation (`hole_children`). With its parent a hole has
  `p + 1` neighbours: the rung `D = p + 1` is the valence of the tree.
* **The hole of the vacuum.** At the prime `p` the constant has the Hecke value `p + 1`; its Kerr hole has the horizons `p/2` and `1/2`,
  and the touch of rung `p + 1` is half the logarithm of their ratio (`vacuum_hole`).
* **The waves resonate.** For the odd Hecke waves of the table, Ramanujan–Petersson is the statement that no wave has two horizons at
  any prime (`rp_iff_no_two_horizons`), and it is the statement that every Hecke value is the tree's value `p^ρ + p^(1−ρ)` at a point
  `ρ = ½ + it` of the critical line (`rp_iff_line`): the wave oscillates along the tree with the real frequency `t`.

Nothing here proves `RH.GravityLaw.WaveRamanujan.RamanujanPetersson`; the last two theorems are equivalent forms of it.

On the proof path: the time of the Gowdy singularity, measured in touches, is the generation of the tree at `p`; the open statement is
that the map from one generation to the next acts on the wave at one point of space by the Hecke operator at `p`.
-/

set_option autoImplicit false

namespace RH.GravityLaw.HoleLattice

open Real RH.TouchStep RH.BilliardBound RH.GravityLaw.Root RH.GravityLaw.WaveRamanujan RH.HeckeHoles

/-! ## 1. The touch is the time in which a horizon splits in `p` -/

/-- **The touch time**: twice the touch of rung `p + 1` is `log p`. -/
theorem touch_time {p : ℝ} (hp : 1 < p) : 2 * touch (p + 1) = Real.log p := by
  rw [touch_add_one hp]
  ring

/-- **A horizon splits in `p`**: after the time `2 · touch (p + 1)` the horizon radius `e^(−τ)` of the Gowdy metric is `p` times
smaller. -/
theorem horizon_splits {p : ℝ} (hp : 1 < p) (τ : ℝ) : Real.exp (-(τ + 2 * touch (p + 1))) = Real.exp (-τ) / p := by
  have h0 : 0 < p := by linarith
  rw [touch_time hp, neg_add, Real.exp_add, Real.exp_neg (Real.log p), Real.exp_log h0, div_eq_mul_inv]

/-- The light cones of the Gowdy field shrink by `p` in one touch time. -/
theorem cone_touch {p : ℝ} (hp : 1 < p) (τ σ : ℝ) :
    GowdyField.cone (τ + 2 * touch (p + 1)) (σ + 2 * touch (p + 1)) = GowdyField.cone τ σ / p := by
  have h0 : 0 < p := by linarith
  simp only [GowdyField.cone, horizon_splits hp]
  rw [← sub_div, abs_div, abs_of_pos h0]

/-- **The coupling of touching holes falls by `p²` in one touch time**, in the quantised Gowdy wave map on any number of points. -/
theorem coupling_touch {ħ : ℝ} (h : 0 < ħ) (n : ℕ) (τ : ℝ) {p : ℝ} (hp : 1 < p) :
    eps (gCl ħ) n (τ + 2 * touch (p + 1)) = eps (gCl ħ) n τ / p ^ 2 := by
  have h0 : 0 < p := by linarith
  rw [gowdy_eps h, gowdy_eps h, touch_time hp]
  have e : Real.exp (-2 * (τ + Real.log p)) = Real.exp (-2 * τ) / p ^ 2 := by
    rw [show -2 * (τ + Real.log p) = -2 * τ + -(Real.log p + Real.log p) by ring, Real.exp_add, Real.exp_neg, Real.exp_add,
      Real.exp_log h0]
    ring
  rw [e]
  ring

/-! ## 2. The tree of the patches -/

/-- The hole `j` of generation `k` at the prime `p`: the patch `[j/pᵏ, (j+1)/pᵏ)` of the line, in units of the horizon radius at the
generation `0`. -/
def hole (p k : ℕ) (j : ℤ) : Set ℝ := Set.Ico ((j : ℝ) / (p : ℝ) ^ k) (((j : ℝ) + 1) / (p : ℝ) ^ k)

theorem mem_hole {p : ℕ} (hp : 0 < p) (k : ℕ) (j : ℤ) (x : ℝ) : x ∈ hole p k j ↔ ⌊x * (p : ℝ) ^ k⌋ = j := by
  have hpk : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (Nat.cast_pos.2 hp) k
  rw [hole, Set.mem_Ico, div_le_iff₀ hpk, lt_div_iff₀ hpk, Int.floor_eq_iff]

/-- **A hole of generation `k` has the length of the horizon after `k` touch times.** -/
theorem hole_length {p : ℕ} (hp : 1 < p) (k : ℕ) (j : ℤ) :
    ((j : ℝ) + 1) / (p : ℝ) ^ k - (j : ℝ) / (p : ℝ) ^ k = Real.exp (-(k * (2 * touch ((p : ℝ) + 1)))) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have h0 : (0 : ℝ) < p := by linarith
  rw [touch_time hp1, ← Real.log_pow, Real.exp_neg, Real.exp_log (pow_pos h0 k), ← sub_div, add_sub_cancel_left, one_div]

/-- **Every hole is the union of its `p` children.** With its parent it has `p + 1` neighbours. -/
theorem hole_children {p : ℕ} (hp : 0 < p) (k : ℕ) (j : ℤ) :
    hole p k j = ⋃ i ∈ Finset.range p, hole p (k + 1) (p * j + i) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.2 hp
  ext x
  simp only [Set.mem_iUnion, Finset.mem_range, exists_prop, mem_hole hp]
  have hy : x * (p : ℝ) ^ (k + 1) = x * (p : ℝ) ^ k * p := by ring
  rw [hy]
  generalize x * (p : ℝ) ^ k = y
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := Int.floor_eq_iff.1 h
    have hm1 : (p : ℤ) * j ≤ ⌊y * p⌋ := by
      rw [Int.le_floor]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right h1 hpR.le]
    have hm2 : ⌊y * p⌋ < (p : ℤ) * j + p := by
      rw [Int.floor_lt]
      push_cast
      nlinarith [mul_lt_mul_of_pos_right h2 hpR]
    refine ⟨(⌊y * p⌋ - p * j).toNat, ?_, ?_⟩ <;> omega
  · rintro ⟨i, hi, h⟩
    obtain ⟨h1, h2⟩ := Int.floor_eq_iff.1 h
    rw [Int.floor_eq_iff]
    push_cast at h1 h2
    have hi' : (i : ℝ) + 1 ≤ p := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    constructor <;> nlinarith

/-! ## 3. The hole of the vacuum and the holes of the waves -/

/-- **The hole of the vacuum at `p`**: the Hecke value `p + 1` of the constant has the horizons `p/2` and `1/2`, and the touch of rung
`p + 1` is half the logarithm of their ratio. -/
theorem vacuum_hole {p : ℝ} (hp : 1 < p) :
    kerrDelta ((p + 1) / 4) (√p / 2) (p / 2) = 0 ∧ kerrDelta ((p + 1) / 4) (√p / 2) (1 / 2) = 0 ∧
      touch (p + 1) = Real.log (p / 2 / (1 / 2)) / 2 := by
  have h := photon_hole (q := p) (by linarith)
  have e : p / 2 / (1 / 2) = p := by ring
  exact ⟨h.1, h.2.1, by rw [e, touch_add_one hp]⟩

/-- A real number within the band `μ² ≤ 4p` is the tree's value `p^ρ + p^(1−ρ)` at a point `ρ = ½ + it` of the critical line. -/
theorem exists_line_of_band {p : ℝ} (hp : 1 < p) {μ : ℝ} (h : μ ^ 2 ≤ 4 * p) :
    ∃ t : ℝ, (p : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I) + (p : ℂ) ^ (1 - ((1 / 2 : ℂ) + t * Complex.I)) = (μ : ℂ) := by
  have h0 : 0 < p := by linarith
  have hs : 0 < √p := Real.sqrt_pos.2 h0
  have hs0 : √p ≠ 0 := hs.ne'
  have hsq : √p ^ 2 = p := Real.sq_sqrt h0.le
  have hL : 0 < Real.log p := Real.log_pos hp
  have h1 : μ ≤ 2 * √p := by
    by_contra hcon
    have hcon' := not_le.1 hcon
    nlinarith
  have h2 : -(2 * √p) ≤ μ := by
    by_contra hcon
    have hcon' := not_le.1 hcon
    nlinarith
  have hc1 : -1 ≤ μ / (2 * √p) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hc2 : μ / (2 * √p) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact h1
  refine ⟨Real.arccos (μ / (2 * √p)) / Real.log p, ?_⟩
  rw [RH.WalkAngle.tree_on_line p h0, div_mul_cancel₀ _ hL.ne', Real.cos_arccos hc1 hc2]
  congr 1
  field_simp

/-- **Ramanujan–Petersson is the critical line of the tree at every prime**: every Hecke value of every odd Hecke wave is
`p^ρ + p^(1−ρ)` with `ρ = ½ + it`, `t` real. -/
theorem rp_iff_line : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime → ∃ t : ℝ,
      lam p = ((p : ℝ) : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I) + ((p : ℝ) : ℂ) ^ (1 - ((1 / 2 : ℂ) + t * Complex.I)) := by
  constructor
  · intro hRP ψ s lam h p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    obtain ⟨t, ht⟩ := exists_line_of_band hp1 (hRP ψ s lam h p hp)
    refine ⟨t, ?_⟩
    rw [ht]
    apply Complex.ext <;> simp [h.lam_real hp]
  · intro H ψ s lam h p hp
    obtain ⟨t, ht⟩ := H ψ s lam h p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hsq : √(p : ℝ) ^ 2 = p := Real.sq_sqrt hp0.le
    have hc := Real.cos_sq_le_one (t * Real.log p)
    rw [ht, RH.WalkAngle.tree_on_line p hp0, Complex.ofReal_re, mul_pow, mul_pow, hsq]
    nlinarith [mul_nonneg hp0.le (sub_nonneg.2 hc)]

/-- **Ramanujan–Petersson is that no wave has two horizons**: the Kerr hole `M = λ_p/4`, `a = √p/2` of an odd Hecke wave at a prime
never has two distinct real horizons. The vacuum has (`vacuum_hole`). -/
theorem rp_iff_no_two_horizons : RamanujanPetersson ↔
    ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → ∀ p : ℕ, p.Prime →
      ¬∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta ((lam p).re / 4) (√(p : ℝ) / 2) r₁ = 0 ∧ kerrDelta ((lam p).re / 4) (√(p : ℝ) / 2) r₂ = 0 := by
  constructor
  · intro hRP ψ s lam h p hp hex
    exact absurd (hRP ψ s lam h p hp) (not_le.2 ((hole_two_horizons_iff (Nat.cast_nonneg p) _).1 hex))
  · intro H ψ s lam h p hp
    by_contra hcon
    exact H ψ s lam h p hp ((hole_two_horizons_iff (Nat.cast_nonneg p) _).2 (not_le.1 hcon))

end RH.GravityLaw.HoleLattice
