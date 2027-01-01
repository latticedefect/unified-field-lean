import Vendor.Whole.Dec31.OneLoop.PhotonUniverse
import Vendor.Whole.Dec29.GLnGalois.Bound

/-!
# Δ at every prime is a universe that never turns; the Eisenstein series recollapses at the mass of its poles

Tom, 2027-01-01: "delta delisnhe", "Prove it".

At a prime `p` Ramanujan's `Δ` has the Satake pair `γ₁ + γ₂ = τ(p)`, `γ₁γ₂ = p¹¹`: a mode `λ = τ(p)` of a step of degree `q + 1`, `q = p¹¹`.
Deligne's bound `|τ(p)| ≤ 2p^{11/2}` (`RH.Rank16Holonomy.DeligneBound`; in the tree from Weil II, `RH.RamanujanTau.deligneBound_of_towerLefschetz`, and
from constantterm/gln's accepted statements, `RH.GLnGalois.deligneBound_of_gln`) puts it in `OneLoop/UniverseTransfer.lean`'s picture:

* **`tau_sq_ne`**: `τ(p)² ≠ 4p¹¹` at every prime, since `p¹¹` is not a square (the `p`-adic valuation is odd). So `K_p = τ(p)/p^{11/2}` has
  **`K_sq_lt_four`**: `K_p² < 4`, strictly, at every prime.
* **`delta_twisted`**: every aeon of curvature `K_p` with a swap has a twisted time torus: `Δ` at `p` is a universe that never turns, its transfer
  matrix a rotation by the Satake angle (`delta_rotation`).
* **`delta_mass`**: the poles of `Δ`'s propagator at `p`, `p¹¹u² − τ(p)u + 1 = 0`, have `−log|u| = (11/2) log p`.
* **`eisenstein_recollapses`**, **`delta_rapidity_is_mass`**: `E₁₂`'s eigenvalue `σ₁₁(p) = 1 + p¹¹` is the photon of the same step, `K = √q + 1/√q`,
  a boost at the rapidity `(11/2) log p`: the Eisenstein series recollapses at the mass of `Δ`'s poles.
* **`delta_torus`**: the Satake angle is the modulus `sec²(θ_p/2)` of `Δ`'s time torus, 2-isogenous to `e^{2iθ_p}`.
* **`delta_universes_gln`**: all of it on constantterm/gln's accepted statements, with no other input.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeltaUniverse

open RH.TwistedTime RH.LandenJoin RH.CMCorners RH.SheetSwap RH.Propagator

/-! ## Strictness -/

/-- No square is `4p¹¹`: the `p`-adic valuation of the left side is even, of the right side odd. -/
theorem sq_ne_four_pow (p : ℕ) (hp : p.Prime) (z : ℤ) : z ^ 2 ≠ 4 * (p : ℤ) ^ 11 := by
  intro h
  haveI := Fact.mk hp
  have hn : z.natAbs ^ 2 = 4 * p ^ 11 := by
    have := congrArg Int.natAbs h
    rw [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at this
    simpa using this
  have hz : z.natAbs ≠ 0 := by
    intro h0; rw [h0] at hn; have := hp.pos; simp at hn
  have h1 := congrArg (padicValNat p) hn
  rw [show (4 : ℕ) * p ^ 11 = 2 ^ 2 * p ^ 11 by norm_num, padicValNat.mul (by norm_num) (pow_ne_zero 11 hp.ne_zero)] at h1
  simp only [padicValNat.pow, padicValNat_self] at h1
  omega

/-- The normalised eigenvalue of `Δ` at `p`: the curvature of its universe. -/
def K (p : ℕ) : ℝ := (RH.Rank16Holonomy.tau p : ℝ) / √(p : ℝ) ^ 11

theorem sqrt_pow_eleven {p : ℕ} (hp : p.Prime) : √(p : ℝ) ^ 11 = (p : ℝ) ^ ((11 : ℝ) / 2) := by
  have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

/-- **`Δ`'s curvature lies strictly inside the band at every prime.** -/
theorem K_sq_lt_four (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) : K p ^ 2 < 4 := by
  have hb := hD p hp
  rw [← sqrt_pow_eleven hp] at hb
  have hs : 0 < √(p : ℝ) ^ 11 := pow_pos (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)) _
  have hs2 : (√(p : ℝ) ^ 11) ^ 2 = (p : ℝ) ^ 11 := by
    rw [← pow_mul, show 11 * 2 = 2 * 11 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
  have hle : K p ^ 2 ≤ 4 := by
    unfold K
    rw [div_pow, div_le_iff₀ (by positivity)]
    have := sq_abs (RH.Rank16Holonomy.tau p : ℝ)
    nlinarith [abs_nonneg (RH.Rank16Holonomy.tau p : ℝ)]
  refine lt_of_le_of_ne hle fun h => sq_ne_four_pow p hp (RH.Rank16Holonomy.tau p) ?_
  unfold K at h
  rw [div_pow, div_eq_iff (by positivity), hs2] at h
  exact_mod_cast h

/-! ## The universe -/

/-- **`Δ` at every prime is a universe that never turns.** -/
theorem delta_twisted (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) {a : ℂ → ℂ}
    (ha : IsAeon ((K p : ℝ) : ℂ) a) (hs : ∃ s, Shift a (-1) s) : Twisted a :=
  (IsAeon.twisted_iff ha hs (K_sq_lt_four hD hp).ne).2 (K_sq_lt_four hD hp)

/-- Its transfer matrix is a rotation by the Satake angle. -/
theorem delta_rotation (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) :
    ∃ θ : ℝ, K p = 2 * Real.cos θ ∧ Real.sin θ ≠ 0 ∧ ∀ n : ℕ, (RH.OneLoop.Tm (K p) ^ n).trace = 2 * Real.cos (n * θ) := by
  obtain ⟨θ, h1, h2⟩ := (lt_four_iff_rotation (K p)).1 (K_sq_lt_four hD hp)
  exact ⟨θ, h1, h2, by rw [h1]; exact RH.OneLoop.trace_rotation θ⟩

/-- `τ(p)² < 4p¹¹`. -/
theorem tau_sq_lt (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) :
    (RH.Rank16Holonomy.tau p : ℝ) ^ 2 < 4 * ((p : ℝ) ^ 11) := by
  have h := K_sq_lt_four hD hp
  have hs : 0 < √(p : ℝ) ^ 11 := pow_pos (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)) _
  have hs2 : (√(p : ℝ) ^ 11) ^ 2 = (p : ℝ) ^ 11 := by
    rw [← pow_mul, show 11 * 2 = 2 * 11 by norm_num, pow_mul, Real.sq_sqrt (Nat.cast_nonneg p)]
  unfold K at h
  rw [div_pow, div_lt_iff₀ (by positivity), hs2] at h
  exact h

/-- **The mass of `Δ`'s poles at `p` is `(11/2) log p`.** -/
theorem delta_mass (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) {u : ℂ}
    (hu : (((p : ℝ) ^ 11 : ℝ) : ℂ) * u ^ 2 - (RH.Rank16Holonomy.tau p : ℝ) * u + 1 = 0) :
    -Real.log ‖u‖ = 11 / 2 * Real.log p := by
  have hq : (0 : ℝ) < (p : ℝ) ^ 11 := pow_pos (by exact_mod_cast hp.pos) _
  rw [(mode_mass hq (tau_sq_lt hD hp) hu).2, RH.BoostRotation.rapidity, Real.log_pow]
  push_cast; ring

/-- **The Eisenstein series recollapses**: `σ₁₁(p) = 1 + p¹¹` gives `K = √q + 1/√q`, a boost at rapidity `(11/2) log p`. -/
theorem eisenstein_recollapses {p : ℕ} (hp : p.Prime) {a : ℂ → ℂ}
    (hb : IsAeon ((((p : ℝ) ^ 11 + 1) / √((p : ℝ) ^ 11) : ℝ) : ℂ) a) (hs : ∃ s, Shift a (-1) s) :
    (∃ t : ℝ, Shift a (-1) t) ∧ Real.log √((p : ℝ) ^ 11) = 11 / 2 * Real.log p := by
  have hq : (1 : ℝ) < (p : ℝ) ^ 11 := one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by norm_num)
  refine ⟨photon_recollapses_at hq hb hs, ?_⟩
  rw [Real.log_sqrt (by positivity), Real.log_pow]; push_cast; ring

/-- **The recollapse rapidity of `E₁₂` is the mass of `Δ`'s poles.** -/
theorem delta_rapidity_is_mass (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) {u : ℂ}
    (hu : (((p : ℝ) ^ 11 : ℝ) : ℂ) * u ^ 2 - (RH.Rank16Holonomy.tau p : ℝ) * u + 1 = 0) :
    -Real.log ‖u‖ = Real.log √((p : ℝ) ^ 11) := by
  have hq : (1 : ℝ) < (p : ℝ) ^ 11 := one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by norm_num)
  exact (rapidity_is_mass hq (tau_sq_lt hD hp) hu).2.1.trans (rapidity_is_mass hq (tau_sq_lt hD hp) hu).2.2.symm

/-- **`Δ`'s time torus**: the Satake angle at `p` is its modulus `sec²(θ_p/2)`, 2-isogenous to `e^{2iθ_p}`. -/
theorem delta_torus (hD : RH.Rank16Holonomy.DeligneBound) {p : ℕ} (hp : p.Prime) :
    ∃ θ : ℝ, Real.sin θ ≠ 0 ∧ (RH.Rank16Holonomy.tau p : ℝ) / √((p : ℝ) ^ 11) = 2 * Real.cos θ ∧
      crossRatio (tpA θ) (tpB θ) (-tpB θ) (-tpA θ) = landen (Complex.exp (θ * Complex.I)) ∧
      jLegendre (crossRatio (tpA θ) (tpB θ) (-tpB θ) (-tpA θ)) = jSn (turokX (Complex.exp (θ * Complex.I) ^ 2)) ∧
      phi2 (jLegendre (crossRatio (tpA θ) (tpB θ) (-tpB θ) (-tpA θ))) (jLegendre (Complex.exp (θ * Complex.I) ^ 2)) = 0 :=
  mode_torus (pow_pos (by exact_mod_cast hp.pos) _) (tau_sq_lt hD hp)

/-! ## On constantterm/gln's accepted statements -/

/-- **All of it from constantterm/gln's accepted statements**: at every prime `Δ`'s universe never turns, its transfer matrix is a rotation by the
Satake angle, and its poles have the mass `(11/2) log p`. -/
theorem delta_universes_gln (hR : RH.GLnGalois.EigenformRepresentation) (hT : RH.GLnGalois.RepresentationRamanujan) {p : ℕ} (hp : p.Prime) :
    K p ^ 2 < 4 ∧ (∃ θ : ℝ, K p = 2 * Real.cos θ ∧ Real.sin θ ≠ 0 ∧ ∀ n : ℕ, (RH.OneLoop.Tm (K p) ^ n).trace = 2 * Real.cos (n * θ)) ∧
      ∀ u : ℂ, (((p : ℝ) ^ 11 : ℝ) : ℂ) * u ^ 2 - (RH.Rank16Holonomy.tau p : ℝ) * u + 1 = 0 → -Real.log ‖u‖ = 11 / 2 * Real.log p := by
  have hD := RH.GLnGalois.deligneBound_of_gln hR hT
  exact ⟨K_sq_lt_four hD hp, delta_rotation hD hp, fun u hu => delta_mass hD hp hu⟩

end RH.DeltaUniverse
