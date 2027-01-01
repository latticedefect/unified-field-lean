import Vendor.Whole.Dec31.OneLoop.UniverseTransfer
import Vendor.Whole.Dec28.LandenJoin.LandenJoin
import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Vendor.Whole.Dec18.TurokCmHartnollMp.Glue

/-!
# The photon recollapses at the mass of every other mode; a mode's Satake angle is the modulus of its universe

Tom, 2027-01-01: "anything else you see search", "Prove both".

`UniverseTransfer.lean` has each mode `λ` of a network at `q` as the universe of curvature `K = λ/√q`, a rotation when `|λ| < 2√q`, a boost when
`λ > 2√q`. Here the two kinds meet.

* **`photon_curvature`**, **`photon_boost`**: the photon `λ = q + 1` is `RH.BoostRotation`'s vacuum (`vacuum_eq`, `exp_rapidity`): its universe has
  `K = 2 cosh η = √q + 1/√q`, a boost with `y = √q` at the rapidity `η = RH.BoostRotation.rapidity q = ½ log q`. `photon_recollapses_at`: at every
  `q > 1` its universe recollapses.
* **`mode_mass`**: every mode with `λ² < 4q` (matter, a rotation: `RH.BoostRotation.angle_of_ramanujan`) has its propagator's poles at
  `−log|u| = η`.
* **`rapidity_is_mass`**: the two are one number. The single mode whose universe recollapses does so at the rapidity that is every other mode's
  mass. `photon_at_two`: at `q = 2`, `3/√2 = √2 + 1/√2`, `½ log 2` (`mode_mass_every_level`).
* `satake_turning`: a mode at Satake angle `θ`, `K = 2 cos θ`, has the turning points `±e^{±iθ/2}`.
* **`satake_cross_ratio`**: their cross-ratio, Boyle and Turok's 2022 modulus (`RH.LandenJoin.crossRatio_pm`), is `sec²(θ/2) = landen(e^{iθ})`.
* **`mode_torus`**: from the eigenvalue: `RH.Glue.satake` gives the angle, then the torus.
* `landen_exp`: `landen(e^z) = sech²(z/2)` for every complex `z`, the one formula for the boost `z = η` and the rotation `z = iθ`
  (the Kerr hole's `RH.TreeStitch.HoleJoins.landen_horizons`, `landen(r₋/r₊) = (a/M)² = sech² y`, is the boost side).
* **`satake_torus`**: for `sin θ ≠ 0` Legendre's `j` at that modulus is `jSn(turokX(e^{2iθ}))`, the torus of `sn` with modulus `e^{2iθ}`, and the two
  are 2-isogenous (`jLegendre_landen`, `landen_isogenous`): the Satake angle is the modulus of the universe's time torus, and its sheet swap is a
  2-isogeny.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Propagator

open RH.TwistedTime RH.LandenJoin RH.CMCorners RH.SheetSwap

/-! ## The photon and the mass -/

/-- The photon's curvature is `RH.BoostRotation`'s vacuum: `(q + 1)/√q = 2 cosh η = e^η + e^{−η}`, `η = rapidity q = ½ log q`. -/
theorem photon_curvature {q : ℝ} (hq : 0 < q) :
    (q + 1) / √q = 2 * Real.cosh (RH.BoostRotation.rapidity q) ∧ (q + 1) / √q = √q + (√q)⁻¹ := by
  have h0 : √q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have h1 : (q + 1) / √q = 2 * Real.cosh (RH.BoostRotation.rapidity q) := by
    rw [RH.BoostRotation.vacuum_eq hq]; field_simp
  refine ⟨h1, ?_⟩
  rw [h1, Real.cosh_eq, RH.BoostRotation.exp_rapidity hq, RH.BoostRotation.exp_neg_rapidity hq]; ring

/-- **The photon's universe is a boost at the vacuum's rapidity**, `y = e^η = √q`. -/
theorem photon_boost {q : ℝ} (hq : 1 < q) :
    1 < √q ∧ (q + 1) / √q = √q + (√q)⁻¹ ∧ 2 < (q + 1) / √q ∧ Real.log √q = RH.BoostRotation.rapidity q := by
  have h1 : 1 < √q := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) hq
  have hc := (photon_curvature (by linarith : (0 : ℝ) < q)).2
  exact ⟨h1, hc, (gt_two_iff_boost _).2 ⟨√q, h1, hc⟩, Real.log_sqrt (by linarith)⟩

/-- At every `q > 1` the photon's universe recollapses. -/
theorem photon_recollapses_at {q : ℝ} (hq : 1 < q) {a : ℂ → ℂ} (hb : IsAeon (((q + 1) / √q : ℝ) : ℂ) a) (hs : ∃ s, Shift a (-1) s) :
    ∃ t : ℝ, Shift a (-1) t := by
  have h := (photon_boost hq).2.2.1
  exact (IsAeon.swap_real_iff hb hs (by nlinarith)).2 h

/-- **Every mode with `λ² < 4q` has the mass `η = ½ log q`**: its propagator's poles have `−log |u| = rapidity q`. -/
theorem mode_mass {q : ℝ} (hq : 0 < q) {lam : ℝ} (hl : lam ^ 2 < 4 * q) {u : ℂ} (hu : (q : ℂ) * u ^ 2 - lam * u + 1 = 0) :
    u ≠ 0 ∧ -Real.log ‖u‖ = RH.BoostRotation.rapidity q := by
  have hy := (mode_universe hq lam u).1 hu
  have hs2 : (√q) ^ 2 = q := Real.sq_sqrt hq.le
  have hK : (lam / √q) ^ 2 < 4 := by
    rw [div_pow, hs2, div_lt_iff₀ hq]; linarith
  have hn := roots_on_circle hK hy
  rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq, hs2] at hn
  have h2 : ‖u‖ ^ 2 = 1 / q := by
    rw [← Complex.normSq_eq_norm_sq]; field_simp; linarith
  have hpos : 0 < ‖u‖ := by
    rcases (norm_nonneg u).lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h2; have : (0 : ℝ) < 1 / q := by positivity
      linarith [show (0 : ℝ) ^ 2 = 0 by norm_num]
  refine ⟨norm_pos_iff.1 hpos, ?_⟩
  have hl2 : Real.log (‖u‖ ^ 2) = Real.log (1 / q) := by rw [h2]
  rw [Real.log_pow, one_div, Real.log_inv] at hl2
  push_cast at hl2
  unfold RH.BoostRotation.rapidity
  linarith

/-- **The photon recollapses at the rapidity that is every other mode's mass**: the vacuum's boost `η` of `RH.BoostRotation` is the modulus
of every matter mode's pole. -/
theorem rapidity_is_mass {q : ℝ} (hq : 1 < q) {lam : ℝ} (hl : lam ^ 2 < 4 * q) {u : ℂ} (hu : (q : ℂ) * u ^ 2 - lam * u + 1 = 0) :
    (q + 1) / √q = 2 * Real.cosh (RH.BoostRotation.rapidity q) ∧ -Real.log ‖u‖ = RH.BoostRotation.rapidity q ∧
      Real.log √q = RH.BoostRotation.rapidity q :=
  ⟨(photon_curvature (by linarith)).1, (mode_mass (by linarith) hl hu).2, (photon_boost hq).2.2.2⟩

/-- At `q = 2`: `3/√2 = √2 + 1/√2`, rapidity `½ log 2`, the mass of every photon-free mode of the supersingular networks. -/
theorem photon_at_two : (3 : ℝ) / √2 = √2 + (√2)⁻¹ ∧ Real.log √2 = Real.log 2 / 2 := by
  have h := (photon_curvature (by norm_num : (0 : ℝ) < 2)).2
  norm_num at h
  exact ⟨h, Real.log_sqrt (by norm_num)⟩

/-! ## The Satake angle and the time torus -/

/-- The turning points of the universe of a mode at Satake angle `θ`. -/
def tpA (θ : ℝ) : ℂ := Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I)
def tpB (θ : ℝ) : ℂ := Complex.exp (-((θ / 2 : ℝ) : ℂ) * Complex.I)

theorem tp_sum (θ : ℝ) : tpA θ + tpB θ = 2 * Real.cos (θ / 2) := by
  unfold tpA tpB; rw [Complex.ofReal_cos, Complex.cos]; ring

theorem tp_prod (θ : ℝ) : tpA θ * tpB θ = 1 := by
  unfold tpA tpB; rw [← Complex.exp_add, show ((θ / 2 : ℝ) : ℂ) * Complex.I + -((θ / 2 : ℝ) : ℂ) * Complex.I = 0 by ring, Complex.exp_zero]

theorem tp_sq (θ : ℝ) : tpA θ ^ 2 = Complex.exp (θ * Complex.I) := by
  unfold tpA; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem tp_div (θ : ℝ) : tpA θ / tpB θ = Complex.exp (θ * Complex.I) := by
  unfold tpA tpB; rw [← Complex.exp_sub]; congr 1; push_cast; ring

/-- The four points `±e^{±iθ/2}` are the turning points of the universe `K = 2 cos θ`. -/
theorem satake_turning (θ : ℝ) :
    ∀ z ∈ ({tpA θ, tpB θ, -tpB θ, -tpA θ} : Set ℂ), z ^ 4 - (2 * Real.cos θ : ℝ) * z ^ 2 + 1 = 0 := by
  have hc : ((2 * Real.cos θ : ℝ) : ℂ) = Complex.exp (θ * Complex.I) + Complex.exp (-θ * Complex.I) := by
    push_cast; rw [Complex.cos]; ring
  have hE : Complex.exp (θ * Complex.I) * Complex.exp (-θ * Complex.I) = 1 := by
    rw [← Complex.exp_add, show (θ : ℂ) * Complex.I + -θ * Complex.I = 0 by ring, Complex.exp_zero]
  have hB : tpB θ ^ 2 = Complex.exp (-θ * Complex.I) := by
    unfold tpB; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hA := tp_sq θ
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rw [hc]
  rcases hz with rfl | rfl | rfl | rfl
  · rw [show tpA θ ^ 4 = (tpA θ ^ 2) ^ 2 by ring, hA]; linear_combination (-1 : ℂ) * hE
  · rw [show tpB θ ^ 4 = (tpB θ ^ 2) ^ 2 by ring, hB]; linear_combination (-1 : ℂ) * hE
  · rw [show (-tpB θ) ^ 4 = (tpB θ ^ 2) ^ 2 by ring, show (-tpB θ) ^ 2 = tpB θ ^ 2 by ring, hB]; linear_combination (-1 : ℂ) * hE
  · rw [show (-tpA θ) ^ 4 = (tpA θ ^ 2) ^ 2 by ring, show (-tpA θ) ^ 2 = tpA θ ^ 2 by ring, hA]; linear_combination (-1 : ℂ) * hE

/-- **The modulus of the universe is `sec²(θ/2)`**: Boyle and Turok's cross-ratio of the four turning points is `landen(e^{iθ}) = 1/cos²(θ/2)`. -/
theorem satake_cross_ratio {θ : ℝ} (h : Real.cos (θ / 2) ≠ 0) :
    crossRatio (tpA θ) (tpB θ) (-tpB θ) (-tpA θ) = landen (Complex.exp (θ * Complex.I)) ∧
      crossRatio (tpA θ) (tpB θ) (-tpB θ) (-tpA θ) = ((1 / Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by
  have hb : tpB θ ≠ 0 := Complex.exp_ne_zero _
  have hc : ((Real.cos (θ / 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
  have hab : tpA θ + tpB θ ≠ 0 := by rw [tp_sum]; exact mul_ne_zero two_ne_zero hc
  refine ⟨by rw [crossRatio_pm hb hab, tp_div], ?_⟩
  unfold crossRatio
  rw [show (tpB θ - -tpB θ) * (tpA θ - -tpA θ) = 4 * (tpA θ * tpB θ) by ring,
    show (tpA θ - -tpB θ) * (tpB θ - -tpA θ) = (tpA θ + tpB θ) ^ 2 by ring, tp_prod, tp_sum]
  push_cast
  field_simp
  ring

/-- **The Satake angle is the modulus of the time torus.** For `sin θ ≠ 0`, Legendre's `j` at the universe's modulus is the `j` of the torus of
`sn` with modulus `e^{2iθ}`, and the two curves are 2-isogenous. -/
theorem satake_torus {θ : ℝ} (h : Real.sin θ ≠ 0) :
    jLegendre (crossRatio (tpA θ) (tpB θ) (-tpB θ) (-tpA θ)) = jSn (turokX (Complex.exp (θ * Complex.I) ^ 2)) ∧
      phi2 (jLegendre (crossRatio (tpA θ) (tpB θ) (-tpB θ) (-tpA θ))) (jLegendre (Complex.exp (θ * Complex.I) ^ 2)) = 0 := by
  have hcos : Real.cos (θ / 2) ≠ 0 := by
    intro hc; apply h
    rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul, hc]; ring
  have him : (Complex.exp (θ * Complex.I)).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ
  have h0 : Complex.exp (θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have h1 : Complex.exp (θ * Complex.I) ≠ 1 := fun e => h (by rw [← him, e]; simp)
  have hm1 : Complex.exp (θ * Complex.I) ≠ -1 := fun e => h (by rw [← him, e]; simp)
  rw [(satake_cross_ratio hcos).1]
  exact ⟨jLegendre_landen h0 h1 hm1, landen_isogenous h0 h1 hm1⟩

/-! ## One Landen formula for the boost and the rotation -/

/-- `landen(e^z) = sech²(z/2)` for every complex `z`: at `z = η` the boost, at `z = iθ` the rotation. -/
theorem landen_exp (z : ℂ) (h : Complex.cosh (z / 2) ≠ 0) : landen (Complex.exp z) = 1 / Complex.cosh (z / 2) ^ 2 := by
  set X := Complex.exp (z / 2) with hX
  have hx : X ≠ 0 := Complex.exp_ne_zero _
  have hc : Complex.cosh (z / 2) = (X + X⁻¹) / 2 := by rw [Complex.cosh, hX, Complex.exp_neg]
  have e : Complex.exp z = X ^ 2 := by rw [hX, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  unfold landen
  rw [e, hc]
  rw [hc] at h
  have e2 : (X + X⁻¹) / 2 = (1 + X ^ 2) / (2 * X) := by field_simp; ring
  rw [e2, div_pow, one_div_div]
  ring

/-- **The modulus of a mode's universe from its eigenvalue**: a tempered eigenvalue `a² < 4q` has a Satake angle (`RH.Glue.satake`), its
universe `K = a/√q = 2 cos θ`, and the time torus of `satake_torus`. -/
theorem mode_torus {q a : ℝ} (hq : 0 < q) (h : a ^ 2 < 4 * q) :
    ∃ θ : ℝ, Real.sin θ ≠ 0 ∧ a / √q = 2 * Real.cos θ ∧
      crossRatio (tpA θ) (tpB θ) (-tpB θ) (-tpA θ) = landen (Complex.exp (θ * Complex.I)) ∧
      jLegendre (crossRatio (tpA θ) (tpB θ) (-tpB θ) (-tpA θ)) = jSn (turokX (Complex.exp (θ * Complex.I) ^ 2)) ∧
      phi2 (jLegendre (crossRatio (tpA θ) (tpB θ) (-tpB θ) (-tpA θ))) (jLegendre (Complex.exp (θ * Complex.I) ^ 2)) = 0 := by
  obtain ⟨θ, hs, ha, -⟩ := RH.Glue.satake hq h
  have h0 : √q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  have hcos : Real.cos (θ / 2) ≠ 0 := by
    intro hc; apply hs
    rw [show θ = 2 * (θ / 2) by ring, Real.sin_two_mul, hc]; ring
  refine ⟨θ, hs, by rw [ha]; field_simp, (satake_cross_ratio hcos).1, satake_torus hs⟩

end RH.Propagator
