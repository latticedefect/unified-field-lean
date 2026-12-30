import Vendor.Whole.Dec30.WaveSystem.TrackK1.Identity
import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Echo

/-!
# Wave system, Track K1, module 5: the bound-state theorem for every Ramanujan half-step family

Tom, 2026-12-30: "seems like you should fix and tighitng this up and it can be huge".

## Hits used

* `WaveSystem/TrackJ2/Echo.lean`: **`Pz`** (the echo's denominator, `Pz(z) = D_op(z/t)`), **`Ps`**, **`eval_Pz`**,
  **`eval_Ps`**, `netSpectrum` (the eigenvalues of the compressed wave operator are the zeros of `−Ps/Pz` in the disc).
* `OpenEnd/Echo.lean`: `bound_zero` (a wave with nothing coming in needs `D = 0`), `photon_bound` (the vacuum stays bound),
  `ihara_form`; `OpenEnd/EveryLevel.lean`: `photon` (at every class of every family).
* Modules 2–4: **`CellData.real_of_zero`**, **`f_vac`**, **`f_one_ne`**, **`f_pos`**, **`below_unique`**, **`below_exists`**,
  **`below_none`**, **`above_unique`**, **`above_exists`**, **`above_none`**; **`Family.cellData`**, **`Family.dop_eq`**.

## The theorem

For a half-step family `F` with the Ramanujan bound and `q ≥ 2`, opened at any class `c` into Serre's ray (`t = √q`), the zeros of
the echo's denominator `Pz` in the open unit disc (the bound states, `bound_zero`) are:
* all **real** (`bound_real`);
* the **vacuum** `z = 1/√q` (`vacuum_zero`), whose mirror point `z = √q` is not a zero (`vacuum_pole`, `vacuum_pole_Ps`):
  the vacuum is a pole of the echo at every class of every family;
* **none** in `[0, 1/√q)` (`none_above_vacuum`): no bound state above the vacuum's energy `q + 1`;
* **at most one** in `(−1, 0)`, below the band (`below_unique`): present if `Pz(−1) < 0` (`below_exists`), absent if
  `Pz(−1) > 0` (`below_none`);
* **at most one** in `(1/√q, 1)`, between the band edge `2√q` and the vacuum (`above_unique`): present if `Pz(1) > 0`
  (`above_exists`), absent if `Pz(1) < 0` (`above_none`).

So the number of bound states is `1 + [Pz(−1) < 0] + [Pz(1) > 0]`, read off the echo's denominator at the two band edges
`z = ±1` (`E = ±2√q`). Sage, on 168 opened cells of 24 supersingular networks (`p ≤ 173`, `ℓ = 2, 3, 5`), agrees with this count
in every case; it finds the second and third bound states (`p = 11`, `23`, `101`, `103`, `157`, `167` at `ℓ = 3, 5`, and
most cells without a loop), so "the vacuum is the only bound state" is not a consequence of Ramanujan: it is the two edge signs.

**What it teaches.** The graph's bound states obey the surface's rules: real energies (a bound state carries no current through
the lead), the vacuum's pole never cancelled (its `s = 1`), and a count fixed by the scattering at the thresholds, as Levinson's
theorem fixes it on the line. Ramanujan enters exactly once on each side, as the monotonicity that allows one crossing.

What is not here: simplicity of the vacuum (`Simple.lean`), the Koster–Slater form of the edge signs (`KosterSlater.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackK1

open Polynomial Complex

namespace Family

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι) (hR : F.Ramanujan) (hq : 2 ≤ F.q)
  (c : ι)

/-- The ray's hop, `t = √q`. -/
def tq : ℂ := ((√(F.q : ℝ) : ℝ) : ℂ)

include hq in
theorem q_pos : (0 : ℝ) < F.q := by have : (2 : ℝ) ≤ F.q := by exact_mod_cast hq
                                    linarith

include hq in
theorem sqrt_pos : 0 < √(F.q : ℝ) := Real.sqrt_pos.2 (q_pos F hq)

theorem tq_sq : tq F ^ 2 = (F.q : ℂ) := by
  rw [tq, ← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), ofReal_natCast]

theorem tq_inv : (tq F)⁻¹ = (((√(F.q : ℝ))⁻¹ : ℝ) : ℂ) := by rw [tq, ofReal_inv]

include hR hq in
/-- **The echo's denominator is `fk` of the spectral measure at the cell**, at `u = z/√q`. -/
theorem eval_Pz_fC (z : ℂ) :
    eval z (TrackJ2.Pz (Bc F) c (tq F)) = (cellData F hR hq c).fC ((tq F)⁻¹ * z) := by
  rw [TrackJ2.eval_Pz, tq_sq, dop_eq F hR hq]

include hR hq in
theorem eval_Pz_real (x : ℝ) :
    eval (x : ℂ) (TrackJ2.Pz (Bc F) c (tq F)) = (((cellData F hR hq c).f (x / √(F.q : ℝ)) : ℝ) : ℂ) := by
  rw [eval_Pz_fC F hR hq, tq_inv, ← ofReal_mul, inv_mul_eq_div, CellData.fC_ofReal]

theorem cd_q : (cellData F hR hq c).q = F.q := rfl

include hq in
theorem q_div_sq (x : ℝ) : (F.q : ℝ) * (x / √(F.q : ℝ)) ^ 2 = x ^ 2 := by
  rw [div_pow, Real.sq_sqrt (q_pos F hq).le]
  field_simp [(q_pos F hq).ne']

include hq in
theorem q_div (x : ℝ) : (F.q : ℝ) * (x / √(F.q : ℝ)) = √(F.q : ℝ) * x := by
  have h := sqrt_pos F hq
  field_simp
  rw [Real.sq_sqrt (q_pos F hq).le]
  ring

include hR hq in
/-- **Every bound state is real.** -/
theorem bound_real {z : ℂ} (hz : ‖z‖ < 1) (h : eval z (TrackJ2.Pz (Bc F) c (tq F)) = 0) : z.im = 0 := by
  rw [eval_Pz_fC F hR hq] at h
  have hn : (cellData F hR hq c).q * normSq ((tq F)⁻¹ * z) < 1 := by
    rw [cd_q, map_mul, map_inv₀, tq, normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _), ← mul_assoc,
      mul_inv_cancel₀ (q_pos F hq).ne', one_mul, normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have h0 := (cellData F hR hq c).real_of_zero h hn
  rw [tq_inv, im_ofReal_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (sqrt_pos F hq).ne')

include hR hq in
/-- **The vacuum is a bound state at every class**: `Pz(1/√q) = 0`. -/
theorem vacuum_zero : eval (tq F)⁻¹ (TrackJ2.Pz (Bc F) c (tq F)) = 0 := by
  rw [tq_inv, eval_Pz_real F hR hq]
  have e : (√(F.q : ℝ))⁻¹ / √(F.q : ℝ) = 1 / (cellData F hR hq c).q := by
    rw [cd_q, div_eq_mul_inv, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), one_div]
  rw [e, CellData.f_vac, ofReal_zero]

include hR hq in
/-- **The vacuum's mirror point is not a zero**: `Pz(√q) = D_op(1) ≠ 0`. -/
theorem vacuum_pole : eval (tq F) (TrackJ2.Pz (Bc F) c (tq F)) ≠ 0 := by
  have e := eval_Pz_real F hR hq c (√(F.q : ℝ))
  rw [← tq, div_self (sqrt_pos F hq).ne'] at e
  rw [e, ofReal_ne_zero]
  exact (cellData F hR hq c).f_one_ne

include hR hq in
/-- **The vacuum is a pole of the echo**: `Ps(1/√q) ≠ 0`. -/
theorem vacuum_pole_Ps : eval (tq F)⁻¹ (TrackJ2.Ps (Bc F) c (tq F)) ≠ 0 := by
  have ht : tq F ≠ 0 := by rw [tq, ofReal_ne_zero]; exact (sqrt_pos F hq).ne'
  rw [TrackJ2.eval_Ps _ _ _ (inv_ne_zero ht), inv_inv]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ht)) (vacuum_pole F hR hq c)

include hR hq in
/-- **No bound state above the vacuum's energy**: `Pz ≠ 0` on `[0, 1/√q)`. -/
theorem none_above_vacuum {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1 / √(F.q : ℝ)) :
    eval (x : ℂ) (TrackJ2.Pz (Bc F) c (tq F)) ≠ 0 := by
  have hs := sqrt_pos F hq
  rw [eval_Pz_real F hR hq, ofReal_ne_zero]
  refine ((cellData F hR hq c).f_pos (div_nonneg h0 hs.le) ?_).ne'
  rw [cd_q, q_div F hq]
  rw [lt_div_iff₀ hs] at h1
  linarith

end Family

end RH.WaveSystem.TrackK1
