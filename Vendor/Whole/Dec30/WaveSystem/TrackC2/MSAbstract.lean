import Vendor.Whole.Dec30.WaveSystem.TrackC2.Truncation

/-!
# The Maass–Selberg relation for two waves of the table

Track C2 of the wave system, layer L2b: Iwaniec, *Spectral Methods of Automorphic Forms*, Prop. 6.8, route (i), on the table.

**Tree hits used by name.**

| file | name | statement |
|---|---|---|
| `Vendor/Whole/Dec21/BilliardBound/Green.lean` | `trunc`, `iUnion_trunc`, `measurableSet_trunc` | the table below height `Y`, exhausting the table |
| `TrackC2/GreenNeumann.lean` | `green2_trunc`, `dX_add_dY` | Green's second identity with Neumann walls |
| `TrackC2/CuspTerms.lean` | `Wave`, `bdry_split`, `integral_ab`, `tendsto_fluxW`, `wr`, `fluxW` | the cusp terms |
| `TrackC2/Truncation.lean` | `lamT`, `dens`, `integrableOn_dens`, `trunc_split` | `Λ^T` and its density |
| Mathlib | `tendsto_setIntegral_of_monotone` | the integral over an increasing union |

**Here.** For two waves `F`, `G` of the table (`Wave F λ a a'`, `Wave G μ b b'`) and `T ≥ 1`:
* `green_eigen`: `(λ − μ̄) ∫_{y < Y} y⁻² F Ḡ = −∫₀^{½} (F_y Ḡ − F Ḡ_y)(x, Y) dx` (Green plus the eigen-equations);
* `trunc_identity`: `(λ − μ̄) ∫_{y < Y} y⁻² Λ^T F Λ^T Ḡ = −½ wr(T) − fluxW(Y)` for `Y ≥ T`;
* **`ms_abstract`**: `(λ − μ̄) ∫_{table} y⁻² Λ^T F · conj(Λ^T G) dx dy = −½ (a′ b̄ − a b̄′)(T)`.

**What it teaches.** The inner product of two truncated waves is read off at one height: Green's identity moves the whole
bulk integral to the boundary, the three walls of the table are mirrors (Neumann) and give nothing, and at the top only the
constant terms survive, as a Wronskian. Everything about the interior of the modular surface is gone; the Gram matrix of
truncated Eisenstein series is a function of the cusp data alone.

**What is not here.** The Eisenstein series as a `Wave` and the realisation (`Realisation.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackC2

open Complex MeasureTheory Set Filter
open scoped Topology ComplexConjugate Real
open RH.BilliardBound (upper table trunc measurableSet_trunc iUnion_trunc)

variable {F G : ℂ → ℂ} {lam mu : ℂ} {a a' b b' : ℝ → ℂ}

/-- **Green's identity and the eigen-equations**, below height `Y ≥ 1`. -/
theorem green_eigen (hF : Wave F lam a a') (hG : Wave G mu b b') {Y : ℝ} (hY : 1 ≤ Y) :
    (lam - conj mu) * ∫ p in trunc Y, ((p.2 ^ 2)⁻¹ : ℝ) • (fv F p * conj (fv G p)) =
      -∫ x in Ioo (0 : ℝ) (1 / 2), vY F G (x, Y) := by
  have hg := green2_trunc hF.smooth hG.smooth hF.neu hG.neu hY
  have hpt : ∀ p ∈ trunc Y, dX F G p + dY F G p =
      -(lam - conj mu) * (((p.2 ^ 2)⁻¹ : ℝ) • (fv F p * conj (fv G p))) := by
    intro p hp
    have hp2 : 0 < p.2 := hp.1.2.2.1
    rw [dX_add_dY, hF.eigen p hp2, hG.eigen p hp2, Complex.real_smul]
    have h2 : ((p.2 : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hp2.ne')
    simp only [map_mul, map_neg, map_div₀, conj_sq_ofReal]
    push_cast
    field_simp
    ring
  rw [setIntegral_congr_fun (measurableSet_trunc Y) hpt, integral_const_mul] at hg
  linear_combination -hg

/-- **The truncated identity**, `T ≥ 1`, `Y ≥ T`. -/
theorem trunc_identity (hF : Wave F lam a a') (hG : Wave G mu b b') {T Y : ℝ} (hT : 1 ≤ T) (hTY : T ≤ Y) :
    (lam - conj mu) * ∫ p in trunc Y, dens T F G a b p = -(1 / 2) * wr a a' b b' T - fluxW F G a a' b b' Y := by
  rw [trunc_split hF hG hT hTY, mul_sub, green_eigen hF hG (hT.trans hTY), bdry_split hF hG (by linarith)]
  have h := integral_ab hF hG (by linarith) hTY
  linear_combination (-1 / 2 : ℂ) * h

/-- **The Maass–Selberg relation for two waves of the table**: for `T ≥ 1`,
`(λ − μ̄) ∫_{table} y⁻² Λ^T F · conj(Λ^T G) dx dy = −½ (a′ b̄ − a b̄′)(T)`. -/
theorem ms_abstract (hF : Wave F lam a a') (hG : Wave G mu b b') {T : ℝ} (hT : 1 ≤ T) :
    (lam - conj mu) * ∫ p in table, dens T F G a b p = -(1 / 2) * wr a a' b b' T := by
  have hint := integrableOn_dens hF hG hT
  have hmono : Monotone trunc := fun a b hab p hp => ⟨hp.1, lt_of_lt_of_le hp.2 hab⟩
  have hlim := tendsto_setIntegral_of_monotone (μ := volume) (f := dens T F G a b) measurableSet_trunc hmono
    (by rw [iUnion_trunc]; exact hint)
  rw [iUnion_trunc] at hlim
  have h1 := hlim.const_mul (lam - conj mu)
  have h2 : Tendsto (fun Y => (lam - conj mu) * ∫ p in trunc Y, dens T F G a b p) atTop
      (𝓝 (-(1 / 2) * wr a a' b b' T)) := by
    have h3 : Tendsto (fun Y => -(1 / 2) * wr a a' b b' T - fluxW F G a a' b b' Y) atTop
        (𝓝 (-(1 / 2) * wr a a' b b' T - 0)) := tendsto_const_nhds.sub (tendsto_fluxW hF hG)
    rw [sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop T] with Y hY
    exact (trunc_identity hF hG hT hY).symm
  exact tendsto_nhds_unique h1 h2

end RH.WaveSystem.TrackC2
