import Vendor.Whole.Dec30.OpenEnd.Ray
import Vendor.Whole.Dec30.ConfinedPeak.ConfinedPeak
import Vendor.Whole.Dec14.TreeTrapping.TreeTrapping

/-!
# Serre's ray carries two rays of light, and Serre's law of their latitudes is Haar over the echo's determinant

Tom, 2026-12-30: "get it into lean and see how it connects"; "we have seeres wired up to rays"; "serach the tree properly".

**What the tree had**, used here by name.
* The Hecke value `p^s + p^(1−s)` as two opposite rays, one ahead and one behind, that make one body
  (`RH.LightCone.lam`, `RH.SpinSlip.mass_of_sides`, `RH.ConfinedPeak.one_body`): its speed is `tanh((s − ½) log p)`
  (`RH.ConfinedPeak.moves`), it is at rest exactly on `Re s = ½` (`at_rest`), and its energy is free light's `p + 1` exactly at
  `s = 0, 1` (`RH.ConfinedPeak.free`, `RH.TrappedLight.free_is_vacuum`). At the photon point `s = 1` the two rays are `q` and `1`
  (`RH.HotHole.photon_speed`).
* Trapped light (`RH.TrappedLight.Trapped`, `trapped_iff`: `Re σ = ½`): its Hecke value at `p` is `2√p cos(γ log p)`
  (`beam_latitude`), a latitude on the ergosphere of the hole of `p` where standing still is light (`frequency_is_light`).
* Serre's law of those latitudes, the Hecke angle law `μ_q` (`RH.HeckeAngleLaw.plancherel`, Kesten–McKay, Serre's `p`-adic
  Plancherel measure).
* The tree's radial sector (`RH.TreeTrapping`): `BulkEq`, `RootEq` with a defect at the root, and the bound state that sits at the
  vacuum `E = q + 1` with `ψ_r = q^{−r}` (`vacuum_bound_state`).

**The joins.**
* **`ray_in`, `ray_out`, `ray_energy`**: on Serre's ray (`Ray.lean`) at `t = q^{1/2}`, `z = q^{1/2 − s}`, the wave sent in grows by
  `t z⁻¹ = qˢ` per step and the echo by `t z = q^{1−s}`, and the energy is `E = t (z + z⁻¹) = RH.LightCone.lam q s`. The wave on
  the ray is the tree's two rays, the one ahead coming in and the one behind going out with the amplitude `S`.
* **`ray_body`**: for real `s` these two rays are a body moving at `tanh((s − ½) log q)`, at rest exactly at `s = ½`, with free
  light's energy exactly at `s = 0, 1` (`RH.ConfinedPeak.moves`, `at_rest`, `free`).
* **`ray_photon_light`**: at `s = 1` the rays are `q` and `1`, moving at `tanh η` (`RH.BoostRotation.rapidity`); the energy is
  `q + 1`, free light; and the ray's determinant vanishes there (`RH.OpenEnd.ray_photon`): the pole of the echo at `s = 1` is
  free light, the vacuum.
* **`serre_law_of_rays`**: for trapped light `s = ½ + iγ` at the latitude `θ = γ log q`, the ray's energy at `z = e^{iθ}` is
  `2√q cos θ = RH.LightCone.lam q s`, the latitude of `RH.TrappedLight.frequency_is_light`; the echo has size one (all of the
  trapped light comes back); and **Serre's law of the latitude is Haar over the echo's determinant**,
  `μ_q(θ) = Haar(θ)(1 + 1/q) q³ / |D(e^{iθ})|²` (`RH.OpenEnd.ray_plancherel_D`).
* **`serre_tree_bulk`**: Serre's ray and the tree's radial sector have the same bulk: `gₖ = qᵏ ψₖ` turns
  `E gₖ₊₁ = q gₖ + gₖ₊₂` (`q` neighbours behind, one ahead) into `RH.TreeTrapping.BulkEq` (one behind, `q` ahead).
* **`photon_is_vacuum_bound_state`**: the constant on Serre's ray at `E = q + 1` (the photon of `ray_photon`) is, divided by `qᵏ`,
  the tree's vacuum bound state `ψ_r = q^{−r}` at the defect `V = (q² − 1)/q = 2 sinh 2η` (`RH.TreeTrapping.vacuum_bound_state`).
  It solves both roots: the cusp's `E g₀ = (q + 1) g₁` and the defect's `(q + 1)ψ₁ + Vψ₀ = Eψ₀`.

**What it teaches.** Serre's ray is the tree seen from its end, and on it the Hecke wave is exactly the tree's two rays of light:
`qˢ` coming in and `q^{1−s}` sent back, with the echo `S` as the amplitude of the return. Where light is trapped (`Re s = ½`) the
body is at rest, the rays turn by `θ = γ log q` per step, all of it comes back (`|S| = 1`), and the share of latitudes Serre's law
gives to `θ` is Haar's measure divided by `|D(e^{iθ})|²`, the size of the echo's determinant. Where the light is free (`s = 1`) the
rays are `q` and `1`, the energy is `q + 1`, the determinant vanishes and the wave is bound: on the tree it is the vacuum bound
state that TreeTrapping found at the defect `2 sinh 2η`.

**Triviality check.** `ray_in`, `ray_out` are `q^a q^b = q^{a+b}`; `serre_tree_bulk` is a rescaling; `serre_law_of_rays` puts the
tree's theorems side by side at one `θ`. The content is that the three readings (the echo of `Ray.lean`, the two rays of
`ConfinedPeak` and `TrappedLight`, Serre's law of `HeckeAngleLaw`) are one set of numbers on one object.

**What is not here.** The two roots differ away from `E = q + 1`: the cusp weights its `q + 1` branches by `q`. Nothing here
places a zero of `ζ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd

open Matrix

/-! ## The two rays on Serre's ray -/

/-- **The wave sent in is the ray ahead**: `t z⁻¹ = qˢ` at `t = q^{1/2}`, `z = q^{1/2 − s}`. -/
theorem ray_in {q : ℂ} (hq : q ≠ 0) (s : ℂ) : q ^ ((1 : ℂ) / 2) * (q ^ ((1 : ℂ) / 2 - s))⁻¹ = q ^ s := by
  rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ hq]
  congr 1
  ring

/-- **The echo is the ray behind**: `t z = q^{1−s}`. -/
theorem ray_out {q : ℂ} (hq : q ≠ 0) (s : ℂ) : q ^ ((1 : ℂ) / 2) * q ^ ((1 : ℂ) / 2 - s) = q ^ (1 - s) := by
  rw [← Complex.cpow_add _ _ hq]
  congr 1
  ring

/-- **The ray's energy is the two rays' energy**: `E = t (z + z⁻¹) = qˢ + q^{1−s} = RH.LightCone.lam q s`. -/
theorem ray_energy {q : ℝ} (hq : 0 < q) (s : ℂ) :
    (q : ℂ) ^ ((1 : ℂ) / 2) * ((q : ℂ) ^ ((1 : ℂ) / 2 - s) + ((q : ℂ) ^ ((1 : ℂ) / 2 - s))⁻¹) = RH.LightCone.lam q s := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  rw [mul_add, ray_out hq0, ray_in hq0, RH.LightCone.lam, add_comm]

/-- **For real `s` the two rays are a body**: `t z⁻¹ = qˢ` and `t z = q^{1−s}` are real; the body moves at `tanh((s − ½) log q)`,
is at rest exactly at `s = ½`, and has free light's energy `q + 1` exactly at `s = 0, 1`. -/
theorem ray_body {q : ℝ} (hq : 1 < q) (s : ℝ) :
    (q : ℂ) ^ ((1 : ℂ) / 2) * ((q : ℂ) ^ ((1 : ℂ) / 2 - s))⁻¹ = ((q ^ s : ℝ) : ℂ) ∧
      (q : ℂ) ^ ((1 : ℂ) / 2) * (q : ℂ) ^ ((1 : ℂ) / 2 - s) = ((q ^ (1 - s) : ℝ) : ℂ) ∧
      YangMills.SurfaceGravity.velocity (q ^ s) (q ^ (1 - s)) = Real.tanh ((s - 1 / 2) * Real.log q) ∧
      (YangMills.SurfaceGravity.velocity (q ^ s) (q ^ (1 - s)) = 0 ↔ s = 1 / 2) ∧
      (q ^ s + q ^ (1 - s) = q + 1 ↔ s = 0 ∨ s = 1) := by
  have hq0 : 0 < q := by linarith
  have hc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq0.ne'
  refine ⟨?_, ?_, RH.ConfinedPeak.moves hq0 s, RH.ConfinedPeak.at_rest hq s, RH.ConfinedPeak.free hq s⟩
  · rw [ray_in hc, Complex.ofReal_cpow hq0.le]
  · rw [ray_out hc, Complex.ofReal_cpow hq0.le]
    push_cast
    rfl

/-- **The photon point is free light**: at `s = 1` the two rays are `q` and `1`, moving at `tanh η`; their energy is `q + 1`; and
the ray's determinant vanishes there (`ray_photon`), the pole of the echo. -/
theorem ray_photon_light {q : ℝ} (hq : 1 < q) :
    q ^ (1 : ℝ) = q ∧ q ^ (1 - 1 : ℝ) = 1 ∧
      YangMills.SurfaceGravity.velocity (q ^ (1 : ℝ)) (q ^ (1 - 1 : ℝ)) = Real.tanh (RH.BoostRotation.rapidity q) ∧
      q ^ (1 : ℝ) + q ^ (1 - 1 : ℝ) = q + 1 ∧
      D (0 : Matrix Unit Unit ℂ) () (((q : ℂ) + 1) * (√q : ℝ)) ((√q : ℝ) * (((√q : ℝ) : ℂ)⁻¹ + ((√q : ℝ) : ℂ)⁻¹⁻¹))
        ((√q : ℝ) : ℂ)⁻¹ = 0 := by
  have hq0 : 0 < q := by linarith
  have hs : ((√q : ℝ) : ℂ) ^ 2 = q := by rw [← Complex.ofReal_pow, Real.sq_sqrt hq0.le]
  have hs0 : ((√q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq0).ne'
  refine ⟨Real.rpow_one q, by norm_num, ?_, by rw [Real.rpow_one, sub_self, Real.rpow_zero], (ray_photon hs hs0).1⟩
  rw [RH.ConfinedPeak.moves hq0 1, RH.BoostRotation.rapidity]
  congr 1
  ring

/-! ## Serre's law of the latitudes -/

open RH.HeckeAngleLaw in
/-- **Serre's law of the trapped rays is Haar over the echo's determinant.** For trapped light `s = ½ + iγ` at the latitude
`θ = γ log q` of the hole of `q`:
1. the light is trapped, and its Hecke value is `2√q cos θ` (`RH.TrappedLight.beam_latitude`);
2. that is the ray's energy at `z = e^{iθ}`, `t = √q`;
3. at that latitude standing still is light, outside the horizon (`RH.TrappedLight.frequency_is_light`);
4. the echo has size one: all of the trapped light comes back (`ray_unit`);
5. Serre's law gives the latitude the share `μ_q(θ) = Haar(θ)(1 + 1/q) q³/|D(e^{iθ})|²` (`ray_plancherel_D`). -/
theorem serre_law_of_rays {q : ℝ} (hq : 1 < q) (γ : ℝ) :
    RH.TrappedLight.Trapped (1 / 2 + γ * Complex.I) ∧
      RH.LightCone.lam q (1 / 2 + γ * Complex.I) = ((2 * √q * Real.cos (γ * Real.log q) : ℝ) : ℂ) ∧
      ((√q : ℝ) : ℂ) * (Complex.exp ((γ * Real.log q : ℝ) * Complex.I) + (Complex.exp ((γ * Real.log q : ℝ) * Complex.I))⁻¹) =
        ((2 * √q * Real.cos (γ * Real.log q) : ℝ) : ℂ) ∧
      RH.QueensKerr.kerr (ErgoHecke.mass q) (ErgoHecke.spin q)
        (RH.QueensKerr.ergoR (ErgoHecke.mass q) (ErgoHecke.spin q) (γ * Real.log q)) (γ * Real.log q) 1 0 0 0 = 0 ∧
      ‖((q : ℂ) - Complex.exp ((γ * Real.log q : ℝ) * Complex.I) ^ 2) /
          (1 - (q : ℂ) * Complex.exp ((γ * Real.log q : ℝ) * Complex.I) ^ 2)‖ = 1 ∧
      plancherel q (γ * Real.log q) = haar (γ * Real.log q) * (1 + q⁻¹) * q ^ 3 /
        ‖D (0 : Matrix Unit Unit ℂ) () ((q + 1) * (√q : ℝ)) ((√q : ℝ) * (Complex.exp ((γ * Real.log q : ℝ) * Complex.I) +
          (Complex.exp ((γ * Real.log q : ℝ) * Complex.I))⁻¹)) (Complex.exp ((γ * Real.log q : ℝ) * Complex.I))‖ ^ 2 := by
  have hq0 : 0 < q := by linarith
  set θ := γ * Real.log q with hθ
  set z := Complex.exp (θ * Complex.I) with hz
  have hzn : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hd : 1 - (q : ℂ) * z ^ 2 ≠ 0 := by
    intro h
    have h1 : (q : ℂ) * z ^ 2 = 1 := by linear_combination -h
    have h2 := congrArg norm h1
    rw [norm_mul, norm_pow, hzn, one_pow, mul_one, Complex.norm_real, norm_one, Real.norm_eq_abs, abs_of_pos hq0] at h2
    linarith
  have hE : ((√q : ℝ) : ℂ) * (z + z⁻¹) = ((2 * √q * Real.cos θ : ℝ) : ℂ) := by
    have h2 := Complex.two_cos (θ : ℂ)
    rw [hz, ← Complex.exp_neg, ← neg_mul]
    push_cast
    rw [← h2]
    ring
  refine ⟨(RH.TrappedLight.trapped_iff _).2 (by simp), RH.TrappedLight.beam_latitude hq0 γ, hE,
    (RH.TrappedLight.frequency_is_light hq0 θ).1,
    ray_unit (Complex.conj_ofReal q) (Complex.conj_ofReal _) (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq0).ne') hzn hd,
    (ray_plancherel_D hq θ).2⟩

/-! ## Serre's ray and the tree's radial sector -/

/-- **Same bulk**: with `gₖ = qᵏ ψₖ`, Serre's `E gₖ₊₁ = q gₖ + gₖ₊₂` (`q` neighbours behind, one ahead) is the tree's radial
`ψₖ + q ψₖ₊₂ = E ψₖ₊₁` (one behind, `q` ahead), `RH.TreeTrapping.BulkEq`. -/
theorem serre_tree_bulk {q : ℝ} (hq : q ≠ 0) (E : ℝ) (ψ : ℕ → ℝ) :
    (∀ k, E * (q ^ (k + 1) * ψ (k + 1)) = q * (q ^ k * ψ k) + q ^ (k + 2) * ψ (k + 2)) ↔ RH.TreeTrapping.BulkEq q E ψ := by
  refine forall_congr' fun k => ⟨fun h => ?_, fun h => ?_⟩
  · apply mul_left_cancel₀ (pow_ne_zero (k + 1) hq)
    linear_combination -h
  · linear_combination -(q ^ (k + 1)) * h

/-- **The photon of Serre's ray is the tree's vacuum bound state.** At `E = q + 1` the constant on Serre's ray, divided by `qᵏ`, is
`ψ_r = q^{−r}`: the bound state of the defect `V = (q² − 1)/q = 2 sinh 2η` (`RH.TreeTrapping.vacuum_bound_state`). It solves the
cusp's root `E g₀ = (q + 1) g₁` and the defect's root. -/
theorem photon_is_vacuum_bound_state {q : ℝ} (hq : 1 < q) :
    RH.TreeTrapping.IsBoundState q ((q ^ 2 - 1) / q) (q + 1) (fun r => q⁻¹ ^ r) ∧
      (fun k : ℕ => q ^ k * q⁻¹ ^ k) = (fun _ => 1) ∧
      SerreRay (q : ℂ) ((q : ℂ) + 1) (fun _ => 1) ∧
      (q + 1) * (q * q⁻¹ ^ 1) = (q + 1) * q⁻¹ ^ 0 := by
  have hq0 : q ≠ 0 := by linarith
  refine ⟨RH.TreeTrapping.vacuum_bound_state hq, ?_, ⟨by ring, fun _ => by ring⟩, ?_⟩
  · funext k
    rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
  · rw [pow_one, pow_zero, mul_inv_cancel₀ hq0]

end RH.OpenEnd
