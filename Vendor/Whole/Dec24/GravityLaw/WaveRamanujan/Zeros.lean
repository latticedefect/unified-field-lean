import Vendor.Whole.Dec22.HartnollAdelic.WaveLOne
import Vendor.Whole.Dec22.HartnollAdelic.RankinPole
import Vendor.Whole.Dec13.AlpogeStatements.ExtendedRiemannHypothesis

/-!
# The zeros of an odd Hecke wave's completed `L`-function

`Λ(w) = mellin (gx ψ) w` (`HeckeWave.lambda`), with `Λ(w) = −Λ(2 − w)` (`HeckeWave.fe`) and, for `Re w > 3/2`,
`Λ(w) = G(w) L(w − ½)` with `L` the Euler product of the wave (`HeckeWave.euler_one`). The functional equation's fixed
point is `w = 1`, so the centre line is `Re w = 1`, and the critical strip of `L` (`0 < Re u < 1`) is `½ < Re w < 3/2`.

* `zero_iff_reflect`: `Λ(w) = 0 ↔ Λ(2 − w) = 0`; `re_reflect`: `w ↦ 2 − w` fixes exactly `Re w = 1` in real part.
* `WaveZerosOnLine`: every zero of `Λ` in `½ < Re w < 3/2` has `Re w = 1`.
* `DedekindFactor ψ`: `(u − 1) ζ_F(u)` continues to `G(u) Λ(u + ½)` with `G` entire, for some number field `F`.
* `zeros_on_line_of_factor`: Alpöge's ERH statement (`Alpoge.ExtendedRiemannHypothesis.Statement`) and
  `DedekindFactor ψ` give every zero of `Λ` with `Re w > ½` on `Re w = 1`: the route of the tree's ERH proofs, which treat an
  `L`-function through a Dedekind zeta function it divides.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveRamanujan

open RH.BilliardBound Complex

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- The zeros of `Λ` are symmetric under `w ↦ 2 − w`. -/
theorem zero_iff_reflect (h : HeckeWave ψ s lam) (w : ℂ) : mellin (gx ψ) w = 0 ↔ mellin (gx ψ) (2 - w) = 0 := by
  rw [h.fe w, neg_eq_zero]

/-- `Re (2 − w) = Re w` exactly on `Re w = 1`: the centre line of the functional equation. -/
theorem re_reflect (w : ℂ) : (2 - w).re = w.re ↔ w.re = 1 := by
  simp only [sub_re, re_ofNat]
  constructor <;> intro h <;> linarith

/-- `Λ(1) = 0` is a zero on the centre line, so the centre line carries zeros. -/
theorem zero_on_line (h : HeckeWave ψ s lam) : mellin (gx ψ) 1 = 0 ∧ (1 : ℂ).re = 1 :=
  ⟨h.lambda_one, by simp⟩

/-- The statement that every zero of the completed `L`-function `Λ` of every odd Hecke wave in the open strip
`½ < Re w < 3/2` lies on the centre line `Re w = 1` (outside the closed strip `Λ` has no zero, `zeros_in_strip`). On the
path: the wave's `L`-function in the place of `ζ` in the tree's RH statements. -/
def WaveZerosOnLine : Prop :=
  ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam →
    ∀ w : ℂ, 1 / 2 < w.re → w.re < 3 / 2 → mellin (gx ψ) w = 0 → w.re = 1

/-- **The wave's `Λ` divides a Dedekind zeta function**: for some number field `F`, an entire continuation `Z` of
`(u − 1) ζ_F(u)` from `Re u > 1` is `G(u) Λ(u + ½)` with `G` entire. On the path: the input that the tree's ERH route
(Alpöge's `ExtendedRiemannHypothesis.Statement`) asks of an `L`-function. -/
def DedekindFactor (ψ : ℂ → ℂ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (G Z : ℂ → ℂ), Differentiable ℂ G ∧ Differentiable ℂ Z ∧
    (∀ u : ℂ, 1 < u.re → Z u = (u - 1) * NumberField.dedekindZeta F u) ∧
    ∀ u : ℂ, Z u = G u * mellin (gx ψ) (u + 1 / 2)

/-- Two entire functions equal on `Re s > 1` are equal. -/
theorem entire_eq_of_eq_on {Z Z' : ℂ → ℂ} (hZ : Differentiable ℂ Z) (hZ' : Differentiable ℂ Z')
    (h : ∀ s : ℂ, 1 < s.re → Z s = Z' s) : Z = Z' := by
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by norm_num
  have hev : Z =ᶠ[nhds (2 : ℂ)] Z' := Filter.eventually_of_mem (hU.mem_nhds h2) (fun s hs => h s hs)
  funext s
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun x _ => hZ.analyticAt x)
    (fun x _ => hZ'.analyticAt x) isPreconnected_univ (Set.mem_univ 2) hev (Set.mem_univ s)

/-- **The ERH route on the wave**: with Alpöge's ERH statement, a wave whose `Λ` divides a Dedekind zeta function has every
zero of `Λ` with `Re w > ½` on the centre line `Re w = 1`. -/
theorem zeros_on_line_of_factor (herh : Alpoge.ExtendedRiemannHypothesis.Statement) (hF : DedekindFactor ψ) :
    ∀ w : ℂ, 1 / 2 < w.re → mellin (gx ψ) w = 0 → w.re = 1 := by
  obtain ⟨F, _, _, G, Z, -, hZ, hZζ, hZG⟩ := hF
  obtain ⟨Z', hZ', hZ'ζ, hZ'0⟩ := herh F
  have hEq : Z = Z' := entire_eq_of_eq_on hZ hZ' fun u hu => by rw [hZζ u hu, hZ'ζ u hu]
  intro w hw h0
  have hz : Z' (w - 1 / 2) = 0 := by
    rw [← hEq, hZG, show w - 1 / 2 + 1 / 2 = w by ring, h0, mul_zero]
  have := hZ'0 (w - 1 / 2) (by simp; linarith) hz
  simp at this
  linarith

/-- `WaveZerosOnLine` from the ERH route, when every wave's `Λ` divides a Dedekind zeta function. -/
theorem waveZerosOnLine_of_factor (herh : Alpoge.ExtendedRiemannHypothesis.Statement)
    (hF : ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam → DedekindFactor ψ) : WaveZerosOnLine :=
  fun ψ s lam h w hw _ h0 => zeros_on_line_of_factor herh (hF ψ s lam h) w hw h0

/-- **What the wave's `L`-function has, of the inputs of an `L`-function in the tree's zero theorems**: `Λ` is entire, it
is `−Λ(2 − ·)`, and on `Re w > 3/2` it is `G(w) L(w − ½)` with `L` an Euler product of degree two; the series of `L` converges
absolutely for `σ > 1` (`∑ |b(n)| n^{−σ}`); the Rankin–Selberg series `∑ |b(n)|² n^{−σ}` converges for `σ > 1` and has a
simple pole at `σ = 1` with positive residue (`HeckeWave.rankin_pole`). -/
theorem wave_L_inputs (h : HeckeWave ψ s lam) :
    (∀ w : ℂ, DifferentiableAt ℂ (mellin (gx ψ)) w) ∧ (∀ w : ℂ, mellin (gx ψ) w = -mellin (gx ψ) (2 - w)) ∧
    ∃ (C₁ : ℂ) (b : ℕ → ℂ), C₁ ≠ 0 ∧ HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      (∀ w : ℂ, 1 < w.re →
        HasProd (fun p : Nat.Primes => (1 - b p * (p : ℂ) ^ (-w) + ((p : ℂ) ^ (-w)) ^ 2)⁻¹)
          (∑' n : ℕ, b n * (n : ℂ) ^ (-w))) ∧
      (∀ w : ℂ, 3 / 2 < w.re →
        mellin (gx ψ) w = 4 * Real.pi * I * C₁ * ((2 * Real.pi : ℝ) : ℂ) ^ (-(w + 1 / 2)) *
          besselMellin (s - 1 / 2) (w + 1 / 2) * ∑' n : ℕ, b n * (n : ℂ) ^ (-(w - 1 / 2))) ∧
      (∀ σ : ℝ, 1 < σ → Summable fun n : ℕ => ‖b n‖ * (n : ℝ) ^ (-σ)) ∧
      (∀ σ : ℝ, 1 < σ → Summable fun n : ℕ => ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) ∧
      0 < 6 * (∫⁻ z in tile, ‖ψ z‖ₑ ^ 2).toReal / (besselSq (s - 1 / 2) 1 * ‖C₁‖ ^ 2) ∧
      Filter.Tendsto (fun σ : ℝ => (σ - 1) * ∑' n : ℕ, ‖b n‖ ^ 2 * (n : ℝ) ^ (-σ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhds (6 * (∫⁻ z in tile, ‖ψ z‖ₑ ^ 2).toReal / (besselSq (s - 1 / 2) 1 * ‖C₁‖ ^ 2))) := by
  obtain ⟨C₁, b, hC1, hHR, hb0, hcoef, hbp, hsum, hprod, hmel⟩ := h.euler_one
  obtain ⟨C', b', -, hHR', hb0', hcoef', -, hrs, hpos, hpole⟩ := h.rankin_pole
  obtain ⟨hC, hbb⟩ := norm_coeff_unique hC1 hHR.one hHR'.one hb0 hb0' hcoef hcoef'
  subst hC hbb
  obtain ⟨-, -, -, -, -, -, -, -, -, hent, -⟩ := h.lambda
  refine ⟨hent, h.fe, C', b', hC1, hHR, hbp, hprod, hmel, fun σ hσ => ?_, hrs, hpos, hpole⟩
  simpa using hsum (σ : ℂ) (by simpa using hσ)

/-- **What `DedekindFactor` asks of the field**: with `Λ(1) = 0` (`HeckeWave.lambda_one`), any `Z = G · Λ(· + ½)`, so the
entire continuation `Z` of `(u − 1) ζ_F(u)` in `DedekindFactor ψ`, vanishes at `u = ½`. On the path: the ERH route needs a number field whose `ζ_F`
continuation vanishes at the centre, in addition to the divisibility. -/
theorem dedekindFactor_half (h : HeckeWave ψ s lam) {G Z : ℂ → ℂ}
    (hZG : ∀ u : ℂ, Z u = G u * mellin (gx ψ) (u + 1 / 2)) : Z (1 / 2) = 0 := by
  rw [hZG, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, h.lambda_one, mul_zero]

end RH.GravityLaw.WaveRamanujan
