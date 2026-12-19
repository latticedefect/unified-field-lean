import Vendor.Whole.Dec14.ProofStitch.ProofStitch
import Vendor.Whole.Dec16.ShtukaRH.ShtukaRH
import Vendor.Whole.Dec18.TurokCmHartnollMp.HartnollTurok

/-!
# Hartnoll–Yang and Boyle–Turok on the general layer: every number field, every Hecke character, every Artin representation

The two proofs in the tree, OpenAI's (`OAI.NumberTheory.ExtendedRiemannHypothesis`) and Alpöge's (grh-compact's `New.grh`),
put the strip zeros of every Dedekind zeta function, every finite-order Hecke `L`-function, every Artin `L`-function and
every Dirichlet `L`-function on the line, with no hypothesis (`RH.ProofStitch`, `RH.ShtukaRH`). This file states what
Hartnoll–Yang and Boyle–Turok say about a zero for all of them at once.

* **The seat** (`Seat`, `seat_iff`). A point `s` is on the line iff: the sheet swap `s ↦ 1 − s` is time reversal there
  (`1 − s = s̄`); its Wheeler–DeWitt eigenvalue `s(1 − s)` is real and equal to `¼ + (Im s)²` (Selberg's bound, with
  equality only at `s = ½`); Turok's modulus `s/(1 − s)` is on the unit circle; and at every base `p > 1` the Hecke pair
  `p^s + p^{1−s}` is real with square at most `4p` (the over-extremal or extremal hole at every place).
* **Every zero has it**: `dedekind` (every number field), `hecke` (every finite-order Hecke character of every number
  field), `artin` (every Artin representation), `dirichlet` (every Dirichlet character), `zeta`, and `photon_ladder`
  (the photon of every rank on its shifted lines).
* **The global character** (`hecke_unit`, `hecke_factor`, `hecke_place_phase`). Hartnoll–Yang ask how their local
  characters combine into one global adelic character (arXiv:2502.02661 eq. 117–120). For `GL₁` over any number field it
  is OpenAI's `HeckeCharacter K`: a continuous character of the idèles, trivial on `Kˣ`. Its value at every idèle has
  norm one, so at each unramified place its Euler factor is `1 − e^{iθ_v} N(v)^{−s}` with a real chemical potential
  `θ_v`, and the local `Γ_v` is a pure phase on the half line.
* **De Clerck–Hartnoll–Yang's complex primon gases** (arXiv:2507.08788 eq. 105–110): over `ℤ[i]` (`dchy_gaussian`, on
  `RH.ShtukaRH.gaussLFun`) and over `ℤ[ω]` (`dchy_eisenstein`) the zeros are on the axis `Re s = 1` of their variable,
  which they assume.
* **The ghost is the photon, on every half-step family** (`ghost_is_photon`). For the form
  `4q Σ mᵢuᵢ² − Σ mᵢ(Σⱼ cᵢⱼuⱼ)²` of a half-step family with `q > 1`: on the photon `u = 1` it is `−(q − 1)² Σ mᵢ < 0`,
  and `Ramanujan` is the statement that it is non-negative on the hyperplane orthogonal to the photon. One negative
  square, and it is the hole with real horizons.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GeneralSeat

open Complex
open RH.SelbergHalf (lap)
open RH.FoldOrbits (spinAxis)
open RH.HartnollTurok (cay)
open OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ## 1. The seat of a point on the line -/

/-- What Hartnoll–Yang and Boyle–Turok say of a point of the critical line. -/
structure Seat (s : ℂ) : Prop where
  /-- The sheet swap is time reversal. -/
  swap : 1 - s = (starRingEnd ℂ) s
  /-- The Wheeler–DeWitt eigenvalue is real. -/
  real : (lap 2 s).im = 0
  /-- It is `¼ + (Im s)²`. -/
  eigen : (lap 2 s).re = 1 / 4 + s.im ^ 2
  /-- Turok's modulus is on the unit circle. -/
  modulus : ‖cay s‖ = 1
  /-- At every base the Hecke pair is within the Ramanujan circle. -/
  tempered : ∀ p : ℝ, 1 < p → (RH.LightCone.lam p s).im = 0 ∧ (RH.LightCone.lam p s).re ^ 2 ≤ 4 * p

/-- **A point on the line has the seat.** -/
theorem seat_of_line {s : ℂ} (h : s.re = 1 / 2) : Seat s := by
  have hax : spinAxis 2 = 1 / 2 := RH.SelbergHalf.ladder_axes.1
  have hs1 : s ≠ 1 := by
    rintro rfl
    norm_num at h
  refine ⟨?_, ?_, ?_, (RH.HartnollTurok.cay_norm_iff hs1).2 h, fun p hp => (RH.LightCone.re_half_iff_confined hp s).mp h⟩
  · have := (RH.SpinHalf.reflect_eq_conj_iff 2 s).2 (by rw [h, hax])
    norm_num at this
    exact this
  · rw [RH.SelbergHalf.lap_im, hax, h]
    ring
  · rw [RH.SelbergHalf.lap_re, hax, h]
    ring

/-- **The seat is the line**: `Seat s ↔ Re s = ½`. -/
theorem seat_iff (s : ℂ) : Seat s ↔ s.re = 1 / 2 := by
  refine ⟨fun h => ?_, seat_of_line⟩
  have h1 := congrArg Complex.re h.swap
  simp only [sub_re, one_re, conj_re] at h1
  linarith

/-- Selberg's bound at a seated point: the eigenvalue is at least `¼`. -/
theorem Seat.quarter_le {s : ℂ} (h : Seat s) : 1 / 4 ≤ (lap 2 s).re := by
  rw [h.eigen]
  nlinarith [sq_nonneg s.im]

/-! ## 2. Every zero of the general class has it -/

/-- **Every number field.** `ζ_K` has an entire continuation `g = (s − 1)ζ_K` whose strip zeros all have the seat. -/
theorem dedekind (K : Type) [Field K] [NumberField K] :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → Seat s := by
  obtain ⟨g, hg, -, heq, hline⟩ := RH.ProofStitch.criticalLine_openai K
  exact ⟨g, hg, heq, fun s h0 h1 hz => seat_of_line (hline s h0 h1 hz)⟩

/-- **Every finite-order Hecke character of every number field.** Its `L`-function, with any finite set of Euler factors
left out, has every strip zero seated. -/
theorem hecke (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K) :
    ∃ D, HasHeckeEulerFactors χ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → L s = 0 → Seat s := by
  obtain ⟨D, hD, h⟩ :=
    (RH.PhaseIndependence.Shtuka.strips_of_criticalLine RH.ProofStitch.criticalLine_openai).1 K χ
  refine ⟨D, hD, fun S => ?_⟩
  obtain ⟨L, hL, -, hreg⟩ := h S
  refine ⟨L, hL, fun s h0 h1 hz => seat_of_line ?_⟩
  by_contra hne
  exact (hreg s h0 h1 hne).2 hz

/-- **Every Artin representation of every Galois extension of number fields.** -/
theorem artin (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F] [IsGalois K F]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(F/K) V) :
    ∃ D, HasArtinEulerFactors ρ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → L s = 0 → Seat s := by
  obtain ⟨D, hD, h⟩ :=
    (RH.PhaseIndependence.Shtuka.strips_of_criticalLine RH.ProofStitch.criticalLine_openai).2 K F V ρ
  refine ⟨D, hD, fun S => ?_⟩
  obtain ⟨L, hL, hreg⟩ := h S
  refine ⟨L, hL, fun s h0 h1 hz => seat_of_line ?_⟩
  by_contra hne
  exact (hreg s h0 h1 hne).2 hz

/-- **Every Dirichlet character** (grh-compact). -/
theorem dirichlet (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : DirichletCharacter.LFunction χ s = 0) : Seat s :=
  seat_of_line (RH.ProofStitch.dirichletCriticalLine_of_alpoge N χ s h0 h1 hz)

/-- **`ζ`**, with no hypothesis. -/
theorem zeta {s : ℂ} (hz : riemannZeta s = 0) (hn : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) : Seat s :=
  seat_of_line (RH.ProofStitch.riemannHypothesis_openai s hz hn h1)

/-- **The photon of every rank on its ladder of lines.** A zero of `∏ᵢ ζ(s − photonExps n i)` in the strip
`j < Re s < j + 1`, `j ≤ n − 2`, is on the spin axis of `2j + 2`, and the sheet swap about that axis is time reversal
there. -/
theorem photon_ladder {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj : j < n - 1) {s : ℂ} (h0 : (j : ℝ) < s.re)
    (h1 : s.re < j + 1) (hz : RH.ShtukaRH.cycL (RH.ShtukaFamily.photonExps n) s = 0) :
    s.re = spinAxis (2 * j + 2) ∧ (((2 * j + 2 : ℝ) - 1 : ℝ) : ℂ) - s = (starRingEnd ℂ) s := by
  have h := (RH.ShtukaRH.photon_rh hn).1 j hj s h0 h1 hz
  have hax : s.re = spinAxis (2 * j + 2) := by
    rw [h]
    unfold spinAxis
    ring
  exact ⟨hax, (RH.SpinHalf.reflect_eq_conj_iff (2 * j + 2) s).2 hax⟩

/-! ## 3. The global character -/

section Hecke

variable {K : Type} [Field K] [NumberField K]

/-- **The global character is a phase at every idèle**: `‖χ(x)‖ = 1`. -/
theorem hecke_unit (χ : HeckeCharacter K) (x : Ideles K) : ‖χ.character x‖ = 1 := by
  obtain ⟨n, hn, h⟩ := χ.finite_order
  exact norm_eq_one_of_pow_eq_one (h x) hn.ne'

/-- **The Euler factor at an unramified place is `1 − e^{iθ_v} N(v)^{−s}`** with a real `θ_v`: the chemical potential
of the place, read off the one global character. -/
theorem hecke_factor (χ : HeckeCharacter K) {D : FinitePrime K → ℂ → ℂ} (hD : HasHeckeEulerFactors χ D)
    (v : FinitePrime K) (hv : IsUnramifiedAt χ v) :
    ∃ θ : ℝ, ∀ s : ℂ, D v s = 1 - exp (θ * I) * (v.asIdeal.absNorm : ℂ) ^ (-s) := by
  obtain ⟨x, hx⟩ := hD.exists_uniformizer v
  refine ⟨(χ.character (ideleSingle v x)).arg, fun s => ?_⟩
  rw [hD.formula v x hx s, if_pos hv]
  have h1 := Complex.norm_mul_exp_arg_mul_I (χ.character (ideleSingle v x))
  rw [hecke_unit, ofReal_one, one_mul] at h1
  rw [h1]

/-- **Each place is a pure phase on the half line**: for a real `θ`, `Re s = ½` and a non-vanishing denominator,
`‖(1 − e^{−iθ}N(v)^{s−1})/(1 − e^{iθ}N(v)^{−s})‖ = 1`. -/
theorem hecke_place_phase (v : FinitePrime K) (θ : ℝ) {s : ℂ} (h : s.re = 1 / 2)
    (hd : 1 - exp (θ * I) * (((v.asIdeal.absNorm : ℕ) : ℝ) : ℂ) ^ (-s) ≠ 0) :
    ‖(1 - exp (-(θ * I)) * (((v.asIdeal.absNorm : ℕ) : ℝ) : ℂ) ^ (s - 1)) /
      (1 - exp (θ * I) * (((v.asIdeal.absNorm : ℕ) : ℝ) : ℂ) ^ (-s))‖ = 1 := by
  have hN : (0 : ℝ) < ((v.asIdeal.absNorm : ℕ) : ℝ) := by
    have : v.asIdeal.absNorm ≠ 0 := fun h0 => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h0)
    exact_mod_cast Nat.pos_of_ne_zero this
  exact RH.SelbergHalf.gammaP_phase hN h hd

end Hecke

/-! ## 4. De Clerck–Hartnoll–Yang's complex primon gases -/

/-- **Over `ℤ[i]`**: a strip zero `w` of `ζ(w)L(w, χ₄) = ζ_{ℚ(i)}(w)` is seated, and in their variable `s = 2w` it is
on the axis `Re s = spinAxis 3 = 1`, where the swap `s ↦ 2 − s` is time reversal. -/
theorem dchy_gaussian {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) (hz : RH.ShtukaRH.gaussLFun w = 0) :
    Seat w ∧ (2 * w).re = spinAxis 3 ∧ ((3 - 1 : ℝ) : ℂ) - 2 * w = (starRingEnd ℂ) (2 * w) := by
  have hw := RH.ShtukaRH.gaussLFun_zero_strip h0 h1 hz
  have hax : (2 * w).re = spinAxis 3 := by
    rw [RH.SelbergHalf.ladder_axes.2.1]
    simp [hw]
  exact ⟨seat_of_line hw, hax, (RH.SpinHalf.reflect_eq_conj_iff 3 (2 * w)).2 hax⟩

/-- **Over `ℤ[ω]`**: the Dedekind zeta function of `ℚ(ω)` has its strip zeros seated. -/
theorem dchy_eisenstein :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta (CyclotomicField 3 ℚ) s) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → Seat s :=
  dedekind (CyclotomicField 3 ℚ)

/-! ## 5. The ghost is the photon -/

open YangMills in
/-- **One negative square on every half-step family.** For the form `4q Σ mᵢuᵢ² − Σ mᵢ(Σⱼ cᵢⱼuⱼ)²` and `q > 1`: on the
photon `u = 1` it is `−(q − 1)² Σ mᵢ`, negative; and under `Ramanujan` it is non-negative on every `u` with
`Σ mᵢuᵢ = 0`. -/
theorem ghost_is_photon {κ : Type} [Fintype κ] [Nonempty κ] (F : HalfStepFamily κ) (hq : 1 < F.q) :
    (4 * (F.q : ℝ) * ∑ i, F.mass i * (1 : ℝ) ^ 2 - ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * 1) ^ 2 =
        -((F.q : ℝ) - 1) ^ 2 * ∑ i, F.mass i) ∧
      (4 * (F.q : ℝ) * ∑ i, F.mass i * (1 : ℝ) ^ 2 - ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * 1) ^ 2 < 0) ∧
      (F.Ramanujan → ∀ u : κ → ℝ, ∑ i, F.mass i * u i = 0 →
        0 ≤ 4 * (F.q : ℝ) * ∑ i, F.mass i * u i ^ 2 - ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2) := by
  have hw : ∀ i, ∑ j, (F.count i j : ℝ) = (F.q : ℝ) + 1 := by
    intro i
    have := F.ward i
    exact_mod_cast this
  have hm : 0 < ∑ i, F.mass i := Finset.sum_pos (fun i _ => F.mass_pos i) Finset.univ_nonempty
  have e : 4 * (F.q : ℝ) * ∑ i, F.mass i * (1 : ℝ) ^ 2 - ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * 1) ^ 2 =
      -((F.q : ℝ) - 1) ^ 2 * ∑ i, F.mass i := by
    simp only [mul_one, one_pow, hw]
    rw [← Finset.sum_mul]
    ring
  have hq' : (1 : ℝ) < F.q := by exact_mod_cast hq
  refine ⟨e, ?_, fun hR u hu => sub_nonneg.2 (hR u hu)⟩
  rw [e]
  have : 0 < ((F.q : ℝ) - 1) ^ 2 := by
    have : (F.q : ℝ) - 1 ≠ 0 := by linarith
    positivity
  nlinarith

end RH.GeneralSeat
