import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Model

/-!
# Wave system, Track J2, module 4: the eigenvalues of the compressed wave operator are the zeros of the echo in the disc

## Hits used

* Module 3: `model`, `Dm`, **`isEigenZ_iff`**, **`geo_mem_K_iff_pair`**, **`pair_opP`**, **`eq_zero_of_opP_pow`**, `opP_Hin`,
  `opP_mul_apply`; module 2: `pair_delta`, `delta_neg_one_mem_Hin`.
* Track H2 (`TrackH2/Pole.lean`, `AtOne.lean`): the pattern `orth_iff_phiT_eq_zero` (the `K` condition on an exponential is
  `φ(s₀) = 0`) and `inner_expL_scat_gT` (at the pole `s₀ = 1` the residue survives); Track G2's `inData_mem_Dm_iff` (one
  constraint on incoming data).
* Mathlib: `pow_mul_divByMonic_rootMultiplicity_eq`, `eval_divByMonic_pow_rootMultiplicity_ne_zero`, `rootMultiplicity_pos`,
  `rootMultiplicity_eq_zero`, `rootMultiplicity_mul`, `rootMultiplicity_C`.

## The theorem

For a rational echo `S = A/B` (`A, B ≠ 0`), with the order of `S` at `w` written `ord_w S = ord_w A − ord_w B`:
* **`geo_mem_K_iff`**: for `|λ| < 1`, `e_λ ∈ K ⟺ ord_{λ̄}(B) < ord_{λ̄}(A)`, i.e. `S` has a zero at `λ̄`.
* **`modelSpectrum`**: **`λ` is an eigenvalue of `Z` ⟺ `|λ| < 1` and `S` has a zero at `λ̄`.**
* **`constraint_of_pole`**: if `S` has a pole at `w = λ̄` in the disc (a bound state), every incoming `g` whose echo `h` is incoming
  satisfies the one constraint `⟪e_λ, g⟫ = Σ_j wʲ g(−1−j) = 0`. **`not_isEigenZ_of_pole`**: a bound state is never an eigenvalue
  (the residue survives, as `inner_expL_scat_gT` on the surface).
* `modelSpectrum_of_coprime`: if `A` and `B` have no common zero in the disc, the eigenvalues are `{λ : |λ| < 1, A(λ̄) = 0}`.
* `modelSpectrum_neg`: the sign of `A` does not matter (`D₋` is the same).

**The proof.** Only polynomial algebra of the shift: write `A = (X − w)^{ord A} A'`, `B = (X − w)^{ord B} B'` with `A'(w), B'(w) ≠ 0`.
If `ord B < ord A`, `B(T)h = A(T)g` cancels to `B'(T)h = (T − w)^{k} A'(T) g`, `k ≥ 1` (`(T − w)` is injective on incoming
profiles), and pairing with `e_λ` evaluates at `w`: `B'(w)⟪e_λ, h⟫ = 0`. If `ord A ≤ ord B`, the pair `h = A'(T)δ₋₁`,
`g = B''(T)δ₋₁` lies in the graph and `⟪e_λ, h⟫ = A'(w) ≠ 0`. No Hardy space, no Fourier series, no inverse of `B(T)`.

What is not here: Serre's ray alone (`RayModel.lean`) and the network (modules 5–7).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackJ2

open Polynomial
open scoped InnerProductSpace ComplexConjugate
open RH.GravityLaw.ManyPoints (Mom)

/-- **The core cancellation**: if `P(T) f = Q(T) g` with `f, g` incoming and `ord_{λ̄} P < ord_{λ̄} Q`, then `⟪e_λ, f⟫ = 0`. -/
theorem pair_eq_zero_of_graph {P Q : ℂ[X]} (hP : P ≠ 0) {lam : ℂ} (h : ‖lam‖ < 1)
    (hlt : rootMultiplicity (conj lam) P < rootMultiplicity (conj lam) Q) {f g : Mom} (hf : f ∈ Hin) (hg : g ∈ Hin)
    (hfg : opP P f = opP Q g) : pair h f = 0 := by
  obtain ⟨w, hw⟩ : ∃ w, conj lam = w := ⟨_, rfl⟩
  rw [hw] at hlt
  have eP := pow_mul_divByMonic_rootMultiplicity_eq P w
  have eQ := pow_mul_divByMonic_rootMultiplicity_eq Q w
  have hP' := eval_divByMonic_pow_rootMultiplicity_ne_zero w hP
  have eQ2 : (X - C w) ^ rootMultiplicity w P * ((X - C w) ^ (rootMultiplicity w Q - rootMultiplicity w P) *
      (Q /ₘ (X - C w) ^ rootMultiplicity w Q)) = Q := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, eQ]
  have hQ'' : eval w ((X - C w) ^ (rootMultiplicity w Q - rootMultiplicity w P) *
      (Q /ₘ (X - C w) ^ rootMultiplicity w Q)) = 0 := by
    rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (Nat.sub_pos_of_lt hlt).ne', zero_mul]
  have h0 : opP ((X - C w) ^ rootMultiplicity w P) (opP (P /ₘ (X - C w) ^ rootMultiplicity w P) f -
      opP ((X - C w) ^ (rootMultiplicity w Q - rootMultiplicity w P) * (Q /ₘ (X - C w) ^ rootMultiplicity w Q)) g) = 0 := by
    rw [map_sub, ← opP_mul_apply, ← opP_mul_apply, eP, eQ2, hfg, sub_self]
  have h1 := eq_zero_of_opP_pow _ (Hin.sub_mem (opP_Hin _ hf) (opP_Hin _ hg)) h0
  rw [sub_eq_zero] at h1
  have h2 := congrArg (pair h) h1
  rw [pair_opP h _ hf, pair_opP h _ hg, hw, hQ'', zero_mul] at h2
  exact (mul_eq_zero.1 h2).resolve_left hP'

variable {A B : ℂ[X]}

/-- **A witness**: if `ord_{λ̄} A ≤ ord_{λ̄} B`, some `h ∈ D₋` has `⟪e_λ, h⟫ ≠ 0`. -/
theorem exists_pair_ne_of_le (hA : A ≠ 0) {lam : ℂ} (h : ‖lam‖ < 1)
    (hle : rootMultiplicity (conj lam) A ≤ rootMultiplicity (conj lam) B) : ∃ f ∈ Dm A B, pair h f ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w, conj lam = w := ⟨_, rfl⟩
  rw [hw] at hle
  have eA := pow_mul_divByMonic_rootMultiplicity_eq A w
  have eB : (X - C w) ^ rootMultiplicity w A * ((X - C w) ^ (rootMultiplicity w B - rootMultiplicity w A) *
      (B /ₘ (X - C w) ^ rootMultiplicity w B)) = B := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
    exact pow_mul_divByMonic_rootMultiplicity_eq B w
  have hA' := eval_divByMonic_pow_rootMultiplicity_ne_zero w hA
  set A' := A /ₘ (X - C w) ^ rootMultiplicity w A with hA'def
  set B'' := (X - C w) ^ (rootMultiplicity w B - rootMultiplicity w A) * (B /ₘ (X - C w) ^ rootMultiplicity w B)
    with hB''def
  have hpoly : B * A' = A * B'' := by linear_combination (-A') * eB + B'' * eA
  refine ⟨opP A' (delta (-1)), ⟨opP_Hin _ delta_neg_one_mem_Hin, opP B'' (delta (-1)), opP_Hin _ delta_neg_one_mem_Hin,
    ?_⟩, ?_⟩
  · rw [← opP_mul_apply, ← opP_mul_apply, hpoly]
  · rw [pair_opP h _ delta_neg_one_mem_Hin, pair_delta h, mul_one, hw]
    exact hA'

/-- **`e_λ ∈ K` exactly when the echo has a zero at `λ̄`.** -/
theorem geo_mem_K_iff (hA : A ≠ 0) (hB : B ≠ 0) {lam : ℂ} (h : ‖lam‖ < 1) :
    geo lam h ∈ (model A B).K ↔ rootMultiplicity (conj lam) B < rootMultiplicity (conj lam) A := by
  rw [geo_mem_K_iff_pair]
  constructor
  · intro H
    by_contra hle
    push Not at hle
    obtain ⟨f, hf, hne⟩ := exists_pair_ne_of_le hA h hle
    exact hne (H f hf)
  · intro hlt f hf
    obtain ⟨hfin, g, hg, hfg⟩ := hf
    exact pair_eq_zero_of_graph hB h hlt hfin hg hfg

/-- **The discrete Lax–Phillips theorem for a rational echo `S = A/B`**: `λ` is an eigenvalue of the compressed wave operator
exactly when `|λ| < 1` and `S` has a zero at `λ̄`. -/
theorem modelSpectrum (hA : A ≠ 0) (hB : B ≠ 0) (lam : ℂ) :
    (model A B).IsEigenZ lam ↔ ‖lam‖ < 1 ∧ rootMultiplicity (conj lam) B < rootMultiplicity (conj lam) A := by
  rw [isEigenZ_iff]
  exact ⟨fun ⟨h, hK⟩ => ⟨h, (geo_mem_K_iff hA hB h).1 hK⟩, fun ⟨h, hlt⟩ => ⟨h, (geo_mem_K_iff hA hB h).2 hlt⟩⟩

/-- **The one constraint at a pole.** If the echo has a pole at `λ̄` in the disc (a bound state), every incoming `g` whose echo
`h` is incoming has `⟪e_λ, g⟫ = 0`. -/
theorem constraint_of_pole (hA : A ≠ 0) {lam : ℂ} (h : ‖lam‖ < 1)
    (hpole : rootMultiplicity (conj lam) A < rootMultiplicity (conj lam) B) {f g : Mom} (hf : f ∈ Hin) (hg : g ∈ Hin)
    (hfg : opP B f = opP A g) : pair h g = 0 :=
  pair_eq_zero_of_graph hA h hpole hg hf hfg.symm

/-- **A bound state is never an eigenvalue**: at a pole of the echo the pairing does not vanish on `D₋`. -/
theorem not_isEigenZ_of_pole (hA : A ≠ 0) (hB : B ≠ 0) {lam : ℂ}
    (hpole : rootMultiplicity (conj lam) A < rootMultiplicity (conj lam) B) : ¬ (model A B).IsEigenZ lam := by
  rw [modelSpectrum hA hB]
  rintro ⟨-, hlt⟩
  omega

/-- With no common zero in the disc, the eigenvalues are the conjugates of the zeros of `A` in the disc. -/
theorem modelSpectrum_of_coprime (hA : A ≠ 0) (hB : B ≠ 0) (hcop : ∀ w : ℂ, ‖w‖ < 1 → eval w A = 0 → eval w B ≠ 0)
    (lam : ℂ) : (model A B).IsEigenZ lam ↔ ‖lam‖ < 1 ∧ eval (conj lam) A = 0 := by
  rw [modelSpectrum hA hB]
  refine and_congr_right fun h => ⟨fun hlt => ?_, fun h0 => ?_⟩
  · have hpos : 0 < rootMultiplicity (conj lam) A := lt_of_le_of_lt (Nat.zero_le _) hlt
    exact (rootMultiplicity_pos hA).1 hpos
  · have hn : ‖conj lam‖ < 1 := by rwa [Complex.norm_conj]
    rw [rootMultiplicity_eq_zero (hcop _ hn h0)]
    exact (rootMultiplicity_pos hA).2 h0

theorem rootMultiplicity_neg_eq (p : ℂ[X]) (w : ℂ) : rootMultiplicity w (-p) = rootMultiplicity w p := by
  by_cases hp : p = 0
  · simp [hp]
  · have e : -p = C (-1) * p := by simp
    rw [e, rootMultiplicity_mul (by simp [hp]), rootMultiplicity_C, zero_add]

/-- The sign of the echo does not change the spectrum. -/
theorem modelSpectrum_neg (hA : A ≠ 0) (hB : B ≠ 0) (lam : ℂ) :
    (model (-A) B).IsEigenZ lam ↔ ‖lam‖ < 1 ∧ rootMultiplicity (conj lam) B < rootMultiplicity (conj lam) A := by
  rw [modelSpectrum (neg_ne_zero.2 hA) hB, rootMultiplicity_neg_eq]

end RH.WaveSystem.TrackJ2
