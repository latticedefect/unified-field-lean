import Vendor.Whole.Jan01.HoleNetwork.Trees
import Vendor.Whole.Dec28.DensityFabric.KohnSham

/-!
# Density functional theory on the shtuka

Tom, 2027-01-01: "put density function teory on the shutka".

**What the tree had**, used by name. The density functional of 24 and 28 December is for one wave of the billiard: the density of a prime is Poisson's kernel turned to the wave's Satake angle (`RH.DensityFunctional.density`), the eigenvalue is its first moment (`eigenvalue_of_density`), the densities fix the wave (`hohenberg_kohn`), each density is the one minimiser of an
entropy (`RH.DensityFabric.grandFunctional_eq_iff`), and a family of states has a Kohn–Sham density (`ksDensity`, `ks_equation`, `ks_minimizer`). The shtuka at a prime level is the network of the supersingular classes with the `ℓ`-isogenies, a `HalfStepFamily` with Ramanujan's bound at every level (`RH.FltInputs.ramanujan_every_level`), its modes the eigenvectors of the
symmetric Laplacian, exactly one of them the photon (`RH.HoleNetwork.exists_zero`, `zero_unique`), every other with its eigenvalue in the cone (`eig_bounds`). No file had the one on the other.

Here `F` is any `HalfStepFamily` with Ramanujan's bound: the shtuka's network at every prime level and every `ℓ` is one (`shtuka_every_level`).

**One mode.**
* `heckeVal k`: the eigenvalue of the network's step on the mode `k`, `hecke_mode`. **`cusp_cone`**: for every mode but the photon `|λ| ≤ 2√q`. So it has an angle, `modeAngle`, with `λ = 2√q cos θ` (`cos_modeAngle`).
* `modeDensity r k`: Poisson's kernel of radius `r` turned to that angle. **`eigenvalue_of_density`**: the eigenvalue is the first moment of the density.
* **`hohenberg_kohn`**: two modes whose densities agree at the photon's angle `0` have the same eigenvalue.
* **`mode_minimizes`**: each mode's density is the one minimiser of the entropy in the potential of its angle, with minimum `2π log(1 − r²)`.

**All the modes.** The cusp modes are one family of states.
* `shtukaDensity r`: their Kohn–Sham density. **`shtuka_ks`**: it is the Gibbs state of the effective potential and the one minimiser of its functional.
* **`card_cusp`**: there are `h − 1` cusp modes, `h` the number of classes. **`sum_cusp`**: their eigenvalues add up to `Tr B − (q + 1)`, the trace of the network less the photon.
* **`first_moment`**: so the first moment of the Kohn–Sham density of the shtuka is `2π r (Tr B − (q + 1))/(2√q (h − 1))`: the density knows the number of loops of the network, the isogenies from a class to itself.

**What it teaches.** On a wave the density functional reads one eigenvalue from one density. On the shtuka there is a whole family, and its Kohn–Sham density reads the trace, the quantity of Eichler's trace formula.

**Triviality check.** The one-mode theorems are those of `HohenbergKohn.lean` and `GibbsDensity.lean` at the network's angles; the content is that every mode but the photon is in the cone, which is Ramanujan's bound. `sum_cusp` is the trace of the symmetric Laplacian as the sum of its eigenvalues.

**Not here.** That the whole Kohn–Sham density fixes the multiset of eigenvalues (its Fourier coefficients are `r^n` times the means of `cos nθ`, which are traces of the `B(ℓⁿ)` by Hecke's recursion). `Tr B(ℓ)` as Eichler's class-number sum (`RH.EichlerTrace.brandt_trace`) is for the Brandt matrix of the class set, which is the supersingular network's under Čerednik–Drinfeld; that identification is not used here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.DensityShtuka

open Real Finset Matrix YangMills RH.HoleNetwork RH.DensityFabric
open RH.Hammer.WeilCohnElkies (poissonK)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι)

/-- The eigenvalue of the network's step on the mode `k`. -/
def heckeVal (k : ι) : ℝ := (F.q : ℝ) + 1 - (symLap_isHermitian F).eigenvalues k

/-- The cusp modes: every mode but the photon. -/
abbrev Cusp : Type _ := {k : ι // (symLap_isHermitian F).eigenvalues k ≠ 0}

theorem hecke_mode (k i : ι) : ∑ j, (F.count i j : ℝ) * mode (symLap_isHermitian F) k j = heckeVal F k * mode (symLap_isHermitian F) k i :=
  mode_eigen (symLap_isHermitian F) k i

/-- **Every mode but the photon is in the cone.** -/
theorem cusp_cone (h : F.Ramanujan) (k : Cusp F) : |heckeVal F k| ≤ 2 * √(F.q : ℝ) := by
  obtain ⟨h1, h2⟩ := eig_bounds (symLap_isHermitian F) h k.2
  have hq0 : (0 : ℝ) ≤ F.q := Nat.cast_nonneg _
  rw [four_gap hq0] at h1
  rw [four_sum hq0] at h2
  have hs := Real.sq_sqrt hq0
  rw [heckeVal, abs_le]
  constructor <;> nlinarith

/-- The angle of a cusp mode. -/
def modeAngle (k : ι) : ℝ := arccos (heckeVal F k / (2 * √(F.q : ℝ)))

theorem cos_modeAngle (h : F.Ramanujan) (hq : 0 < F.q) (k : Cusp F) : cos (modeAngle F k) = heckeVal F k / (2 * √(F.q : ℝ)) := by
  have hs : 0 < 2 * √(F.q : ℝ) := by have := (Nat.cast_pos (α := ℝ)).2 hq; positivity
  obtain ⟨a, b⟩ := abs_le.1 (cusp_cone F h k)
  exact cos_arccos (by rw [le_div_iff₀ hs]; linarith) (by rw [div_le_iff₀ hs]; linarith)

/-- **The eigenvalue is `2√q cos θ`.** -/
theorem heckeVal_eq (h : F.Ramanujan) (hq : 0 < F.q) (k : Cusp F) : heckeVal F k = 2 * √(F.q : ℝ) * cos (modeAngle F k) := by
  have hs : 0 < 2 * √(F.q : ℝ) := by have := (Nat.cast_pos (α := ℝ)).2 hq; positivity
  rw [cos_modeAngle F h hq k]; field_simp

/-- The density of a mode: Poisson's kernel of radius `r` turned to its angle. -/
def modeDensity (r : ℝ) (k : ι) (θ : ℝ) : ℝ := poissonK r (θ - modeAngle F k)

/-- **The eigenvalue is the first moment of the density.** -/
theorem eigenvalue_of_density (h : F.Ramanujan) (hq : 0 < F.q) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (k : Cusp F) :
    heckeVal F k = √(F.q : ℝ) / (π * r) * ∫ θ in (0 : ℝ)..2 * π, cos θ * modeDensity F r k θ := by
  simp only [modeDensity]
  rw [RH.DensityFunctional.integral_cos_shift h0 h1, heckeVal_eq F h hq k]
  have := Real.pi_pos
  field_simp

/-- **Hohenberg–Kohn on the shtuka**: two cusp modes whose densities agree at the photon's angle `0` have the same eigenvalue. -/
theorem hohenberg_kohn (h : F.Ramanujan) (hq : 0 < F.q) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (k k' : Cusp F)
    (he : modeDensity F r k 0 = modeDensity F r k' 0) : heckeVal F k = heckeVal F k' := by
  have hc := RH.DensityFunctional.poissonK_cos_inj h0 h1 he
  rw [zero_sub, zero_sub, cos_neg, cos_neg] at hc
  rw [heckeVal_eq F h hq k, heckeVal_eq F h hq k', hc]

/-- **Each mode's density is the one minimiser of the entropy in the potential of its angle.** -/
theorem mode_minimizes {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (k : ι) :
    grandFunctional r (modeAngle F k) (modeDensity F r k) = 2 * π * Real.log (1 - r ^ 2) ∧
      ∀ q : ℝ → ℝ, Continuous q → (∀ θ, 0 ≤ q θ) → ∫ θ in (0 : ℝ)..2 * π, q θ = 2 * π →
        2 * π * Real.log (1 - r ^ 2) ≤ grandFunctional r (modeAngle F k) q ∧
          (grandFunctional r (modeAngle F k) q = 2 * π * Real.log (1 - r ^ 2) ↔ Set.EqOn q (modeDensity F r k) (Set.Icc 0 (2 * π))) :=
  ⟨grandFunctional_poisson h0 h1 _, fun _ hq hq0 hm => ⟨grandFunctional_ge h0 h1 _ hq hq0 hm, grandFunctional_eq_iff h0 h1 _ hq hq0 hm⟩⟩

/-! ## The family of the cusp modes -/

/-- The Kohn–Sham density of the shtuka: the mean of its cusp modes' densities. -/
def shtukaDensity (r θ : ℝ) : ℝ := ksDensity (fun k : Cusp F => modeAngle F k) r θ

/-- **The shtuka's Kohn–Sham system**: its density is the Gibbs state of the effective potential, and the one minimiser of its functional. -/
theorem shtuka_ks [Nonempty (Cusp F)] {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    (∀ θ, shtukaDensity F r θ = (1 - r ^ 2) * Real.exp (-ksPot (fun k : Cusp F => modeAngle F k) r θ)) ∧
      ∀ q : ℝ → ℝ, Continuous q → (∀ θ, 0 ≤ q θ) → ∫ θ in (0 : ℝ)..2 * π, q θ = 2 * π →
        2 * π * Real.log (1 - r ^ 2) ≤ ksFunctional (fun k : Cusp F => modeAngle F k) r q ∧
          (ksFunctional (fun k : Cusp F => modeAngle F k) r q = 2 * π * Real.log (1 - r ^ 2) ↔ Set.EqOn q (shtukaDensity F r) (Set.Icc 0 (2 * π))) :=
  ⟨fun θ => ks_equation h0 h1 _ θ, fun _ hq hq0 hm => ks_minimizer h0 h1 _ hq hq0 hm⟩

/-- **There are `h − 1` cusp modes.** -/
theorem card_cusp [Nonempty ι] (h : F.Ramanujan) (hq : 2 ≤ F.q) : Fintype.card (Cusp F) = Fintype.card ι - 1 := by
  classical
  obtain ⟨k0, hk0⟩ := exists_zero (symLap_isHermitian F)
  have h1 : Fintype.card {k : ι // (symLap_isHermitian F).eigenvalues k = 0} = 1 :=
    Fintype.card_eq_one_iff.2 ⟨⟨k0, hk0⟩, fun k => Subtype.ext (zero_unique (symLap_isHermitian F) h hq k.2 hk0)⟩
  rw [Fintype.card_subtype_compl, h1]

/-- The trace of the symmetric Laplacian. -/
theorem trace_symLap : (symLap F).trace = ∑ i, ((F.q : ℝ) + 1 - (F.count i i : ℝ)) := by
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag, symLap, Matrix.of_apply, Matrix.one_apply_eq, mul_one]
  have := (sqrt_mass_pos F i).ne'
  field_simp

/-- **The eigenvalues of all the modes add up to the trace of the network.** -/
theorem sum_heckeVal : ∑ k, heckeVal F k = ∑ i, (F.count i i : ℝ) := by
  have h := (symLap_isHermitian F).trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at h
  rw [trace_symLap] at h
  simp only [heckeVal, sum_sub_distrib] at h ⊢
  linarith

/-- **The cusp modes add up to the trace less the photon.** -/
theorem sum_cusp [Nonempty ι] (h : F.Ramanujan) (hq : 2 ≤ F.q) : ∑ k : Cusp F, heckeVal F k = ∑ i, (F.count i i : ℝ) - ((F.q : ℝ) + 1) := by
  classical
  obtain ⟨k0, hk0⟩ := exists_zero (symLap_isHermitian F)
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun k : ι => (symLap_isHermitian F).eigenvalues k = 0) (heckeVal F)
  have hz : ∑ k : {k : ι // (symLap_isHermitian F).eigenvalues k = 0}, heckeVal F k = (F.q : ℝ) + 1 := by
    have h1 : Fintype.card {k : ι // (symLap_isHermitian F).eigenvalues k = 0} = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨k0, hk0⟩, fun k => Subtype.ext (zero_unique (symLap_isHermitian F) h hq k.2 hk0)⟩
    have e : ∀ k : {k : ι // (symLap_isHermitian F).eigenvalues k = 0}, heckeVal F k = (F.q : ℝ) + 1 := fun k => by rw [heckeVal, k.2, sub_zero]
    simp only [e, sum_const, card_univ, h1, one_smul]
  rw [sum_heckeVal, hz] at hsplit
  linarith

/-- **The first moment of the shtuka's Kohn–Sham density is its trace, less the photon.** -/
theorem first_moment [Nonempty (Cusp F)] [Nonempty ι] (h : F.Ramanujan) (hq : 2 ≤ F.q) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∫ θ in (0 : ℝ)..2 * π, cos θ * shtukaDensity F r θ =
      2 * π * r * ((∑ i, (F.count i i : ℝ) - ((F.q : ℝ) + 1)) / (2 * √(F.q : ℝ) * ((Fintype.card ι : ℝ) - 1))) := by
  have hq0 : 0 < F.q := by omega
  have hs : 0 < 2 * √(F.q : ℝ) := by have := (Nat.cast_pos (α := ℝ)).2 hq0; positivity
  have hc : (Fintype.card (Cusp F) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [card_cusp F h hq, Nat.cast_sub Fintype.card_pos]; push_cast; ring
  simp only [shtukaDensity]
  rw [integral_cos_ksDensity h0 h1]
  congr 1
  simp only [fun k : Cusp F => cos_modeAngle F h hq0 k, ← sum_div, sum_cusp F h hq, hc]
  field_simp

/-- **The shtuka's network at every prime level and every `ℓ` is such a family**, with Ramanujan's bound. -/
theorem shtuka_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (ModularCurve.heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (ModularCurve.heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : HalfStepFamily ↥(ModularCurve.ssPlaces p 1 (IsLocalRing.ResidueField A)), F.q = ℓ ∧
      (∀ i j, (F.count i j : ℤ) = ModularCurve.ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧ F.Ramanujan := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  exact ⟨F, hq, hc, hR⟩

end RH.DensityShtuka
