import Vendor.Whole.Jan01.NetworkTrees.EveryLevel
import Vendor.Whole.Jan01.HoleSheet.Sheet
import Vendor.Whole.Dec18.TurokCmHartnollMp.HeckeHoles
import Vendor.Nov17.LatticeClasses

/-!
# The network of the shtuka is its holes: one warm hole, the photon's, and every other mode at or past extremality

Tom, 2027-01-01, after `RH.HoleSheet`: "wire it up and join it and see where it take us".

The shtuka at a prime level `p` is the network of the supersingular classes with the `ℓ`-isogenies, `ℓ ≠ p`: a
`YangMills.HalfStepFamily` with `q = ℓ`, the Brandt matrix as `count` and Eichler's masses, with Ramanujan's bound, at every
prime level (`RH.FltInputs.ramanujan_every_level`). Its Laplacian `(q + 1) − B` is a network of springs whose trees are the cusp
value (`RH.NetworkTrees.matrix_tree`, `sum_treeCount_eq_cuspDet`). The Hecke eigenvalue `λ` is the hole of mass `λ/4` and spin
`√q/2`, its horizons the Frobenius roots halved (`RH.HeckeHoles.kerrDelta_hole`); the photon, `λ = q + 1`, is the hole with
horizons `q/2` and `1/2` (`photon_hole`).

## What is new

* **`r_eq_spin_over_mass`**, `kappa_eq`, `one_sub_r_eq`: the contraction of one averaged half-step of the network,
  `r = 2√q/(q + 1)` of `YangMills.HalfStepFamily`, is the spin over the mass of the photon's hole, `a/M`; `κ = r²` is `(a/M)²`; and
  the gap `1 − r` is `(M − a)/M`, how far the photon's hole is from extremality. `four_gap`: `4(M − a) = (√q − 1)²`, the thesis's
  gap. So `kappa_le_one` is the photon hole's Kerr bound `a ≤ M`. The tree had the ratio itself at every level, in the
  transfer operator's definition (`RH.PictureJoins.brandt_hasRatio_every_level`, `HasRatio (halfStepCLM F) F.r`); new is which
  hole it is.
* **`photon_round`**: the photon's hole is round, `a² ≤ r₊²` (`r₊ = q/2`), on the opening `a² = r₊²` exactly at `q = 1`, which is
  exactly where `a = M` and the walk has no gap.
* **`mode_sq_le`**, **`mode_overExtremal`**, `mode_mass_le_spin`: with Ramanujan's bound, every real mode of the network other than
  the photon, `B u = λ u`, `u ≠ 0`, `λ ≠ q + 1`, has `λ² ≤ 4q`: its hole has no two real horizons, and its mass is at most the
  photon hole's spin. The photon is the only warm hole of the network.
* **`spring_energy`**: with the bound, on every displacement with weighted sum zero the energy of the springs,
  `Σ mᵢ uᵢ ((q + 1) uᵢ − (B u)ᵢ)`, lies between `4(M − a)` and `4(M + a)` times `Σ mᵢ uᵢ²`: the network is as stiff as the photon's
  hole is far from extremality, and no stiffer than `4(M + a)`.
* **`holes_every_level`**: all of it at every prime level `p` and every prime `ℓ ≠ p`, no hypothesis.

## What it teaches

The walk on the shtuka's network, the thing Ramanujan's bound is about, mixes at the rate `a/M` of one hole, the photon's: the
walk's gap is the photon hole's distance from extremality, and the springs' stiffness is four times that distance. Every other
mode is a hole at or past extremality, with its horizons on the circle `|r| = a` (`RH.HeckeHoles.tempered_horizon`). A walk with
no gap would need the photon's hole to be extremal, on the opening, which happens only at `q = 1`. In the language of
`RH.HoleSheet`: the one warm hole is round, and the others sit on the opening.

**Triviality check.** `r_eq_spin_over_mass` is the algebra `2√q/(q + 1) = (√q/2)/((q + 1)/4)`; what it says is which hole the
tree's contraction is. `mode_sq_le` is the Ramanujan inequality at an eigenvector, after the balance and the row sum put the
eigenvector off the constants. `spring_energy` is Cauchy–Schwarz for the masses with the bound. The content is the bound at every
level, which is `ramanujan_every_level`.

**What is not here.** The product of the springs' stiffnesses, the trees, between `(√ℓ − 1)^{2(h−1)}` and `(√ℓ + 1)^{2(h−1)}`
(it needs the eigenvalues of the mass-symmetric Brandt matrix); complex eigenvalues (the network is symmetric for the masses, so
there are none, but that is not used here).
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleNetwork

open Finset YangMills RH.HeckeHoles

/-- The mass of the photon's hole at `q`: `(q + 1)/4`. -/
def photonM (q : ℝ) : ℝ := (q + 1) / 4

/-- The spin of the photon's hole at `q`, the spin of every hole of the network: `√q/2`. -/
def photonA (q : ℝ) : ℝ := √q / 2

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-! ## 1. The walk's contraction is the photon hole's spin over its mass -/

/-- **The contraction of one averaged half-step is `a/M` of the photon's hole.** -/
theorem r_eq_spin_over_mass : F.r = photonA F.q / photonM F.q := by
  unfold HalfStepFamily.r photonA photonM
  have : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  field_simp
  ring

/-- **`κ = (a/M)²`.** -/
theorem kappa_eq : F.kappa = (photonA F.q / photonM F.q) ^ 2 := by
  rw [← F.r_sq_vendored, r_eq_spin_over_mass]

/-- **The gap is the photon hole's distance from extremality**, `1 − r = (M − a)/M`. -/
theorem one_sub_r_eq : 1 - F.r = (photonM F.q - photonA F.q) / photonM F.q := by
  have hM : 0 < photonM F.q := by unfold photonM; positivity
  rw [r_eq_spin_over_mass, sub_div, div_self hM.ne']

/-- **Four times that distance is the thesis's gap** `(√q − 1)²`. -/
theorem four_gap {q : ℝ} (hq : 0 ≤ q) : 4 * (photonM q - photonA q) = (√q - 1) ^ 2 := by
  unfold photonM photonA
  have := Real.sq_sqrt hq
  linear_combination (-1 : ℝ) * this

theorem four_sum {q : ℝ} (hq : 0 ≤ q) : 4 * (photonM q + photonA q) = (√q + 1) ^ 2 := by
  unfold photonM photonA
  have := Real.sq_sqrt hq
  linear_combination (-1 : ℝ) * this

/-- **The photon's hole is round**: with its outer horizon `q/2`, `a² ≤ r₊²`, with equality exactly at `q = 1`, which is exactly
where `a = M`. -/
theorem photon_round {q : ℝ} (hq : 1 ≤ q) :
    photonA q ^ 2 ≤ (q / 2) ^ 2 ∧ (photonA q ^ 2 = (q / 2) ^ 2 ↔ q = 1) ∧ (photonA q = photonM q ↔ q = 1) := by
  have h0 : (0 : ℝ) ≤ q := by linarith
  have hs := Real.sq_sqrt h0
  have ha : photonA q ^ 2 = q / 4 := by unfold photonA; rw [div_pow, hs]; ring
  refine ⟨by rw [ha]; nlinarith, ⟨fun h => ?_, fun h => by rw [ha, h]; norm_num⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [ha] at h; nlinarith
  · have e : (√q - 1) ^ 2 = 0 := by rw [← four_gap h0, h, sub_self, mul_zero]
    have e1 : √q = 1 := by nlinarith [sq_nonneg (√q - 1)]
    rw [← hs, e1]; norm_num
  · subst h; unfold photonA photonM; norm_num

/-! ## 2. Every other mode is a hole at or past extremality -/

/-- The photon is a mode: `B 1 = (q + 1) 1`, and the masses are a left mode. -/
theorem mass_sum_step (u : ι → ℝ) : ∑ i, F.mass i * ∑ j, (F.count i j : ℝ) * u j = ((F.q : ℝ) + 1) * ∑ i, F.mass i * u i := by
  have hb : ∀ i j, F.mass i * (F.count i j : ℝ) = F.mass j * (F.count j i : ℝ) := F.balance
  calc ∑ i, F.mass i * ∑ j, (F.count i j : ℝ) * u j = ∑ i, ∑ j, F.mass j * (F.count j i : ℝ) * u j := by
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [← mul_assoc, hb]
    _ = ∑ j, ∑ i, F.mass j * (F.count j i : ℝ) * u j := sum_comm
    _ = ∑ j, F.mass j * u j * ∑ i, (F.count j i : ℝ) := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ = ((F.q : ℝ) + 1) * ∑ i, F.mass i * u i := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        have hw : ∑ i, (F.count j i : ℝ) = (F.q : ℝ) + 1 := by exact_mod_cast F.ward j
        rw [hw]; ring

/-- **A mode other than the photon is off the constants.** -/
theorem mode_wsum {u : ι → ℝ} {lam : ℝ} (he : ∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) (hne : lam ≠ (F.q : ℝ) + 1) :
    ∑ i, F.mass i * u i = 0 := by
  have h := mass_sum_step F u
  simp only [he] at h
  have e : lam * ∑ i, F.mass i * u i = ((F.q : ℝ) + 1) * ∑ i, F.mass i * u i := by
    rw [← h, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have e2 : (lam - ((F.q : ℝ) + 1)) * ∑ i, F.mass i * u i = 0 := by linear_combination e
  exact (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 hne)

/-- **Ramanujan's bound at a mode**: every real mode other than the photon has `λ² ≤ 4q`. -/
theorem mode_sq_le (h : F.Ramanujan) {u : ι → ℝ} (hu : u ≠ 0) {lam : ℝ} (he : ∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i)
    (hne : lam ≠ (F.q : ℝ) + 1) : lam ^ 2 ≤ 4 * F.q := by
  have hb := h u (mode_wsum F he hne)
  simp only [he] at hb
  have hS : 0 < ∑ i, F.mass i * u i ^ 2 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i, u i ≠ 0 := by
      by_contra hc; push_neg at hc; exact hu (funext hc)
    exact lt_of_lt_of_le (mul_pos (F.mass_pos i₀) (pow_pos_of_ne_zero_of_sq hi₀))
      (single_le_sum (f := fun i => F.mass i * u i ^ 2) (fun i _ => mul_nonneg (F.mass_pos i).le (sq_nonneg _)) (mem_univ i₀))
  have e : ∑ i, F.mass i * (lam * u i) ^ 2 = lam ^ 2 * ∑ i, F.mass i * u i ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e] at hb
  exact le_of_mul_le_mul_right hb hS
where
  pow_pos_of_ne_zero_of_sq {x : ℝ} (hx : x ≠ 0) : 0 < x ^ 2 := by positivity

/-- **It is a hole at or past extremality**: it has no two real horizons. -/
theorem mode_overExtremal (h : F.Ramanujan) {u : ι → ℝ} (hu : u ≠ 0) {lam : ℝ}
    (he : ∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) (hne : lam ≠ (F.q : ℝ) + 1) :
    ¬ ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta (lam / 4) (√(F.q : ℝ) / 2) r₁ = 0 ∧ kerrDelta (lam / 4) (√(F.q : ℝ) / 2) r₂ = 0 := by
  rw [hole_two_horizons_iff (Nat.cast_nonneg _)]
  exact not_lt.2 (mode_sq_le F h hu he hne)

/-- **Its mass is at most the photon hole's spin.** -/
theorem mode_mass_le_spin (h : F.Ramanujan) {u : ι → ℝ} (hu : u ≠ 0) {lam : ℝ}
    (he : ∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) (hne : lam ≠ (F.q : ℝ) + 1) : |lam / 4| ≤ photonA F.q := by
  have h1 := mode_sq_le F h hu he hne
  have hs := Real.sq_sqrt (Nat.cast_nonneg F.q : (0 : ℝ) ≤ F.q)
  have hA : 0 ≤ photonA F.q := by unfold photonA; positivity
  rw [abs_le]
  unfold photonA
  constructor <;> nlinarith [Real.sqrt_nonneg (F.q : ℝ)]

/-! ## 3. The springs are as stiff as the photon's hole is far from extremality -/

/-- **The energy of the springs**: with the bound, on every displacement with weighted sum zero,
`4(M − a) Σ mᵢuᵢ² ≤ Σ mᵢ uᵢ ((q + 1)uᵢ − (Bu)ᵢ) ≤ 4(M + a) Σ mᵢuᵢ²`. -/
theorem spring_energy (h : F.Ramanujan) {u : ι → ℝ} (hu : ∑ i, F.mass i * u i = 0) :
    4 * (photonM F.q - photonA F.q) * ∑ i, F.mass i * u i ^ 2 ≤
        ∑ i, F.mass i * u i * (((F.q : ℝ) + 1) * u i - ∑ j, (F.count i j : ℝ) * u j) ∧
      ∑ i, F.mass i * u i * (((F.q : ℝ) + 1) * u i - ∑ j, (F.count i j : ℝ) * u j) ≤
        4 * (photonM F.q + photonA F.q) * ∑ i, F.mass i * u i ^ 2 := by
  set S := ∑ i, F.mass i * u i ^ 2 with hSd
  set Bu : ι → ℝ := fun i => ∑ j, (F.count i j : ℝ) * u j with hBu
  set X := ∑ i, F.mass i * u i * Bu i with hX
  have hS0 : 0 ≤ S := sum_nonneg fun i _ => mul_nonneg (F.mass_pos i).le (sq_nonneg _)
  have hq0 : (0 : ℝ) ≤ F.q := Nat.cast_nonneg _
  have hsq := Real.sq_sqrt hq0
  -- Cauchy–Schwarz for the masses
  have hcs : X ^ 2 ≤ S * ∑ i, F.mass i * Bu i ^ 2 := by
    have := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => √(F.mass i) * u i) (fun i => √(F.mass i) * Bu i)
    have hm : ∀ i, √(F.mass i) ^ 2 = F.mass i := fun i => Real.sq_sqrt (F.mass_pos i).le
    have e1 : ∑ i, √(F.mass i) * u i * (√(F.mass i) * Bu i) = X := sum_congr rfl fun i _ => by
      have := hm i; linear_combination (u i * Bu i) * this
    have e2 : ∑ i, (√(F.mass i) * u i) ^ 2 = S := sum_congr rfl fun i _ => by
      have := hm i; linear_combination (u i ^ 2) * this
    have e3 : ∑ i, (√(F.mass i) * Bu i) ^ 2 = ∑ i, F.mass i * Bu i ^ 2 := sum_congr rfl fun i _ => by
      have := hm i; linear_combination (Bu i ^ 2) * this
    rwa [e1, e2, e3] at this
  have hR : ∑ i, F.mass i * Bu i ^ 2 ≤ 4 * (F.q : ℝ) * S := h u hu
  have hX2 : X ^ 2 ≤ (2 * √(F.q : ℝ) * S) ^ 2 := by
    have h1 : S * ∑ i, F.mass i * Bu i ^ 2 ≤ S * (4 * (F.q : ℝ) * S) := mul_le_mul_of_nonneg_left hR hS0
    have h2 : (2 * √(F.q : ℝ) * S) ^ 2 = S * (4 * (F.q : ℝ) * S) := by rw [mul_pow, mul_pow, hsq]; ring
    linarith
  have hXabs : |X| ≤ 2 * √(F.q : ℝ) * S := abs_le_of_sq_le_sq' hX2 (by positivity) |>.elim (fun a b => abs_le.2 ⟨a, b⟩)
  have hE : ∑ i, F.mass i * u i * (((F.q : ℝ) + 1) * u i - Bu i) = ((F.q : ℝ) + 1) * S - X := by
    rw [hSd, hX, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  have hEq : ∑ i, F.mass i * u i * (((F.q : ℝ) + 1) * u i - ∑ j, (F.count i j : ℝ) * u j) = ((F.q : ℝ) + 1) * S - X := hE
  rw [hEq]
  have hm4 : 4 * (photonM F.q - photonA F.q) = (F.q : ℝ) + 1 - 2 * √(F.q : ℝ) := by unfold photonM photonA; ring
  have hp4 : 4 * (photonM F.q + photonA F.q) = (F.q : ℝ) + 1 + 2 * √(F.q : ℝ) := by unfold photonM photonA; ring
  rw [hm4, hp4]
  have := abs_le.1 hXabs
  constructor <;> nlinarith [this.1, this.2]

/-! ## 4. At every prime level -/

open ModularCurve in
/-- **At every prime level the network of the shtuka is its holes.** For every prime `p` and every prime `ℓ ≠ p`, the
`ℓ`-isogeny network of the supersingular classes: its walk contracts by `(a/M)²` of the photon's hole, its gap is that hole's
distance from extremality, every real mode other than the photon is a hole with no two real horizons and mass at most the
photon hole's spin, and its springs have energy between `4(M − a)` and `4(M + a)` per unit of weighted norm off the constants.
No hypothesis. -/
theorem holes_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      F.r = photonA ℓ / photonM ℓ ∧ F.walk.Contracts ((photonA ℓ / photonM ℓ) ^ 2) ∧
      1 - F.r = (photonM ℓ - photonA ℓ) / photonM ℓ ∧
      (photonA ℓ ^ 2 < ((ℓ : ℝ) / 2) ^ 2) ∧
      (∀ (u : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam : ℝ), u ≠ 0 →
        (∀ i, ∑ j, (F.count i j : ℝ) * u j = lam * u i) → lam ≠ (ℓ : ℝ) + 1 →
          lam ^ 2 ≤ 4 * (ℓ : ℝ) ∧ |lam / 4| ≤ photonA ℓ ∧
            ¬ ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta (lam / 4) (√(ℓ : ℝ) / 2) r₁ = 0 ∧ kerrDelta (lam / 4) (√(ℓ : ℝ) / 2) r₂ = 0) ∧
      (∀ u : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ, ∑ i, F.mass i * u i = 0 →
        4 * (photonM ℓ - photonA ℓ) * ∑ i, F.mass i * u i ^ 2 ≤
            ∑ i, F.mass i * u i * (((ℓ : ℝ) + 1) * u i - ∑ j, (F.count i j : ℝ) * u j) ∧
          ∑ i, F.mass i * u i * (((ℓ : ℝ) + 1) * u i - ∑ j, (F.count i j : ℝ) * u j) ≤
            4 * (photonM ℓ + photonA ℓ) * ∑ i, F.mass i * u i ^ 2) := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  have hqr : (F.q : ℝ) = (ℓ : ℝ) := by exact_mod_cast hq
  have hl : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast ℓ.2.two_le
  refine ⟨F, hq, hc, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [r_eq_spin_over_mass, hqr]
  · rw [← hqr, ← kappa_eq]; exact F.contracts_vendored hR
  · rw [one_sub_r_eq, hqr]
  · have h1 := (photon_round (q := (ℓ : ℝ)) (by linarith)).1
    have h2 := (photon_round (q := (ℓ : ℝ)) (by linarith)).2.1
    exact lt_of_le_of_ne h1 fun h => by have := h2.1 h; linarith
  · intro u lam hu he hne
    rw [← hqr] at hne ⊢
    exact ⟨mode_sq_le F hR hu he hne, mode_mass_le_spin F hR hu he hne, mode_overExtremal F hR hu he hne⟩
  · intro u hu
    rw [← hqr]
    exact spring_energy F hR hu

end RH.HoleNetwork

end
