import Vendor.Whole.Dec30.WaysJoins.Round
import Vendor.Whole.Dec25.HurwitzWalk.Equidistribution
import Vendor.Whole.Dec25.HurwitzWalk.OneHypothesis
import Vendor.Whole.Dec25.EichlerLink.Check
import Vendor.Whole.Nov11.FourD

/-!
# Einstein's equation on the star of every norm, and Frobenius in the first departure from it

Tom, 2026-12-30: "see if we can use the mechanism of number theory frobiewus and get to the physics".

Take all Hurwitz quaternions of one norm as the steps from a site. Up to the fourth power they look the same in all directions, whatever the norm, so each such star carries Einstein's weak equation. The first way in which they do not look the same is, norm by norm, a coefficient of one cusp form.

**Used by name.** `RH.EichlerHurwitz.sum_S_unit_mul`, `heckeTr`, `heckeTr_eq_zero`, `invDim_checks`; `RH.EichlerLink.eichler_link_one`, `heckeTr_six_two`, `heckeTr_six_three`; `RH.HurwitzWalk.ramanujanAtTwo_of_forms`, `heckeTr_le_of_ramanujan`, `equidistribution_six_three`; `RH.FourD.hurwitz_moment_two`, `hurwitz_moment_four`; `RH.DLadder.Four.card_S_prime'`.

* **`star_round`**, **`einstein_on_star`**, `star_count`: the Hurwitz quaternions of any norm `m` are round to the fourth power, and Einstein's weak equation is one number along each. At an odd prime `p` they are `24 (p + 1)`: the `p + 1` steps of Hecke's operator, each a turned copy of the 24 units.
* **`departure_is_frobenius`**, `departure`: in the second and the fourth power no star departs from roundness. In the sixth the departure along time, of the star of norm `m`, is `24 a(m)`, with `a(m)` the coefficients of one eigenform of weight 8 on `Γ₀(2)`; `a(2) = −8`, for the 24 ways, and `a(3) = 12`. At an odd prime such a number is the trace of Frobenius (Deligne, not in this file).
* **`rounder`**: if the forms of level 2 have Deligne's bound (`FormsRamanujan`), the departure per vector, at an odd prime `p`, on vectors made of length 1, is at most `2√p/(p + 1)`; for the 24 units it is 1. `RH.GLnGalois.formsRamanujan_of_gln` supplies the bound from two theorems of constantterm/gln, named there from an accepted Lean proof that is not built here. With nothing assumed it is at most 1 (`heckeTr_prime_le`). Beside it `RH.HurwitzGauge.abs_hurwitzKappa_le_ramanujan`, the same bound for every spin.
* **`rounder_by_three`**: along the powers of 3 the departure per vector goes to 0, with nothing assumed.

**What it teaches.** A symmetric tensor is tested by fourth powers, and there the units keep nothing uneven (`invDim 4 = 0`). So on every star the weak equation is the change of an action. That is not why the curvature of the ways is Einstein's. Its action has six factors of direction, and of the five forms that the lattice allows there one is blind to the moves of the sites, and it is Einstein's (computed): that freedom does it, not the missing trace.
At the sixth power a star of steps first shows the lattice (`RH.FourD.hurwitz_not_isotropic_six`), and so does a scalar wave. A wave of the metric shows it earlier, by a form of the eighth degree: `Splitting.lean`. The steps at an odd prime give the symmetry back, at the rate that Ramanujan's bound allows. The steps at 2 do not: 2 is the lattice's own prime, and its star is always one turned copy of the 24.

**Triviality check.** `star_round` is an average over the 24 units, which turn every star into itself. The link of the sixth power with the form is Eichler's, proved in the tree; that such walks spread as fast as they can is Lubotzky, Phillips and Sarnak's.
**What it is not.** The departure is that of the star of steps, seen along the axis of time. The whole departure in the sixth power is this one number times one fixed polynomial (computed; by hand, since the units on both sides keep only one).
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

open scoped Classical Quaternion

noncomputable section

namespace RH.WaysJoins

open Matrix Finset RH.DLadder.Four RH.DimensionVelocity RH.EichlerHurwitz CongruenceSubgroup UpperHalfPlane ModularFormClass RH.EichlerLink RH.HurwitzWalk

/-! ## 1. Every star of Hurwitz quaternions is round -/

/-- The four numbers of a Hurwitz quaternion. -/
def qr (x : ℌ) : Fin 4 → ℚ := ![(x : ℍ[ℚ]).re, (x : ℍ[ℚ]).imI, (x : ℍ[ℚ]).imJ, (x : ℍ[ℚ]).imK]

theorem qr_norm (x : ℌ) : qr x ⬝ᵥ qr x = nrm x := by
  rw [nrm_cast, Quaternion.normSq_def']; simp [qr, dotProduct, Fin.sum_univ_four]; ring

/-- A direction, turned by a quaternion. -/
def turnBack (x : ℌ) (w : Fin 4 → ℚ) : Fin 4 → ℚ :=
  ![qr x 0 * w 0 + qr x 1 * w 1 + qr x 2 * w 2 + qr x 3 * w 3, -qr x 1 * w 0 + qr x 0 * w 1 - qr x 3 * w 2 + qr x 2 * w 3,
    -qr x 2 * w 0 + qr x 3 * w 1 + qr x 0 * w 2 - qr x 1 * w 3, -qr x 3 * w 0 - qr x 2 * w 1 + qr x 1 * w 2 + qr x 0 * w 3]

theorem qr_mul (u x : ℌ) (w : Fin 4 → ℚ) : qr (u * x) ⬝ᵥ w = qr u ⬝ᵥ turnBack x w := by
  simp [qr, turnBack, dotProduct, Fin.sum_univ_four]; ring

theorem turnBack_norm (x : ℌ) (w : Fin 4 → ℚ) : turnBack x w ⬝ᵥ turnBack x w = nrm x * (w ⬝ᵥ w) := by
  rw [← qr_norm]; simp [turnBack, dotProduct, Fin.sum_univ_four]; ring

/-- The 24 units are the 24 vectors of `RH.FourD.hurwitzStar`. -/
theorem units_star (k : ℕ) (w : Fin 4 → ℚ) : ∑ u ∈ S 1, (qr u ⬝ᵥ w) ^ k = RH.FourD.moment RH.FourD.hurwitzStar k (w 0, w 1, w 2, w 3) := by
  let f : ℌ → ℚ × ℚ × ℚ × ℚ := fun u => (qr u 0, qr u 1, qr u 2, qr u 3)
  have half : ∀ u : ℌ, f u = (((dbl u).1 : ℚ) / 2, ((dbl u).2.1 : ℚ) / 2, ((dbl u).2.2.1 : ℚ) / 2, ((dbl u).2.2.2 : ℚ) / 2) := fun u => by
    have c := crd_spec u
    simp only [f, qr, dbl]; rw [c]; simp [hq_re, hq_imI, hq_imJ, hq_imK]; refine ⟨?_, ?_, ?_⟩ <;> ring
  have inj : Function.Injective f := fun a b h => by
    rw [half a, half b] at h; simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have g : ∀ s t : ℤ, (s : ℚ) / 2 = (t : ℚ) / 2 → s = t := fun s t e => by have : (s : ℚ) = t := by linarith
                                                                             exact_mod_cast this
    exact dbl_injective (Prod.ext (g _ _ h1) (Prod.ext (g _ _ h2) (Prod.ext (g _ _ h3) (g _ _ h4))))
  have im : (S 1).image f = RH.FourD.hurwitzStar.toFinset := by
    refine Finset.eq_of_subset_of_card_le (fun t ht => ?_) ?_
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
      have m : dbl u ∈ T4 := by have := sq4_dbl u; rw [mem_S.mp hu] at this; rcases h : dbl u with ⟨a, b, c, d⟩; rw [h] at this; rw [mem_T4]; simpa [sq4] using this
      rw [half, List.mem_toFinset]
      exact (by decide +kernel : ∀ v ∈ T4, ((v.1 : ℚ) / 2, (v.2.1 : ℚ) / 2, (v.2.2.1 : ℚ) / 2, (v.2.2.2 : ℚ) / 2) ∈ RH.FourD.hurwitzStar) _ m
    · rw [Finset.card_image_of_injective _ inj, card_S_one]; exact (List.toFinset_card_le _).trans (by rw [RH.FourD.hurwitzStar_length])
  have nd := star_nodup
  rw [RH.FourD.moment, ← List.sum_toFinset _ nd, ← im, Finset.sum_image fun a _ b _ h => inj h]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [f, RH.FourD.dot4, dotProduct, Fin.sum_univ_four]

/-- Averaging over the units, which turn every star into itself. -/
theorem star_average (m k : ℕ) (w : Fin 4 → ℚ) : 24 * ∑ x ∈ S m, (qr x ⬝ᵥ w) ^ k = ∑ x ∈ S m, RH.FourD.moment RH.FourD.hurwitzStar k (turnBack x w 0, turnBack x w 1, turnBack x w 2, turnBack x w 3) := by
  have h : ∑ u ∈ S 1, ∑ x ∈ S m, (qr (u * x) ⬝ᵥ w) ^ k = 24 * ∑ x ∈ S m, (qr x ⬝ᵥ w) ^ k := by
    rw [Finset.sum_congr rfl fun u hu => sum_S_unit_mul hu m fun x => (qr x ⬝ᵥ w) ^ k, Finset.sum_const, card_S_one, nsmul_eq_mul]; norm_num
  rw [← h, Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by simp only [qr_mul]; exact units_star k _

/-- **Every star of Hurwitz quaternions is round to the fourth power**: all those of one norm, whatever the norm. -/
theorem star_round (m : ℕ) : Round4 (S m) (fun x a => ((qr x a : ℚ) : ℝ)) m := by
  have nq : ∀ (x : ℌ) (w : Fin 4 → ℚ), RH.FourD.nsq4 (turnBack x w 0, turnBack x w 1, turnBack x w 2, turnBack x w 3) = nrm x * (w ⬝ᵥ w) := fun x w => by
    rw [← turnBack_norm]; simp [RH.FourD.nsq4, RH.FourD.dot4, dotProduct, Fin.sum_univ_four]
  have h := Round4.of_rat (S := S m) (y := qr) (ρ := (m : ℚ)) (fun x hx => by rw [qr_norm, mem_S.mp hx]) (fun w => by
      have a := star_average m 2 w
      have b : ∑ x ∈ S m, RH.FourD.moment RH.FourD.hurwitzStar 2 (turnBack x w 0, turnBack x w 1, turnBack x w 2, turnBack x w 3) = (S m).card * (6 * (m * (w ⬝ᵥ w))) := by
        rw [Finset.sum_congr rfl fun x hx => show _ = 6 * ((m : ℚ) * (w ⬝ᵥ w)) by rw [RH.FourD.hurwitz_moment_two, nq, mem_S.mp hx], Finset.sum_const, nsmul_eq_mul]
      rw [b] at a; push_cast; linarith) (fun w => by
      have a := star_average m 4 w
      have b : ∑ x ∈ S m, RH.FourD.moment RH.FourD.hurwitzStar 4 (turnBack x w 0, turnBack x w 1, turnBack x w 2, turnBack x w 3) = (S m).card * (3 * (m * (w ⬝ᵥ w)) ^ 2) := by
        rw [Finset.sum_congr rfl fun x hx => show _ = 3 * ((m : ℚ) * (w ⬝ᵥ w)) ^ 2 by rw [RH.FourD.hurwitz_moment_four, nq, mem_S.mp hx], Finset.sum_const, nsmul_eq_mul]
      rw [b] at a; push_cast; linarith)
  exact_mod_cast h

/-- **Einstein's weak equation on the star of every norm**: at an odd prime `p` that is the `24(p + 1)` steps of the walk, the Hecke step `p + 1` times 24. -/
theorem einstein_on_star {m : ℕ} (hm : 0 < m) {Ric T : Matrix (Fin 4) (Fin 4) ℝ} (hR : Ricᵀ = Ric) (hT : Tᵀ = T) (κ : ℝ) :
    (∀ x ∈ S m, (fun a => ((qr x a : ℚ) : ℝ)) ⬝ᵥ (Ric *ᵥ fun a => ((qr x a : ℚ) : ℝ)) - 1 / 3 * m * Ric.trace = κ * ((fun a => ((qr x a : ℚ) : ℝ)) ⬝ᵥ (T *ᵥ fun a => ((qr x a : ℚ) : ℝ)) - 1 / 6 * m * T.trace)) ↔ Ric - (1 / 2 * Ric.trace) • (1 : Matrix (Fin 4) (Fin 4) ℝ) = κ • T := by
  obtain ⟨g, hg⟩ := exists_norm m
  have := einstein_on_round (star_round m) ⟨g, mem_S.mpr hg⟩ (by exact_mod_cast hm) hR hT κ
  norm_num at this ⊢; exact this

theorem star_count {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (S p).card = 24 * (p + 1) := card_S_prime' hp hp2

/-! ## 2. What a star is not round in is a Frobenius trace -/

/-- `heckeTr 6 m` in plain numbers: the sixth-power departure from roundness of the star of norm `m`, seen along time. For a round set of vectors it is 0. -/
theorem departure (m : ℕ) : (heckeTr 6 m : ℚ) = ∑ x ∈ S m, (64 * qr x 0 ^ 6 - 80 * qr x 0 ^ 4 * m + 24 * qr x 0 ^ 2 * m ^ 2 - m ^ 3) := by
  rw [heckeTr]; push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  have t : ((htr x : ℤ) : ℚ) = 2 * qr x 0 := by rw [htr_cast]; simp [qr]
  simp only [RH.LefschetzTau.symTrace]; push_cast; rw [t]; ring

/-- **The first departure of a star from the same in all directions is a cusp form.** In the second and the fourth power no star departs, at any norm. In the sixth the departure of the star of norm `m` is `24 a(m)`, with `a(m)` the coefficients of one cusp form of weight 8 on `Γ₀(2)`, an eigenform; `a(2) = −8`, for the 24 ways, and `a(3) = 12`. -/
theorem departure_is_frobenius : (∀ m, heckeTr 2 m = 0 ∧ heckeTr 4 m = 0) ∧
    ∃ g : CuspForm (Gamma0 2) (((6 : ℕ) : ℤ) + 2), IsNormalizedEigenformWt (((6 : ℕ) : ℤ) + 2) 2 g ∧ (∀ m, (heckeTr 6 m : ℂ) = 24 * (qExpansion 1 g).coeff m) ∧ (qExpansion 1 g).coeff 2 = -8 ∧ (qExpansion 1 g).coeff 3 = 12 := by
  refine ⟨fun m => ⟨heckeTr_eq_zero (by norm_num) m, heckeTr_eq_zero (by norm_num) m⟩, ?_⟩
  obtain ⟨g, hg, hc⟩ := eichler_link_one (n := 6) (by norm_num) invDim_checks.1
  refine ⟨g, hg, hc, ?_, ?_⟩
  · have h := hc 2; rw [heckeTr_six_two] at h; push_cast at h; linear_combination -h / 24
  · have h := hc 3; rw [heckeTr_six_three] at h; push_cast at h; linear_combination -h / 24

/-- **Stack the `p + 1` turned copies that a prime gives, and the lattice gets rounder at the rate of Frobenius**: from Deligne's bound for the forms of level 2 the departure per vector, on vectors made of length 1, is at most `2√p/(p + 1)`, where one copy has 1. -/
theorem rounder {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h : RH.SpinCharacters.FormsRamanujan) : |(heckeTr 6 p : ℝ)| / ((S p).card * (p : ℝ) ^ 3) ≤ 2 * Real.sqrt p / (p + 1) := by
  have b := heckeTr_le_of_ramanujan (ramanujanAtTwo_of_forms h (n := 6) (by norm_num) hp hp2)
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [invDim_checks.1, rpow_eq_sqrt_pow] at b
  have s : Real.sqrt p ^ (6 + 1) = p ^ 3 * Real.sqrt p := by calc Real.sqrt p ^ 7 = (Real.sqrt p ^ 2) ^ 3 * Real.sqrt p := by ring
                                                                 _ = _ := by rw [Real.sq_sqrt p0.le]
  rw [s] at b
  rw [star_count hp hp2, div_le_div_iff₀ (by positivity) (by positivity)]; push_cast at b ⊢
  nlinarith [mul_le_mul_of_nonneg_right b (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1)]

/-- **Along the powers of 3 this is a theorem with nothing assumed**: the departure per vector goes to 0. The steps at 3 give back the turns that the lattice broke. -/
theorem rounder_by_three : Filter.Tendsto (fun k : ℕ => (heckeTr 6 (3 ^ k) : ℝ) / ((S (3 ^ k)).card * Real.sqrt ((3 ^ k : ℕ) : ℝ) ^ 6)) Filter.atTop (nhds 0) := by
  have := equidistribution_six_three; simp only [charAvg_eq] at this; exact this

end RH.WaysJoins
