import Vendor.Whole.Dec31.EdgeModes.Flip
import Vendor.Whole.Dec23.FltInputs.EveryLevel
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The supersingular networks are connected and not bipartite at every prime, and their edge modes split at every level

Tom, 2026-12-31: "so can't this be for all n?", "Build it".

* **`connected_of_ramanujan`, `nonBipartite_of_ramanujan`** (any half-step family with Ramanujan's bound and `q ≥ 2`): a function
  constant along every step is constant, and a function changing sign along every step is zero. Such a function is an eigenvector
  of the step for `q + 1` (resp. `−(q + 1)`, which forces weighted sum zero by the balance), and Ramanujan's bound `2√q < q + 1`
  leaves no room.
* **`ss_connected`, `ss_nonBipartite`** (no hypothesis): for every prime `p` and every prime `ℓ ≠ p`, the supersingular
  `ℓ`-isogeny network mod `p` (the support of FLT's `ssHeckeMatrixC p κ 1 ℓ`) is connected and not bipartite. From
  `RH.FltInputs.ramanujan_every_level`.
* **`split_every_level`**: at every `(p, ℓ)`, for every edge model of the network (oriented edges over the supersingular curves
  with a flip, every step of the network carried by an edge): `dim old = 2V − 1`, `dim new = P − 2V + 1`, and the flip is `+1` on
  `P − |H| − V` new modes and `−1` on `|H| − V + 1` (`RH.EdgeModes.EdgeData.flip_split`).

At 167 and `ℓ = 2` the edge model is built (`Network167.lean`, 42 edges, `7 + 6`).

**Not here.** The edge model of `(p, ℓ)` constructed as FLT's supersingular places of `X₀(ℓ)` mod `p` with the Fricke involution
`W_ℓ`: FLT has `IsAtkinLehnerLevelAut` and `autOnPlaces` as definitions and no existence theorem. The count of the self-dual edges
by class numbers, `f = ν(ℓ)·[(−ℓ/p) = −1]`, and `tr W_ℓ | new = f − 1`, are checked in Sage (12-31: `ℓ ≤ 13`, `5 ≤ p < 120`, no
mismatch), not in Lean.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EdgeModes

open Finset

section Family

variable {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι)

/-- The step applied to a function. -/
def step (u : ι → ℝ) (i : ι) : ℝ := ∑ j, (F.count i j : ℝ) * u j

theorem step_const (c : ℝ) (i : ι) : step F (fun _ => c) i = ((F.q : ℝ) + 1) * c := by
  simp only [step, ← Finset.sum_mul]
  rw [show (∑ j, (F.count i j : ℝ)) = ((F.q : ℝ) + 1) by exact_mod_cast F.ward i]

theorem weighted_sum_step (u : ι → ℝ) : ∑ i, F.mass i * step F u i = ((F.q : ℝ) + 1) * ∑ i, F.mass i * u i := by
  simp only [step, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : ∀ i, F.mass i * ((F.count i j : ℝ) * u j) = F.mass j * (F.count j i : ℝ) * u j := fun i => by
    rw [← mul_assoc, F.balance i j]
  simp only [this, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [show (∑ i, (F.count j i : ℝ)) = ((F.q : ℝ) + 1) by exact_mod_cast F.ward j]
  ring

/-- An eigenvector of the step for `±(q + 1)` with weighted sum zero vanishes, under Ramanujan's bound and `q ≥ 2`. -/
theorem eq_zero_of_eigen (hR : F.Ramanujan) (hq : 2 ≤ F.q) (u : ι → ℝ) (hsum : ∑ i, F.mass i * u i = 0) (s : ℝ)
    (hs : s ^ 2 = ((F.q : ℝ) + 1) ^ 2) (hu : ∀ i, step F u i = s * u i) : u = 0 := by
  have h := hR u hsum
  have e : ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2 = ((F.q : ℝ) + 1) ^ 2 * ∑ i, F.mass i * u i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hu i
    simp only [step] at this
    rw [this, mul_pow, hs]; ring
  rw [e] at h
  have hq' : (2 : ℝ) ≤ F.q := by exact_mod_cast hq
  have hpos : 0 < ((F.q : ℝ) + 1) ^ 2 - 4 * F.q := by nlinarith
  have hnn : ∀ i, 0 ≤ F.mass i * u i ^ 2 := fun i => mul_nonneg (F.mass_pos i).le (sq_nonneg _)
  have hS : ∑ i, F.mass i * u i ^ 2 = 0 := by
    have h0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hnn i
    nlinarith
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hnn i).1 hS i (Finset.mem_univ _)
  have hm := F.mass_pos i
  simp only [Pi.zero_apply]
  have : u i ^ 2 = 0 := by
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact h
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

/-- **A function constant along every step is constant.** -/
theorem connected_of_ramanujan (hR : F.Ramanujan) (hq : 2 ≤ F.q) (f : ι → ℝ)
    (hf : ∀ i j, F.count i j ≠ 0 → f i = f j) : ∀ i j, f i = f j := by
  have hstep : ∀ i, step F f i = ((F.q : ℝ) + 1) * f i := by
    intro i
    have : ∀ j, (F.count i j : ℝ) * f j = (F.count i j : ℝ) * f i := fun j => by
      by_cases h : F.count i j = 0
      · simp [h]
      · rw [hf i j h]
    rw [step, Finset.sum_congr rfl fun j _ => this j, ← Finset.sum_mul]
    rw [show (∑ j, (F.count i j : ℝ)) = ((F.q : ℝ) + 1) by exact_mod_cast F.ward i]
  intro i₀ j₀
  have hM : 0 < ∑ i, F.mass i := Finset.sum_pos (fun i _ => F.mass_pos i) ⟨i₀, Finset.mem_univ _⟩
  set c := (∑ i, F.mass i * f i) / ∑ i, F.mass i
  have hu := eq_zero_of_eigen F hR hq (fun i => f i - c) (by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [show c = (∑ i, F.mass i * f i) / ∑ i, F.mass i from rfl]
      field_simp; ring)
    ((F.q : ℝ) + 1) rfl (fun i => by
      have h1 : step F (fun i => f i - c) i = step F f i - step F (fun _ => c) i := by
        simp only [step, mul_sub, Finset.sum_sub_distrib]
      rw [h1, hstep, step_const]; ring)
  have hi := congrFun hu i₀
  have hj := congrFun hu j₀
  simp only [Pi.zero_apply, sub_eq_zero] at hi hj
  rw [hi, hj]

/-- **A function changing sign along every step is zero.** -/
theorem nonBipartite_of_ramanujan (hR : F.Ramanujan) (hq : 2 ≤ F.q) (f : ι → ℝ)
    (hf : ∀ i j, F.count i j ≠ 0 → f i = -f j) : f = 0 := by
  have hstep : ∀ i, step F f i = -((F.q : ℝ) + 1) * f i := by
    intro i
    have : ∀ j, (F.count i j : ℝ) * f j = -((F.count i j : ℝ) * f i) := fun j => by
      by_cases h : F.count i j = 0
      · simp [h]
      · rw [hf i j h]; ring
    rw [step, Finset.sum_congr rfl fun j _ => this j, Finset.sum_neg_distrib, ← Finset.sum_mul]
    rw [show (∑ j, (F.count i j : ℝ)) = ((F.q : ℝ) + 1) by exact_mod_cast F.ward i]
    ring
  have hsum : ∑ i, F.mass i * f i = 0 := by
    have h := weighted_sum_step F f
    simp only [hstep] at h
    have e : ∑ i, F.mass i * (-((F.q : ℝ) + 1) * f i) = -((F.q : ℝ) + 1) * ∑ i, F.mass i * f i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [e] at h
    have hq1 : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
    nlinarith
  exact eq_zero_of_eigen F hR hq f hsum (-((F.q : ℝ) + 1)) (by ring) hstep

end Family

/-! ## At every prime level -/

open ModularCurve

/-- **The supersingular `ℓ`-isogeny network mod `p` is connected**, for every prime `p` and prime `ℓ ≠ p`: a function on the
supersingular curves that is equal at the two ends of every step is constant. -/
theorem ss_connected (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (f : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ)
    (hf : ∀ x y, ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hα hβ y x ≠ 0 → f x = f y) :
    ∀ x y, f x = f y := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hα hβ
  refine connected_of_ramanujan F hR (by rw [hq]; exact ℓ.2.two_le) f fun i j h => hf i j ?_
  intro h0
  apply h
  have := hc i j
  rw [h0] at this
  exact_mod_cast this

/-- **The supersingular `ℓ`-isogeny network mod `p` is not bipartite**: a function changing sign along every step is zero. -/
theorem ss_nonBipartite (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (f : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ)
    (hf : ∀ x y, ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hα hβ y x ≠ 0 → f x = -f y) : f = 0 := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hα hβ
  refine nonBipartite_of_ramanujan F hR (by rw [hq]; exact ℓ.2.two_le) f fun i j h => hf i j ?_
  intro h0
  apply h
  have := hc i j
  rw [h0] at this
  exact_mod_cast this

/-- **The edge modes split at every level.** For every prime `p`, prime `ℓ ≠ p` and every edge model of the supersingular
`ℓ`-isogeny network mod `p` (oriented edges with a flip, every step of the network carried by an edge), and a
set `H` of representatives of the moved edges: `dim old + 1 = 2V`, `dim old + dim new = P`, and the flip is `+1` on `P − |H| − V`
new modes and `−1` on `|H| − V + 1`. -/
theorem split_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] [Nonempty ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hα : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβ : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    {Pt : Type} [Fintype Pt] [DecidableEq Pt] (D : EdgeData Pt ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)))
    (hedge : ∀ x y, ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hα hβ y x ≠ 0 → ∃ e, D.s e = x ∧ D.t e = y)
    (H : Finset Pt) (hH1 : ∀ e ∈ H, D.ι e ∉ H) (hH2 : ∀ e, D.ι e ≠ e → e ∈ H ∨ D.ι e ∈ H) :
    Module.finrank ℝ D.old + 1 = 2 * Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ∧
      Module.finrank ℝ D.old + Module.finrank ℝ D.new = Fintype.card Pt ∧
      Module.finrank ℝ ↥(D.new ⊓ D.W 1) + H.card + Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) =
        Fintype.card Pt ∧
      Module.finrank ℝ ↥(D.new ⊓ D.W (-1)) + Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) =
        H.card + 1 := by
  have hc : D.Connected := fun f hf =>
    ss_connected p hp A hA ℓ hℓp hα hβ f fun x y hxy => by
      obtain ⟨e, hs, ht⟩ := hedge x y hxy
      rw [← hs, ← ht]; exact hf e
  have hb : D.NonBipartite := fun f hf =>
    ss_nonBipartite p hp A hA ℓ hℓp hα hβ f fun x y hxy => by
      obtain ⟨e, hs, ht⟩ := hedge x y hxy
      rw [← hs, ← ht]; linarith [hf e]
  exact D.flip_split hc hb H hH1 hH2

end RH.EdgeModes
