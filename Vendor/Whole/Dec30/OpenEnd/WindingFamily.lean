import Vendor.Whole.Dec30.OpenEnd.Winding
import Definitions.Def_U64_LatticeClasses

/-!
# Every mode of a Ramanujan family has its walls at `σ = 0`, `½` or `1`

Tom, 2026-12-30: "Every level", "Wire the winding to ramanujan_every_level: walls only at 0, ½, 1 at every prime level".

`Winding.lean` proves that the Ihara factor `1 − λu + qu²` of one mode winds `2` round `|u| = q^{−σ}` for `σ < ½` and `0` for
`σ > ½` exactly when `λ² ≤ 4q` (`ihara_winding_sigma`, `ramanujan_iff_no_halfway`). Here that is carried to a whole half-step family
(`YangMills.HalfStepFamily`: Ward's `q + 1` half-steps from each lattice, Eichler's balance for the masses), whose Ramanujan bound
`F.Ramanujan` is a quadratic-form inequality on the functions orthogonal to the constants.

* `hop`: the family's step on a function, `(A u)ᵢ = Σⱼ count i j · uⱼ`. **`mass_hop`**: `Σ mᵢ (A u)ᵢ = (q + 1) Σ mᵢ uᵢ`, from Ward and
  the balance.
* `perp_of_eigen`: so an eigenvector whose eigenvalue is not `q + 1` is orthogonal to the constants, and **`eigen_sq_le`**: under
  `F.Ramanujan` its eigenvalue has `λ² ≤ 4q`.
* `vacuum_walls`: the vacuum's factor `1 − (q + 1)u + qu² = (1 − u)(1 − qu)` winds `2, 1, 0` with walls at `σ = 0` and `σ = 1`, at
  every `q > 1` (`photon_walls` was `q = 2`).
* **`mode_walls`**: every eigenvalue of a Ramanujan family is the vacuum's, with walls at `0` and `1`, or winds `2` below `σ = ½` and
  `0` above: the walls are at `0`, `½`, `1` and nowhere else. **`no_halfway`**: no mode other than the vacuum winds `1` on any circle
  `|u| = q^{−σ}` off its roots.

**What it teaches.** For a Ramanujan family the strip's anatomy is three integer jumps for every mode at once: the vacuum steps down
at the two edges of the strip, every other mode drops by two at the critical line. The quadratic-form bound becomes a topological
statement about each mode.

**Triviality check.** `mass_hop` is the self-adjointness of the step for the masses, written out; `eigen_sq_le` reads the
quadratic form on an eigenvector; the walls are `Winding.lean`'s. Not here: the determinant of the whole family as a product over
modes (`mode_walls` is stated mode by mode), and any statement about `ζ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OpenEnd.WindingFamily

open YangMills Finset RH.OpenEnd.Winding

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- The family's step on a function: `(A u)ᵢ = Σⱼ count i j · uⱼ`. -/
def hop (u : ι → ℝ) (i : ι) : ℝ := ∑ j, (F.count i j : ℝ) * u j

/-- **`Σ mᵢ (A u)ᵢ = (q + 1) Σ mᵢ uᵢ`**, from Eichler's balance and Ward's `q + 1`. -/
theorem mass_hop (u : ι → ℝ) : ∑ i, F.mass i * hop F u i = ((F.q : ℝ) + 1) * ∑ i, F.mass i * u i := by
  unfold hop
  calc ∑ i, F.mass i * ∑ j, (F.count i j : ℝ) * u j = ∑ i, ∑ j, F.mass i * (F.count i j : ℝ) * u j := by
          simp_rw [Finset.mul_sum, mul_assoc]
    _ = ∑ i, ∑ j, F.mass j * (F.count j i : ℝ) * u j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [F.balance i j]
    _ = ∑ j, ∑ i, F.mass j * (F.count j i : ℝ) * u j := Finset.sum_comm
    _ = ∑ j, F.mass j * u j * ∑ i, (F.count j i : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = ((F.q : ℝ) + 1) * ∑ j, F.mass j * u j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have h : (∑ i, (F.count j i : ℝ)) = (F.q : ℝ) + 1 := by exact_mod_cast F.ward j
          rw [h]
          ring

/-- An eigenvector whose eigenvalue is not the vacuum's `q + 1` is orthogonal to the constants. -/
theorem perp_of_eigen {u : ι → ℝ} {lam : ℝ} (he : ∀ i, hop F u i = lam * u i) (hl : lam ≠ (F.q : ℝ) + 1) :
    ∑ i, F.mass i * u i = 0 := by
  have h := mass_hop F u
  have e : lam * ∑ i, F.mass i * u i = ((F.q : ℝ) + 1) * ∑ i, F.mass i * u i := by
    rw [← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [he i]; ring
  have k := sub_eq_zero.2 e
  rw [← sub_mul] at k
  exact (mul_eq_zero.1 k).resolve_left (sub_ne_zero.2 hl)

/-- **Ramanujan's bound for every eigenvalue but the vacuum's**: under `F.Ramanujan`, `λ² ≤ 4q`. -/
theorem eigen_sq_le (hR : F.Ramanujan) {u : ι → ℝ} {lam : ℝ} (hne : u ≠ 0) (he : ∀ i, hop F u i = lam * u i)
    (hl : lam ≠ (F.q : ℝ) + 1) : lam ^ 2 ≤ 4 * (F.q : ℝ) := by
  have h := hR u (perp_of_eigen F he hl)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hN : 0 < ∑ i, F.mass i * u i ^ 2 :=
    Finset.sum_pos' (fun j _ => mul_nonneg (F.mass_pos j).le (sq_nonneg _))
      ⟨i, Finset.mem_univ _, mul_pos (F.mass_pos i) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))⟩
  have e : ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2 = lam ^ 2 * ∑ i, F.mass i * u i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show (∑ j, (F.count i j : ℝ) * u j) = lam * u i from he i]
    ring
  rw [e] at h
  exact le_of_mul_le_mul_right h hN

/-- **The vacuum's walls**: `1 − (q + 1)u + qu² = (1 − u)(1 − qu)` winds round `|u| = q^{−σ}` `2` for `σ < 0`, `1` for
`0 < σ < 1`, `0` for `σ > 1`. -/
theorem vacuum_walls {q σ : ℝ} (hq : 1 < q) (h0 : σ ≠ 0) (h1 : σ ≠ 1) :
    wind (iharaLog q (q + 1)) (q ^ (-σ)) = (if σ < 0 then 1 else 0) + (if σ < 1 then 1 else 0) := by
  have hq0 : q ≠ 0 := by linarith
  have hqp : 0 < q := by linarith
  have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
  have hs : (1 : ℂ) + ((1 / q : ℝ) : ℂ) = (((q + 1) / q : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hp : (1 : ℂ) * ((1 / q : ℝ) : ℂ) = ((1 / q : ℝ) : ℂ) := one_mul _
  have n1 : ‖(1 : ℂ)‖ = q ^ (0 : ℝ) := by simp
  have n2 : ‖((1 / q : ℝ) : ℂ)‖ = q ^ (-1 : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_neg_one, one_div]
  have lt : ∀ y : ℝ, q ^ y < q ^ (-σ) ↔ σ < -y := fun y => by
    rw [Real.rpow_lt_rpow_left_iff hq]
    constructor <;> intro h <;> linarith
  have ne : ∀ y : ℝ, σ ≠ -y → q ^ y ≠ q ^ (-σ) := fun y hy e => by
    rcases lt_or_gt_of_ne hy with h | h
    · have := (lt y).2 h
      rw [e] at this
      exact lt_irrefl _ this
    · have := (Real.rpow_lt_rpow_left_iff hq).2 (show -σ < y by linarith)
      rw [e] at this
      exact lt_irrefl _ this
  rw [wind_two_roots hq0 (Real.rpow_pos_of_pos hqp _) hs hp (by rw [n1]; exact ne 0 (by simpa using h0))
    (by rw [n2]; exact ne (-1) (by simpa using h1)), n1, n2]
  simp only [lt, neg_zero, neg_neg]

/-- **Every mode of a Ramanujan family has its walls at `0`, `½` or `1`**: its eigenvalue is the vacuum's `q + 1`, winding
`2, 1, 0` with walls at `σ = 0, 1`, or it winds `2` below `σ = ½` and `0` above. -/
theorem mode_walls (hR : F.Ramanujan) (hq : 1 < F.q) {u : ι → ℝ} {lam : ℝ} (hne : u ≠ 0)
    (he : ∀ i, hop F u i = lam * u i) :
    (lam = (F.q : ℝ) + 1 ∧ ∀ σ : ℝ, σ ≠ 0 → σ ≠ 1 →
        wind (iharaLog F.q lam) ((F.q : ℝ) ^ (-σ)) = (if σ < 0 then 1 else 0) + (if σ < 1 then 1 else 0)) ∨
      ∀ σ : ℝ, σ ≠ 1 / 2 → wind (iharaLog F.q lam) ((F.q : ℝ) ^ (-σ)) = if σ < 1 / 2 then 2 else 0 := by
  have hq' : (1 : ℝ) < F.q := by exact_mod_cast hq
  by_cases hl : lam = (F.q : ℝ) + 1
  · left
    refine ⟨hl, fun σ h0 h1 => ?_⟩
    rw [hl]
    exact vacuum_walls hq' h0 h1
  · right
    intro σ hσ
    exact ihara_winding_sigma hq' (eigen_sq_le F hR hne he hl) hσ

/-- **No halfway**: no eigenvalue of a Ramanujan family other than the vacuum's winds `1` on a circle `|u| = q^{−σ}` that misses
its roots. -/
theorem no_halfway (hR : F.Ramanujan) (hq : 1 < F.q) {u : ι → ℝ} {lam : ℝ} (hne : u ≠ 0)
    (he : ∀ i, hop F u i = lam * u i) (hl : lam ≠ (F.q : ℝ) + 1) {r : ℝ} (hr : 0 < r)
    (hmiss : ∀ z : ℂ, ‖z‖ = r → ((F.q : ℝ) : ℂ) * z ^ 2 - lam * z + 1 ≠ 0) :
    wind (iharaLog F.q lam) r ≠ 1 :=
  (ramanujan_iff_no_halfway (by exact_mod_cast (show 0 < F.q by omega))).1 (eigen_sq_le F hR hne he hl) r hr hmiss

end RH.OpenEnd.WindingFamily
