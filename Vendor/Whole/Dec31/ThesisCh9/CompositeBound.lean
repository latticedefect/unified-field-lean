import Mathlib
import Vendor.Whole.Nov17.YmGapNewer.Ramanujan167a
import Theorems.Thm_YangMills_level167_two_ramanujan
import Theorems.Thm_YangMills_level167_three_ramanujan
import Vendor.Whole.Dec31.ThesisCh4.FrameworkJoins2
import Vendor.Whole.Dec31.ThesisCh9.Graphs
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 9 (September text) §9.5.10b: the cusp bound `|a_n| ≤ d(n)√n` for the composite steps at 167

Work list `dag/plans/2026-12-31_thesis_ch9_lean_todo.md`, item 203. The chapter: the Eisenstein value of `T_n` is `σ₁(n)`, the cusp
values are multiplicative and each prime factor is bounded by Deligne, so `|a_n(f)| ≤ d(n)√n`, and the gap widens at the composite
steps (`T₂₈`, `T₆₀`). Here that is a theorem about the tree's matrices at level 167, with no spectral theorem used.

**The join.** The tree's four certificates (`YangMills.level167_two_ramanujan`, `level167_three_ramanujan`,
`Ramanujan167.level167q5_ramanujan`, `level167q7_ramanujan`) say: for every observable `u` of the fifteen classes with
`Σ mᵢuᵢ = 0`, `Σ mᵢ(T_q u)ᵢ² ≤ 4q Σ mᵢuᵢ²`. That is a norm bound on the mean-zero space (`bound_family`). Each `T_q` keeps that
space (Ward and Eichler's balance, `keeps_family`) and is self-adjoint for the masses (`selfAdjoint_family`). Then:
* **Products** multiply the bounds (`bound_comp`): a bound `a` on `f` and `b` on `g`, with `g` keeping the space, give `ab` on `f ∘ g`.
* **The square step** `T_{q²} = T_q² − q` has bound `9q² = (d(q²)√(q²))²` (`bound_square`): with `a = ‖u‖²`, `b = ‖Tu‖²`, `c = ‖T²u‖²`,
  self-adjointness gives `‖T²u − qu‖² = c − 2qb + q²a ≤ 4qb − 2qb + q²a ≤ 9q²a`.

So on the tree's literal matrices (`T₄ = B4_167`, `T₁₂`, `T₂₈`, `T₆₀`, `T₂₁₀` of `Graphs`), for every mean-zero `u`
(`composite_bounds`):
`‖T₄u‖² ≤ 36‖u‖²`, `‖T₁₂u‖² ≤ 432‖u‖²`, `‖T₂₈u‖² ≤ 1008‖u‖²`, `‖T₆₀u‖² ≤ 8640‖u‖²`, `‖T₂₁₀u‖² ≤ 53760‖u‖²`,
the constants being `d(n)²·n = 9·4, 36·12, 36·28, 144·60, 256·210` (`bounds_are_divisor_counts`). Hence every eigenvalue `λ` of a
real eigenvector with `Σ mᵢvᵢ = 0` has `λ² ≤ d(n)² n` (`eigen_bound`), i.e. `|λ| ≤ d(n)√n`, while the photon's value is
`σ₁(n)`: `σ₁(28) = 56 > 6√28 ≈ 31.7`, `σ₁(60) = 168 > 12√60 ≈ 93.0`, `σ₁(210) = 576 > 16√210 ≈ 231.9` (`photon_above_bound`).

**Why things are.** The photon grows like `σ₁(n) ≥ n`, the cusp values at most like `d(n)√n`: a composite step is a product of prime
steps, and each prime step separately shrinks the mean-zero space by Deligne's factor. Squaring a step is the one place where
the product rule is not enough (`T_{q²} ≠ T_q·T_q`), and there self-adjointness turns the cross term into `‖Tu‖²`.

**Triviality check.** The bounds come from the four sum-of-squares certificates; the matrices are identified with the
certificates' tables entry by entry by the kernel (`tables_agree`).
-/

set_option autoImplicit false

attribute [local instance 2000] Int.decLt Int.decLe Int.decEq

namespace RH.ThesisCh9Sept.CompositeBound

open Matrix

variable {ι : Type*} [Fintype ι] (m : ι → ℝ)

/-- Mean zero for the masses. -/
def MZ (u : ι → ℝ) : Prop := ∑ i, m i * u i = 0

/-- The mass-weighted square norm. -/
def nrm (u : ι → ℝ) : ℝ := ∑ i, m i * u i ^ 2

/-- `‖f u‖² ≤ c ‖u‖²` on the mean-zero observables. -/
def Bd (f : (ι → ℝ) → (ι → ℝ)) (c : ℝ) : Prop := ∀ u, MZ m u → nrm m (f u) ≤ c * nrm m u

/-- `f` keeps the mean-zero observables. -/
def Kp (f : (ι → ℝ) → (ι → ℝ)) : Prop := ∀ u, MZ m u → MZ m (f u)

theorem nrm_nonneg (hm : ∀ i, 0 < m i) (u : ι → ℝ) : 0 ≤ nrm m u :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _)

/-- **Products multiply the bounds.** -/
theorem bound_comp {f g : (ι → ℝ) → (ι → ℝ)} {a b : ℝ} (hf : Bd m f a) (hg : Bd m g b) (hk : Kp m g) (ha : 0 ≤ a) :
    Bd m (f ∘ g) (a * b) := by
  intro u hu
  calc nrm m (f (g u)) ≤ a * nrm m (g u) := hf _ (hk u hu)
    _ ≤ a * (b * nrm m u) := mul_le_mul_of_nonneg_left (hg u hu) ha
    _ = a * b * nrm m u := by ring

theorem keeps_comp {f g : (ι → ℝ) → (ι → ℝ)} (hf : Kp m f) (hg : Kp m g) : Kp m (f ∘ g) := fun u hu => hf _ (hg u hu)

/-! ## One step of a Ramanujan family -/

/-- The step of a half-step family on observables. -/
def op (F : YangMills.HalfStepFamily ι) (u : ι → ℝ) : ι → ℝ := fun i => ∑ j, (F.count i j : ℝ) * u j

/-- **The certificate is a norm bound**: `‖T_q u‖² ≤ 4q ‖u‖²` on mean-zero `u`. -/
theorem bound_family (F : YangMills.HalfStepFamily ι) (hR : F.Ramanujan) : Bd F.mass (op F) (4 * F.q) :=
  fun u hu => hR u hu

/-- **Ward and balance: the step keeps the mean-zero observables.** -/
theorem keeps_family (F : YangMills.HalfStepFamily ι) : Kp F.mass (op F) := by
  intro u hu
  unfold MZ op at *
  calc ∑ i, F.mass i * ∑ j, (F.count i j : ℝ) * u j = ∑ j, u j * ∑ i, F.mass i * (F.count i j : ℝ) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ = ∑ j, u j * (F.mass j * ((F.q : ℝ) + 1)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        calc ∑ i, F.mass i * (F.count i j : ℝ) = ∑ i, F.mass j * (F.count j i : ℝ) :=
              Finset.sum_congr rfl fun i _ => F.balance i j
          _ = F.mass j * ((F.q : ℝ) + 1) := by
              rw [← Finset.mul_sum]; congr 1; exact_mod_cast F.ward j
    _ = ((F.q : ℝ) + 1) * ∑ j, F.mass j * u j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    _ = 0 := by rw [hu, mul_zero]

/-- **Self-adjointness for the masses**: `⟨T w, u⟩ = ⟨w, T u⟩`. -/
theorem selfAdjoint_family (F : YangMills.HalfStepFamily ι) (w u : ι → ℝ) :
    ∑ i, F.mass i * op F w i * u i = ∑ i, F.mass i * w i * op F u i := by
  unfold op
  calc ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * w j) * u i
        = ∑ i, ∑ j, (F.mass i * (F.count i j : ℝ)) * w j * u i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_; ring
    _ = ∑ i, ∑ j, (F.mass j * (F.count j i : ℝ)) * w j * u i := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; rw [F.balance i j]
    _ = ∑ j, ∑ i, (F.mass j * (F.count j i : ℝ)) * w j * u i := Finset.sum_comm
    _ = ∑ j, F.mass j * w j * ∑ i, (F.count j i : ℝ) * u i := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- `‖x − p u‖² = ‖x‖² − 2p ⟨x, u⟩ + p² ‖u‖²`. -/
theorem nrm_sub_smul (x u : ι → ℝ) (p : ℝ) :
    nrm m (x - p • u) = nrm m x - 2 * p * ∑ i, m i * x i * u i + p ^ 2 * nrm m u := by
  unfold nrm
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; ring

/-- **The square step** `T_{q²} = T_q² − q` has bound `9q²`. -/
theorem bound_square (F : YangMills.HalfStepFamily ι) (hR : F.Ramanujan) :
    Bd F.mass (fun u => op F (op F u) - (F.q : ℝ) • u) (9 * (F.q : ℝ) ^ 2) := by
  intro u hu
  have hk := keeps_family F u hu
  have hb := bound_family F hR u hu
  have hc := bound_family F hR _ hk
  have hsa := selfAdjoint_family F (op F u) u
  have hself : ∑ i, F.mass i * op F (op F u) i * u i = nrm F.mass (op F u) := by
    rw [hsa]; unfold nrm; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [nrm_sub_smul, hself]
  have hq : (0 : ℝ) ≤ F.q := by positivity
  have hb0 : 0 ≤ nrm F.mass (op F u) := nrm_nonneg _ F.mass_pos _
  nlinarith

theorem keeps_square (F : YangMills.HalfStepFamily ι) : Kp F.mass (fun u => op F (op F u) - (F.q : ℝ) • u) := by
  intro u hu
  have h1 := keeps_family F _ (keeps_family F u hu)
  unfold MZ at *
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  rw [h1]
  have : ∑ i, F.mass i * ((F.q : ℝ) * u i) = (F.q : ℝ) * ∑ i, F.mass i * u i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
  rw [this, hu]; ring

/-! ## The tree's matrices at 167 -/

/-- An integer matrix acting on real observables. -/
def act (A : Matrix (Fin 15) (Fin 15) ℤ) (u : Fin 15 → ℝ) : Fin 15 → ℝ := (A.map (Int.castRingHom ℝ)) *ᵥ u

theorem act_mul (A B : Matrix (Fin 15) (Fin 15) ℤ) (u : Fin 15 → ℝ) : act (A * B) u = act A (act B u) := by
  unfold act; rw [Matrix.map_mul, Matrix.mulVec_mulVec]

theorem act_of_table (F : YangMills.HalfStepFamily (Fin 15)) (A : Matrix (Fin 15) (Fin 15) ℤ)
    (h : Matrix.of (fun i j => ((F.count i j : ℕ) : ℤ)) = A) (u : Fin 15 → ℝ) : act A u = op F u := by
  subst h
  funext i
  simp [act, op, Matrix.mulVec, dotProduct]

/-- **The certificates' tables are the matrices used in `Graphs`.** -/
theorem tables_agree :
    Matrix.of (fun i j => ((YangMills.level167_two.count i j : ℕ) : ℤ)) = RH.Thesis.Framework.Brandt.B167 ∧
      Matrix.of (fun i j => ((YangMills.level167_three.count i j : ℕ) : ℤ)) = RH.Thesis.Framework.Brandt.B3_167 ∧
      Matrix.of (fun i j => ((YangMills.Ramanujan167.level167q5.count i j : ℕ) : ℤ)) = RH.Thesis.Framework.Brandt.B5_167 ∧
      Matrix.of (fun i j => ((YangMills.Ramanujan167.level167q7.count i j : ℕ) : ℤ)) = RH.Thesis.Framework.Brandt.B7_167 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The masses at 167, the same for the four families. -/
noncomputable def m167 : Fin 15 → ℝ := YangMills.level167_two.mass

theorem mass_same : YangMills.level167_three.mass = m167 ∧ YangMills.Ramanujan167.level167q5.mass = m167 ∧
    YangMills.Ramanujan167.level167q7.mass = m167 := ⟨rfl, rfl, rfl⟩

theorem q_values : YangMills.level167_two.q = 2 ∧ YangMills.level167_three.q = 3 ∧
    YangMills.Ramanujan167.level167q5.q = 5 ∧ YangMills.Ramanujan167.level167q7.q = 7 := ⟨rfl, rfl, rfl, rfl⟩

theorem b4_eq : RH.Thesis.Framework.Brandt.B4_167 =
    RH.Thesis.Framework.Brandt.B167 * RH.Thesis.Framework.Brandt.B167 - (2 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) := by
  rw [← pow_two, RH.Thesis.Framework.Brandt.t2_sq_eq_t4_plus_two]; abel

theorem act_sub_smul (A : Matrix (Fin 15) (Fin 15) ℤ) (c : ℤ) (u : Fin 15 → ℝ) :
    act (A - c • (1 : Matrix (Fin 15) (Fin 15) ℤ)) u = act A u - (c : ℝ) • u := by
  unfold act
  have h1 := (Int.castRingHom ℝ).mapMatrix.map_sub A (c • (1 : Matrix (Fin 15) (Fin 15) ℤ))
  simp only [RingHom.mapMatrix_apply] at h1
  rw [h1, Matrix.smul_one_eq_diagonal, Matrix.diagonal_map (map_zero _), Matrix.sub_mulVec]
  funext i; simp [Matrix.mulVec_diagonal]

/-- The four prime steps as operators. -/
theorem prime_acts :
    (act RH.Thesis.Framework.Brandt.B167 = op YangMills.level167_two) ∧
      (act RH.Thesis.Framework.Brandt.B3_167 = op YangMills.level167_three) ∧
      (act RH.Thesis.Framework.Brandt.B5_167 = op YangMills.Ramanujan167.level167q5) ∧
      (act RH.Thesis.Framework.Brandt.B7_167 = op YangMills.Ramanujan167.level167q7) := by
  obtain ⟨h2, h3, h5, h7⟩ := tables_agree
  exact ⟨funext (act_of_table _ _ h2), funext (act_of_table _ _ h3), funext (act_of_table _ _ h5),
    funext (act_of_table _ _ h7)⟩

theorem bd2 : Bd m167 (act RH.Thesis.Framework.Brandt.B167) 8 := by
  rw [prime_acts.1]; have := bound_family _ YangMills.level167_two_ramanujan; rw [q_values.1] at this
  norm_num at this; exact this

theorem bd3 : Bd m167 (act RH.Thesis.Framework.Brandt.B3_167) 12 := by
  rw [prime_acts.2.1]; have := bound_family _ YangMills.level167_three_ramanujan
  rw [q_values.2.1, mass_same.1] at this; norm_num at this; exact this

theorem bd5 : Bd m167 (act RH.Thesis.Framework.Brandt.B5_167) 20 := by
  rw [prime_acts.2.2.1]; have := bound_family _ YangMills.Ramanujan167.level167q5_ramanujan
  rw [q_values.2.2.1, mass_same.2.1] at this; norm_num at this; exact this

theorem bd7 : Bd m167 (act RH.Thesis.Framework.Brandt.B7_167) 28 := by
  rw [prime_acts.2.2.2]; have := bound_family _ YangMills.Ramanujan167.level167q7_ramanujan
  rw [q_values.2.2.2, mass_same.2.2] at this; norm_num at this; exact this

theorem kp2 : Kp m167 (act RH.Thesis.Framework.Brandt.B167) := by rw [prime_acts.1]; exact keeps_family _
theorem kp3 : Kp m167 (act RH.Thesis.Framework.Brandt.B3_167) := by
  rw [prime_acts.2.1, ← mass_same.1]; exact keeps_family _
theorem kp5 : Kp m167 (act RH.Thesis.Framework.Brandt.B5_167) := by
  rw [prime_acts.2.2.1, ← mass_same.2.1]; exact keeps_family _
theorem kp7 : Kp m167 (act RH.Thesis.Framework.Brandt.B7_167) := by
  rw [prime_acts.2.2.2, ← mass_same.2.2]; exact keeps_family _

theorem act4 : act RH.Thesis.Framework.Brandt.B4_167 =
    fun u => op YangMills.level167_two (op YangMills.level167_two u) - ((YangMills.level167_two.q : ℕ) : ℝ) • u := by
  funext u
  rw [b4_eq, act_sub_smul, act_mul, prime_acts.1, q_values.1]; norm_num

theorem bd4 : Bd m167 (act RH.Thesis.Framework.Brandt.B4_167) 36 := by
  rw [act4]; have := bound_square _ YangMills.level167_two_ramanujan; rw [q_values.1] at this
  norm_num at this; exact this

theorem kp4 : Kp m167 (act RH.Thesis.Framework.Brandt.B4_167) := by rw [act4]; exact keeps_square _

/-- **The composite bounds** on the tree's `T₄, T₁₂, T₂₈, T₆₀, T₂₁₀` at 167. -/
theorem composite_bounds :
    Bd m167 (act RH.Thesis.Framework.Brandt.B4_167) 36 ∧ Bd m167 (act RH.ThesisCh9Sept.Graphs.T12) 432 ∧
      Bd m167 (act RH.ThesisCh9Sept.Graphs.T28) 1008 ∧ Bd m167 (act RH.ThesisCh9Sept.Graphs.T60) 8640 ∧
      Bd m167 (act RH.ThesisCh9Sept.Graphs.T210) 53760 := by
  have h12 : Bd m167 (act RH.ThesisCh9Sept.Graphs.T12) 432 := by
    have e : act RH.ThesisCh9Sept.Graphs.T12 = act RH.Thesis.Framework.Brandt.B4_167 ∘ act RH.Thesis.Framework.Brandt.B3_167 := by
      funext u; rw [RH.ThesisCh9Sept.Graphs.t12_eq, act_mul]; rfl
    rw [e, show (432 : ℝ) = 36 * 12 by norm_num]; exact bound_comp _ bd4 bd3 kp3 (by norm_num)
  have k12 : Kp m167 (act RH.ThesisCh9Sept.Graphs.T12) := by
    have e : act RH.ThesisCh9Sept.Graphs.T12 = act RH.Thesis.Framework.Brandt.B4_167 ∘ act RH.Thesis.Framework.Brandt.B3_167 := by
      funext u; rw [RH.ThesisCh9Sept.Graphs.t12_eq, act_mul]; rfl
    rw [e]; exact keeps_comp _ kp4 kp3
  refine ⟨bd4, h12, ?_, ?_, ?_⟩
  · have e : act RH.ThesisCh9Sept.Graphs.T28 = act RH.Thesis.Framework.Brandt.B4_167 ∘ act RH.Thesis.Framework.Brandt.B7_167 := by
      funext u; rw [RH.ThesisCh9Sept.Graphs.t28_eq, act_mul]; rfl
    rw [e, show (1008 : ℝ) = 36 * 28 by norm_num]; exact bound_comp _ bd4 bd7 kp7 (by norm_num)
  · have e : act RH.ThesisCh9Sept.Graphs.T60 = act RH.ThesisCh9Sept.Graphs.T12 ∘ act RH.Thesis.Framework.Brandt.B5_167 := by
      funext u; rw [RH.ThesisCh9Sept.Graphs.t60_eq, act_mul]; rfl
    rw [e, show (8640 : ℝ) = 432 * 20 by norm_num]; exact bound_comp _ h12 bd5 kp5 (by norm_num)
  · have e : act RH.ThesisCh9Sept.Graphs.T210 = act RH.Thesis.Framework.Brandt.B167 ∘
        (act RH.Thesis.Framework.Brandt.B7_167 ∘ (act RH.Thesis.Framework.Brandt.B3_167 ∘ act RH.Thesis.Framework.Brandt.B5_167)) := by
      funext u; rw [RH.ThesisCh9Sept.Graphs.t210_four_forces, act_mul, act_mul, act_mul]; rfl
    rw [e, show (53760 : ℝ) = 8 * (28 * (12 * 20)) by norm_num]
    exact bound_comp _ bd2 (bound_comp _ bd7 (bound_comp _ bd3 bd5 kp5 (by norm_num)) (keeps_comp _ kp3 kp5) (by norm_num))
      (keeps_comp _ kp7 (keeps_comp _ kp3 kp5)) (by norm_num)

/-- The constants are `d(n)²·n`. -/
theorem bounds_are_divisor_counts :
    ((Nat.divisors 4).card ^ 2 * 4 = 36 ∧ (Nat.divisors 12).card ^ 2 * 12 = 432 ∧ (Nat.divisors 28).card ^ 2 * 28 = 1008) ∧
      (Nat.divisors 60).card ^ 2 * 60 = 8640 ∧ (Nat.divisors 210).card ^ 2 * 210 = 53760 := by decide

/-- **Eigenvalues off the photon**: a real eigenvector of mean zero has `λ² ≤ C`. -/
theorem eigen_bound {f : (Fin 15 → ℝ) → (Fin 15 → ℝ)} {C : ℝ} (hf : Bd m167 f C) {v : Fin 15 → ℝ} {l : ℝ} (hv : v ≠ 0)
    (h0 : MZ m167 v) (hev : f v = l • v) : l ^ 2 ≤ C := by
  have hpos : ∀ i, 0 < m167 i := YangMills.level167_two.mass_pos
  have hb := hf v h0
  rw [hev] at hb
  have hs : nrm m167 (l • v) = l ^ 2 * nrm m167 v := by
    unfold nrm; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; simp [smul_eq_mul]; ring
  have hn : 0 < nrm m167 v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have hi' : v i ≠ 0 := by simpa using hi
    exact lt_of_lt_of_le (mul_pos (hpos i) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi')))) (Finset.single_le_sum (f := fun i => m167 i * v i ^ 2)
      (fun j _ => mul_nonneg (hpos j).le (sq_nonneg _)) (Finset.mem_univ i))
  rw [hs] at hb
  nlinarith

/-- **The photon is above the bound**: `σ₁(n)² > d(n)² n` at `n = 28, 60, 210` (and at `4, 12`: `7² > 36`, `28² > 432`). -/
theorem photon_above_bound :
    (7 : ℝ) ^ 2 > 36 ∧ (28 : ℝ) ^ 2 > 432 ∧ (56 : ℝ) ^ 2 > 1008 ∧ (168 : ℝ) ^ 2 > 8640 ∧ (576 : ℝ) ^ 2 > 53760 := by
  norm_num

end RH.ThesisCh9Sept.CompositeBound
