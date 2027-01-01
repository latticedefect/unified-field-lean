import Vendor.Whole.Jan01.CuspDressing.Why
import Vendor.Whole.Jan01.CuspDressing.Event
import Vendor.Whole.Jan01.Pauli.Stable
import Vendor.Whole.Dec31.ThesisCh6.Sectors

/-!
# Why matter's amplitude is a determinant: matter excludes, and a full sea has one state

Tom, 2027-01-01: "chase why matter's hop amplitude is the determinant and link and write this".

**In plain words.** Two electrons are never in one state (`RH.Pauli.no_two_in_state`), and so an electron has a lowest energy only as a filled sea, every level of one sign of energy
taken once (`RH.Pauli.electron_is_anti`). When every state is taken there is only one wave of all the electrons together (`one_full_state`). So whatever happens to the single waves, the
sea can only be multiplied by a number, and the number is the determinant (**`sea_step`**). It is not chosen: exclusion leaves nothing else.

* **`full_state`**, **`one_full_state`**: a wave of `n` excluding quanta on `n` states is fixed by its value at one place.
* **`sea_step`**: each quantum takes the step `M`; the full sea is multiplied by `det M`.
* **`sea_is_cofactor`**: that is the weight of `Event.lean`: one open hop `z` beside the closed part `K` is `z · det K`, which is the hop times what the step `K` does to the sea of `K`.
* **`either_hand`**: the one Wilson operator at rest gives each hand, in its own direction of time, the same step `1 − tB + 2t²`. A sea fills one hand; which one makes no difference.
* `Matter L`: the states of the sea of one hand: each wave of the network but light (`L`, the eigenvalue 3), with two spins (`forward_two`, `RH.Pauli.at_rest_two`): `matter_card`, 28.
* **`sea_det`**: the determinant of the step on them is `det'(1 − zB + 2z²)²`. The square is the two spins, and light is not there because it is not matter's.
* **`rule_is_sea`**: the hop of `E₈` times the step of the full sea is the rule for `δ`.

**What it teaches.** Four parts of the rule were put in one by one: a determinant, its square, light left out, one hand. They are one thing: the filled sea of the one Wilson operator.

**Numbers, not theorems** (2027-01-01; errors of CODATA 2022). The sea: `137.0359991494`, `−1.3`. Quanta that share a state and do not exclude (`1/det`): `137.03606641`, `+3201`. Light in the sea:
`137.03589678`, `−4876`. One spin: `137.03601586`, `+795`. Both hands at once: `137.03598224`, `−807`. So each part of the sea is needed. These are not new evidence for the value: the rule was found
first, by a search with the size of `δ` known.

**Corrected.** The square was read before as Born's, the amplitude being `√z · det'`. Two spins and Born's square cannot both count: together they give `det'⁴`, `137.03596593`, `−1583`. Here the
square is the two spins, and `δ` is a weight, as in `gas_of_events`. Born's reading gives the same number with one spin for each wave, and then needs a reason for the one.

**Put in, and not derived.** That the hop is one of `E₈`'s 240 while the sea is that of the operator on `D₄`'s 24 ways, which does not go over to `E₈` (`OnE8.lean`). That a hop comes with one step of the whole sea, at rest, and that the step weighs `z = 1/240` as the hop does (`Price.lean`: one price
for every step of one walk, and it is the chance of one way in `E₈`). That the factor `−1/t` that the operator has before
the step of each wave is the wave's own running and does not count: with it the sea would have `240²⁸` before it. And that `δ` is made of such events (`Event.lean`).
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.CuspDressing

open Matrix Equiv RH.Pauli RH.ThesisDirac RH.GapSurvival
open RH.QuarkPair (eg)
open RH.Thesis.Framework.Brandt (B167)
open YangMills (Walk)

/-! ## 1. Exclusion leaves the determinant and nothing else -/

section sea
variable {n : ℕ} {X : Type*} [Fintype X] [DecidableEq X]

/-- Where the quanta are, against the list `e` of all states. -/
def seat (e : Fin n ≃ X) (x : Fin n → X) : Matrix (Fin n) (Fin n) ℂ := of fun i j => (1 : Matrix X X ℂ) (x i) (e j)

/-- **With all states taken the wave is fixed by one value.** -/
theorem full_state {Ψ : (Fin n → X) → ℂ} (h : Anti Ψ) (e : Fin n ≃ X) (x : Fin n → X) : Ψ x = (seat e x).det * Ψ e := by
  by_cases hx : Function.Injective x
  · have hb : Function.Bijective x := (Fintype.bijective_iff_injective_and_card x).2 ⟨hx, Fintype.card_congr e⟩
    let σ : Perm (Fin n) := (Equiv.ofBijective x hb).trans e.symm
    have ex : x = e ∘ σ := by funext i; simp [σ]
    have es : seat e x = (1 : Matrix (Fin n) (Fin n) ℂ).submatrix σ id := by
      ext i j
      simp [seat, ex, Matrix.one_apply]
    rw [es, det_permute, det_one, mul_one, ← h σ e, ← ex]
  · obtain ⟨i, j, hij, hne⟩ : ∃ i j, x i = x j ∧ i ≠ j := by
      simpa [Function.Injective] using hx
    rw [no_two_alike h hne hij, det_zero_of_row_eq hne (by funext k; simp [seat, hij]), zero_mul]

/-- **The full sea has one state**: any two waves of it are the same but for a number. -/
theorem one_full_state {Ψ Φ : (Fin n → X) → ℂ} (h : Anti Ψ) (h' : Anti Φ) (e : Fin n ≃ X) (x : Fin n → X) : Φ e * Ψ x = Ψ e * Φ x := by
  rw [full_state h e x, full_state h' e x]; ring

/-- Each of the quanta takes the step `M`. -/
def stepAll (M : Matrix X X ℂ) (Ψ : (Fin n → X) → ℂ) (x : Fin n → X) : ℂ := ∑ y : Fin n → X, (∏ i, M (x i) (y i)) * Ψ y

theorem det_expand (M : Matrix X X ℂ) (e : Fin n ≃ X) (x : Fin n → X) :
    (of fun i j => M (x i) (e j) : Matrix (Fin n) (Fin n) ℂ).det = ∑ y : Fin n → X, (∏ i, M (x i) (y i)) * (seat e y).det := by
  have r : (of fun i j => M (x i) (e j) : Matrix (Fin n) (Fin n) ℂ) = fun i => ∑ k : X, M (x i) k • fun j => (1 : Matrix X X ℂ) k (e j) := by
    funext i j
    simp [Matrix.one_apply]
  have s := (detRowAlternating : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ).toMultilinearMap.map_sum fun (i : Fin n) (k : X) => M (x i) k • fun j => (1 : Matrix X X ℂ) k (e j)
  rw [r]
  refine s.trans (Finset.sum_congr rfl fun y _ => ?_)
  exact (detRowAlternating : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ).toMultilinearMap.map_smul_univ (fun i => M (x i) (y i)) fun i j => (1 : Matrix X X ℂ) (y i) (e j)

/-- **A step of every quantum of a full sea multiplies the sea by the determinant.** -/
theorem sea_step {Ψ : (Fin n → X) → ℂ} (h : Anti Ψ) (e : Fin n ≃ X) (M : Matrix X X ℂ) (x : Fin n → X) : stepAll M Ψ x = M.det * Ψ x := by
  have p : (of fun i j => M (x i) (e j) : Matrix (Fin n) (Fin n) ℂ) = seat e x * M.submatrix e e := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [seat, of_apply, submatrix_apply]
    rw [Equiv.sum_comp e fun k => (1 : Matrix X X ℂ) (x i) k * M k (e j)]
    simp [Matrix.one_apply]
  calc stepAll M Ψ x = ∑ y : Fin n → X, (∏ i, M (x i) (y i)) * (seat e y).det * Ψ e :=
        Finset.sum_congr rfl fun y _ => by rw [full_state h e y, mul_assoc]
    _ = M.det * Ψ x := by
        rw [← Finset.sum_mul, ← det_expand, p, det_mul, det_submatrix_equiv_self, full_state h e x]; ring

/-- **The weight of one open hop beside a closed part is the hop times the step of the part's sea.** -/
theorem sea_is_cofactor {Ψ : (Fin n → X) → ℂ} (h : Anti Ψ) (e : Fin n ≃ X) (z : ℂ) (K : Matrix X X ℂ) (x : Fin n → X) :
    (Matrix.fromBlocks (hopBlock z) 0 0 K).adjugate (Sum.inl 0) (Sum.inl 1) * Ψ x = z * stepAll K Ψ x := by
  rw [one_hop_and_the_loops, sea_step h e]; ring

end sea

/-! ## 2. One hand, either one -/

section hand
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The other hand, in the other direction of time, takes the same step** (`forward_step` is the first). -/
theorem either_hand (w : Walk ι) {t : ℂ} (ht : t ≠ 0) {u : Matrix (Fin 4) ι ℂ} (hu : eg 0 * u = u) (x : Fin 4 → ℤ) :
    oneWilson w (fun y => wave (rest t⁻¹) y • u) x =
      wave (rest t⁻¹) x • (-t⁻¹ • (u * (1 - t • stepC w + (2 * t ^ 2) • (1 : Matrix ι ι ℂ))ᵀ)) := by
  rw [oneWilson_wave w (rest_ne (inv_ne_zero ht)), symbol_rest, own_step, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hu]
  congr 1
  simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    smul_add, smul_sub, smul_smul]
  have h1 : -t⁻¹ * t = -1 := by field_simp
  have h2 : -t⁻¹ * (2 * t ^ 2) = -(2 * t) := by field_simp
  rw [h1, h2, half, skew, inv_inv]
  module

end hand

/-! ## 3. The sea of matter at 167 -/

/-- Light is one of the fifteen waves. -/
theorem light_is_there : ∃ L, spec167 L = 3 := by
  have h : (3 : ℝ) ∈ RH.ThesisCh4.BR.charpoly.roots := by rw [RH.ThesisCh4.charpoly_roots]; simp
  rw [RH.ThesisCh6.Sectors.roots_eq_spec] at h
  obtain ⟨L, -, hL⟩ := Multiset.mem_map.1 h
  exact ⟨L, hL⟩

/-- **The states of matter's sea**: each wave of the network but light, with two spins. -/
abbrev Matter (L : Fin 15) := {i : Fin 15 // i ≠ L} × Fin 2

/-- There are 28. -/
theorem matter_card (L : Fin 15) : Fintype.card (Matter L) = 28 := by
  rw [Fintype.card_prod, Fintype.card_subtype_compl]; simp

/-- What one step of time does to the wave `i`: it is multiplied by `1 − zλ + 2z²`. -/
theorem wave_step (z : ℝ) (i : Fin 15) :
    (1 - z • BR + (2 * z ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℝ)) *ᵥ (P167 *ᵥ Pi.single i 1) =
      (1 - z * spec167 i + 2 * z ^ 2) • (P167 *ᵥ Pi.single i 1) := by
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, (spec167_eigen i).2, smul_smul]
  module

/-- The step on matter's states, wave by wave; the spin is kept. -/
def matterStep (L : Fin 15) (z : ℝ) : Matrix (Matter L) (Matter L) ℂ := diagonal fun p => ((1 - z * spec167 p.1 + 2 * z ^ 2 : ℝ) : ℂ)

theorem all_waves (z : ℚ) : ((ihara z : ℚ) : ℝ) = ∏ i, (1 - z * spec167 i + 2 * z ^ 2) := by
  have m : ((ihara z : ℚ) : ℝ) = ((1 + 2 * (z : ℝ) ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℝ) - (z : ℝ) • BR).det := by
    have a : ((1 + 2 * z ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℚ) - z • BQ).map (Rat.castHom ℝ) =
        (1 + 2 * (z : ℝ) ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℝ) - (z : ℝ) • BR := by
      ext i j
      simp [BQ, Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
    rw [← a, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have PQ : P167 * Q167 = 1 := mul_eq_one_comm.1 Q_mul_P
  have d : (1 + 2 * (z : ℝ) ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℝ) - (z : ℝ) • BR =
      P167 * diagonal (fun i => 1 - (z : ℝ) * spec167 i + 2 * (z : ℝ) ^ 2) * Q167 := by
    have e : diagonal (fun i => 1 - (z : ℝ) * spec167 i + 2 * (z : ℝ) ^ 2) = (1 + 2 * (z : ℝ) ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℝ) - (z : ℝ) • diagonal spec167 := by
      ext i j
      by_cases h : i = j
      · subst h; simp; ring
      · simp [h]
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, PQ, Matrix.mul_smul, Matrix.smul_mul, ← B167_diag]
  have q : Q167.det * P167.det = 1 := by rw [← det_mul, Q_mul_P, det_one]
  rw [m, d, det_mul, det_mul, det_diagonal]
  linear_combination (∏ i, (1 - (z : ℝ) * spec167 i + 2 * (z : ℝ) ^ 2)) * q

/-- **The determinant of matter's step is `det'²`**: two spins, and no light. -/
theorem sea_det {L : Fin 15} (hL : spec167 L = 3) {z : ℚ} (hz : 1 - 3 * z + 2 * z ^ 2 ≠ 0) :
    (matterStep L z).det = (((cuspDet z) ^ 2 : ℚ) : ℂ) := by
  have h : ((cuspDet z : ℚ) : ℝ) = ∏ i : {i : Fin 15 // i ≠ L}, (1 - (z : ℝ) * spec167 i + 2 * (z : ℝ) ^ 2) := by
    have hz' : (1 - 3 * (z : ℝ) + 2 * (z : ℝ) ^ 2) ≠ 0 := by exact_mod_cast hz
    have s := Fintype.prod_eq_mul_prod_subtype_ne (fun i => 1 - (z : ℝ) * spec167 i + 2 * (z : ℝ) ^ 2) L
    rw [cuspDet]
    push_cast
    rw [all_waves, s, hL, div_eq_iff hz']
    ring
  rw [matterStep, det_diagonal, Fintype.prod_prod_type]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_pow]
  rw [← Complex.ofReal_prod, ← h]
  push_cast; rfl

/-- **The rule for `δ` is the hop of `E₈` times the step of matter's full sea.** For every wave `Ψ` of excluding quanta that take all the states of matter, of one hand:
the hop `1/240` beside one step of them all multiplies `Ψ` by `δ`. -/
theorem rule_is_sea {L : Fin 15} (hL : spec167 L = 3) {Ψ : (Fin 28 → Matter L) → ℂ} (h : Anti Ψ) (x : Fin 28 → Matter L) :
    (hop : ℂ) * stepAll (matterStep L (hop : ℚ)) Ψ x = ((deltaRule : ℚ) : ℂ) * Ψ x := by
  have e : Fin 28 ≃ Matter L := (Fintype.equivFinOfCardEq (matter_card L)).symm
  rw [sea_step h e, sea_det hL (by rw [hop_e8]; norm_num), hop_e8, deltaRule]
  push_cast; ring

/-- There is such a sea, and it is not zero. -/
theorem sea_exists (L : Fin 15) : ∃ Ψ : (Fin 28 → Matter L) → ℂ, Anti Ψ ∧ Ψ ≠ 0 := by
  have e : Fin 28 ≃ Matter L := (Fintype.equivFinOfCardEq (matter_card L)).symm
  refine ⟨slater fun i y => (1 : Matrix (Matter L) (Matter L) ℂ) (e i) y, slater_anti _, fun h => ?_⟩
  have h1 := congrFun h e
  have h2 : (of fun i j => (1 : Matrix (Matter L) (Matter L) ℂ) (e i) (e j) : Matrix (Fin 28) (Fin 28) ℂ) = 1 := by
    ext i j; simp [Matrix.one_apply]
  rw [slater, h2, det_one] at h1
  exact one_ne_zero h1

end RH.CuspDressing

end

#print axioms RH.CuspDressing.full_state
#print axioms RH.CuspDressing.one_full_state
#print axioms RH.CuspDressing.sea_step
#print axioms RH.CuspDressing.sea_is_cofactor
#print axioms RH.CuspDressing.either_hand
#print axioms RH.CuspDressing.matter_card
#print axioms RH.CuspDressing.wave_step
#print axioms RH.CuspDressing.sea_det
#print axioms RH.CuspDressing.rule_is_sea
#print axioms RH.CuspDressing.sea_exists
