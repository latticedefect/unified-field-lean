import Vendor.Whole.Dec30.ThesisDirac.WilsonGap
import Vendor.Nov01.RicciBrandt.Ricci167
import Vendor.Nov01.IharaZeros
import Theorems.Thm_RH_WilsonPencil_kernel_minus
import Theorems.Thm_RH_WilsonPencil_kernel_plus

/-!
# One Wilson operator: the motion, Wilson's term over the lattice, and Wilson's term over the network

Tom, 2026-12-30: "we have wilon everyehre", "are you not seeing how to bring this together its everywhere". Fourteenth file of the folder.

**It is in Tom's notes on chapter 10, in three places.** `review_checks_2026-10-04/D4_TEMPORAL_TRANSFER_AND_IHARA.md`: his kernel on the 24 ways of the D4 lattice with `r = 3`, at rest in space, is `−t⁻¹(1 − λt + 2t²)` for one hand of time and the same in `t⁻¹` for the other, with `λ = 3 + μ` and `μ` the bare mass. `sage/12_wilson_hopping_is_the_lepton_kernel.sage`:
`1 − uB = (1 − 3u) + u(3 − B)`, so that `3 − B` is the network's own Wilson term (in Lean `RH.HorizonFreeEnergy.wilson_split`). `review_checks_2026-11-04/d4_chiral_modes/D4_CHIRAL_MODES_2026-11-04.md`: for `0 < m₀ < 2r` a wall in a fifth direction, built on the kernel with the bare mass `−m₀`, carries one chiral mode. Put the network's `B` where the bare mass
is, and the three are one operator.

**What the tree had**, used by name or beside it: the pencil at 167 and its circle (`RH.Thesis.RicciBrandt167.concrete_ramanujan_eigen_vendored`, `pencil_eigen_167`, `ihara_pencil_kernel_on_circle`), `RH.Thesis.Ihara.cuspidal_on_critical_circle_vendored`, `RH.WilsonPencil`. For whole counts, that the top and the bottom value belong to light and to nothing
(`Vendor/Whole/Dec25/GrassmannLevels/ShtukaConnected.lean`, `eigen_top_eq_zero`, `eigen_bottom_eq_zero`); here it is needed for every walk, because of the flow. `heckeLaplacian` and `laplacian_kills_photon` for `3 − B`.

* **`oneWilson`**: Dirac's motion over the 24 ways, plus Wilson's term over the same ways, less Wilson's term over the network, `own`. `oneWilson_wave`, `symbol`: what it does to a wave.
* **`rest_is_zeta`**: a wave that stands still in space and changes by `t` in a step of time solves it exactly when `det(1 − tB + 2t²)` is zero at `t` or at `t⁻¹`; `B` is three times any reversible walk. `rest_pencil`: for one value of `B` this is `RH.WilsonPencil.kernel_minus` and `kernel_plus`.
* **`zeta_circle`**, `rest_circle`: with Ramanujan's bound the zeros are `1` and `½`, or of the size `1/√2`. **`zeta_167`**, **`rest_167`**: so at 167.
* **`other_zeros`**: where the motion stands still, the momentum is zero, or Wilson's term is at least `6 = 2r`. `wave_range`: every wave of a network that is `Alive` has `0 ≤ 3 − λ < 6`, and `0` only if it is the same everywhere.
* **`only_light`**: so the operator has a wave of a real momentum with nothing left only at rest and only for the wave that is the same at every place. **`light_through_flow`**, **`window_through_flow`**: and this stays at every step of the network's Ricci flow.
* **`every_step`**: the same for every step `q`: with `r = (q + 1)/(q − 1)` and `1/(q − 1)` before the network's term the time step at rest is the zeta pencil `1 − λt + qt²`, and the window ends where the largest possible network term does. At `q = 2` that is `r = 3` and the factor 1. The note found `q = 2`, `r = 3` by asking for `r = q + 1`, and says that this singles out no level.

**What it teaches.** A Wilson term is made of differences between neighbours, so it does not see the wave that is the same everywhere; that wave is light, and no curvature of the network gives it a mass. Every other wave differs from place to place and has a bare mass; since the network has a loop, it stays below the upper end of the window. The extra waves of the lattice begin at `2r`, and no wave of the network
gets there. So one operator with 15 waves in every site has one massless wave in the four dimensions, and not more. And before the flow the Riemann hypothesis of the network says how the others go at rest: each has a solution that shrinks by `1/√2` in a step of time, and one that grows by `√2`.

**Read with the note:** the fourteen other waves are in the window where a wall carries one chiral mode, so on a wall there would be fourteen, massless ones, and light sits on the edge where the count goes from none to one. That count is the note's computation and not in Lean.

**Triviality check.** That `own` vanishes on what is the same everywhere is its definition. `rest_is_zeta` is the note's computation with a matrix in the place of `λ`. `only_light` is `|Mu|² + |K|²|u|² = 0` for a real symmetric `M`, and two sums of squares over the network's bonds. The note found the zeros of the motion by Newton's method from a grid, at the levels `0, 6, 6¾, 7, 8`;
`other_zeros` proves, in one inequality, that nothing lies between 0 and 6.
**Put in:** `r = 3`. That the bare mass is the network's `−(3 − B)`, with the coefficient 1, which is `1/(q − 1)` at `q = 2`: the note keeps `3 + μ` and a wave's `λ` apart and says so, and chapter 10 has the same term with ½ and with `3/2`; with `3/2` five of the waves would leave the window. That "light" is the wave that is the same everywhere: here it has Dirac's spin, and the note gives the photon an operator of its own. The
network is its walk, each row divided by its sum: for the counts of `WilsonGap.lean` the wave that is the same everywhere is no wave of the network after a flow. The four components of the spin stand beside the network here; there the golden plane is itself the pair of hands and the step at 2 is an energy, and `r` has the sign of the mass, while here `r` and the bare mass have opposite signs and it is the window that
keeps the waves massive. So the network is used in two ways, and the two files are not one model.
**Tested outside Lean**: the determinant at rest against `det(1 − tB + 2t²)`, to machine precision; the least size of the operator on a grid of 24⁴ momenta for all 15 waves: zero for light, and for every other at least `0.359` before the flow, `0.29` after 20 steps of the size `0.3`. The top wave goes on towards `6` under the flow and stays below it, at `5.94` for steps of `0.6`. After enough steps of the
flow Ramanujan's bound fails, and with it the equal shrinking.

What is not here: the count of the chiral modes; a wall; links in four dimensions, where a field with a winding can make new zeros; a positive energy in time: the waves with `|t| = 1/√2` turn as they shrink.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.DiracTwistor RH.RicciMirror RH.ChemicalPotential
open RH.QuarkPair (eg eg_clifford)
open RH.WilsonPencil (pencil)
open YangMills (Walk level167_two)
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## The 24 ways and a wave -/

/-- The 24 ways of the lattice in four dimensions: `±e_μ ± e_ν`. The first coordinate is time. -/
def ways : Finset (Fin 4 → ℤ) := (Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ)).filter fun v => ∑ i, v i ^ 2 = 2

theorem ways_card : ways.card = 24 := by decide +kernel

theorem ways_list : ways = {![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![1, 0, 0, -1], ![1, 0, -1, 0], ![1, -1, 0, 0], ![0, 1, 1, 0], ![0, 1, 0, 1], ![0, 1, 0, -1], ![0, 1, -1, 0], ![0, 0, 1, 1], ![0, 0, 1, -1], ![0, 0, -1, 1], ![0, 0, -1, -1], ![0, -1, 1, 0], ![0, -1, 0, 1], ![0, -1, 0, -1], ![0, -1, -1, 0], ![-1, 1, 0, 0], ![-1, 0, 1, 0], ![-1, 0, 0, 1], ![-1, 0, 0, -1], ![-1, 0, -1, 0], ![-1, -1, 0, 0]} := by decide +kernel

theorem ways_sum {M : Type*} [AddCommGroup M] (g : (Fin 4 → ℤ) → M) : ∑ v ∈ ways, g v = g ![1, 1, 0, 0] + g ![1, 0, 1, 0] + g ![1, 0, 0, 1] + g ![1, 0, 0, -1] + g ![1, 0, -1, 0] + g ![1, -1, 0, 0] + g ![0, 1, 1, 0] + g ![0, 1, 0, 1] + g ![0, 1, 0, -1] + g ![0, 1, -1, 0] + g ![0, 0, 1, 1] + g ![0, 0, 1, -1] + g ![0, 0, -1, 1] + g ![0, 0, -1, -1] + g ![0, -1, 1, 0] + g ![0, -1, 0, 1] + g ![0, -1, 0, -1] + g ![0, -1, -1, 0] + g ![-1, 1, 0, 0] + g ![-1, 0, 1, 0] + g ![-1, 0, 0, 1] + g ![-1, 0, 0, -1] + g ![-1, 0, -1, 0] + g ![-1, -1, 0, 0] := by
  rw [ways_list]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel

/-- The wave with the factor `z μ` for one step along the axis `μ`. -/
def wave (z : Fin 4 → ℂ) (x : Fin 4 → ℤ) : ℂ := ∏ i, z i ^ x i

theorem wave_add {z : Fin 4 → ℂ} (hz : ∀ i, z i ≠ 0) (x v : Fin 4 → ℤ) : wave z (x + v) = wave z x * wave z v := by
  simp only [wave, Pi.add_apply, zpow_add₀ (hz _), Finset.prod_mul_distrib]

theorem wave_ne {z : Fin 4 → ℂ} (hz : ∀ i, z i ≠ 0) (x : Fin 4 → ℤ) : wave z x ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hz i)

/-- `(t + t⁻¹)/2`, the cosine of a phase. -/
def half (t : ℂ) : ℂ := (t + t⁻¹) / 2

/-- `(t − t⁻¹)/2`, `i` times the sine of a phase. -/
def skew (t : ℂ) : ℂ := (t - t⁻¹) / 2

/-- The sum of the products of two different ones of four numbers. -/
def pairs {K : Type*} [CommRing K] (c : Fin 4 → K) : K := c 0 * c 1 + c 0 * c 2 + c 0 * c 3 + c 1 * c 2 + c 1 * c 3 + c 2 * c 3

/-- `Σ v_μ Γ_μ`. -/
def slash (v : Fin 4 → ℤ) : Matrix (Fin 4) (Fin 4) ℂ := ∑ μ, (v μ : ℂ) • eg μ

/-! ## The one operator -/

variable {ι : Type*} [Fintype ι]

/-- **Wilson's term of a network**: at every place three times what the field has more there than, in the mean, at the places one step away. For the step `B` at 2 it is `3 − B`. -/
def own (w : Walk ι) (u : Matrix (Fin 4) ι ℂ) : Matrix (Fin 4) ι ℂ := Matrix.of fun s i => 3 * ∑ j, (w.P i j : ℂ) * (u s i - u s j)

/-- **The one Wilson operator.** Dirac's motion over the 24 ways, with Wilson's term over the same 24 ways, less Wilson's term over the network. This is Tom's kernel on the D4 lattice with `r = 3`, and the network's `−(3 − B)` is its bare mass. -/
def oneWilson (w : Walk ι) (φ : (Fin 4 → ℤ) → Matrix (Fin 4) ι ℂ) (x : Fin 4 → ℤ) : Matrix (Fin 4) ι ℂ :=
  (1 / 12 : ℂ) • ∑ v ∈ ways, ((3 : ℂ) • (φ x - φ (x + v)) + slash v * φ (x + v)) - own w (φ x)

/-- What the operator does to the spin of a wave. -/
def symbol (z : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (6 - pairs fun i => half (z i)) • 1 + ∑ μ, (skew (z μ) * (∑ ν, half (z ν) - half (z μ)) / 3) • eg μ

theorem symbol_sum (z : Fin 4 → ℂ) : (1 / 12 : ℂ) • ∑ v ∈ ways, ((3 * (1 - wave z v)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + wave z v • slash v) = symbol z := by
  rw [ways_sum]
  simp only [wave, slash, symbol, half, skew, pairs, Fin.prod_univ_four, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zpow_zero, zpow_one, _root_.zpow_neg_one, mul_one, one_mul,
    Int.cast_one, Int.cast_zero, Int.cast_neg, zero_smul, add_zero, zero_add, one_smul, neg_smul]
  generalize eg 0 = A; generalize eg 1 = B; generalize eg 2 = C; generalize eg 3 = D
  module

theorem oneWilson_wave (w : Walk ι) {z : Fin 4 → ℂ} (hz : ∀ i, z i ≠ 0) (u : Matrix (Fin 4) ι ℂ) (x : Fin 4 → ℤ) :
    oneWilson w (fun y => wave z y • u) x = wave z x • (symbol z * u - own w u) := by
  have ho : own w (wave z x • u) = wave z x • own w u := by
    ext s i; simp only [own, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e : ∀ v, (3 : ℂ) • (wave z x • u - wave z (x + v) • u) + slash v * (wave z (x + v) • u) = wave z x • (((3 * (1 - wave z v)) • (1 : Matrix (Fin 4) (Fin 4) ℂ) + wave z v • slash v) * u) := fun v => by
    rw [wave_add hz, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul]; module
  rw [oneWilson, ho, smul_sub, ← symbol_sum]
  simp only [e, ← Finset.smul_sum]
  rw [Matrix.smul_mul, Matrix.sum_mul, smul_comm]

/-! ## The network's Wilson term -/

theorem own_apply (w : Walk ι) (u : Matrix (Fin 4) ι ℂ) (s : Fin 4) (i : ι) : own w u s i = 3 * u s i - 3 * ∑ j, (w.P i j : ℂ) * u s j := by
  have h : ∑ j, (w.P i j : ℂ) = 1 := by exact_mod_cast w.ward i
  simp only [own, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h, one_mul]

theorem own_mul (w : Walk ι) (M : Matrix (Fin 4) (Fin 4) ℂ) (u : Matrix (Fin 4) ι ℂ) : own w (M * u) = M * own w u := by
  ext s i
  simp only [own_apply, Matrix.mul_apply, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by ring
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem own_smul (w : Walk ι) (c : ℂ) (u : Matrix (Fin 4) ι ℂ) : own w (c • u) = c • own w u := by
  ext s i; simp only [own_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_sub]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem own_sub (w : Walk ι) (u v : Matrix (Fin 4) ι ℂ) : own w (u - v) = own w u - own w v := by
  ext s i; simp only [own_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring

/-- The product of two spinor fields on the network, with the weights of its places. -/
def onNet (w : Walk ι) (u v : Matrix (Fin 4) ι ℂ) : ℂ := ∑ s, ∑ i, (w.π i : ℂ) * (star (u s i) * v s i)

theorem own_symm (w : Walk ι) (u v : Matrix (Fin 4) ι ℂ) : onNet w (own w u) v = onNet w u (own w v) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  have b : ∀ i j, (w.π i : ℂ) * w.P i j = w.π j * w.P j i := fun i j => by exact_mod_cast w.balance i j
  simp only [own_apply, star_sub, star_mul', star_sum, Complex.star_def, Complex.conj_ofReal, map_ofNat, sub_mul, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by linear_combination (3 * (starRingEnd ℂ) (u s i) * v s j) * b j i

theorem onNet_self (w : Walk ι) (u : Matrix (Fin 4) ι ℂ) : onNet w u u = ((∑ s, ∑ i, w.π i * ‖u s i‖ ^ 2 : ℝ) : ℂ) := by
  rw [onNet]; push_cast
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; push_cast; rfl

theorem mass_zero (w : Walk ι) {u : Matrix (Fin 4) ι ℂ} (h : ∑ s, ∑ i, w.π i * ‖u s i‖ ^ 2 ≤ 0) : u = 0 := by
  have p : ∀ s i, 0 ≤ w.π i * ‖u s i‖ ^ 2 := fun s i => mul_nonneg (w.π_pos i).le (by positivity)
  have e := le_antisymm h (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => p s i)
  ext s i
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => Finset.sum_nonneg fun i _ => p s i).1 e s (Finset.mem_univ s)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => p s i).1 h1 i (Finset.mem_univ i)
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 (w.π_pos i).ne'
  · simpa using h3

/-! ## A network's waves lie in the window of `r = 3` -/

/-- A network that hangs together, and whose places cannot be parted into two sorts so that every step goes from one to the other. -/
structure Alive (w : Walk ι) : Prop where
  joined : ∀ f : ι → ℝ, (∀ i j, 0 < w.P i j → f i = f j) → ∀ i j, f i = f j
  odd : ∀ f : ι → ℝ, (∀ i j, 0 < w.P i j → f i = -f j) → f = 0

theorem square_form (w : Walk ι) (f : ι → ℝ) {σ : ℝ} (hσ : σ * σ = 1) : 2 * ∑ i, w.π i * (f i * (f i - σ * ∑ j, w.P i j * f j)) = ∑ i, ∑ j, w.π i * w.P i j * (f i - σ * f j) ^ 2 := by
  have a : ∑ i, ∑ j, w.π i * w.P i j * f i ^ 2 = ∑ i, w.π i * f i ^ 2 := Finset.sum_congr rfl fun i _ => by
    rw [← Finset.sum_mul, ← Finset.mul_sum, w.ward, mul_one]
  have b : ∑ i, ∑ j, w.π i * w.P i j * f j ^ 2 = ∑ i, w.π i * f i ^ 2 := by
    rw [Finset.sum_comm, ← a]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [w.balance]
  have e : ∀ i j, w.π i * w.P i j * (f i - σ * f j) ^ 2 = w.π i * w.P i j * f i ^ 2 + w.π i * w.P i j * f j ^ 2 - 2 * (σ * (w.π i * w.P i j * (f i * f j))) := fun i j => by linear_combination (w.π i * w.P i j * f j ^ 2) * hσ
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, a, b, ← Finset.mul_sum]
  have g : ∑ i, w.π i * (f i * (f i - σ * ∑ j, w.P i j * f j)) = ∑ i, w.π i * f i ^ 2 - σ * ∑ i, ∑ j, w.π i * w.P i j * (f i * f j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_sub, mul_sub]; congr 1
    · ring
    · simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [g]; ring

/-- **A wave of a network that is alive has `−1 < μ ≤ 1`, and `μ = 1` only if it is the same everywhere.** -/
theorem wave_range {w : Walk ι} (hw : Alive w) {f : ι → ℝ} (hf : f ≠ 0) {μ : ℝ} (h : ∀ i, ∑ j, w.P i j * f j = μ * f i) : -1 < μ ∧ μ ≤ 1 ∧ (μ = 1 → ∀ i j, f i = f j) := by
  have p : ∀ i, 0 ≤ w.π i * f i ^ 2 := fun i => mul_nonneg (w.π_pos i).le (sq_nonneg _)
  have pos : 0 < ∑ i, w.π i * f i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
    exact Finset.sum_pos' (fun i _ => p i) ⟨i, Finset.mem_univ i, mul_pos (w.π_pos i) (by have : f i ≠ 0 := hi; positivity)⟩
  have q : ∀ σ : ℝ, σ * σ = 1 → 2 * ((1 - σ * μ) * ∑ i, w.π i * f i ^ 2) = ∑ i, ∑ j, w.π i * w.P i j * (f i - σ * f j) ^ 2 := fun σ hσ => by
    rw [← square_form w f hσ, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => by rw [h]; ring
  have n : ∀ σ : ℝ, ∀ i j, 0 ≤ w.π i * w.P i j * (f i - σ * f j) ^ 2 := fun σ i j => mul_nonneg (mul_nonneg (w.π_pos i).le (w.P_nonneg i j)) (sq_nonneg _)
  have z : ∀ σ : ℝ, σ * σ = 1 → 1 - σ * μ = 0 → ∀ i j, 0 < w.P i j → f i = σ * f j := fun σ hσ h0 i j hP => by
    have h1 := q σ hσ
    rw [h0, zero_mul, mul_zero] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => n σ i j).1 h1.symm i (Finset.mem_univ i)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => n σ i j).1 h2 j (Finset.mem_univ j)
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (mul_pos (w.π_pos i) hP).ne'
    · linarith [pow_eq_zero_iff (two_ne_zero) |>.1 h4]
  have ge : ∀ σ : ℝ, σ * σ = 1 → 0 ≤ 1 - σ * μ := fun σ hσ => by
    have h1 := q σ hσ
    have h2 : 0 ≤ ∑ i, ∑ j, w.π i * w.P i j * (f i - σ * f j) ^ 2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => n σ i j
    by_contra h3
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 h3) pos]
  refine ⟨lt_of_le_of_ne (by linarith [ge (-1) (by norm_num)]) fun h0 => hf ?_, by linarith [ge 1 (by norm_num)], fun h0 => ?_⟩
  · exact hw.odd f fun i j hP => by rw [z (-1) (by norm_num) (by rw [← h0]; norm_num) i j hP]; ring
  · exact hw.joined f fun i j hP => by rw [z 1 (by norm_num) (by rw [h0]; norm_num) i j hP]; ring

/-! ## The motion stands still at rest, and elsewhere only where Wilson's term is at least 6 -/

/-- **Every other zero of the motion is heavy.** If the motion stands still, all four steps are `1`, or all are `−1` (which is `1` on the D4 lattice), or Wilson's term is at least `6 = 2r`. -/
theorem other_zeros {k : Fin 4 → ℝ} (h : ∀ μ, Real.sin (k μ) * (∑ ν, Real.cos (k ν) - Real.cos (k μ)) = 0) :
    (∀ μ, Real.cos (k μ) = 1) ∨ (∀ μ, Real.cos (k μ) = -1) ∨ pairs (fun μ => Real.cos (k μ)) ≤ 0 := by
  set c : Fin 4 → ℝ := fun μ => Real.cos (k μ) with hc
  set S : ℝ := ∑ ν, c ν with hS
  have two : 2 * pairs c = S ^ 2 - ∑ μ, c μ ^ 2 := by simp only [hS, pairs, Fin.sum_univ_four]; ring
  have alt : ∀ μ, c μ ^ 2 = 1 ∨ c μ = S := fun μ => by
    rcases mul_eq_zero.1 (h μ) with h1 | h1
    · left; have := Real.sin_sq_add_cos_sq (k μ); rw [h1] at this; simpa [hc] using this
    · right; exact (sub_eq_zero.1 h1).symm
  by_cases hJ : ∃ μ, c μ = S
  · right; right
    obtain ⟨μ, hμ⟩ := hJ
    have : S ^ 2 ≤ ∑ ν, c ν ^ 2 := by rw [← hμ]; exact Finset.single_le_sum (f := fun ν => c ν ^ 2) (fun ν _ => sq_nonneg _) (Finset.mem_univ μ)
    linarith
  · have one : ∀ μ, c μ = 1 ∨ c μ = -1 := fun μ => by
      rcases alt μ with h1 | h1
      · exact mul_self_eq_one_iff.1 (by rw [← sq]; exact h1)
      · exact absurd ⟨μ, h1⟩ hJ
    rcases one 0 with a | a <;> rcases one 1 with b | b <;> rcases one 2 with d | d <;> rcases one 3 with e | e <;>
      first
      | (left; intro μ; fin_cases μ <;> assumption)
      | (right; left; intro μ; fin_cases μ <;> assumption)
      | (right; right; simp only [pairs, a, b, d, e]; norm_num)

/-! ## Only light is massless -/

/-- The steps of a real momentum. -/
def phase4 (k : Fin 4 → ℝ) (μ : Fin 4) : ℂ := Complex.exp (k μ * Complex.I)

theorem phase4_ne (k : Fin 4 → ℝ) (μ : Fin 4) : phase4 k μ ≠ 0 := Complex.exp_ne_zero _

theorem half_phase (k : Fin 4 → ℝ) (μ : Fin 4) : half (phase4 k μ) = (Real.cos (k μ) : ℂ) := by
  rw [half, phase4, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]; ring

theorem skew_phase (k : Fin 4 → ℝ) (μ : Fin 4) : skew (phase4 k μ) = Complex.I * (Real.sin (k μ) : ℂ) := by
  rw [skew, phase4, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]; ring

/-- The motion of a real momentum along the axis `μ`. -/
def drive (k : Fin 4 → ℝ) (μ : Fin 4) : ℝ := Real.sin (k μ) * (∑ ν, Real.cos (k ν) - Real.cos (k μ)) / 3

/-- Wilson's term of a real momentum. -/
def lump (k : Fin 4 → ℝ) : ℝ := 6 - pairs fun μ => Real.cos (k μ)

theorem symbol_phase (k : Fin 4 → ℝ) : symbol (phase4 k) = (lump k : ℂ) • 1 + Complex.I • ∑ μ, (drive k μ : ℂ) • eg μ := by
  simp only [symbol, half_phase, skew_phase, lump, drive, pairs, Finset.smul_sum, smul_smul]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun μ _ => by congr 1; ring

theorem drive_sq (K : Fin 4 → ℝ) : (∑ μ, (K μ : ℂ) • eg μ) * (∑ μ, (K μ : ℂ) • eg μ) = ((∑ μ, K μ ^ 2 : ℝ) : ℂ) • 1 := by
  have a : (∑ μ, (K μ : ℂ) • eg μ) * (∑ μ, (K μ : ℂ) • eg μ) = ∑ μ, ∑ ν, ((K μ : ℂ) * K ν) • (eg μ * eg ν) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun μ _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have b : ∑ μ, ∑ ν, ((K μ : ℂ) * K ν) • (eg μ * eg ν) = ∑ μ, ∑ ν, ((K μ : ℂ) * K ν) • (eg ν * eg μ) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [mul_comm (K ν : ℂ)]
  have c : ∑ μ, ∑ ν, ((K μ : ℂ) * K ν) • (eg μ * eg ν) + ∑ μ, ∑ ν, ((K μ : ℂ) * K ν) • (eg ν * eg μ) = (2 : ℂ) • (((∑ μ, K μ ^ 2 : ℝ) : ℂ) • 1) := by
    simp only [← Finset.sum_add_distrib, ← smul_add, eg_clifford, smul_smul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_eq_single μ (fun ν _ h => by rw [if_neg (Ne.symm h), mul_zero, zero_smul]) (by simp), if_pos rfl]
    congr 1; ring
  refine smul_right_injective _ (two_ne_zero (α := ℂ)) ?_
  show (2 : ℂ) • _ = (2 : ℂ) • _
  rw [← c, ← b, two_smul, a]

theorem onNet_left (w : Walk ι) (a b c : Matrix (Fin 4) ι ℂ) (t : ℝ) : onNet w (a - (t : ℂ) • b) c = onNet w a c - t * onNet w b c := by
  simp only [onNet, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring

theorem onNet_right (w : Walk ι) (a b c : Matrix (Fin 4) ι ℂ) (t : ℝ) : onNet w a (b - (t : ℂ) • c) = onNet w a b - t * onNet w a c := by
  simp only [onNet, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring

theorem same_everywhere {w : Walk ι} {u : Matrix (Fin 4) ι ℂ} (h : ∀ s i j, u s i = u s j) : own w u = 0 := by
  ext s i; rw [own, Matrix.of_apply, Finset.sum_eq_zero fun j _ => by rw [h s i j, sub_self, mul_zero], mul_zero, Matrix.zero_apply]

/-- **Only light is massless.** On a network that is alive the one operator has a wave of a real momentum with nothing left exactly when the momentum is zero (all steps `1`, or all `−1`, which is the same on the D4 lattice) and the field is the same at every place of the network. -/
theorem only_light {w : Walk ι} (hw : Alive w) (k : Fin 4 → ℝ) {u : Matrix (Fin 4) ι ℂ} (hu : u ≠ 0) :
    (∀ x, oneWilson w (fun y => wave (phase4 k) y • u) x = 0) ↔ ((∀ μ, Real.cos (k μ) = 1) ∨ ∀ μ, Real.cos (k μ) = -1) ∧ ∀ s i j, u s i = u s j := by
  have six : ((∀ μ, Real.cos (k μ) = 1) ∨ ∀ μ, Real.cos (k μ) = -1) → lump k = 0 ∧ ∀ μ, drive k μ = 0 := fun h => by
    have hs : ∀ μ, Real.sin (k μ) = 0 := fun μ => by
      have := Real.sin_sq_add_cos_sq (k μ)
      have h2 : Real.cos (k μ) ^ 2 = 1 := by rcases h with h | h <;> rw [h] <;> norm_num
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (by linarith)
    refine ⟨?_, fun μ => by rw [drive, hs, zero_mul, zero_div]⟩
    rcases h with h | h <;> simp only [lump, pairs, h] <;> norm_num
  have eqn : (∀ x, oneWilson w (fun y => wave (phase4 k) y • u) x = 0) ↔ symbol (phase4 k) * u = own w u := by
    simp only [oneWilson_wave w (phase4_ne k)]
    exact ⟨fun h => sub_eq_zero.1 ((smul_eq_zero.1 (h 0)).resolve_left (wave_ne (phase4_ne k) 0)), fun h x => by rw [h, sub_self, smul_zero]⟩
  rw [eqn]
  constructor
  · intro h
    set W := lump k with hW
    set G := ∑ μ, (drive k μ : ℂ) • eg μ with hG
    set Y := own w u - (W : ℂ) • u with hY
    have y1 : Y = Complex.I • (G * u) := by
      rw [hY, ← h, symbol_phase, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, add_sub_cancel_left, Matrix.smul_mul]
    have y2 : own w Y - (W : ℂ) • Y = -(((∑ μ, drive k μ ^ 2 : ℝ) : ℂ) • u) := by
      have : own w Y - (W : ℂ) • Y = Complex.I • (G * Y) := by
        have o : own w Y = Complex.I • (G * own w u) := by rw [congrArg (own w) y1, own_smul, own_mul]
        have p : (W : ℂ) • Y = Complex.I • (G * ((W : ℂ) • u)) := by rw [congrArg ((W : ℂ) • ·) y1, Matrix.mul_smul, smul_comm]
        rw [o, p, ← smul_sub, ← Matrix.mul_sub]
      rw [this, y1, Matrix.mul_smul, smul_smul, Complex.I_mul_I, ← Matrix.mul_assoc, drive_sq, Matrix.smul_mul, Matrix.one_mul, neg_one_smul]
    set Q : ℝ := ∑ μ, drive k μ ^ 2 with hQ
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun μ _ => sq_nonneg _
    have total : onNet w Y Y = -(Q * onNet w u u) := by
      have e1 : onNet w Y Y = onNet w u (own w Y - (W : ℂ) • Y) := by
        have a : onNet w Y Y = onNet w (own w u) Y - W * onNet w u Y := onNet_left w (own w u) u Y W
        rw [a, onNet_right w u (own w Y) Y W, own_symm w u Y]
      rw [e1, y2, show -((Q : ℂ) • u) = 0 - (Q : ℂ) • u by rw [zero_sub], onNet_right]
      have : onNet w u 0 = 0 := by simp [onNet]
      rw [this, zero_sub]
    rw [onNet_self, onNet_self] at total
    have real : ∑ s, ∑ i, w.π i * ‖Y s i‖ ^ 2 = -(Q * ∑ s, ∑ i, w.π i * ‖u s i‖ ^ 2) := by exact_mod_cast total
    have nu : 0 < ∑ s, ∑ i, w.π i * ‖u s i‖ ^ 2 := by by_contra h0; exact hu (mass_zero w (not_lt.1 h0))
    have nY : 0 ≤ ∑ s, ∑ i, w.π i * ‖Y s i‖ ^ 2 := Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun i _ => mul_nonneg (w.π_pos i).le (by positivity)
    have q0 : Q = 0 := by
      by_contra h0
      have := mul_pos (lt_of_le_of_ne hQ0 (Ne.symm h0)) nu
      linarith
    have Y0 : Y = 0 := mass_zero w (by rw [real, q0, zero_mul, neg_zero])
    have still : ∀ μ, drive k μ = 0 := fun μ => by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ => sq_nonneg _).1 q0 μ (Finset.mem_univ μ)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    -- the rows are waves of the network
    have row : ∀ s i, ∑ j, (w.P i j : ℂ) * u s j = ((1 - W / 3 : ℝ) : ℂ) * u s i := fun s i => by
      have := congrFun (congrFun Y0 s) i
      rw [hY, Matrix.sub_apply, own_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at this
      push_cast; linear_combination (-1 / 3 : ℂ) * this
    have re : ∀ s i, ∑ j, w.P i j * (u s j).re = (1 - W / 3) * (u s i).re := fun s i => by
      have := congrArg Complex.re (row s i)
      simpa only [Complex.re_sum, Complex.re_ofReal_mul] using this
    have im : ∀ s i, ∑ j, w.P i j * (u s j).im = (1 - W / 3) * (u s i).im := fun s i => by
      have := congrArg Complex.im (row s i)
      simpa only [Complex.im_sum, Complex.im_ofReal_mul] using this
    have low : W < 6 := by
      have : ∃ s i, u s i ≠ 0 := by
        by_contra h0; push Not at h0; exact hu (by ext s i; exact h0 s i)
      obtain ⟨s, i, hsi⟩ := this
      by_cases hr : (u s i).re = 0
      · have hi : (u s i).im ≠ 0 := fun h0 => hsi (Complex.ext hr h0)
        have := (wave_range hw (f := fun j => (u s j).im) (Function.ne_iff.2 ⟨i, hi⟩) (im s)).1
        linarith
      · have := (wave_range hw (f := fun j => (u s j).re) (Function.ne_iff.2 ⟨i, hr⟩) (re s)).1
        linarith
    have rest : (∀ μ, Real.cos (k μ) = 1) ∨ ∀ μ, Real.cos (k μ) = -1 := by
      rcases other_zeros (k := k) fun μ => by have := still μ; rw [drive] at this; linarith with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · rw [hW, lump] at low; linarith
    refine ⟨rest, fun s i j => ?_⟩
    have W0 : 1 - W / 3 = 1 := by rw [(six rest).1]; norm_num
    refine Complex.ext ?_ ?_
    · by_cases h0 : (fun j => (u s j).re) = 0
      · exact (congrFun h0 i).trans (congrFun h0 j).symm
      · exact (wave_range hw h0 (re s)).2.2 W0 i j
    · by_cases h0 : (fun j => (u s j).im) = 0
      · exact (congrFun h0 i).trans (congrFun h0 j).symm
      · exact (wave_range hw h0 (im s)).2.2 W0 i j
  · rintro ⟨h1, h2⟩
    rw [same_everywhere h2, symbol_phase, (six h1).1]
    simp [(six h1).2]

/-! ## At rest the time step is the zeta function of the network -/

/-- The step at 2 of a walk over `ℂ`: three times its transition law. -/
def stepC (w : Walk ι) : Matrix ι ι ℂ := Matrix.of fun i j => 3 * (w.P i j : ℂ)

/-- **The zeta determinant**, `det(1 − tB + 2t²)` with `B` three times the walk: the determinant of the tree's `iharaPencil` at `q = 2`. For a network with three ways from each place it is, up to a simple factor, one over its Ihara zeta function. -/
def zetaDet [DecidableEq ι] (w : Walk ι) (t : ℂ) : ℂ := (1 - t • stepC w + (2 * t ^ 2) • (1 : Matrix ι ι ℂ)).det

/-- The two hands of time at rest give the tree's pencil `1 − λt + 2t²` in `t` and in `t⁻¹` (`RH.WilsonPencil.kernel_minus`, `kernel_plus`). -/
theorem rest_pencil (l : ℂ) {t : ℂ} (ht : t ≠ 0) : (3 - 3 * half t) - skew t - (3 - l) = -t⁻¹ * pencil l t ∧ (3 - 3 * half t) + skew t - (3 - l) = -t * pencil l t⁻¹ := by
  have a := RH.WilsonPencil.kernel_minus (l - 3) t ht
  have b := RH.WilsonPencil.kernel_plus (l - 3) t ht
  rw [add_sub_cancel] at a b
  constructor
  · rw [← a, half, skew]; ring
  · rw [← b, half, skew]; ring

/-- The steps of a wave that stands still in space and changes by `t` in one step of time. -/
def rest (t : ℂ) : Fin 4 → ℂ := ![t, 1, 1, 1]

theorem rest_ne {t : ℂ} (ht : t ≠ 0) (i : Fin 4) : rest t i ≠ 0 := by fin_cases i <;> simp [rest, ht]

theorem symbol_rest (t : ℂ) : symbol (rest t) = (3 - 3 * half t) • 1 + skew t • eg 0 := by
  have h1 : half 1 = 1 := by norm_num [half]
  have h2 : skew 1 = 0 := by norm_num [skew]
  simp only [symbol, rest, pairs, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, h1, h2, zero_mul, zero_div, zero_smul, add_zero]
  congr 2 <;> ring

theorem own_step (w : Walk ι) (u : Matrix (Fin 4) ι ℂ) : own w u = (3 : ℂ) • u - u * (stepC w)ᵀ := by
  ext s i
  rw [own_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_apply, stepC, Matrix.of_apply]; ring

/-- **At rest the time step of the one operator is the zeta function of the network.** A wave that stands still in space and changes by the factor `t` in one step of time solves the operator exactly when `t`, or `t⁻¹`, is a zero of `det(1 − tB + 2t²)`. -/
theorem rest_is_zeta [DecidableEq ι] (w : Walk ι) {t : ℂ} (ht : t ≠ 0) :
    (∃ u : Matrix (Fin 4) ι ℂ, u ≠ 0 ∧ ∀ x, oneWilson w (fun y => wave (rest t) y • u) x = 0) ↔ zetaDet w t = 0 ∨ zetaDet w t⁻¹ = 0 := by
  have sq : eg 0 * eg 0 = 1 := by
    have := eg_clifford 0 0
    rw [if_pos rfl, ← two_smul ℂ] at this
    exact smul_right_injective _ (two_ne_zero (α := ℂ)) this
  have eqn : ∀ u : Matrix (Fin 4) ι ℂ, (∀ x, oneWilson w (fun y => wave (rest t) y • u) x = 0) ↔ u * (stepC w)ᵀ = (3 * half t) • u - skew t • (eg 0 * u) := fun u => by
    simp only [oneWilson_wave w (rest_ne ht)]
    have e : symbol (rest t) * u - own w u = u * (stepC w)ᵀ - ((3 * half t) • u - skew t • (eg 0 * u)) := by
      rw [symbol_rest, own_step, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]; module
    rw [e]
    exact ⟨fun h => sub_eq_zero.1 ((smul_eq_zero.1 (h 0)).resolve_left (wave_ne (rest_ne ht) 0)), fun h x => by rw [h, sub_self, smul_zero]⟩
  -- one row that is a wave of the network makes the determinant zero
  have zero : ∀ (c : ℂ), c ≠ 0 → ∀ v : ι → ℂ, v ≠ 0 → stepC w *ᵥ v = (2 * c + c⁻¹) • v → zetaDet w c = 0 := fun c hc v hv h => by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, h, smul_smul]
    have : c * (2 * c + c⁻¹) = 1 + 2 * c ^ 2 := by field_simp; ring
    rw [this]; module
  have back : ∀ (c : ℂ), c ≠ 0 → zetaDet w c = 0 → ∃ v : ι → ℂ, v ≠ 0 ∧ stepC w *ᵥ v = (2 * c + c⁻¹) • v := fun c hc h => by
    obtain ⟨v, hv, h1⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    refine ⟨v, hv, ?_⟩
    rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    have h2 : c • (stepC w *ᵥ v) = (1 + 2 * c ^ 2) • v := by have h5 := sub_eq_zero.1 (show c • (stepC w *ᵥ v) - (1 + 2 * c ^ 2) • v = 0 by rw [← neg_eq_zero, ← h1]; module); exact h5
    have h3 := congrArg (c⁻¹ • ·) h2
    simp only [smul_smul, inv_mul_cancel₀ hc, one_smul] at h3
    rw [h3]; congr 1; field_simp; ring
  constructor
  · rintro ⟨u, hu, h⟩
    rw [eqn] at h
    have part : ∀ σ : ℂ, σ * σ = 1 → ((1 + σ • eg 0) * u) * (stepC w)ᵀ = (3 * half t - σ * skew t) • ((1 + σ • eg 0) * u) := fun σ hσ => by
      have e1 : (1 + σ • eg 0) * (eg 0 * u) = σ • ((1 + σ • eg 0) * u) := by
        rw [← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, sq, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, smul_add, smul_smul, hσ, one_smul, add_comm]
      rw [Matrix.mul_assoc, h, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, e1]; module
    have some : (1 + (1 : ℂ) • eg 0) * u ≠ 0 ∨ (1 + (-1 : ℂ) • eg 0) * u ≠ 0 := by
      by_contra h0
      push Not at h0
      refine hu ?_
      have : (2 : ℂ) • u = (1 + (1 : ℂ) • eg 0) * u + (1 + (-1 : ℂ) • eg 0) * u := by
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]; module
      rw [h0.1, h0.2, add_zero] at this
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    have row : ∀ (σ : ℂ), σ * σ = 1 → (1 + σ • eg 0) * u ≠ 0 → ∃ v : ι → ℂ, v ≠ 0 ∧ stepC w *ᵥ v = (3 * half t - σ * skew t) • v := fun σ hσ h0 => by
      obtain ⟨s, hs⟩ := Function.ne_iff.1 h0
      refine ⟨((1 + σ • eg 0) * u : Matrix (Fin 4) ι ℂ) s, hs, ?_⟩
      have := congrFun (part σ hσ) s
      rw [← Matrix.vecMul_transpose]
      exact this
    rcases some with h0 | h0
    · right
      obtain ⟨v, hv, h1⟩ := row 1 (by norm_num) h0
      refine zero t⁻¹ (inv_ne_zero ht) v hv ?_
      rw [h1, half, skew, inv_inv]; congr 1; ring
    · left
      obtain ⟨v, hv, h1⟩ := row (-1) (by norm_num) h0
      refine zero t ht v hv ?_
      rw [h1, half, skew]; congr 1; ring
  · have make : ∀ (σ : ℂ) (p : Fin 4 → ℂ), p ≠ 0 → eg 0 *ᵥ p = σ • p → ∀ v : ι → ℂ, v ≠ 0 → stepC w *ᵥ v = (3 * half t - σ * skew t) • v →
        ∃ u : Matrix (Fin 4) ι ℂ, u ≠ 0 ∧ ∀ x, oneWilson w (fun y => wave (rest t) y • u) x = 0 := fun σ p hp e v hv h => by
      refine ⟨Matrix.vecMulVec p v, fun h0 => ?_, (eqn _).2 ?_⟩
      · obtain ⟨s, hs⟩ := Function.ne_iff.1 hp; obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
        exact mul_ne_zero hs hi (congrFun (congrFun h0 s) i)
      · rw [Matrix.vecMulVec_mul, Matrix.vecMul_transpose, h, Matrix.mul_vecMulVec, e]
        ext s i; simp [Matrix.vecMulVec_apply]; ring
    rintro (h | h)
    · obtain ⟨v, hv, h1⟩ := back t ht h
      refine make (-1) ![1, 0, -1, 0] (fun h0 => by simpa using congrFun h0 0) ?_ v hv ?_
      · ext i; fin_cases i <;> simp [eg, gam, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · rw [h1, half, skew]; congr 1; ring
    · obtain ⟨v, hv, h1⟩ := back t⁻¹ (inv_ne_zero ht) h
      refine make 1 ![1, 0, 1, 0] (fun h0 => by simpa using congrFun h0 0) ?_ v hv ?_
      · ext i; fin_cases i <;> simp [eg, gam, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
      · rw [h1, half, skew, inv_inv]; congr 1; ring

/-! ## The network at 167, flat and curved -/

/-- Any walk on the 15 places that takes every step the network at 167 has is alive. -/
theorem alive_of_steps {w : Walk (Fin 15)} (hw : ∀ i j, 0 < tab i j → 0 < w.P i j) : Alive w where
  joined f hf := by
    have e : ∀ i j, near i j → f i = f j := fun i j h => h.2.elim (fun h => hf i j (hw i j h)) fun h => (hf j i (hw j i h)).symm
    have r8 := e 8 4 (by decide); have r3 := e 3 4 (by decide); have r5 := e 5 4 (by decide)
    have r6 := (e 6 3 (by decide)).trans r3; have r7 := (e 7 8 (by decide)).trans r8; have r13 := (e 13 8 (by decide)).trans r8
    have r1 := (e 1 3 (by decide)).trans r3; have r10 := (e 10 5 (by decide)).trans r5; have r14 := (e 14 13 (by decide)).trans r13
    have r0 := (e 0 1 (by decide)).trans r1; have r2 := (e 2 1 (by decide)).trans r1; have r9 := (e 9 2 (by decide)).trans r2
    have r11 := (e 11 2 (by decide)).trans r2; have r12 := (e 12 9 (by decide)).trans r9
    have all : ∀ i, f i = f 4 := fun i => by fin_cases i <;> first | assumption | rfl
    exact fun i j => (all i).trans (all j).symm
  odd f hf := by
    have e : ∀ i j, near i j → f j = 0 → f i = 0 := fun i j h h0 => h.2.elim (fun h => by rw [hf i j (hw i j h), h0, neg_zero]) fun h => by
      have := hf j i (hw j i h); rw [h0] at this; linarith
    have r0 : f 0 = 0 := by have := hf 0 0 (hw 0 0 (by decide)); linarith
    have r1 := e 1 0 (by decide) r0; have r3 := e 3 1 (by decide) r1; have r2 := e 2 1 (by decide) r1; have r4 := e 4 3 (by decide) r3
    have r8 := e 8 4 (by decide) r4; have r5 := e 5 4 (by decide) r4; have r6 := e 6 3 (by decide) r3; have r7 := e 7 8 (by decide) r8; have r13 := e 13 8 (by decide) r8
    have r10 := e 10 5 (by decide) r5; have r14 := e 14 13 (by decide) r13; have r9 := e 9 2 (by decide) r2; have r11 := e 11 2 (by decide) r2; have r12 := e 12 9 (by decide) r9
    funext i; fin_cases i <;> assumption

variable {h : ℝ} (h0 : 0 < h) (h1 : h < 1)

/-- **The Ricci flow never cuts a bond in finitely many steps**, so the network at 167 is alive at every step of it. -/
theorem flow_alive (n : ℕ) : Alive (flow level167_two h h0 h1 n) := by
  refine alive_of_steps fun i j hij => ?_
  obtain ⟨hs, hP⟩ := flow_eq_weight level167_two h0 h1 n i
  rw [hP]
  refine div_pos (mul_pos (by exact_mod_cast hij) (Finset.prod_pos fun m _ => ?_)) hs
  exact one_sub_pos (hop_nonneg _) _ h0 h1 i j

/-- **Only light is massless, however the network curves.** Let the network at 167 make any number `n` of steps of its own Ricci flow. The one operator has a wave of a real momentum with nothing left exactly when it is light: at rest, and the same at every place of the network. -/
theorem light_through_flow (n : ℕ) (k : Fin 4 → ℝ) {u : Matrix (Fin 4) (Fin 15) ℂ} (hu : u ≠ 0) :
    (∀ x, oneWilson (flow level167_two h h0 h1 n) (fun y => wave (phase4 k) y • u) x = 0) ↔ ((∀ μ, Real.cos (k μ) = 1) ∨ ∀ μ, Real.cos (k μ) = -1) ∧ ∀ s i j, u s i = u s j :=
  only_light (flow_alive h0 h1 n) k hu

/-- **And every other wave of the network stays in the window**: its bare mass `3 − λ` lies between 0 and `6 = 2r`, both left out, at every step of the flow. -/
theorem window_through_flow (n : ℕ) {f : Fin 15 → ℝ} (hf : ¬ ∀ i j, f i = f j) {l : ℝ} (hl : ∀ i, 3 * ∑ j, (flow level167_two h h0 h1 n).P i j * f j = l * f i) : 0 < 3 - l ∧ 3 - l < 6 := by
  have f0 : f ≠ 0 := fun h => hf fun i j => by rw [h]; rfl
  obtain ⟨a, b, c⟩ := wave_range (flow_alive h0 h1 n) f0 (μ := l / 3) fun i => by have := hl i; linarith
  have : l / 3 ≠ 1 := fun h => hf (c h)
  have := lt_of_le_of_ne b this
  constructor <;> linarith

/-- A wave of a network that is not multiplied by 3 is at right angles to light. -/
theorem off_light (w : Walk ι) {f : ι → ℝ} {l : ℝ} (l3 : l ≠ 3) (hl : ∀ i, 3 * ∑ j, w.P i j * f j = l * f i) : ∑ i, w.π i * f i = 0 := by
  have a : ∑ i, w.π i * (∑ j, w.P i j * f j) = ∑ i, w.π i * f i := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have b : ∀ i, w.π i * (w.P i j * f j) = w.P j i * (w.π j * f j) := fun i => by linear_combination f j * w.balance i j
    rw [Finset.sum_congr rfl fun i _ => b i, ← Finset.sum_mul, w.ward, one_mul]
  have b : 3 * ∑ i, w.π i * (∑ j, w.P i j * f j) = l * ∑ i, w.π i * f i := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by linear_combination w.π i * hl i
  have d : (l - 3) * ∑ i, w.π i * f i = 0 := by rw [a] at b; linarith
  exact (mul_eq_zero.1 d).resolve_left (sub_ne_zero.2 l3)

/-- **The zeros of the zeta determinant of a network with Ramanujan's bound**: `1` and `½`, or of the size `1/√2`. -/
theorem zeta_circle {ι : Type*} [Fintype ι] [DecidableEq ι] {w : Walk ι} (hR : ∀ (f : ι → ℝ) (l : ℝ), f ≠ 0 → l ≠ 3 → ∑ i, w.π i * f i = 0 → (∀ i, 3 * ∑ j, w.P i j * f j = l * f i) → l ^ 2 ≤ 8) {t : ℂ} (ht : zetaDet w t = 0) :
    t = 1 ∨ t = 1 / 2 ∨ ‖t‖ = 1 / Real.sqrt 2 := by
  obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ht
  rw [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at e
  have t0 : t ≠ 0 := fun h => hv (by rw [h] at e; simpa using e)
  set m : ℂ := t⁻¹ + 2 * t with hm
  have e1 : stepC w *ᵥ v = m • v := by
    have h2 : t • (stepC w *ᵥ v) = (1 + 2 * t ^ 2) • v := sub_eq_zero.1 (by rw [← neg_eq_zero, ← e]; module)
    have h3 := congrArg (t⁻¹ • ·) h2
    simp only [smul_smul, inv_mul_cancel₀ t0, one_smul] at h3
    rw [h3]; congr 1; rw [hm]; field_simp
  -- the value is real
  set u : Matrix (Fin 4) ι ℂ := Matrix.of fun _ i => v i with hu
  have ou : own w u = (3 - m) • u := by
    rw [own_step]; ext s i
    have := congrFun e1 i
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul]
    congr 1
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at this
    rw [Matrix.mul_apply, ← show m * v i = m * u s i from rfl, ← this]
    exact Finset.sum_congr rfl fun j _ => by rw [Matrix.transpose_apply, mul_comm]; rfl
  have u0 : u ≠ 0 := fun h => hv (funext fun i => congrFun (congrFun h 0) i)
  have sym := own_symm w u u
  have l1 : onNet w ((3 - m) • u) u = star (3 - m) * onNet w u u := by
    simp only [onNet, Matrix.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring
  have l2 : onNet w u ((3 - m) • u) = (3 - m) * onNet w u u := by
    simp only [onNet, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring
  have n0 : onNet w u u ≠ 0 := fun h => u0 (mass_zero w (le_of_eq (by rw [onNet_self] at h; exact_mod_cast h)))
  rw [ou, l1, l2] at sym
  have im0 : m.im = 0 := by
    have := congrArg Complex.im (mul_right_cancel₀ n0 sym)
    simp at this; linarith
  have mr : m = (m.re : ℂ) := Complex.ext rfl (by rw [im0]; simp)
  have quad : ((2 : ℝ) : ℂ) * t ^ 2 - (m.re : ℂ) * t + 1 = 0 := by rw [← mr, hm]; push_cast; field_simp; ring
  by_cases l3 : m.re = 3
  · have : (1 - t) * (1 - 2 * t) = 0 := by rw [l3] at quad; push_cast at quad; linear_combination quad
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (sub_eq_zero.1 h).symm
    · right; left; linear_combination (-1 / 2 : ℂ) * h
  · right; right
    have row : ∀ i, ((3 : ℝ) : ℂ) * ∑ j, (w.P i j : ℂ) * v j = (m.re : ℂ) * v i := fun i => by
      have := congrFun e1 i
      rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mr] at this
      rw [← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [stepC, Matrix.of_apply]; push_cast; ring
    have hR' : ∀ (f : ι → ℝ), f ≠ 0 → (∀ i, 3 * ∑ j, w.P i j * f j = m.re * f i) → m.re ^ 2 ≤ 8 := fun f f0 hf => hR f _ f0 l3 (off_light w l3 hf) hf
    have bound : m.re ^ 2 ≤ 8 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
      by_cases hr : (v i).re = 0
      · refine hR' (fun j => (v j).im) (Function.ne_iff.2 ⟨i, fun h => hi (Complex.ext hr h)⟩) fun i => ?_
        have := congrArg Complex.im (row i)
        rwa [Complex.im_ofReal_mul, Complex.im_sum, Complex.im_ofReal_mul, Finset.sum_congr rfl fun j _ => Complex.im_ofReal_mul (w.P i j) (v j)] at this
      · refine hR' (fun j => (v j).re) (Function.ne_iff.2 ⟨i, hr⟩) fun i => ?_
        have := congrArg Complex.re (row i)
        rwa [Complex.re_ofReal_mul, Complex.re_sum, Complex.re_ofReal_mul, Finset.sum_congr rfl fun j _ => Complex.re_ofReal_mul (w.P i j) (v j)] at this
    exact RH.Thesis.Ihara.cuspidal_on_critical_circle_vendored 2 (by norm_num) m.re (by linarith) t quad

/-- **At 167 every wave but light shrinks by the same `1/√2` in a step of time**, before the flow. This is Ramanujan's bound at 2: the zeros of `det(1 − tB + 2t²)` are `1` and `½`, which are light, and others that all have the size `1/√2`. -/
theorem zeta_167 {t : ℂ} (ht : zetaDet walk2 t = 0) : t = 1 ∨ t = 1 / 2 ∨ ‖t‖ = 1 / Real.sqrt 2 := by
  refine zeta_circle (fun f l f0 l3 _ hl => ?_) ht
  have q : (Matrix.of fun i j => (tab i j : ℤ)) = RH.Thesis.Ramanujan167.brandt167 := by decide +kernel
  have B : ∀ i j, 3 * walk2.P i j = RH.Thesis.RicciBrandt167.Bℝ i j := fun i j => by
    have q' : (tab i j : ℤ) = RH.Thesis.Ramanujan167.brandt167 i j := congrFun (congrFun q i) j
    rw [walk2_P, show RH.Thesis.RicciBrandt167.Bℝ i j = ((RH.Thesis.Ramanujan167.brandt167 i j : ℤ) : ℝ) from rfl, ← q']; push_cast; ring
  have r := RH.Thesis.RicciBrandt167.concrete_ramanujan_eigen_vendored f l (funext fun i => by
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← hl i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← B]; ring) f0 l3
  have := mul_self_le_mul_self (abs_nonneg _) r
  rw [abs_mul_abs_self] at this
  have s2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith

/-- **So the one operator at rest**, on a network whose zeta determinant has its zeros on the circle: a wave that changes by `t` in a step of time has `t` one of `1`, `½` and `2`, the values of light, or `t` has the size `1/√2` or `√2`. -/
theorem rest_circle [DecidableEq ι] {w : Walk ι} (hz : ∀ t, zetaDet w t = 0 → t = 1 ∨ t = 1 / 2 ∨ ‖t‖ = 1 / Real.sqrt 2) {t : ℂ} (ht : t ≠ 0)
    (h : ∃ u : Matrix (Fin 4) ι ℂ, u ≠ 0 ∧ ∀ x, oneWilson w (fun y => wave (rest t) y • u) x = 0) : (t = 1 ∨ t = 1 / 2 ∨ t = 2) ∨ ‖t‖ = 1 / Real.sqrt 2 ∨ ‖t‖ = Real.sqrt 2 := by
  rcases (rest_is_zeta w ht).1 h with h | h <;> rcases hz _ h with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inl (inv_eq_one.1 h))
  · refine Or.inl (Or.inr (Or.inr ?_)); rw [← inv_inv t, h]; norm_num
  · refine Or.inr (Or.inr ?_); rw [norm_inv, one_div] at h; exact inv_injective h

/-- At 167, before the flow. -/
theorem rest_167 {t : ℂ} (ht : t ≠ 0) (h : ∃ u : Matrix (Fin 4) (Fin 15) ℂ, u ≠ 0 ∧ ∀ x, oneWilson walk2 (fun y => wave (rest t) y • u) x = 0) :
    (t = 1 ∨ t = 1 / 2 ∨ t = 2) ∨ ‖t‖ = 1 / Real.sqrt 2 ∨ ‖t‖ = Real.sqrt 2 := rest_circle (fun _ => zeta_167) ht h

/-- **Every step has such an operator.** Take Wilson's `r = (q + 1)/(q − 1)` and the network's term `(q + 1) − B` with `1/(q − 1)` before it. At rest one hand of time is then `−t⁻¹(1 − λt + qt²)/(q − 1)` and the other the same in `t⁻¹`, the zeta pencil of a network with `q + 1` ways from each place; and the largest value that its term can have, `2(q + 1)/(q − 1)`, is the end `2r` of the window. At `q = 2` this is `r = 3` with the factor 1, the note's case and `oneWilson`. -/
theorem every_step {q : ℝ} (hq : q ≠ 1) (l : ℂ) {t : ℂ} (ht : t ≠ 0) : 2 * ((q + 1) / (q - 1)) = 1 / (q - 1) * (2 * (q + 1)) ∧
    ((q + 1) / (q - 1) : ℂ) * (1 - half t) - skew t - 1 / (q - 1) * (q + 1 - l) = -(1 / (q - 1)) * t⁻¹ * (1 - l * t + q * t ^ 2) ∧
    ((q + 1) / (q - 1) : ℂ) * (1 - half t) + skew t - 1 / (q - 1) * (q + 1 - l) = -(1 / (q - 1)) * t * (1 - l * t⁻¹ + q * t⁻¹ ^ 2) := by
  have h1 : q - 1 ≠ 0 := sub_ne_zero.2 hq
  have h2 : (q : ℂ) - 1 ≠ 0 := by exact_mod_cast h1
  refine ⟨by ring, ?_, ?_⟩ <;> rw [half, skew] <;> field_simp <;> ring

end RH.ThesisDirac
