import Vendor.Whole.Dec26.JitterbugPhase.JitterbugPhase
import Vendor.Whole.Dec26.GrassmannCluster.Triality
import Vendor.Whole.Dec26.RunningElectron.LightTorus

/-!
# The bottom rung: the jitterbug's phase on `Gr(3, 6)` is light's U(1)

Tom, 2026-12-26: "and shouldn't we be building this up from teh grassmanian up the ladder".

The first rung of the ladder is `Gr(3, 6)`, of type `D₄` (`RH.GrassmannCluster`). The jitterbug's cell is a point of it that turns by a phase (`JitterbugPhase.lean`); light's torus is a sum over a U(1) (`RH.RunningElectron.light`).

* **`overlap`**: the overlap of two cells is `3/2 + 3/2 cos ϑ`, `ϑ` the difference of their phases, one half for each of the three axes.
* **`glue_is_wilson`**: so cells glued by their overlap, with the strength `K`, have Wilson's weight for light, `e^{b cos ϑ}` with `b = 3K/2`. **`passes_on`**: a wave of charge `n` in the phase goes from cell to cell with the factor of light's plaquette.
* **`ring_is_light`**: a ring of `N` cells is light's torus of area `t`, when `N/(3K) → t`.
* **`electron_on_rung`**, `magnets`: the electron is that ring over every length, closing after a turn `θ` of the jitterbug, and its magnet is `g = 2 − 4θ/π`: no turn is Dirac's `g = 2`, from the octahedron to the cuboctahedron is `g = 1`, a quarter turn is `g = 0`.
* **`turn_is_triality`**: turning the cell by a third about `(1, 1, 1)` is the shift by two of the six columns, which is the triality of `D₄` and Lisi's on `E₈` (`lisi_tri_eq_rot2`). `phase_keeps_triality`: at every phase.
* **`star_of_cell`**: on the `D₄` star the cell has the centre `1 + t³` and three equal legs `−2t`; `X_of_cell`: the centre's partner is the legs' product.

**What it teaches.** Light's U(1) does not have to be added to the Grassmannian: it is the phase the jitterbug turns by, and the glue of the tree's sheets, the overlap, is already Wilson's weight. The electron's magnet is how far the cell has turned when the ring closes. The phase
is the part of `Gr(3, 6)` that triality leaves alone, one leg for all three: `D₄` folded by triality.

**Triviality check.** Any circle glued by a cosine gives light's torus; what is proved is that this circle, the jitterbug's, with the overlap of projectors that the tree uses elsewhere, has the pure cosine and nothing else, because its three angles are equal (`turn_turn`). The sum
over charges with the factors `plaquette n b` is the partition function of the ring by Fourier's series; `passes_on` is the factor, the sum is put in. With `b = 1/e²` the strength is `K = 1/(6πα)`, `7.27` at the measured `α`: a number to be explained, not explained here.

What is not here: the rungs above, `Gr(3, 7)` of type `E₆` and `Gr(3, 8)` of type `E₈`, which is two `Gr(3, 6)` and a seam (`Seam.lean`) and so has two such phases; why the cells should be glued with one strength and not another. `axes_add`: the three axes have a phase each, they add and do not mix, so light's
phase is three times as strong as one; what could select the strength is in `RH.RunningElectron.meeting_selects`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.JitterbugPhase

open Matrix Real Filter Topology RH.GrassmannCluster RH.RunningElectron RH.WilsonBessel

/-! ## Two cells glued -/

/-- **The overlap of two cells on `Gr(3, 6)`** is a cosine of twice the turn between them, one half for each of the three axes. -/
theorem overlap (θ η : ℝ) : (proj θ * proj η).trace = 3 / 2 + 3 / 2 * cos (2 * θ - 2 * η) := by
  have h : proj θ * proj η = (1 / 4 : ℝ) • ((turn θ)ᵀ * (turn θ * (turn η)ᵀ) * turn η) := by
    rw [proj, proj, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    · norm_num
    · simp only [Matrix.mul_assoc]
  rw [h, turn_turn, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul, trace_smul, trace_mul_comm, turn_turn, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
    show 2 * θ - 2 * η = 2 * (θ - η) by ring, cos_two_mul, ← cos_neg (η - θ), neg_sub]
  push_cast; ring

/-- **Glue the cells by their overlap and it is Wilson's weight for light**: `e^{K · overlap} = e^{3K/2} e^{b cos ϑ}`, `b = 3K/2`, `ϑ` the difference of the two phases. -/
theorem glue_is_wilson (K θ η : ℝ) : exp (K * (proj θ * proj η).trace) = exp (3 * K / 2) * exp (3 * K / 2 * cos (2 * θ - 2 * η)) := by
  rw [overlap, ← exp_add]; congr 1; ring

/-- **What a cell passes on**: the wave of charge `n` in the phase goes from a cell to the next with the factor of light's plaquette. -/
theorem passes_on (n : ℕ) {b : ℝ} (hb : 0 < b) (ψ : ℝ) :
    (∫ u in (-π)..π, exp (b * cos (u - ψ)) * cos (n * u)) / (∫ u in (-π)..π, exp (b * cos (u - ψ))) = plaquette n b * cos (n * ψ) := by
  have even : ∀ f : ℝ → ℝ, Continuous f → (∀ x, f (-x) = f x) → ∫ u in (-π)..π, f u = 2 * ∫ u in (0 : ℝ)..π, f u := fun f hf he => by
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := π) f
    rw [neg_zero] at h1
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-π) 0) (hf.intervalIntegrable 0 π), ← h1, intervalIntegral.integral_congr fun x _ => he x]
    ring
  have odd : ∀ f : ℝ → ℝ, Continuous f → (∀ x, f (-x) = -f x) → ∫ u in (-π)..π, f u = 0 := fun f hf ho => by
    have h1 := intervalIntegral.integral_comp_neg (a := -π) (b := π) f
    rw [neg_neg, intervalIntegral.integral_congr fun x _ => ho x, intervalIntegral.integral_neg] at h1
    linarith
  have key : ∀ m : ℕ, ∫ u in (-π)..π, exp (b * cos (u - ψ)) * cos (m * u) = 2 * bJ m b * cos (m * ψ) := fun m => by
    have hper : Function.Periodic (fun u : ℝ => exp (b * cos u) * cos (m * (u + ψ))) (2 * π) := fun u => by
      show exp (b * cos (u + 2 * π)) * cos (m * (u + 2 * π + ψ)) = _
      rw [cos_add_two_pi, show (m : ℝ) * (u + 2 * π + ψ) = m * (u + ψ) + m * (2 * π) by ring, cos_add_nat_mul_two_pi]
    have h1 := intervalIntegral.integral_comp_sub_right (a := -π) (b := π) (fun u : ℝ => exp (b * cos u) * cos (m * (u + ψ))) ψ
    simp only [sub_add_cancel] at h1
    have h2 := hper.intervalIntegral_add_eq (-π - ψ) (-π)
    rw [show -π - ψ + 2 * π = π - ψ by ring, show -π + 2 * π = π by ring] at h2
    rw [h1, h2]
    have h3 : (fun u : ℝ => exp (b * cos u) * cos (m * (u + ψ))) = fun u => exp (b * cos u) * cos (m * u) * cos (m * ψ) - exp (b * cos u) * sin (m * u) * sin (m * ψ) := by
      funext u; rw [mul_add, cos_add]; ring
    rw [h3, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, even _ (by fun_prop) (fun x => by rw [cos_neg, mul_neg, cos_neg]), odd (fun u => exp (b * cos u) * sin (m * u)) (by fun_prop) (fun x => by rw [cos_neg, mul_neg, sin_neg, mul_neg]), bJ]
    ring
  have h0 := key 0
  simp only [Nat.cast_zero, zero_mul, cos_zero, mul_one] at h0
  rw [key n, h0, plaquette]
  have := (bJ_pos 0 hb).ne'
  field_simp

/-- **A ring of cells is light's torus**: `N` jitterbugging cells glued by their overlap with the strength `K`, when `N/(3K) → t`, give light's torus of area `t`. -/
theorem ring_is_light {ι : Type*} {l : Filter ι} {K : ι → ℝ} {N : ι → ℕ} {t : ℝ} (ht : 0 < t) (hK : Tendsto K l atTop) (hN : Tendsto (fun i => (N i : ℝ) / (3 * K i)) l (𝓝 t)) :
    Tendsto (fun i => 1 + 2 * ∑' k : ℕ, plaquette (k + 1) (3 * K i / 2) ^ N i) l (𝓝 (light 0 t)) := by
  refine lattice_light ht ((hK.const_mul_atTop (show (0 : ℝ) < 3 / 2 by norm_num)).congr fun i => by ring) (hN.congr fun i => ?_)
  rw [show 2 * (3 * K i / 2) = 3 * K i by ring]

/-! ## Three phases -/

/-- The cell with a phase of its own for each of its three axes in space. -/
def turn3 (θ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 6) ℝ := diagonal (fun i => cos (θ i)) * A + diagonal (fun i => sin (θ i)) * B

def proj3 (θ : Fin 3 → ℝ) : Matrix (Fin 6) (Fin 6) ℝ := (1 / 2 : ℝ) • ((turn3 θ)ᵀ * turn3 θ)

theorem turn3_turn3 (θ η : Fin 3 → ℝ) : turn3 θ * (turn3 η)ᵀ = diagonal fun i => 2 * cos (θ i - η i) := by
  have h : turn3 θ * (turn3 η)ᵀ = diagonal (fun i => cos (θ i)) * (A * Aᵀ) * diagonal (fun i => cos (η i)) + diagonal (fun i => cos (θ i)) * (A * Bᵀ) * diagonal (fun i => sin (η i)) +
      (diagonal (fun i => sin (θ i)) * (B * Aᵀ) * diagonal (fun i => cos (η i)) + diagonal (fun i => sin (θ i)) * (B * Bᵀ) * diagonal (fun i => sin (η i))) := by
    rw [turn3, turn3, transpose_add, transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.mul_assoc]
  rw [h, AA, AB, BA, BB]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [cos_sub]; ring
  · simp [hij]

/-- **The three axes add, and do not mix**: the overlap of two cells is one half of a cosine for each axis. So the strength of light's phase, which turns all three together, is three times that of one. -/
theorem axes_add (θ η : Fin 3 → ℝ) : (proj3 θ * proj3 η).trace = 3 / 2 + 1 / 2 * ∑ i, cos (2 * θ i - 2 * η i) := by
  have h : (proj3 θ * proj3 η).trace = 1 / 4 * ((turn3 θ * (turn3 η)ᵀ) * (turn3 η * (turn3 θ)ᵀ)).trace := by
    rw [proj3, proj3, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul, show (turn3 θ)ᵀ * turn3 θ * ((turn3 η)ᵀ * turn3 η) = (turn3 θ)ᵀ * (turn3 θ * (turn3 η)ᵀ * turn3 η) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]; norm_num
  rw [h, turn3_turn3, turn3_turn3, diagonal_mul_diagonal, trace_diagonal]
  have e : ∀ i, 2 * cos (θ i - η i) * (2 * cos (η i - θ i)) = 2 + 2 * cos (2 * θ i - 2 * η i) := fun i => by
    rw [show 2 * θ i - 2 * η i = 2 * (θ i - η i) by ring, cos_two_mul, ← cos_neg (η i - θ i), neg_sub]; ring
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp; ring

/-! ## Triality -/

/-- **The cell's turn by a third is triality**, at every stage: turning the cell about `(1, 1, 1)` is the shift by two of the six columns of `Gr(3, 6)`. -/
theorem turn_is_triality (t : ℝ) : RH.Jitterbug.cyc * cell t = rot2 (cell t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [RH.Jitterbug.cyc, cell, A, B, rot2, sh, Matrix.mul_apply, Fin.sum_univ_succ]

/-- And so along the whole phase. -/
theorem phase_keeps_triality (θ : ℝ) : RH.Jitterbug.cyc * turn θ = rot2 (turn θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [RH.Jitterbug.cyc, turn, A, B, rot2, sh, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **On the `D₄` star the cell has three equal legs**: the centre is `1 + t³`, each leg `−2t`. -/
theorem star_of_cell (t : ℝ) : starVar (cell t) = ![1 + t ^ 3, -(2 * t), -(2 * t), -(2 * t)] := by
  funext i; fin_cases i <;> simp [starVar, pl, cell, A, B] <;> ring

/-- The centre's partner, the quadratic coordinate, is the product of the three legs, `−8t³`. -/
theorem X_of_cell (t : ℝ) : X (cell t) = -(8 * t ^ 3) := by simp [X, pl, cell, A, B]; ring

/-! ## The electron on the rung -/

/-- The electron's magnet that belongs to a turn `θ` of the cell. -/
def magnet (θ : ℝ) : ℝ := 2 - 4 * θ / π

theorem angle_magnet (θ : ℝ) : angle (magnet θ) = 2 * θ := by rw [angle, magnet]; field_simp; ring

/-- **The stages and the magnet**: no turn is Dirac's `g = 2`, the turn from the octahedron to the cuboctahedron is `g = 1`, a quarter turn, to the rest of the six dimensions, is `g = 0`. -/
theorem magnets : magnet 0 = 2 ∧ magnet (arctan 1) = 1 ∧ magnet (π / 2) = 0 := by
  refine ⟨by simp [magnet], ?_, ?_⟩
  · rw [arctan_one, magnet]; field_simp; norm_num
  · rw [magnet]; field_simp; norm_num

/-- **The electron is the ring of cells over every length**, the ring closing after a turn `θ` of the jitterbug: its magnet is `g = 2 − 4θ/π`. -/
theorem electron_on_rung {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π) {x : ℝ} (hx : 0 < x) :
    x * (cosh (magnet θ * x / 2) / sinh x) = (x / π) ^ 2 * ∫ a in Set.Ioi (0 : ℝ), exp (-(x / π) ^ 2 * a) * light (2 * θ) a := by
  have hg : |magnet θ| ≤ 2 := by
    have h2 : 4 * θ / π ≤ 4 := by rw [div_le_iff₀ pi_pos]; linarith
    have h3 : 0 ≤ 4 * θ / π := by positivity
    rw [abs_le, magnet]; constructor <;> linarith
  rw [electron_is_light hg hx, angle_magnet]

end RH.JitterbugPhase
