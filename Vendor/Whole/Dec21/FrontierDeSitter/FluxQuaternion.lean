import Vendor.Whole.Dec21.FrontierDeSitter.WallLattice
import Vendor.Whole.Dec14.CdBalance.CdGammaTwo
import Vendor.Whole.Dec18.TurokCmHartnollMp.SheetSwap

/-!
# The fluxes are the Hurwitz units, and the corner swap is Frobenius and Atkin–Lehner at 2

`RH.WallLattice` puts the energies of the vacuum of De Luca–Silverstein–Torroba (arXiv:2612.30255) on the lattice `E₈ ⊕ U`
of the eleven-dimensional billiard. Here the `E₈` part is read as quaternions and octonions.

**The fluxes.** The paper's quotient (eq. 2.17) reverses the directions `X, U, F, W` and `Y, V, F, W`, and reflects `Z`. It
keeps exactly eight four-forms, one leg from each pair `(X, U)`, `(Y, V)`, `(F, W)` and the leg `Z` (`kept_fluxes`,
`flux_walls`). On the four walls `1`, `i = U − X`, `j = V − Y`, `k = W − F` the eight are the Hurwitz units
`½(1 ± i ± j ± k)` (`flux_units`), and `i, j, k` are the paper's three shears (`shear_units`). So every flux is a `j = 0` corner,
`q² = q − 1` (`flux_corner`), and every shear is a `j = 1728` corner, `q² = −1` (`shear_corner`).

**One swap at the prime 2.** With `π = 1 + i`:
* exchanging the two members of each pair is `q ↦ q̄` (`swap_star`), the exchange of the two roots of `X² − tr(q) X + N(q)`
  (`sheet_swap`), the sheet swap of `RH.SheetSwap.turok_hecke`; on the cube of `RH.WallLattice.cube` the pairs are opposite
  corners, and their exchange takes each reference flux to the complementary word (`corner_words`);
* the permutation `Y → F → V → W → Y` of the directions is `q ↦ π q π⁻¹` (`cycle_conj`), the Atkin–Lehner element at the
  ramified prime 2;
* **on every Hurwitz quaternion both are Frobenius modulo `π`**: `q̄ ≡ q²` (`swap_frobenius`) and `π q π⁻¹ ≡ q²`
  (`atkinLehner_frobenius`), and the residue ring has the four elements `0, 1, ω, ω²` (`residues`, `residues_distinct`).
* The four fluxes of the reference energy are the four with residue `ω`; the other four have residue `ω²`
  (`reference_fluxes`, `flux_residue`).

**The quotient inside `E₈`.** A wall is kept by both glides exactly when its quaternion is Hurwitz (`glides_hurwitz`); every
other wall is in `π⁻¹` times the order (`wall_dual`). The inversion at the five-planes acts on a wall `w` by `(−1)^{(δ|w)}`,
with `δ` twice their tension (`inversion_null_root`), so on `E₈ = δ^⊥/δ` it is trivial and the reflection at the `E8` wall is
the product of the two glides (`wall_reflection`).

**The octavians.** `toOct` carries `δ^⊥/δ` onto the record's octavians (`oct_basis`, `oct_lattice`, `oct_kernel`, `oct_dot`), the
fluxes onto the eight units with real part `½` on the Hurwitz line (`flux_octavians`). Each of the three reflections keeps 112
of the 240 roots, and together they keep 48, of which 24 are the Hurwitz units (`glide_counts`).

**Curvature and flux.** The reflection in the stiffest direction exchanges curvature and sourced flux and fixes the
five-planes' null root (`stiff_swap`); on the coefficients that exchange is Turok's duality (`coefficient_swap`), and on the
two simple reflections of affine `SL₂` it is the Atkin–Lehner matrix (`atkinLehner_affine`).

Why it is here: it is the step from `ℍ` to `𝕆` of the ladder `RH.LadderSeam`, on the energies of `RH.ReferenceWell`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FluxQuaternion

open Real DesertOctavian.V172 RH.WallLattice RH.Connect.Octavians
open scoped Quaternion

/-! ## 1. The eight fluxes that the quotient keeps -/

/-- The legs of a flux among `X, Y, U, V, F, W, Z` (numbered `0, …, 6`): one from each pair, and `Z`. -/
def legs (e : Fin 3 → Bool) : Finset (Fin 7) :=
  {cond (e 0) 0 2, cond (e 1) 1 3, cond (e 2) 4 5, 6}

/-- **The quotient keeps exactly eight four-forms.** The glides reverse `{X, U, F, W}` and `{Y, V, F, W}`; the reflection of
`Z` also changes the sign of the three-form potential, so a flux needs the leg `Z`. -/
theorem kept_fluxes : ∀ S : Finset (Fin 7), S.card = 4 →
    ((2 ∣ (S ∩ {0, 2, 4, 5}).card ∧ 2 ∣ (S ∩ {1, 3, 4, 5}).card ∧ 6 ∈ S) ↔ ∃ e, S = legs e) := by
  decide +kernel

/-- The wall of the flux with legs `legs e`: 0 on the legs and 1 on the other directions. -/
def fluxWall (e : Fin 3 → Bool) : Fin 10 → ℤ :=
  ![1, 1, 1, cond (e 0) 0 1, cond (e 1) 0 1, cond (e 0) 1 0, cond (e 1) 1 0, cond (e 2) 0 1, cond (e 2) 1 0, 0]

/-- The wall vanishes exactly on the legs. -/
theorem fluxWall_legs : ∀ e (i : Fin 7), fluxWall e (i.natAdd 3) = 0 ↔ i ∈ legs e := by decide +kernel

/-- An integral wall over the rationals. -/
def cast (w : Fin 10 → ℤ) : Fin 10 → ℚ := fun i => (w i : ℚ)

/-- **Each is an energy wall**: `V²` times the energy density of the flux is `e^{−2⟨w, β⟩}`. -/
theorem flux_walls (e : Fin 3 → Bool) (b L : Fin 10 → ℝ) (hL : ∀ i, L i = exp (-b i)) :
    (∏ i, L i) ^ 2 * (1 / (L (cond (e 0) 3 5) * L (cond (e 1) 4 6) * L (cond (e 2) 7 8) * L 9)) ^ 2 =
      exp (-2 * on (cast (fluxWall e)) b) := by
  have hV : ∏ i, L i = exp (-(∑ i, b i)) := by
    simp only [hL, ← exp_sum, Finset.sum_neg_distrib]
  rw [hV]
  simp only [hL, one_div, ← exp_add, ← exp_neg, ← exp_nat_mul]
  congr 1
  simp only [on, cast, fluxWall, Fin.sum_univ_succ, Fin.sum_univ_zero]
  cases e 0 <;> cases e 1 <;> cases e 2 <;> simp <;> ring

/-! ## 2. The quaternion of a wall -/

/-- The wall `1`: a flux plus the flux with the three opposite legs. -/
def wR : Fin 10 → ℤ := ![2, 2, 2, 1, 1, 1, 1, 1, 1, 0]
/-- The walls of the three shears, `U − X`, `V − Y` and `W − F`. -/
def wI : Fin 10 → ℤ := ![0, 0, 0, -1, 0, 1, 0, 0, 0, 0]
def wJ : Fin 10 → ℤ := ![0, 0, 0, 0, -1, 0, 1, 0, 0, 0]
def wK : Fin 10 → ℤ := ![0, 0, 0, 0, 0, 0, 0, -1, 1, 0]

/-- The quaternion with the given components. -/
def quat (a b c d : ℚ) : Q := ⟨a, b, c, d⟩

@[simp] theorem quat_re (a b c d : ℚ) : (quat a b c d).re = a := rfl
@[simp] theorem quat_imI (a b c d : ℚ) : (quat a b c d).imI = b := rfl
@[simp] theorem quat_imJ (a b c d : ℚ) : (quat a b c d).imJ = c := rfl
@[simp] theorem quat_imK (a b c d : ℚ) : (quat a b c d).imK = d := rfl

/-- The quaternion of a wall: its components along the four orthogonal roots `1, i, j, k`. -/
def toQ (w : Fin 10 → ℚ) : Q :=
  quat (pair w (cast wR) / 2) (pair w (cast wI) / 2) (pair w (cast wJ) / 2) (pair w (cast wK) / 2)

@[simp] theorem toQ_re (w : Fin 10 → ℚ) : (toQ w).re = pair w (cast wR) / 2 := rfl
@[simp] theorem toQ_imI (w : Fin 10 → ℚ) : (toQ w).imI = pair w (cast wI) / 2 := rfl
@[simp] theorem toQ_imJ (w : Fin 10 → ℚ) : (toQ w).imJ = pair w (cast wJ) / 2 := rfl
@[simp] theorem toQ_imK (w : Fin 10 → ℚ) : (toQ w).imK = pair w (cast wK) / 2 := rfl

theorem toQ_of {w : Fin 10 → ℚ} {a b c d : ℚ} (h : pair w (cast wR) = a ∧ pair w (cast wI) = b ∧ pair w (cast wJ) = c ∧
    pair w (cast wK) = d) : toQ w = quat (a / 2) (b / 2) (c / 2) (d / 2) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl

/-- `1, i, j, k` are orthogonal roots, orthogonal to the five-planes' null root. -/
theorem frame_gram : (∀ i j : Fin 4, pair (cast (![wR, wI, wJ, wK] i)) (cast (![wR, wI, wJ, wK] j)) = if i = j then 2 else 0) ∧
    ∀ i : Fin 4, pair delta (cast (![wR, wI, wJ, wK] i)) = 0 := by
  decide +kernel

/-- The signs of a flux: `+` for the legs `X, Y, F`, `−` for `U, V, W`. -/
def signs (e : Fin 3 → Bool) : IVec := ![1, cond (e 0) 1 (-1), cond (e 1) 1 (-1), cond (e 2) 1 (-1)]

theorem flux_pairs : ∀ e, pair (cast (fluxWall e)) (cast wR) = signs e 0 ∧ pair (cast (fluxWall e)) (cast wI) = signs e 1 ∧
    pair (cast (fluxWall e)) (cast wJ) = signs e 2 ∧ pair (cast (fluxWall e)) (cast wK) = signs e 3 := by
  decide +kernel

/-- **The eight fluxes are the Hurwitz units `½(1 ± i ± j ± k)`.** -/
theorem flux_units (e : Fin 3 → Bool) : toQ (cast (fluxWall e)) = halfSignQ (signs e) ∧
    IsHurwitz (toQ (cast (fluxWall e))) ∧ Quaternion.normSq (toQ (cast (fluxWall e))) = 1 := by
  have h : toQ (cast (fluxWall e)) = halfSignQ (signs e) := by
    obtain ⟨h0, h1, h2, h3⟩ := flux_pairs e
    ext <;> simp [halfSignQ, h0, h1, h2, h3] <;> ring
  have hs : ∀ e i, signs e i = 1 ∨ signs e i = -1 := by decide
  rw [h]
  exact ⟨rfl, halfSignQ_isHurwitz _ (hs e), normSq_halfSignQ _ (hs e)⟩

/-- **The three shears are `i, j, k`**, and the sum of two opposite fluxes is `1`. -/
theorem shear_units : toQ (cast wR) = 1 ∧ toQ (cast wI) = quat 0 1 0 0 ∧ toQ (cast wJ) = quat 0 0 1 0 ∧
    toQ (cast wK) = quat 0 0 0 1 ∧ ∀ e i, fluxWall e i + fluxWall (fun a => !e a) i = wR i := by
  refine ⟨?_, ?_, ?_, ?_, by decide +kernel⟩
  · rw [toQ_of (a := 2) (b := 0) (c := 0) (d := 0) (by decide +kernel)]; ext <;> simp
  · rw [toQ_of (a := 0) (b := 2) (c := 0) (d := 0) (by decide +kernel)]; norm_num
  · rw [toQ_of (a := 0) (b := 0) (c := 2) (d := 0) (by decide +kernel)]; norm_num
  · rw [toQ_of (a := 0) (b := 0) (c := 0) (d := 2) (by decide +kernel)]; norm_num

/-- **Conjugation exchanges the two roots of the Hecke quadratic** `X² − tr(q) X + N(q)`. -/
theorem sheet_swap (q : Q) : q ^ 2 - (2 * q.re) • q + ((Quaternion.normSq q : ℚ) : Q) = 0 ∧
    (star q) ^ 2 - (2 * q.re) • star q + ((Quaternion.normSq q : ℚ) : Q) = 0 := by
  constructor <;> ext <;> simp [sq, Quaternion.normSq_def'] <;> ring

/-- **Every flux is a `j = 0` corner**: `q² = q − 1`, and the same for the opposite flux. -/
theorem flux_corner (e : Fin 3 → Bool) : toQ (cast (fluxWall e)) ^ 2 = toQ (cast (fluxWall e)) - 1 ∧
    star (toQ (cast (fluxWall e))) ^ 2 = star (toQ (cast (fluxWall e))) - 1 := by
  obtain ⟨h1, h2⟩ := sheet_swap (toQ (cast (fluxWall e)))
  have hr : 2 * (toQ (cast (fluxWall e))).re = 1 := by
    rw [toQ_re, (flux_pairs e).1]; simp [signs]
  rw [hr, (flux_units e).2.2, one_smul] at h1 h2
  rw [show ((1 : ℚ) : Q) = 1 by simp] at h1 h2
  exact ⟨sub_eq_zero.1 (by rw [← h1]; abel), sub_eq_zero.1 (by rw [← h2]; abel)⟩

/-- **Every shear is a `j = 1728` corner**: `q² = −1`. -/
theorem shear_corner : toQ (cast wI) ^ 2 = -1 ∧ toQ (cast wJ) ^ 2 = -1 ∧ toQ (cast wK) ^ 2 = -1 := by
  obtain ⟨-, h1, h2, h3, -⟩ := shear_units
  rw [h1, h2, h3]
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [sq]

/-! ## 3. The swap and the four-cycle on the directions -/

/-- The exchange of the two members of each pair: `X ↔ U`, `Y ↔ V`, `F ↔ W`. -/
def swap {R : Type*} (w : Fin 10 → R) : Fin 10 → R := ![w 0, w 1, w 2, w 5, w 6, w 3, w 4, w 8, w 7, w 9]

/-- The four-cycle of directions `Y → F → V → W → Y`. -/
def cycle {R : Type*} (w : Fin 10 → R) : Fin 10 → R := ![w 0, w 1, w 2, w 3, w 8, w 5, w 7, w 4, w 6, w 9]

/-- `1 + i`, the prime of the Hurwitz order above 2. -/
def oneI : Q := ⟨1, 1, 0, 0⟩

@[simp] theorem oneI_re : oneI.re = 1 := rfl
@[simp] theorem oneI_imI : oneI.imI = 1 := rfl
@[simp] theorem oneI_imJ : oneI.imJ = 0 := rfl
@[simp] theorem oneI_imK : oneI.imK = 0 := rfl

theorem oneI_ne : oneI ≠ 0 := fun h => by simpa using congrArg (·.re) h

/-- Both permutations preserve the pairing of walls. -/
theorem swap_isometry (v w : Fin 10 → ℚ) : pair (swap v) (swap w) = pair v w ∧ pair (cycle v) (cycle w) = pair v w := by
  constructor <;> simp [pair, swap, cycle, Fin.sum_univ_succ] <;> ring

/-- **The swap of the pairs is quaternion conjugation**, on every wall. -/
theorem swap_star (w : Fin 10 → ℚ) : toQ (swap w) = star (toQ w) := by
  ext <;> simp [pair, swap, cast, wR, wI, wJ, wK, Fin.sum_univ_succ] <;> ring

/-- **The four-cycle is conjugation by `1 + i`**, on every wall. -/
theorem cycle_conj (w : Fin 10 → ℚ) : toQ (cycle w) = oneI * toQ w * oneI⁻¹ := by
  have h : toQ (cycle w) * oneI = oneI * toQ w := by
    ext <;> simp [pair, cycle, cast, wR, wI, wJ, wK, Fin.sum_univ_succ] <;> ring
  rw [← h, mul_inv_cancel_right₀ oneI_ne]

/-- The swap sends each flux to the flux with the three opposite legs. -/
theorem swap_flux : ∀ e i, swap (fluxWall e) i = fluxWall (fun a => !e a) i := by decide +kernel

/-- **The corner swap on the code.** The exchange of opposite corners `x ↦ 7 − x` of the cube adds `a₀ + a₁ + a₂` to the word
of `(a, b)`. So it takes each of the four reference fluxes to its complement, and it fixes the two glides' sets of reversed
directions `{X, U, F, W}` and `{Y, V, F, W}`, which are words. -/
theorem corner_words :
    (∀ p x, RH.OpenAIERH.Tensor.rmWord p (Fin.rev x) = RH.OpenAIERH.Tensor.rmWord p x + (p.1 0 + p.1 1 + p.1 2)) ∧
      (∀ i, (affine i).1 0 + (affine i).1 1 + (affine i).1 2 = 1) ∧
      (∀ x, RH.OpenAIERH.Tensor.rmWord (![1, 1, 0], 0) x = if cube x ∈ ({3, 5, 7, 8} : Finset (Fin 10)) then 1 else 0) ∧
      ∀ x, RH.OpenAIERH.Tensor.rmWord (![1, 0, 1], 0) x = if cube x ∈ ({4, 6, 7, 8} : Finset (Fin 10)) then 1 else 0 := by
  decide +kernel

/-! ## 4. Both are Frobenius modulo `1 + i` -/

theorem two_dvd_iff (z : ℤ) : (2 : ℤ) ∣ z ↔ ((z : ZMod 2) = 0) := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; norm_num

/-- A Hurwitz quaternion is a multiple of `1 + i` exactly when its norm is even. -/
theorem mem_prime (c : IVec) : (∃ b, IsHurwitz b ∧ hurwitzEmbed c = oneI * b) ↔ (2 : ℤ) ∣ normForm c := by
  constructor
  · rintro ⟨b, ⟨d, rfl⟩, h⟩
    have h2 := congrArg Quaternion.normSq h
    rw [map_mul, normSq_hurwitzEmbed, normSq_hurwitzEmbed] at h2
    refine ⟨normForm d, ?_⟩
    have h3 : Quaternion.normSq oneI = 2 := by simp [Quaternion.normSq_def']; norm_num
    rw [h3] at h2
    exact_mod_cast h2
  · intro h
    obtain ⟨⟨m, hm⟩, n, hn⟩ := (RH.CdBalance.two_dvd_normForm_iff c).1 h
    refine ⟨hurwitzEmbed ![n + m, n - c 0, c 2 + m, -c 2], ⟨_, rfl⟩, ?_⟩
    have hm' : (c 3 : ℚ) = 2 * m := by exact_mod_cast hm
    have hn' : (c 0 : ℚ) + c 1 + c 2 = 2 * n := by exact_mod_cast hn
    ext <;> simp [hm'] <;> linarith

/-- Subtraction in the coordinates of the order. -/
theorem embed_sub (c d : IVec) : hurwitzEmbed (c - d) = hurwitzEmbed c - hurwitzEmbed d := by
  ext <;> simp <;> ring

/-- **The swap is Frobenius at 2**: `q̄ ≡ q²` modulo `1 + i`, for every Hurwitz quaternion. -/
theorem swap_frobenius {a : Q} (ha : IsHurwitz a) : ∃ b, IsHurwitz b ∧ star a = a ^ 2 + oneI * b := by
  obtain ⟨c, rfl⟩ := ha
  have h1 : hurwitzEmbed ![c 0 + c 3, -c 1, -c 2, -c 3] = star (hurwitzEmbed c) := by ext <;> simp <;> ring
  have h2 : (2 : ℤ) ∣ normForm (![c 0 + c 3, -c 1, -c 2, -c 3] - hurwitzMul c c) := by
    have key : ∀ x y z t : ZMod 2,
        (-t - (x * t - y * t - 2 * y * z + z * t + 2 * z * y + t * t + t * x + t * y - t * z) = 0) ∧
        ((x + t - (x * x - y * y + y * z - z * t - z * y - z * z - t * t - t * y)) +
          (-y - (x * y + y * t + y * x + y * z - z * t - z * y + t * z)) +
          (-z - (x * z + y * t + y * z + z * x - z * y - t * y + t * z)) = 0) := by decide
    rw [RH.CdBalance.two_dvd_normForm_iff, two_dvd_iff, two_dvd_iff]
    simpa [hurwitzMul] using key (c 0) (c 1) (c 2) (c 3)
  obtain ⟨b, hb, h⟩ := (mem_prime _).2 h2
  refine ⟨b, hb, ?_⟩
  rw [← h, embed_sub, h1, hurwitzEmbed_mul, sq]
  abel

/-- **Atkin–Lehner is Frobenius at 2**: `(1 + i) q (1 + i)⁻¹ ≡ q²` modulo `1 + i`, for every Hurwitz quaternion. -/
theorem atkinLehner_frobenius {a : Q} (ha : IsHurwitz a) :
    ∃ b, IsHurwitz b ∧ oneI * a * oneI⁻¹ = a ^ 2 + oneI * b := by
  obtain ⟨c, rfl⟩ := ha
  have h1 : hurwitzEmbed ![c 0 - c 2, c 1 - c 2, -c 2 - c 3, 2 * c 2 + c 3] = oneI * hurwitzEmbed c * oneI⁻¹ := by
    have : hurwitzEmbed ![c 0 - c 2, c 1 - c 2, -c 2 - c 3, 2 * c 2 + c 3] * oneI = oneI * hurwitzEmbed c := by
      ext <;> simp <;> ring
    rw [← this, mul_inv_cancel_right₀ oneI_ne]
  have h2 : (2 : ℤ) ∣ normForm (![c 0 - c 2, c 1 - c 2, -c 2 - c 3, 2 * c 2 + c 3] - hurwitzMul c c) := by
    have key : ∀ x y z t : ZMod 2,
        (2 * z + t - (x * t - y * t - 2 * y * z + z * t + 2 * z * y + t * t + t * x + t * y - t * z) = 0) ∧
        ((x - z - (x * x - y * y + y * z - z * t - z * y - z * z - t * t - t * y)) +
          (y - z - (x * y + y * t + y * x + y * z - z * t - z * y + t * z)) +
          (-z - t - (x * z + y * t + y * z + z * x - z * y - t * y + t * z)) = 0) := by decide
    rw [RH.CdBalance.two_dvd_normForm_iff, two_dvd_iff, two_dvd_iff]
    simpa [hurwitzMul] using key (c 0) (c 1) (c 2) (c 3)
  obtain ⟨b, hb, h⟩ := (mem_prime _).2 h2
  refine ⟨b, hb, ?_⟩
  rw [← h, embed_sub, h1, hurwitzEmbed_mul, sq]
  abel

/-- Coordinates of the residues `0, 1, ω, ω²`, with `ω = ½(1 + i + j + k)`. -/
def rep : Fin 4 → IVec := ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, 1], ![-1, 0, 0, 1]]

/-- `ω² = ω − 1`, the last residue. -/
theorem rep_sq : hurwitzEmbed (rep 3) = hurwitzEmbed (rep 2) ^ 2 := by
  rw [sq]
  ext <;> simp [rep] <;> norm_num

/-- **The residue ring at `1 + i` has at most the four elements `0, 1, ω, ω²`**. -/
theorem residues {a : Q} (ha : IsHurwitz a) : ∃ r b, IsHurwitz b ∧ a = hurwitzEmbed (rep r) + oneI * b := by
  obtain ⟨c, rfl⟩ := ha
  have key : ∀ x y z t : ZMod 2, ∃ r : Fin 4, t - (rep r 3 : ZMod 2) = 0 ∧
      (x - (rep r 0 : ZMod 2)) + (y - (rep r 1 : ZMod 2)) + (z - (rep r 2 : ZMod 2)) = 0 := by decide
  obtain ⟨r, hr⟩ := key (c 0) (c 1) (c 2) (c 3)
  have h2 : (2 : ℤ) ∣ normForm (c - rep r) := by
    rw [RH.CdBalance.two_dvd_normForm_iff, two_dvd_iff, two_dvd_iff]
    simpa using hr
  obtain ⟨b, hb, h⟩ := (mem_prime _).2 h2
  refine ⟨r, b, hb, ?_⟩
  rw [← h, embed_sub]
  abel

/-- **and they are distinct**, so Frobenius exchanges `ω` and `ω²` and is not the identity. -/
theorem residues_distinct : ∀ r s, r ≠ s → ¬ ∃ b, IsHurwitz b ∧ hurwitzEmbed (rep r) - hurwitzEmbed (rep s) = oneI * b := by
  have key : ∀ r s : Fin 4, r ≠ s → ¬ (2 : ℤ) ∣ normForm (rep r - rep s) := by decide +kernel
  intro r s hrs h
  rw [← embed_sub] at h
  exact key r s hrs ((mem_prime _).1 h)

/-! ## 5. The four fluxes of the reference energy are one residue class -/

/-- The reference fluxes: `XYF`, `UVF`, `XVW`, `UYW`, an even number of legs among `U, V, W`. -/
def isRef (e : Fin 3 → Bool) : Bool := e 2 == (e 0 == e 1)

/-- **The four fluxes of the reference energy are the four with `isRef`**: sourced, `n₁`, `n₂` and `g`. -/
theorem reference_fluxes : (∀ i, wFlux i = cast (fluxWall ![false, false, true]) i) ∧
    (∀ i, wOne i = cast (fluxWall ![true, false, false]) i) ∧ (∀ i, wTwo i = cast (fluxWall ![false, true, false]) i) ∧
    (∀ i, wThree i = cast (fluxWall ![true, true, true]) i) ∧
    ∀ e, isRef e = true ↔ e = ![false, false, true] ∨ e = ![true, false, false] ∨ e = ![false, true, false] ∨
      e = ![true, true, true] := by
  decide +kernel

/-- The coordinates of a flux in the Hurwitz order. -/
def fluxC (e : Fin 3 → Bool) : IVec :=
  ![(1 - signs e 3) / 2, (signs e 1 - signs e 3) / 2, (signs e 2 - signs e 3) / 2, signs e 3]

theorem fluxC_spec (e : Fin 3 → Bool) : hurwitzEmbed (fluxC e) = toQ (cast (fluxWall e)) := by
  rw [(flux_units e).1]
  have h : ∀ e, 2 * fluxC e 0 + fluxC e 3 = signs e 0 ∧ 2 * fluxC e 1 + fluxC e 3 = signs e 1 ∧
      2 * fluxC e 2 + fluxC e 3 = signs e 2 ∧ fluxC e 3 = signs e 3 := by decide +kernel
  obtain ⟨h0, h1, h2, h3⟩ := h e
  have g0 : 2 * (fluxC e 0 : ℚ) + fluxC e 3 = signs e 0 := by exact_mod_cast h0
  have g1 : 2 * (fluxC e 1 : ℚ) + fluxC e 3 = signs e 1 := by exact_mod_cast h1
  have g2 : 2 * (fluxC e 2 : ℚ) + fluxC e 3 = signs e 2 := by exact_mod_cast h2
  have g3 : (fluxC e 3 : ℚ) = signs e 3 := by exact_mod_cast h3
  ext <;> simp [halfSignQ] <;> linarith

/-- **The reference fluxes are the residue `ω`, the other four the residue `ω²`**, so Frobenius at 2 carries the one set to
the other. -/
theorem flux_residue (e : Fin 3 → Bool) : ∃ b, IsHurwitz b ∧
    toQ (cast (fluxWall e)) = hurwitzEmbed (rep (cond (isRef e) 2 3)) + oneI * b := by
  have key : ∀ e, (2 : ℤ) ∣ normForm (fluxC e - rep (cond (isRef e) 2 3)) := by decide +kernel
  obtain ⟨b, hb, h⟩ := (mem_prime _).2 (key e)
  refine ⟨b, hb, ?_⟩
  rw [← h, embed_sub, fluxC_spec]
  abel

/-! ## 6. The quotient on the lattice of walls -/

section Lattice

variable (w : Fin 10 → ℤ) (k : ℤ) (hk : ∑ i, w i = 3 * k)
include hk

theorem sum_cast : ∑ i, (w i : ℚ) = 3 * k := by exact_mod_cast hk

theorem pair_R : pair (cast w) (cast wR) =
    ((2 * (w 0 + w 1 + w 2) + (w 3 + w 4 + w 5 + w 6 + w 7 + w 8) - 4 * k : ℤ) : ℚ) := by
  have h := sum_cast w k hk
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h
  simp [pair, cast, wR, Fin.sum_univ_succ] at h ⊢
  linear_combination (-4 / 3 : ℚ) * h

omit hk in
theorem pair_I : pair (cast w) (cast wI) = ((w 5 - w 3 : ℤ) : ℚ) := by
  simp [pair, cast, wI, Fin.sum_univ_succ]; ring

omit hk in
theorem pair_J : pair (cast w) (cast wJ) = ((w 6 - w 4 : ℤ) : ℚ) := by
  simp [pair, cast, wJ, Fin.sum_univ_succ]; ring

omit hk in
theorem pair_K : pair (cast w) (cast wK) = ((w 8 - w 7 : ℤ) : ℚ) := by
  simp [pair, cast, wK, Fin.sum_univ_succ]; ring

/-- **The glides keep a wall exactly when its quaternion is Hurwitz.** The glides act on the wall `w` by the signs of
`w_X + w_U + w_F + w_W` and `w_Y + w_V + w_F + w_W`. -/
theorem glides_hurwitz : (2 ∣ w 3 + w 5 + w 7 + w 8 ∧ 2 ∣ w 4 + w 6 + w 7 + w 8) ↔ IsHurwitz (toQ (cast w)) := by
  constructor
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    refine ⟨![w 0 + w 1 + w 2 + a + b - w 8 - 2 * k, a - w 3 - w 8, b - w 4 - w 8, w 8 - w 7], ?_⟩
    have ha' : (w 3 + w 5 + w 7 + w 8 : ℚ) = 2 * a := by exact_mod_cast ha
    have hb' : (w 4 + w 6 + w 7 + w 8 : ℚ) = 2 * b := by exact_mod_cast hb
    ext <;> simp [pair_R w k hk, pair_I w, pair_J w, pair_K w] <;> linarith
  · rintro ⟨c, hc⟩
    have h1 := congrArg (·.imI) hc
    have h2 := congrArg (·.imJ) hc
    have h3 := congrArg (·.imK) hc
    simp only [hurwitzEmbed_imI, hurwitzEmbed_imJ, hurwitzEmbed_imK, toQ_imI, toQ_imJ, toQ_imK, pair_I w,
      pair_J w, pair_K w] at h1 h2 h3
    have g3 : c 3 = w 8 - w 7 := by exact_mod_cast (by linarith : (c 3 : ℚ) = ((w 8 - w 7 : ℤ) : ℚ))
    have g1 : 2 * c 1 + c 3 = w 5 - w 3 := by
      exact_mod_cast (by push_cast at h1 ⊢; linarith : ((2 * c 1 + c 3 : ℤ) : ℚ) = ((w 5 - w 3 : ℤ) : ℚ))
    have g2 : 2 * c 2 + c 3 = w 6 - w 4 := by
      exact_mod_cast (by push_cast at h2 ⊢; linarith : ((2 * c 2 + c 3 : ℤ) : ℚ) = ((w 6 - w 4 : ℤ) : ℚ))
    constructor <;> omega

/-- **Every wall is in `(1 + i)⁻¹` times the order**: `(1 + i)` times its quaternion is Hurwitz. -/
theorem wall_dual : IsHurwitz (oneI * toQ (cast w)) := by
  refine ⟨![w 0 + w 1 + w 2 + w 3 + w 4 + w 7 - 2 * k, w 0 + w 1 + w 2 + w 5 + w 4 + w 7 - 2 * k, w 7 - w 8,
    w 6 - w 4 + w 8 - w 7], ?_⟩
  ext <;> simp [pair_R w k hk, pair_I w, pair_J w, pair_K w] <;> ring

/-- **The inversion at the five-planes acts by `(−1)^{(δ|w)}`**, with `δ` twice their tension. It reverses `X, Y, U, V, Z` and
the sign of the three-form potential, so it acts by the sign of `w_X + w_Y + w_U + w_V + w_Z` plus the level `k`. -/
theorem inversion_null_root : ∃ m : ℤ, pair (cast w) delta = m ∧ 2 ∣ (w 3 + w 4 + w 5 + w 6 + w 9 + k) - m := by
  refine ⟨2 * (w 0 + w 1 + w 2 + w 7 + w 8) + (w 3 + w 4 + w 5 + w 6 + w 9) - 5 * k, ?_, ?_⟩
  · have h := sum_cast w k hk
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at h
    simp [pair, cast, delta, Fin.sum_univ_succ] at h ⊢
    linear_combination (-5 / 3 : ℚ) * h
  · omega

/-- **On `E₈ = δ^⊥/δ` the reflection at the `E8` wall is the product of the two glides.** The reflection acts by the sign of
`w_Z` plus the level. -/
theorem wall_reflection (h : pair (cast w) delta = 0) :
    2 ∣ (w 9 + k) - ((w 3 + w 5 + w 7 + w 8) + (w 4 + w 6 + w 7 + w 8)) := by
  obtain ⟨m, hm, h2⟩ := inversion_null_root w k hk
  have : m = 0 := by rw [h] at hm; exact_mod_cast hm.symm
  omega

end Lattice

/-- The magnetic energies of the `E8` wall: the flux wall `1/(Z(XU)²)` is orthogonal to the quaternions, and the wall
`1/(Z(XY)²)` of the amplitude `b` is `½(i + j)`, in `(1 + i)⁻¹` times the order and not in the order. -/
theorem wall_modes : toQ wGauge = 0 ∧ toQ ![1, 1, 1, 0, 0, 1, 1, 1, 1, 1 / 2] = quat 0 (1 / 2) (1 / 2) 0 ∧
    IsHurwitz (oneI * quat 0 (1 / 2) (1 / 2) 0) ∧ ¬ IsHurwitz (quat 0 (1 / 2) (1 / 2) 0) := by
  refine ⟨?_, ?_, ⟨![-1, 0, 0, 1], ?_⟩, ?_⟩
  · rw [toQ_of (a := 0) (b := 0) (c := 0) (d := 0) (by decide +kernel)]; ext <;> simp
  · rw [toQ_of (a := 0) (b := 1) (c := 1) (d := 0) (by decide +kernel)]; norm_num
  · ext <;> simp <;> norm_num
  · rintro ⟨c, hc⟩
    have h1 := congrArg (·.imI) hc
    have h3 := congrArg (·.imK) hc
    simp only [hurwitzEmbed_imI, hurwitzEmbed_imK, quat_imI, quat_imK] at h1 h3
    have : 2 * c 1 = 1 := by exact_mod_cast (by linarith : (2 * c 1 : ℚ) = 1)
    omega

/-! ## 7. The octavians -/

/-- The pairing of two walls of the lattice, over the integers. -/
def pZ (a w : Fin 10 → ℤ) : ℤ := ∑ i, a i * w i - (∑ i, a i) / 3 * ((∑ i, w i) / 3)

/-- Four orthogonal roots orthogonal to `1, i, j, k` and to `δ`. -/
def rest : Fin 4 → Fin 10 → ℤ :=
  ![![0, 1, 1, 0, 0, 0, 0, 0, 0, 1], ![0, 1, -1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, 1, 0, 1, 0, 1, 1, 0],
    ![0, 1, 1, 0, 1, 0, 1, 1, 1, 0]]

/-- The octavian of a wall, in the record's doubled coordinates: `1, i, k, j` go to `x₀, x₁, x₆, x₇`. -/
def toOct (w : Fin 10 → ℤ) : Oct ℤ :=
  ⟨pZ wR w, pZ wI w, pZ (rest 0) w, pZ (rest 1) w, pZ (rest 2) w, pZ (rest 3) w, pZ wK w, pZ wJ w⟩

/-- Eight walls orthogonal to `δ`. -/
def octB : Fin 8 → Fin 10 → ℤ :=
  ![![-2, -2, -2, -1, -1, -1, -1, -1, -1, 0], ![0, 0, 0, 1, 0, -1, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, -1, -1],
    ![0, 0, -1, -1, 0, 0, 0, -1, 0, 0], ![0, 1, 1, 1, 0, 1, 0, 1, 1, 0], ![1, 0, 1, 0, 0, 0, 0, 0, 0, 1],
    ![0, 1, 1, 0, 1, 0, 1, 1, 1, 0], ![0, 0, -1, 0, 0, 0, -1, 0, -1, 0]]

/-- **Eight walls go to the record's simple roots**, with its Cartan matrix; `δ` goes to 0. -/
theorem oct_basis : (∀ i, toOct (octB i) = simpleRoots i ∧ pZ deltaZ (octB i) = 0) ∧
    Matrix.of (fun i j => pZ (octB i) (octB j)) = cartanE8 ∧ toOct deltaZ = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  decide +kernel

section Oct

variable {w : Fin 10 → ℤ} {k : ℤ} (hk : ∑ i, w i = 3 * k)
include hk

/-- The components of the octavian of a wall. -/
theorem toOct_eq : toOct w = ⟨2 * (w 0 + w 1 + w 2) + (w 3 + w 4 + w 5 + w 6 + w 7 + w 8) - 4 * k, w 5 - w 3,
    w 1 + w 2 + w 9 - k, w 1 - w 2, w 1 + w 2 + w 3 + w 5 + w 7 + w 8 - 2 * k, w 1 + w 2 + w 4 + w 6 + w 7 + w 8 - 2 * k,
    w 8 - w 7, w 6 - w 4⟩ := by
  have hl : (∑ i, w i) / 3 = k := by omega
  simp only [toOct, pZ, hl]
  ext <;> simp [wR, wI, wJ, wK, rest, Fin.sum_univ_succ] <;> ring

theorem pZ_delta : pZ deltaZ w = 2 * (w 0 + w 1 + w 2 + w 7 + w 8) + (w 3 + w 4 + w 5 + w 6 + w 9) - 5 * k := by
  have hl : (∑ i, w i) / 3 = k := by omega
  simp only [pZ, hl]
  simp [deltaZ, Fin.sum_univ_succ]
  ring

/-- **Every wall orthogonal to `δ` goes to an octavian.** -/
theorem oct_lattice (h : pZ deltaZ w = 0) : ∃ c, toOct w = fromCoords c := by
  rw [pZ_delta hk] at h
  have hs := hk
  simp [Fin.sum_univ_succ] at hs
  refine ⟨![(-2) * w 0 + (-3) * w 1 + (-2) * w 2 + (-1) * w 3 + (-1) * w 5 + (-2) * w 6 + (-2) * w 7 + (-1) * w 8 + (-1) * w 9 + (5) * k,
    (-1) * w 0 + (-2) * w 1 + (-1) * w 2 + (1) * w 4 + (-1) * w 5 + (-2) * w 6 + (-2) * w 7 + (-1) * w 9 + (3) * k,
    (-2) * w 0 + (-4) * w 1 + (-2) * w 2 + (-1) * w 3 + (1) * w 4 + (-1) * w 5 + (-3) * w 6 + (-3) * w 7 + (-1) * w 8 + (-2) * w 9 + (6) * k,
    (-2) * w 0 + (-4) * w 1 + (-2) * w 2 + (-1) * w 3 + (2) * w 4 + (-1) * w 5 + (-4) * w 6 + (-4) * w 7 + (-2) * w 9 + (6) * k,
    (-1) * w 0 + (-2) * w 1 + (2) * w 4 + (-3) * w 6 + (-2) * w 7 + (1) * w 8 + (-1) * w 9 + (2) * k,
    (-1) * w 1 + (1) * w 2 + (2) * w 4 + (-2) * w 6 + (-1) * w 7 + (1) * w 8,
    (1) * w 2 + (2) * w 4 + (-1) * w 6 + (1) * w 8 + (-1) * k,
    (1) * w 4 + (-1) * w 6], ?_⟩
  rw [toOct_eq hk]
  simp only [fromCoords, Oct.ofVec, simpleRoots, Oct.toVec, Fin.sum_univ_eight]
  ext <;> simp <;> omega

/-- **Only the multiples of `δ` go to 0**, so `δ^⊥/δ` is the lattice of octavians. -/
theorem oct_kernel (h : pZ deltaZ w = 0) (h0 : toOct w = ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) : ∀ j, w j = w 3 * deltaZ j := by
  rw [pZ_delta hk] at h
  rw [toOct_eq hk, Oct.mk.injEq] at h0
  have hs := hk
  simp [Fin.sum_univ_succ] at hs
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := h0
  intro j
  fin_cases j <;> simp [deltaZ] <;> omega

/-- **It is an isometry**: the dot product of the doubled octavians is twice the pairing of the walls. -/
theorem oct_dot {v : Fin 10 → ℤ} {l : ℤ} (hl : ∑ i, v i = 3 * l) (hw : pZ deltaZ w = 0) (hv : pZ deltaZ v = 0) :
    Oct.dot (toOct v) (toOct w) = 2 * pZ v w := by
  have h1 : (∑ i, w i) / 3 = k := by omega
  have h2 : (∑ i, v i) / 3 = l := by omega
  rw [pZ_delta hk] at hw
  rw [pZ_delta hl] at hv
  rw [toOct_eq hk, toOct_eq hl]
  simp only [pZ, h1, h2, Oct.dot]
  simp [Fin.sum_univ_succ] at hk hl ⊢
  have ew : w 9 = 3 * k - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8) := by linarith
  have ev : v 9 = 3 * l - (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8) := by linarith
  rw [ew] at hw ⊢
  rw [ev] at hv ⊢
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  linear_combination
    (-(-2 * v 0 - 4 * v 1 - 4 * v 2 - 3 * v 3 - 3 * v 4 - 3 * v 5 - 3 * v 6 - 2 * v 7 - 2 * v 8
      - (3 * l - (v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 + v 8)) + 9 * l)) * hw +
    (-(-2 * w 0 - 4 * w 1 - 4 * w 2 - 3 * w 3 - 3 * w 4 - 3 * w 5 - 3 * w 6 - 2 * w 7 - 2 * w 8
      - (3 * k - (w 0 + w 1 + w 2 + w 3 + w 4 + w 5 + w 6 + w 7 + w 8)) + 9 * k)) * hv

/-- The signs of the two glides on a wall are the parities of `x₁ + x₆` and `x₇ + x₆` of its octavian. -/
theorem glide_octavian : 2 ∣ (w 3 + w 5 + w 7 + w 8) - ((toOct w).x1 + (toOct w).x6) ∧
    2 ∣ (w 4 + w 6 + w 7 + w 8) - ((toOct w).x7 + (toOct w).x6) := by
  rw [toOct_eq hk]
  constructor <;> (simp; omega)

end Oct

/-- **The eight fluxes are the eight units with real part `½` on the Hurwitz line** of the record's 240 octavians, and the
curvature is minus the sourced flux. -/
theorem flux_octavians : (∀ e, toOct (fluxWall e) ∈ Omega) ∧
    (∀ u ∈ Omega, (RH.LadderSeam.rungHurwitz u = true ∧ u.x0 = 1) ↔ ∃ e, u = toOct (fluxWall e)) ∧
    toOct ![1, 1, 1, 0, 0, 1, 1, 2, 1, 1] = Oct.neg (toOct (fluxWall ![false, false, true])) := by
  decide +kernel

/-- **The quotient on the 240 roots**: each of the two glides keeps 112, the reflection at the `E8` wall (their product)
keeps 112, and together they keep 48: the 24 units on the Hurwitz line and 24 orthogonal to it. -/
theorem glide_counts : (Omega.filter fun u => (u.x1 + u.x6) % 2 == 0).length = 112 ∧
    (Omega.filter fun u => (u.x7 + u.x6) % 2 == 0).length = 112 ∧
    (Omega.filter fun u => (u.x1 + u.x7) % 2 == 0).length = 112 ∧
    (Omega.filter fun u => (u.x1 + u.x6) % 2 == 0 && (u.x7 + u.x6) % 2 == 0).length = 48 ∧
    (Omega.filter fun u => (u.x1 + u.x6) % 2 == 0 && (u.x7 + u.x6) % 2 == 0 && RH.LadderSeam.rungHurwitz u).length = 24 ∧
    (Omega.filter fun u => u.x0 == 0 && u.x1 == 0 && u.x6 == 0 && u.x7 == 0).length = 24 := by
  decide +kernel

/-! ## 8. The swap of curvature and sourced flux -/

/-- The reflection of `v` in `n`. -/
def reflect (n v : Fin 10 → ℚ) : Fin 10 → ℚ := fun i => v i - 2 * pair v n / pair n n * n i

/-- **The reflection in the stiffest direction exchanges curvature and sourced flux**, and fixes the five-planes' null root
and the three other fluxes. -/
theorem stiff_swap : (∀ i, reflect (fun j => wCurv j - wFlux j) wCurv i = wFlux i) ∧
    (∀ i, reflect (fun j => wCurv j - wFlux j) wFlux i = wCurv i) ∧
    (∀ i, reflect (fun j => wCurv j - wFlux j) delta i = delta i) ∧
    (∀ i, reflect (fun j => wCurv j - wFlux j) wOne i = wOne i) ∧
    (∀ i, reflect (fun j => wCurv j - wFlux j) wTwo i = wTwo i) ∧
    ∀ i, reflect (fun j => wCurv j - wFlux j) wThree i = wThree i := by
  decide +kernel

/-- On the coefficients of the potential the exchange of curvature `A` and flux `C` is Turok's duality `x ↦ 1/x`. -/
theorem coefficient_swap (A B C : ℝ) {x : ℝ} (hx : x ≠ 0) :
    RH.SheetSwap.turning C (B / 3) A x = x ^ 2 * RH.SheetSwap.turning A (B / 3) C (1 / x) :=
  RH.SheetSwap.duality hx

/-- **The Atkin–Lehner matrix exchanges the two simple reflections of affine `SL₂`** at a prime `p`, whose Cartan matrix
`(2, −2; −2, 2)` is the pairing of curvature and sourced flux (`RH.WallLattice.wall_gram`); its square is `p`. -/
theorem atkinLehner_affine {K : Type*} [Field K] {p : K} (hp : p ≠ 0) :
    (!![0, 1; p, 0] : Matrix (Fin 2) (Fin 2) K) * !![0, 1; -1, 0] = !![0, -p⁻¹; p, 0] * !![0, 1; p, 0] ∧
      (!![0, 1; p, 0] : Matrix (Fin 2) (Fin 2) K) * !![0, 1; p, 0] = !![p, 0; 0, p] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hp]

end RH.FluxQuaternion
