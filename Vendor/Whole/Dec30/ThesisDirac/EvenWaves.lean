import Vendor.Whole.Dec30.ThesisDirac.ColourMass

/-!
# The thesis's place for the mass: the steps between the golden plane and the even waves

Tom, 2026-12-30: "Look for the mass in §10.2.2's steps between the golden plane and the even waves"; "so prove it and right it up in the page please". Eighth file of the folder.

**The thesis**, §10.2.2: cut the 15 cells into the 2 waves that are odd under Frobenius and the 13 that are even. The blocks between them, `26 + 26 = 52` numbers, "carry the cross-AL coupling — the Yukawa-mass mixing that connects the bosonic vacuum to the fermionic matter". Its caveat: of the step's three colour parts only the
green one keeps the two planes; with red and blue the cut loses something, and what is lost is to be the mass mixing.

**What the tree had**, used by name: the golden plane with Dirac's matrices on it, `γ⁰ = X` and `γ⁵ = Z` (`GoldenDirac.lean`), steps weighted by a field and the three colours (`ColourMass.lean`), the Frobenius swap `frob167`, the measure `mass167`, `keeps_plane`.

* `crossing T`: what a matrix `T` on the cells makes of the golden plane among the even waves, the thesis's block. **`step_no_crossing`**: for the step it is zero; `hecke_no_crossing`: so it is for everything that commutes with the step.
* **`crossing_landing`**: for a step weighted by a field it sees two numbers, the differences of the field within the two Frobenius pairs. **`green_frob`**, **`crossing_green`**: green has none, the thesis's caveat. **`crossing_red`**, **`crossing_blue`**: red goes from the second golden vector to one even vector, `bridge`; blue does the
  same with the other sign. `crossing_leaving`: with the field at the other end of the step the block is of rank one again, and both golden vectors go to `e₇ + e₈`; with the field at both ends, `crossing_mean`, it has both. `photon_share`: the uniform wave is `27/83` of `bridge`.
* **`both_zero_iff`**: give the three colours the weights `x, y, z`, at both ends of the step alike. The plane sees `(x + z)/2 − y` (`share_weigh`), and `x − z` goes out of it. There is no `γ⁰` on the plane and no step out of it only if the three weigh the same.
* **`energies_of_parts`**: what counts as a mass when other parts are there. For the spin along the motion or against it (`electron_with_spin`) a constant `a` moves the energy, a part `b` of `γ⁵` moves the momentum, and a part `m` of `γ⁰` opens the gap: `(E − a)² = (p − b)² + m²`. `gap_of_mass`, `gap_reached`: `|m|` is half the narrowest gap.
* **`electron_equation`**: the step with the weights at both ends on the 15 cells, and the motion on the golden plane. The even waves can be removed exactly (`integrate_out`), and the hands keep an equation of their own, with the way there and back, `detour`, added to what the plane sees. **`way_back`**: the way back is the same step read backwards.
* **`detour_matrix`**: what the way there and back leaves, at any energy `E` that is no eigenvalue of `B₂`, by one function of the energy, `r = (e₇ + e₈)·(E − B₂)⁻¹(e₇ + e₈)`. **`mass_both`**: the coefficient of `γ⁰`, both ways together, `((x + z)/2 − y)/(2√5) + (x − z)² (r(1 + E − E²) + 2E)/(32√5)`. **`mass_keeps_off`**: it is a gap: no energy of
  the equation on the hands is nearer to the constant part than this coefficient, taken at that energy.
* **`hands_meet`**: with all three weights 1 the two hands meet at the energy `−½`. **`mass_where_hands_meet`**: there the coefficient is `(((x + z)/2 − y)/2 − c (x − z)²)/√5`, `c = 152525/4809476`. **`mass_from_even`**: with green at the mean of the other two all of it comes by the even waves. **`no_mass_curve`**: the two parts can cancel.

**What it teaches.** The thesis looks in a place where a mass term does come from. The step has nothing there, because it goes with Frobenius; its colours have. Three weights have two differences. Green against the mean of red and blue joins the hands on the plane itself, in proportion. Red against blue leaves the plane and joins the hands by way of the
even waves, as a square. So what the thesis's cut throws away is just the difference that the plane does not see. And for weights near 1 the network fixes its size, `−0.01418 (x − z)²` in units of the step, against `0.2236` for each unit of the first.

**Triviality check.** `step_no_crossing` is that the step commutes with Frobenius. That a path out of the plane and back joins the hands is no surprise: the cells are tilted against the hands (`cells_tilted`). `integrate_out` is a Schur complement, and `energies_of_parts` holds for any two matrices of trace zero that anticommute and square to
one. That green stays and that only `x − z` goes out is the colouring, which has 4 and 6 green and 7 and 8 not. What is about the network is the number `c`.
**Put in:** the motion, which acts on the hands only; that a weighted step couples the plane to the even waves. In `electron_equation` the even waves make the weighted step too; in `detour_matrix` and after it they step by `B₂` without weights. The energy `−½` belongs to weights 1.
Checked outside Lean on the 15 cells with every step weighted: `mass_where_hands_meet` is half the narrowest gap up to the second order in the differences of the weights from 1. With the weights `1.05, 1, 0.95` the exact half is `0.000142`, and the theorem gives `0.000142` in size; with `1.5, 1, 0.5` it is `0.0126` against `0.0142`. For weights near another
number `w` all energies are `w` times as large, and `c (x − z)²` is to be divided by `w`.
**A reading:** that the golden pair is the electron's hands. With a part of `γ⁵` the two spins reach the gap at opposite momenta, and the energies are not those of a free electron.

What is not here: a reason why the colours should weigh differently, so no mass of the electron in numbers. That the thesis's three colours by their brackets fill all of `52 = 26 + 26`, and so `gl(15)`, is its own computation and not in Lean.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Matrix RH.MeasurementFrobenius RH.Connect.BrandtGolden RH.DiracTwistor RH.SpinSlip

/-! ## Steps out of the golden plane -/

/-- Frobenius on the 15 cells, over the whole numbers: it swaps 4 with 6 and 7 with 8. -/
def frobZ : Matrix (Fin 15) (Fin 15) ℤ := frob167.permMatrix ℤ

/-- The same over `ℝ`. -/
def frobR : Matrix (Fin 15) (Fin 15) ℝ := frobZ.map (Int.castRingHom ℝ)

theorem frob_flip : flipR * frobR = frobR * flipR := by
  have h : brandt167 * frobZ = frobZ * brandt167 := by decide +kernel
  rw [flipR, frobR, ← Matrix.map_mul, ← Matrix.map_mul, h]

theorem frob_plane : frobR * plane = -plane := by
  have h : frobZ * goldenR = -goldenR := by decide +kernel
  rw [frobR, plane, ← Matrix.map_mul, h]; ext i j; simp

/-- The even part under Frobenius. -/
def evenPart : Matrix (Fin 15) (Fin 15) ℝ := (1 / 2 : ℝ) • (1 + frobR)

/-- What a matrix on the cells makes of the golden plane among the even waves: the thesis's block from the odd to the even part. -/
def crossing (T : Matrix (Fin 15) (Fin 15) ℝ) : Matrix (Fin 15) (Fin 2) ℝ := evenPart * (T * plane)

theorem crossing_add (S T : Matrix (Fin 15) (Fin 15) ℝ) : crossing (S + T) = crossing S + crossing T := by
  rw [crossing, crossing, crossing, Matrix.add_mul, Matrix.mul_add]

theorem even_plane : evenPart * plane = 0 := by
  rw [evenPart, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, frob_plane, add_neg_cancel, smul_zero]

/-- **What keeps the golden plane has no steps out of it.** So the step at 2 has none (`step_no_crossing`), nor has anything that commutes with it. -/
theorem hecke_no_crossing {T : Matrix (Fin 15) (Fin 15) ℝ} (hT : T * flipR = flipR * T) : crossing T = 0 := by
  obtain ⟨C, hC⟩ := keeps_plane hT
  rw [crossing, hC, ← Matrix.mul_assoc, even_plane, Matrix.zero_mul]

theorem step_no_crossing : crossing flipR = 0 := hecke_no_crossing rfl

/-- The two even vectors on the two pairs, `e₄ + e₆` and `e₇ + e₈`. -/
def evenPair : Matrix (Fin 15) (Fin 2) ℝ := Matrix.of fun i j => if j = 0 then (if i = 4 ∨ i = 6 then 1 else 0) else (if i = 7 ∨ i = 8 then 1 else 0)

theorem even_field (u : Fin 15 → ℝ) : evenPart * (diagonal u * plane) = evenPair * diagonal ![(u 4 - u 6) / 2, (u 7 - u 8) / 2] := by
  have hf : ∀ i j, frobR i j = if frob167 i = j then 1 else 0 := fun i j => by
    simp only [frobR, frobZ, Matrix.map_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff]
    split_ifs <;> simp
  ext i j
  rw [evenPart, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [hf, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Matrix.diagonal_mul]
  have p : ∀ i : Fin 15, (i ≠ 4 ∧ i ≠ 6 ∧ i ≠ 7 ∧ i ≠ 8) ∨ i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by decide
  rcases p i with ⟨h4, h6, h7, h8⟩ | rfl | rfl | rfl | rfl
  · have hfi : frob167 i = i := by revert i; decide
    have hz : ∀ k, plane i k = 0 := fun k => by
      fin_cases i <;> first
        | exact absurd rfl h4
        | exact absurd rfl h6
        | exact absurd rfl h7
        | exact absurd rfl h8
        | (fin_cases k <;> simp [plane, goldenR, gold1, gold2])
    fin_cases j <;> simp [hfi, hz, evenPair, h4, h6, h7, h8]
  all_goals
    have e4 : frob167 4 = 6 := by decide
    have e6 : frob167 6 = 4 := by decide
    have e7 : frob167 7 = 8 := by decide
    have e8 : frob167 8 = 7 := by decide
    fin_cases j <;> simp [e4, e6, e7, e8, evenPair, plane, goldenR, gold1, gold2] <;> ring

/-- **The steps from the golden plane to the even waves, for a step weighted by a field**: they see only the differences of the field within each pair. -/
theorem crossing_landing (u : Fin 15 → ℝ) : crossing (landing u) = flipR * evenPair * diagonal ![(u 4 - u 6) / 2, (u 7 - u 8) / 2] := by
  have hc : evenPart * flipR = flipR * evenPart := by
    rw [evenPart, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, frob_flip]
  rw [crossing, landing, Matrix.mul_assoc flipR, ← Matrix.mul_assoc, hc, Matrix.mul_assoc, even_field, ← Matrix.mul_assoc]

/-! ## The thesis's colours use one of the 26 -/

/-- The even vector that is reached: half the step from `e₇ + e₈`. On the cells 4, 6, 7, 8 it is `½`, on 13 it is `1`. -/
def bridge : Fin 15 → ℝ := ![0, 0, 0, 0, 1 / 2, 0, 1 / 2, 1 / 2, 1 / 2, 0, 0, 0, 0, 1, 0]

/-- The two even vectors over the whole numbers, and where a step takes them. -/
def pairZ : Matrix (Fin 15) (Fin 2) ℤ := !![0, 0; 0, 0; 0, 0; 0, 0; 1, 0; 0, 0; 1, 0; 0, 1; 0, 1; 0, 0; 0, 0; 0, 0; 0, 0; 0, 0; 0, 0]
def pairStep : Matrix (Fin 15) (Fin 2) ℤ := !![0, 0; 0, 0; 0, 0; 2, 0; 0, 1; 2, 0; 0, 1; 1, 1; 1, 1; 0, 0; 0, 0; 0, 0; 0, 0; 0, 2; 0, 0]

theorem flip_pair : flipR * evenPair * diagonal ![0, (1 / 2 : ℝ)] = Matrix.of fun (i : Fin 15) (j : Fin 2) => if j = 0 then (0 : ℝ) else bridge i := by
  have h : brandt167 * pairZ = pairStep := by decide +kernel
  have he : evenPair = pairZ.map (Int.castRingHom ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [evenPair, pairZ]
  rw [he, flipR, ← Matrix.map_mul, h]
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases j
  · simp
  · fin_cases i <;> simp [bridge, pairStep]

/-- **Green has no steps to the even waves.** -/
theorem crossing_green : crossing (landing (ind greenCells)) = 0 := by
  have h : ind greenCells 4 = 1 ∧ ind greenCells 6 = 1 ∧ ind greenCells 7 = 0 ∧ ind greenCells 8 = 0 := ⟨if_pos (by decide), if_pos (by decide), if_neg (by decide), if_neg (by decide)⟩
  rw [crossing_landing, h.1, h.2.1, h.2.2.1, h.2.2.2]
  have : diagonal ![((1 : ℝ) - 1) / 2, ((0 : ℝ) - 0) / 2] = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [this, Matrix.mul_zero]

/-- The green part commutes with Frobenius, so it keeps the odd plane and the even part both: the thesis's caveat. -/
theorem green_frob : landing (ind greenCells) * frobR = frobR * landing (ind greenCells) := by
  have h : green * frobZ = frobZ * green := by decide +kernel
  rw [landing_green, frobR, ← Matrix.map_mul, ← Matrix.map_mul, h]

/-- **Red has one**: from the second golden vector to the even vector `bridge`. From the first there is none. -/
theorem crossing_red : crossing (landing (ind redCells)) = Matrix.of fun (i : Fin 15) (j : Fin 2) => if j = 0 then (0 : ℝ) else bridge i := by
  have h : ind redCells 4 = 0 ∧ ind redCells 6 = 0 ∧ ind redCells 7 = 1 ∧ ind redCells 8 = 0 := ⟨if_neg (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide)⟩
  rw [crossing_landing, h.1, h.2.1, h.2.2.1, h.2.2.2, ← flip_pair]; norm_num

/-- **Blue has the same with the other sign**, so that the three add up to none. -/
theorem crossing_blue : crossing (landing (ind blueCells)) = -crossing (landing (ind redCells)) := by
  have h : ind blueCells 4 = 0 ∧ ind blueCells 6 = 0 ∧ ind blueCells 7 = 0 ∧ ind blueCells 8 = 1 := ⟨if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)⟩
  have h' : ind redCells 4 = 0 ∧ ind redCells 6 = 0 ∧ ind redCells 7 = 1 ∧ ind redCells 8 = 0 := ⟨if_neg (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide)⟩
  rw [crossing_landing, crossing_landing, h.1, h.2.1, h.2.2.1, h.2.2.2, h'.1, h'.2.1, h'.2.2.1, h'.2.2.2, ← Matrix.mul_neg]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num

/-- **The uniform wave, the thesis's photon, carries `27/83` of `bridge`**, in the measure `mass167` in which the step is symmetric. -/
theorem photon_share : (∑ i, (mass167 i : ℝ) * bridge i) ^ 2 / (∑ i, (mass167 i : ℝ)) / (∑ i, (mass167 i : ℝ) * bridge i ^ 2) = 27 / 83 := by
  simp [Fin.sum_univ_succ, mass167, bridge]; norm_num

/-! ## Three weights: what the plane sees and what goes out of it -/

/-- The field with the weight `x` on red, `y` on green and `z` on blue. -/
def weigh (x y z : ℝ) : Fin 15 → ℝ := fun i => x * ind redCells i + y * ind greenCells i + z * ind blueCells i

theorem weigh_pairs (x y z : ℝ) : weigh x y z 4 = y ∧ weigh x y z 6 = y ∧ weigh x y z 7 = x ∧ weigh x y z 8 = z := by
  have r : ind redCells 4 = 0 ∧ ind redCells 6 = 0 ∧ ind redCells 7 = 1 ∧ ind redCells 8 = 0 := ⟨if_neg (by decide), if_neg (by decide), if_pos (by decide), if_neg (by decide)⟩
  have g : ind greenCells 4 = 1 ∧ ind greenCells 6 = 1 ∧ ind greenCells 7 = 0 ∧ ind greenCells 8 = 0 := ⟨if_pos (by decide), if_pos (by decide), if_neg (by decide), if_neg (by decide)⟩
  have b : ind blueCells 4 = 0 ∧ ind blueCells 6 = 0 ∧ ind blueCells 7 = 0 ∧ ind blueCells 8 = 1 := ⟨if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)⟩
  simp [weigh, r, g, b]

/-- **What goes out of the plane is red against blue.** -/
theorem crossing_weigh (x y z : ℝ) : crossing (landing (weigh x y z)) = (x - z) • crossing (landing (ind redCells)) := by
  obtain ⟨h4, h6, h7, h8⟩ := weigh_pairs x y z
  rw [crossing_landing, h4, h6, h7, h8, crossing_red, ← flip_pair, ← Matrix.mul_smul]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- With the field at the other end of the step, at the even waves: the same differences, and the step comes first. -/
theorem crossing_leaving (u : Fin 15 → ℝ) : crossing (leaving u) = evenPair * diagonal ![(u 4 - u 6) / 2, (u 7 - u 8) / 2] * gAr := by
  rw [crossing, leaving, Matrix.mul_assoc (diagonal u), flip_plane, ← Matrix.mul_assoc (diagonal u), ← Matrix.mul_assoc, even_field]

/-- With the field at both ends of the step alike, the step that has energies. -/
theorem crossing_mean (u : Fin 15 → ℝ) : crossing (meanHop u) = (1 / 2 : ℝ) • crossing (landing u) + (1 / 2 : ℝ) • crossing (leaving u) := by
  rw [← smul_add, ← crossing_add, crossing, crossing, meanHop, Matrix.smul_mul, Matrix.mul_smul]

theorem share_mean (u : Fin 15 → ℝ) : massShare (meanHop u) = massShare (landing u) :=
  share_eq (a := -((u 7 + u 8) / 4)) (b := ((u 4 + u 6) + 3 * ((u 7 + u 8) / 2)) / 2 * (Real.sqrt 5)⁻¹) (d := 0) (by rw [seen_meanHop, zero_smul, add_zero])

/-- **What the plane sees is green against the mean of red and blue.** -/
theorem share_weigh (x y z : ℝ) : massShare (meanHop (weigh x y z)) = ((x + z) / 2 - y) / (2 * Real.sqrt 5) := by
  obtain ⟨h4, h6, h7, h8⟩ := weigh_pairs x y z
  rw [share_mean, mass_of_field, h4, h6, h7, h8]; ring

/-- **Together the two places see every difference between the colours**: nothing is in either only if the three weigh the same. -/
theorem both_zero_iff (x y z : ℝ) : (massShare (meanHop (weigh x y z)) = 0 ∧ crossing (meanHop (weigh x y z)) = 0) ↔ x = y ∧ y = z := by
  have hs : massShare (meanHop (weigh x y z)) = 0 ↔ (x + z) / 2 = y := by
    rw [share_weigh, div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero]
  have hc : crossing (meanHop (weigh x y z)) = 0 ↔ x = z := by
    obtain ⟨h4, h6, h7, h8⟩ := weigh_pairs x y z
    rw [crossing_mean, crossing_weigh, crossing_red, crossing_leaving, h4, h6, h7, h8]
    constructor
    · intro h
      have := congrFun (congrFun h 13) 1
      simp [bridge, evenPair, Matrix.mul_apply] at this; linarith
    · rintro rfl
      have : diagonal ![(y - y) / 2, (x - x) / 2] = (0 : Matrix (Fin 2) (Fin 2) ℝ) := by ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [this, sub_self x, zero_smul]; simp
  rw [hs, hc]
  constructor
  · rintro ⟨a, rfl⟩; constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; exact ⟨by ring, rfl⟩

/-! ## What a mass term does when the other parts are there too -/

/-- **The electron with its spin along the motion** (`σ = 1`) **or against it** (`σ = −1`): the motion with the momentum `p`, and any matrix `C` on the hands, are the 2 by 2 matrix `−σpZ + C`. -/
theorem electron_with_spin (C : Matrix (Fin 2) (Fin 2) ℝ) (p σ : ℝ) {n : Fin 3 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℂ} (h : spin n * Q = (σ : ℂ) • Q) :
    (gold 0 * ((n 0 : ℂ) • gold 1 + (n 1 : ℂ) • gold 2 + (n 2 : ℂ) • gold 3) * ((p : ℂ) • 1) + onHands C) * tens 1 Q = tens (toC (-(σ * p) • gZ + C)) Q := by
  have h0 := gold_alpha 0; have h1 := gold_alpha 1; have h2 := gold_alpha 2
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl] at h0 h1 h2
  have hm : gold 0 * ((n 0 : ℂ) • gold 1 + (n 1 : ℂ) • gold 2 + (n 2 : ℂ) • gold 3) = -tens (toC gZ) (spin n) := by
    rw [mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, h0, h1, h2, spin]
    ext i j; simp [tens]; ring
  have hc : toC (-(σ * p) • gZ + C) = (-((σ : ℂ) * p)) • toC gZ + toC C := by
    ext i j; simp
  rw [hm, add_mul, mul_smul_comm, mul_one, smul_mul_assoc, neg_mul, tens_mul, mul_one, h, onHands, tens_mul, mul_one, one_mul, hc, tens_add, tens_smul]
  congr 1
  ext i j; simp [tens]; ring

/-- **A constant moves the energy, `γ⁵` moves the momentum, and the mass term opens the gap**: `(E − a)² = (p − b)² + m²`. -/
theorem energies_of_parts (a b m p E : ℝ) : (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (-p • gZ + (a • 1 + b • gZ + m • gX))).det = (E - a) ^ 2 - (p - b) ^ 2 - m ^ 2 := by
  have s5 : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = 5⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [gZ_eq, gX_eq, Matrix.det_fin_two]
  simp
  linear_combination (-5 * (p - b) ^ 2 - 5 * m ^ 2) * s5

/-- So at every momentum the energies stay at least `|m|` away from `a`. -/
theorem gap_of_mass {a b m p E : ℝ} (h : (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (-p • gZ + (a • 1 + b • gZ + m • gX))).det = 0) : |m| ≤ |E - a| := by
  rw [energies_of_parts] at h
  exact sq_le_sq.mp (by nlinarith [sq_nonneg (p - b)])

/-- And at the momentum `b` they are exactly that far. So `|m|` is half the narrowest gap. -/
theorem gap_reached (a b m : ℝ) : ((a + m) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (-b • gZ + (a • 1 + b • gZ + m • gX))).det = 0 ∧
    ((a - m) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (-b • gZ + (a • 1 + b • gZ + m • gX))).det = 0 := by
  constructor <;> rw [energies_of_parts] <;> ring

/-- Every symmetric matrix on the hands is a constant, a part of `γ⁵` and a part of `γ⁰`. -/
theorem symm_split {C : Matrix (Fin 2) (Fin 2) ℝ} (h : C 1 0 = C 0 1) : C = (C.trace / 2) • 1 + ((gZ * C).trace / 2) • gZ + ((gX * C).trace / 2) • gX := by
  have s5 : (Real.sqrt 5)⁻¹ * (Real.sqrt 5)⁻¹ = 5⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have s6 : (Real.sqrt 5)⁻¹ ^ 2 = 5⁻¹ := by rw [sq, s5]
  rw [gZ_eq, gX_eq, Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h] <;> ring_nf <;> rw [s6] <;> ring

/-! ## There and back: what it does to the golden plane -/

/-- **Integrating out**, exact: if `x` and `y` solve the coupled equations at the energy `E`, and `R` undoes `E − P` on the other waves, then `x` solves an equation of its own, with the way there and back added. -/
theorem integrate_out {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {A : Matrix m m ℝ} {L : Matrix m n ℝ} {K : Matrix n m ℝ} {P R : Matrix n n ℝ} {E : ℝ}
    {x : m → ℝ} {y : n → ℝ} (hx : A *ᵥ x + L *ᵥ y = E • x) (hy : K *ᵥ x + P *ᵥ y = E • y) (hR : R * (E • 1 - P) = 1) : (A + L * R * K) *ᵥ x = E • x := by
  have h1 : (E • 1 - P) *ᵥ y = K *ᵥ x := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← hy]; abel
  have h2 : y = R *ᵥ (K *ᵥ x) := by rw [← h1, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← h2, hx]

/-- **The way back is the same step**: what the symmetric step takes from the even waves to the golden plane is `crossing` read backwards. -/
theorem way_back (u : Fin 15 → ℝ) : planeᵀ * (meanHop u * evenPart) = (crossing (meanHop u))ᵀ := by
  set s : Fin 15 → ℝ := fun i => if i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8 then 1 else 0 with hs
  have hA : gArᵀ = gAr := by rw [gAr_lit]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hE : evenPartᵀ = evenPart := by
    have h : frobZᵀ = frobZ := by decide +kernel
    rw [evenPart, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, frobR, ← Matrix.transpose_map, h]
  have hBs : diagonal s * flipRᵀ = diagonal s * flipR := by
    have h : (Matrix.of fun i j : Fin 15 => if i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8 then brandt167 j i else 0) = Matrix.of fun i j : Fin 15 => if i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8 then brandt167 i j else 0 := by decide +kernel
    ext i j
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.of_apply] at hij
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.transpose_apply, flipR, Matrix.map_apply, Matrix.map_apply, hs]
    by_cases hi : i = 4 ∨ i = 6 ∨ i = 7 ∨ i = 8
    · simp only [hi, if_true] at hij ⊢; rw [hij]
    · simp only [hi, if_false, zero_mul]
  have hps : planeᵀ * diagonal s = planeᵀ := by
    ext i j
    rw [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;> simp [plane, goldenR, gold1, gold2, hs]
  have hl : planeᵀ * (landing u * evenPart) = (crossing (leaving u))ᵀ := by
    rw [crossing, leaving, Matrix.mul_assoc (diagonal u), flip_plane, landing, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hA, hE, Matrix.diagonal_transpose, ← plane_flip]
    simp only [Matrix.mul_assoc]
  have hr : planeᵀ * (leaving u * evenPart) = (crossing (landing u))ᵀ := by
    have e : planeᵀ * diagonal u * flipRᵀ = planeᵀ * diagonal u * flipR := by
      have hc : diagonal s * diagonal u = diagonal u * diagonal s := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; funext i; exact mul_comm _ _
      calc planeᵀ * diagonal u * flipRᵀ = planeᵀ * (diagonal s * diagonal u) * flipRᵀ := by rw [← Matrix.mul_assoc planeᵀ, hps]
        _ = planeᵀ * diagonal u * (diagonal s * flipRᵀ) := by rw [hc]; simp only [Matrix.mul_assoc]
        _ = planeᵀ * (diagonal s * diagonal u) * flipR := by rw [hBs, hc]; simp only [Matrix.mul_assoc]
        _ = planeᵀ * diagonal u * flipR := by rw [← Matrix.mul_assoc planeᵀ, hps]
    rw [crossing, leaving, landing, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hE, Matrix.diagonal_transpose, ← Matrix.mul_assoc planeᵀ (diagonal u) flipRᵀ, e]
    simp only [Matrix.mul_assoc]
  rw [crossing_mean, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, ← hl, ← hr, meanHop, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, smul_add, add_comm]

/-- The way out to the even waves by the weighted step and back, with `R` for what happens among them, as the golden plane sees it. -/
def detour (u : Fin 15 → ℝ) (R : Matrix (Fin 15) (Fin 15) ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • ((crossing (meanHop u))ᵀ * R * crossing (meanHop u))

/-- `x` is on the hands and `y` on the even waves; the motion acts on the hands, the weighted step on the hands and between the two, and `P` among the even waves. Then `x` alone solves the equation with the energy `E` in which `detour` is added to what the plane sees. -/
theorem hands_equation {u : Fin 15 → ℝ} {P R : Matrix (Fin 15) (Fin 15) ℝ} {p E : ℝ} {x : Fin 2 → ℝ} {y : Fin 15 → ℝ}
    (hx : (-p • gZ + seen (meanHop u)) *ᵥ x + ((1 / 2 : ℝ) • (crossing (meanHop u))ᵀ) *ᵥ y = E • x) (hy : crossing (meanHop u) *ᵥ x + P *ᵥ y = E • y) (hR : R * (E • 1 - P) = 1) :
    (-p • gZ + (seen (meanHop u) + detour u R)) *ᵥ x = E • x := by
  have h := integrate_out hx hy hR
  rwa [Matrix.smul_mul, Matrix.smul_mul, add_assoc] at h

/-- **The electron's equation, from the 15 cells.** The step with the weight `u` at both ends, and the motion with the momentum `p` on the golden plane. A wave `plane x + y` with `y` even that has the energy `E` there gives an `x` that has it on the hands, with `detour` added, if `R` undoes `E` less the weighted step among the even waves. -/
theorem electron_equation {u : Fin 15 → ℝ} {R : Matrix (Fin 15) (Fin 15) ℝ} {p E : ℝ} {x : Fin 2 → ℝ} {y : Fin 15 → ℝ} (hy : evenPart *ᵥ y = y)
    (h : (meanHop u - (p / 2) • (plane * gZ * planeᵀ)) *ᵥ (plane *ᵥ x + y) = E • (plane *ᵥ x + y)) (hR : R * (E • 1 - evenPart * meanHop u * evenPart) = 1) :
    (-p • gZ + (seen (meanHop u) + detour u R)) *ᵥ x = E • x := by
  have hE : evenPartᵀ = evenPart := by
    have h : frobZᵀ = frobZ := by decide +kernel
    rw [evenPart, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, frobR, ← Matrix.transpose_map, h]
  have h0 : planeᵀ * evenPart = 0 := by rw [← hE, ← Matrix.transpose_mul, even_plane, Matrix.transpose_zero]
  have hp : planeᵀ *ᵥ y = 0 := by rw [← hy, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec]
  have hm : (meanHop u - (p / 2) • (plane * gZ * planeᵀ)) *ᵥ (plane *ᵥ x + y) = (meanHop u * plane) *ᵥ x + meanHop u *ᵥ y - p • ((plane * gZ) *ᵥ x) := by
    have e : (plane * gZ * planeᵀ) *ᵥ (plane *ᵥ x + y) = (2 : ℝ) • ((plane * gZ) *ᵥ x) := by
      rw [Matrix.mulVec_add, ← Matrix.mulVec_mulVec y, hp, Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec, Matrix.mul_assoc _ planeᵀ, plane_gram, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, e, smul_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    congr 2; ring
  rw [hm] at h
  refine hands_equation (y := y) (P := evenPart * meanHop u * evenPart) ?_ ?_ hR
  · have h1 := congrArg (fun v => ((1 / 2 : ℝ) • planeᵀ) *ᵥ v) h
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.smul_mul, plane_gram, ← Matrix.mul_assoc, hp, smul_zero, add_zero, Matrix.one_mulVec, smul_smul, Matrix.one_mul] at h1
    have h2 : (planeᵀ * meanHop u) *ᵥ y = (crossing (meanHop u))ᵀ *ᵥ y := by
      conv_lhs => rw [← hy, Matrix.mulVec_mulVec, Matrix.mul_assoc, way_back]
    have h3 : seen (meanHop u) *ᵥ x = (1 / 2 : ℝ) • ((planeᵀ * meanHop u * plane) *ᵥ x) := by rw [seen, Matrix.smul_mulVec]
    rw [Matrix.add_mulVec, h3, Matrix.smul_mulVec, Matrix.smul_mulVec, ← h2]
    have h4 : (E * (1 / 2 * 2)) • x = E • x := by norm_num
    have h5 : (p * (1 / 2 * 2)) • gZ *ᵥ x = p • gZ *ᵥ x := by norm_num
    simp only [mul_one, one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, inv_mul_cancel₀] at h1 h4 h5 ⊢
    rw [← h1]; module
  · have h1 := congrArg (evenPart *ᵥ ·) h
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, even_plane, Matrix.zero_mul, Matrix.zero_mulVec, smul_zero, sub_zero, zero_add, hy] at h1
    rw [crossing, ← Matrix.mul_assoc, ← h1, ← Matrix.mulVec_mulVec y, hy]

/-! ## The mass by the even waves, at any energy -/

/-- The even vector `e₇ + e₈`. -/
def pair78 : Fin 15 → ℝ := fun i => evenPair i 1

/-- **What the way there and back leaves on the hands, all of it**, at an energy `E` that is no eigenvalue of `B₂`, with the even waves stepping by `B₂` itself. It hangs on one number, `r = (e₇ + e₈)·(E − B₂)⁻¹(e₇ + e₈)`, and it is symmetric. -/
theorem detour_matrix {R : Matrix (Fin 15) (Fin 15) ℝ} {E : ℝ} (h1 : R * (E • 1 - flipR) = 1) (x y z : ℝ) :
    let r := pair78 ⬝ᵥ (R *ᵥ pair78)
    detour (weigh x y z) R = ((x - z) ^ 2 / 32) • !![r, (1 - E) * r + 2; (1 - E) * r + 2, (1 - E) ^ 2 * r + 2 * (1 - E)] := by
  have h2 : (E • 1 - flipR) * R = 1 := mul_eq_one_comm.mp h1
  intro r
  set K := crossing (meanHop (weigh x y z)) with hK
  set f : Fin 15 → ℝ := fun i => 2 * bridge i with hf
  have hBe : flipR *ᵥ pair78 = f := by
    have h := flip_pair
    ext i
    have hi := congrFun (congrFun h i) 1
    rw [Matrix.mul_diagonal, Matrix.mul_apply] at hi
    simp only [Matrix.mulVec, dotProduct, pair78, hf]
    simp at hi; linarith
  have heB : pair78 ᵥ* flipR = f := by
    have h : pairZᵀ * brandt167 = pairStepᵀ := by decide +kernel
    have he : evenPair = pairZ.map (Int.castRingHom ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [evenPair, pairZ]
    have h' : evenPairᵀ * flipR = (pairStep.map (Int.castRingHom ℝ))ᵀ := by
      rw [he, flipR, ← Matrix.transpose_map, ← Matrix.map_mul, h, Matrix.transpose_map]
    ext i
    have hi := congrFun (congrFun h' 1) i
    rw [Matrix.mul_apply] at hi
    simp only [Matrix.vecMul, dotProduct, pair78, Matrix.transpose_apply] at hi ⊢
    rw [hi]; fin_cases i <;> simp [hf, bridge, pairStep]
  have hee : pair78 ⬝ᵥ pair78 = 2 := by
    simp [dotProduct, pair78, evenPair, Fin.sum_univ_succ]; norm_num
  have hfe : f ⬝ᵥ pair78 = 2 := by
    simp [dotProduct, pair78, evenPair, hf, bridge, Fin.sum_univ_succ]; norm_num
  have hRf : R *ᵥ f = E • (R *ᵥ pair78) - pair78 := by
    have := congrArg (· *ᵥ pair78) h1
    simp only [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, hBe, Matrix.mulVec_sub, Matrix.mulVec_smul] at this
    exact (sub_sub_cancel _ _).symm.trans (congrArg (E • (R *ᵥ pair78) - ·) this)
  have hfR : f ᵥ* R = E • (pair78 ᵥ* R) - pair78 := by
    have := congrArg (pair78 ᵥ* ·) h2
    simp only [Matrix.vecMul_one, ← Matrix.vecMul_vecMul, Matrix.vecMul_sub, Matrix.vecMul_smul, heB, Matrix.sub_vecMul, Matrix.smul_vecMul] at this
    exact (sub_sub_cancel _ _).symm.trans (congrArg (E • (pair78 ᵥ* R) - ·) this)
  have q1 : pair78 ⬝ᵥ (R *ᵥ f) = E * r - 2 := by rw [hRf, dotProduct_sub, dotProduct_smul, hee, smul_eq_mul]
  have q2 : f ⬝ᵥ (R *ᵥ pair78) = E * r - 2 := by rw [Matrix.dotProduct_mulVec, hfR, sub_dotProduct, smul_dotProduct, hee, smul_eq_mul, ← Matrix.dotProduct_mulVec]
  have q3 : f ⬝ᵥ (R *ᵥ f) = E * (E * r - 2) - 2 := by rw [hRf, dotProduct_sub, dotProduct_smul, hfe, q2, smul_eq_mul]
  obtain ⟨h4, h6, h7, h8⟩ := weigh_pairs x y z
  have k0 : (fun i => K i 0) = (-((x - z) / 4)) • pair78 := by
    ext i
    have : K i 0 = 1 / 2 * crossing (landing (weigh x y z)) i 0 + 1 / 2 * crossing (leaving (weigh x y z)) i 0 := by rw [hK, crossing_mean]; rfl
    rw [this, crossing_weigh, crossing_red, crossing_leaving, h4, h6, h7, h8, gAr_lit, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
    simp [pair78]; ring
  have k1 : (fun i => K i 1) = ((x - z) / 4) • f - ((x - z) / 4) • pair78 := by
    ext i
    have : K i 1 = 1 / 2 * crossing (landing (weigh x y z)) i 1 + 1 / 2 * crossing (leaving (weigh x y z)) i 1 := by rw [hK, crossing_mean]; rfl
    rw [this, crossing_weigh, crossing_red, crossing_leaving, h4, h6, h7, h8, gAr_lit, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
    simp [pair78, hf]; ring
  have hq : ∀ a b, (Kᵀ * R * K) a b = (fun i => K i a) ⬝ᵥ (R *ᵥ fun i => K i b) := fun a b => by
    rw [Matrix.mul_assoc, Matrix.mul_apply]; rfl
  have hr : pair78 ⬝ᵥ (R *ᵥ pair78) = r := rfl
  ext a b
  rw [detour, Matrix.smul_apply, hq]
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, k0, k1, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, q1, q2, q3, hr, smul_eq_mul, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one] <;> ring

/-- The coefficient of `γ⁰` for the electron with the three weights: what the plane sees, and the way by the even waves. -/
def massOf (x y z : ℝ) (R : Matrix (Fin 15) (Fin 15) ℝ) : ℝ := (gX * (seen (meanHop (weigh x y z)) + detour (weigh x y z) R)).trace / 2

/-- **The mass, both ways together**, at an energy that is no eigenvalue of `B₂`, with the even waves stepping by `B₂` itself. -/
theorem mass_both {R : Matrix (Fin 15) (Fin 15) ℝ} {E : ℝ} (h : R * (E • 1 - flipR) = 1) (x y z : ℝ) :
    massOf x y z R = ((x + z) / 2 - y) / (2 * Real.sqrt 5) + (x - z) ^ 2 * ((pair78 ⬝ᵥ (R *ᵥ pair78)) * (1 + E - E ^ 2) + 2 * E) / (32 * Real.sqrt 5) := by
  have hs : (gX * seen (meanHop (weigh x y z))).trace / 2 = ((x + z) / 2 - y) / (2 * Real.sqrt 5) := share_weigh x y z
  rw [massOf, Matrix.mul_add, Matrix.trace_add, add_div, hs, detour_matrix h, gX_eq, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  congr 1; simp; field_simp; ring

/-- **It is a gap**: an energy `E` of the electron's own equation is never nearer than `|massOf|` to the constant part, whatever the momentum. The mass is taken at that energy. -/
theorem mass_keeps_off {R : Matrix (Fin 15) (Fin 15) ℝ} {E p x y z : ℝ} (h : R * (E • 1 - flipR) = 1)
    (hE : (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (-p • gZ + (seen (meanHop (weigh x y z)) + detour (weigh x y z) R))).det = 0) :
    |massOf x y z R| ≤ |E - (seen (meanHop (weigh x y z)) + detour (weigh x y z) R).trace / 2| := by
  have hs : (seen (meanHop (weigh x y z)) + detour (weigh x y z) R) 1 0 = (seen (meanHop (weigh x y z)) + detour (weigh x y z) R) 0 1 := by
    rw [Matrix.add_apply, Matrix.add_apply, detour_matrix h, seen_meanHop, gZ_eq, gX_eq]; simp
  rw [symm_split hs] at hE
  exact gap_of_mass hE

/-! ## Where the hands meet -/

/-- **With all weights 1 the two hands meet at the energy `−½`**, at the momentum `√5/2`, and there is no gap: `gAr` is the step itself on the plane. -/
theorem hands_meet (p E : ℝ) : (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (-p • gZ + gAr)).det = (E + 1 / 2) ^ 2 - (p - Real.sqrt 5 / 2) ^ 2 := by
  have h : gAr = (-(1 / 2) : ℝ) • 1 + (Real.sqrt 5 / 2) • gZ + (0 : ℝ) • gX := by rw [gAr_eq_Z]; module
  rw [h, energies_of_parts]; ring

/-- `6011845` times the inverse of `1 + 2B₂(167)`: a whole matrix. -/
def meetZ : Matrix (Fin 15) (Fin 15) ℤ :=
  !![430975, 2359460, 68920, -2110600, -652080, 2350080, -652080, 86560, 86560, -1980400, 129120, -137840, 792160, 522240, -434240;
    1179730, -1769595, -51690, 1582950, 489060, -1762560, 489060, -64920, -64920, 1485300, -96840, 103380, -594120, -391680, 325680;
    34460, -51690, -464375, 421300, -79480, -510120, -79480, 128560, 128560, 503550, 414020, 928750, -201420, -113360, -200440;
    -1055300, 1582950, 421300, 897825, 487030, -958680, 487030, -182660, -182660, 734200, -494720, -842600, -293680, -213040, 471840;
    -326040, 489060, -79480, 487030, 234897, 1120950, -967472, -1124244, 1280494, -926200, 172100, 158960, 370480, 249100, -280800;
    1175040, -1762560, -510120, -958680, 1120950, 299185, 1120950, 99020, 99020, -1043100, 614430, 1020240, 417240, -1269480, 436700;
    -326040, 489060, -79480, 487030, -967472, 1120950, 234897, 1280494, -1124244, -926200, 172100, 158960, 370480, 249100, -280800;
    43280, -64920, 128560, -182660, -1124244, 99020, 1280494, -556607, 645762, 772000, -205760, -257120, -308800, 1357970, -768140;
    43280, -64920, 128560, -182660, 1280494, 99020, -1124244, 645762, -556607, 772000, -205760, -257120, -308800, 1357970, -768140;
    -990200, 1485300, 503550, 734200, -926200, -1043100, -926200, 772000, 772000, 1284225, 2373950, -1007100, -513690, -231800, -1428100;
    64560, -96840, 414020, -494720, 172100, 614430, 172100, -205760, -205760, 2373950, -651415, -828040, -949580, 136540, 343250;
    -206760, 310140, 2786250, -2527800, 476880, 3060720, 476880, -771360, -771360, -3021300, -2484120, 439345, 1208520, 680160, 1202640;
    396080, -594120, -201420, -293680, 370480, 417240, 370480, -308800, -308800, -513690, -949580, 402840, 1407845, 92720, 571240;
    261120, -391680, -113360, -213040, 249100, -1269480, 249100, 1357970, 1357970, -231800, 136540, 226720, 92720, -2286055, 1433010;
    -217120, 325680, -200440, 471840, -280800, 436700, -280800, -768140, -768140, -1428100, 343250, 400880, 571240, 1433010, 819775]

theorem meetZ_mul : meetZ * (1 + 2 • brandt167) = (6011845 : ℤ) • 1 := by decide +kernel

/-- What undoes `E − B₂` at `E = −½`. -/
def meetR : Matrix (Fin 15) (Fin 15) ℝ := (-(2 / 6011845 : ℝ)) • meetZ.map (Int.castRingHom ℝ)

theorem meetR_mul : meetR * ((-(1 / 2) : ℝ) • 1 - flipR) = 1 := by
  have h : ((-(1 / 2) : ℝ) • 1 - flipR) = (-(1 / 2) : ℝ) • (1 + 2 • brandt167).map (Int.castRingHom ℝ) := by
    ext i j
    simp only [flipR, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp <;> ring
  rw [meetR, h, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, meetZ_mul]
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp <;> norm_num

theorem pair78_meet : pair78 ⬝ᵥ (meetR *ᵥ pair78) = -(71324 / 1202369) := by
  have h : ∀ i, (meetR *ᵥ pair78) i = -(2 / 6011845 : ℝ) * ((meetZ i 7 : ℝ) + meetZ i 8) := fun i => by
    simp [Matrix.mulVec, dotProduct, meetR, pair78, evenPair, Fin.sum_univ_succ]; ring
  simp only [dotProduct, h]
  simp [pair78, evenPair, Fin.sum_univ_succ, meetZ]; norm_num

/-- **The mass where the hands meet**, for weights near 1: the coefficient of `γ⁰` at the energy `−½`. -/
theorem mass_where_hands_meet (x y z : ℝ) : massOf x y z meetR = (((x + z) / 2 - y) / 2 - 152525 / 4809476 * (x - z) ^ 2) / Real.sqrt 5 := by
  rw [mass_both meetR_mul, pair78_meet]; field_simp; ring

/-- **With green at the mean of red and blue all of it comes from the place where the thesis looked.** -/
theorem mass_from_even (x z : ℝ) : massOf x ((x + z) / 2) z meetR = -(152525 / 4809476 * (x - z) ^ 2 / Real.sqrt 5) := by
  rw [mass_where_hands_meet]; ring

/-- **The two can cancel**: there is no mass exactly when green lies below the mean of red and blue by a small part of the square of their difference. So the mass can be zero for unequal weights. -/
theorem no_mass_curve (x y z : ℝ) : massOf x y z meetR = 0 ↔ (x + z) / 2 - y = 152525 / 2404738 * (x - z) ^ 2 := by
  rw [mass_where_hands_meet, div_eq_zero_iff, or_iff_left (by positivity)]
  constructor <;> intro h <;> linarith

end RH.ThesisDirac
