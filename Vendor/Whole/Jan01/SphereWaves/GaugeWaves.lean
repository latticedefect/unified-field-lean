import Vendor.Whole.Dec31.GaugeUniverse.Matrices
import Vendor.Whole.Dec28.RadiationEntropy.WeylCount

/-!
# The gauge field that fills a closed universe is the connection of the two lowest waves of the three-sphere

`RH.GaugeUniverse.breathing φ` is the `SU(2)` field that is the same at every point of the three-sphere; its `φ` runs in a double well with the two vacua at `φ = ±1` (`yangMills_iff`). Here it is made out of spinors.

**The waves.** The lowest level of the Dirac operator of the sphere has two particles, the constant spinors, of frequency `3/2`, and two antiparticles `∑ q_μ* x_μ χ`, of frequency `−3/2`: `low 0, …, low 3` (`low_freq`, `low_pos`, `low_neg`: they
are all of `weylPos 0` and `weylNeg 0`).

**The connection.** At a point `x` the values of the four waves, the first pair with the amplitude `u` and the second with `v`, are a `2 × 4` matrix `E`. Its adjoint puts the spinors at `x` into the one space `ℂ⁴` of the four waves, as a plane that
turns when `x` moves. `conn E = E dE†` is what a spinor must do to stay in the plane: `transport`, `E d(E†ψ) = dψ + (E dE†) ψ`. (It is Berry's connection of the two spinor states, as `RH.BerryPhase.berryConn` is for one.)

* `sphereOf`: the point of the unit sphere over a point of the tree's chart. `sphere_one`, `sphere_metric`: its metric is that of `flrw`. **`pure_gauge`**: the antiparticles alone have the connection `2θ^i T_i`, with the tree's frame.
* **`waves_make_field`**: with `u² + v² = 1` at every moment, `conn E = breathing (2v² − 1)`, time component and all. So the place in the double well is the share `v²` of the antiparticles: `φ = 2 · share − 1`.
* `waves_between`, **`field_is_waves`**: every field that stays between the vacua, moving or not, is made this way.
* **`share_static`**: with a constant share the field is a vacuum, without curvature, exactly for the pure pairs, and solves the Yang–Mills equations exactly for shares `0`, `½`, `1`. `field_is_product`: the magnetic field is `−4` times the product of the two shares.
* **`waves_beyond`**: beyond the vacua, `φ ≥ 1` or `φ ≤ −1`, where the pulse of `Coupled.lean` goes, one pair has to be counted with a negative square: `−u² + v² = 1` or `u² − v² = 1`.

**What it teaches.** The vacua are the two hands of time by themselves. The static field that holds up a universe is not put in: it is what the whole lowest level of the Dirac operator does when one looks at it from point to point.

**What was there.** All the gauge field (`GaugeUniverse`) and all the waves (`WeylCount`). That equal shares of constants and one moving pair give the static field is in Emad Mostaque's `PlaneConnection` (https://github.com/emad-ii/physics), for his own frame
and spinors. The general share, the double well, the time and the negative squares are ours.

**Triviality check.** It is known that a connection is pulled back from a Grassmannian (Narasimhan–Ramanan) and that the meron is half a pure gauge. What is used of the waves is that the second pair is the group element itself.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SphereWaves

open Matrix MvPolynomial RH.RadiationEntropy RH.GaugeUniverse RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Friedmann RH.ColeyProblems
open Complex (I)

/-! ## The four lowest waves -/

/-- The two constant spinors, and the two antiparticles that they make. -/
def low : Fin 4 → Spin := ![Pi.single 0 1, Pi.single 1 1, slashBar (Pi.single 0 1), slashBar (Pi.single 1 1)]

theorem single_sol (W : Spin →ₗ[ℂ] Spin) (hW : ∀ ψ : Spin, (∀ a, (ψ a).IsHomogeneous 0) → W ψ = 0) (b : Fin 2) : (Pi.single b 1 : Spin) ∈ solutions W 0 := by
  have h : ∀ a, ((Pi.single b 1 : Spin) a).IsHomogeneous 0 := fun a => by
    rcases eq_or_ne a b with rfl | hne
    · rw [Pi.single_eq_same]; exact isHomogeneous_one _ _
    · rw [Pi.single_eq_of_ne hne]; exact isHomogeneous_zero _ _ _
  exact ⟨h, hW _ h⟩

theorem low_mem : low 0 ∈ weylPos 0 ∧ low 1 ∈ weylPos 0 ∧ low 2 ∈ weylNeg 0 ∧ low 3 ∈ weylNeg 0 :=
  ⟨single_sol _ spinOp_const 0, single_sol _ spinOp_const 1, ⟨_, single_sol _ spinOp_const 0, rfl⟩, ⟨_, single_sol _ spinOp_const 1, rfl⟩⟩

/-- **Their frequencies are `3/2` and `−3/2`**, the lowest there are. -/
theorem low_freq : diracS (low 0) = (3 / 2 : ℂ) • low 0 ∧ diracS (low 1) = (3 / 2 : ℂ) • low 1 ∧ diracS (low 2) = (-(3 / 2) : ℂ) • low 2 ∧ diracS (low 3) = (-(3 / 2) : ℂ) • low 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := low_mem
  exact ⟨by simpa using dirac_pos h0, by simpa using dirac_pos h1, by simpa using dirac_neg h2, by simpa using dirac_neg h3⟩

theorem const_spin {ψ : Spin} (h : ∀ a, (ψ a).IsHomogeneous 0) : ∃ a b : ℂ, ψ = a • (Pi.single 0 1 : Spin) + b • (Pi.single 1 1 : Spin) := by
  have c : ∀ a, ∃ z : ℂ, ψ a = C z := fun a => ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous (Fin 4)).2 (h a))⟩
  choose z hz using c
  refine ⟨z 0, z 1, funext fun a => ?_⟩
  fin_cases a; all_goals simp [hz, smul_eq_C_mul]

/-- **There are no other particles at the lowest level**, -/
theorem low_pos {ψ : Spin} : ψ ∈ weylPos 0 ↔ ∃ a b : ℂ, ψ = a • low 0 + b • low 1 :=
  ⟨fun h => const_spin h.1, by rintro ⟨a, b, rfl⟩; exact add_mem (Submodule.smul_mem _ _ low_mem.1) (Submodule.smul_mem _ _ low_mem.2.1)⟩

/-- **nor antiparticles.** -/
theorem low_neg {ψ : Spin} : ψ ∈ weylNeg 0 ↔ ∃ a b : ℂ, ψ = a • low 2 + b • low 3 := by
  constructor
  · rintro ⟨χ, hχ, rfl⟩
    obtain ⟨a, b, rfl⟩ := const_spin hχ.1
    exact ⟨a, b, by rw [map_add, map_smul, map_smul]; rfl⟩
  · rintro ⟨a, b, rfl⟩; exact add_mem (Submodule.smul_mem _ _ low_mem.2.2.1) (Submodule.smul_mem _ _ low_mem.2.2.2)

/-- The values of the four waves at a point. -/
def val (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 4) ℂ := Matrix.of fun a n => eval (fun i => (x i : ℂ)) (low n a)

theorem val_eq (x : Fin 4 → ℝ) : val x = !![1, 0, x 0 - I * x 3, -(I * x 1) - x 2; 0, 1, x 2 - I * x 1, x 0 + I * x 3] := by
  ext a n
  fin_cases a <;> fin_cases n <;> simp [val, low, slashBar_0, slashBar_1] <;> ring

/-! ## The sphere over the chart -/

/-- The point of the unit three-sphere over a point of space. -/
def sphereOf (p : Coord 4) : Fin 4 → ℝ := ![2 / chart 1 p - 1, -(p 1 / chart 1 p), -(p 2 / chart 1 p), -(p 3 / chart 1 p)]

/-- Its partial derivatives. -/
def dSphere (l : Fin 4) (p : Coord 4) : Fin 4 → ℝ := fun ν =>
  if l = 0 then 0 else if ν = 0 then -(p l / chart 1 p ^ 2) else -((if l = ν then 1 else 0) / chart 1 p - p ν * p l / (2 * chart 1 p ^ 2))

theorem differentiable_chart (p : Coord 4) : DifferentiableAt ℝ (chart 1) p := (contDiff_chart 1 (m := 1)).differentiable (by norm_num) p

theorem quot_diff {f : Coord 4 → ℝ} (hf : ContDiff ℝ 1 f) (p : Coord 4) : DifferentiableAt ℝ (fun q => f q / chart 1 q) p :=
  (hf.div (contDiff_chart 1) chart_ne).differentiable (by norm_num) p

theorem sphereOf_diff (ν : Fin 4) (p : Coord 4) : DifferentiableAt ℝ (fun q => sphereOf q ν) p := by
  have n := chart_ne p
  have w := differentiable_chart p
  have c : ∀ k : Fin 4, DifferentiableAt ℝ (fun q : Coord 4 => -(q k / chart 1 q)) p := fun k => (quot_diff (by fun_prop) p).fun_neg
  fin_cases ν
  · exact (quot_diff (f := fun _ => 2) contDiff_const p).sub_const 1
  · exact c 1
  · exact c 2
  · exact c 3

theorem sphereOf_partial (l ν : Fin 4) (p : Coord 4) : coordPartial l (fun q => sphereOf q ν) p = dSphere l p ν := by
  have n := chart_ne p
  have w := differentiable_chart p
  have c : ∀ k : Fin 4, k ≠ 0 → coordPartial l (fun q : Coord 4 => -(q k / chart 1 q)) p = dSphere l p k := fun k hk => by
    rw [coordPartial_neg, coordPartial_div (by fun_prop) w n, coordPartial_coord, coordPartial_chart, dSphere, if_neg hk]
    by_cases h : l = 0
    · subst h; simp [Ne.symm hk]
    · simp only [h, if_false]; field_simp
  fin_cases ν
  · show coordPartial l (fun q : Coord 4 => 2 / chart 1 q - 1) p = _
    rw [coordPartial_sub (quot_diff (f := fun _ => 2) contDiff_const p) (by fun_prop), coordPartial_const, coordPartial_div (by fun_prop) w n, coordPartial_const, coordPartial_chart, dSphere]
    by_cases h : l = 0
    · subst h; simp
    · simp only [h, if_false]; field_simp; simp; field_simp
  · exact c 1 (by decide)
  · exact c 2 (by decide)
  · exact c 3 (by decide)

theorem sphere_one (p : Coord 4) : ∑ ν, sphereOf p ν ^ 2 = 1 := by
  have n := chart_ne p
  simp [Fin.sum_univ_four, sphereOf]
  field_simp
  simp only [chart]; ring

/-- **The metric of the sphere is the space of the tree's closed universe**, `δ_ij/w²`. -/
theorem sphere_metric (j k : Fin 4) (hj : j ≠ 0) (hk : k ≠ 0) (p : Coord 4) : ∑ ν, dSphere j p ν * dSphere k p ν = if j = k then 1 / chart 1 p ^ 2 else 0 := by
  have n := chart_ne p
  fin_cases j <;> fin_cases k <;> first | exact absurd rfl hj | exact absurd rfl hk | (simp [Fin.sum_univ_four, dSphere]; field_simp; simp only [chart]; ring)

/-- **The turning frame is the group element against its own derivative**, and the length does not change. -/
theorem sphere_frame (l : Fin 4) (p : Coord 4) :
    (∑ ν, sphereOf p ν * dSphere l p ν = 0) ∧
      sphereOf p 1 * dSphere l p 0 - sphereOf p 0 * dSphere l p 1 - (sphereOf p 2 * dSphere l p 3 - sphereOf p 3 * dSphere l p 2) = frame 0 l p ∧
      sphereOf p 2 * dSphere l p 0 - sphereOf p 0 * dSphere l p 2 - (sphereOf p 3 * dSphere l p 1 - sphereOf p 1 * dSphere l p 3) = frame 1 l p ∧
      sphereOf p 3 * dSphere l p 0 - sphereOf p 0 * dSphere l p 3 - (sphereOf p 1 * dSphere l p 2 - sphereOf p 2 * dSphere l p 1) = frame 2 l p := by
  have n := chart_ne p
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases l <;> simp [Fin.sum_univ_four, dSphere, sphereOf, frame, turn] <;> field_simp <;> simp only [chart] <;> ring

/-! ## The plane of the waves and its connection -/

/-- The partial derivative of a matrix of functions, entry by entry. -/
def dM {m n : Type*} (μ : Fin 4) (f : Coord 4 → Matrix m n ℂ) (p : Coord 4) : Matrix m n ℂ := Matrix.of fun a b => coordPartial μ (fun q => f q a b) p

/-- The square with which each wave is counted: `s` for the first pair, `s'` for the second. -/
def sgn (s s' : ℝ) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun n => ((![s, s, s', s'] n : ℝ) : ℂ)

/-- **The values of the four waves at a point of space-time**, the first pair with the amplitude `u(t)` and the second with `v(t)`. -/
def plane (u v : ℝ → ℝ) (p : Coord 4) : Matrix (Fin 2) (Fin 4) ℂ := Matrix.of fun a n => ((![u, u, v, v] n (p 0) : ℝ) : ℂ) * val (sphereOf p) a n

/-- **The connection of the plane**: `E dE†`, with the waves counted by `S`. -/
def conn (S : Matrix (Fin 4) (Fin 4) ℂ) (E : Coord 4 → Matrix (Fin 2) (Fin 4) ℂ) : Potential := fun μ p => E p * S * dM μ (fun q => (E q)ᴴ) p

/-- **What the connection is**: a spinor field `ψ` is put into the space of the waves by `E†`; the part of its change that lies in the plane is `dψ + A ψ`. -/
theorem transport {S : Matrix (Fin 4) (Fin 4) ℂ} {E : Coord 4 → Matrix (Fin 2) (Fin 4) ℂ} {p : Coord 4} (h1 : E p * S * (E p)ᴴ = 1)
    (hE : ∀ a n, DifferentiableAt ℝ (fun q => (E q)ᴴ n a) p) {ψ : Coord 4 → Matrix (Fin 2) (Fin 1) ℂ} (hψ : ∀ a b, DifferentiableAt ℝ (fun q => ψ q a b) p) (μ : Fin 4) :
    E p * S * dM μ (fun q => (E q)ᴴ * ψ q) p = dM μ ψ p + conn S E μ p * ψ p := by
  have e : dM μ (fun q => (E q)ᴴ * ψ q) p = dM μ (fun q => (E q)ᴴ) p * ψ p + (E p)ᴴ * dM μ ψ p := by
    ext n b
    have d : HasFDerivAt (fun q => ∑ a, (E q)ᴴ n a * ψ q a b) (∑ a, ((E p)ᴴ n a • fderiv ℝ (fun q => ψ q a b) p + ψ p a b • fderiv ℝ (fun q => (E q)ᴴ n a) p)) p :=
      HasFDerivAt.fun_sum fun a _ => (hE a n).hasFDerivAt.mul (hψ a b).hasFDerivAt
    simp only [dM, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, coordPartial, d.fderiv]
    simp [Finset.sum_add_distrib, mul_comm, add_comm]
  rw [e, Matrix.mul_add, ← Matrix.mul_assoc _ _ (dM μ ψ p), h1, Matrix.one_mul, ← Matrix.mul_assoc, add_comm, conn]

/-- A complex function from its real and its imaginary part. -/
theorem partial_cx {A B : Coord 4 → ℝ} {p : Coord 4} (hA : DifferentiableAt ℝ A p) (hB : DifferentiableAt ℝ B p) (μ : Fin 4) :
    coordPartial μ (fun q => (A q : ℂ) + B q * I) p = ((coordPartial μ A p : ℝ) : ℂ) + ((coordPartial μ B p : ℝ) : ℂ) * I := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp p hA.hasFDerivAt).add ((Complex.ofRealCLM.hasFDerivAt.comp p hB.hasFDerivAt).mul_const' I)
  have h' : HasFDerivAt (fun q => (A q : ℂ) + B q * I) _ p := h
  rw [coordPartial, h'.fderiv]
  simp [coordPartial, mul_comm]

/-- The real and the imaginary parts of the conjugate waves. -/
def cR (x : Fin 4 → ℝ) (c : ℝ) : Matrix (Fin 2) (Fin 4) ℝ := !![c, 0, x 0, -x 2; 0, c, x 2, x 0]
def cI (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 4) ℝ := !![0, 0, x 3, x 1; 0, 0, x 1, -x 3]

theorem star_val (x : Fin 4 → ℝ) (a : Fin 2) (n : Fin 4) : star (val x a n) = (cR x 1 a n : ℂ) + cI x a n * I := by
  rw [val_eq]; fin_cases a <;> fin_cases n <;> simp [cR, cI] <;> ring

variable {u v : ℝ → ℝ} {p : Coord 4} {s s' : ℝ}

theorem plane_star (u v : ℝ → ℝ) (q : Coord 4) (a : Fin 2) (n : Fin 4) : (plane u v q)ᴴ n a =
    ((![u, u, v, v] n (q 0) * cR (sphereOf q) 1 a n : ℝ) : ℂ) + ((![u, u, v, v] n (q 0) * cI (sphereOf q) a n : ℝ) : ℂ) * I := by
  rw [Matrix.conjTranspose_apply, plane, Matrix.of_apply, star_mul', star_val, Complex.star_def, Complex.conj_ofReal]; push_cast; ring

theorem cR_partial (l : Fin 4) (a : Fin 2) (n : Fin 4) : DifferentiableAt ℝ (fun q => cR (sphereOf q) 1 a n) p ∧ coordPartial l (fun q => cR (sphereOf q) 1 a n) p = cR (dSphere l p) 0 a n := by
  have d := fun ν => sphereOf_diff ν p
  have e := fun ν => sphereOf_partial l ν p
  have c : ∀ r : ℝ, DifferentiableAt ℝ (fun _ : Coord 4 => r) p ∧ coordPartial l (fun _ : Coord 4 => r) p = 0 := fun r => ⟨differentiableAt_const _, coordPartial_const _ _ _⟩
  fin_cases a <;> fin_cases n
  · exact c 1
  · exact c 0
  · exact ⟨d 0, e 0⟩
  · exact ⟨(d 2).fun_neg, (coordPartial_neg _ _ _).trans (congrArg _ (e 2))⟩
  · exact c 0
  · exact c 1
  · exact ⟨d 2, e 2⟩
  · exact ⟨d 0, e 0⟩

theorem cI_partial (l : Fin 4) (a : Fin 2) (n : Fin 4) : DifferentiableAt ℝ (fun q => cI (sphereOf q) a n) p ∧ coordPartial l (fun q => cI (sphereOf q) a n) p = cI (dSphere l p) a n := by
  have d := fun ν => sphereOf_diff ν p
  have e := fun ν => sphereOf_partial l ν p
  have c : ∀ r : ℝ, DifferentiableAt ℝ (fun _ : Coord 4 => r) p ∧ coordPartial l (fun _ : Coord 4 => r) p = 0 := fun r => ⟨differentiableAt_const _, coordPartial_const _ _ _⟩
  fin_cases a <;> fin_cases n
  · exact c 0
  · exact c 0
  · exact ⟨d 3, e 3⟩
  · exact ⟨d 1, e 1⟩
  · exact c 0
  · exact c 0
  · exact ⟨d 1, e 1⟩
  · exact ⟨(d 3).fun_neg, (coordPartial_neg _ _ _).trans (congrArg _ (e 3))⟩

/-- The derivative of the plane. -/
theorem dplane (hu : DifferentiableAt ℝ u (p 0)) (hv : DifferentiableAt ℝ v (p 0)) (μ : Fin 4) (n : Fin 4) (a : Fin 2) :
    dM μ (fun q => (plane u v q)ᴴ) p n a = (((if μ = 0 then deriv (![u, u, v, v] n) (p 0) else 0) * cR (sphereOf p) 1 a n + ![u, u, v, v] n (p 0) * cR (dSphere μ p) 0 a n : ℝ) : ℂ) +
      (((if μ = 0 then deriv (![u, u, v, v] n) (p 0) else 0) * cI (sphereOf p) a n + ![u, u, v, v] n (p 0) * cI (dSphere μ p) a n : ℝ) : ℂ) * I := by
  have hf : DifferentiableAt ℝ (![u, u, v, v] n) (p 0) := by fin_cases n <;> assumption
  obtain ⟨r1, r2⟩ := cR_partial (p := p) μ a n
  obtain ⟨i1, i2⟩ := cI_partial (p := p) μ a n
  rw [dM, Matrix.of_apply]
  simp only [plane_star]
  rw [partial_cx ((differentiableAt_time hf).fun_mul r1) ((differentiableAt_time hf).fun_mul i1), coordPartial_time_mul hf r1, coordPartial_time_mul hf i1, r2, i2]

/-- **The waves span a plane at every point** when the shares add up to one. -/
theorem plane_unit (h : s * u (p 0) ^ 2 + s' * v (p 0) ^ 2 = 1) : plane u v p * sgn s s' * (plane u v p)ᴴ = 1 := by
  have o := sphere_one p
  rw [Fin.sum_univ_four] at o
  have hc : (s : ℂ) * u (p 0) ^ 2 + s' * v (p 0) ^ 2 = 1 := by exact_mod_cast h
  have oc : (sphereOf p 0 : ℂ) ^ 2 + sphereOf p 1 ^ 2 + sphereOf p 2 ^ 2 + sphereOf p 3 ^ 2 = 1 := by exact_mod_cast o
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [plane_star]
  simp only [sgn, Matrix.mul_diagonal, plane, Matrix.of_apply, val_eq]
  have i2 := Complex.I_sq
  fin_cases a <;> fin_cases b <;> simp [cR, cI]
  · linear_combination hc + s' * (v (p 0)) ^ 2 * oc - s' * (v (p 0)) ^ 2 * (sphereOf p 3 ^ 2 + sphereOf p 1 ^ 2) * i2
  · linear_combination (-s' * (v (p 0)) ^ 2 * (sphereOf p 3 * sphereOf p 1) + s' * (v (p 0)) ^ 2 * (sphereOf p 1 * sphereOf p 3)) * i2
  · linear_combination (-s' * (v (p 0)) ^ 2 * (sphereOf p 3 * sphereOf p 1) + s' * (v (p 0)) ^ 2 * (sphereOf p 1 * sphereOf p 3)) * i2
  · linear_combination hc + s' * (v (p 0)) ^ 2 * oc - s' * (v (p 0)) ^ 2 * (sphereOf p 3 ^ 2 + sphereOf p 1 ^ 2) * i2

/-- **The gauge field that fills the universe is the connection of the two lowest pairs of waves.** With the first pair counted by `s`, the second by `s'` and the shares adding up to one at every moment, it is `breathing φ` with
`φ = 2 s' v² − 1`. -/
theorem waves_make_field (hu : DifferentiableAt ℝ u (p 0)) (hv : DifferentiableAt ℝ v (p 0)) (h : ∀ t, s * u t ^ 2 + s' * v t ^ 2 = 1) (μ : Fin 4) :
    conn (sgn s s') (plane u v) μ p = toMatrix (breathing fun t => 2 * (s' * v t ^ 2) - 1) μ p := by
  have o := sphere_one p
  rw [Fin.sum_univ_four] at o
  obtain ⟨f0, f1, f2, f3⟩ := sphere_frame μ p
  rw [Fin.sum_univ_four] at f0
  have i2 := Complex.I_sq
  have oc : (sphereOf p 0 : ℂ) ^ 2 + sphereOf p 1 ^ 2 + sphereOf p 2 ^ 2 + sphereOf p 3 ^ 2 = 1 := by exact_mod_cast o
  set U := (if μ = 0 then deriv u (p 0) else 0) with hU
  set V := (if μ = 0 then deriv v (p 0) else 0) with hV
  have dh : s * (u (p 0) * U) + s' * (v (p 0) * V) = 0 := by
    have d := ((hu.hasDerivAt.fun_pow 2).const_mul s).fun_add ((hv.hasDerivAt.fun_pow 2).const_mul s')
    have d' := d.unique ((hasDerivAt_const (p 0) (1 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall h))
    by_cases hm : μ = 0
    · simp only [hU, hV, hm, if_true]; push_cast at d'; linear_combination d' / 2
    · simp [hU, hV, hm]
  have dc : (s : ℂ) * (u (p 0) * U) + s' * (v (p 0) * V) = 0 := by exact_mod_cast dh
  have g0 := congrArg (fun r : ℝ => (r : ℂ)) f0
  have g1 := congrArg (fun r : ℝ => (r : ℂ)) f1
  have g2 := congrArg (fun r : ℝ => (r : ℂ)) f2
  have g3 := congrArg (fun r : ℝ => (r : ℂ)) f3
  push_cast at g0 g1 g2 g3
  ext a b
  rw [conn, Matrix.mul_apply, Fin.sum_univ_four]
  simp only [dplane hu hv]
  simp only [sgn, Matrix.mul_diagonal, plane, Matrix.of_apply, val_eq]
  rw [toMatrix, Fin.sum_univ_three]
  simp only [breathing, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  generalize sphereOf p = x at *
  generalize dSphere μ p = d at *
  fin_cases a <;> fin_cases b <;> simp [cR, cI, gen, ← hU, ← hV]
  · linear_combination dc + s' * v (p 0) * V * oc + s' * v (p 0) ^ 2 * g0 - s' * v (p 0) * (V * (x 3 ^ 2 + x 1 ^ 2) + v (p 0) * (x 3 * d 3 + x 1 * d 1)) * i2 - I * s' * v (p 0) ^ 2 * g3
  · linear_combination s' * v (p 0) ^ 2 * (x 1 * d 3 - x 3 * d 1) * i2 - I * s' * v (p 0) ^ 2 * g1 - s' * v (p 0) ^ 2 * g2
  · linear_combination s' * v (p 0) ^ 2 * (x 3 * d 1 - x 1 * d 3) * i2 - I * s' * v (p 0) ^ 2 * g1 + s' * v (p 0) ^ 2 * g2
  · linear_combination dc + s' * v (p 0) * V * oc + s' * v (p 0) ^ 2 * g0 - s' * v (p 0) * (V * (x 3 ^ 2 + x 1 ^ 2) + v (p 0) * (x 3 * d 3 + x 1 * d 1)) * i2 + I * s' * v (p 0) ^ 2 * g3

/-- **The antiparticles alone are a vacuum**: the connection is twice the frame, the change of the group element itself; and the particles alone do not turn at all. -/
theorem pure_gauge (μ : Fin 4) (p : Coord 4) : conn (sgn 1 1) (plane (fun _ => 0) fun _ => 1) μ p = ∑ i, ((2 * frame i μ p : ℝ) : ℂ) • gen i ∧
    conn (sgn 1 1) (plane (fun _ => 1) fun _ => 0) μ p = 0 := by
  constructor
  · rw [waves_make_field (differentiableAt_const _) (differentiableAt_const _) (fun _ => by norm_num), toMatrix]
    exact Finset.sum_congr rfl fun i _ => by rw [breathing]; norm_num
  · rw [waves_make_field (differentiableAt_const _) (differentiableAt_const _) (fun _ => by norm_num), toMatrix]
    exact Finset.sum_eq_zero fun i _ => by rw [breathing]; norm_num

/-- **Every field between the vacua is a mixture of the waves, at every moment**: for a mixing angle `α(t)` the share of the antiparticles is `sin² α`, and the field is `breathing (−cos 2α)`. -/
theorem waves_between {α : ℝ → ℝ} (hα : DifferentiableAt ℝ α (p 0)) (μ : Fin 4) :
    conn (sgn 1 1) (plane (fun t => Real.cos (α t)) fun t => Real.sin (α t)) μ p = toMatrix (breathing fun t => -Real.cos (2 * α t)) μ p := by
  rw [waves_make_field hα.cos hα.sin fun t => by rw [one_mul, one_mul]; exact Real.cos_sq_add_sin_sq _]
  congr 2; funext t; rw [Real.cos_two_mul]; linear_combination 2 * Real.sin_sq_add_cos_sq (α t)

/-- **So every field that stays between the vacua is made of the waves**: for any `φ` with `−1 ≤ φ ≤ 1`, at a moment when it is strictly between them, take the share `(1 + φ)/2` of antiparticles. -/
theorem field_is_waves {φ : ℝ → ℝ} (h : ∀ t, |φ t| ≤ 1) (h0 : |φ (p 0)| < 1) (hφ : DifferentiableAt ℝ φ (p 0)) (μ : Fin 4) :
    conn (sgn 1 1) (plane (fun t => √((1 - φ t) / 2)) fun t => √((1 + φ t) / 2)) μ p = toMatrix (breathing φ) μ p := by
  obtain ⟨b1, b2⟩ := abs_lt.1 h0
  have n : ∀ t, 0 ≤ (1 - φ t) / 2 ∧ 0 ≤ (1 + φ t) / 2 := fun t => by obtain ⟨a, b⟩ := abs_le.1 (h t); constructor <;> linarith
  rw [waves_make_field (((hφ.const_sub 1).div_const 2).sqrt (by linarith)) (((hφ.const_add 1).div_const 2).sqrt (by linarith)) fun t => by rw [Real.sq_sqrt (n t).1, Real.sq_sqrt (n t).2]; ring]
  congr 2; funext t; rw [Real.sq_sqrt (n t).2]; ring

/-- **Beyond the vacua one pair counts with a negative square**: for a rapidity `β(t)`, `breathing (cosh 2β)` with the particles negative and `breathing (−cosh 2β)` with the antiparticles negative. -/
theorem waves_beyond {β : ℝ → ℝ} (hβ : DifferentiableAt ℝ β (p 0)) (μ : Fin 4) :
    conn (sgn (-1) 1) (plane (fun t => Real.sinh (β t)) fun t => Real.cosh (β t)) μ p = toMatrix (breathing fun t => Real.cosh (2 * β t)) μ p ∧
      conn (sgn 1 (-1)) (plane (fun t => Real.cosh (β t)) fun t => Real.sinh (β t)) μ p = toMatrix (breathing fun t => -Real.cosh (2 * β t)) μ p := by
  have c := fun t => Real.cosh_sq (β t)
  have d := fun t => Real.cosh_two_mul (β t)
  constructor
  · rw [waves_make_field hβ.sinh hβ.cosh fun t => by linear_combination c t]
    congr 2; funext t; linear_combination c t - d t
  · rw [waves_make_field hβ.cosh hβ.sinh fun t => by linear_combination c t]
    congr 2; funext t; linear_combination c t + d t

/-! ## The double well is the share -/

/-- **The magnetic field is the product of the two shares**: with the constant share `a` of the antiparticles the field is `−4 a (1 − a)` along the frame. -/
theorem field_is_product (a : ℝ) (i : Fin 3) (μ ν : Fin 4) : strength (breathing fun _ => 2 * a - 1) i μ ν p = size 0 (-(4 * (a * (1 - a))) / chart 1 p) μ ν * frame i (pick μ ν) p := by
  rw [strength_breathing (differentiableAt_const _), deriv_const]; congr 3; ring

theorem flat_iff (a : ℝ) : (∀ i μ ν (p : Coord 4), strength (breathing fun _ => 2 * a - 1) i μ ν p = 0) ↔ a = 0 ∨ a = 1 := by
  constructor
  · intro h
    have := h 0 2 3 0
    rw [field_is_product] at this
    simp [size, pick, frame, turn, chart] at this
    rcases this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · intro h i μ ν p
    have z : a * (1 - a) = 0 := by rcases h with rfl | rfl <;> norm_num
    rw [field_is_product, z]
    fin_cases μ <;> fin_cases ν <;> simp [size]

/-- The field of a mixture with the constant share `a` of the antiparticles. -/
def mixed (a : ℝ) : Potential := conn (sgn 1 1) (plane (fun _ => √(1 - a)) fun _ => √a)

theorem mixed_eq {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) : mixed a = toMatrix (breathing fun _ => 2 * a - 1) := by
  funext μ p
  rw [mixed, waves_make_field (differentiableAt_const _) (differentiableAt_const _) fun _ => by rw [Real.sq_sqrt h0, Real.sq_sqrt (by linarith)]; ring]
  simp only [Real.sq_sqrt h0, one_mul]

theorem gen_zero {c : Fin 3 → ℝ} (h : ∑ i, (c i : ℂ) • gen i = 0) : c = 0 := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [Fin.sum_univ_three, gen, Matrix.add_apply, Complex.ext_iff] at h00 h01
  funext i; fin_cases i <;> simp <;> linarith [h00, h01.1, h01.2]

/-- **The pure pairs are the vacua and the equal mixture is the static field**: for a constant share `a` of the antiparticles the curvature of the waves vanishes exactly for `a = 0` or `1`, and on the closed universe, of whatever size, the Yang–Mills
equations hold exactly for `a = 0`, `½` or `1`. -/
theorem share_static {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) {c : ℝ → ℝ} (hc : ∀ t, c t ≠ 0) :
    ((∀ μ ν p, curv (mixed a) μ ν p = 0) ↔ a = 0 ∨ a = 1) ∧
      mixed a = toMatrix (breathing fun _ => 2 * a - 1) ∧
      (IsYangMillsOn (flrw c 1) (breathing fun _ => 2 * a - 1) (slab Set.univ 1) ↔ a = 0 ∨ a = 1 / 2 ∨ a = 1) := by
  refine ⟨?_, mixed_eq h0 h1, ?_⟩
  · rw [← flat_iff, mixed_eq h0 h1]
    have d : ∀ (p : Coord 4) i μ, DifferentiableAt ℝ (breathing (fun _ => 2 * a - 1) i μ) p := fun p i μ => (differentiableAt_frame i μ p).const_mul _
    constructor
    · intro h i μ ν p
      have := h μ ν p
      rw [curv_toMatrix (d p)] at this
      exact congrFun (gen_zero this) i
    · intro h μ ν p
      rw [curv_toMatrix (d p)]
      exact Finset.sum_eq_zero fun i _ => by rw [h i μ ν p]; simp
  · rw [yangMills_iff isOpen_univ (fun t _ => hc t) contDiffOn_const]
    simp only [deriv_const', deriv_const, Set.mem_univ, forall_const]
    have e : -2 * (2 * a - 1) * ((2 * a - 1) ^ 2 - 1) = 16 * (a * ((1 / 2 - a) * (a - 1))) := by ring
    rw [e]
    constructor
    · intro h
      have h := (mul_eq_zero.1 h.symm).resolve_left (by norm_num)
      rcases mul_eq_zero.1 h with h | h
      · exact Or.inl h
      · rcases mul_eq_zero.1 h with h | h
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (by linarith))
    · rintro (rfl | rfl | rfl) <;> norm_num

end RH.SphereWaves
