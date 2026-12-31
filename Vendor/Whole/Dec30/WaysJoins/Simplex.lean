import Vendor.Whole.Dec24.GravityLaw.Linearised.Variation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# One simplex of the lattice, by its lengths

Tom, 2026-12-30: "okay how do we join and strenthen and update the viewer please with all this".

First of four files (`Simplex`, `ReggeTable`, `ReggeTableB`, `Regge`) that prove what was computed: the curvature of the ways is Regge's. A simplex of four dimensions is given by the squares of its ten edges.

* `gramOf`, `normals`, **`dihedral`**: its angles at the ten triangles. `area`, **`area_pull`**: how the area of a triangle changes with the square of a side.
* `inv_rate`, `arccos_rate`, **`normals_rate`**: the first change of the products of its normals under any change of the ten squares, at the simplex with one diagonal of length² 4 and nine edges of length² 2: `½ Σ N_ip N_jq ψ_pq`.
* `vert`, `vert_flat`: the 24 simplices of a site have that shape: the three 16-cells of the lattice, each cut along one diagonal into eight.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Matrix Filter Topology

/-! ## 1. A simplex by the squares of its edges -/

/-- The products of the four edges that start at the vertex 0, from the squares `s i j` of the lengths of all ten. -/
def gramOf (s : Fin 5 → Fin 5 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b => (s 0 a.succ + s 0 b.succ - s a.succ b.succ) / 2

/-- The four edges as differences of vertices. -/
def bary : Matrix (Fin 5) (Fin 4) ℝ := !![-1, -1, -1, -1; 1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The products of the normals of the five faces, the face `i` being the one without the vertex `i`. -/
def normals (s : Fin 5 → Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ := bary * (gramOf s)⁻¹ * baryᵀ

/-- **The angle of the simplex at the triangle without the vertices `i` and `j`**, between the two faces that meet there. -/
def dihedral (s : Fin 5 → Fin 5 → ℝ) (i j : Fin 5) : ℝ := Real.arccos (-normals s i j / √(normals s i i * normals s j j))

/-- The area of a triangle by the squares of its sides (Heron). -/
def area (a b c : ℝ) : ℝ := √(4 * a * b - (a + b - c) ^ 2) / 4

/-- How the area changes with the square of the first side. -/
def pull (a b c : ℝ) : ℝ := (b + c - a) / (4 * √(4 * a * b - (a + b - c) ^ 2))

theorem area_pull {a b c : ℝ} (h : 0 < 4 * a * b - (a + b - c) ^ 2) : HasDerivAt (fun x => area x b c) (pull a b c) a := by
  have d : HasDerivAt (fun x : ℝ => 4 * x * b - (x + b - c) ^ 2) (2 * (b + c - a)) a := by
    have h1 : HasDerivAt (fun x : ℝ => 4 * x * b) (4 * b) a := by simpa using ((hasDerivAt_id a).const_mul 4).mul_const b
    have h2 : HasDerivAt (fun x : ℝ => (x + b - c) ^ 2) (2 * (a + b - c)) a := by simpa using (((hasDerivAt_id a).add_const b).sub_const c).fun_pow 2
    exact (h1.sub h2).congr_deriv (by ring)
  refine ((d.sqrt h.ne').div_const 4).congr_deriv ?_
  rw [pull]; have := (Real.sqrt_pos.2 h).ne'; field_simp; try ring

/-- The simplex that the lattice is made of: a diagonal of length² 4 from 0 to 1, and nine edges of length² 2. -/
def flatZ : Matrix (Fin 5) (Fin 5) ℤ := !![0, 4, 2, 2, 2; 4, 0, 2, 2, 2; 2, 2, 0, 2, 2; 2, 2, 2, 0, 2; 2, 2, 2, 2, 0]
def flatS : Fin 5 → Fin 5 → ℝ := fun i j => flatZ i j

/-- Twice the products of its normals. -/
def normZ : Matrix (Fin 5) (Fin 5) ℤ := !![2, 1, -1, -1, -1; 1, 2, -1, -1, -1; -1, -1, 2, 0, 0; -1, -1, 0, 2, 0; -1, -1, 0, 0, 2]

def flatInv : Matrix (Fin 4) (Fin 4) ℝ := !![1, -1/2, -1/2, -1/2; -1/2, 1, 0, 0; -1/2, 0, 1, 0; -1/2, 0, 0, 1]

theorem flat_mul : flatInv * gramOf flatS = 1 ∧ gramOf flatS * flatInv = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [flatInv, gramOf, flatS, flatZ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem flat_inv : (gramOf flatS)⁻¹ = flatInv := Matrix.inv_eq_left_inv flat_mul.1

theorem flat_det : (gramOf flatS).det ≠ 0 := by
  intro h; have := congrArg Matrix.det flat_mul.1; rw [det_mul, h, mul_zero, det_one] at this; exact zero_ne_one this

theorem flat_normals (i j : Fin 5) : normals flatS i j = (normZ i j : ℝ) / 2 := by
  rw [normals, flat_inv]; fin_cases i <;> fin_cases j <;> simp [bary, flatInv, normZ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-! ## 2. The first change of its angles -/

/-- The first change of an inverse. -/
theorem inv_rate {E K : Matrix (Fin 4) (Fin 4) ℝ} (hE : E.det ≠ 0) (a b : Fin 4) : HasDerivAt (fun t : ℝ => (E + t • K)⁻¹ a b) (-(E⁻¹ * K * E⁻¹) a b) 0 := by
  have ct := RH.GravityLaw.Linearised.continuousAt_inv_apply hE (fun _ => K) (0 : RH.GravityLaw.Coord 4)
  have ev := RH.GravityLaw.Linearised.eventually_det_ne hE (fun _ => K) (0 : RH.GravityLaw.Coord 4)
  simp only [RH.GravityLaw.Linearised.perturb] at ct ev
  have g : ContinuousAt (fun t : ℝ => (E⁻¹ * K * (E + t • K)⁻¹) a b) 0 := by
    simp only [Matrix.mul_apply (M := E⁻¹ * K)]; exact tendsto_finsetSum _ fun c _ => (ct c b).const_mul _
  have e : ∀ᶠ t in 𝓝 (0 : ℝ), (E + t • K)⁻¹ a b = E⁻¹ a b - t * (E⁻¹ * K * (E + t • K)⁻¹) a b := ev.mono fun t ht => by
    have u : IsUnit (E + t • K).det := isUnit_iff_ne_zero.2 ht
    have : (E + t • K)⁻¹ = E⁻¹ - t • (E⁻¹ * K * (E + t • K)⁻¹) := by
      have q : E⁻¹ * ((E + t • K) * (E + t • K)⁻¹) = (E + t • K)⁻¹ + t • (E⁻¹ * K * (E + t • K)⁻¹) := by
        rw [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hE), Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv _ u, Matrix.mul_one] at q; exact eq_sub_of_add_eq q.symm
    conv_lhs => rw [this]
    simp [Matrix.sub_apply, Matrix.smul_apply]
  have d : HasDerivAt (fun t : ℝ => t * (E⁻¹ * K * (E + t • K)⁻¹) a b) ((E⁻¹ * K * E⁻¹) a b) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have : Tendsto (fun t : ℝ => (E⁻¹ * K * (E + t • K)⁻¹) a b) (𝓝[≠] 0) (𝓝 ((E⁻¹ * K * E⁻¹) a b)) := by
      have := g.tendsto; simp only [zero_smul, add_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]; rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  exact ((d.const_sub (E⁻¹ a b)).congr_of_eventuallyEq e).congr_deriv (by simp)

/-- The first change of an angle whose two normals have length 1. -/
theorem arccos_rate {f g h : ℝ → ℝ} {f' g' h' c : ℝ} (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) (hh : HasDerivAt h h' 0) (f0 : f 0 = c) (g0 : g 0 = 1) (h0 : h 0 = 1) (c1 : c ^ 2 < 1) :
    HasDerivAt (fun t => Real.arccos (-f t / √(g t * h t))) ((f' - c * (g' + h') / 2) / √(1 - c ^ 2)) 0 := by
  have p : HasDerivAt (fun t => g t * h t) (g' + h') 0 := (hg.mul hh).congr_deriv (by rw [g0, h0]; ring)
  have q : HasDerivAt (fun t => √(g t * h t)) ((g' + h') / 2) 0 := (p.sqrt (by rw [g0, h0]; norm_num)).congr_deriv (by rw [g0, h0]; norm_num)
  have r : HasDerivAt (fun t => -f t / √(g t * h t)) (-(f' - c * (g' + h') / 2)) 0 := (hf.fun_neg.fun_div q (by rw [g0, h0]; norm_num)).congr_deriv (by rw [f0, g0, h0]; norm_num; ring)
  have v : -f 0 / √(g 0 * h 0) = -c := by rw [f0, g0, h0]; norm_num
  have a := (Real.hasDerivAt_arccos (x := -f 0 / √(g 0 * h 0)) (by rw [v]; nlinarith) (by rw [v]; nlinarith)).comp (0 : ℝ) r
  refine a.congr_deriv ?_
  rw [v, neg_sq]; ring

/-- The first change of the products of the normals under a change `ψ` of the squares of the edges. -/
def normRate (ψ : Fin 5 → Fin 5 → ℝ) (i j : Fin 5) : ℝ := ∑ p, ∑ q, (normZ i p : ℝ) * normZ j q * ψ p q / 8

/-- `bary · flatInv`: the normals against the four edges. -/
theorem bary_flat : bary * flatInv = Matrix.of fun i a => (normZ i a.succ : ℝ) / 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bary, flatInv, normZ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem flat_bary : flatInv * baryᵀ = Matrix.of fun a j => (normZ j a.succ : ℝ) / 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bary, flatInv, normZ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem normZ_row : ∀ i, normZ i 0 + normZ i 1 + normZ i 2 + normZ i 3 + normZ i 4 = 0 := by decide

theorem normals_algebra {ψ : Fin 5 → Fin 5 → ℝ} (h0 : ∀ i, ψ i i = 0) (hs : ∀ i j, ψ i j = ψ j i) (i j : Fin 5) : ∑ b, (∑ a, bary i a * -(flatInv * gramOf ψ * flatInv) a b) * bary j b = normRate ψ i j := by
  have e : ∑ b, (∑ a, bary i a * -(flatInv * gramOf ψ * flatInv) a b) * bary j b = -((bary * flatInv) * gramOf ψ * (flatInv * baryᵀ)) i j := by
    have : (bary * flatInv) * gramOf ψ * (flatInv * baryᵀ) = bary * (flatInv * gramOf ψ * flatInv) * baryᵀ := by simp only [Matrix.mul_assoc]
    rw [this, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_apply, Matrix.transpose_apply, ← neg_mul, ← Finset.sum_neg_distrib]; congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  have row : ∀ i, (normZ i 0 : ℝ) = -(normZ i 1 + normZ i 2 + normZ i 3 + normZ i 4) := fun i => by
    have : ((normZ i 0 + normZ i 1 + normZ i 2 + normZ i 3 + normZ i 4 : ℤ) : ℝ) = 0 := by exact_mod_cast normZ_row i
    push_cast at this; linarith
  have ri := row i; have rj := row j; clear row
  rw [e, bary_flat, flat_bary, normRate]
  simp only [Matrix.mul_apply, Matrix.of_apply, gramOf, Fin.sum_univ_four, Fin.sum_univ_five]
  simp only [show Fin.succ (0 : Fin 4) = 1 from rfl, show Fin.succ (1 : Fin 4) = 2 from rfl, show Fin.succ (2 : Fin 4) = 3 from rfl, show Fin.succ (3 : Fin 4) = 4 from rfl]
  generalize (normZ i 1 : ℝ) = a1 at *; generalize (normZ i 2 : ℝ) = a2 at *; generalize (normZ i 3 : ℝ) = a3 at *; generalize (normZ i 4 : ℝ) = a4 at *
  generalize (normZ j 1 : ℝ) = b1 at *; generalize (normZ j 2 : ℝ) = b2 at *; generalize (normZ j 3 : ℝ) = b3 at *; generalize (normZ j 4 : ℝ) = b4 at *
  rw [ri, rj, h0 0, h0 1, h0 2, h0 3, h0 4, hs 1 0, hs 2 0, hs 3 0, hs 4 0, hs 2 1, hs 3 1, hs 4 1, hs 3 2, hs 4 2, hs 4 3]; ring

theorem normals_rate {ψ : Fin 5 → Fin 5 → ℝ} (h0 : ∀ i, ψ i i = 0) (hs : ∀ i j, ψ i j = ψ j i) (i j : Fin 5) : HasDerivAt (fun t : ℝ => normals (fun p q => flatS p q + t * ψ p q) i j) (normRate ψ i j) 0 := by
  have g : ∀ t : ℝ, gramOf (fun p q => flatS p q + t * ψ p q) = gramOf flatS + t • gramOf ψ := fun t => by
    ext a b; simp [gramOf]; ring
  have e : ∀ t : ℝ, normals (fun p q => flatS p q + t * ψ p q) i j = ∑ b, (∑ a, bary i a * (gramOf flatS + t • gramOf ψ)⁻¹ a b) * bary j b := fun t => by
    rw [normals, g, Matrix.mul_apply]; exact Finset.sum_congr rfl fun b _ => by rw [Matrix.mul_apply, Matrix.transpose_apply]
  simp only [e]
  refine (HasDerivAt.fun_sum fun b _ => (HasDerivAt.fun_sum fun a _ => (inv_rate flat_det a b).const_mul (bary i a)).mul_const (bary j b)).congr_deriv ?_
  rw [flat_inv]; exact normals_algebra h0 hs i j

/-! ## 3. The simplices of the lattice, and their tables -/

/-- Checking a table over five vertices. -/
theorem all_five {p : Fin 5 → Fin 5 → Fin 5 → Fin 5 → Fin 5 → Bool} (h : ((List.finRange 5).all fun i => (List.finRange 5).all fun j => (List.finRange 5).all fun l => (List.finRange 5).all fun m => (List.finRange 5).all fun n => p i j l m n) = true) (i j l m n : Fin 5) : p i j l m n = true := by
  have a := List.all_eq_true.1 h i (List.mem_finRange i); have a := List.all_eq_true.1 a j (List.mem_finRange j); have a := List.all_eq_true.1 a l (List.mem_finRange l)
  have a := List.all_eq_true.1 a m (List.mem_finRange m); exact List.all_eq_true.1 a n (List.mem_finRange n)

abbrev V4 := Fin 4 → ℤ

/-- The diagonals along which the three 16-cells of a site are cut. -/
def spine : Fin 3 → V4 := ![![2, 0, 0, 0], ![1, 1, 1, 1], ![1, 1, 1, -1]]

/-- One of the two vertices of each of the other three axes of a cell. -/
def leg : Fin 3 → Fin 3 → V4 := ![![![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1]], ![![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1]], ![![0, 1, 1, 0], ![1, 0, 1, 0], ![1, 1, 0, 0]]]

def pick (c k : Fin 3) (s : Fin 2) : V4 := if s = 0 then leg c k else spine c - leg c k

/-- The five vertices of the simplex `(c, s)`: the two ends of the diagonal of the cell `c`, and an end of each of the other three axes. -/
def vert (c : Fin 3) (s₁ s₂ s₃ : Fin 2) : Fin 5 → V4 := ![0, spine c, pick c 0 s₁, pick c 1 s₂, pick c 2 s₃]

/-- Every simplex has the shape `flatS`: a diagonal of length² 4 and nine ways. -/
theorem vert_flat : ∀ c s₁ s₂ s₃ i j, ∑ a, (vert c s₁ s₂ s₃ j a - vert c s₁ s₂ s₃ i a) ^ 2 = flatZ i j := by
  intro c s₁ s₂ s₃; fin_cases c <;> fin_cases s₁ <;> fin_cases s₂ <;> fin_cases s₃ <;> (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel)

/-- The five vertices are all different, and `m` comes before `n`. -/
def five (i j l m n : Fin 5) : Bool := decide (({i, j, l, m, n} : Finset (Fin 5)).card = 5) && decide (m < n)

/-- What a triangle and an angle of the flat simplex weigh, twelve times. -/
def weightZ (i j m n : Fin 5) : ℤ := if flatZ i j = 4 then 0 else if normZ m n = 0 then 3 else 2


theorem angle_table : ∀ i j l m n, five i j l m n = true → (normZ m n = 1 ∨ normZ m n = -1 ∨ normZ m n = 0) ∧ normZ m m = 2 ∧ normZ n n = 2 := fun i j l m n h => by
  have := all_five (p := fun i j l m n => !five i j l m n || decide ((normZ m n = 1 ∨ normZ m n = -1 ∨ normZ m n = 0) ∧ normZ m m = 2 ∧ normZ n n = 2)) (by decide +kernel) i j l m n
  rw [h] at this; exact of_decide_eq_true (by simpa only [Bool.not_true, Bool.false_or] using this)

theorem weight_table : ∀ i j l m n, five i j l m n = true → (normZ m m = 2 ∧ normZ n n = 2) ∧ ((flatZ i j = 2 ∧ flatZ i l = 2 ∧ flatZ j l = 2 ∧ (normZ m n = 1 ∨ normZ m n = -1)) ∨ (flatZ i j = 2 ∧ flatZ i l = 2 ∧ flatZ j l = 4 ∧ normZ m n = 0) ∨ (flatZ i j = 2 ∧ flatZ i l = 4 ∧ flatZ j l = 2 ∧ normZ m n = 0) ∨ (flatZ i j = 4 ∧ flatZ i l = 2 ∧ flatZ j l = 2 ∧ normZ m n = 0)) := fun i j l m n h => by
  have := all_five (p := fun i j l m n => !five i j l m n || decide ((normZ m m = 2 ∧ normZ n n = 2) ∧ ((flatZ i j = 2 ∧ flatZ i l = 2 ∧ flatZ j l = 2 ∧ (normZ m n = 1 ∨ normZ m n = -1)) ∨ (flatZ i j = 2 ∧ flatZ i l = 2 ∧ flatZ j l = 4 ∧ normZ m n = 0) ∨ (flatZ i j = 2 ∧ flatZ i l = 4 ∧ flatZ j l = 2 ∧ normZ m n = 0) ∨ (flatZ i j = 4 ∧ flatZ i l = 2 ∧ flatZ j l = 2 ∧ normZ m n = 0)))) (by decide +kernel) i j l m n
  rw [h] at this; exact of_decide_eq_true (by simpa only [Bool.not_true, Bool.false_or] using this)

end RH.WaysJoins
