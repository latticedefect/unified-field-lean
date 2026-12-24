import Vendor.Whole.Dec24.GravityLaw.Calculus

/-!
# First partials of functions of `(r, c)` on the Kerr chart

`Jet f p x y` says that `f` on `ℝ⁴` is differentiable at `p` with partials `(0, x, y, 0)`: the shape of every metric component
and Christoffel symbol of a stationary axisymmetric metric in the coordinates `(t, r, c, φ)`. The rules for sums, products,
powers and quotients are given in this form.

On the proof path: the curvature of the Kerr ansatz is computed from the definitions by these rules.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.KerrVacuum

open RH.GravityLaw.Calculus

/-- `f` is differentiable at `p` with partial derivatives `(0, x, y, 0)`. -/
structure Jet (f : Coord 4 → ℝ) (p : Coord 4) (x y : ℝ) : Prop where
  diff : DifferentiableAt ℝ f p
  part : ∀ i, coordPartial i f p = (![0, x, y, 0] : Fin 4 → ℝ) i

namespace Jet

variable {f g : Coord 4 → ℝ} {p : Coord 4} {x y x' y' : ℝ}

theorem congr (hf : Jet f p x y) (hx : x = x') (hy : y = y') : Jet f p x' y' := hx ▸ hy ▸ hf

theorem const (k : ℝ) (p : Coord 4) : Jet (fun _ => k) p 0 0 :=
  ⟨differentiableAt_const _, fun i => by fin_cases i <;> simp⟩

theorem radial {h : ℝ → ℝ} {h' : ℝ} (hh : HasDerivAt h h' (p 1)) : Jet (fun q => h (q 1)) p h' 0 where
  diff := hh.differentiableAt.comp p (differentiableAt_apply 1 p)
  part i := by rw [coordPartial_coord_fun h i 1 p, hh.deriv]; fin_cases i <;> simp

theorem r (p : Coord 4) : Jet (fun q => q 1) p 1 0 := radial (h := fun s => s) (hasDerivAt_id (p 1))

theorem c (p : Coord 4) : Jet (fun q => q 2) p 0 1 where
  diff := differentiableAt_apply 2 p
  part i := by
    rw [coordPartial_coord_fun (fun s => s) i 2 p, deriv_id'']; fin_cases i <;> simp

theorem add (hf : Jet f p x y) (hg : Jet g p x' y') : Jet (fun q => f q + g q) p (x + x') (y + y') :=
  ⟨hf.diff.fun_add hg.diff, fun i => by
    rw [coordPartial_add hf.diff hg.diff, hf.part, hg.part]; fin_cases i <;> simp⟩

theorem sub (hf : Jet f p x y) (hg : Jet g p x' y') : Jet (fun q => f q - g q) p (x - x') (y - y') :=
  ⟨hf.diff.fun_sub hg.diff, fun i => by
    rw [coordPartial_sub hf.diff hg.diff, hf.part, hg.part]; fin_cases i <;> simp⟩

theorem neg (hf : Jet f p x y) : Jet (fun q => -f q) p (-x) (-y) :=
  ⟨hf.diff.fun_neg, fun i => by rw [coordPartial_neg, hf.part]; fin_cases i <;> simp⟩

theorem mul (hf : Jet f p x y) (hg : Jet g p x' y') :
    Jet (fun q => f q * g q) p (x * g p + f p * x') (y * g p + f p * y') :=
  ⟨hf.diff.fun_mul hg.diff, fun i => by
    rw [coordPartial_mul hf.diff hg.diff, hf.part, hg.part]; fin_cases i <;> simp⟩

theorem div (hf : Jet f p x y) (hg : Jet g p x' y') (h0 : g p ≠ 0) :
    Jet (fun q => f q / g q) p ((x * g p - f p * x') / g p ^ 2) ((y * g p - f p * y') / g p ^ 2) :=
  ⟨by simpa only [div_eq_mul_inv] using hf.diff.fun_mul (hg.diff.fun_inv h0), fun i => by
    rw [coordPartial_div hf.diff hg.diff h0, hf.part, hg.part]; fin_cases i <;> simp⟩

theorem pow (hf : Jet f p x y) (m : ℕ) (k : ℝ) (hk : k = (m : ℝ) + 1) :
    Jet (fun q => f q ^ (m + 1)) p (k * f p ^ m * x) (k * f p ^ m * y) :=
  ⟨hf.diff.fun_pow _, fun i => by
    rw [coordPartial_pow hf.diff, hf.part, hk]; fin_cases i <;> simp⟩

theorem pow2 (hf : Jet f p x y) : Jet (fun q => f q ^ 2) p (2 * f p * x) (2 * f p * y) :=
  (hf.pow 1 2 (by norm_num)).congr (by ring) (by ring)

theorem pow3 (hf : Jet f p x y) : Jet (fun q => f q ^ 3) p (3 * f p ^ 2 * x) (3 * f p ^ 2 * y) := hf.pow 2 3 (by norm_num)
theorem pow4 (hf : Jet f p x y) : Jet (fun q => f q ^ 4) p (4 * f p ^ 3 * x) (4 * f p ^ 3 * y) := hf.pow 3 4 (by norm_num)
theorem pow5 (hf : Jet f p x y) : Jet (fun q => f q ^ 5) p (5 * f p ^ 4 * x) (5 * f p ^ 4 * y) := hf.pow 4 5 (by norm_num)
theorem pow6 (hf : Jet f p x y) : Jet (fun q => f q ^ 6) p (6 * f p ^ 5 * x) (6 * f p ^ 5 * y) := hf.pow 5 6 (by norm_num)

end Jet

end RH.GravityLaw.KerrVacuum
