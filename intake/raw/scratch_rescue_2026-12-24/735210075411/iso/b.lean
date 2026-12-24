import Mathlib
theorem prod_two {γ : Type} {u : ℕ → ℝ} {v : γ → ℝ} {s : ℝ} (hu : Summable fun n => |u n|) (hv : Summable fun k => |v k|) (h : HasSum v s) :
    (Summable fun x : ℕ × γ => |u x.1| * |v x.2|) ∧ HasSum (fun x : ℕ × γ => u x.1 * v x.2) ((∑' n, u n) * s) := by
  have hp : Summable fun x : ℕ × γ => |u x.1| * |v x.2| := hu.mul_of_nonneg hv (fun _ => abs_nonneg _) fun _ => abs_nonneg _
  exact ⟨hp, (Summable.of_norm hu).hasSum.mul h (Summable.of_norm (hp.congr fun x => (abs_mul _ _).symm))⟩
