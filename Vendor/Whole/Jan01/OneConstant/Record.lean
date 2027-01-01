import Vendor.Whole.Dec31.CascadeBoxes.ThirdLaw
import Vendor.Whole.Jan01.Snap.Snap

/-!
# How an outcome becomes a record: the readout is what is left when something else has been told

**In plain words.** The tree's readout keeps the weights and erases the links between the outcomes (`RH.MeasurementFrobenius.readout`, `RH.Snap.snap`). Nothing so far said where the links go. Let the system and a second body evolve together so that the body's state depends on the outcome. Look at the system alone:
it has been read out, to the extent that the body's states can be told apart.

* `write r`: the body ends in the state `r i` if the system is in `i`. `write_iso`: for states of length one nothing is lost in this step. `told r ρ`: the two together afterwards.
* **`told_alone`**: the system alone has `ρᵢⱼ` times the overlap `⟨rⱼ, rᵢ⟩`.
* **`record_iff`**: every state is read out completely exactly when no two of the body's states overlap. That is what a record is.
* **`record_is_readout`**: a body with two states, told a sign `±1`, leaves the system in the tree's Frobenius readout with that sign.
* **`many_copies`**: if each of `N` bodies can tell two outcomes apart only a little, the link between them goes to zero as `N` grows.
* **`agree`**: a perfect record and the system always say the same, and say `i` with the weight `ρᵢᵢ`. So two readers of the two never differ.

**What this does not answer.** Every outcome with a weight is still there, with its weight (`agree`). Why one reader sees one of them is not in these theorems, nor in the tree.

Used by name: `RH.CascadeBoxes.trB`, `RH.Snap.readout_z2`. The question is from `Musings.md` of github.com/emad-ii/physics. **Triviality check.** Two lines of sums; the argument is known as decoherence. What is joined is that the tree's readout is an ordinary evolution with a second body, seen from one side.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneConstant

open Matrix RH.CascadeBoxes

open scoped Topology

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The step that tells the body: `|i⟩ ↦ |i⟩ r i`. -/
def write (r : m → n → ℂ) : Matrix (m × n) m ℂ := fun p i => if p.1 = i then r i p.2 else 0

/-- The overlap of two of the body's states. -/
def overlap (r : m → n → ℂ) (i j : m) : ℂ := ∑ k, r i k * star (r j k)

/-- System and body after the step. -/
def told (r : m → n → ℂ) (ρ : Matrix m m ℂ) : Matrix (m × n) (m × n) ℂ := write r * ρ * (write r)ᴴ

omit [Fintype n] [DecidableEq n] in
theorem told_apply (r : m → n → ℂ) (ρ : Matrix m m ℂ) (p q : m × n) : told r ρ p q = r p.1 p.2 * ρ p.1 q.1 * star (r q.1 q.2) := by
  simp [told, write, Matrix.mul_apply, conjTranspose_apply, apply_ite]

omit [DecidableEq n] in
/-- **Nothing is lost when the body is told.** -/
theorem write_iso {r : m → n → ℂ} (h : ∀ i, overlap r i i = 1) : (write r)ᴴ * write r = 1 := by
  ext i j
  have e : ∀ k : n, ∑ a : m, star (write r (a, k) i) * write r (a, k) j = if i = j then r i k * star (r i k) else 0 := fun k => by
    by_cases hij : i = j
    · subst hij; simp [write, apply_ite, mul_comm]
    · simp [write, apply_ite, hij, Ne.symm hij]
  rw [Matrix.mul_apply, Fintype.sum_prod_type_right]
  simp only [conjTranspose_apply, e]
  by_cases hij : i = j
  · subst hij; simpa [overlap] using h i
  · simp [hij]

omit [DecidableEq n] in
/-- **The system alone after the body has been told**: each link times the overlap of the two records. -/
theorem told_alone (r : m → n → ℂ) (ρ : Matrix m m ℂ) (i j : m) : trB (told r ρ) i j = overlap r i j * ρ i j := by
  simp only [trB, told_apply, overlap, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **A record is a body whose states do not overlap**: exactly then every state of the system is read out completely. -/
theorem record_iff {r : m → n → ℂ} (h : ∀ i, overlap r i i = 1) : (∀ ρ, trB (told r ρ) = diagonal fun i => ρ i i) ↔ ∀ i j, i ≠ j → overlap r i j = 0 := by
  constructor
  · intro H i j hij
    have := congrFun (congrFun (H (Matrix.of fun _ _ => 1)) i) j
    rwa [told_alone, Matrix.of_apply, mul_one, diagonal_apply_ne _ hij] at this
  · intro H ρ
    ext i j
    rw [told_alone]
    by_cases hij : i = j
    · subst hij; rw [h, one_mul, diagonal_apply_eq]
    · rw [H i j hij, zero_mul, diagonal_apply_ne _ hij]

/-- **The Frobenius readout with a sign is this, with a body of two states.** -/
theorem record_is_readout (b : m → Bool) (ρ : Matrix m m ℚ) :
    trB (told (fun i => (Pi.single (b i) 1 : Bool → ℂ)) (ρ.map fun x => (x : ℂ))) = (RH.MeasurementFrobenius.readout (diagonal fun i => if b i then -1 else 1) ρ).map fun x => (x : ℂ) := by
  rw [RH.Snap.readout_z2]
  ext i j
  rw [told_alone]
  cases hi : b i <;> cases hj : b j <;> simp [overlap, hi, hj, Pi.single_apply]

/-- **Many weak records are one record**: after `N` bodies the link is `cᴺ` times what it was, and goes to zero if `|c| < 1`. -/
theorem many_copies (r : m → n → ℂ) (ρ : Matrix m m ℂ) (i j : m) :
    (∀ N : ℕ, ((fun σ => trB (told r σ))^[N] ρ) i j = overlap r i j ^ N * ρ i j) ∧ (‖overlap r i j‖ < 1 → Filter.Tendsto (fun N : ℕ => ((fun σ => trB (told r σ))^[N] ρ) i j) Filter.atTop (𝓝 0)) := by
  have h : ∀ N : ℕ, ((fun σ => trB (told r σ))^[N] ρ) i j = overlap r i j ^ N * ρ i j := fun N => by
    induction N with
    | zero => simp
    | succ N ih => rw [Function.iterate_succ_apply', told_alone, ih, pow_succ]; ring
  refine ⟨h, fun hc => ?_⟩
  simp only [h]
  simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).mul_const (ρ i j)

/-- **A perfect record and the system always agree**, and say `i` with the weight `ρᵢᵢ`. -/
theorem agree (ρ : Matrix m m ℂ) (i k : m) : told (fun i => (Pi.single i 1 : m → ℂ)) ρ (i, k) (i, k) = if i = k then ρ i i else 0 := by
  rw [told_apply]
  by_cases h : i = k
  · subst h; simp
  · simp [h, Ne.symm h]

end RH.OneConstant

#print axioms RH.OneConstant.write_iso
#print axioms RH.OneConstant.told_alone
#print axioms RH.OneConstant.record_iff
#print axioms RH.OneConstant.record_is_readout
#print axioms RH.OneConstant.many_copies
#print axioms RH.OneConstant.agree
