import Vendor.Whole.Dec27.DefectClimb.SlicePath
import Vendor.Whole.Dec23.OneBox.BoxFlux

/-!
# The plane of links turned slowly to its flipped copy

Tom, 2026-12-27: "now use typical configurations to get the exponent down".

`SU(2)`, the slice `a × b × c`. `turned x q θ`: the links of the direction `0` that start on the plane `x₁ = 0`, multiplied by the turn by `θ` about the axis `q` at their site.

* `turned_zero`, `turned_pi`: from `x` at `θ = 0` to the flipped slice at `θ = π`.
* **`plane_axis`**: a slice of action at most `s` has a field of axes on the plane that the links of the plane keep up to `mis = 2√(bc√(2s)) + 2bc√(2s)` (`axis_field_nat`).
* `sAct_turned`: so the turned slices have an action of at most `2 sAct x + 3 |S| mis²`. `dist2_turned`: a step of `δ` in the angle costs at most `3 |S| δ²`.
* **`flip_path`**: the kernel of `m + 1` steps from `x` to the flipped `z`, from below, for a slice `x` of action at most `s`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SlicePath

open MeasureTheory StatementsV3 RH.TransferOperator RH.OneBox RH.FixedBox RH.AxisField RH.SharedLink
open Real

variable {a b c : ℕ}

theorem turnBy_pi_eq (q : SUN 2) (hq : c0 q = 0) : turnBy q hq π = negOne := by
  obtain ⟨h0, h1, h2, h3⟩ := turn_pi q hq
  have e : ((negOne : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) = -1 := rfl
  apply ext_c
  · rw [h0]; simp [c0, e]
  · rw [h1]; simp [c1, e]
  · rw [h2]; simp [c2, e]
  · rw [h3]; simp [c3, e]

/-- The slice with its plane of links turned by `θ`. -/
def turned (x : Links 2 (Fin a × Fin b × Fin c)) (q : Fin b × Fin c → SUN 2) (hq : ∀ y, c0 (q y) = 0) (θ : ℝ) : Links 2 (Fin a × Fin b × Fin c) :=
  fun s i => if i = 0 ∧ (s.1 : ℕ) = 0 then turnBy (q s.2) (hq s.2) θ * x s i else x s i

theorem turned_zero (x : Links 2 (Fin a × Fin b × Fin c)) (q : Fin b × Fin c → SUN 2) (hq : ∀ y, c0 (q y) = 0) : turned x q hq 0 = x := by
  funext s i; unfold turned
  split_ifs
  · rw [turn_zero, one_mul]
  · rfl

theorem turned_pi (x : Links 2 (Fin a × Fin b × Fin c)) (q : Fin b × Fin c → SUN 2) (hq : ∀ y, c0 (q y) = 0) :
    turned x q hq π = twistLinks (RH.OneBox.flip negOne a b c) x := by
  funext s i
  show (if i = 0 ∧ (s.1 : ℕ) = 0 then turnBy (q s.2) (hq s.2) π * x s i else x s i) = (if i = 0 ∧ (s.1 : ℕ) = 0 then negOne else 1) * x s i
  split_ifs
  · rw [turnBy_pi_eq]
  · rw [one_mul]

/-- What the plane's links miss of the axis, for a slice of action `s`. -/
def mis (b c : ℕ) (s : ℝ) : ℝ := 2 * √(b * c * √(2 * s)) + 2 * (b * c * √(2 * s))

theorem mis_nonneg (b c : ℕ) (s : ℝ) : 0 ≤ mis b c s := by unfold mis; positivity

theorem rot_val {n : ℕ} (i : Fin n) : ((finRotate n i : Fin n) : ℕ) = if (i : ℕ) + 1 = n then 0 else (i : ℕ) + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  rw [finRotate_apply]
  have hi := i.2
  split_ifs with h
  · have : i = Fin.last m := Fin.ext (by simp; omega)
    rw [this]; simp
  · rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def]; simp; omega)]

theorem rot_mod {n : ℕ} (hn : 0 < n) (i : ℕ) : finRotate n ⟨i % n, Nat.mod_lt _ hn⟩ = ⟨(i + 1) % n, Nat.mod_lt _ hn⟩ := by
  apply Fin.ext
  rw [rot_val]
  have h := Nat.mod_lt i hn
  show (if i % n + 1 = n then 0 else i % n + 1) = (i + 1) % n
  split_ifs with h1
  · rw [Nat.add_mod, ← Nat.mod_add_mod]
    have : i % n + 1 = n := h1
    rw [Nat.mod_mod, Nat.add_mod_mod, this, Nat.mod_self]
  · rw [← Nat.mod_add_mod i n 1, Nat.mod_eq_of_lt (a := i % n + 1) (by omega)]

theorem sPlaq_size (x : Links 2 (Fin a × Fin b × Fin c)) {s : ℝ} (hs : sAct (sliceSh a b c) x ≤ s) (p : Fin a × Fin b × Fin c) (i j : Fin 3) (hij : i < j) :
    sz (sPlaq (sliceSh a b c) x p i j) ≤ √(2 * s) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sz_sq]
  have h1 : plaq 2 (sPlaq (sliceSh a b c) x p i j) ≤ sAct (sliceSh a b c) x := by
    unfold sAct
    calc _ ≤ ∑ j' ∈ Finset.univ.filter (fun j' : Fin 3 => i < j'), plaq 2 (sPlaq (sliceSh a b c) x p i j') :=
          Finset.single_le_sum (f := fun j' => plaq 2 (sPlaq (sliceSh a b c) x p i j')) (fun _ _ => plaq_nonneg 2 _) (Finset.mem_filter.2 ⟨Finset.mem_univ j, hij⟩)
      _ ≤ ∑ i' : Fin 3, ∑ j' ∈ Finset.univ.filter (fun j' : Fin 3 => i' < j'), plaq 2 (sPlaq (sliceSh a b c) x p i' j') :=
          Finset.single_le_sum (f := fun i' => ∑ j' ∈ Finset.univ.filter (fun j' : Fin 3 => i' < j'), plaq 2 (sPlaq (sliceSh a b c) x p i' j'))
            (fun _ _ => Finset.sum_nonneg fun _ _ => plaq_nonneg 2 _) (Finset.mem_univ i)
      _ ≤ _ := Finset.single_le_sum (f := fun p' => ∑ i' : Fin 3, ∑ j' ∈ Finset.univ.filter (fun j' : Fin 3 => i' < j'), plaq 2 (sPlaq (sliceSh a b c) x p' i' j'))
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => plaq_nonneg 2 _) (Finset.mem_univ p)
  linarith

/-- **The field of axes on the plane of a slice of small action.** -/
theorem plane_axis (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (x : Links 2 (Fin a × Fin b × Fin c)) {s : ℝ} (hs : sAct (sliceSh a b c) x ≤ s) :
    ∃ (q : Fin b × Fin c → SUN 2), (∀ y, c0 (q y) = 0) ∧ ∀ y : Fin b × Fin c,
      sz (q y * x (⟨0, ha⟩, y) 1 * (q (finRotate b y.1, y.2))⁻¹ * (x (⟨0, ha⟩, y) 1)⁻¹) ≤ mis b c s ∧
        sz (q y * x (⟨0, ha⟩, y) 2 * (q (y.1, finRotate c y.2))⁻¹ * (x (⟨0, ha⟩, y) 2)⁻¹) ≤ mis b c s := by
  let P : ℕ → ℕ → Fin a × Fin b × Fin c := fun i j => (⟨0, ha⟩, ⟨i % b, Nat.mod_lt _ hb⟩, ⟨j % c, Nat.mod_lt _ hc⟩)
  have hP1 : ∀ i j, P (i + b) j = P i j ∧ P i (j + c) = P i j := fun i j => by
    constructor <;> simp only [P, Nat.add_mod_right]
  have hpq : ∀ i j, pq (fun i j => x (P i j) 1) (fun i j => x (P i j) 2) i j = sPlaq (sliceSh a b c) x (P i j) 1 2 := fun i j => by
    have e1 : sliceSh a b c 1 (P i j) = P (i + 1) j := by
      show ((⟨0, ha⟩ : Fin a), finRotate b ⟨i % b, Nat.mod_lt _ hb⟩, (⟨j % c, Nat.mod_lt _ hc⟩ : Fin c)) = _
      rw [rot_mod hb]
    have e2 : sliceSh a b c 2 (P i j) = P i (j + 1) := by
      show ((⟨0, ha⟩ : Fin a), (⟨i % b, Nat.mod_lt _ hb⟩ : Fin b), finRotate c ⟨j % c, Nat.mod_lt _ hc⟩) = _
      rw [rot_mod hc]
    rw [sPlaq, e1, e2]; rfl
  obtain ⟨q, h0, h1⟩ := axis_field_nat (f₁ := fun i j => x (P i j) 1) (f₂ := fun i j => x (P i j) 2) (η := √(2 * s)) hb hc (Real.sqrt_nonneg _)
    (fun i j => by rw [hpq]; exact sPlaq_size x hs _ 1 2 (by decide))
    (fun i j => by constructor <;> simp only [(hP1 i j).1, (hP1 i j).2]) (fun i j => by constructor <;> simp only [(hP1 i j).1, (hP1 i j).2])
  refine ⟨fun y => q y.1 y.2, fun y => h0 _ _, fun y => ?_⟩
  have h2 := h1 y.1 y.2 y.1.2 y.2.2
  have hy : P y.1 y.2 = (⟨0, ha⟩, y) := by
    simp only [P, Nat.mod_eq_of_lt y.1.2, Nat.mod_eq_of_lt y.2.2]
  simp only [hy] at h2
  simp only [rot_val]
  exact h2

/-- **The turned slices have a small action too.** -/
theorem sAct_turned (ha : 0 < a) (x : Links 2 (Fin a × Fin b × Fin c)) (q : Fin b × Fin c → SUN 2) (hq : ∀ y, c0 (q y) = 0) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y : Fin b × Fin c, sz (q y * x (⟨0, ha⟩, y) 1 * (q (finRotate b y.1, y.2))⁻¹ * (x (⟨0, ha⟩, y) 1)⁻¹) ≤ M ∧
      sz (q y * x (⟨0, ha⟩, y) 2 * (q (y.1, finRotate c y.2))⁻¹ * (x (⟨0, ha⟩, y) 2)⁻¹) ≤ M) (θ : ℝ) :
    sAct (sliceSh a b c) (turned x q hq θ) ≤ 2 * sAct (sliceSh a b c) x + 3 * Fintype.card (Fin a × Fin b × Fin c) * M ^ 2 := by
  refine sAct_le_of (sliceSh a b c) M (fun p i j hij => ?_) hM
  -- a link that is not in the direction 0 is not turned
  have hne : ∀ (p' : Fin a × Fin b × Fin c) (k : Fin 3), k ≠ 0 → turned x q hq θ p' k = x p' k := fun p' k hk => if_neg fun h => hk h.1
  -- the general shape at a plaquette with one side in the direction 0
  have key : ∀ (j : Fin 3) (y' : Fin b × Fin c), j ≠ 0 → (sliceSh a b c j p).1 = p.1 → (sliceSh a b c j p).2 = y' →
      ((p.1 : ℕ) = 0 → sz (q p.2 * x p j * (q y')⁻¹ * (x p j)⁻¹) ≤ M) → sz (sPlaq (sliceSh a b c) (turned x q hq θ) p 0 j) ≤ sz (sPlaq (sliceSh a b c) x p 0 j) + M := by
    intro j y' hj h1 h2 h3
    unfold sPlaq
    rw [hne _ j hj, hne _ j hj]
    by_cases h0 : (p.1 : ℕ) = 0
    · have e1 : turned x q hq θ p 0 = turnBy (q p.2) (hq p.2) θ * x p 0 := if_pos ⟨rfl, h0⟩
      have e2 : turned x q hq θ (sliceSh a b c j p) 0 = turnBy (q y') (hq y') θ * x (sliceSh a b c j p) 0 := by
        subst h2; exact if_pos ⟨rfl, by rw [h1]; exact h0⟩
      rw [e1, e2]
      have m1 := (turn_mismatch (q p.2) (q y') (hq _) (hq _) (x p j) θ).trans (h3 h0)
      generalize turnBy (q p.2) (hq p.2) θ = R at *
      generalize turnBy (q y') (hq y') θ = R' at *
      generalize x p 0 = A
      generalize x (sliceSh a b c 0 p) j = B
      generalize x (sliceSh a b c j p) 0 = C
      generalize x p j = D at *
      have s1 := sz_mid_le R (A * B * C⁻¹ * D⁻¹) (D * R'⁻¹ * D⁻¹)
      rw [show R * A * B * (R' * C)⁻¹ * D⁻¹ = R * (A * B * C⁻¹ * D⁻¹) * (D * R'⁻¹ * D⁻¹) by group]
      rw [show R * (D * R'⁻¹ * D⁻¹) = R * D * R'⁻¹ * D⁻¹ by group] at s1
      linarith
    · have e1 : turned x q hq θ p 0 = x p 0 := if_neg fun h => h0 h.2
      have e2 : turned x q hq θ (sliceSh a b c j p) 0 = x (sliceSh a b c j p) 0 := if_neg fun h => h0 (by rw [← h1]; exact h.2)
      rw [e1, e2]; linarith
  have hp : (p.1 : ℕ) = 0 → p = (⟨0, ha⟩, p.2) := fun h => Prod.ext (Fin.ext h) rfl
  have cases3 : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by revert i j; decide
  rcases cases3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine key 1 (finRotate b p.2.1, p.2.2) (by decide) rfl rfl fun h0 => ?_
    have := (h p.2).1; rw [← hp h0] at this; exact this
  · refine key 2 (p.2.1, finRotate c p.2.2) (by decide) rfl rfl fun h0 => ?_
    have := (h p.2).2; rw [← hp h0] at this; exact this
  · unfold sPlaq
    rw [hne _ 1 (by decide), hne _ 2 (by decide), hne _ 1 (by decide), hne _ 2 (by decide)]; linarith

theorem dist2_turned (x : Links 2 (Fin a × Fin b × Fin c)) (q : Fin b × Fin c → SUN 2) (hq : ∀ y, c0 (q y) = 0) (θ₁ θ₂ : ℝ) :
    dist2 (turned x q hq θ₁) (turned x q hq θ₂) ≤ 3 * Fintype.card (Fin a × Fin b × Fin c) * (θ₂ - θ₁) ^ 2 := by
  have h1 : ∀ (s : Fin a × Fin b × Fin c) (i : Fin 3), sz (turned x q hq θ₂ s i * (turned x q hq θ₁ s i)⁻¹) ^ 2 ≤ (θ₂ - θ₁) ^ 2 := fun s i => by
    unfold turned
    split_ifs
    · have h := pow_le_pow_left₀ (sz_nonneg _) (turn_step (q s.2) (hq s.2) θ₁ θ₂) 2
      rw [sq_abs] at h
      rwa [show turnBy (q s.2) (hq s.2) θ₂ * x s i * (turnBy (q s.2) (hq s.2) θ₁ * x s i)⁻¹ = turnBy (q s.2) (hq s.2) θ₂ * (turnBy (q s.2) (hq s.2) θ₁)⁻¹ by group]
    · rw [mul_inv_cancel, sz_one, zero_pow two_ne_zero]; positivity
  unfold dist2
  calc _ ≤ ∑ _s : Fin a × Fin b × Fin c, ∑ _i : Fin 3, (θ₂ - θ₁) ^ 2 := Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun i _ => h1 s i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **The slow flip**: `m + 1` steps from a slice `x` of action at most `s` to the flipped `z`. -/
theorem flip_path (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {β : ℝ} (hβ : 0 ≤ β) {r : ℝ} (hr : 0 ≤ r) {m : ℕ} (hm : 0 < m) (x z : Links 2 (Fin a × Fin b × Fin c)) {s : ℝ}
    (hs : sAct (sliceSh a b c) x ≤ s) :
    ((sunHaar 2).real (ball r) ^ Fintype.card (Fin a × Fin b × Fin c) *
        exp (-(β * (2 * (2 * s + 3 * Fintype.card (Fin a × Fin b × Fin c) * mis b c s ^ 2) + 3 * Fintype.card (Fin a × Fin b × Fin c) * (π / m) ^ 2 + 96 * Fintype.card (Fin a × Fin b × Fin c) * r ^ 2))) *
        (sunHaar 2).real (ball r) ^ (3 * Fintype.card (Fin a × Fin b × Fin c))) ^ m *
      (exp (-(27 * (β * (Fintype.card (Fin a × Fin b × Fin c) * r ^ 2)))) * siteKernel 2 (sliceSh a b c) β (x, z) ^ 2) ≤
      iter (linkHaar 2 (Fin a × Fin b × Fin c)) (siteKernel 2 (sliceSh a b c) β) m (x, twistLinks (RH.OneBox.flip negOne a b c) z) := by
  obtain ⟨q, hq, hax⟩ := plane_axis ha hb hc x hs
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hS : ∀ θ, sAct (sliceSh a b c) (turned x q hq θ) ≤ 2 * s + 3 * Fintype.card (Fin a × Fin b × Fin c) * mis b c s ^ 2 := fun θ =>
    (sAct_turned ha x q hq (mis_nonneg b c s) hax θ).trans (by linarith)
  let p : ℕ → Links 2 (Fin a × Fin b × Fin c) := fun k => turned x q hq (π * k / m)
  have hp0 : p 0 = x := by show turned x q hq (π * (0 : ℕ) / m) = x; rw [Nat.cast_zero, mul_zero, zero_div, turned_zero]
  have hpm : p m = twistLinks (RH.OneBox.flip negOne a b c) x := by
    show turned x q hq (π * m / m) = _; rw [mul_div_cancel_right₀ _ hm0.ne', turned_pi]
  refine tube (fun p => siteKernel_pos β p) (by positivity) (by positivity) (by positivity) _ m (fun k => {u | Near r (p k) u}) (fun k => (near_volume r (p k)).1) (fun k => (near_volume r (p k)).2.ge)
    (fun k _ u hu v hv => ?_) (fun u hu => ?_) x (by show Near r (p 0) x; rw [hp0]; exact near_self hr x)
  · refine le_trans ?_ (kernel_near (sliceSh a b c) hβ hr hu hv)
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hβ))) (by positivity)
    have d := dist2_turned x q hq (π * k / m) (π * (k + 1 : ℕ) / m)
    rw [show π * ((k + 1 : ℕ) : ℝ) / m - π * k / m = π / m by push_cast; ring] at d
    linarith [hS (π * k / m), hS (π * (k + 1 : ℕ) / m)]
  · have hu' : Near r (twistLinks (RH.OneBox.flip negOne a b c) x) u := by rw [← hpm]; exact hu
    have := kernel_square (sliceSh a b c) hβ hr (z := twistLinks (RH.OneBox.flip negOne a b c) z) hu'
    rwa [siteKernel_twist (centreTwist_flip negOne_central negOne_sq a b c)] at this

end RH.SlicePath

end
