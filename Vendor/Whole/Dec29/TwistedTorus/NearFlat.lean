import Vendor.Whole.Dec29.TwistedTorus.Tree

/-!
# A field with a small action is near a flat one, with the constant a power of the side

`u` is a field on the twisted box in the tree gauge, `m` a bound for the sides. If every face is open by at most `δ`, then every link that does not cross a wall is within `3mδ` of `1` (`near_one`), and every link across the wall of
`ν` is within `28m²δ` of the one link `hub u ν` (`near_hub`): both by walking to the tree, one face at a step. The four links `hub u` are a field on the lattice of one site, open by at most `113m²δ` (`corner`). So:

* **`coercive`**: `act u + G₁ (hub u) ≥ c m⁻⁴ |u − 1|²`, with `c` that does not depend on the box.
* `hub_small`: `act₁ (hub u) ≤ 76832 m⁴ act u`.
* **`twice_far`**: with a second unit of flux the action is at least `κ m⁻⁴` on every field.

Why it is here: these are the three places where the weak-coupling limit used that a box is compact.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open Real StatementsV3 MeasureTheory RH.TransferOperator RH.OneBox RH.ToricCode
open scoped Quaternion

variable {t a l : ℕ} [NeZero t] [NeZero a] [NeZero l]

/-! ## One step -/

theorem Tq_off (f : BX t a l → ℍ[ℝ]) {x : BX t a l} {μ : Fin 4} (h : ¬ wall μ x) : (bg t a l).Tq μ f x = f (shf t a l μ x) := by
  show qu (bW μ x) * f (shf t a l μ x) * star (qu (bW μ x)) = _
  rw [bW_off h, qu_one, one_mul, star_one, mul_one]

theorem Tq_dist (f g : BX t a l → ℍ[ℝ]) (x : BX t a l) (μ : Fin 4) : ‖(bg t a l).Tq μ f x - (bg t a l).Tq μ g x‖ = ‖f (shf t a l μ x) - g (shf t a l μ x)‖ := turn_iso _ _ _

theorem Tq_one (x : BX t a l) (μ : Fin 4) : (bg t a l).Tq μ (fun _ => 1) x = 1 := by
  show qu (bW μ x) * 1 * star (qu (bW μ x)) = 1
  rw [mul_one, Bg.qu_mul_star]

theorem norm_Tq (u : Lk (BX t a l)) (x : BX t a l) (μ ν : Fin 4) : ‖(bg t a l).Tq μ (fun y => Bg.quL u y ν) x‖ = 1 := by
  show ‖qu (bW μ x) * qu _ * star (qu (bW μ x))‖ = 1
  rw [norm_mul, norm_mul, norm_star, norm_qu, norm_qu, one_mul, one_mul]

theorem opn_swap (w : QL (BX t a l)) (x : BX t a l) (μ ν : Fin 4) : (bg t a l).opn w x ν μ = -(bg t a l).opn w x μ ν := by unfold Bg.opn; rw [neg_sub]

/-- **One step along `μ` moves the link `ν` by the opening of one face.** -/
theorem move {u : Lk (BX t a l)} {x : BX t a l} {μ ν : Fin 4} (hw : ¬ wall μ x) {δ p : ℝ} (h1 : ‖qu (u x μ) - 1‖ ≤ p) (h2 : ‖qu (u (shf t a l ν x) μ) - 1‖ ≤ p)
    (hδ : ‖(bg t a l).opn (Bg.quL u) x μ ν‖ ≤ δ) : ‖qu (u (shf t a l μ x) ν) - qu (u x ν)‖ ≤ δ + 2 * p := by
  set A := qu (u x μ) with hA
  set B := qu (u (shf t a l μ x) ν) with hB
  set C := qu (u x ν) with hC
  set D := (bg t a l).Tq ν (fun y => Bg.quL u y μ) x with hD
  have e1 : (bg t a l).opn (Bg.quL u) x μ ν = A * B - C * D := by
    show A * (bg t a l).Tq μ (fun y => Bg.quL u y ν) x - C * D = _
    rw [Tq_off _ hw]; rfl
  have e2 : ‖D - 1‖ ≤ p := by
    have h := Tq_dist (fun y => Bg.quL u y μ) (fun _ => 1) x ν
    rw [Tq_one] at h
    rw [h]; exact h2
  have e3 : B - C = (A * B - C * D) - (A - 1) * B + C * (D - 1) := by noncomm_ring
  rw [e3]
  have n1 : ‖(A - 1) * B‖ ≤ p := by rw [norm_mul, hB, norm_qu, mul_one]; exact h1
  have n2 : ‖C * (D - 1)‖ ≤ p := by rw [norm_mul, hC, norm_qu, one_mul]; exact e2
  rw [e1] at hδ
  calc _ ≤ ‖A * B - C * D‖ + ‖(A - 1) * B‖ + ‖C * (D - 1)‖ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ _ := by linarith

/-! ## Down one direction -/

/-- The site with the coordinate `μ` set to zero. -/
def zr (μ : Fin 4) (x : BX t a l) : BX t a l := pt (Function.update (crd x) μ 0)

theorem upd_lt {x : BX t a l} {μ : Fin 4} {n : ℕ} (h : n < side t a l μ) (κ : Fin 4) : Function.update (crd x) μ n κ < side t a l κ := by
  by_cases hκ : κ = μ
  · subst hκ; rwa [Function.update_self]
  · rw [Function.update_of_ne hκ]; exact crd_lt x κ

theorem crd_zr (μ : Fin 4) (x : BX t a l) : crd (zr μ x) = Function.update (crd x) μ 0 := crd_pt (upd_lt ((Nat.zero_le _).trans_lt (crd_lt x μ)))

/-- **Down the direction `μ`**: each step costs one face. -/
theorem descend {u : Lk (BX t a l)} {μ ν : Fin 4} (hμν : μ ≠ ν) {δ p : ℝ} (hδ : ∀ y, ¬ wall μ y → ‖(bg t a l).opn (Bg.quL u) y μ ν‖ ≤ δ) (n : ℕ) :
    ∀ x : BX t a l, crd x μ = n → (∀ y, (∀ κ, κ ≠ μ → crd y κ = crd x κ) → ¬ wall μ y → ‖qu (u y μ) - 1‖ ≤ p ∧ ‖qu (u (shf t a l ν y) μ) - 1‖ ≤ p) →
      ‖qu (u x ν) - qu (u (zr μ x) ν)‖ ≤ n * (δ + 2 * p) := by
  induction n with
  | zero =>
    intro x hx _
    have : zr μ x = x := crd_injective (by rw [crd_zr, ← hx, Function.update_eq_self])
    rw [this, sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    intro x hx hp
    have hl := crd_lt x μ
    set y : BX t a l := pt (Function.update (crd x) μ n) with hy
    have cy : crd y = Function.update (crd x) μ n := crd_pt (upd_lt (by omega))
    have hyw : ¬ wall μ y := by unfold wall; rw [cy, Function.update_self]; omega
    have hyx : shf t a l μ y = x := crd_injective (by rw [crd_off hyw, cy, Function.update_self, Function.update_idem, ← hx, Function.update_eq_self])
    have cκ : ∀ κ, κ ≠ μ → crd y κ = crd x κ := fun κ hκ => by rw [cy, Function.update_of_ne hκ]
    have hz : zr μ y = zr μ x := crd_injective (by rw [crd_zr, crd_zr, cy, Function.update_idem])
    have h1 := ih y (by rw [cy, Function.update_self]) fun z hz hw => hp z (fun κ hκ => (hz κ hκ).trans (cκ κ hκ)) hw
    obtain ⟨p1, p2⟩ := hp y cκ hyw
    have h2 := move (ν := ν) hyw p1 p2 (hδ y hyw)
    rw [hyx] at h2
    rw [hz] at h1
    calc _ ≤ ‖qu (u x ν) - qu (u y ν)‖ + ‖qu (u y ν) - qu (u (zr μ x) ν)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (δ + 2 * p) + n * (δ + 2 * p) := add_le_add h2 h1
      _ = _ := by push_cast; ring

/-! ## The links inside the walls -/

/-- The first `k` coordinates set to zero. -/
def zk (k : ℕ) (x : BX t a l) : BX t a l := pt fun κ => if (κ : ℕ) < k then 0 else crd x κ

theorem crd_zk (k : ℕ) (x : BX t a l) : crd (zk k x) = fun κ : Fin 4 => if (κ : ℕ) < k then 0 else crd x κ := crd_pt fun κ => by
  split_ifs
  · exact (Nat.zero_le _).trans_lt (crd_lt x κ)
  · exact crd_lt x κ

theorem zk_succ {k : ℕ} (hk : k < 4) (x : BX t a l) : zk (k + 1) x = zr ⟨k, hk⟩ (zk k x) := crd_injective (by
  rw [crd_zr, crd_zk, crd_zk]
  funext κ
  by_cases h : κ = ⟨k, hk⟩
  · subst h; rw [Function.update_self]; simp
  · rw [Function.update_of_ne h]
    have : (κ : ℕ) ≠ k := fun h' => h (Fin.ext h')
    by_cases h2 : (κ : ℕ) < k
    · rw [if_pos h2, if_pos (by omega)]
    · rw [if_neg h2, if_neg (by omega)])

/-- The openings of the faces that do not lie on two walls are at most `δ`. -/
def Open (u : Lk (BX t a l)) (δ : ℝ) : Prop := ∀ x (μ ν : Fin 4), μ ≠ ν → ¬ wall μ x → ‖(bg t a l).opn (Bg.quL u) x μ ν‖ ≤ δ

variable {u : Lk (BX t a l)} {δ : ℝ} {m : ℕ}

theorem down_tree (hu : ∀ x μ, tr x μ → u x μ = 1) (hO : Open u δ) (hm : ∀ μ, side t a l μ ≤ m) (hδ : 0 ≤ δ) (ν : Fin 4) (x : BX t a l) (k : ℕ) (hk : k ≤ ν) :
    ‖qu (u x ν) - qu (u (zk k x) ν)‖ ≤ k * (m * δ) := by
  induction k with
  | zero =>
    have : zk 0 x = x := crd_injective (by rw [crd_zk]; funext κ; simp)
    rw [this, sub_self, norm_zero, Nat.cast_zero, zero_mul]
  | succ k ih =>
    have hk4 : k < 4 := by have := ν.2; omega
    have h1 := ih (by omega)
    set y := zk k x
    have hne : (⟨k, hk4⟩ : Fin 4) ≠ ν := fun h => by rw [← h] at hk; simp at hk
    have h2 := descend (u := u) hne (p := 0) (fun z hz => hO z _ _ hne hz) (crd y ⟨k, hk4⟩) y rfl fun z hz hw => by
      have low : ∀ κ : Fin 4, κ < ⟨k, hk4⟩ → crd z κ = 0 := fun κ hκ => by
        rw [hz κ hκ.ne, crd_zk]; exact if_pos hκ
      have t1 : tr z ⟨k, hk4⟩ := ⟨hw, low⟩
      have t2 : tr (shf t a l ν z) ⟨k, hk4⟩ := ⟨fun h => hw ((wall_ne hne z).1 h), fun κ hκ => by
        rw [crd_ne (fun h => by rw [h] at hκ; have h3 : (ν : ℕ) < k := hκ; omega) z]; exact low κ hκ⟩
      rw [hu _ _ t1, hu _ _ t2, qu_one, sub_self, norm_zero]
      exact ⟨le_rfl, le_rfl⟩
    rw [← zk_succ hk4 x] at h2
    have h3 : (crd y ⟨k, hk4⟩ : ℝ) ≤ m := by exact_mod_cast (crd_lt y _).le.trans (hm _)
    calc _ ≤ ‖qu (u x ν) - qu (u y ν)‖ + ‖qu (u y ν) - qu (u (zk (k + 1) x) ν)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ k * (m * δ) + m * δ := add_le_add h1 (h2.trans (by rw [mul_zero, add_zero]; exact mul_le_mul_of_nonneg_right h3 hδ))
      _ = _ := by push_cast; ring

/-- **A link that does not cross a wall is near `1`.** -/
theorem near_one (hu : ∀ x μ, tr x μ → u x μ = 1) (hO : Open u δ) (hm : ∀ μ, side t a l μ ≤ m) (hδ : 0 ≤ δ) {ν : Fin 4} {x : BX t a l} (hw : ¬ wall ν x) : ‖qu (u x ν) - 1‖ ≤ 3 * (m * δ) := by
  have h := down_tree hu hO hm hδ ν x ν le_rfl
  have ht : tr (zk ν x) ν := ⟨fun h1 => hw (by unfold wall at h1 ⊢; rw [crd_zk] at h1; simpa using h1), fun κ hκ => by rw [crd_zk]; exact if_pos hκ⟩
  rw [hu _ _ ht, qu_one] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h4 : (ν : ℕ) ≤ 3 := by have := ν.2; omega
  exact_mod_cast h4

/-! ## The links across the walls -/

/-- The site on the wall of `ν` with the other coordinates zero. -/
def bs (ν : Fin 4) : BX t a l := pt fun κ => if κ = ν then side t a l ν - 1 else 0

theorem side_pos (μ : Fin 4) : 0 < side t a l μ := (Nat.zero_le _).trans_lt (crd_lt (0, 0, 0, 0) μ)

theorem crd_bs (ν : Fin 4) : crd (bs ν : BX t a l) = fun κ => if κ = ν then side t a l ν - 1 else 0 := crd_pt fun κ => by
  have := side_pos (t := t) (a := a) (l := l) κ
  split_ifs with h
  · subst h; omega
  · exact this

theorem wall_bs (ν : Fin 4) : wall ν (bs ν : BX t a l) := by
  have := side_pos (t := t) (a := a) (l := l) ν
  unfold wall; rw [crd_bs]; simp only [if_true]; omega

/-- The first `k` coordinates but `ν` set to zero. -/
def wk (ν : Fin 4) (k : ℕ) (x : BX t a l) : BX t a l := pt fun κ => if (κ : ℕ) < k ∧ κ ≠ ν then 0 else crd x κ

theorem crd_wk (ν : Fin 4) (k : ℕ) (x : BX t a l) : crd (wk ν k x) = fun κ : Fin 4 => if (κ : ℕ) < k ∧ κ ≠ ν then 0 else crd x κ := crd_pt fun κ => by
  split_ifs
  · exact (Nat.zero_le _).trans_lt (crd_lt x κ)
  · exact crd_lt x κ

theorem wk_succ {ν : Fin 4} {k : ℕ} (hk : k < 4) (h : (⟨k, hk⟩ : Fin 4) ≠ ν) (x : BX t a l) : wk ν (k + 1) x = zr ⟨k, hk⟩ (wk ν k x) := crd_injective (by
  rw [crd_zr, crd_wk, crd_wk]
  funext κ
  by_cases h1 : κ = ⟨k, hk⟩
  · subst h1; rw [Function.update_self]; exact if_pos ⟨Nat.lt_succ_self k, h⟩
  · rw [Function.update_of_ne h1]
    have : (κ : ℕ) ≠ k := fun h' => h1 (Fin.ext h')
    refine if_congr ?_ rfl rfl
    constructor <;> rintro ⟨h2, h3⟩ <;> exact ⟨by omega, h3⟩)

theorem wk_skip {ν : Fin 4} {k : ℕ} (h : k = ν) (x : BX t a l) : wk ν (k + 1) x = wk ν k x := crd_injective (by
  rw [crd_wk, crd_wk]
  funext κ
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨h2, h3⟩
    have : (κ : ℕ) ≠ ν := fun h' => h3 (Fin.ext h')
    exact ⟨by omega, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨by omega, h3⟩)

theorem m_pos (hm : ∀ μ, side t a l μ ≤ m) : (1 : ℝ) ≤ m := by exact_mod_cast (side_pos (t := t) (a := a) (l := l) 0).trans_le (hm 0)

/-- **All the links across one wall are near one of them.** -/
theorem near_hub (hu : ∀ x μ, tr x μ → u x μ = 1) (hO : Open u δ) (hm : ∀ μ, side t a l μ ≤ m) (hδ : 0 ≤ δ) {ν : Fin 4} {x : BX t a l} (hw : wall ν x) : ‖qu (u x ν) - qu (u (bs ν) ν)‖ ≤ 28 * (m ^ 2 * δ) := by
  have hm1 := m_pos hm
  have key : ∀ k : ℕ, k ≤ 4 → ‖qu (u x ν) - qu (u (wk ν k x) ν)‖ ≤ k * (7 * (m ^ 2 * δ)) := fun k => by
    induction k with
    | zero =>
      intro _
      have : wk ν 0 x = x := crd_injective (by rw [crd_wk]; funext κ; simp)
      rw [this, sub_self, norm_zero, Nat.cast_zero, zero_mul]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hstep : 0 ≤ 7 * ((m : ℝ) ^ 2 * δ) := by positivity
      by_cases hkν : k = ν
      · rw [wk_skip hkν]; push_cast; linarith
      · have hk4 : k < 4 := by omega
        have hne : (⟨k, hk4⟩ : Fin 4) ≠ ν := fun h => hkν (by rw [← h])
        set y := wk ν k x
        have h2 := descend (u := u) hne (p := 3 * (m * δ)) (fun z hz => hO z _ _ hne hz) (crd y ⟨k, hk4⟩) y rfl fun z _ hz =>
          ⟨near_one hu hO hm hδ hz, near_one hu hO hm hδ fun h => hz ((wall_ne hne z).1 h)⟩
        rw [← wk_succ hk4 hne x] at h2
        have h3 : (crd y ⟨k, hk4⟩ : ℝ) ≤ m := by exact_mod_cast (crd_lt y _).le.trans (hm _)
        have h4 : (crd y ⟨k, hk4⟩ : ℝ) * (δ + 2 * (3 * (m * δ))) ≤ 7 * (m ^ 2 * δ) := by
          have h5 : δ + 2 * (3 * (m * δ)) ≤ 7 * (m * δ) := by nlinarith
          calc _ ≤ (m : ℝ) * (7 * (m * δ)) := mul_le_mul h3 h5 (by positivity) (by positivity)
            _ = _ := by ring
        calc _ ≤ ‖qu (u x ν) - qu (u y ν)‖ + ‖qu (u y ν) - qu (u (wk ν (k + 1) x) ν)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ k * (7 * (m ^ 2 * δ)) + 7 * (m ^ 2 * δ) := add_le_add h1 (h2.trans h4)
          _ = _ := by push_cast; ring
  have h := key 4 le_rfl
  have hb : wk ν 4 x = bs ν := crd_injective (by
    rw [crd_wk, crd_bs]
    funext κ
    by_cases hκ : κ = ν
    · subst hκ; have h1 : crd x κ + 1 = side t a l κ := hw; simp; omega
    · rw [if_pos ⟨κ.2, hκ⟩, if_neg hκ])
  rw [hb] at h
  refine h.trans (le_of_eq ?_)
  push_cast; ring

/-! ## The four holonomies -/

/-- The four links `u (bs ν) ν`, as a field on the lattice of one site. -/
def hub (u : Lk (BX t a l)) : Lk X₁ := fun _ μ => u (bs μ) μ

theorem wall₁ (μ : Fin 4) (x : X₁) : wall μ x := by
  have h1 : side 1 1 1 μ = 1 := by fin_cases μ <;> rfl
  have h2 := crd_lt x μ
  unfold wall; omega

/-- What a face opens by, with a sign `c`. -/
def opc (c : SUN 2) (w : QL (BX t a l)) (x : BX t a l) (μ ν : Fin 4) : ℍ[ℝ] := qu c * (w x μ * (bg t a l).Tq μ (fun y => w y ν) x) - w x ν * (bg t a l).Tq ν (fun y => w y μ) x

theorem opc_one (w : QL (BX t a l)) (x : BX t a l) (μ ν : Fin 4) : opc 1 w x μ ν = (bg t a l).opn w x μ ν := by unfold opc Bg.opn; rw [qu_one, one_mul]

theorem plaq_opc (c : SUN 2) (u : Lk (BX t a l)) (x : BX t a l) (μ ν : Fin 4) : plaq 2 (c * (bg t a l).face u x μ ν) = 1 / 2 * ‖opc c (Bg.quL u) x μ ν‖ ^ 2 := by
  have h1 : opc c (Bg.quL u) x μ ν = (qu (c * (bg t a l).face u x μ ν) - 1) * qu (u x ν * (bg t a l).T ν (fun y => u y μ) x) := by
    unfold opc Bg.quL
    rw [(bg t a l).Tq_qu μ fun y => u y ν, (bg t a l).Tq_qu ν fun y => u y μ, sub_mul, one_mul, ← qu_mul, ← qu_mul, ← qu_mul, ← qu_mul]
    congr 2
    unfold Bg.face; group
  rw [plaq_eq_norm, h1, norm_mul, norm_qu, mul_one]

/-- The site on all four walls. -/
def top : BX t a l := pt fun κ => side t a l κ - 1

theorem wall_top (μ : Fin 4) : wall μ (top : BX t a l) := by
  have h : ∀ κ, side t a l κ - 1 < side t a l κ := fun κ => by have := side_pos (t := t) (a := a) (l := l) κ; omega
  have := side_pos (t := t) (a := a) (l := l) μ
  unfold wall top; rw [crd_pt h]; show side t a l μ - 1 + 1 = _; omega

theorem prod_dist {A A' D D' : ℍ[ℝ]} (hD : ‖D‖ = 1) (hA' : ‖A'‖ = 1) : ‖A * D - A' * D'‖ ≤ ‖A - A'‖ + ‖D - D'‖ := by
  have e : A * D - A' * D' = (A - A') * D + A' * (D - D') := by noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hD, hA', mul_one, one_mul]

/-- **The faces at the corner are those of the four holonomies.** -/
theorem corner (hu : ∀ x μ, tr x μ → u x μ = 1) (hO : Open u δ) (hm : ∀ μ, side t a l μ ≤ m) (hδ : 0 ≤ δ) (c : SUN 2) {μ ν : Fin 4} (hμν : μ ≠ ν) (x₁ : X₁) :
    ‖opc c (Bg.quL (hub u)) x₁ μ ν‖ ≤ ‖opc c (Bg.quL u) top μ ν‖ + 112 * (m ^ 2 * δ) := by
  have half : ∀ {μ ν : Fin 4}, μ ≠ ν → ‖Bg.quL (hub u) x₁ μ * B₁.Tq μ (fun y => Bg.quL (hub u) y ν) x₁ - Bg.quL u top μ * (bg t a l).Tq μ (fun y => Bg.quL u y ν) top‖ ≤ 56 * (m ^ 2 * δ) := fun {μ ν} h => by
    have e : B₁.Tq μ (fun y => Bg.quL (hub u) y ν) x₁ = qu (turnW μ) * qu (u (bs ν) ν) * star (qu (turnW μ)) := by
      show qu (bW μ x₁) * _ * star (qu (bW μ x₁)) = _
      rw [bW_on (wall₁ μ x₁)]; rfl
    have e' : (bg t a l).Tq μ (fun y => Bg.quL u y ν) top = qu (turnW μ) * qu (u (shf t a l μ top) ν) * star (qu (turnW μ)) := by
      show qu (bW μ top) * _ * star (qu (bW μ top)) = _
      rw [bW_on (wall_top μ)]; rfl
    have a1 : ‖Bg.quL (hub u) x₁ μ - Bg.quL u top μ‖ ≤ 28 * (m ^ 2 * δ) := by rw [norm_sub_rev]; exact near_hub hu hO hm hδ (wall_top μ)
    have a2 : ‖B₁.Tq μ (fun y => Bg.quL (hub u) y ν) x₁ - (bg t a l).Tq μ (fun y => Bg.quL u y ν) top‖ ≤ 28 * (m ^ 2 * δ) := by
      rw [e, e', turn_iso, norm_sub_rev]
      exact near_hub hu hO hm hδ ((wall_ne h.symm _).2 (wall_top ν))
    exact (prod_dist (norm_Tq (hub u) x₁ μ ν) (norm_qu _)).trans ((add_le_add a1 a2).trans (le_of_eq (by ring)))
  have h1 := half hμν
  have h2 := half hμν.symm
  have e : opc c (Bg.quL (hub u)) x₁ μ ν = opc c (Bg.quL u) top μ ν + (qu c * (Bg.quL (hub u) x₁ μ * B₁.Tq μ (fun y => Bg.quL (hub u) y ν) x₁ - Bg.quL u top μ * (bg t a l).Tq μ (fun y => Bg.quL u y ν) top) -
      (Bg.quL (hub u) x₁ ν * B₁.Tq ν (fun y => Bg.quL (hub u) y μ) x₁ - Bg.quL u top ν * (bg t a l).Tq ν (fun y => Bg.quL u y μ) top)) := by
    unfold opc; noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans ?_) _)
  rw [norm_mul, norm_qu, one_mul]
  linarith

/-- The six faces of the lattice of one site. -/
theorem six (f : X₁ → Fin 4 → Fin 4 → ℝ) {K : ℝ} (hf : ∀ x (μ ν : Fin 4), μ < ν → f x μ ν ≤ K) : ∑ x : X₁, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), f x μ ν ≤ 6 * K := by
  have h0 := fun x : X₁ => fun μ : Fin 4 => Finset.sum_le_card_nsmul (Finset.univ.filter fun ν : Fin 4 => μ < ν) (f x μ) K fun ν hν => hf x μ ν (Finset.mem_filter.1 hν).2
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => h0 x μ).trans (le_of_eq ?_)
  have hc : ∀ μ : Fin 4, (Finset.univ.filter fun ν : Fin 4 => μ < ν).card = 3 - μ := by decide
  simp only [hc, nsmul_eq_mul, Fin.sum_univ_four, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  norm_num
  ring

theorem corner_sq (hu : ∀ x μ, tr x μ → u x μ = 1) (hO : Open u δ) (hm : ∀ μ, side t a l μ ≤ m) (hδ : 0 ≤ δ) {c : SUN 2} {μ ν : Fin 4} (hμν : μ ≠ ν) (hc : ‖opc c (Bg.quL u) top μ ν‖ ≤ δ) (x₁ : X₁) :
    plaq 2 (c * B₁.face (hub u) x₁ μ ν) ≤ 6402 * (m ^ 4 * δ ^ 2) := by
  have hm1 := m_pos hm
  have h1 := corner hu hO hm hδ c hμν x₁
  have h2 : δ ≤ m ^ 2 * δ := le_mul_of_one_le_left hδ (one_le_pow₀ hm1)
  have h3 : ‖opc c (Bg.quL (hub u)) x₁ μ ν‖ ≤ 113 * (m ^ 2 * δ) := by linarith
  rw [plaq_opc]
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  nlinarith [sq_nonneg ((m : ℝ) ^ 2 * δ)]

/-- The opening of a face is seen by the action. -/
theorem face_le (u : Lk (BX t a l)) (x : BX t a l) {μ ν : Fin 4} (h : μ ≠ ν) : ‖(bg t a l).opn (Bg.quL u) x μ ν‖ ^ 2 ≤ 2 * (bg t a l).act u := by
  have key : ∀ {μ ν : Fin 4}, μ < ν → ‖(bg t a l).opn (Bg.quL u) x μ ν‖ ^ 2 ≤ 2 * (bg t a l).act u := fun {μ ν} h => by
    rw [Bg.act_eq_sq]
    have h1 := Finset.single_le_sum (f := fun ν => ‖(bg t a l).opn (Bg.quL u) x μ ν‖ ^ 2) (fun _ _ => sq_nonneg _) (show ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν) by simp [h])
    have h2 := Finset.single_le_sum (f := fun μ => ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), ‖(bg t a l).opn (Bg.quL u) x μ ν‖ ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
    have h3 := Finset.single_le_sum (f := fun x => ∑ μ, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), ‖(bg t a l).opn (Bg.quL u) x μ ν‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ x)
    have := h1.trans (h2.trans h3)
    linarith
  rcases lt_or_gt_of_ne h with h | h
  · exact key h
  · rw [opn_swap, norm_neg]; exact key h

theorem open_act (u : Lk (BX t a l)) : Open u √(2 * (bg t a l).act u) := fun x _ _ h _ => le_sqrt_of_sq_le (face_le u x h)

/-- **The four holonomies of a field of small action are nearly flat.** -/
theorem hub_small (hu : ∀ x μ, tr x μ → u x μ = 1) (hm : ∀ μ, side t a l μ ≤ m) : B₁.act (hub u) ≤ 76832 * m ^ 4 * (bg t a l).act u := by
  have h0 := (bg t a l).act_nonneg u
  have hsq : √(2 * (bg t a l).act u) ^ 2 = 2 * (bg t a l).act u := sq_sqrt (by positivity)
  have h1 : B₁.act (hub u) ≤ 6 * (6402 * (m ^ 4 * √(2 * (bg t a l).act u) ^ 2)) := by
    refine six (fun x μ ν => plaq 2 (B₁.face (hub u) x μ ν)) fun x₁ μ ν h => ?_
    have h2 := corner_sq (c := 1) hu (open_act u) hm (sqrt_nonneg _) h.ne (by rw [opc_one]; exact le_sqrt_of_sq_le (face_le u top h.ne)) x₁
    rwa [one_mul] at h2
  rw [hsq] at h1
  nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) 4) h0]

/-- **The action and the gauge function of the holonomies see the distance from the flat field**, up to `m⁴`. -/
theorem coercive : ∃ C : ℝ, 0 < C ∧ ∀ (t a l m : ℕ) [NeZero t] [NeZero a] [NeZero l], (∀ μ, side t a l μ ≤ m) → ∀ u : Lk (BX t a l), (∀ x μ, tr x μ → u x μ = 1) →
    dist (Bg.quL u) 1 ^ 2 ≤ C * m ^ 4 * ((bg t a l).act u + G₁ (hub u)) := by
  obtain ⟨c₀, hc₀, h0⟩ := holLow
  refine ⟨3136 + 153664 / c₀, by positivity, fun t a l m _ _ _ hm u hu => ?_⟩
  have hm1 := m_pos hm
  have hS := (bg t a l).act_nonneg u
  have hG := G₁_nonneg (hub u)
  set S := (bg t a l).act u
  set E := S + G₁ (hub u) with hE
  have hE0 : 0 ≤ E := add_nonneg hS hG
  set δ := √(2 * S) with hδ
  have hδ0 : 0 ≤ δ := sqrt_nonneg _
  have hsq : δ ^ 2 = 2 * S := sq_sqrt (by positivity)
  have hm4 : (1 : ℝ) ≤ m ^ 4 := one_le_pow₀ hm1
  set D := dist (Bg.quL (hub u)) 1 with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have h1 : dist (Bg.quL u) 1 ≤ 28 * (m ^ 2 * δ) + D := by
    refine (dist_pi_le_iff (by positivity)).2 fun x => (dist_pi_le_iff (by positivity)).2 fun ν => ?_
    rw [dist_eq_norm]
    show ‖qu (u x ν) - 1‖ ≤ _
    by_cases hw : wall ν x
    · have a1 := near_hub hu (open_act u) hm hδ0 hw
      have a2 : ‖qu (u (bs ν) ν) - 1‖ ≤ D := by
        have b1 := dist_le_pi_dist (Bg.quL (hub u) (0, 0, 0, 0)) ((1 : QL X₁) (0, 0, 0, 0)) ν
        have b2 := dist_le_pi_dist (Bg.quL (hub u)) (1 : QL X₁) (0, 0, 0, 0)
        rw [dist_eq_norm] at b1
        exact b1.trans b2
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a1 a2)
    · have a1 := near_one hu (open_act u) hm hδ0 hw
      have a2 : (m : ℝ) * δ ≤ m ^ 2 * δ := mul_le_mul_of_nonneg_right (by nlinarith) hδ0
      have a3 : 0 ≤ (m : ℝ) ^ 2 * δ := by positivity
      linarith
  have h2 : D ^ 2 ≤ 76832 * m ^ 4 * E / c₀ := by
    rw [le_div_iff₀ hc₀]
    have a1 := h0 (hub u)
    have a2 := hub_small hu hm
    nlinarith [mul_nonneg (sub_nonneg.2 hm4) hG]
  have h3 : (28 * (m ^ 2 * δ)) ^ 2 ≤ 1568 * m ^ 4 * E := by
    have e : (28 * ((m : ℝ) ^ 2 * δ)) ^ 2 = 784 * m ^ 4 * δ ^ 2 := by ring
    rw [e, hsq]
    have : (0 : ℝ) ≤ m ^ 4 := by positivity
    nlinarith [mul_nonneg this hG]
  calc dist (Bg.quL u) 1 ^ 2 ≤ (28 * (m ^ 2 * δ) + D) ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
    _ ≤ 2 * (28 * (m ^ 2 * δ)) ^ 2 + 2 * D ^ 2 := by nlinarith [sq_nonneg (28 * ((m : ℝ) ^ 2 * δ) - D)]
    _ ≤ 2 * (1568 * m ^ 4 * E) + 2 * (76832 * m ^ 4 * E / c₀) := by linarith
    _ = _ := by field_simp; ring

/-! ## Two units of flux -/

theorem s01_cen (x : BX t a l) (μ ν : Fin 4) (g : SUN 2) : s01 x μ ν * g = g * s01 x μ ν := by unfold s01; split_ifs <;> simp [negOne_central]

theorem act'_gact (g : BX t a l → SUN 2) (u : Lk (BX t a l)) : act' ((bg t a l).gact g u) = act' u := by
  unfold act'
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  rw [Bg.face_gact, ← mul_assoc, ← mul_assoc, s01_cen, mul_assoc (g x), plaq_conj]

theorem face'_le (u : Lk (BX t a l)) (x : BX t a l) {μ ν : Fin 4} (h : μ < ν) : ‖opc (s01 x μ ν) (Bg.quL u) x μ ν‖ ^ 2 ≤ 2 * act' u := by
  have h1 := Finset.single_le_sum (f := fun ν => plaq 2 (s01 x μ ν * (bg t a l).face u x μ ν)) (fun _ _ => plaq_nonneg 2 _) (show ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν) by simp [h])
  have h2 := Finset.single_le_sum (f := fun μ => ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), plaq 2 (s01 x μ ν * (bg t a l).face u x μ ν)) (fun _ _ => Finset.sum_nonneg fun _ _ => plaq_nonneg 2 _) (Finset.mem_univ μ)
  have h3 := Finset.single_le_sum (f := fun x => ∑ μ, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), plaq 2 (s01 x μ ν * (bg t a l).face u x μ ν))
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => plaq_nonneg 2 _) (Finset.mem_univ x)
  have h4 := h1.trans (h2.trans h3)
  simp only [plaq_opc (s01 x μ ν) u x μ ν] at h4
  have h5 : 1 / 2 * ‖opc (s01 x μ ν) (Bg.quL u) x μ ν‖ ^ 2 ≤ act' u := h4
  linarith

theorem open_act' (u : Lk (BX t a l)) : Open u √(2 * act' u) := fun x μ ν h hw => by
  have key : ∀ {μ ν : Fin 4}, μ < ν → (¬ wall μ x ∨ ¬ wall ν x) → ‖(bg t a l).opn (Bg.quL u) x μ ν‖ ≤ √(2 * act' u) := fun {μ ν} h hw => by
    have h1 := face'_le u x h
    have h2 : s01 x μ ν = 1 := if_neg (by
      rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h0, h1⟩
      · exact hw.elim (fun h => h h0) fun h => h h1
      · exact hw.elim (fun h => h h1) fun h => h h0)
    rw [h2, opc_one] at h1
    exact le_sqrt_of_sq_le h1
  rcases lt_or_gt_of_ne h with h | h
  · exact key h (Or.inl hw)
  · rw [opn_swap, norm_neg]; exact key h (Or.inr hw)

/-- **With a second unit of flux every field pays an action of at least `κ m⁻⁴`.** -/
theorem twice_far : ∃ κ : ℝ, 0 < κ ∧ ∀ (t a l m : ℕ) [NeZero t] [NeZero a] [NeZero l], (∀ μ, side t a l μ ≤ m) → ∀ u : Lk (BX t a l), κ ≤ m ^ 4 * act' u := by
  obtain ⟨κ₀, hκ₀, h0⟩ := holFar
  refine ⟨κ₀ / 76832, by positivity, fun t a l m _ _ _ hm u => ?_⟩
  rw [← act'_gact (tg u) u]
  set v := (bg t a l).gact (tg u) u
  have hv : ∀ x μ, tr x μ → v x μ = 1 := fun x μ h => gauge_tree u h
  have hsq : √(2 * act' v) ^ 2 = 2 * act' v := sq_sqrt (by have := act'_nonneg v; positivity)
  have h1 : act' (hub v) ≤ 6 * (6402 * (m ^ 4 * √(2 * act' v) ^ 2)) := by
    refine six (fun x μ ν => plaq 2 (s01 x μ ν * B₁.face (hub v) x μ ν)) fun x₁ μ ν h => ?_
    have e : s01 x₁ μ ν = s01 (top : BX t a l) μ ν := by
      unfold s01
      exact if_congr (and_congr_right fun _ => ⟨fun _ => ⟨wall_top 0, wall_top 1⟩, fun _ => ⟨wall₁ 0 x₁, wall₁ 1 x₁⟩⟩) rfl rfl
    rw [e]
    exact corner_sq hv (open_act' v) hm (sqrt_nonneg _) h.ne (le_sqrt_of_sq_le (face'_le v top h)) x₁
  rw [hsq] at h1
  have h2 := h0 (hub v)
  have h3 : 0 ≤ (m : ℝ) ^ 4 * act' v := mul_nonneg (by positivity) (act'_nonneg v)
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.hub_small
#print axioms RH.TwistedTorus.coercive
#print axioms RH.TwistedTorus.twice_far
