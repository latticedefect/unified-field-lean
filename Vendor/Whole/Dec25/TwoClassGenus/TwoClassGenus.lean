import Vendor.Whole.Dec25.CongruentNumbers.TernaryEichler
import Vendor.Whole.Dec25.CongruentNumbers.TunnellGenusCount
import Vendor.Whole.Dec25.Rank16Joins.GenusRatio

/-!
# One step for the two genera with two classes: Tunnell's at rank 3 and `E8 ⊕ E8`, `D16⁺` at rank 16

A genus with two classes has a `2 × 2` matrix of neighbour counts `cᵢⱼ` at each prime. **`two_class_eigen`**: whenever the two
rows have the same sum `N` and `k T θᵢ = cᵢ₀ θ₀ + cᵢ₁ θ₁` (Eichler's relation, in any abelian group), the difference of the two
classes is an eigenvector, `k T (θ₀ − θ₁) = (N − (c₀₁ + c₁₀)) (θ₀ − θ₁)`: the eigenvalue is the row sum less the two cross counts.

* **Rank 16, every prime, no hypothesis** (`rank16_difference`): on the classes of `E8 ⊕ E8` and `D16⁺`, with the lattices' own
  `p`-neighbour counts (`RH.WittSixteen.wardBalanced16`), `e₀ − e₁` has eigenvalue `N − 691 t(p)` (`RH.D16Rung.gap_eq_691`).
* **Rank 3, every odd prime** (`tunnell_difference`): Tunnell's classes `Λ = x² + 2y² + 32z²` and `Λ'`, inside `Λ₀ = x² + 2y² + 8z²`.
  Eichler's relation is proved for `Λ` and `Λ₀` (`RH.CongruentNumber.sum_nbrCount`), and `r_{Λ₀} = r_Λ + r_{Λ'}` on odd `n`
  (`repCount_eight_eq_add`). Given `TunnellNeighbours p S` (each `p`-neighbour of `Λ₀` has the counts of `Λ₀`, and of `Λ` those
  in `S` have the counts of `Λ`, the others those of `Λ'`: one finite check at each prime), the difference
  `C = R(2, 32; ·) − R'(2; ·) = 2 a(·)` (Tunnell's form) satisfies
  `(p − 1)(C(p²n) + χ(−n) C(n) + p C(n/p²)) = (N₀ − N₁) C(n)` for odd `n`, `N₀ = |S|`, `N₀ + N₁ = p² − 1`.
* `tunnell_eigenvalue`: at `n = 1`, `2 (N₀ − N₁) = (p − 1)(C(p²) + 2 χ(−1))`.
* **`two_class_genera`**: both, from the one theorem.

At rank 16 the theta series of the two classes are equal (`E₄²`), so the eigenvector lives on the classes; at rank 3 the theta map
sends it to twice Tunnell's form. `GenusHeckeEigen` (`TunnellOrders.lean`) is the rank-3 statement with the eigenvalue `a_p`; this file
reduces it, prime by prime, to `TunnellNeighbours p S` and the case `n = 1`. Not proved here: `TunnellNeighbours p S` at any `p`.
-/

set_option autoImplicit false

-- an import makes the classical instances global; the characters here use `ZMod`'s own decidable equality
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.TwoClassGenus

open Finset RH.CongruentNumber RH.PictureJoins RH.GluedGenus RH.Rank16Holonomy

/-! ## 1. The step of a genus with two classes -/

/-- **The two-class step.** Equal row sums and Eichler's relation make the class difference an eigenvector, with the row sum
less the cross counts as eigenvalue. -/
theorem two_class_eigen {M : Type*} [AddCommGroup M] (T : M →+ M) (θ : Fin 2 → M) (c : Fin 2 → Fin 2 → ℤ) (k : ℤ)
    (hrow : c 0 0 + c 0 1 = c 1 0 + c 1 1) (heich : ∀ i, k • T (θ i) = c i 0 • θ 0 + c i 1 • θ 1) :
    k • T (θ 0 - θ 1) = ((c 0 0 + c 0 1) - (c 0 1 + c 1 0)) • (θ 0 - θ 1) := by
  have h11 : c 1 1 = c 0 0 + c 0 1 - c 1 0 := by linarith
  rw [map_sub, smul_sub, heich 0, heich 1, h11]
  simp only [sub_smul, add_smul, smul_sub]
  abel

/-! ## 2. Rank 16 -/

/-- The neighbour step on formal combinations of the classes: `eᵢ ↦ ∑ⱼ cᵢⱼ eⱼ`. -/
def stepOn (c : Fin 2 → Fin 2 → ℤ) : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) where
  toFun u := fun j => ∑ i, u i * c i j
  map_zero' := by funext j; simp
  map_add' u w := by funext j; simp [add_mul, Finset.sum_add_distrib]

theorem stepOn_single (c : Fin 2 → Fin 2 → ℤ) (i : Fin 2) :
    stepOn c (Pi.single i 1) = c i 0 • Pi.single 0 1 + c i 1 • Pi.single 1 1 := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [stepOn, Fin.sum_univ_two]

/-- The lattices' `p`-neighbour counts at rank 16. -/
def c16 (p : ℕ) : Fin 2 → Fin 2 → ℤ := fun i j => ((rank16 RH.D16Rung.genusNbr).nbr p i j : ℤ)

/-- **Rank 16, every prime**: the class difference of `E8 ⊕ E8` and `D16⁺` has eigenvalue `N − 691 t(p)`. -/
theorem rank16_difference {p : ℕ} (hp : p.Prime) :
    stepOn (c16 p) (Pi.single 0 1 - Pi.single 1 1) =
      ((d16Neighbours p : ℤ) - 691 * (cuspT RH.D16Rung.genusNbr p : ℤ)) • (Pi.single 0 1 - Pi.single 1 1) := by
  have hw := (RH.WittSixteen.wardBalanced16 p hp).1
  have r0 : c16 p 0 0 + c16 p 0 1 = d16Neighbours p := by
    have := hw 0; rw [Fin.sum_univ_two] at this; unfold c16; exact_mod_cast this
  have r1 : c16 p 1 0 + c16 p 1 1 = d16Neighbours p := by
    have := hw 1; rw [Fin.sum_univ_two] at this; unfold c16; exact_mod_cast this
  have hx := (RH.D16Rung.gap_eq_691 RH.D16Rung.genusNbr p (RH.WittSixteen.wardBalanced16 p hp).2).2.1
  have hx' : c16 p 0 1 + c16 p 1 0 = 691 * (cuspT RH.D16Rung.genusNbr p : ℤ) := by
    unfold c16; exact_mod_cast hx
  have h := two_class_eigen (stepOn (c16 p)) (fun i => Pi.single i 1) (c16 p) 1 (r0.trans r1.symm)
    (fun i => by rw [one_smul, stepOn_single])
  rw [one_smul, r0, hx'] at h
  exact h

/-! ## 3. Rank 3 -/

section Rank3

variable (p : ℕ) [hpr : Fact p.Prime]

local notation "χ" => quadraticChar (ZMod p)

/-- A count on the odd integers, `0` on the even ones. -/
def oddPart (f : ℕ → ℕ) : ℕ → ℤ := fun n => if n % 2 = 1 then (f n : ℤ) else 0

/-- Hecke's operator at `p²` in weight `3/2`: `f ↦ f(p²n) + χ(−n) f(n) + p f(n/p²)`. -/
def heckeT : (ℕ → ℤ) →+ (ℕ → ℤ) where
  toFun f := fun n => f (p ^ 2 * n) + χ (-(n : ZMod p)) * f n + if p ^ 2 ∣ n then (p : ℤ) * f (n / p ^ 2) else 0
  map_zero' := by funext n; simp
  map_add' f g := by funext n; simp only [Pi.add_apply]; split_ifs <;> ring

/-- **The finite input at `p`**: the `p`-neighbours of `Λ₀` have the counts of `Λ₀`; those of `Λ` in `S` the counts of `Λ`, the
others those of `Λ'` (on odd `n`). -/
def TunnellNeighbours (S : Finset (ZMod p × ZMod p × ZMod p)) : Prop :=
  (∀ v ∈ isoStar p 1 2 8, ∀ n, n % 2 = 1 → nbrCount p 1 2 8 v n = repCount 2 8 n) ∧ S ⊆ isoStar p 1 2 32 ∧
    (∀ v ∈ S, ∀ n, n % 2 = 1 → nbrCount p 1 2 32 v n = repCount 2 32 n) ∧
    (∀ v ∈ isoStar p 1 2 32 \ S, ∀ n, n % 2 = 1 → nbrCount p 1 2 32 v n = repCount' 2 n)

variable {p}

theorem diag_eq (u n : ℕ) : diagCount 1 2 u n = repCount 2 u n := by
  unfold diagCount repCount
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]

theorem odd_mul (hp2 : p ≠ 2) {n : ℕ} : (p ^ 2 * n) % 2 = n % 2 := by
  have hodd : p % 2 = 1 := (Nat.Prime.eq_one_or_self_of_dvd hpr.out 2 |> fun _ => by
    rcases Nat.Prime.eq_two_or_odd hpr.out with h | h
    · exact absurd h hp2
    · exact h)
  rw [Nat.mul_mod, Nat.pow_mod, hodd]
  simp

theorem odd_div (hp2 : p ≠ 2) {n : ℕ} (h : p ^ 2 ∣ n) : (n / p ^ 2) % 2 = n % 2 := by
  obtain ⟨m, rfl⟩ := h
  rw [Nat.mul_div_cancel_left _ (pow_pos hpr.out.pos 2), odd_mul hp2]

theorem chi_sq_mul (hp2 : p ≠ 2) {s : ℕ} (hs : 0 < s) (hps : ¬ p ∣ s) (n : ℕ) :
    χ (-((s : ZMod p) ^ 2) * n) = χ (-(n : ZMod p)) := by
  have hs0 : (s : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hps
  rw [show -((s : ZMod p) ^ 2) * n = (s : ZMod p) ^ 2 * (-(n : ZMod p)) by ring, map_mul, quadraticChar_sq_one' hs0, one_mul]

theorem not_dvd_two_pow (hp2 : p ≠ 2) (k : ℕ) : ¬ p ∣ 2 ^ k := fun h =>
  hp2 ((Nat.prime_dvd_prime_iff_eq hpr.out Nat.prime_two).1 (hpr.out.dvd_of_dvd_pow h))

/-- Eichler's relation on the odd integers, for a diagonal form `x² + 2y² + u z²` with `u = 2^(2j+1)`, from `sum_nbrCount`. -/
theorem eichler_odd (hp2 : p ≠ 2) (u s : ℕ) (hu : u = 2 * s ^ 2) (hs : 0 < s) (hps : ¬ p ∣ s) (hpu : ¬ p ∣ 1 * 2 * u)
    (n : ℕ) (hn : n % 2 = 1) :
    ∑ v ∈ isoStar p 1 2 u, (nbrCount p 1 2 u v n : ℤ) = (p - 1 : ℤ) * heckeT p (oddPart (repCount 2 u)) n := by
  have hu1 : 1 ≤ u := by rw [hu]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have h := sum_nbrCount (p := p) (a := 1) (b := 2) (c := u) hp2 le_rfl (by norm_num) hu1 hpu n
  have hc : χ (-(((1 : ℕ) : ZMod p) * ((2 : ℕ) : ZMod p) * ((u : ℕ) : ZMod p)) * ((n : ℕ) : ZMod p)) =
      χ (-((n : ℕ) : ZMod p)) := by
    have h2s : ¬ p ∣ 2 * s := fun h2 => by
      rcases (Nat.Prime.dvd_mul hpr.out).1 h2 with h2 | h2
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hpr.out Nat.prime_two).1 h2)
      · exact hps h2
    rw [← chi_sq_mul hp2 (s := 2 * s) (by positivity) h2s n]
    congr 1; rw [hu]; push_cast; ring
  rw [h]
  congr 1
  rw [show (heckeT p) (oddPart (repCount 2 u)) n = oddPart (repCount 2 u) (p ^ 2 * n) +
      χ (-((n : ℕ) : ZMod p)) * oddPart (repCount 2 u) n +
        (if p ^ 2 ∣ n then (p : ℤ) * oddPart (repCount 2 u) (n / p ^ 2) else 0) from rfl, ← hc]
  simp only [oddPart, odd_mul hp2, hn, if_true, diag_eq]
  by_cases hd : p ^ 2 ∣ n
  · simp only [hd, if_true, odd_div hp2 hd, hn]
  · simp only [hd, if_false]

/-- `T` sees only odd arguments of a count on the odd integers. -/
theorem heckeT_even (hp2 : p ≠ 2) (g : ℕ → ℕ) {n : ℕ} (hn : n % 2 = 0) : heckeT p (oddPart g) n = 0 := by
  show oddPart g (p ^ 2 * n) + χ (-(n : ZMod p)) * oddPart g n + (if p ^ 2 ∣ n then (p : ℤ) * oddPart g (n / p ^ 2) else 0) = 0
  have h1 : oddPart g (p ^ 2 * n) = 0 := by unfold oddPart; rw [odd_mul hp2, hn]; simp
  have h2 : oddPart g n = 0 := by unfold oddPart; rw [hn]; simp
  rw [h1, h2]
  split_ifs with hd
  · have h3 : oddPart g (n / p ^ 2) = 0 := by unfold oddPart; rw [odd_div hp2 hd, hn]; simp
    rw [h3]; ring
  · ring

theorem not_dvd_small (hp2 : p ≠ 2) {u : ℕ} (hu : u = 2 ^ 3 ∨ u = 2 ^ 5) : ¬ p ∣ 1 * 2 * u := by
  have h : 1 * 2 * u = 2 ^ 4 ∨ 1 * 2 * u = 2 ^ 6 := by rcases hu with rfl | rfl <;> norm_num
  rcases h with h | h <;> rw [h] <;> exact not_dvd_two_pow hp2 _

theorem not_dvd_two' (hp2 : p ≠ 2) : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hpr.out Nat.prime_two).1 h)

theorem not_dvd_four (hp2 : p ≠ 2) : ¬ p ∣ 4 := fun h => not_dvd_two_pow hp2 2 (by norm_num; exact h)

/-- The counts of `Λ`, `Λ'`, `Λ₀` on the odd integers. -/
abbrev θL : ℕ → ℤ := oddPart (repCount 2 32)
abbrev θL' : ℕ → ℤ := oddPart (repCount' 2)
abbrev θ0 : ℕ → ℤ := oddPart (repCount 2 8)

theorem theta_split : θ0 = θL + θL' := by
  funext n
  simp only [θ0, θL, θL', oddPart, Pi.add_apply]
  split_ifs with hn
  · rw [repCount_eight_eq_add even_two (by norm_num) hn]; push_cast; ring
  · ring

/-- **Tunnell's genus, every odd prime**: given the neighbour classes at `p`, the class difference `C = R(2, 32; ·) − R'(2; ·)` is an
eigenvector of `T(p²)` on the odd integers, with eigenvalue `(N₀ − N₁)/(p − 1)`, `N₀ = |S|`, `N₁ = |isoStar \ S|`. -/
theorem tunnell_difference (hp2 : p ≠ 2) {S : Finset (ZMod p × ZMod p × ZMod p)} (hT : TunnellNeighbours p S) :
    ((p : ℤ) - 1) • heckeT p (θL - θL') =
      ((S.card : ℤ) - (isoStar p 1 2 32 \ S).card) • (θL - θL') := by
  obtain ⟨h0, hS, hΛ, hΛ'⟩ := hT
  set N₀ : ℤ := (S.card : ℤ) with hN₀
  set N₁ : ℤ := ((isoStar p 1 2 32 \ S).card : ℤ) with hN₁
  have hN : N₀ + N₁ = (p : ℤ) ^ 2 - 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hS
    have h2 := card_isoStar (p := p) (a := 1) (b := 2) (c := 32) hp2 le_rfl (by norm_num) (by norm_num)
      (not_dvd_small hp2 (Or.inr rfl))
    rw [← h2, ← h1]; push_cast; ring
  -- Eichler's relation for `Λ₀`
  have e0 : ((p : ℤ) - 1) • heckeT p θ0 = ((p : ℤ) ^ 2 - 1) • θ0 := by
    funext n
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · rw [heckeT_even hp2 _ hn]; simp [θ0, oddPart, hn]
    · rw [← eichler_odd hp2 8 2 (by norm_num) (by norm_num) (not_dvd_two' hp2) (not_dvd_small hp2 (Or.inl rfl)) n hn]
      rw [sum_congr rfl fun v hv => congrArg (fun k : ℕ => (k : ℤ)) (h0 v hv n hn), sum_const, nsmul_eq_mul]
      rw [card_isoStar (p := p) (a := 1) (b := 2) (c := 8) hp2 le_rfl (by norm_num) (by norm_num)
        (not_dvd_small hp2 (Or.inl rfl))]
      simp [θ0, oddPart, hn]
  -- Eichler's relation for `Λ`
  have e1 : ((p : ℤ) - 1) • heckeT p θL = N₀ • θL + N₁ • θL' := by
    funext n
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · rw [heckeT_even hp2 _ hn]; simp [θL, θL', oddPart, hn]
    · rw [← eichler_odd hp2 32 4 (by norm_num) (by norm_num) (not_dvd_four hp2) (not_dvd_small hp2 (Or.inr rfl)) n hn]
      rw [← sum_sdiff hS]
      rw [sum_congr rfl fun v hv => congrArg (fun k : ℕ => (k : ℤ)) (hΛ' v hv n hn),
        sum_congr rfl fun v hv => congrArg (fun k : ℕ => (k : ℤ)) (hΛ v hv n hn), sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul]
      simp only [θL, θL', oddPart, hn, if_true, N₀, N₁]
      ring
  -- so for `Λ'`
  have e2 : ((p : ℤ) - 1) • heckeT p θL' = N₁ • θL + N₀ • θL' := by
    have h3 : θL' = θ0 - θL := by rw [theta_split]; abel
    rw [h3, map_sub, smul_sub, e0, e1, theta_split, ← hN]
    simp only [smul_add, add_smul]
    abel
  have h := two_class_eigen (heckeT p) ![θL, θL'] ![![N₀, N₁], ![N₁, N₀]] ((p : ℤ) - 1) (by simp; ring)
    (fun i => by fin_cases i <;> simp [e1, e2])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
  rw [h]
  congr 1
  ring

/-- **The same, read at `n`**: `(p − 1)(C(p²n) + χ(−n) C(n) + p C(n/p²)) = (N₀ − N₁) C(n)` for odd `n`. -/
theorem tunnell_difference_at (hp2 : p ≠ 2) {S : Finset (ZMod p × ZMod p × ZMod p)} (hT : TunnellNeighbours p S) {n : ℕ}
    (hn : n % 2 = 1) :
    ((p : ℤ) - 1) * (((repCount 2 32 (p ^ 2 * n) : ℤ) - repCount' 2 (p ^ 2 * n)) +
        χ (-(n : ZMod p)) * ((repCount 2 32 n : ℤ) - repCount' 2 n) +
        if p ^ 2 ∣ n then (p : ℤ) * ((repCount 2 32 (n / p ^ 2) : ℤ) - repCount' 2 (n / p ^ 2)) else 0) =
      ((S.card : ℤ) - (isoStar p 1 2 32 \ S).card) * ((repCount 2 32 n : ℤ) - repCount' 2 n) := by
  have h := congrFun (tunnell_difference hp2 hT) n
  simp only [Pi.smul_apply, smul_eq_mul] at h
  rw [show heckeT p (θL - θL') n = (θL - θL') (p ^ 2 * n) + χ (-(n : ZMod p)) * (θL - θL') n +
      (if p ^ 2 ∣ n then (p : ℤ) * (θL - θL') (n / p ^ 2) else 0) from rfl] at h
  simp only [Pi.sub_apply, θL, θL', oddPart, odd_mul hp2, hn, if_true] at h
  by_cases hd : p ^ 2 ∣ n
  · simp only [hd, if_true, odd_div hp2 hd, hn] at h ⊢; exact h
  · simp only [hd, if_false] at h ⊢; exact h

/-- **The eigenvalue from `n = 1`**: `2 (N₀ − N₁) = (p − 1)(C(p²) + 2 χ(−1))`. -/
theorem tunnell_eigenvalue (hp2 : p ≠ 2) {S : Finset (ZMod p × ZMod p × ZMod p)} (hT : TunnellNeighbours p S) :
    2 * ((S.card : ℤ) - (isoStar p 1 2 32 \ S).card) =
      ((p : ℤ) - 1) * (((repCount 2 32 (p ^ 2) : ℤ) - repCount' 2 (p ^ 2)) + 2 * χ (-1)) := by
  have h := tunnell_difference_at hp2 hT (n := 1) (by norm_num)
  have h32 : repCount 2 32 1 = 2 := by decide
  have h' : repCount' 2 1 = 0 := by decide
  have hnd : ¬ p ^ 2 ∣ 1 := fun hd => by
    have := Nat.le_of_dvd one_pos hd
    have h4 : 4 ≤ p ^ 2 := by nlinarith [hpr.out.two_le]
    omega
  rw [h32, h', mul_one, if_neg hnd] at h
  push_cast at h
  linear_combination -h

end Rank3

/-! ## 4. The two genera -/

/-- **One step, two genera.** At every prime `p`: on the classes of `E8 ⊕ E8` and `D16⁺` the difference has eigenvalue
`N − 691 t(p)`; and for `p` odd, with the neighbour classes of Tunnell's genus at `p`, the difference of its two classes' counts has
eigenvalue `(N₀ − N₁)/(p − 1)` under `T(p²)`. Both are `two_class_eigen`. -/
theorem two_class_genera {p : ℕ} [hpr : Fact p.Prime] :
    stepOn (c16 p) (Pi.single 0 1 - Pi.single 1 1) =
        ((d16Neighbours p : ℤ) - 691 * (cuspT RH.D16Rung.genusNbr p : ℤ)) • (Pi.single 0 1 - Pi.single 1 1) ∧
      (p ≠ 2 → ∀ S : Finset (ZMod p × ZMod p × ZMod p), TunnellNeighbours p S →
        ((p : ℤ) - 1) • heckeT p (θL - θL') = ((S.card : ℤ) - (isoStar p 1 2 32 \ S).card) • (θL - θL')) :=
  ⟨rank16_difference hpr.out, fun hp2 _ hT => tunnell_difference hp2 hT⟩

end RH.TwoClassGenus

#print axioms RH.TwoClassGenus.two_class_eigen
#print axioms RH.TwoClassGenus.rank16_difference
#print axioms RH.TwoClassGenus.eichler_odd
#print axioms RH.TwoClassGenus.tunnell_difference
#print axioms RH.TwoClassGenus.tunnell_difference_at
#print axioms RH.TwoClassGenus.tunnell_eigenvalue
#print axioms RH.TwoClassGenus.two_class_genera
