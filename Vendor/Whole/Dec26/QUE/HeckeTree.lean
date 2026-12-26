import Mathlib

/-!
# Quantum unique ergodicity, first piece: a Hecke eigenfunction's mass spreads over the Hecke tree

Tom 2026-12-26: "go after quantum unique ergodicity".

Lindenstrauss's proof of arithmetic quantum unique ergodicity has three inputs on a limit measure `μ` of the lifts of Hecke–Maass
forms to `Γ\PSL₂(ℝ)`: invariance under the geodesic flow, positive entropy on almost every ergodic component (Bourgain and
Lindenstrauss), and **Hecke recurrence**; his classification of measures then makes `μ` a multiple of Haar measure, and Soundararajan's
no-escape (in the tree, `RH.GravityLaw.NoEscapeProof.noEscape`) makes the multiple one. Hecke recurrence comes from one estimate on the
Hecke tree: through a point of the modular surface the Hecke correspondences `T_p, T_{p²}, …` trace out the `(p + 1)`-regular tree, a
Hecke eigenform restricts to an eigenfunction of the tree's adjacency with eigenvalue its `λ_p`, and the estimate says that its mass
cannot stay at the centre: every pair of consecutive spheres around a vertex holds a fixed fraction of `|φ|²` at the vertex.

This file proves that estimate, on the tree itself, for every real eigenvalue `|λ| < q + 1` (no Ramanujan bound is assumed; `q + 1` is
the trivial bound, reached only by constants).

* **`sphere_energy`**, the exact identity behind it: the sums `s_k` of `φ` over the spheres of radius `k` satisfy
  `q s_k² − λ s_k s_{k+1} + s_{k+1}² = q^{k−1} ((q + 1)² − λ²) s₀²` for every `k ≥ 1` (a quantity the three-term recurrence of the spheres
  conserves, up to the factor `q` per step).
* **`sphere_spread`**: so `s_k²/q^k + s_{k+1}²/q^{k+1} ≥ ((q + 1)² − λ²) s₀² / (q² (1 + |λ|/(2√q)))` for every `k ≥ 1`.
* The tree, concretely: reduced words over `q + 1` letters (`words`, no letter twice in a row), a word's parent its word without the
  last letter. **`card_words`**: the sphere of radius `k ≥ 1` has `(q + 1) q^{k−1}` points. **`sphereSums_of_eigen`**: for an
  eigenfunction of the adjacency the sphere sums satisfy the recurrence (`SphereSums`).
* **`pair_spread`**: `Σ_{|w| = k} φ(w)² + Σ_{|w| = k+1} φ(w)² ≥ c(q, λ) φ(root)²` for every `k ≥ 1`, with
  `c = q/(q + 1) · ((q + 1)² − λ²) / (q² (1 + |λ|/(2√q)))`, by Cauchy–Schwarz on each sphere; **`ball_spread`**: the ball of radius
  `2j` holds at least `j · c · φ(root)²`: the mass on Hecke balls grows linearly with the radius.

Not here: the passage from the tree to the modular surface (the Hecke tree through a point, the eigenform restricted to it), Hecke
recurrence of the limit measures, the positive entropy, and Lindenstrauss's classification. Standard axioms.
-/

set_option autoImplicit false

namespace RH.QUE

open Finset

/-! ## The sphere sums: a conserved energy -/

/-- The recurrence of the sums of an eigenfunction over the spheres of the `(q + 1)`-regular tree. -/
structure SphereSums (q lam : ℝ) (s : ℕ → ℝ) : Prop where
  one : s 1 = lam * s 0
  two : s 2 = lam * s 1 - (q + 1) * s 0
  step : ∀ k, 1 ≤ k → s (k + 2) = lam * s (k + 1) - q * s k

/-- **The conserved energy**: `q s_k² − λ s_k s_{k+1} + s_{k+1}² = q^{k−1} ((q + 1)² − λ²) s₀²` for every `k ≥ 1`. -/
theorem sphere_energy {q lam : ℝ} {s : ℕ → ℝ} (h : SphereSums q lam s) (k : ℕ) (hk : 1 ≤ k) :
    q * s k ^ 2 - lam * s k * s (k + 1) + s (k + 1) ^ 2 = q ^ (k - 1) * ((q + 1) ^ 2 - lam ^ 2) * s 0 ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => rw [h.two, h.one]; ring
  | succ k hk ih =>
    have key : ∀ a b : ℝ, q * b ^ 2 - lam * b * (lam * b - q * a) + (lam * b - q * a) ^ 2 = q * (q * a ^ 2 - lam * a * b + b ^ 2) := by
      intro a b; ring
    rw [h.step k hk, key, ih, show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
    ring

/-- **The spread**: `s_k²/q^k + s_{k+1}²/q^{k+1} ≥ ((q + 1)² − λ²) s₀² / (q² (1 + |λ|/(2√q)))`, every `k ≥ 1`. -/
theorem sphere_spread {q lam : ℝ} (hq : 0 < q) {s : ℕ → ℝ} (h : SphereSums q lam s) (k : ℕ) (hk : 1 ≤ k) :
    ((q + 1) ^ 2 - lam ^ 2) * s 0 ^ 2 / (q ^ 2 * (1 + |lam| / (2 * √q))) ≤ s k ^ 2 / q ^ k + s (k + 1) ^ 2 / q ^ (k + 1) := by
  have hE := sphere_energy h k hk
  have sq := Real.sqrt_pos.mpr hq
  have hsq : √q * √q = q := Real.mul_self_sqrt hq.le
  set A := q * s k ^ 2 + s (k + 1) ^ 2 with hA
  -- the cross term against the diagonal: 2√q |s_k s_{k+1}| ≤ q s_k² + s_{k+1}²
  have amgm : 2 * √q * |s k * s (k + 1)| ≤ A := by
    rw [abs_mul]
    nlinarith [sq_nonneg (√q * |s k| - |s (k + 1)|), sq_abs (s k), sq_abs (s (k + 1)), abs_nonneg (s k), abs_nonneg (s (k + 1))]
  have cross : -(lam * s k * s (k + 1)) ≤ |lam| / (2 * √q) * A := by
    have h1 : -(lam * s k * s (k + 1)) ≤ |lam| * |s k * s (k + 1)| := by
      rw [mul_assoc, ← abs_mul]; exact neg_le_abs _
    have h2 : |lam| * |s k * s (k + 1)| ≤ |lam| / (2 * √q) * A := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [abs_nonneg lam, amgm]
    linarith
  have hEA : q ^ (k - 1) * ((q + 1) ^ 2 - lam ^ 2) * s 0 ^ 2 ≤ (1 + |lam| / (2 * √q)) * A := by
    rw [← hE]; nlinarith [cross]
  have hqk : q ^ (k + 1) = q ^ (k - 1) * q ^ 2 := by rw [← pow_add]; congr 1; omega
  have hpos : 0 < q ^ (k - 1) := pow_pos hq _
  have hc : 0 < 1 + |lam| / (2 * √q) := by positivity
  have rhs : s k ^ 2 / q ^ k + s (k + 1) ^ 2 / q ^ (k + 1) = A / q ^ (k + 1) := by
    rw [hA]; field_simp; ring
  rw [rhs, div_le_div_iff₀ (by positivity) (by positivity), hqk]
  nlinarith [hEA, hpos, hc]

/-! ## The `(q + 1)`-regular tree as reduced words -/

variable {m : ℕ}

/-- The reduced words of length `k` over `m` letters (no letter twice in a row), grown at the end: the sphere of radius `k`
around the empty word in the `m`-regular tree. -/
def words (m : ℕ) : ℕ → Finset (List (Fin m))
  | 0 => {[]}
  | k + 1 => (words m k).biUnion fun w => (univ.filter fun a => w.getLast? ≠ some a).image fun a => w ++ [a]

/-- The letters that may follow `w`. -/
def nexts (w : List (Fin m)) : Finset (Fin m) := univ.filter fun a => w.getLast? ≠ some a

theorem length_of_mem_words : ∀ {k : ℕ} {w : List (Fin m)}, w ∈ words m k → w.length = k
  | 0, w, h => by simp [words] at h; simp [h]
  | k + 1, w, h => by
    simp only [words, mem_biUnion, mem_image] at h
    obtain ⟨v, hv, a, -, rfl⟩ := h
    simp [length_of_mem_words hv]

theorem sum_words_succ {M : Type*} [AddCommMonoid M] (k : ℕ) (f : List (Fin m) → M) :
    ∑ w ∈ words m (k + 1), f w = ∑ w ∈ words m k, ∑ a ∈ nexts w, f (w ++ [a]) := by
  rw [words, sum_biUnion]
  · refine sum_congr rfl fun w _ => ?_
    rw [sum_image]
    · rfl
    · intro a _ b _ hab; simpa using hab
  · intro v hv w hw hvw
    simp only [Function.onFun]
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_image] at hx hx'
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, hb⟩ := hx'
    have hl : v.length = w.length := by rw [length_of_mem_words hv, length_of_mem_words hw]
    exact hvw (List.append_inj hb.symm hl).1

theorem card_nexts (w : List (Fin m)) (hw : w ≠ []) : (nexts w).card = m - 1 := by
  obtain ⟨b, hb⟩ : ∃ b, w.getLast? = some b := by
    cases h : w.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp h) hw
    | some b => exact ⟨b, rfl⟩
  have : nexts w = univ.erase b := by
    ext a; simp [nexts, hb, eq_comm]
  rw [this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem nil_not_mem_words {k : ℕ} (hk : 1 ≤ k) {w : List (Fin m)} (hw : w ∈ words m k) : w ≠ [] := by
  intro h; have := length_of_mem_words hw; rw [h] at this; simp at this; omega

/-- **The spheres**: radius `k ≥ 1` has `m (m − 1)^{k−1}` points. -/
theorem card_words (k : ℕ) (hk : 1 ≤ k) : ((words m k).card : ℝ) = m * ((m : ℝ) - 1) ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [show (1 : ℕ) = 0 + 1 from rfl, card_eq_sum_ones, sum_words_succ]
    simp [words, nexts]
  | succ k hk ih =>
    rw [card_eq_sum_ones, sum_words_succ]
    have : ∀ w ∈ words m k, ∑ a ∈ nexts w, (1 : ℕ) = m - 1 := fun w hw => by
      rw [← card_eq_sum_ones, card_nexts w (nil_not_mem_words hk hw)]
    rw [sum_congr rfl this, sum_const, smul_eq_mul]
    push_cast
    rw [ih]
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · subst h0; simp
    · rw [Nat.cast_sub hm, Nat.cast_one, mul_assoc, ← pow_succ, show k - 1 + 1 = k by omega]

/-- An eigenfunction of the adjacency of the `m`-regular tree, on reduced words: the neighbours of `w` are its parent and its
extensions. -/
def IsEigen (φ : List (Fin m) → ℝ) (lam : ℝ) : Prop :=
  ∀ k, ∀ w ∈ words m k, lam * φ w = (if w = [] then 0 else φ w.dropLast) + ∑ a ∈ nexts w, φ (w ++ [a])

/-- The sum of `φ` over the sphere of radius `k`. -/
def sphereSum (φ : List (Fin m) → ℝ) (k : ℕ) : ℝ := ∑ w ∈ words m k, φ w

theorem sum_parent (φ : List (Fin m) → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ∑ w ∈ words m (k + 1), φ w.dropLast = ((m : ℝ) - 1) * sphereSum φ k := by
  rw [sum_words_succ, sphereSum, mul_sum]
  refine sum_congr rfl fun w hw => ?_
  simp only [List.dropLast_concat, sum_const, card_nexts w (nil_not_mem_words hk hw), nsmul_eq_mul]
  have hm : 1 ≤ m := by
    have := card_nexts w (nil_not_mem_words hk hw)
    obtain ⟨b, -⟩ : ∃ b, w.getLast? = some b := by
      cases h : w.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h) (nil_not_mem_words hk hw)
      | some b => exact ⟨b, rfl⟩
    exact Nat.one_le_iff_ne_zero.mpr (fun h0 => by subst h0; exact b.elim0)
  rw [Nat.cast_sub hm]; push_cast; ring

/-- **The sphere sums of an eigenfunction satisfy the recurrence**, with `q = m − 1`. -/
theorem sphereSums_of_eigen {φ : List (Fin m) → ℝ} {lam : ℝ} (h : IsEigen φ lam) :
    SphereSums ((m : ℝ) - 1) lam (sphereSum φ) := by
  have root : lam * φ [] = sphereSum φ 1 := by
    have := h 0 [] (by simp [words])
    rw [this, if_pos rfl, zero_add, sphereSum, show (1 : ℕ) = 0 + 1 from rfl, sum_words_succ]
    simp [words]
  -- summing the eigen-equation over the sphere of radius k ≥ 1
  have sphere : ∀ k, 1 ≤ k → lam * sphereSum φ k = ∑ w ∈ words m k, φ w.dropLast + sphereSum φ (k + 1) := by
    intro k hk
    rw [sphereSum, mul_sum, sphereSum, sum_words_succ, ← sum_add_distrib]
    refine sum_congr rfl fun w hw => ?_
    rw [h k w hw, if_neg (nil_not_mem_words hk hw)]
  refine ⟨?_, ?_, ?_⟩
  · simpa [sphereSum, words] using root.symm
  · have h1 := sphere 1 le_rfl
    have par : ∑ w ∈ words m 1, φ w.dropLast = m * sphereSum φ 0 := by
      rw [show (1 : ℕ) = 0 + 1 from rfl, sum_words_succ]
      simp [words, nexts, sphereSum]
    rw [par] at h1
    simp only [sphereSum] at h1 ⊢
    linarith
  · intro k hk
    have h1 := sphere (k + 1) (by omega)
    rw [sum_parent φ k hk] at h1
    linarith

/-! ## The mass spreads -/

/-- **Every pair of consecutive spheres holds a fixed share of the mass at the root**, for every `k ≥ 1` and `m = q + 1 ≥ 2`. -/
theorem pair_spread {φ : List (Fin m) → ℝ} {lam : ℝ} (h : IsEigen φ lam) (hm : 2 ≤ m) (k : ℕ) (hk : 1 ≤ k) :
    ((m : ℝ) - 1) / m * (((m : ℝ) ^ 2 - lam ^ 2) / (((m : ℝ) - 1) ^ 2 * (1 + |lam| / (2 * √((m : ℝ) - 1))))) * φ [] ^ 2 ≤
      ∑ w ∈ words m k, φ w ^ 2 + ∑ w ∈ words m (k + 1), φ w ^ 2 := by
  set q : ℝ := (m : ℝ) - 1 with hq
  have hq0 : 0 < q := by rw [hq]; have : (2 : ℝ) ≤ m := by exact_mod_cast hm
                         linarith
  have hS := sphereSums_of_eigen h
  have hs0 : sphereSum φ 0 = φ [] := by simp [sphereSum, words]
  have spread := sphere_spread hq0 hS k hk
  rw [hs0, show q + 1 = (m : ℝ) by rw [hq]; ring] at spread
  -- Cauchy–Schwarz on each sphere: s_k² ≤ |S_k| Σ φ²
  have cs : ∀ j, 1 ≤ j → q / m * (sphereSum φ j ^ 2 / q ^ j) ≤ ∑ w ∈ words m j, φ w ^ 2 := by
    intro j hj
    have h1 := sq_sum_le_card_mul_sum_sq (s := words m j) (f := φ)
    rw [card_words j hj] at h1
    have hmpos : (0 : ℝ) < m := by have : (2 : ℝ) ≤ m := by exact_mod_cast hm
                                   linarith
    have hpow : q ^ j = q * q ^ (j - 1) := by rw [← pow_succ']; congr 1; omega
    rw [hpow, show (m : ℝ) - 1 = q from rfl] at *
    rw [sphereSum]
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith [h1, pow_pos hq0 (j - 1)]
  have c1 := cs k hk
  have c2 := cs (k + 1) (by omega)
  have hqm : 0 ≤ q / m := by positivity
  calc q / m * (((m : ℝ) ^ 2 - lam ^ 2) / (q ^ 2 * (1 + |lam| / (2 * √q)))) * φ [] ^ 2
      = q / m * (((m : ℝ) ^ 2 - lam ^ 2) * φ [] ^ 2 / (q ^ 2 * (1 + |lam| / (2 * √q)))) := by ring
    _ ≤ q / m * (sphereSum φ k ^ 2 / q ^ k + sphereSum φ (k + 1) ^ 2 / q ^ (k + 1)) := mul_le_mul_of_nonneg_left spread hqm
    _ = q / m * (sphereSum φ k ^ 2 / q ^ k) + q / m * (sphereSum φ (k + 1) ^ 2 / q ^ (k + 1)) := by ring
    _ ≤ _ := add_le_add c1 c2

/-- **The mass on Hecke balls grows linearly**: the ball of radius `2j` holds at least `j` times the pair share. -/
theorem ball_spread {φ : List (Fin m) → ℝ} {lam : ℝ} (h : IsEigen φ lam) (hm : 2 ≤ m) (j : ℕ) :
    (j : ℝ) * (((m : ℝ) - 1) / m * (((m : ℝ) ^ 2 - lam ^ 2) / (((m : ℝ) - 1) ^ 2 * (1 + |lam| / (2 * √((m : ℝ) - 1))))) * φ [] ^ 2) ≤
      ∑ k ∈ range (2 * j + 1), ∑ w ∈ words m k, φ w ^ 2 := by
  induction j with
  | zero => simp; positivity
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 1 + 1 by ring, sum_range_succ, sum_range_succ]
    have hp := pair_spread h hm (2 * j + 1) (by omega)
    push_cast
    linarith

end RH.QUE
