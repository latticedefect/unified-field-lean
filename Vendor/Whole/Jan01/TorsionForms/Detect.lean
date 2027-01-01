import Vendor.Whole.Jan01.TorsionForms.Plane

/-!
# A law of the planes of the frame sees all torsion, or none

* `OnAxes`: the value of a law on three axes, for a torsion table `T c i j = −T c j i`.
* **`plane_detects`**: let a law give a number for each plane of the frame, `B a b = −B b a`, be a form, and turn with the frame under special relativity. If it reads any torsion, then it is zero on all axes **only when the torsion is zero**. `plane_fixes`: and two torsions with the same values are the same, so a source fixes the torsion at the point.

**What it teaches.** Cartan's second equation does not have to be chosen. There are two numbers in such a law, `β` (through the volume, the law of the Einstein–Cartan action) and `γ` (the plane itself, the term of Holst). To be blind to some torsion the law would need `β² + γ² = 0`. The sign is that of one time. (With four directions of space it would be `β² = γ²`, and a law could be blind to half of the torsion; that is a hand computation and not proved here.)
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix RH.FromSymmetry

/-- A torsion table. -/
abbrev Tor := Fin 4 → Fin 4 → Fin 4 → ℝ

/-- The torsion along three axes. -/
def torAx (T : Tor) (r : Fin 3 → Fin 4) (i j : Fin 3) : Vec4 := fun c => T c (r i) (r j)

/-- The value of a law on three axes. -/
def OnAxes (F : ReadT) (T : Tor) (r : Fin 3 → Fin 4) : ℝ := F (fun i => ax (r i)) (torAx T r) 0

theorem torAx_skew {T : Tor} (h : ∀ c i j, T c i j = -T c j i) (r : Fin 3 → Fin 4) : Skew (torAx T r) := fun i j => funext fun c => h c (r j) (r i)

theorem sum_distinct {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (g : Fin 4 → ℝ) : ∑ c, g c = g i + g j + g k + g l := by
  have : (univ : Finset (Fin 4)) = {i, j, k, l} := by
    refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
    rw [card_univ, Fintype.card_fin, card_insert_of_notMem (by simp [hij, hik, hil]), card_insert_of_notMem (by simp [hjk, hjl]), card_pair hkl]
  rw [this, sum_insert (by simp [hij, hik, hil]), sum_insert (by simp [hjk, hjl]), sum_pair hkl]; ring

section Numbers

variable {i₀ : Fin 4} {L : MultilinearMap ℝ (fun _ : Fin 4 => Vec4) ℝ} (hL : KeptL i₀ L) (hA : ∀ a b c d, on4 L b a c d = -on4 L a b c d)
include hL hA

/-- The number `γ` on two pairs, moved about. -/
theorem pairs_move {i j k l : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    on4 L j i j i = on4 L i j i j ∧ on4 L k l k l = -on4 L i j i j := by
  have hε := lz_sq i₀
  have hp : lz i₀ i * lz i₀ j * lz i₀ k * lz i₀ l = -1 := by
    have : ∏ c, lz i₀ c = -1 := by simp [lz]
    have e : (univ : Finset (Fin 4)) = {i, j, k, l} := by
      refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
      rw [card_univ, Fintype.card_fin, card_insert_of_notMem (by simp [hij, hik, hil]), card_insert_of_notMem (by simp [hjk, hjl]), card_pair hkl]
    rw [e, prod_insert (by simp [hij, hik, hil]), prod_insert (by simp [hjk, hjl]), prod_pair hkl] at this
    linear_combination this
  have a1 := (on4_pair hL hij.symm hjk hik).1
  have a2 := (on4_pair hL hik.symm hjk.symm hij).2
  have a3 := (on4_pair hL hij hik hjk).1
  have b1 := (on4_pair hL hjk.symm hkl hjl).1
  have b2 := (on4_pair hL hij.symm hjk hik).2
  have ei := hε i; have ej := hε j; have ek := hε k; have el := hε l
  have e1 : on4 L j i j i = lz i₀ i * lz i₀ k * on4 L j k j k := by linear_combination -lz i₀ i * a1 - on4 L j i j i * ei
  have e2 : on4 L j k j k = lz i₀ j * lz i₀ i * on4 L i k i k := by linear_combination lz i₀ j * a2 - on4 L j k j k * ej
  have e3 : on4 L i k i k = lz i₀ k * lz i₀ j * on4 L i j i j := by linear_combination lz i₀ k * a3 - on4 L i k i k * ek
  have f1 : on4 L k l k l = lz i₀ l * lz i₀ j * on4 L k j k j := by linear_combination lz i₀ l * b1 - on4 L k l k l * el
  have f2 : on4 L k j k j = lz i₀ k * lz i₀ i * on4 L i j i j := by linear_combination lz i₀ k * b2 - on4 L k j k j * ek
  constructor
  · rw [e1, e2, e3]
    linear_combination on4 L i j i j * (lz i₀ j ^ 2 * lz i₀ k ^ 2 * ei + lz i₀ k ^ 2 * ej + ek)
  · rw [f1, f2]; linear_combination on4 L i j i j * hp

/-- On four different axes: three exchanges of neighbours, and the other three. -/
theorem swaps {a b c d : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    on4 L b a c d = -on4 L a b c d ∧ on4 L a c b d = -on4 L a b c d ∧ on4 L a b d c = -on4 L a b c d ∧
      on4 L c b a d = -on4 L a b c d ∧ on4 L a d c b = -on4 L a b c d ∧ on4 L d b c a = -on4 L a b c d := by
  have s01 := fun a b c d => hA a b c d
  have s12 : ∀ {a b c d : Fin 4}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → on4 L a c b d = -on4 L a b c d := fun h1 h2 h3 h4 h5 h6 => on4_swap12 hL h1 h2 h5.symm h6.symm h3 h4
  have s23 : ∀ {a b c d : Fin 4}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → on4 L a b d c = -on4 L a b c d := fun h1 h2 h3 h4 h5 h6 => on4_swap23 hL h2 h3 h4 h5 h1 h6
  refine ⟨s01 a b c d, s12 hab hac had hbc hbd hcd, s23 hab hac had hbc hbd hcd, ?_, ?_, ?_⟩
  · rw [s01 b c a d, s12 hab.symm hbc hbd hac had hcd, s01 a b c d]; ring
  · rw [s23 had hab hac hbd.symm hcd.symm hbc, s12 hab had hac hbd hbc hcd.symm, s23 hab hac had hbc hbd hcd]; ring
  · rw [s01 b d c a, s12 hbc hbd hab.symm hcd hac.symm had.symm, s23 hbc hab.symm hbd hac.symm hcd had, s12 hab.symm hbc hbd hac had hcd, s01 a b c d]; ring

/-- **One number on four different axes**, up to sign. -/
theorem volume_number (σ : Equiv.Perm (Fin 4)) : on4 L (σ 0) (σ 1) (σ 2) (σ 3) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * on4 L 0 1 2 3 := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap τ i j hij ih =>
    have ne : ∀ {p q : Fin 4}, p ≠ q → τ p ≠ τ q := fun h e => h (τ.injective e)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := swaps hL hA (ne (show (0 : Fin 4) ≠ 1 by decide)) (ne (show (0 : Fin 4) ≠ 2 by decide)) (ne (show (0 : Fin 4) ≠ 3 by decide)) (ne (show (1 : Fin 4) ≠ 2 by decide)) (ne (show (1 : Fin 4) ≠ 3 by decide)) (ne (show (2 : Fin 4) ≠ 3 by decide))
    have key : on4 L ((τ * Equiv.swap i j) 0) ((τ * Equiv.swap i j) 1) ((τ * Equiv.swap i j) 2) ((τ * Equiv.swap i j) 3) = -on4 L (τ 0) (τ 1) (τ 2) (τ 3) := by
      simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6
    rw [key, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]; push_cast; ring

/-- Zero with a third axis left over. -/
theorem zero_iji {i j c : Fin 4} (hij : i ≠ j) (hc : c ≠ j) : on4 L i j i c = 0 := by
  by_cases h : c = i
  · subst h
    obtain ⟨m, hm⟩ := exists_other (s := {c, j}) (lt_of_le_of_lt card_le_two (by norm_num))
    simp only [mem_insert, mem_singleton, not_or] at hm
    exact on4_zero hL (Ne.symm hm.1) (by simp [Ne.symm hij, Ne.symm hm.2]; decide)
  · exact on4_zero hL (Ne.symm h) (by simp [Ne.symm hij, Ne.symm hc]; decide)

theorem zero_ijj {i j c : Fin 4} (hij : i ≠ j) (hc : c ≠ i) : on4 L i j j c = 0 := by
  have := zero_iji hL hA (Ne.symm hij) hc
  rw [hA] at this; linarith

theorem zero_ijk {i j k c : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hc : c = i ∨ c = j ∨ c = k) : on4 L i j k c = 0 := by
  rcases hc with rfl | rfl | rfl
  · exact on4_zero hL hij (by simp [Ne.symm hik, Ne.symm hjk]; decide)
  · exact on4_zero hL hij (by simp [Ne.symm hik, Ne.symm hjk]; decide)
  · exact on4_zero hL hik (by simp [Ne.symm hij, hjk]; decide)

/-- If both numbers are zero, all are. -/
theorem all_zero (h1 : on4 L 0 1 2 3 = 0) (h2 : on4 L 0 1 0 1 = 0) (a b c d : Fin 4) : on4 L a b c d = 0 := by
  -- two pairs
  have pr : ∀ a b : Fin 4, a ≠ b → on4 L a b a b = 0 := fun a b hab => by
    have hε := lz_sq i₀
    have ne : ∀ a, lz i₀ a ≠ 0 := fun a e => by have := hε a; rw [e] at this; norm_num at this
    have s1 : ∀ {a y z : Fin 4}, a ≠ y → a ≠ z → on4 L a y a y = 0 → on4 L a z a z = 0 := fun {a y z} h1 h2 h => by
      by_cases hyz : y = z
      · rw [← hyz]; exact h
      · have := (on4_pair hL h1 h2 hyz).1; rw [h, mul_zero] at this; exact (mul_eq_zero.1 this).resolve_left (ne z)
    have s2 : ∀ {a y z : Fin 4}, a ≠ y → a ≠ z → on4 L y a y a = 0 → on4 L z a z a = 0 := fun {a y z} h1 h2 h => by
      by_cases hyz : y = z
      · rw [← hyz]; exact h
      · have := (on4_pair hL h1 h2 hyz).2; rw [h, mul_zero] at this; exact (mul_eq_zero.1 this).resolve_left (ne z)
    have z0 : ∀ b : Fin 4, b ≠ 0 → on4 L 0 b 0 b = 0 := fun b hb => s1 (by decide) (Ne.symm hb) h2
    by_cases hb : b = 0
    · subst hb
      obtain ⟨m, hm⟩ := exists_other (s := {a, 0}) (lt_of_le_of_lt card_le_two (by norm_num))
      simp only [mem_insert, mem_singleton, not_or] at hm
      exact s1 (Ne.symm hm.1) hab (s2 hm.2 hm.1 (z0 m hm.2))
    · exact s2 hb (Ne.symm hab) (z0 b hb)
  by_cases hab : a = b
  · subst hab; have := hA a a c d; linarith
  by_cases hca : c = a
  · subst hca; by_cases hd : d = b
    · subst hd; exact pr _ _ hab
    · exact zero_iji hL hA hab hd
  by_cases hcb : c = b
  · subst hcb; by_cases hd : d = a
    · subst hd; have := hA c d c d; rw [pr _ _ (Ne.symm hab)] at this; linarith
    · exact zero_ijj hL hA hab hd
  by_cases hd : d = a ∨ d = b ∨ d = c
  · exact zero_ijk hL hA hab (Ne.symm hca) (Ne.symm hcb) hd
  · push Not at hd
    have inj : Function.Injective (![a, b, c, d] : Fin 4 → Fin 4) := fun i j h => by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by simp [hab, Ne.symm hab, hca, Ne.symm hca, hcb, Ne.symm hcb, hd.1, hd.2.1, hd.2.2, Ne.symm hd.1, Ne.symm hd.2.1, Ne.symm hd.2.2])
    have := volume_number hL hA (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj))
    rw [h1, mul_zero] at this; exact this

end Numbers

/-- The last place, in the axes. -/
theorem last_axes (L : MultilinearMap ℝ (fun _ : Fin 4 => Vec4) ℝ) (a b c : Fin 4) (v : Vec4) : L ![ax a, ax b, ax c, v] = ∑ d, v d * on4 L a b c d := by
  have u : ∀ v : Vec4, L ![ax a, ax b, ax c, v] = L.toLinearMap ![ax a, ax b, ax c, 0] 3 v := fun v => by
    show _ = L (Function.update _ _ _); congr 1; funext i; fin_cases i <;> rfl
  have e : v = ∑ d, v d • (ax d : Vec4) := by funext a; simp [ax]
  rw [u]; conv_lhs => rw [e]
  rw [map_sum]; refine sum_congr rfl fun d _ => ?_
  rw [map_smul, ← u, smul_eq_mul]; rfl

section Detect

variable {i₀ : Fin 4} {B : PlaneLaw} (hF : ∀ a b, IsFormT (B a b)) (hT : ∀ M ∈ Lorentz i₀, TurnsP B M)
include hF hT

/-- The law on axes, in its numbers. -/
theorem onAxes_eq {T : Tor} (h : ∀ c i j, T c i j = -T c j i) (a b : Fin 4) (r : Fin 3 → Fin 4) : OnAxes (B a b) T r =
    ∑ c, T c (r 1) (r 2) * on4 (L4 hF) a b (r 0) c + ∑ c, T c (r 2) (r 0) * on4 (L4 hF) a b (r 1) c + ∑ c, T c (r 0) (r 1) * on4 (L4 hF) a b (r 2) c := by
  rw [OnAxes, plane_only hF hT a b _ (torAx_skew h r) (fun i j => by simp) fun i j => by simp]
  simp only [last_axes]; rfl

variable (hB : ∀ a b x t y, B b a x t y = -B a b x t y)
include hB

theorem L4_anti (a b c d : Fin 4) : on4 (L4 hF) b a c d = -on4 (L4 hF) a b c d := by
  have pick : ∀ (a b : Fin 4) (f : Fin 4 → Fin 4 → ℝ), ∑ p, ∑ q, ax a p * ax b q * f p q = f a b := fun a b f => by simp [ax]
  have e : ∀ a b, on4 (L4 hF) a b c d = P1 (toW (B a b)) (ax c) (ax d, 0) := fun a b => pick a b fun p q => P1 (toW (B p q)) (ax c) (ax d, 0)
  rw [e, e]; exact hB a b _ _ _

/-- **A law of the planes that reads torsion is zero only without torsion.** -/
theorem plane_detects (reads : ∃ a b r, ∃ T : Tor, (∀ c i j, T c i j = -T c j i) ∧ OnAxes (B a b) T r ≠ 0) {T : Tor} (h : ∀ c i j, T c i j = -T c j i) (h0 : ∀ a b r, OnAxes (B a b) T r = 0) : T = 0 := by
  have hL := L4_kept hF hT
  have hA := L4_anti hF hT hB
  -- not both numbers are zero
  have nz : on4 (L4 hF) 0 1 2 3 ≠ 0 ∨ on4 (L4 hF) 0 1 0 1 ≠ 0 := by
    by_contra hn; push Not at hn
    obtain ⟨a, b, r, T', h', hne⟩ := reads
    refine hne ?_
    rw [onAxes_eq hF hT h']
    simp only [all_zero hL hA hn.1 hn.2, mul_zero, sum_const_zero, add_zero]
  -- four different axes
  have main : ∀ {i j k l : Fin 4}, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → T l i j = 0 ∧ T i i k + T j j k = 0 := fun {i j k l} hij hik hil hjk hjl hkl => by
    obtain ⟨p1, p2⟩ := pairs_move hL hA hij hik hil hjk hjl hkl
    obtain ⟨v, hv⟩ : ∃ v, v = on4 (L4 hF) i j k l := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f, f = on4 (L4 hF) i j i j := ⟨_, rfl⟩
    rw [← hf] at p1 p2
    have s := fun g => sum_distinct hij hik hil hjk hjl hkl g
    have hkk : T i k i = -T i i k := h i k i
    have hTl : T l i j = T l i j := rfl
    -- the plane of two of the three
    have e1 : v * T l i j + f * (T i i k + T j j k) = 0 := by
      have := h0 i j ![i, j, k]
      rw [onAxes_eq hF hT h, s, s, s] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
      have q : on4 (L4 hF) i j j i = -f := by have := hA j i j i; rw [p1] at this; linarith
      rw [zero_iji hL hA hij hij, zero_iji hL hA hij (Ne.symm hjk), zero_iji hL hA hij (Ne.symm hjl), ← hf, q,
        zero_ijj hL hA hij (Ne.symm hij), zero_ijj hL hA hij (Ne.symm hik), zero_ijj hL hA hij (Ne.symm hil),
        zero_ijk hL hA hij hik hjk (Or.inl rfl), zero_ijk hL hA hij hik hjk (Or.inr (Or.inl rfl)), zero_ijk hL hA hij hik hjk (Or.inr (Or.inr rfl)), ← hv, hkk] at this
      linarith
    -- the plane of the third and the fourth
    have e2 : v * (T i i k + T j j k) - f * T l i j = 0 := by
      have := h0 k l ![i, j, k]
      rw [onAxes_eq hF hT h, s, s, s] at this
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
      have w1 : on4 (L4 hF) k l i j = v := by
        have a1 := (swaps hL hA hij hik hil hjk hjl hkl).2.1
        have a2 := hA i k j l
        have a3 := (swaps hL hA (Ne.symm hik) (Ne.symm hjk) hkl hij hil hjl).2.2.1
        have a4 := (swaps hL hA (Ne.symm hik) hkl (Ne.symm hjk) hil hij (Ne.symm hjl)).2.1
        rw [a4, a3, a2, a1, hv]; ring
      have w2 : on4 (L4 hF) k l j i = -v := by
        rw [(swaps hL hA hkl (Ne.symm hik) (Ne.symm hjk) (Ne.symm hil) (Ne.symm hjl) hij).2.2.1, w1]
      rw [w1, w2, p2, zero_ijk hL hA hkl (Ne.symm hik) (Ne.symm hil) (Or.inr (Or.inr rfl)), zero_ijk hL hA hkl (Ne.symm hik) (Ne.symm hil) (Or.inl rfl), zero_ijk hL hA hkl (Ne.symm hik) (Ne.symm hil) (Or.inr (Or.inl rfl)),
        zero_ijk hL hA hkl (Ne.symm hjk) (Ne.symm hjl) (Or.inr (Or.inr rfl)), zero_ijk hL hA hkl (Ne.symm hjk) (Ne.symm hjl) (Or.inl rfl), zero_ijk hL hA hkl (Ne.symm hjk) (Ne.symm hjl) (Or.inr (Or.inl rfl)),
        zero_iji hL hA hkl hil, zero_iji hL hA hkl hjl, zero_iji hL hA hkl hkl, hkk] at this
      linarith
    have pos : v ^ 2 + f ^ 2 ≠ 0 := fun hz => by
      have v0 : v = 0 := by nlinarith [sq_nonneg v, sq_nonneg f]
      have f0 : f = 0 := by nlinarith [sq_nonneg v, sq_nonneg f]
      have inj : Function.Injective (![i, j, k, l] : Fin 4 → Fin 4) := fun p q h => by
        fin_cases p <;> fin_cases q <;> first | rfl | exact absurd h (by simp [hij, hik, hil, hjk, hjl, hkl, Ne.symm hij, Ne.symm hik, Ne.symm hil, Ne.symm hjk, Ne.symm hjl, Ne.symm hkl])
      have sg := volume_number hL hA (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj))
      have sg' : v = ((Equiv.Perm.sign (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)) : ℤ) : ℝ) * on4 (L4 hF) 0 1 2 3 := by rw [hv]; exact sg
      have b0 : on4 (L4 hF) 0 1 2 3 = 0 := by
        rw [v0] at sg'
        exact (mul_eq_zero.1 sg'.symm).resolve_left (Int.cast_ne_zero.2 (Units.ne_zero _))
      -- and the other number
      have hε := lz_sq i₀
      have ne : ∀ a, lz i₀ a ≠ 0 := fun a e => by have := hε a; rw [e] at this; norm_num at this
      have s1 : ∀ {a y z : Fin 4}, a ≠ y → a ≠ z → on4 (L4 hF) a y a y = 0 → on4 (L4 hF) a z a z = 0 := fun {a y z} h1 h2 h => by
        by_cases hyz : y = z
        · rw [← hyz]; exact h
        · have := (on4_pair hL h1 h2 hyz).1; rw [h, mul_zero] at this; exact (mul_eq_zero.1 this).resolve_left (ne z)
      have s2 : ∀ {a y z : Fin 4}, a ≠ y → a ≠ z → on4 (L4 hF) y a y a = 0 → on4 (L4 hF) z a z a = 0 := fun {a y z} h1 h2 h => by
        by_cases hyz : y = z
        · rw [← hyz]; exact h
        · have := (on4_pair hL h1 h2 hyz).2; rw [h, mul_zero] at this; exact (mul_eq_zero.1 this).resolve_left (ne z)
      have g0 : on4 (L4 hF) 0 1 0 1 = 0 := by
        rw [f0] at hf
        have all : ∀ b, b ≠ i → on4 (L4 hF) i b i b = 0 := fun b hb => s1 hij (Ne.symm hb) hf.symm
        by_cases h1 : i = 1
        · subst h1
          have t1 := all 2 (by decide)
          have t2 := s2 (a := 2) (y := 1) (z := 0) (by decide) (by decide) t1
          exact s1 (by decide) (by decide) t2
        · exact s2 (Ne.symm h1) (by decide) (all 1 (Ne.symm h1))
      exact nz.elim (fun h => h b0) fun h => h g0
    constructor
    · have : (v ^ 2 + f ^ 2) * T l i j = 0 := by linear_combination v * e1 - f * e2
      exact (mul_eq_zero.1 this).resolve_left pos
    · have : (v ^ 2 + f ^ 2) * (T i i k + T j j k) = 0 := by linear_combination f * e1 + v * e2
      exact (mul_eq_zero.1 this).resolve_left pos
  -- every entry
  have four : ∀ {i j : Fin 4}, i ≠ j → ∃ k l, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := fun {i j} hij => by
    obtain ⟨k, hk⟩ := exists_other (s := {i, j}) (lt_of_le_of_lt card_le_two (by norm_num))
    obtain ⟨l, hl⟩ := exists_other (s := {i, j, k}) (lt_of_le_of_lt card_le_three (by norm_num))
    simp only [mem_insert, mem_singleton, not_or] at hk hl
    exact ⟨k, l, Ne.symm hk.1, Ne.symm hl.1, Ne.symm hk.2, Ne.symm hl.2.1, Ne.symm hl.2.2⟩
  have diag : ∀ {i k : Fin 4}, i ≠ k → T i i k = 0 := fun {i k} hik => by
    obtain ⟨j, l, h1, h2, h3, h4, h5⟩ := four hik
    have a := (main h1 hik h2 (Ne.symm h3) h5 h4).2
    have b := (main h2 hik h1 (Ne.symm h4) (Ne.symm h5) h3).2
    have c := (main h5 (Ne.symm h3) (Ne.symm h1) (Ne.symm h4) (Ne.symm h2) (Ne.symm hik)).2
    linarith
  funext c i j
  show T c i j = 0
  by_cases hij : i = j
  · subst hij; have := h c i i; linarith
  by_cases hci : c = i
  · subst hci; exact diag hij
  by_cases hcj : c = j
  · subst hcj; rw [h, diag (Ne.symm hij), neg_zero]
  obtain ⟨k, hk⟩ := exists_other (s := {i, j, c}) (lt_of_le_of_lt card_le_three (by norm_num))
  simp only [mem_insert, mem_singleton, not_or] at hk
  exact (main hij (Ne.symm hk.1) (Ne.symm hci) (Ne.symm hk.2.1) (Ne.symm hcj) hk.2.2).1

/-- **A source fixes the torsion at the point**: two torsions with the same values are the same. -/
theorem plane_fixes (reads : ∃ a b r, ∃ T : Tor, (∀ c i j, T c i j = -T c j i) ∧ OnAxes (B a b) T r ≠ 0) {T T' : Tor} (h : ∀ c i j, T c i j = -T c j i) (h' : ∀ c i j, T' c i j = -T' c j i)
    (he : ∀ a b r, OnAxes (B a b) T r = OnAxes (B a b) T' r) : T = T' := by
  refine sub_eq_zero.1 (plane_detects hF hT hB reads (T := T - T') (fun c i j => by simp only [Pi.sub_apply]; rw [h, h']; ring) fun a b r => ?_)
  have := he a b r
  rw [onAxes_eq hF hT h, onAxes_eq hF hT h'] at this
  rw [onAxes_eq hF hT (fun c i j => by simp only [Pi.sub_apply]; rw [h, h']; ring)]
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
  linarith

end Detect

end RH.TorsionForms
