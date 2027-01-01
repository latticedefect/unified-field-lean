import Mathlib

/-!
# The curvature at a point of space-time is twenty numbers, ten of them free of matter

Tom, 2026-12-31: "do all of it". The box is from Emad Mostaque's CASCADE (`Derivations/TidalObservers.lean`). The tree has the symmetries of Riemann's tensor of a metric (`riemann_antisymm`, `riemann_bianchi_first`) and that in three dimensions Ricci is all of it (`riemann_three_determined`); the count was not there.

* `Curv`: the tensors with the symmetries of Riemann's. `pair_symm`: the exchange of the pairs follows. **`twenty`**: in four dimensions they are a space of dimension `20`.
* `ricL`: the contraction with any signs `ε` (Lorentz's or Euclid's), onto the symmetric tensors, which have dimension `10` (`ten`). **`vacuum_ten`**: the curvatures with Ricci zero, those of empty space, have dimension `10`.
* **`tides`**: in empty space the curvature is known from what an observer at rest sees: the tides `R(0,i,0,j)` and the twists `R(0,i,j,k)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CascadeBoxes

/-- Tensors with four indices. -/
abbrev T4 := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ

/-- **The symmetries of the curvature.** -/
def Curv : Submodule ℝ T4 where
  carrier := {R | (∀ a b c d, R b a c d = -R a b c d) ∧ (∀ a b c d, R a b d c = -R a b c d) ∧ ∀ a b c d, R a b c d + R a c d b + R a d b c = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro R S ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩ <;> simp only [Pi.add_apply]
    · rw [a1, b1]; ring
    · rw [a2, b2]; ring
    · linear_combination a3 a b c d + b3 a b c d
  smul_mem' := by
    rintro r R ⟨a1, a2, a3⟩
    refine ⟨fun a b c d => ?_, fun a b c d => ?_, fun a b c d => ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
    · rw [a1]; ring
    · rw [a2]; ring
    · linear_combination r * a3 a b c d

theorem pair_symm {R : T4} (h : R ∈ Curv) (a b c d : Fin 4) : R a b c d = R c d a b := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 := h3 a b c d
  have e2 := h3 b c d a
  have e3 := h3 c d a b
  have e4 := h3 d a b c
  linarith [h1 a b c d, h1 a b d c, h1 a c b d, h1 a c d b, h1 a d b c, h1 a d c b, h1 b c a d, h1 b c d a, h1 b d a c, h1 b d c a, h1 c d a b, h1 c d b a,
    h2 a b c d, h2 b a c d, h2 a c b d, h2 c a b d, h2 a d b c, h2 d a b c, h2 b c a d, h2 c b a d, h2 b d a c, h2 d b a c, h2 c d a b, h2 d c a b]

theorem diag_zero {R : T4} (h : R ∈ Curv) (a c d : Fin 4) : R a a c d = 0 ∧ R c d a a = 0 := by
  have h1 := h.1 a a c d
  have h2 := h.2.1 c d a a
  exact ⟨by linarith, by linarith⟩

/-- **A curvature is zero when its entries on ordered pairs are.** -/
theorem zero_of_pairs {R : T4} (h : R ∈ Curv) (H : ∀ a b c d, a < b → c < d → R a b c d = 0) : R = 0 := by
  have h1 : ∀ a b c d, c < d → R a b c d = 0 := fun a b c d hcd => by
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact H a b c d hab hcd
    · exact (diag_zero h a c d).1
    · rw [h.1 b a c d, H b a c d hab hcd, neg_zero]
  funext a b c d
  show R a b c d = 0
  rcases lt_trichotomy c d with hcd | rfl | hcd
  · exact h1 a b c d hcd
  · exact (diag_zero h c a b).2
  · rw [h.2.1 a b d c, h1 a b d c hcd, neg_zero]

/-- The place of a pair among the six, and its sign. -/
def pl : Fin 4 → Fin 4 → Fin 6 := ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]]
def sn : Fin 4 → Fin 4 → ℤ := ![![0, 1, 1, 1], ![-1, 0, 1, 1], ![-1, -1, 0, 1], ![-1, -1, -1, 0]]

/-- The symmetric table of six by six with one entry tied by the cyclic identity. -/
def tab (c : Fin 20 → ℝ) : Fin 6 → Fin 6 → ℝ :=
  ![![c 0, c 1, c 2, c 3, c 4, c 5], ![c 1, c 6, c 7, c 8, c 9, c 10], ![c 2, c 7, c 11, c 9 - c 5, c 12, c 13],
    ![c 3, c 8, c 9 - c 5, c 14, c 15, c 16], ![c 4, c 9, c 12, c 15, c 17, c 18], ![c 5, c 10, c 13, c 16, c 18, c 19]]

/-- The curvature with the given twenty numbers. -/
def dec (c : Fin 20 → ℝ) : T4 := fun a b x y => (sn a b : ℝ) * sn x y * tab c (pl a b) (pl x y)

/-- The twenty numbers of a tensor. -/
def rd : T4 →ₗ[ℝ] (Fin 20 → ℝ) where
  toFun R := ![R 0 1 0 1, R 0 1 0 2, R 0 1 0 3, R 0 1 1 2, R 0 1 1 3, R 0 1 2 3, R 0 2 0 2, R 0 2 0 3, R 0 2 1 2, R 0 2 1 3, R 0 2 2 3, R 0 3 0 3, R 0 3 1 3, R 0 3 2 3, R 1 2 1 2, R 1 2 1 3, R 1 2 2 3, R 1 3 1 3, R 1 3 2 3, R 2 3 2 3]
  map_add' R S := by ext i; fin_cases i <;> rfl
  map_smul' r R := by ext i; fin_cases i <;> rfl

theorem dec_mem (c : Fin 20 → ℝ) : dec c ∈ Curv := by
  have s1 : ∀ a b, (sn b a : ℝ) = -sn a b := by
    have : ∀ a b, sn b a = -sn a b := by decide
    intro a b; rw [this]; push_cast; ring
  have p1 : ∀ a b, pl b a = pl a b := by decide
  refine ⟨fun a b x y => ?_, fun a b x y => ?_, ?_⟩
  · simp only [dec]; rw [s1, p1]; ring
  · simp only [dec]; rw [s1 x y, p1 x y]; ring
  · intro a b x y
    fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp [dec, sn, pl, tab] <;> ring

theorem rd_dec (c : Fin 20 → ℝ) : rd (dec c) = c := by
  ext i; fin_cases i <;> simp [rd, dec, sn, pl, tab]

theorem rd_inj {R : T4} (h : R ∈ Curv) (h0 : rd R = 0) : R = 0 := by
  have z : ∀ i, rd R i = 0 := fun i => by rw [h0]; rfl
  have z0 := z 0; have z1 := z 1; have z2 := z 2; have z3 := z 3; have z4 := z 4; have z5 := z 5; have z6 := z 6; have z7 := z 7; have z8 := z 8; have z9 := z 9
  have z10 := z 10; have z11 := z 11; have z12 := z 12; have z13 := z 13; have z14 := z 14; have z15 := z 15; have z16 := z 16; have z17 := z 17; have z18 := z 18; have z19 := z 19
  change R 0 1 0 1 = 0 at z0; change R 0 1 0 2 = 0 at z1; change R 0 1 0 3 = 0 at z2; change R 0 1 1 2 = 0 at z3; change R 0 1 1 3 = 0 at z4; change R 0 1 2 3 = 0 at z5
  change R 0 2 0 2 = 0 at z6; change R 0 2 0 3 = 0 at z7; change R 0 2 1 2 = 0 at z8; change R 0 2 1 3 = 0 at z9; change R 0 2 2 3 = 0 at z10; change R 0 3 0 3 = 0 at z11
  change R 0 3 1 3 = 0 at z12; change R 0 3 2 3 = 0 at z13; change R 1 2 1 2 = 0 at z14; change R 1 2 1 3 = 0 at z15; change R 1 2 2 3 = 0 at z16; change R 1 3 1 3 = 0 at z17; change R 1 3 2 3 = 0 at z18; change R 2 3 2 3 = 0 at z19
  have tied : R 0 3 1 2 = 0 := by
    have e1 := h.2.2 0 1 2 3
    have e2 := h.2.1 0 2 1 3
    linarith
  refine zero_of_pairs h fun a b c d hab hcd => ?_
  have ps := pair_symm h a b c d
  fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | (fin_cases c <;> fin_cases d <;> first | exact absurd hcd (by decide) | assumption | (exact ps.trans (by assumption)))

/-- The twenty numbers are coordinates. -/
def curvEquiv : Curv ≃ₗ[ℝ] (Fin 20 → ℝ) :=
  LinearEquiv.ofBijective (rd.comp Curv.subtype) ⟨(injective_iff_map_eq_zero _).2 fun R h => Subtype.ext (rd_inj R.2 h), fun c => ⟨⟨dec c, dec_mem c⟩, rd_dec c⟩⟩

/-- **The curvature at a point of a four-dimensional space has twenty numbers.** -/
theorem twenty : Module.finrank ℝ Curv = 20 := by rw [curvEquiv.finrank_eq, Module.finrank_fin_fun]

/-! ## Ricci -/

/-- The symmetric tensors. -/
def Sy : Submodule ℝ (Fin 4 → Fin 4 → ℝ) where
  carrier := {h | ∀ a b, h a b = h b a}
  zero_mem' := by simp
  add_mem' := by intro h k a b x y; simp only [Pi.add_apply]; rw [a, b]
  smul_mem' := by intro r h a x y; simp only [Pi.smul_apply]; rw [a]

def syRd : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 10 → ℝ) where
  toFun h := ![h 0 0, h 0 1, h 0 2, h 0 3, h 1 1, h 1 2, h 1 3, h 2 2, h 2 3, h 3 3]
  map_add' R S := by ext i; fin_cases i <;> rfl
  map_smul' r R := by ext i; fin_cases i <;> rfl

def syDec (c : Fin 10 → ℝ) : Fin 4 → Fin 4 → ℝ := ![![c 0, c 1, c 2, c 3], ![c 1, c 4, c 5, c 6], ![c 2, c 5, c 7, c 8], ![c 3, c 6, c 8, c 9]]

theorem ten : Module.finrank ℝ Sy = 10 := by
  have e : Sy ≃ₗ[ℝ] (Fin 10 → ℝ) := LinearEquiv.ofBijective (syRd.comp Sy.subtype) ⟨(injective_iff_map_eq_zero _).2 fun h h0 => Subtype.ext (by
    have z : ∀ i, syRd h.1 i = 0 := fun i => by have := congrFun h0 i; exact this
    have hs := h.2
    funext a b
    show h.1 a b = 0
    have sy : h.1 a b = h.1 b a := hs a b
    fin_cases a <;> fin_cases b <;> first
      | exact z 0 | exact z 1 | exact z 2 | exact z 3 | exact z 4 | exact z 5 | exact z 6 | exact z 7 | exact z 8 | exact z 9
      | exact sy.trans (z 1) | exact sy.trans (z 2) | exact sy.trans (z 3) | exact sy.trans (z 5) | exact sy.trans (z 6) | exact sy.trans (z 8)),
    fun c => ⟨⟨syDec c, fun a b => by fin_cases a <;> fin_cases b <;> rfl⟩, by ext i; fin_cases i <;> rfl⟩⟩
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- **Ricci's tensor**, the contraction with the signs `ε`. -/
def ricL (ε : Fin 4 → ℝ) : Curv →ₗ[ℝ] Sy where
  toFun R := ⟨fun b d => ∑ a, ε a * R.1 a b a d, fun b d => Finset.sum_congr rfl fun a _ => by rw [pair_symm R.2 a b a d]⟩
  map_add' R S := Subtype.ext (funext fun b => funext fun d => by
    show ∑ a, ε a * (R.1 a b a d + S.1 a b a d) = ∑ a, ε a * R.1 a b a d + ∑ a, ε a * S.1 a b a d
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => mul_add _ _ _)
  map_smul' r R := Subtype.ext (funext fun b => funext fun d => by
    show ∑ a, ε a * (r * R.1 a b a d) = r * ∑ a, ε a * R.1 a b a d
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring)

/-- The curvature made of a symmetric tensor and the metric. -/
def kn (ε : Fin 4 → ℝ) (h : Fin 4 → Fin 4 → ℝ) : T4 := fun a b c d =>
  h a c * (if b = d then ε b else 0) + h b d * (if a = c then ε a else 0) - h a d * (if b = c then ε b else 0) - h b c * (if a = d then ε a else 0)

theorem kn_mem (ε : Fin 4 → ℝ) {h : Fin 4 → Fin 4 → ℝ} (hs : h ∈ Sy) : kn ε h ∈ Curv := by
  have g1 : ∀ a b : Fin 4, (if a = b then ε a else 0) = if b = a then ε b else 0 := fun a b => by
    by_cases e : a = b
    · subst e; rfl
    · rw [if_neg e, if_neg (Ne.symm e)]
  refine ⟨fun a b c d => by simp only [kn]; ring, fun a b c d => by simp only [kn]; ring, fun a b c d => ?_⟩
  simp only [kn]
  rw [g1 c b, g1 d b, g1 d c, hs c b, hs d b, hs d c]; ring

/-- Every symmetric tensor is the Ricci tensor of some curvature. -/
theorem ricL_surj {ε : Fin 4 → ℝ} (hε : ∀ a, ε a * ε a = 1) : Function.Surjective (ricL ε) := by
  intro h
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ a, ε a * h.1 a a := ⟨_, rfl⟩
  have hk : (fun a b => 1 / 2 * h.1 a b - T / 12 * (if a = b then ε a else 0)) ∈ Sy := fun a b => by
    show 1 / 2 * h.1 a b - T / 12 * (if a = b then ε a else 0) = 1 / 2 * h.1 b a - T / 12 * (if b = a then ε b else 0)
    rw [h.2 a b]
    by_cases e : a = b
    · subst e; rfl
    · rw [if_neg e, if_neg (Ne.symm e)]
  obtain ⟨k, hkd⟩ : ∃ k : Fin 4 → Fin 4 → ℝ, k = fun a b => 1 / 2 * h.1 a b - T / 12 * (if a = b then ε a else 0) := ⟨_, rfl⟩
  rw [← hkd] at hk
  refine ⟨⟨kn ε k, kn_mem ε hk⟩, Subtype.ext (funext fun b => funext fun d => ?_)⟩
  show ∑ a, ε a * kn ε k a b a d = h.1 b d
  have s1 : ∑ a, ε a * k a a = T / 6 := by
    have : ∀ a, ε a * k a a = 1 / 2 * (ε a * h.1 a a) - T / 12 := fun a => by rw [hkd]; simp only [if_true]; linear_combination (-T / 12) * hε a
    simp only [this]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hT, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp; ring
  have s2 : ∑ a, ε a * (k a d * (if b = a then ε b else 0)) = k b d := by
    rw [Finset.sum_eq_single b (fun a _ hab => by rw [if_neg (Ne.symm hab)]; ring) (by simp), if_pos rfl]; linear_combination k b d * hε b
  have s3 : ∑ a, ε a * (k b a * (if a = d then ε a else 0)) = k b d := by
    rw [Finset.sum_eq_single d (fun a _ hab => by rw [if_neg hab]; ring) (by simp), if_pos rfl]; linear_combination k b d * hε d
  have e : ∀ a, ε a * kn ε k a b a d = (ε a * k a a) * (if b = d then ε b else 0) + k b d - ε a * (k a d * (if b = a then ε b else 0)) - ε a * (k b a * (if a = d then ε a else 0)) := fun a => by
    simp only [kn, if_true]; linear_combination k b d * hε a
  simp only [e]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, s1, s2, s3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hkd]
  by_cases hbd : b = d <;> simp [hbd] <;> ring

/-- **In empty space ten of the twenty are left**, for every choice of the signs of the metric. -/
theorem vacuum_ten {ε : Fin 4 → ℝ} (hε : ∀ a, ε a * ε a = 1) : Module.finrank ℝ (LinearMap.ker (ricL ε)) = 10 := by
  haveI : FiniteDimensional ℝ Curv := Module.Finite.equiv curvEquiv.symm
  have h := LinearMap.finrank_range_add_finrank_ker (ricL ε)
  rw [LinearMap.range_eq_top.2 (ricL_surj hε), finrank_top, ten, twenty] at h
  omega

/-- **The tides and the twists tell all in empty space**: with Ricci zero the curvature is known from the entries with a time in them, `R(0,i,0,j)` and `R(0,i,j,k)`. -/
theorem tides {ε : Fin 4 → ℝ} (hε : ∀ a, ε a * ε a = 1) {R S : Curv} (hR : ricL ε R = 0) (hS : ricL ε S = 0) (h : ∀ i a b, R.1 0 i a b = S.1 0 i a b) : R = S := by
  obtain ⟨D, hD⟩ : ∃ D, D = R - S := ⟨_, rfl⟩
  have z : ∀ i a b, D.1 0 i a b = 0 := fun i a b => by rw [hD]; show R.1 0 i a b - S.1 0 i a b = 0; rw [h, sub_self]
  have rc : ∀ b d, ∑ a, ε a * D.1 a b a d = 0 := fun b d => by
    have h1 : ricL ε D = 0 := by rw [hD, map_sub, hR, hS, sub_self]
    have := congrFun (congrFun (congrArg Subtype.val h1) b) d
    exact this
  have ne : ∀ a, ε a ≠ 0 := fun a e => by have := hε a; rw [e] at this; norm_num at this
  have h1 := D.2.1
  have h2 := D.2.2.1
  have dz := fun a c d => diag_zero D.2 a c d
  have r12 := rc 1 2; have r13 := rc 1 3; have r23 := rc 2 3; have r11 := rc 1 1; have r22 := rc 2 2; have r33 := rc 3 3
  simp only [Fin.sum_univ_four, z, (dz _ _ _).1, (dz _ _ _).2, mul_zero, zero_add, add_zero] at r12 r13 r23 r11 r22 r33
  have q12 := (mul_eq_zero.1 r12).resolve_left (ne _); have q13 := (mul_eq_zero.1 r13).resolve_left (ne _); have q23 := (mul_eq_zero.1 r23).resolve_left (ne _)
  have f1 : D.1 2 1 2 1 = D.1 1 2 1 2 := by rw [h1, h2, neg_neg]
  have f2 : D.1 3 1 3 1 = D.1 1 3 1 3 := by rw [h1, h2, neg_neg]
  have f3 : D.1 3 2 3 2 = D.1 2 3 2 3 := by rw [h1, h2, neg_neg]
  rw [f1, f2] at r11; rw [f3] at r22
  obtain ⟨x, hx⟩ : ∃ x, x = D.1 1 2 1 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = D.1 1 3 1 3 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = D.1 2 3 2 3 := ⟨_, rfl⟩
  rw [← hx, ← hy] at r11; rw [← hx, ← hw] at r22; rw [← hy, ← hw] at r33
  have e1 := hε 1; have e2 := hε 2; have e3 := hε 3
  have x0 : x = 0 := by
    have : 2 * (ε 1 * ε 2 * x) = 0 := by linear_combination ε 1 * r11 + ε 2 * r22 - ε 3 * r33
    have := (mul_eq_zero.1 this).resolve_left two_ne_zero
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (ne _) (ne _))
  have y0 : y = 0 := by rw [x0] at r11; simpa [ne] using r11
  have w0 : w = 0 := by rw [x0] at r22; simpa [ne] using r22
  have key : D.1 = 0 := by
    refine zero_of_pairs D.2 fun a b c d hab hcd => ?_
    have g1 : D.1 1 2 1 2 = 0 := hx ▸ x0
    have g2 : D.1 1 3 1 3 = 0 := hy ▸ y0
    have g3 : D.1 2 3 2 3 = 0 := hw ▸ w0
    have g4 : D.1 1 3 2 3 = 0 := by rw [h1, h2, neg_neg]; exact q12
    have g5 : D.1 1 2 2 3 = 0 := by rw [h1, neg_eq_zero]; exact q13
    have g6 : D.1 1 2 1 3 = 0 := q23
    have ps := pair_symm D.2 a b c d
    fin_cases a <;> fin_cases b <;> first
      | exact absurd hab (by decide)
      | exact z _ _ _
      | (fin_cases c <;> fin_cases d <;> first | exact absurd hcd (by decide) | exact ps.trans (z _ _ _) | assumption | exact ps.trans (by assumption))
  rw [hD] at key
  exact sub_eq_zero.1 (Subtype.ext key)

end RH.CascadeBoxes

#print axioms RH.CascadeBoxes.twenty
#print axioms RH.CascadeBoxes.vacuum_ten
#print axioms RH.CascadeBoxes.tides
