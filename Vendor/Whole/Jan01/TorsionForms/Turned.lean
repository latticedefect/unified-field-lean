import Vendor.Whole.Jan01.TorsionForms.Lovelock

/-!
# Lovelock's list from symmetry

* `TurnsD Φ M`: the law turns with the frame, and the volume with it: for a turn of determinant one it is `TurnsN` (`turnsD_one`), for a mirror the law changes sign, as the volume does.
* **`one_volume`**: a table with as many places as there are directions, that every turn and every mirror keeps up to the sign of the volume, is a number times the volume. A mirror asks that every direction be there an odd number of times; there are only as many places as directions, so each is there once.
* **`lovelock`**: a law that is a form and turns with the frame, mirrors too, is `∑_k α_k` times Lovelock's tensor of order `k`, `k ≤ m/2`.

**What it teaches.** Lovelock's list is short for a counting reason. A law in `n` dimensions has one place for its own direction and one for each of the `n − 1` it is read on. A mirror lets nothing be paired with itself, so all `n` directions of space-time have to fill the `n` places.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix RH.CascadeBoxes RH.FromSymmetry

variable {m n : ℕ}

/-! ## A table with `n` places in `n` dimensions -/

section Volume

variable {P : (Fin n → Fin n) → ℝ}

/-- `M` keeps the table, up to the volume. -/
def KeepsV (P : (Fin n → Fin n) → ℝ) (M : Mat n) : Prop := ∀ q, ∑ t : Fin n → Fin n, (∏ i, M (t i) (q i)) * P t = M.det * P q

/-- The mirror in the direction `i`. -/
def mirror (i : Fin n) : Mat n := Matrix.diagonal fun j => if j = i then -1 else 1

theorem mirror_det (i : Fin n) : (mirror i).det = -1 := by rw [mirror, det_diagonal]; simp

theorem mirror_turn (ε : Fin n → ℝ) (i : Fin n) : Turn ε (mirror i) := by
  rw [Turn, mirror, diagonal_transpose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext j; split_ifs <;> ring

theorem mirror_full (h : ∀ i, KeepsV P (mirror i)) {q : Fin n → Fin n} (hq : P q ≠ 0) : Function.Bijective q := by
  refine (Finite.injective_iff_bijective.1 (Finite.injective_iff_surjective.2 fun i => ?_))
  by_contra hi
  push Not at hi
  have e := h i q
  rw [mirror_det, sum_eq_single q (fun t _ ht => ?_) (by simp)] at e
  · rw [prod_eq_one fun j _ => ?_] at e
    · exact hq (by linarith)
    · rw [mirror, diagonal_apply_eq, if_neg (hi j)]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ht
    rw [prod_eq_zero (mem_univ j) (show mirror i (t j) (q j) = 0 from diagonal_apply_ne _ hj), zero_mul]

theorem slant_swap (hm : ∀ i, KeepsV P (mirror i)) {y z : Fin n} (hyz : y ≠ z) {c s t : ℝ} (hc : c ^ 2 - s * t = 1) (hst : s * t ≠ 0) (h : KeepsV P (mix y z c s t))
    {q : Fin n → Fin n} (hq : Function.Injective q) {i j : Fin n} (hi : q i = y) (hj : q j = z) : P (q ∘ Equiv.swap i j) = -P q := by
  have hij : i ≠ j := fun e => hyz (by rw [← hi, ← hj, e])
  have e := h q
  rw [det_mix hyz, hc, one_mul] at e
  have p1 : ∏ l, mix y z c s t (q l) (q l) = c * c := by
    have : ∀ l, mix y z c s t (q l) (q l) = (if l = i then c else 1) * if l = j then c else 1 := fun l => by
      by_cases h1 : l = i
      · subst h1; simp [mix, hi, hij]
      · by_cases h2 : l = j
        · subst h2; simp [mix, hj, h1, Ne.symm hyz]
        · have a1 : q l ≠ y := fun e => h1 (hq (e.trans hi.symm))
          have a2 : q l ≠ z := fun e => h2 (hq (e.trans hj.symm))
          simp [mix, a1, a2, h1, h2]
    simp only [this, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
  have p2 : ∏ l, mix y z c s t ((q ∘ Equiv.swap i j) l) (q l) = t * s := by
    have : ∀ l, mix y z c s t ((q ∘ Equiv.swap i j) l) (q l) = (if l = i then t else 1) * if l = j then s else 1 := fun l => by
      by_cases h1 : l = i
      · subst h1; simp [mix, hi, hj, hij, Ne.symm hyz]
      · by_cases h2 : l = j
        · subst h2; simp [mix, hj, hi, h1, Ne.symm hyz]
        · have a1 : q l ≠ y := fun e => h1 (hq (e.trans hi.symm))
          have a2 : q l ≠ z := fun e => h2 (hq (e.trans hj.symm))
          simp [mix, Equiv.swap_apply_of_ne_of_ne h1 h2, a1, a2, h1, h2]
    simp only [this, prod_mul_distrib, prod_ite_eq', mem_univ, if_true]
  have ne : q ≠ q ∘ Equiv.swap i j := fun e => hij (hq (by have := congrFun e i; simpa using this))
  rw [sum_eq_add q (q ∘ Equiv.swap i j) ne (fun u _ hu => ?_) (by simp) (by simp), p1, p2] at e
  · have : s * t * (P (q ∘ Equiv.swap i j) + P q) = 0 := by linear_combination e - hc * P q
    linarith [(mul_eq_zero.1 this).resolve_left hst]
  · by_cases hu0 : P u = 0
    · rw [hu0, mul_zero]
    have ui := (mirror_full hm hu0).1
    by_contra hne
    have fac : ∀ l, mix y z c s t (u l) (q l) ≠ 0 := fun l h0 => hne (by rw [prod_eq_zero (mem_univ l) h0, zero_mul])
    have off : ∀ l, l ≠ i → l ≠ j → u l = q l := fun l h1 h2 => by
      by_contra h3
      have a1 : q l ≠ y := fun e => h1 (hq (e.trans hi.symm))
      have a2 : q l ≠ z := fun e => h2 (hq (e.trans hj.symm))
      exact fac l (by simp [mix, a1, a2, h3])
    have yz : ∀ l, q l = y ∨ q l = z → u l = y ∨ u l = z := fun l h1 => by
      by_contra h2; push Not at h2
      have h3 : u l ≠ q l := fun e => by rcases h1 with h1 | h1 <;> [exact h2.1 (e.trans h1); exact h2.2 (e.trans h1)]
      exact fac l (by simp [mix, h2.1, h2.2, h3])
    rcases yz i (Or.inl hi) with a | a
    · have b : u j = z := (yz j (Or.inr hj)).resolve_left fun b => hij (ui (a.trans b.symm))
      refine hu.1 (funext fun l => ?_)
      by_cases h1 : l = i
      · rw [h1, a, hi]
      · by_cases h2 : l = j
        · rw [h2, b, hj]
        · exact off l h1 h2
    · have b : u j = y := (yz j (Or.inr hj)).resolve_right fun b => hij (ui (a.trans b.symm))
      refine hu.2 (funext fun l => ?_)
      by_cases h1 : l = i
      · rw [h1, a]; simp [hj]
      · by_cases h2 : l = j
        · rw [h2, b]; simp [hi]
        · rw [off l h1 h2]; simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- **Every direction once**: a table with `n` places in `n` dimensions that the mirrors and one slanted turn in each plane keep up to the volume is a number times the volume. -/
theorem one_volume (hm : ∀ i, KeepsV P (mirror i)) (hs : ∀ y z : Fin n, y ≠ z → ∃ c s t : ℝ, c ^ 2 - s * t = 1 ∧ s * t ≠ 0 ∧ KeepsV P (mix y z c s t)) (q : Fin n → Fin n) :
    P q = P id * Matrix.det (Matrix.of fun i => (ax (q i) : Fin n → ℝ)) := by
  have e : (Matrix.of fun i => (ax (q i) : Fin n → ℝ)) = (1 : Mat n).submatrix q id := by ext i j; rw [submatrix_apply, one_apply]; rfl
  by_cases hq : Function.Bijective q
  · obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (Fin n), q = σ := ⟨Equiv.ofBijective q hq, rfl⟩
    rw [e, det_permute, det_one, mul_one]
    have sw : ∀ (τ : Equiv.Perm (Fin n)) (i j : Fin n), i ≠ j → P (τ ∘ Equiv.swap i j) = -P τ := fun τ i j hij => by
      obtain ⟨c, s, t, hc, hst, h⟩ := hs (τ i) (τ j) fun e => hij (τ.injective e)
      exact slant_swap hm (fun e => hij (τ.injective e)) hc hst h τ.injective rfl rfl
    clear e hq
    induction σ using Equiv.Perm.swap_induction_on' with
    | one => simp
    | mul_swap τ i j hij ih =>
      rw [show (⇑(τ * Equiv.swap i j) : Fin n → Fin n) = τ ∘ Equiv.swap i j from rfl, sw τ i j hij, ih, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
      push_cast; ring
  · rw [not_ne_iff.1 (mt (mirror_full hm) hq)]
    have : ¬Function.Injective q := fun h => hq (Finite.injective_iff_bijective.1 h)
    rw [Function.not_injective_iff] at this
    obtain ⟨i, j, h1, h2⟩ := this
    rw [Matrix.det_zero_of_row_eq h2 (show ax (q i) = ax (q j) by rw [h1]), mul_zero]

end Volume

/-! ## The numbers of a law that turns -/

/-- **The law turns with the frame, and the volume with it.** -/
def TurnsD (Φ : FluxN m) (M : Mat (m + 1)) : Prop := ∀ a x (y : Fin m → Fin m → Mat (m + 1)), Skew y → (∀ i j, (y i j)ᵀ = -y i j) →
  ∑ b, M b a * Φ b (fun i => M *ᵥ x i) (fun i j => M * y i j * Mᵀ) = M.det * Φ a x y

theorem turnsD_one {Φ : FluxN m} {M : Mat (m + 1)} (h : M.det = 1) : TurnsD Φ M ↔ TurnsN Φ M := by simp only [TurnsD, TurnsN, h, one_mul]

/-- Half the turning from `u` to `v`. -/
def hw (u v : Fin n → ℝ) : Sk n := ⟨(1 / 2 : ℝ) • Matrix.of fun p q => wd u v p q, by
  show _ᵀ = -_; ext p q; simp only [transpose_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.of_apply, smul_eq_mul, wd]; ring⟩

theorem hw_apply (u v : Fin n → ℝ) (p q : Fin n) : (hw u v).1 p q = 1 / 2 * (u p * v q - u q * v p) := rfl

theorem hw_ext {w w' : Sk n} (h : ∀ p q, w.1 p q = w'.1 p q) : w = w' := Subtype.ext (by ext p q; exact h p q)

theorem hw_swap (u v : Fin n → ℝ) : hw v u = -hw u v := hw_ext fun p q => by
  show _ = -(hw u v).1 p q; rw [hw_apply, hw_apply]; ring

/-- A cut reading of `m` vectors. -/
def vread (F : Reading m (Fin n → ℝ) (Sk n)) (π : Fin m → Fin m) (V : Fin m → Fin n → ℝ) : ℝ := F (cutX π V) (cutY π fun l k => hw (V l) (V k))

section

variable {F : Reading m (Fin n → ℝ) (Sk n)} (hF : RowLin F) {π : Fin m → Fin m} (hπ : ∀ l, π (π l) = l)
include hπ

theorem vread_update (V : Fin m → Fin n → ℝ) (i : Fin m) (p : Fin n → ℝ) :
    cutX π (Function.update V i p) = Function.update (cutX π V) i (if π i = i then p else 0) ∧
      cutY π (fun l k => hw (Function.update V i p l) (Function.update V i p k)) = setY (cutY π fun l k => hw (V l) (V k)) i (Pi.single (π i) (hw p (V (π i)))) := by
  constructor
  · funext l; by_cases h : l = i
    · subst h; simp [cutX]
    · simp [cutX, h]
  · funext l k; unfold cutY setY
    by_cases h1 : l = i
    · subst h1; rw [if_pos rfl]
      by_cases h2 : k = l
      · rw [if_pos h2, if_neg fun h => h.2 h2.symm]
      · rw [if_neg h2, Pi.single_apply]
        by_cases h3 : k = π l
        · subst h3; rw [if_pos ⟨rfl, Ne.symm h2⟩, if_pos rfl]; show hw (Function.update V l p l) (Function.update V l p (π l)) = _; rw [Function.update_self, Function.update_of_ne h2]
        · rw [if_neg fun h => h3 h.1.symm, if_neg h3]
    · rw [if_neg h1]
      by_cases h2 : k = i
      · subst h2; rw [if_pos rfl, Pi.single_apply]
        by_cases h3 : l = π k
        · subst h3; rw [if_pos ⟨hπ k, h1⟩, if_pos rfl]; show hw (Function.update V k p (π k)) (Function.update V k p k) = _; rw [Function.update_self, Function.update_of_ne h1]; exact hw_swap _ _
        · rw [if_neg fun h => h3 (by rw [← h.1, hπ]), if_neg h3, neg_zero]
      · rw [if_neg h2]; show (if π l = k ∧ l ≠ k then hw (Function.update V i p l) (Function.update V i p k) else 0) = if π l = k ∧ l ≠ k then hw (V l) (V k) else 0
        rw [Function.update_of_ne h1, Function.update_of_ne h2]

include hF

/-- It is linear in each vector. -/
def vmulti : MultilinearMap ℝ (fun _ : Fin m => Fin n → ℝ) ℝ :=
  have sk : ∀ V : Fin m → Fin n → ℝ, Skew (cutY π fun l k => hw (V l) (V k)) := fun V => cutY_skew hπ fun _ _ => hw_swap _ _
  MultilinearMap.mk' (vread F π)
    (fun V i p q => by
      have := hF (cutX π V) _ (sk V) i (if π i = i then p else 0) (if π i = i then q else 0) (Pi.single (π i) (hw p (V (π i)))) (Pi.single (π i) (hw q (V (π i)))) 1 1
      simp only [vread, (vread_update hπ V i _).1, (vread_update hπ V i _).2]
      rw [one_mul, one_mul] at this; rw [← this]; congr 2
      · split_ifs <;> simp
      · rw [one_smul, one_smul, ← Pi.single_add]; congr 1
        exact hw_ext fun a b => by show _ = (hw p _).1 a b + (hw q _).1 a b; simp only [hw_apply, Pi.add_apply]; ring)
    fun V i t p => by
      have := hF (cutX π V) _ (sk V) i (if π i = i then p else 0) 0 (Pi.single (π i) (hw p (V (π i)))) 0 t 0
      simp only [vread, (vread_update hπ V i _).1, (vread_update hπ V i _).2]
      rw [zero_mul, add_zero] at this; rw [smul_eq_mul, ← this]; congr 2
      · split_ifs <;> simp
      · rw [smul_zero, add_zero, ← Pi.single_smul]; congr 1
        exact hw_ext fun a b => by show _ = t * (hw p _).1 a b; simp only [hw_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem vread_expand (V : Fin m → Fin n → ℝ) : vread F π V = ∑ s : Fin m → Fin n, (∏ l, V l (s l)) * tens F π s := by
  have e : V = fun l => ∑ q, V l q • ax q := by funext l a; simp [ax]
  show vmulti hF hπ V = _
  conv_lhs => rw [e]
  rw [MultilinearMap.map_sum]
  simp only [MultilinearMap.map_smul_univ, smul_eq_mul]; rfl

end

/-- The numbers of a law, with the direction of the frame as the first place. -/
def nums (Φ : FluxN m) (π : Fin m → Fin m) (t : Fin (m + 1) → Fin (m + 1)) : ℝ := tens (toR Φ (t 0)) π fun i => t i.succ

theorem nums_keeps {Φ : FluxN m} (hF : IsFormN Φ) {π : Fin m → Fin m} (hπ : ∀ l, π (π l) = l) {M : Mat (m + 1)} (h : TurnsD Φ M) : KeepsV (nums Φ π) M := fun q => by
  have k := h (q 0) (cutX π fun l => ax (q l.succ)) (fun i j => (cutY π (fun l k => hw (ax (q l.succ)) (ax (q k.succ))) i j).1)
    (fun i j => congrArg Subtype.val (cutY_skew hπ (fun _ _ => hw_swap _ _) i j)) fun i j => (cutY π (fun l k => hw (ax (q l.succ)) (ax (q k.succ))) i j).2
  have col : ∀ j : Fin (m + 1), M *ᵥ ax j = fun p => M p j := fun j => by funext p; simp [mulVec, dotProduct, ax]
  have R : M.det * nums Φ π q = M.det * Φ (q 0) (cutX π fun l => ax (q l.succ)) (fun i j => (cutY π (fun l k => hw (ax (q l.succ)) (ax (q k.succ))) i j).1) := rfl
  rw [R, ← k, ← (Fin.consEquiv fun _ => Fin (m + 1)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  have v := vread_expand (hF.form b).row hπ fun l p => M p (q l.succ)
  have e : Φ b (fun i => M *ᵥ cutX π (fun l => ax (q l.succ)) i) (fun i j => M * (cutY π (fun l k => hw (ax (q l.succ)) (ax (q k.succ))) i j).1 * Mᵀ) = vread (toR Φ b) π fun l p => M p (q l.succ) := by
    show _ = Φ b _ _
    congr 1
    · funext i; unfold cutX; split_ifs
      · exact col _
      · exact mulVec_zero M
    · funext i j; unfold cutY; split_ifs
      · ext a c
        have := conj_apply Mᵀ (hw (ax (q i.succ)) (ax (q j.succ))).1 a c
        rw [transpose_transpose] at this
        rw [this]; simp only [hw_apply, transpose_apply]
        have s : ∀ i j : Fin (m + 1), ∑ p, M a p * ∑ r, M c r * (ax i p * ax j r) = M a i * M c j := fun i j => by simp [ax]
        have s' : ∀ i j : Fin (m + 1), ∑ p, M a p * ∑ r, M c r * (ax i r * ax j p) = M c i * M a j := fun i j => by simp [ax, mul_comm]
        calc _ = 1 / 2 * (∑ p, M a p * ∑ r, M c r * (ax (q i.succ) p * ax (q j.succ) r) - ∑ p, M a p * ∑ r, M c r * (ax (q i.succ) r * ax (q j.succ) p)) := by
              rw [← sum_sub_distrib, mul_sum]; refine sum_congr rfl fun p _ => ?_
              rw [← mul_sub, ← sum_sub_distrib, mul_left_comm, mul_sum (a := 1 / 2)]; congr 1
              exact sum_congr rfl fun r _ => by ring
          _ = _ := by rw [s, s']; try ring
      · show M * 0 * Mᵀ = 0; simp
  rw [e, v, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Fin.prod_univ_succ]; show M b (q 0) * (∏ i, M (s i) (q i.succ)) * _ = _; rw [mul_assoc]; rfl

/-- The curvature with the two directions of space-time first. -/
def rup (ε : Fin n → ℝ) (R : Cu n) : Cu n := fun j k b c => upN ε R j k b c

/-- **Lovelock's list.** In `m + 1` dimensions, with any signs of the metric, a law that is a form and turns with the frame, mirrors too, is a sum of Lovelock's tensors of the orders `0` to `m/2`. -/
theorem lovelock {ε : Fin (m + 1) → ℝ} (hε : ∀ a, ε a * ε a = 1) {Φ : FluxN m} (hF : IsFormN Φ) (hT : ∀ M, Turn ε M → TurnsD Φ M) :
    ∃ α : ℕ → ℝ, ∀ R ∈ Alg (m + 1), ∀ a d, starN ε Φ R a d = ε d * ∑ k ∈ range (m / 2 + 1), α k * (lovR (m + 1) k).val (rup ε R) d a := by
  have one : ∀ π ∈ pairings m, ∃ c : ℝ, ∀ R d a, ∑ r : Fin m → Fin (m + 1), volN d r * ∑ s, wt π (fun l => ax (r l)) (cuN ε R r) s * tens (toR Φ a) π s = c * (lovR (m + 1) (firsts π).card).val (rup ε R) d a := fun π hπ => by
    have inv := mem_pairings.1 hπ
    have v := one_volume (P := nums Φ π) (fun i => nums_keeps hF inv (hT _ (mirror_turn ε i))) fun y z hyz => by
      obtain ⟨c, s, t, -, hc, hs, hT', hd⟩ := slant_exists hε hyz
      obtain ⟨h1, -⟩ := slant_numbers hε hyz hs hc hT'
      have ne : ∀ a, ε a ≠ 0 := fun a e => by have := hε a; rw [e] at this; norm_num at this
      rw [det_mix hyz] at hd
      refine ⟨c, s, t, hd, mul_ne_zero hs ?_, nums_keeps hF inv (hT _ hT')⟩
      rw [h1]; exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hs (ne _)) (ne _))
    obtain ⟨c, -, hc⟩ := pair_volumes inv
    refine ⟨nums Φ π id * c, fun R d a => ?_⟩
    rw [mul_assoc, show (rup ε R) = fun x x' b b' => upN ε R x x' b b' from rfl, ← hc, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have t : tens (toR Φ a) π s = nums Φ π id * volN a s := by
      have := v (Matrix.vecCons a s)
      rw [show nums Φ π (Matrix.vecCons a s) = tens (toR Φ a) π s from rfl] at this
      rw [this, volN]; congr 2; funext i; refine Fin.cases rfl (fun i => rfl) i
    rw [t]; show _ * (wt π (fun l => ax (r l)) (fun l k => upN ε R (r l) (r k)) s * _) = _; ring
  choose! c hc using one
  refine ⟨fun k => ∑ π ∈ (pairings m).filter fun π => (firsts π).card = k, c π, fun R hR a d => ?_⟩
  show ε d * _ = _
  congr 1
  have h1 : ∑ r : Fin m → Fin (m + 1), volN d r * Φ a (fun i => ax (r i)) (cuN ε R r) = ∑ π ∈ pairings m, c π * (lovR (m + 1) (firsts π).card).val (rup ε R) d a := by
    rw [sum_congr rfl fun π hπ => (hc π hπ R d a).symm, sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [on_axesN hF ε hR, mul_sum]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (t := range (m / 2 + 1)) (g := fun π => (firsts π).card) fun π hπ => mem_range.2 (firsts_card (mem_pairings.1 hπ))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]; exact sum_congr rfl fun π hπ => by rw [(mem_filter.1 hπ).2]

end RH.TorsionForms
