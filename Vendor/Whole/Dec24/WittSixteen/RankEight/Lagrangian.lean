import Mathlib
import Vendor.Whole.Dec24.WittSixteen.RankEight.Count

/-!
# A half-rank totally singular subspace of `L/2L`

Tom, 2026-12-25. For `E : RH.PlaneJoins.EvenGram n` positive definite with `det G = 1`, `n = 2(k + 1)`, the quadratic
form `q = qf Ū` on `𝔽₂ⁿ` has a totally singular subspace of dimension `k + 1`, in the form
`RH.PlaneJoins.card_nbSet_lagrangian` takes (`exists_lagrangian_two`).

The proof needs no classification of quadratic forms. Write `B(x, y) = x · Ḡ y` for the polar form. **Hyperbolic
splitting** (`split_step`): on a subspace `S` where `B` is nondegenerate and `2 · #{q = 0} = |S| + 2^m` with
`|S| = 4^m`, `m ≥ 1`:
* there is a nonzero `e ∈ S` with `q(e) = 0`, then `f ∈ S` with `B(e, f) = 1`, `q(f) = 0`;
* `v ↦ (B(v, f), B(v, e), v − B(v, f) e − B(v, e) f)` is a bijection `S ≃ 𝔽₂ × 𝔽₂ × S'`,
  `S' = S ∩ ⟨e, f⟩^⊥`, with `q(αe + βf + u) = αβ + q(u)`;
* so `|S'| = 4^{m−1}`, `2 · #{q = 0 on S'} = |S'| + 2^{m−1}`, and `B` is nondegenerate on `S'`.

By induction (`exists_frame`) there are `e₁, …, e_m`, `f₁, …, f_m` in `S` with `q(eᵢ) = 0`, `B(eᵢ, eⱼ) = 0`,
`B(eᵢ, fⱼ) = δᵢⱼ`. The Gauss sum (`RH.WittSixteen.RankN.card_qf_zero_two`) gives the count on `S = 𝔽₂ⁿ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WittSixteen.Lagr

open RH.PlaneJoins Matrix Finset

variable {n : ℕ}

local notation "V" => Fin n → ZMod 2

section Form

variable (U : Matrix (Fin n) (Fin n) (ZMod 2))

/-- The polar form `B(x, y) = x · (U + Uᵀ) y`. -/
def bf (x y : V) : ZMod 2 := x ⬝ᵥ ((U + Uᵀ) *ᵥ y)

theorem bf_symm (x y : V) : bf U x y = bf U y x := by
  unfold bf
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_add, transpose_transpose, add_comm, dotProduct_comm]

theorem bf_add_left (x x' y : V) : bf U (x + x') y = bf U x y + bf U x' y := by simp [bf, add_dotProduct]
theorem bf_add_right (x y y' : V) : bf U x (y + y') = bf U x y + bf U x y' := by
  simp [bf, mulVec_add, dotProduct_add]
theorem bf_smul_left (a : ZMod 2) (x y : V) : bf U (a • x) y = a * bf U x y := by simp [bf, smul_dotProduct]
theorem bf_smul_right (a : ZMod 2) (x y : V) : bf U x (a • y) = a * bf U x y := by
  simp [bf, mulVec_smul, dotProduct_smul]
theorem bf_neg_left (x y : V) : bf U (-x) y = -bf U x y := by simp [bf]

theorem qf_add2 (x y : V) : qf U (x + y) = qf U x + qf U y + bf U x y := qf_add U x y

theorem zmod2_sq (a : ZMod 2) : a ^ 2 = a := by fin_cases a <;> rfl
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
theorem zmod2_neg (a : ZMod 2) : -a = a := by fin_cases a <;> rfl

theorem qf_smul2 (a : ZMod 2) (x : V) : qf U (a • x) = a * qf U x := by
  rw [qf_smul', zmod2_sq]

/-- `B` is alternating: `B(x, x) = 0`. -/
theorem bf_self (x : V) : bf U x x = 0 := by
  have h := qf_add2 U x x
  rw [show x + x = (2 : ZMod 2) • x by rw [two_smul], show (2 : ZMod 2) = 0 from rfl, zero_smul, qf_zero] at h
  rw [zmod2_add_self, zero_add] at h
  exact h.symm

theorem neg_eq_self (x : V) : -x = x := by
  funext i; exact zmod2_neg (x i)

end Form

/-! ## The splitting step -/

section Split

variable (U : Matrix (Fin n) (Fin n) (ZMod 2))

/-- `S'`, the part of `S` orthogonal to `e` and `f`. -/
def perp (S : Submodule (ZMod 2) V) (e f : V) : Submodule (ZMod 2) V where
  carrier := {u | u ∈ S ∧ bf U u e = 0 ∧ bf U u f = 0}
  add_mem' := by
    rintro a b ⟨ha, ha1, ha2⟩ ⟨hb, hb1, hb2⟩
    exact ⟨S.add_mem ha hb, by rw [bf_add_left, ha1, hb1, add_zero], by rw [bf_add_left, ha2, hb2, add_zero]⟩
  zero_mem' := ⟨S.zero_mem, by simp [bf], by simp [bf]⟩
  smul_mem' := by
    rintro c a ⟨ha, ha1, ha2⟩
    exact ⟨S.smul_mem c ha, by rw [bf_smul_left, ha1, mul_zero], by rw [bf_smul_left, ha2, mul_zero]⟩

theorem perp_le (S : Submodule (ZMod 2) V) (e f : V) : perp U S e f ≤ S := fun _ h => h.1

variable {U}

/-- **The hyperbolic splitting** `S ≃ 𝔽₂ × 𝔽₂ × S'`. -/
def splitS (S : Submodule (ZMod 2) V) {e f : V} (he : e ∈ S) (hf : f ∈ S) (hef : bf U e f = 1) :
    S ≃ ZMod 2 × ZMod 2 × perp U S e f where
  toFun v := (bf U v f, bf U v e,
    ⟨(v : V) - bf U v f • e - bf U v e • f,
      ⟨S.sub_mem (S.sub_mem v.2 (S.smul_mem _ he)) (S.smul_mem _ hf), by
        simp only [sub_eq_add_neg, bf_add_left, bf_neg_left, bf_smul_left, bf_self, bf_symm U f e, hef]
        ring_nf; try simp [zmod2_add_self, mul_comm], by
        simp only [sub_eq_add_neg, bf_add_left, bf_neg_left, bf_smul_left, bf_self, hef]
        ring_nf; try simp [zmod2_add_self]⟩⟩)
  invFun p := ⟨p.1 • e + p.2.1 • f + (p.2.2 : V), S.add_mem (S.add_mem (S.smul_mem _ he) (S.smul_mem _ hf)) (perp_le U S e f p.2.2.2)⟩
  left_inv v := by
    apply Subtype.ext
    simp only
    abel
  right_inv p := by
    obtain ⟨a, b, u, hu, hu1, hu2⟩ := p
    have h1 : bf U (a • e + b • f + u) f = a := by
      simp only [bf_add_left, bf_smul_left, hef, bf_self, hu2]; ring
    have h2 : bf U (a • e + b • f + u) e = b := by
      simp only [bf_add_left, bf_smul_left, bf_self, bf_symm U f e, hef, hu1]; ring
    refine Prod.ext h1 (Prod.ext h2 (Subtype.ext ?_))
    simp only [h1, h2]
    abel

theorem qf_split (e f u : V) (he : qf U e = 0) (hf : qf U f = 0) (hef : bf U e f = 1) (hu1 : bf U u e = 0)
    (hu2 : bf U u f = 0) (a b : ZMod 2) : qf U (a • e + b • f + u) = a * b + qf U u := by
  rw [qf_add2, qf_add2, qf_smul2, qf_smul2, he, hf, bf_smul_left, bf_smul_right, hef, bf_add_left, bf_smul_left,
    bf_smul_left, bf_symm U e u, bf_symm U f u, hu1, hu2]
  ring

end Split

/-! ## Counting -/

theorem card_ab (c : ZMod 2) :
    ((univ : Finset (ZMod 2 × ZMod 2)).filter fun ab => ab.1 * ab.2 + c = 0).card = if c = 0 then 3 else 1 := by
  fin_cases c <;> decide

/-- `2 · #{q = 0 on S} = |S| + 2^m`. -/
def CountHyp (U : Matrix (Fin n) (Fin n) (ZMod 2)) (S : Submodule (ZMod 2) V) (m : ℕ) : Prop :=
  Nat.card S = 4 ^ m ∧ 2 * Nat.card {v : S // qf U v = 0} = 4 ^ m + 2 ^ m

/-- `B` is nondegenerate on `S`. -/
def Nondeg (U : Matrix (Fin n) (Fin n) (ZMod 2)) (S : Submodule (ZMod 2) V) : Prop :=
  ∀ x ∈ S, (∀ y ∈ S, bf U x y = 0) → x = 0

variable {U : Matrix (Fin n) (Fin n) (ZMod 2)}

theorem count_split (S : Submodule (ZMod 2) V) {e f : V} (he : e ∈ S) (hf : f ∈ S) (hqe : qf U e = 0)
    (hqf : qf U f = 0) (hef : bf U e f = 1) :
    Nat.card S = 4 * Nat.card (perp U S e f) ∧
      Nat.card {v : S // qf U v = 0} =
        2 * Nat.card {u : perp U S e f // qf U u = 0} + Nat.card (perp U S e f) := by
  classical
  let eq := splitS (U := U) S he hf hef
  constructor
  · rw [Nat.card_congr eq, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
    ring
  · let T := perp U S e f
    have e2 : {v : S // qf U v = 0} ≃ {p : ZMod 2 × ZMod 2 × T // p.1 * p.2.1 + qf U (p.2.2 : V) = 0} := by
      refine eq.subtypeEquiv fun v => ?_
      have hv : (v : V) = (eq v).1 • e + (eq v).2.1 • f + ((eq v).2.2 : V) := by
        have := congrArg Subtype.val (eq.left_inv v)
        exact this.symm
      rw [hv, qf_split e f _ hqe hqf hef (eq v).2.2.2.2.1 (eq v).2.2.2.2.2]
    rw [Nat.card_congr e2]
    -- count fibre by fibre over `u`
    have e3 : {p : ZMod 2 × ZMod 2 × T // p.1 * p.2.1 + qf U (p.2.2 : V) = 0} ≃
        Σ u : T, {ab : ZMod 2 × ZMod 2 // ab.1 * ab.2 + qf U (u : V) = 0} :=
      { toFun := fun p => ⟨p.1.2.2, ⟨(p.1.1, p.1.2.1), p.2⟩⟩
        invFun := fun s => ⟨(s.2.1.1, s.2.1.2, s.1), s.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e3, Nat.card_sigma]
    have hfib : ∀ u : T, Nat.card {ab : ZMod 2 × ZMod 2 // ab.1 * ab.2 + qf U (u : V) = 0} =
        if qf U (u : V) = 0 then 3 else 1 := by
      intro u
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_ab]
    have hsum : ∀ u : T, (if qf U (u : V) = 0 then 3 else 1 : ℕ) = 1 + 2 * (if qf U (u : V) = 0 then 1 else 0) := by
      intro u; split_ifs <;> rfl
    rw [Finset.sum_congr rfl (fun u _ => (hfib u).trans (hsum u)), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Finset.sum_boole,
      Nat.card_eq_fintype_card (α := T), Nat.card_eq_fintype_card (α := {u : T // qf U (u : V) = 0}),
      Fintype.card_subtype]
    try simp only [Nat.cast_id]
    have hc : Fintype.card {u : T // qf U (u : V) = 0} = ((univ : Finset T).filter fun u : T => qf U (u : V) = 0).card := by
      convert Fintype.card_subtype (fun u : T => qf U (u : V) = 0)
    rw [hc]
    ring

/-- **One hyperbolic plane splits off**, with the hypotheses passed down. -/
theorem split_step (S : Submodule (ZMod 2) V) (m : ℕ) (hS : CountHyp U S (m + 1)) (hN : Nondeg U S) :
    ∃ e ∈ S, ∃ f ∈ S, qf U e = 0 ∧ qf U f = 0 ∧ bf U e f = 1 ∧
      CountHyp U (perp U S e f) m ∧ Nondeg U (perp U S e f) := by
  classical
  -- a nonzero singular vector
  have hZ2 : 2 ≤ Nat.card {v : S // qf U v = 0} := by
    have := hS.2
    have h4 : 4 ≤ 4 ^ (m + 1) := Nat.le_self_pow (by omega) 4
    have h2 : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
    omega
  obtain ⟨⟨⟨e, heS⟩, hqe⟩, hne⟩ : ∃ x : {v : S // qf U v = 0}, x ≠ ⟨0, by simp [qf_zero]⟩ := by
    by_contra h
    push_neg at h
    have : Nat.card {v : S // qf U v = 0} ≤ 1 := by
      haveI : Subsingleton {v : S // qf U v = 0} := ⟨fun a b => (h a).trans (h b).symm⟩
      exact Finite.card_le_one_iff_subsingleton.2 inferInstance
    omega
  have he0 : e ≠ 0 := fun h => hne (by subst h; rfl)
  obtain ⟨f0, hf0S, hf0⟩ : ∃ f0 ∈ S, bf U e f0 ≠ 0 := by
    by_contra h
    push_neg at h
    exact he0 (hN e heS h)
  have hef0 : bf U e f0 = 1 := by
    generalize bf U e f0 = c at hf0 ⊢
    fin_cases c
    · exact absurd rfl hf0
    · rfl
  set f := f0 + qf U f0 • e with hfdef
  have hfS : f ∈ S := S.add_mem hf0S (S.smul_mem _ heS)
  have hef : bf U e f = 1 := by
    rw [hfdef, bf_add_right, bf_smul_right, bf_self, hef0]; ring
  have hqf : qf U f = 0 := by
    rw [hfdef, qf_add2, qf_smul2, hqe, bf_smul_right, bf_symm U f0 e, hef0]
    have := zmod2_add_self (qf U f0)
    linear_combination this
  refine ⟨e, heS, f, hfS, hqe, hqf, hef, ?_, ?_⟩
  · obtain ⟨hc1, hc2⟩ := count_split (U := U) S heS hfS hqe hqf hef
    obtain ⟨hS1, hS2⟩ := hS
    have hT : Nat.card (perp U S e f) = 4 ^ m := by
      rw [hS1, pow_succ] at hc1
      omega
    refine ⟨hT, ?_⟩
    rw [hc2, hT, pow_succ, pow_succ] at hS2
    omega
  · intro x hx hxy
    apply hN x (perp_le U S e f hx)
    intro y hy
    let p := splitS (U := U) S heS hfS hef ⟨y, hy⟩
    have hyv : y = p.1 • e + p.2.1 • f + (p.2.2 : V) := by
      have := congrArg Subtype.val ((splitS (U := U) S heS hfS hef).left_inv ⟨y, hy⟩)
      exact this.symm
    rw [hyv, bf_add_right, bf_add_right, bf_smul_right, bf_smul_right, hxy _ p.2.2.2, hx.2.1, hx.2.2]
    ring

/-- **A symplectic frame of singular vectors**, by induction on `m`. -/
theorem exists_frame (m : ℕ) : ∀ S : Submodule (ZMod 2) V, CountHyp U S m → Nondeg U S →
    ∃ e f : Fin m → V, (∀ i, e i ∈ S) ∧ (∀ i, f i ∈ S) ∧ (∀ i, qf U (e i) = 0) ∧
      (∀ i j, bf U (e i) (e j) = 0) ∧ (∀ i j, bf U (e i) (f j) = if i = j then 1 else 0) := by
  induction m with
  | zero =>
    intro S _ _
    exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | succ m ih =>
    intro S hS hN
    obtain ⟨e, heS, f, hfS, hqe, hqf, hef, hC, hN'⟩ := split_step S m hS hN
    obtain ⟨e', f', he', hf', hqe', hee', hef'⟩ := ih _ hC hN'
    refine ⟨Fin.cons e e', Fin.cons f f', ?_, ?_, ?_, ?_, ?_⟩
    · intro i; refine Fin.cases heS (fun j => perp_le U S e f (he' j)) i
    · intro i; refine Fin.cases hfS (fun j => perp_le U S e f (hf' j)) i
    · intro i; refine Fin.cases hqe (fun j => hqe' j) i
    · intro i j
      refine Fin.cases (Fin.cases (bf_self U e) (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
      · simp only [Fin.cons_zero, Fin.cons_succ]; rw [bf_symm]; exact (he' j).2.1
      · simp only [Fin.cons_zero, Fin.cons_succ]; exact (he' i).2.1
      · simp only [Fin.cons_succ]; exact hee' i j
    · intro i j
      refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
      · simp [hef]
      · simp only [Fin.cons_zero, Fin.cons_succ]; rw [bf_symm, (hf' j).2.1, if_neg (Fin.succ_ne_zero j).symm]
      · simp only [Fin.cons_zero, Fin.cons_succ]; rw [(he' i).2.2, if_neg (Fin.succ_ne_zero i)]
      · simp only [Fin.cons_succ]; rw [hef' i j]; simp [Fin.succ_inj]

end RH.WittSixteen.Lagr

namespace RH.WittSixteen

open RH.PlaneJoins RH.ShtukaFamily Matrix Finset Lagr

/-- **A half-rank totally singular subspace of `L/2L`**, in the form `RH.PlaneJoins.card_nbSet_lagrangian` takes: for a
positive definite even Gram matrix of determinant 1 and rank `2(k + 1)`, there are `E'` (rows `e₁, …, e_{k+1}`, spanning a
totally singular subspace) and `F₀` with `E' Ḡ F₀ = 1`. -/
theorem exists_lagrangian_two {n : ℕ} (E : EvenGram n) (hdet : E.G.det = 1)
    (hpos : (E.G.map (Int.cast : ℤ → ℝ)).PosDef) (k : ℕ) (hn : n = (k + 1) + (k + 1)) :
    ∃ (E' : Matrix (Fin (k + 1)) (Fin n) (ZMod 2)) (F₀ : Matrix (Fin n) (Fin (k + 1)) (ZMod 2)),
      (∀ a, qf (E.U.map (Int.cast : ℤ → ZMod 2)) (E'ᵀ *ᵥ a) = 0) ∧
      E' * E.G.map (Int.cast : ℤ → ZMod 2) * F₀ = 1 := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn' : n = 2 * (k + 1) := by omega
  -- the count on all of `𝔽₂ⁿ`
  have hcount := RankN.card_qf_zero_two E hdet hpos k hn'
  set U := E.U.map (Int.cast : ℤ → ZMod 2)
  have hG : U + Uᵀ = E.G.map (Int.cast : ℤ → ZMod 2) := Ubar_add 2 E
  have hS : CountHyp U (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) (k + 1) := by
    have hcard : Nat.card (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) = 4 ^ (k + 1) := by
      rw [Nat.card_congr (Submodule.topEquiv : (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ≃ₗ[ZMod 2] _).toEquiv,
        Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, hn', pow_mul]
      norm_num
    refine ⟨hcard, ?_⟩
    have hz : Nat.card {v : (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) // qf U v = 0} =
        ((univ : Finset (Fin n → ZMod 2)).filter fun x => qf U x = 0).card := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr (((Submodule.topEquiv : (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) ≃ₗ[ZMod 2] _).toEquiv).subtypeEquiv
        fun _ => Iff.rfl)
    rw [hz]
    have h1 : (((univ : Finset (Fin n → ZMod 2)).filter fun x => qf U x = 0).card : ℤ) =
        ((2 : ℤ) ^ (k + 1) - 1) * ((2 : ℤ) ^ k + 1) + 1 := by linarith
    have h2 : ((2 * ((univ : Finset (Fin n → ZMod 2)).filter fun x => qf U x = 0).card : ℕ) : ℤ) =
        ((4 ^ (k + 1) + 2 ^ (k + 1) : ℕ) : ℤ) := by
      have h4 : (4 : ℤ) ^ (k + 1) = 2 ^ (k + 1) * 2 ^ (k + 1) := by rw [← mul_pow]; norm_num
      push_cast
      rw [h1, h4]
      ring
    exact_mod_cast h2
  have hN : Nondeg U ⊤ := by
    intro x _ hx
    have hu : IsUnit (E.G.map (Int.cast : ℤ → ZMod 2)).det := by rw [det_Gbar 2 E hdet]; exact isUnit_one
    have hinj := (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hu))
    apply hinj
    rw [mulVec_zero]
    funext i
    have := hx (Pi.single i 1) trivial
    rw [Lagr.bf_symm] at this
    simp only [Lagr.bf, hG, single_dotProduct, one_mul] at this
    simpa [mulVec_zero] using this
  obtain ⟨e, f, -, -, hqe, hee, hef⟩ := exists_frame (U := U) (k + 1) ⊤ hS hN
  refine ⟨Matrix.of e, Matrix.of fun j i => f i j, fun a => ?_, ?_⟩
  · -- `q(Σ aᵢ eᵢ) = 0`
    have hsum : (Matrix.of e)ᵀ *ᵥ a = ∑ i, a i • e i := by
      funext j
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hsum]
    have key : ∀ s : Finset (Fin (k + 1)), qf U (∑ i ∈ s, a i • e i) = 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [qf_zero]
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, qf_add2, qf_smul2, hqe, mul_zero, zero_add, ih, zero_add, Lagr.bf_smul_left]
        have : Lagr.bf U (e i) (∑ j ∈ s, a j • e j) = 0 := by
          rw [Lagr.bf, Matrix.mulVec_sum, dotProduct_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [mulVec_smul, dotProduct_smul]
          have := hee i j
          rw [Lagr.bf] at this
          rw [this, smul_zero]
        rw [this, mul_zero]
    exact key univ
  · ext i j
    have := hef i j
    rw [Lagr.bf, hG] at this
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← this]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring

/-- **Kneser's count at `p = 2` through the Lagrangian**: `card_nbSet_lagrangian` with its hypothesis supplied. -/
theorem card_nbSet_two_lagrangian {n : ℕ} (E : EvenGram n) (hdet : E.G.det = 1)
    (hpos : (E.G.map (Int.cast : ℤ → ℝ)).PosDef) (k : ℕ) (hn : n = (k + 1) + (k + 1)) :
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    Nat.card (NbSet E 2) = photonCount (2 * (k + 1)) 2 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨E', F₀, hE, hEF⟩ := exists_lagrangian_two E hdet hpos k hn
  exact card_nbSet_lagrangian E 2 hdet k hn hE hEF

end RH.WittSixteen

#print axioms RH.WittSixteen.Lagr.bf_self
#print axioms RH.WittSixteen.Lagr.qf_split
#print axioms RH.WittSixteen.Lagr.count_split
#print axioms RH.WittSixteen.Lagr.split_step
#print axioms RH.WittSixteen.Lagr.exists_frame
#print axioms RH.WittSixteen.exists_lagrangian_two
#print axioms RH.WittSixteen.card_nbSet_two_lagrangian
