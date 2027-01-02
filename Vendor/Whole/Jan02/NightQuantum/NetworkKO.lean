import Vendor.Whole.Dec31.ThesisCh5.DiracTriple
import Vendor.Whole.Jan02.NightQuantum.Kramers

/-!
# The network's Dirac operator has KO-dimension 0 and can have no other, because light is one wave

**The idea, from Tom's chapter 5, §5.5.10.** The curves and the oriented edges between them carry a Dirac operator `𝒟 = [[0, d*], [d, 0]]` with a grading `γ`, `+1` on the curves and `−1` on the edges, and a real structure `J_B`: complex conjugation, with the edges turned round. An antiparticle is
the same wave backward in time, and `J_B` is that mirror. The signs in `J² = ε`, `J𝒟 = ε′𝒟J`, `Jγ = ε″γJ` are what Connes calls the KO-dimension: `(+, +, +)` is 0, `(−, +, −)` is 2, `(−, +, +)` is 4, `(+, +, −)` is 6.

**What the tree had**, used by name: `RH.ThesisCh5.Triple` and `RH.ThesisCh5.DiracTriple`, with `dE`, `dstarE`, `connected`, `card_edge` (`DiracKernel.lean`), `conductance_swap`, `balanceQ` (`GraphTriple.lean`), `support_symm` (`DiracTriple.lean`). Its `real_structure_sq` and `real_structure_dirac` show that `J_B` has the signs of 0, over `ℚ` and on all pairs of curves.

**Here**, over `ℂ`, on the chapter's own space of 15 curves and 38 edges.
* **`only_zero`** (any finite network): if the curves and the edges are not equal in number and a function with `d f = 0` is the same everywhere, then every antilinear `J` with signs has `ε = 1` and `ε″ = 1`. If `ε″ = −1`, `J` exchanges curves and edges. If `ε″ = 1`, `J` sends light, the one wave with `d f = 0`, to a multiple of
  itself, and then `J²` cannot be `−1` (`Kramers.one_state_has_none`).
* **`only_ko_zero`**: so at 167. **`ko_zero_167`**: and `J_B` is there with the signs `(+, +, +)`. `ε′` is not fixed: `J_B` has `+1` and `γJ_B` has `−1`, the two conventions for 0.
* `no_sign_without_grading`: on these 53 dimensions no antilinear mirror at all has the square `−1`, whatever it does with `𝒟` and `γ`. This is only the count: 53 is odd.
* **`dirac_flow_reversed`**: `J_B e^(−is𝒟) J_B⁻¹ = e^(is𝒟)`, the whole flow at once; chapter 12 had it on one mode (`RH.ThesisCh12.FieldEq.conj_reverses_time`).

**What it teaches.** The network is a real space and not a quaternionic one, because light is one wave: a mirror in time with the sign `−1` needs a second state for every state it keeps, and there is no second light.

**Two mirrors.** `J_B` keeps `𝒟` and turns its flow round: it is time reversal. The mirror on the zeros of `ζ` (`RH.MeetIntegers.Quaternion.quat`, with the square `−1`) keeps the flow and turns its generator round: it is of the kind of charge conjugation.

**The chapters.** Chapter 5 says that `J_B` has KO-dimension 0; this makes it the only possibility. Chapter 11, item 76 of its list: "KO-dimension 6 signs `(+, +, −)`, `W = J`". Corrected: with the grading of chapter 5 the network cannot have KO-dimension 6.

**What it is not.** It is about this space. Chapter 5's product with the finite space `F` of Chamseddine, Connes and Marcolli has KO-dimension 6, and there the 6 comes from `F`; nothing here touches it. The order conditions are not used.

**Triviality check.** At 167 alone `ε = 1` follows from `53` being odd. `only_zero` does not use that count, and it is the form that goes to other levels.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.NetworkKO

open Matrix
open scoped ComplexConjugate

/-! ## Any finite network -/

section General

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The Dirac operator on the places and the arrows. -/
def dirac (ds : Matrix V E ℂ) (d : Matrix E V ℂ) : Matrix (V ⊕ E) (V ⊕ E) ℂ := fromBlocks 0 ds d 0

/-- The grading: `+1` on the places, `−1` on the arrows. -/
def grade : Matrix (V ⊕ E) (V ⊕ E) ℂ := fromBlocks 1 0 0 (-1)

/-- The three signs of an antilinear mirror `J`: `J² = ε`, `J D = ε′ D J`, `J g = ε″ g J`. -/
structure Signs (J : (V ⊕ E → ℂ) →ₛₗ[starRingEnd ℂ] (V ⊕ E → ℂ)) (D g : Matrix (V ⊕ E) (V ⊕ E) ℂ) (ε ε' ε'' : ℝ) : Prop where
  sq : ∀ v, J (J v) = (ε : ℂ) • v
  op : ∀ v, J (D *ᵥ v) = (ε' : ℂ) • (D *ᵥ J v)
  gr : ∀ v, J (g *ᵥ v) = (ε'' : ℂ) • (g *ᵥ J v)

theorem grade_inl (v : V ⊕ E → ℂ) (i : V) : (grade *ᵥ v) (Sum.inl i) = v (Sum.inl i) := by
  simp [grade, fromBlocks_mulVec]

theorem grade_inr (v : V ⊕ E → ℂ) (e : E) : (grade *ᵥ v) (Sum.inr e) = -v (Sum.inr e) := by
  simp [grade, fromBlocks_mulVec, neg_mulVec]

variable {J : (V ⊕ E → ℂ) →ₛₗ[starRingEnd ℂ] (V ⊕ E → ℂ)} {D : Matrix (V ⊕ E) (V ⊕ E) ℂ} {ε ε' ε'' : ℝ}

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
/-- A mirror with a square that is not zero loses nothing. -/
theorem mirror_injective (hε : ε ≠ 0) (h : ∀ v, J (J v) = (ε : ℂ) • v) : Function.Injective J := fun a b hab => by
  have := (h a).symm.trans ((congrArg J hab).trans (h b))
  exact smul_right_injective _ (Complex.ofReal_ne_zero.2 hε) this

/-- **A mirror that turns the grading round exchanges the places and the arrows**, so there are as many of the one as of the other. -/
theorem exchange_counts (hε : ε ≠ 0) (h : ∀ v, J (J v) = (ε : ℂ) • v) (hg : ∀ v, J (grade *ᵥ v) = -(grade *ᵥ J v)) : Fintype.card V = Fintype.card E := by
  have inj := mirror_injective hε h
  have up : ∀ v : V ⊕ E → ℂ, (∀ e, v (Sum.inr e) = 0) → ∀ i, J v (Sum.inl i) = 0 := fun v hv i => by
    have e : grade *ᵥ v = v := funext fun k => by
      rcases k with k | k
      · exact grade_inl v k
      · rw [grade_inr, hv, neg_zero]
    have h1 := congrFun (hg v) (Sum.inl i)
    rw [e, Pi.neg_apply, grade_inl] at h1
    linear_combination h1 / 2
  have down : ∀ v : V ⊕ E → ℂ, (∀ i, v (Sum.inl i) = 0) → ∀ e, J v (Sum.inr e) = 0 := fun v hv e => by
    have e1 : grade *ᵥ v = -v := funext fun k => by
      rcases k with k | k
      · rw [grade_inl, Pi.neg_apply, hv, neg_zero]
      · rw [grade_inr, Pi.neg_apply]
    have h1 := congrFun (hg v) (Sum.inr e)
    rw [e1, map_neg, Pi.neg_apply, Pi.neg_apply, grade_inr] at h1
    linear_combination -h1 / 2
  let L1 : (V → ℂ) →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun f e => J (Sum.elim (fun i => conj (f i)) 0) (Sum.inr e)
      map_add' := fun f g => by
        funext e
        have : (Sum.elim (fun i => conj ((f + g) i)) 0 : V ⊕ E → ℂ) = Sum.elim (fun i => conj (f i)) 0 + Sum.elim (fun i => conj (g i)) 0 := funext fun k => by rcases k with k | k <;> simp
        rw [this, map_add]; rfl
      map_smul' := fun r f => by
        funext e
        have : (Sum.elim (fun i => conj ((r • f) i)) 0 : V ⊕ E → ℂ) = conj r • Sum.elim (fun i => conj (f i)) 0 := funext fun k => by rcases k with k | k <;> simp
        rw [this, map_smulₛₗ, Complex.conj_conj]; rfl }
  let L2 : (E → ℂ) →ₗ[ℂ] (V → ℂ) :=
    { toFun := fun f i => J (Sum.elim (0 : V → ℂ) fun e => conj (f e)) (Sum.inl i)
      map_add' := fun f g => by
        funext i
        have : (Sum.elim (0 : V → ℂ) (fun e => conj ((f + g) e)) : V ⊕ E → ℂ) = Sum.elim (0 : V → ℂ) (fun e => conj (f e)) + Sum.elim (0 : V → ℂ) (fun e => conj (g e)) := funext fun k => by rcases k with k | k <;> simp
        rw [this, map_add]; rfl
      map_smul' := fun r f => by
        funext i
        have : (Sum.elim (0 : V → ℂ) (fun e => conj ((r • f) e)) : V ⊕ E → ℂ) = conj r • Sum.elim (0 : V → ℂ) (fun e => conj (f e)) := funext fun k => by rcases k with k | k <;> simp
        rw [this, map_smulₛₗ, Complex.conj_conj]; rfl }
  have i1 : Function.Injective L1 := (injective_iff_map_eq_zero L1).2 fun f hf => by
    have z : J (Sum.elim (fun i => conj (f i)) 0) = J 0 := by
      rw [map_zero]
      funext k
      rcases k with k | k
      · exact up _ (fun _ => rfl) k
      · exact congrFun hf k
    funext i
    have := congrFun (inj z) (Sum.inl i)
    simpa using this
  have i2 : Function.Injective L2 := (injective_iff_map_eq_zero L2).2 fun f hf => by
    have z : J (Sum.elim (0 : V → ℂ) fun e => conj (f e)) = J 0 := by
      rw [map_zero]
      funext k
      rcases k with k | k
      · exact congrFun hf k
      · exact down _ (fun _ => rfl) k
    funext e
    have := congrFun (inj z) (Sum.inr e)
    simpa using this
  have c1 := LinearMap.finrank_le_finrank_of_injective i1
  have c2 := LinearMap.finrank_le_finrank_of_injective i2
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at c1 c2
  exact le_antisymm c1 c2

/-- Light: `1` on every place and `0` on every arrow. -/
def light : V ⊕ E → ℂ := Sum.elim 1 0

/-- **A mirror that keeps the grading sends light to a multiple of itself**, when light is the only wave with `d f = 0`. -/
theorem light_kept [Nonempty V] {ds : Matrix V E ℂ} {d : Matrix E V ℂ} (const : d *ᵥ 1 = 0) (alone : ∀ f : V → ℂ, d *ᵥ f = 0 → ∀ i j, f i = f j) (hε' : ε' ≠ 0)
    (hD : ∀ v, J (dirac ds d *ᵥ v) = (ε' : ℂ) • (dirac ds d *ᵥ J v)) (hg : ∀ v, J (grade *ᵥ v) = grade *ᵥ J v) : ∃ c : ℂ, J light = c • (light : V ⊕ E → ℂ) := by
  have g1 : grade *ᵥ (light : V ⊕ E → ℂ) = light := funext fun k => by
    rcases k with k | k
    · exact grade_inl _ k
    · rw [grade_inr]; simp [light]
  have d1 : dirac ds d *ᵥ (light : V ⊕ E → ℂ) = 0 := by
    rw [dirac, light, fromBlocks_mulVec]
    funext k
    rcases k with k | k
    · simp
    · simpa using congrFun const k
  have r : ∀ e, J light (Sum.inr e) = 0 := fun e => by
    have h1 := congrFun (hg light) (Sum.inr e)
    rw [g1, grade_inr] at h1
    linear_combination h1 / 2
  have h2 : dirac ds d *ᵥ J light = 0 := by
    have h1 := hD light
    rw [d1, map_zero] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left (Complex.ofReal_ne_zero.2 hε')
  have h3 : d *ᵥ (fun i => J light (Sum.inl i)) = 0 := funext fun e => by
    have h1 := congrFun h2 (Sum.inr e)
    rw [dirac, fromBlocks_mulVec] at h1
    simpa [Function.comp_def] using h1
  obtain ⟨i₀⟩ := ‹Nonempty V›
  refine ⟨J light (Sum.inl i₀), funext fun k => ?_⟩
  rcases k with k | k
  · simpa [light] using alone _ h3 k i₀
  · simpa [light] using r k

/-- **On a network where light is alone, and where places and arrows are not equal in number, every mirror has `ε = 1` and `ε″ = 1`**: KO-dimension 0 and no other. -/
theorem only_zero [Nonempty V] {ds : Matrix V E ℂ} {d : Matrix E V ℂ} (count : Fintype.card V ≠ Fintype.card E) (const : d *ᵥ 1 = 0) (alone : ∀ f : V → ℂ, d *ᵥ f = 0 → ∀ i j, f i = f j)
    (h1 : ε = 1 ∨ ε = -1) (h2 : ε' = 1 ∨ ε' = -1) (h3 : ε'' = 1 ∨ ε'' = -1) (h : Signs J (dirac ds d) grade ε ε' ε'') : ε = 1 ∧ ε'' = 1 := by
  have e0 : ε ≠ 0 := by rcases h1 with h | h <;> rw [h] <;> norm_num
  have e1 : ε' ≠ 0 := by rcases h2 with h | h <;> rw [h] <;> norm_num
  have e3 : ε'' = 1 := h3.resolve_right fun hn => count (exchange_counts e0 h.sq fun v => by rw [h.gr, hn]; simp)
  refine ⟨h1.resolve_right fun hn => ?_, e3⟩
  obtain ⟨c, hc⟩ := light_kept const alone e1 h.op fun v => by rw [h.gr, e3, Complex.ofReal_one, one_smul]
  have l0 : (light : V ⊕ E → ℂ) ≠ 0 := fun hl => by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    have := congrFun hl (Sum.inl i₀)
    simp [light] at this
  exact (Kramers.one_state_has_none J l0 hc).2 (by rw [h.sq, hn]; simp)

/-! ## The mirror made of a real matrix and conjugation -/

/-- Complex conjugation and then the matrix `R`. -/
def after (R : Matrix (V ⊕ E) (V ⊕ E) ℂ) : (V ⊕ E → ℂ) →ₛₗ[starRingEnd ℂ] (V ⊕ E → ℂ) where
  toFun v := R *ᵥ fun k => conj (v k)
  map_add' v w := by rw [← mulVec_add]; congr 1; funext k; simp
  map_smul' r v := by rw [← mulVec_smul]; congr 1; funext k; simp

omit [DecidableEq V] [DecidableEq E] in
theorem conj_mulVec (M : Matrix (V ⊕ E) (V ⊕ E) ℂ) (v : V ⊕ E → ℂ) : (fun k => conj ((M *ᵥ v) k)) = M.map conj *ᵥ fun k => conj (v k) := by
  funext k
  simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]

theorem after_mulVec (R M : Matrix (V ⊕ E) (V ⊕ E) ℂ) (v : V ⊕ E → ℂ) : after R (M *ᵥ v) = (R * M.map conj) *ᵥ fun k => conj (v k) := by
  show R *ᵥ (fun k => conj ((M *ᵥ v) k)) = _
  rw [conj_mulVec, mulVec_mulVec]

/-- **Time reversal of a whole flow**: if `D` and `R` are real matrices that commute, the mirror `v ↦ R v̄` takes the flow `e^(−isD)` to `e^(isD)`. -/
theorem flow_reversed {R M : Matrix (V ⊕ E) (V ⊕ E) ℂ} (hM : M.map conj = M) (hRM : R * M = M * R) (s : ℝ) (v : V ⊕ E → ℂ) :
    after R (NormedSpace.exp (-(Complex.I * s) • M) *ᵥ v) = NormedSpace.exp ((Complex.I * s) • M) *ᵥ after R v := by
  have e1 : (NormedSpace.exp (-(Complex.I * s) • M)).map conj = NormedSpace.exp ((Complex.I * s) • M) := by
    have t : ∀ X : Matrix (V ⊕ E) (V ⊕ E) ℂ, X.map conj = Xᴴᵀ := fun X => by ext i j; rfl
    rw [t, ← Matrix.exp_conjTranspose, ← Matrix.exp_transpose, ← t]
    congr 1
    ext i j
    have := congrFun (congrFun hM i) j
    simp only [Matrix.map_apply] at this
    simp [this]
  have e2 : R * NormedSpace.exp ((Complex.I * s) • M) = NormedSpace.exp ((Complex.I * s) • M) * R := by
    have c : Commute R ((Complex.I * s) • M) := by
      show R * _ = _ * R
      rw [mul_smul_comm, smul_mul_assoc, hRM]
    open scoped Matrix.Norms.Operator in exact c.exp_right.eq
  rw [after_mulVec, e1, e2, ← mulVec_mulVec]
  rfl

end General

/-! ## At 167 -/

section Level167

open RH.ThesisCh5.Triple RH.ThesisCh5.DiracTriple
open RH.Thesis.Framework.Brandt (B167)

/-- The differential of the network at 167, over `ℂ`. -/
def d167 : Matrix Edge (Fin 15) ℂ := dE.map ((↑) : ℚ → ℂ)

/-- Its adjoint for the weights of the chapter, over `ℂ`. -/
def ds167 : Matrix (Fin 15) Edge ℂ := dstarE.map ((↑) : ℚ → ℂ)

theorem d167_apply (e : Edge) (i : Fin 15) : d167 e i = (if e.1.2 = i then 1 else 0) - (if e.1.1 = i then 1 else 0) := by
  simp only [d167, dE, incid, Matrix.map_apply]
  by_cases a : e.1.1 = i <;> by_cases b : e.1.2 = i <;> simp [a, b]

theorem d167_mulVec (f : Fin 15 → ℂ) (e : Edge) : (d167 *ᵥ f) e = f e.1.2 - f e.1.1 := by
  simp only [mulVec, dotProduct, d167_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem const167 : d167 *ᵥ 1 = 0 := funext fun e => by rw [d167_mulVec]; simp

/-- **Light is alone at 167**, over `ℂ`: from `connected`, which is over `ℚ`, at the function that asks whether `f` has its value of the class 0. -/
theorem alone167 (f : Fin 15 → ℂ) (hf : d167 *ᵥ f = 0) : ∀ i j, f i = f j := by
  classical
  have h0 : ∀ i, f i = f 0 := fun i => by
    have h := connected (fun k => if f k = f 0 then 1 else 0) (fun e => by
      have := congrFun hf e
      rw [d167_mulVec, Pi.zero_apply, sub_eq_zero] at this
      rw [this]) i
    by_contra hn
    simp [hn] at h
  exact fun i j => (h0 i).trans (h0 j).symm

/-- **The network's Dirac operator at 167 can have KO-dimension 0 and no other**: every antilinear mirror with signs on the 53-dimensional space of chapter 5 has `J² = 1` and keeps the grading. So 2, 4 and 6 are excluded. -/
theorem only_ko_zero {J : (Fin 15 ⊕ Edge → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 15 ⊕ Edge → ℂ)} {ε ε' ε'' : ℝ} (h1 : ε = 1 ∨ ε = -1) (h2 : ε' = 1 ∨ ε' = -1) (h3 : ε'' = 1 ∨ ε'' = -1)
    (h : Signs J (dirac ds167 d167) grade ε ε' ε'') : ε = 1 ∧ ε'' = 1 :=
  only_zero (by rw [card_edge, Fintype.card_fin]; norm_num) const167 alone167 h1 h2 h3 h

/-- **On these 53 dimensions no antilinear mirror has the square `−1`**, with or without a grading: 53 is odd. -/
theorem no_sign_without_grading (J : (Fin 15 ⊕ Edge → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 15 ⊕ Edge → ℂ)) : ¬∀ v, J (J v) = -v := fun h => by
  have e := Kramers.kramers J h
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, card_edge, Fintype.card_fin] at e
  exact absurd e (by decide)

/-- An edge, turned round. -/
def rev (e : Edge) : Edge := ⟨e.1.swap, e.2.1.symm, support_symm _ _ e.2.2⟩

theorem rev_rev (e : Edge) : rev (rev e) = e := rfl

/-- The turning round of the edges, as a matrix. -/
def turn : Matrix Edge Edge ℂ := fun e e' => if e' = rev e then 1 else 0

/-- The matrix of the real structure: the curves stay, the edges are turned round with a sign. -/
def realM : Matrix (Fin 15 ⊕ Edge) (Fin 15 ⊕ Edge) ℂ := fromBlocks 1 0 0 (-turn)

theorem turn_mul {n : Type*} (M : Matrix Edge n ℂ) (e : Edge) (i : n) : (turn * M) e i = M (rev e) i := by
  simp [Matrix.mul_apply, turn]

theorem mul_turn {n : Type*} (M : Matrix n Edge ℂ) (i : n) (e : Edge) : (M * turn) i e = M i (rev e) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (rev e)]
  · simp [turn, rev_rev]
  · intro b _ hb
    have : e ≠ rev b := fun h => hb (by rw [h, rev_rev])
    simp [turn, this]
  · simp

theorem turn_d : turn * d167 = -d167 := by
  ext e i
  rw [turn_mul, neg_apply]
  rw [d167_apply, d167_apply]
  simp only [rev, Prod.fst_swap, Prod.snd_swap]
  by_cases a : e.1.1 = i <;> by_cases b : e.1.2 = i <;> simp [a, b]

theorem ds167_apply (i : Fin 15) (e : Edge) : dstarE i e = (massQ i)⁻¹ * dE e i * (conductance massQ RH.Exchange167.B2Q e.1 / 2) := by
  rw [dstarE, Matrix.mul_diagonal, Matrix.diagonal_mul, transpose_apply]

theorem ds_turn : ds167 * turn = -ds167 := by
  ext i e
  rw [mul_turn, neg_apply]
  simp only [ds167, Matrix.map_apply, ds167_apply]
  have h1 : conductance massQ RH.Exchange167.B2Q (rev e).1 = conductance massQ RH.Exchange167.B2Q e.1 := conductance_swap _ _ balanceQ e.1
  have h2 : dE (rev e) i = -dE e i := by
    simp only [dE, incid, rev, Prod.fst_swap, Prod.snd_swap]
    by_cases a : e.1.1 = i <;> by_cases b : e.1.2 = i <;> simp [a, b]
  rw [h1, h2]
  push_cast
  ring

theorem realM_dirac : realM * dirac ds167 d167 = dirac ds167 d167 * realM := by
  simp [realM, dirac, fromBlocks_multiply, turn_d, ds_turn]

theorem realM_grade : realM * grade = grade * realM := by
  simp [realM, grade, fromBlocks_multiply]

theorem turn_sq : turn * turn = 1 := by
  ext e e'
  rw [turn_mul, turn, rev_rev, Matrix.one_apply]
  simp only [eq_comm]

theorem realM_sq : realM * realM = 1 := by
  simp [realM, fromBlocks_multiply, turn_sq, fromBlocks_one]

theorem realM_real : realM.map conj = realM := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [realM, turn, Matrix.one_apply, apply_ite]

theorem dirac_real : (dirac ds167 d167).map conj = dirac ds167 d167 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [dirac, ds167, d167]

theorem grade_real : (grade : Matrix (Fin 15 ⊕ Edge) (Fin 15 ⊕ Edge) ℂ).map conj = grade := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [grade, Matrix.one_apply, apply_ite]

/-- **Tom's real structure `J_B`**: complex conjugation, with the edges turned round and a sign on them. -/
def jB : (Fin 15 ⊕ Edge → ℂ) →ₛₗ[starRingEnd ℂ] (Fin 15 ⊕ Edge → ℂ) := after realM

/-- **`J_B` has the signs `(+, +, +)`** on the chapter's space: KO-dimension 0 occurs. With `only_ko_zero`, it is the one that can. -/
theorem ko_zero_167 : Signs jB (dirac ds167 d167) grade 1 1 1 where
  sq v := by
    show after realM (realM *ᵥ fun k => conj (v k)) = _
    rw [after_mulVec, realM_real, realM_sq, one_mulVec]
    simp
  op v := by
    rw [jB, after_mulVec, dirac_real, realM_dirac, ← mulVec_mulVec, Complex.ofReal_one, one_smul]
    rfl
  gr v := by
    rw [jB, after_mulVec, grade_real, realM_grade, ← mulVec_mulVec, Complex.ofReal_one, one_smul]
    rfl

/-- **`J_B` turns the whole Dirac flow round**: `J_B e^(−is𝒟) = e^(is𝒟) J_B`, at every time `s`. -/
theorem dirac_flow_reversed (s : ℝ) (v : Fin 15 ⊕ Edge → ℂ) :
    jB (NormedSpace.exp (-(Complex.I * s) • dirac ds167 d167) *ᵥ v) = NormedSpace.exp ((Complex.I * s) • dirac ds167 d167) *ᵥ jB v :=
  flow_reversed dirac_real realM_dirac s v

end Level167

end RH.NightQuantum.NetworkKO

#print axioms RH.NightQuantum.NetworkKO.exchange_counts
#print axioms RH.NightQuantum.NetworkKO.light_kept
#print axioms RH.NightQuantum.NetworkKO.only_zero
#print axioms RH.NightQuantum.NetworkKO.flow_reversed
#print axioms RH.NightQuantum.NetworkKO.only_ko_zero
#print axioms RH.NightQuantum.NetworkKO.no_sign_without_grading
#print axioms RH.NightQuantum.NetworkKO.ko_zero_167
#print axioms RH.NightQuantum.NetworkKO.dirac_flow_reversed
