import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The edge modes of a network and the flip of an edge

A network: a finite set `V` of nodes, a finite set `Pt` of oriented edges with source `s` and target `t`, and the flip `ι`
(the edge taken the other way: `s ∘ ι = t`, `ι² = 1`). On the functions on edges:

* the **old** modes are those pulled back from the nodes, `e ↦ h₁(s e) + h₂(t e)` (the range of the transposed incidence matrix);
* the **new** modes are those with zero sum out of and into every node (the kernel of the incidence matrix); they are the
  orthogonal complement of the old ones;
* the flip acts on both.

**`flip_split`**: if the network is connected (a function constant along every edge is constant) and not bipartite (a function
changing sign along every edge is zero), and `H` is a set of representatives of the edges not fixed by the flip, then
* `dim old = 2|V| − 1` (the modes `h∘s + h∘t`, of dimension `|V|`, fixed by the flip, and `h∘s − h∘t`, of dimension `|V| − 1`,
  reversed by it);
* `dim new = |Pt| − 2|V| + 1`;
* on the new modes the flip has eigenvalue `+1` with multiplicity `|Pt| − |H| − |V|` and `−1` with multiplicity `|H| − |V| + 1`.

With `f = |Pt| − 2|H|` the self-flipped edges and `E = |H| + f` the unoriented ones: `+1` on `E − V` new modes, `−1` on
`(E − f) − (V − 1)`, and the trace of the flip on the new modes is `f − 1`.

**Proof.** Linear algebra over `ℝ`: rank–nullity for the incidence matrix and its transpose, `old ∩ new = 0` from
`g ⬝ g = x ⬝ (M g)`, the flip preserving both, and the `±1` parts of each counted separately. Written here; Mathlib has the
pieces (`Matrix.rank_transpose`, `dotProduct_self_eq_zero`, `Submodule.finrank_sup_add_finrank_inf_eq`).
-/

set_option autoImplicit false

noncomputable section

open Matrix

namespace RH.EdgeModes

/-- Oriented edges with source, target and flip. -/
structure EdgeData (Pt V : Type) where
  s : Pt → V
  t : Pt → V
  ι : Pt → Pt
  invol : ∀ e, ι (ι e) = e
  flip_s : ∀ e, s (ι e) = t e

namespace EdgeData

variable {Pt V : Type} [Fintype Pt] [DecidableEq Pt] [Fintype V] [DecidableEq V] (D : EdgeData Pt V)

omit [Fintype Pt] [DecidableEq Pt] [Fintype V] [DecidableEq V] in
theorem flip_t (e : Pt) : D.t (D.ι e) = D.s e := by rw [← D.flip_s, D.invol]

/-- The flip as a permutation. -/
def flipEquiv : Pt ≃ Pt := ⟨D.ι, D.ι, D.invol, D.invol⟩

/-- The incidence matrix: a row for each node as a source and each node as a target. -/
def M : Matrix (V ⊕ V) Pt ℝ := Matrix.of fun r e => match r with
  | Sum.inl v => if D.s e = v then 1 else 0
  | Sum.inr v => if D.t e = v then 1 else 0

/-- The old modes, pulled back from the nodes. -/
def old : Submodule ℝ (Pt → ℝ) := LinearMap.range (Matrix.mulVecLin D.Mᵀ)

/-- The new modes: zero sum out of and into every node. -/
def new : Submodule ℝ (Pt → ℝ) := LinearMap.ker (Matrix.mulVecLin D.M)

/-- The flip on functions. -/
def flipL : (Pt → ℝ) →ₗ[ℝ] (Pt → ℝ) := LinearMap.funLeft ℝ ℝ D.ι

/-- The `c`-eigenspace of the flip. -/
def W (c : ℝ) : Submodule ℝ (Pt → ℝ) := LinearMap.ker (D.flipL - c • LinearMap.id)

theorem mem_W (c : ℝ) (g : Pt → ℝ) : g ∈ D.W c ↔ ∀ e, g (D.ι e) = c * g e := by
  simp only [W, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, flipL,
    LinearMap.funLeft_apply, sub_eq_zero, funext_iff, Pi.smul_apply, smul_eq_mul, Function.comp]

/-- `h ↦ h ∘ s + h ∘ t`. -/
def pullSum : (V → ℝ) →ₗ[ℝ] (Pt → ℝ) := LinearMap.funLeft ℝ ℝ D.s + LinearMap.funLeft ℝ ℝ D.t

/-- `h ↦ h ∘ s − h ∘ t`. -/
def pullDiff : (V → ℝ) →ₗ[ℝ] (Pt → ℝ) := LinearMap.funLeft ℝ ℝ D.s - LinearMap.funLeft ℝ ℝ D.t

theorem pullSum_apply (h : V → ℝ) (e : Pt) : D.pullSum h e = h (D.s e) + h (D.t e) := rfl

theorem pullDiff_apply (h : V → ℝ) (e : Pt) : D.pullDiff h e = h (D.s e) - h (D.t e) := rfl

theorem Mt_mulVec (x : V ⊕ V → ℝ) : D.Mᵀ *ᵥ x = fun e => x (Sum.inl (D.s e)) + x (Sum.inr (D.t e)) := by
  funext e
  simp [mulVec, dotProduct, M, Fintype.sum_sum_type, transpose_apply, ite_mul, Finset.sum_ite_eq]

theorem mem_old (g : Pt → ℝ) : g ∈ D.old ↔ ∃ h₁ h₂ : V → ℝ, ∀ e, g e = h₁ (D.s e) + h₂ (D.t e) := by
  simp only [old, LinearMap.mem_range, Matrix.mulVecLin_apply, Mt_mulVec]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun v => x (Sum.inl v), fun v => x (Sum.inr v), fun e => rfl⟩
  · rintro ⟨h₁, h₂, h⟩
    exact ⟨Sum.elim h₁ h₂, funext fun e => (h e).symm⟩

theorem M_mulVec_inl (g : Pt → ℝ) (v : V) : (D.M *ᵥ g) (Sum.inl v) = ∑ e, if D.s e = v then g e else 0 := by
  simp [mulVec, dotProduct, M, ite_mul]

theorem M_mulVec_inr (g : Pt → ℝ) (v : V) : (D.M *ᵥ g) (Sum.inr v) = ∑ e, if D.t e = v then g e else 0 := by
  simp [mulVec, dotProduct, M, ite_mul]

theorem mem_new (g : Pt → ℝ) : g ∈ D.new ↔
    (∀ v, ∑ e, (if D.s e = v then g e else 0) = 0) ∧ ∀ v, ∑ e, (if D.t e = v then g e else 0) = 0 := by
  simp only [new, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    exact ⟨fun v => by rw [← M_mulVec_inl, h]; rfl, fun v => by rw [← M_mulVec_inr, h]; rfl⟩
  · rintro ⟨h1, h2⟩
    funext r
    rcases r with v | v
    · rw [M_mulVec_inl]; exact h1 v
    · rw [M_mulVec_inr]; exact h2 v

/-! ## The flip preserves the old and the new modes -/

theorem sum_flip (F : Pt → ℝ) : ∑ e, F (D.ι e) = ∑ e, F e := D.flipEquiv.sum_comp F

theorem flip_mem_new {g : Pt → ℝ} (hg : g ∈ D.new) : (fun e => g (D.ι e)) ∈ D.new := by
  rw [mem_new] at hg ⊢
  obtain ⟨h1, h2⟩ := hg
  constructor
  · intro v
    have h := D.sum_flip (fun e => if D.t e = v then g e else 0)
    simp only [flip_t] at h
    rw [h]; exact h2 v
  · intro v
    have h := D.sum_flip (fun e => if D.s e = v then g e else 0)
    simp only [flip_s] at h
    rw [h]; exact h1 v

theorem flip_mem_old {g : Pt → ℝ} (hg : g ∈ D.old) : (fun e => g (D.ι e)) ∈ D.old := by
  rw [mem_old] at hg ⊢
  obtain ⟨h₁, h₂, h⟩ := hg
  exact ⟨h₂, h₁, fun e => by rw [h, flip_s, flip_t, add_comm]⟩

/-! ## Old and new are complementary -/

theorem disjoint_old_new : Disjoint D.old D.new := by
  rw [Submodule.disjoint_def]
  intro g hold hnew
  obtain ⟨x, rfl⟩ := hold
  have hM : D.M *ᵥ (D.Mᵀ *ᵥ x) = 0 := hnew
  have h0 : (D.Mᵀ *ᵥ x) ⬝ᵥ (D.Mᵀ *ᵥ x) = 0 := by
    rw [mulVec_transpose, ← dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_zero]
  exact dotProduct_self_eq_zero.1 h0

theorem finrank_old_add_new : Module.finrank ℝ D.old + Module.finrank ℝ D.new = Fintype.card Pt := by
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin D.M)
  rw [Module.finrank_fintype_fun_eq_card] at h
  have hr : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin D.M)) = Module.finrank ℝ D.old := by
    have e1 : Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin D.M)) = D.M.rank := rfl
    have e2 : Module.finrank ℝ D.old = D.Mᵀ.rank := rfl
    rw [e1, e2, Matrix.rank_transpose]
  rw [← hr]
  exact h

theorem sup_old_new : D.old ⊔ D.new = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have h := Submodule.finrank_sup_add_finrank_inf_eq D.old D.new
  rw [D.disjoint_old_new.eq_bot, finrank_bot, add_zero, finrank_old_add_new] at h
  rw [h, Module.finrank_fintype_fun_eq_card]

/-! ## The eigenspaces of the flip -/

theorem W_one_sup : D.W 1 ⊔ D.W (-1) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = (fun e => (x e + x (D.ι e)) / 2) + (fun e => (x e - x (D.ι e)) / 2) := by
    funext e; simp only [Pi.add_apply]; ring
  rw [hx]
  refine Submodule.add_mem_sup ?_ ?_
  · rw [mem_W]; intro e; rw [D.invol]; ring
  · rw [mem_W]; intro e; rw [D.invol]; ring

theorem W_one_inf : D.W 1 ⊓ D.W (-1) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
  rw [mem_W] at h1 h2
  rw [Submodule.mem_bot]
  funext e
  have := h1 e; have := h2 e
  simp only [Pi.zero_apply]
  linarith

theorem finrank_W_add : Module.finrank ℝ (D.W 1) + Module.finrank ℝ (D.W (-1)) = Fintype.card Pt := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (D.W 1) (D.W (-1))
  rw [W_one_sup, W_one_inf, finrank_bot, add_zero, finrank_top, Module.finrank_fintype_fun_eq_card] at h
  exact h.symm

/-- **The `c`-eigenspace splits into its old and new parts.** -/
theorem finrank_W_split (c : ℝ) :
    Module.finrank ℝ (D.W c) = Module.finrank ℝ ↥(D.old ⊓ D.W c) + Module.finrank ℝ ↥(D.new ⊓ D.W c) := by
  have hdis : (D.old ⊓ D.W c) ⊓ (D.new ⊓ D.W c) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have h1 := (Submodule.mem_inf.1 (Submodule.mem_inf.1 hx).1).1
    have h2 := (Submodule.mem_inf.1 (Submodule.mem_inf.1 hx).2).1
    rw [Submodule.mem_bot]
    exact (Submodule.disjoint_def.1 D.disjoint_old_new) x h1 h2
  have hsup : (D.old ⊓ D.W c) ⊔ (D.new ⊓ D.W c) = D.W c := by
    apply le_antisymm
    · exact sup_le inf_le_right inf_le_right
    · intro x hx
      have hx' : x ∈ D.old ⊔ D.new := by rw [sup_old_new]; trivial
      obtain ⟨o, ho, n, hn, rfl⟩ := Submodule.mem_sup.1 hx'
      rw [mem_W] at hx
      -- the flipped parts
      have ho' := D.flip_mem_old ho
      have hn' := D.flip_mem_new hn
      have hdiff : (fun e => o (D.ι e)) - c • o = c • n - (fun e => n (D.ι e)) := by
        funext e
        have := hx e
        simp only [Pi.add_apply] at this
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      have hz : (fun e => o (D.ι e)) - c • o = 0 := by
        apply (Submodule.disjoint_def.1 D.disjoint_old_new)
        · exact Submodule.sub_mem _ ho' (Submodule.smul_mem _ c ho)
        · rw [hdiff]; exact Submodule.sub_mem _ (Submodule.smul_mem _ c hn) hn'
      have hz' : c • n - (fun e => n (D.ι e)) = 0 := by rw [← hdiff, hz]
      have hoW : o ∈ D.W c := by
        rw [mem_W]; intro e
        have := congrFun hz e
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        linarith
      have hnW : n ∈ D.W c := by
        rw [mem_W]; intro e
        have := congrFun hz' e
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
        linarith
      exact Submodule.add_mem_sup (Submodule.mem_inf.2 ⟨ho, hoW⟩) (Submodule.mem_inf.2 ⟨hn, hnW⟩)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (D.old ⊓ D.W c) (D.new ⊓ D.W c)
  rw [hsup, hdis, finrank_bot, add_zero] at h
  exact h

/-! ## The old modes, counted -/

theorem pullSum_flip (h : V → ℝ) (e : Pt) : D.pullSum h (D.ι e) = D.pullSum h e := by
  rw [pullSum_apply, pullSum_apply, flip_s, flip_t, add_comm]

theorem pullDiff_flip (h : V → ℝ) (e : Pt) : D.pullDiff h (D.ι e) = -D.pullDiff h e := by
  rw [pullDiff_apply, pullDiff_apply, flip_s, flip_t]; ring

theorem old_W_one : D.old ⊓ D.W 1 = LinearMap.range D.pullSum := by
  apply le_antisymm
  · intro g hg
    obtain ⟨hold, hW⟩ := Submodule.mem_inf.1 hg
    rw [mem_old] at hold
    obtain ⟨h₁, h₂, hg⟩ := hold
    rw [mem_W] at hW
    refine ⟨fun v => (h₁ v + h₂ v) / 2, funext fun e => ?_⟩
    have h1 := hW e
    rw [hg, hg, flip_s, flip_t] at h1
    rw [pullSum_apply, hg]
    linarith
  · rintro g ⟨h, rfl⟩
    exact Submodule.mem_inf.2 ⟨(D.mem_old _).2 ⟨h, h, fun e => rfl⟩, (D.mem_W 1 _).2 fun e => by rw [pullSum_flip, one_mul]⟩

theorem old_W_neg : D.old ⊓ D.W (-1) = LinearMap.range D.pullDiff := by
  apply le_antisymm
  · intro g hg
    obtain ⟨hold, hW⟩ := Submodule.mem_inf.1 hg
    rw [mem_old] at hold
    obtain ⟨h₁, h₂, hg⟩ := hold
    rw [mem_W] at hW
    refine ⟨fun v => (h₁ v - h₂ v) / 2, funext fun e => ?_⟩
    have h1 := hW e
    rw [hg, hg, flip_s, flip_t] at h1
    rw [pullDiff_apply, hg]
    linarith
  · rintro g ⟨h, rfl⟩
    exact Submodule.mem_inf.2 ⟨(D.mem_old _).2 ⟨h, -h, fun e => by rw [pullDiff_apply]; simp [sub_eq_add_neg]⟩,
      (D.mem_W (-1) _).2 fun e => by rw [pullDiff_flip]; ring⟩

/-- Not bipartite: a function changing sign along every edge is zero. -/
def NonBipartite : Prop := ∀ f : V → ℝ, (∀ e, f (D.s e) + f (D.t e) = 0) → f = 0

/-- Connected: a function constant along every edge is constant. -/
def Connected : Prop := ∀ f : V → ℝ, (∀ e, f (D.s e) = f (D.t e)) → ∀ v w, f v = f w

theorem finrank_pullSum (hb : D.NonBipartite) : Module.finrank ℝ (LinearMap.range D.pullSum) = Fintype.card V := by
  rw [LinearMap.finrank_range_of_inj, Module.finrank_fintype_fun_eq_card]
  intro a b hab
  have h := hb (a - b) fun e => by
    have := congrFun hab e
    rw [pullSum_apply, pullSum_apply] at this
    simp only [Pi.sub_apply]; linarith
  exact sub_eq_zero.1 h

theorem finrank_pullDiff [Nonempty V] (hc : D.Connected) :
    Module.finrank ℝ (LinearMap.range D.pullDiff) + 1 = Fintype.card V := by
  have h := LinearMap.finrank_range_add_finrank_ker D.pullDiff
  rw [Module.finrank_fintype_fun_eq_card] at h
  have hk : LinearMap.ker D.pullDiff = Submodule.span ℝ {fun _ => (1 : ℝ)} := by
    apply le_antisymm
    · intro f hf
      rw [LinearMap.mem_ker] at hf
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hconst := hc f fun e => by
        have := congrFun hf e
        rw [pullDiff_apply] at this
        simp only [Pi.zero_apply] at this; linarith
      rw [Submodule.mem_span_singleton]
      exact ⟨f v₀, funext fun v => by simp [hconst v v₀]⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      show D.pullDiff (fun _ => (1 : ℝ)) = 0
      funext e; simp [pullDiff_apply]
  rw [hk, finrank_span_singleton (fun h => by simpa using congrFun h (Classical.arbitrary V))] at h
  exact h

/-- The flip's `−1`-space, counted by a set of representatives of the edges it moves. -/
theorem finrank_W_neg (H : Finset Pt) (hH1 : ∀ e ∈ H, D.ι e ∉ H) (hH2 : ∀ e, D.ι e ≠ e → e ∈ H ∨ D.ι e ∈ H) :
    Module.finrank ℝ (D.W (-1)) = H.card := by
  classical
  let r : D.W (-1) →ₗ[ℝ] (H → ℝ) :=
    { toFun := fun g e => (g : Pt → ℝ) e
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective r := by
    intro g₁ g₂ h
    apply Subtype.ext
    funext e
    have h1 := (D.mem_W (-1) _).1 g₁.2
    have h2 := (D.mem_W (-1) _).1 g₂.2
    have hH : ∀ x ∈ H, (g₁ : Pt → ℝ) x = (g₂ : Pt → ℝ) x := fun x hx => congrFun h ⟨x, hx⟩
    by_cases hfix : D.ι e = e
    · have a1 := h1 e; have a2 := h2 e
      rw [hfix] at a1 a2
      linarith
    · rcases hH2 e hfix with he | he
      · exact hH e he
      · have a1 := h1 e; have a2 := h2 e
        rw [hH _ he] at a1
        linarith
  have hsurj : Function.Surjective r := by
    intro h
    let g : Pt → ℝ := fun e => if he : e ∈ H then h ⟨e, he⟩ else if he' : D.ι e ∈ H then -h ⟨D.ι e, he'⟩ else 0
    have hg : g ∈ D.W (-1) := by
      rw [mem_W]
      intro e
      by_cases he : e ∈ H
      · have hne := hH1 e he
        simp only [g, dif_neg hne, D.invol, dif_pos he]; ring
      · by_cases he' : D.ι e ∈ H
        · simp only [g, dif_pos he', dif_neg he]; ring
        · simp only [g, dif_neg he', D.invol, dif_neg he]; ring
    refine ⟨⟨g, hg⟩, funext fun e => ?_⟩
    show g e = h e
    simp only [g, dif_pos e.2]
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective r ⟨hinj, hsurj⟩), Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

/-- **The edge modes and the flip.** For a connected, non-bipartite network with a set `H` of representatives of the moved
edges: `dim old + 1 = 2|V|`, `dim old + dim new = |Pt|`, and on the new modes the flip has `+1` on `|Pt| − |H| − |V|` dimensions
and `−1` on `|H| − |V| + 1`. -/
theorem flip_split [Nonempty V] (hc : D.Connected) (hb : D.NonBipartite) (H : Finset Pt) (hH1 : ∀ e ∈ H, D.ι e ∉ H)
    (hH2 : ∀ e, D.ι e ≠ e → e ∈ H ∨ D.ι e ∈ H) :
    Module.finrank ℝ D.old + 1 = 2 * Fintype.card V ∧
      Module.finrank ℝ D.old + Module.finrank ℝ D.new = Fintype.card Pt ∧
      Module.finrank ℝ ↥(D.new ⊓ D.W 1) + H.card + Fintype.card V = Fintype.card Pt ∧
      Module.finrank ℝ ↥(D.new ⊓ D.W (-1)) + Fintype.card V = H.card + 1 := by
  have hp := D.finrank_W_split 1
  have hm := D.finrank_W_split (-1)
  rw [old_W_one, finrank_pullSum D hb] at hp
  rw [old_W_neg] at hm
  have hd := finrank_pullDiff D hc
  have hw := D.finrank_W_add
  have hn := finrank_W_neg D H hH1 hH2
  -- `old` is the sum of its two parts
  have hold : Module.finrank ℝ D.old =
      Module.finrank ℝ (LinearMap.range D.pullSum) + Module.finrank ℝ (LinearMap.range D.pullDiff) := by
    have hsup : LinearMap.range D.pullSum ⊔ LinearMap.range D.pullDiff = D.old := by
      apply le_antisymm
      · rw [← old_W_one, ← old_W_neg]; exact sup_le inf_le_left inf_le_left
      · intro g hg
        obtain ⟨h₁, h₂, hge⟩ := (D.mem_old g).1 hg
        have : g = D.pullSum (fun v => (h₁ v + h₂ v) / 2) + D.pullDiff (fun v => (h₁ v - h₂ v) / 2) := by
          funext e; rw [Pi.add_apply, pullSum_apply, pullDiff_apply, hge]; ring
        rw [this]
        exact Submodule.add_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
    have hinf : LinearMap.range D.pullSum ⊓ LinearMap.range D.pullDiff = ⊥ := by
      rw [← old_W_one, ← old_W_neg, eq_bot_iff]
      intro x hx
      have h1 := (Submodule.mem_inf.1 (Submodule.mem_inf.1 hx).1).2
      have h2 := (Submodule.mem_inf.1 (Submodule.mem_inf.1 hx).2).2
      have := D.W_one_inf
      rw [eq_bot_iff] at this
      exact this (Submodule.mem_inf.2 ⟨h1, h2⟩)
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range D.pullSum) (LinearMap.range D.pullDiff)
    rw [hsup, hinf, finrank_bot, add_zero] at h
    exact h
  rw [finrank_pullSum D hb] at hold
  have hon := D.finrank_old_add_new
  refine ⟨by omega, hon, by omega, by omega⟩

end EdgeData

end RH.EdgeModes
