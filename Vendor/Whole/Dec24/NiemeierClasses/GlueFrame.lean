import Vendor.Whole.Dec24.NiemeierClasses.GlueLattice

/-!
# From a unique glue code to a unique lattice

Tom, 2026-12-25 (the Niemeier job, item 4, step 3). `WC cs U`: the subgroup `U` of `ℤⁿ` (weight coordinates,
`GlueLattice.lean`) is an even unimodular lattice whose roots are those of `cs`: it contains the root lattice `Rt`, is
integral, even and self-dual for `pr`, and its vectors of norm 2 are in `Rt`.

* **`WC.ext`**: if every `s ∈ U` orthogonal mod `ℤ` to a subgroup `Q` is in `Rt`, then `U + Q = ℤⁿ` (a character of
  `ℤⁿ / (U + Q)`, `CharacterModule.exists_character_apply_ne_zero_of_ne_zero`, is `pr · s` for an `s ∈ U`).
* **`closed_WC`**: the glue codes of all such `U` are a `Closed` class (`GlueWords.lean`).
* `Frm A cs`: roots `α` of an even unimodular `A ⊂ ℚ²⁴` with diagram `dOf cs`, spanning its roots; `frm_WC`: its weight
  coordinates satisfy `WC`; `exists_frm`: every lattice of class `i` has one (`relab_class`).
* **`isIsom_of_uniq`**: if the glue code of `cs` is unique (`Uniq L cs`), any two even unimodular lattices of the class with
  components `cs` are isometric.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses.Glue

open Matrix RH.WittRoots RH.WittRoots.Diagram RH.Rank24Ladder RH.D16Rung
open RH.PlaneJoins (rL)

variable {cs : List GT}

/-! ## The product -/

theorem pr_add_left (u v w : Fin (rkG cs) → ℤ) : pr cs (u + v) w = pr cs u w + pr cs v w := by
  simp only [pr, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem pr_add_right (u v w : Fin (rkG cs) → ℤ) : pr cs u (v + w) = pr cs u v + pr cs u w := by
  simp only [pr, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

theorem pr_sub_left (u v w : Fin (rkG cs) → ℤ) : pr cs (u - v) w = pr cs u w - pr cs v w := by
  simp only [pr, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem pr_sub_right (u v w : Fin (rkG cs) → ℤ) : pr cs u (v - w) = pr cs u v - pr cs u w := by
  simp only [pr, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib]

theorem pr_eq (u v : Fin (rkG cs) → ℤ) :
    pr cs u v = (fun i => (u i : ℚ)) ⬝ᵥ (Mi cs *ᵥ fun i => (v i : ℚ)) := by
  simp only [pr, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

theorem Cq_symm (cs : List GT) : (Cq cs)ᵀ = Cq cs := by
  ext i j
  simp only [Cq, transpose_apply, map_apply, (dOf cs).cartan_symm i j]

variable (h : ∀ t ∈ cs, GT.CompNum t)
include h

theorem Mi_Cq : Mi cs * Cq cs = 1 := mul_eq_one_comm.1 (Cq_Mi h)

theorem Mi_symm : (Mi cs)ᵀ = Mi cs := by
  have h1 : (Mi cs)ᵀ * Cq cs = 1 := by
    rw [← Cq_symm, ← transpose_mul, Cq_Mi h, transpose_one]
  calc (Mi cs)ᵀ = (Mi cs)ᵀ * (Cq cs * Mi cs) := by rw [Cq_Mi h, Matrix.mul_one]
    _ = Mi cs := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem pr_comm (u v : Fin (rkG cs) → ℤ) : pr cs u v = pr cs v u := by
  rw [pr_eq, pr_eq, dotProduct_mulVec, ← mulVec_transpose, Mi_symm h, dotProduct_comm]

omit h in
theorem cast_mulVec (c : Fin (rkG cs) → ℤ) :
    (fun i => (((dOf cs).cartan *ᵥ c) i : ℚ)) = Cq cs *ᵥ fun i => (c i : ℚ) := by
  funext i
  simp [mulVec, dotProduct, Cq]

/-- The product with a vector of the root lattice. -/
theorem pr_root (u c : Fin (rkG cs) → ℤ) : pr cs u ((dOf cs).cartan *ᵥ c) = ((u ⬝ᵥ c : ℤ) : ℚ) := by
  rw [pr_eq, cast_mulVec, mulVec_mulVec, Mi_Cq h, one_mulVec]
  simp [dotProduct]

theorem pr_Rt {u r : Fin (rkG cs) → ℤ} (hr : r ∈ Rt (dOf cs)) : ∃ z : ℤ, pr cs u r = z := by
  obtain ⟨c, rfl⟩ := hr
  exact ⟨_, pr_root h u c⟩

omit h

/-! ## Even unimodular lattices in weight coordinates -/

/-- **An even unimodular lattice with the roots of `cs`**, in weight coordinates. -/
structure WC (cs : List GT) (U : AddSubgroup (Fin (rkG cs) → ℤ)) : Prop where
  root_le : Rt (dOf cs) ≤ U
  int : ∀ u ∈ U, ∀ v ∈ U, ∃ z : ℤ, pr cs u v = z
  even : ∀ u ∈ U, ∃ z : ℤ, pr cs u u = 2 * z
  dual : ∀ u, (∀ v ∈ U, ∃ z : ℤ, pr cs v u = z) → u ∈ U
  roots : ∀ u ∈ U, pr cs u u = 2 → u ∈ Rt (dOf cs)

variable {U : AddSubgroup (Fin (rkG cs) → ℤ)}

theorem WC.congr (hU : WC cs U) {u v : Fin (rkG cs) → ℤ} (huv : u - v ∈ Rt (dOf cs)) : u ∈ U ↔ v ∈ U := by
  have h1 := hU.root_le huv
  constructor
  · intro hu
    have := sub_mem hu h1
    rwa [sub_sub_cancel] at this
  · intro hv
    have := add_mem h1 hv
    rwa [sub_add_cancel] at this

include h in
/-- **`U + Q` is everything** when no vector of `U` outside the root lattice is orthogonal to `Q` mod `ℤ`. -/
theorem WC.ext (hU : WC cs U) (Q : AddSubgroup (Fin (rkG cs) → ℤ))
    (hQ : ∀ s ∈ U, (∀ q ∈ Q, ∃ z : ℤ, pr cs q s = z) → s ∈ Rt (dOf cs)) (x : Fin (rkG cs) → ℤ) : x ∈ U ⊔ Q := by
  by_contra hx
  have hx0 : (QuotientAddGroup.mk x : (Fin (rkG cs) → ℤ) ⧸ (U ⊔ Q)) ≠ 0 := fun h' =>
    hx ((QuotientAddGroup.eq_zero_iff x).1 h')
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hx0
  let f : (Fin (rkG cs) → ℤ) →+ AddCircle (1 : ℚ) :=
    (c : ((Fin (rkG cs) → ℤ) ⧸ (U ⊔ Q)) →+ AddCircle (1 : ℚ)).comp (QuotientAddGroup.mk' (U ⊔ Q))
  have hf0 : ∀ u ∈ U ⊔ Q, f u = 0 := fun u hu => by
    show c (QuotientAddGroup.mk u) = 0
    rw [(QuotientAddGroup.eq_zero_iff u).2 hu]
    exact map_zero c
  have hfx : f x ≠ 0 := hc
  -- the character is `u ↦ u · t` mod `ℤ`
  choose t ht using fun k => QuotientAddGroup.mk_surjective (f (Pi.single k 1))
  have hft : ∀ u, f u = ((∑ k, (u k : ℚ) * t k : ℚ) : AddCircle (1 : ℚ)) := by
    intro u
    have hu : u = ∑ k, u k • Pi.single k (1 : ℤ) := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu, map_sum]
    rw [show ((∑ k, (u k : ℚ) * t k : ℚ) : AddCircle (1 : ℚ)) =
      ∑ k, (((u k : ℚ) * t k : ℚ) : AddCircle (1 : ℚ)) from map_sum (QuotientAddGroup.mk' _) _ _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_zsmul, ← ht k, ← zsmul_eq_mul]
    rfl
  have hint : ∀ u, f u = 0 → ∃ z : ℤ, ∑ k, (u k : ℚ) * t k = z := fun u hu => by
    rw [hft, AddCircle.coe_eq_zero_iff] at hu
    obtain ⟨z, hz⟩ := hu
    exact ⟨z, by rw [← hz]; simp⟩
  -- `C t` is an integer vector `s`
  choose s hs using fun j => hint ((dOf cs).cartan *ᵥ Pi.single j 1)
    (hf0 _ (AddSubgroup.mem_sup_left (hU.root_le ⟨_, rfl⟩)))
  have hsC : (fun j => (s j : ℚ)) = Cq cs *ᵥ t := by
    funext j
    rw [← hs j]
    simp only [mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show (∑ i, (dOf cs).cartan k i * (Pi.single j 1 : Fin (rkG cs) → ℤ) i) = (dOf cs).cartan k j by
      simp [Pi.single_apply], (dOf cs).cartan_symm k j]
    rfl
  have hts : t = Mi cs *ᵥ fun j => (s j : ℚ) := by
    rw [hsC, mulVec_mulVec, Mi_Cq h, one_mulVec]
  have hpr : ∀ u, pr cs u s = ∑ k, (u k : ℚ) * t k := fun u => by
    rw [pr_eq, ← hts]; rfl
  have hsV : ∀ u ∈ U ⊔ Q, ∃ z : ℤ, pr cs u s = z := fun u hu => by
    rw [hpr]; exact hint u (hf0 u hu)
  have hsU : s ∈ U := hU.dual s fun v hv => hsV v (AddSubgroup.mem_sup_left hv)
  obtain ⟨z, hz⟩ := pr_Rt h (u := x) (hQ s hsU fun q hq => hsV q (AddSubgroup.mem_sup_right hq))
  apply hfx
  rw [hft, ← hpr, hz, AddCircle.coe_eq_zero_iff]
  exact ⟨z, by simp⟩

/-! ## Relabelling -/

/-- `U` read through a relabelling: `{u | u ∘ e ∈ U}`. -/
def pull (U : AddSubgroup (Fin (rkG cs) → ℤ)) (e : Fin (rkG cs) ≃ Fin (rkG cs)) : AddSubgroup (Fin (rkG cs) → ℤ) where
  carrier := {u | u ∘ e ∈ U}
  add_mem' ha hb := U.add_mem ha hb
  zero_mem' := U.zero_mem
  neg_mem' ha := U.neg_mem ha

theorem mem_pull {e : Fin (rkG cs) ≃ Fin (rkG cs)} {u : Fin (rkG cs) → ℤ} : u ∈ pull U e ↔ u ∘ e ∈ U := Iff.rfl

section Pull

variable {e : Fin (rkG cs) ≃ Fin (rkG cs)} (he : Relab (dOf cs) (dOf cs) e)
include he

theorem mulVec_comp (c : Fin (rkG cs) → ℤ) : ((dOf cs).cartan *ᵥ c) ∘ e = (dOf cs).cartan *ᵥ (c ∘ e) := by
  funext i
  simp only [Function.comp_apply, mulVec, dotProduct]
  exact (Fintype.sum_equiv e _ _ fun j => by rw [he.cartan]).symm

theorem Rt_comp {u : Fin (rkG cs) → ℤ} : u ∘ e ∈ Rt (dOf cs) ↔ u ∈ Rt (dOf cs) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c ∘ e.symm, ?_⟩
    have h1 := mulVec_comp he (c ∘ e.symm)
    have h2 : (c ∘ e.symm) ∘ e = c := by funext i; simp
    rw [h2] at h1
    have h3 : ((dOf cs).cartan *ᵥ (c ∘ e.symm)) ∘ e = u ∘ e := h1.trans hc
    exact e.surjective.injective_comp_right h3
  · rintro ⟨c, rfl⟩
    exact ⟨c ∘ e, (mulVec_comp he c).symm⟩

include h in
theorem Mi_comp (i k : Fin (rkG cs)) : Mi cs (e i) (e k) = Mi cs i k := by
  have h1 : (Mi cs).submatrix e e * Cq cs = 1 := by
    have h2 : (Cq cs).submatrix e e = Cq cs := by
      ext i j
      simp only [submatrix_apply, Cq, map_apply, he.cartan]
    calc (Mi cs).submatrix e e * Cq cs = (Mi cs).submatrix e e * (Cq cs).submatrix e e := by rw [h2]
      _ = (Mi cs * Cq cs).submatrix e e := Matrix.submatrix_mul_equiv _ _ _ _ _
      _ = 1 := by rw [Mi_Cq h, submatrix_one_equiv]
  have h3 : (Mi cs).submatrix e e = Mi cs := by
    calc (Mi cs).submatrix e e = (Mi cs).submatrix e e * (Cq cs * Mi cs) := by rw [Cq_Mi h, Matrix.mul_one]
      _ = Mi cs := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  exact congrFun (congrFun h3 i) k

include h in
theorem pr_comp (u v : Fin (rkG cs) → ℤ) : pr cs (u ∘ e) (v ∘ e) = pr cs u v := by
  simp only [pr, Function.comp_apply]
  refine Fintype.sum_equiv e _ _ fun i => Fintype.sum_equiv e _ _ fun k => ?_
  rw [Mi_comp h he]

include h in
theorem WC.pull (hU : WC cs U) : WC cs (pull U e) where
  root_le u hu := hU.root_le ((Rt_comp he).2 hu)
  int u hu v hv := by rw [← pr_comp h he]; exact hU.int _ hu _ hv
  even u hu := by rw [← pr_comp h he]; exact hU.even _ hu
  dual u hu := hU.dual _ fun v hv => by
    have h2 : (v ∘ e.symm) ∘ e = v := by funext i; simp
    obtain ⟨z, hz⟩ := hu (v ∘ e.symm) (mem_pull.2 (by rw [h2]; exact hv))
    have h3 := pr_comp h he (v ∘ e.symm) u
    rw [h2] at h3
    exact ⟨z, by rw [h3, hz]⟩
  roots u hu h2 := (Rt_comp he).1 (hU.roots _ hu (by rw [pr_comp h he]; exact h2))

end Pull

/-! ## The glue code -/

/-- The glue code of `U`. -/
def code (cs : List GT) (U : AddSubgroup (Fin (rkG cs) → ℤ)) (w : List ℕ) : Prop := Valid cs w ∧ rep cs w ∈ U

/-- The codes of the even unimodular lattices with the roots of `cs`. -/
def KW (cs : List GT) (G : List ℕ → Prop) : Prop := ∃ U, WC cs U ∧ G = code cs U

include h in
theorem good_code {L : ℕ} (hL : L ≠ 0) (hd : ∀ t ∈ cs, t.size ∣ L) (hU : WC cs U) : Good L cs (code cs U) where
  valid w hw := hw.1
  zero := ⟨valid_zero cs, by rw [rep_zero]; exact U.zero_mem⟩
  add u v hu hv := ⟨valid_add hu.1 hv.1, (hU.congr (rep_add h hu.1 hv.1)).1 (U.add_mem hu.2 hv.2)⟩
  ok w hw := by
    have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast hL
    have h1 := rep_ip hL h hd hw.1 hw.1
    obtain ⟨z, hz⟩ := hU.even _ hw.2
    have h2 : (ipW L cs w w : ℚ) = 2 * L * z := by
      rw [h1, div_eq_iff hLq] at hz
      rw [hz]; ring
    have h3 : ((2 * L : ℕ) : ℤ) ∣ (ipW L cs w w : ℤ) := ⟨z, by push_cast; exact_mod_cast h2⟩
    have h4 : 2 * L ∣ ipW L cs w w := by exact_mod_cast h3
    have h5 : ipW L cs w w ≠ 2 * L := by
      intro h'
      have h6 : pr cs (rep cs w) (rep cs w) = 2 := by
        rw [h1, h']; push_cast; field_simp
      have h7 := rep_root h hw.1 (hU.roots _ hw.2 h6)
      rw [h7, rep_zero] at h6
      simp [pr] at h6
    simp only [okW, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    exact ⟨Nat.mod_eq_zero_of_dvd h4, h5⟩
  surj S v hS hv hsup := by
    have key := hU.ext h (Qs cs S) (fun s hs hq => by
      obtain ⟨w, hw, hwr⟩ := exists_supp h hS hq
      have h1 := hsup w hw ⟨hw.valid, (hU.congr hwr).1 hs⟩
      rw [h1, rep_zero, sub_zero] at hwr
      exact hwr) (rep cs v)
    obtain ⟨u, hu, q, hq, huq⟩ := AddSubgroup.mem_sup.1 key
    have h1 : u - rep cs v ∈ Qs cs S := by
      rw [← huq, sub_add_cancel_left]; exact neg_mem hq
    obtain ⟨w, hw, hwr⟩ := exists_match h hS hv h1
    exact ⟨w, hw, hw.valid, (hU.congr hwr).1 hu⟩
  dual t ht hw := by
    refine ⟨ht, hU.dual _ fun v hv => ?_⟩
    have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast hL
    obtain ⟨w, hwv, hwr⟩ := exists_word h v
    obtain ⟨m, hm⟩ := hw w ⟨hwv, (hU.congr hwr).1 hv⟩
    obtain ⟨z, hz⟩ := pr_Rt h (u := rep cs t) hwr
    rw [pr_comm h, pr_sub_left, rep_ip hL h hd hwv ht, hm] at hz
    refine ⟨z + m, ?_⟩
    push_cast at hz ⊢
    rw [mul_div_cancel_left₀ _ hLq] at hz
    linarith

include h in
/-- **The glue codes are a closed class.** -/
theorem closed_WC {L : ℕ} (hL : L ≠ 0) (hd : ∀ t ∈ cs, t.size ∣ L) : Closed L cs (KW cs) where
  good := by
    rintro _ ⟨U, hU, rfl⟩
    exact good_code h hL hd hU
  op := by
    rintro _ j k ⟨U, hU, rfl⟩
    obtain ⟨e, he, hw⟩ := exists_op h j k
    refine ⟨pull U e, hU.pull h he, funext fun w => propext ⟨fun h' => ⟨h'.1, ?_⟩, fun h' => ⟨h'.1, (hw w h'.1).1, ?_⟩⟩⟩
    · rw [mem_pull, ← (hw w h'.1).2]; exact h'.2.2
    · rw [(hw w h'.1).2]; exact h'.2
  valid_op j k w hv := by
    obtain ⟨e, -, hw⟩ := exists_op h j k
    exact (hw w hv).1

include h in
/-- A list of moves is a diagram automorphism. -/
theorem exists_acts : ∀ os : List ℕ, ∃ e : Fin (rkG cs) ≃ Fin (rkG cs), Relab (dOf cs) (dOf cs) e ∧
    ∀ w, Valid cs w → Valid cs (acts cs os w) ∧ rep cs (acts cs os w) = rep cs w ∘ e
  | [] => ⟨Equiv.refl _, Relab.refl' _, fun _ hw => ⟨hw, rfl⟩⟩
  | o :: os => by
    obtain ⟨e, he, hw⟩ := exists_acts os
    obtain ⟨e', he', hw'⟩ := exists_op h (o / 3) (o % 3)
    refine ⟨e'.trans e, he.trans he', fun w hv => ?_⟩
    obtain ⟨h1, h2⟩ := hw w hv
    obtain ⟨h3, h4⟩ := hw' _ h1
    exact ⟨h3, by
      show rep cs (opAct cs (o / 3) (o % 3) (acts cs os w)) = _
      rw [h4, h2]; rfl⟩

include h in
/-- **Two lattices with the same roots agree after diagram automorphisms**, when the glue code is unique. -/
theorem exists_relab {L : ℕ} (hL : L ≠ 0) (hd : ∀ t ∈ cs, t.size ∣ L) (hu : Uniq L cs)
    {U₁ U₂ : AddSubgroup (Fin (rkG cs) → ℤ)} (h₁ : WC cs U₁) (h₂ : WC cs U₂) :
    ∃ e₁ e₂ : Fin (rkG cs) ≃ Fin (rkG cs), Relab (dOf cs) (dOf cs) e₁ ∧ Relab (dOf cs) (dOf cs) e₂ ∧
      ∀ u, u ∘ e₁ ∈ U₁ ↔ u ∘ e₂ ∈ U₂ := by
  obtain ⟨o₁, o₂, ho⟩ := hu _ (closed_WC h hL hd) _ _ ⟨U₁, h₁, rfl⟩ ⟨U₂, h₂, rfl⟩
  obtain ⟨e₁, he₁, hw₁⟩ := exists_acts h o₁
  obtain ⟨e₂, he₂, hw₂⟩ := exists_acts h o₂
  refine ⟨e₁, e₂, he₁, he₂, fun u => ?_⟩
  obtain ⟨w, hv, hwr⟩ := exists_word h u
  have c₁ := (h₁.pull h he₁).congr hwr
  have c₂ := (h₂.pull h he₂).congr hwr
  rw [mem_pull, mem_pull, ← (hw₁ w hv).2] at c₁
  rw [mem_pull, mem_pull, ← (hw₂ w hv).2] at c₂
  rw [c₁, c₂]
  have := ho w hv
  constructor
  · intro h'; exact (this.1 ⟨(hw₁ w hv).1, h'⟩).2
  · intro h'; exact (this.2 ⟨(hw₂ w hv).1, h'⟩).2

/-! ## Lattices -/

/-- Simple roots of `A` with diagram `dOf cs`, 24 of them. -/
structure Frm (A : AddSubgroup V24) (cs : List GT) where
  α : Fin (rkG cs) → V24
  mem : ∀ i, α i ∈ A
  gram : ∀ i j, α i ⬝ᵥ α j = 2 * ((dOf cs).cartan i j : ℚ)
  indep : LinearIndependent ℚ α
  span : ∀ r ∈ rootsOf24 A, ∃ c : Fin (rkG cs) → ℤ, r = ∑ i, (c i : ℚ) • α i
  rk : rkG cs = 24

namespace Frm

variable {A B : AddSubgroup V24}

/-- The vector with weight coordinates `u`. -/
def vec (F : Frm A cs) (u : Fin (rkG cs) → ℤ) : V24 := ∑ k, (Mi cs *ᵥ fun i => (u i : ℚ)) k • F.α k

theorem vec_add (F : Frm A cs) (u v : Fin (rkG cs) → ℤ) : F.vec (u + v) = F.vec u + F.vec v := by
  have : (fun i => (((u + v) i : ℤ) : ℚ)) = (fun i => (u i : ℚ)) + fun i => (v i : ℚ) := by
    funext i; simp
  rw [vec, vec, vec, this, mulVec_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => add_smul _ _ _

/-- `u ↦ vec u`. -/
def vecHom (F : Frm A cs) : (Fin (rkG cs) → ℤ) →+ V24 := AddMonoidHom.mk' F.vec F.vec_add

/-- The weight coordinates of `A`. -/
def wts (F : Frm A cs) : AddSubgroup (Fin (rkG cs) → ℤ) := A.comap F.vecHom

theorem mem_wts (F : Frm A cs) {u : Fin (rkG cs) → ℤ} : u ∈ F.wts ↔ F.vec u ∈ A := Iff.rfl

theorem sum_dot (F : Frm A cs) (a b : Fin (rkG cs) → ℚ) :
    (∑ k, a k • F.α k) ⬝ᵥ (∑ k, b k • F.α k) = 2 * (a ⬝ᵥ (Cq cs *ᵥ b)) := by
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, F.gram, smul_eq_mul]
  simp only [dotProduct, mulVec, Finset.mul_sum, Cq, map_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

include h in
theorem vec_dot (F : Frm A cs) (u v : Fin (rkG cs) → ℤ) : F.vec u ⬝ᵥ F.vec v = 2 * pr cs u v := by
  rw [vec, vec, F.sum_dot, mulVec_mulVec, Cq_Mi h, one_mulVec, ← pr_eq_mulVec_dot h]
where
  pr_eq_mulVec_dot {cs : List GT} (h : ∀ t ∈ cs, GT.CompNum t) {u v : Fin (rkG cs) → ℤ} :
      pr cs u v = (Mi cs *ᵥ fun i => (u i : ℚ)) ⬝ᵥ fun i => (v i : ℚ) := by
    rw [pr_comm h, pr_eq, dotProduct_comm]

include h in
theorem vec_root (F : Frm A cs) (c : Fin (rkG cs) → ℤ) : F.vec ((dOf cs).cartan *ᵥ c) = ∑ k, (c k : ℚ) • F.α k := by
  rw [vec, cast_mulVec, mulVec_mulVec, Mi_Cq h, one_mulVec]

theorem top_le (F : Frm A cs) : Submodule.span ℚ (Set.range F.α) = ⊤ :=
  F.indep.span_eq_top_of_card_eq_finrank' (by simp [F.rk])

theorem eq_zero (F : Frm A cs) {x : V24} (hx : ∀ k, x ⬝ᵥ F.α k = 0) : x = 0 := by
  have h1 : ∀ y ∈ Submodule.span ℚ (Set.range F.α), x ⬝ᵥ y = 0 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨k, rfl⟩ := hy; exact hx k
    | zero => exact dotProduct_zero x
    | add y z _ _ hy hz => rw [dotProduct_add, hy, hz, add_zero]
    | smul a y _ hy => rw [dotProduct_smul, hy, smul_zero]
  exact dotProduct_self_eq_zero.1 (h1 x (by rw [F.top_le]; trivial))

include h in
theorem vec_alpha (F : Frm A cs) (u : Fin (rkG cs) → ℤ) (k : Fin (rkG cs)) : F.vec u ⬝ᵥ F.α k = 2 * u k := by
  have h1 : F.α k = ∑ j, (Pi.single k (1 : ℚ) : Fin (rkG cs) → ℚ) j • F.α j := by
    simp [Pi.single_apply]
  rw [vec, h1, F.sum_dot, ← Cq_symm, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, Cq_Mi h,
    one_mulVec]
  simp

include h in
/-- Every vector of `A` has integer weight coordinates. -/
theorem exists_vec (F : Frm A cs) (hA : GoodLatN A) {x : V24} (hx : x ∈ A) : ∃ u, F.vec u = x := by
  choose u hu using fun k => hA.integral x hx (F.α k) (F.mem k)
  refine ⟨u, sub_eq_zero.1 (F.eq_zero fun k => ?_)⟩
  rw [sub_dotProduct, F.vec_alpha h, hu, sub_self]

include h in
/-- **The weight coordinates of an even unimodular lattice.** -/
theorem wc (F : Frm A cs) (hA : GoodLatN A) : WC cs F.wts where
  root_le := by
    rintro _ ⟨c, rfl⟩
    show F.vec _ ∈ A
    rw [show (Matrix.mulVecLin (dOf cs).cartan).toAddMonoidHom c = (dOf cs).cartan *ᵥ c from rfl, F.vec_root h]
    exact A.sum_mem fun i _ => by rw [Int.cast_smul_eq_zsmul]; exact A.zsmul_mem (F.mem i) _
  int u hu v hv := by
    obtain ⟨z, hz⟩ := hA.integral _ hu _ hv
    exact ⟨z, by have := F.vec_dot h u v; rw [show F.vec u ⬝ᵥ F.vec v = 2 * z from hz] at this; linarith⟩
  even u hu := by
    obtain ⟨z, hz⟩ := hA.even _ hu
    exact ⟨z, by have := F.vec_dot h u u; rw [show F.vec u ⬝ᵥ F.vec u = 4 * z from hz] at this; linarith⟩
  dual u hu := hA.dual _ fun y hy => by
    obtain ⟨v, rfl⟩ := F.exists_vec h hA hy
    obtain ⟨z, hz⟩ := hu v hy
    exact ⟨z, by show F.vec u ⬝ᵥ F.vec v = 2 * z; rw [F.vec_dot h, pr_comm h u v, hz]⟩
  roots u hu h2 := by
    obtain ⟨c, hc⟩ := F.span (F.vec u) ⟨hu, by rw [F.vec_dot h, h2]; norm_num⟩
    refine ⟨c, ?_⟩
    funext k
    have h3 := F.vec_alpha h u k
    rw [hc, ← F.vec_root h, F.vec_alpha h] at h3
    have h4 : (((dOf cs).cartan *ᵥ c) k : ℚ) = u k := by linarith
    exact_mod_cast h4

/-- **Two frames with the same diagram** are carried one onto the other by a linear isometry of `ℚ²⁴`. -/
theorem exists_isom (F : Frm A cs) (F' : Frm B cs) (e e' : Fin (rkG cs) ≃ Fin (rkG cs))
    (he : Relab (dOf cs) (dOf cs) e) (he' : Relab (dOf cs) (dOf cs) e') :
    ∃ f : V24 →ₗ[ℚ] V24, (∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y) ∧ ∀ k, f (F.α (e k)) = F'.α (e' k) := by
  let b := Module.Basis.mk F.indep F.top_le.ge
  let f : V24 →ₗ[ℚ] V24 := b.constr ℚ fun k => F'.α (e' (e.symm k))
  have hf : ∀ k, f (F.α k) = F'.α (e' (e.symm k)) := fun k => by
    have : b k = F.α k := Module.Basis.mk_apply _ _ k
    rw [← this]; exact b.constr_basis ℚ _ k
  have hg : ∀ i j, f (F.α i) ⬝ᵥ f (F.α j) = F.α i ⬝ᵥ F.α j := fun i j => by
    rw [hf, hf, F'.gram, F.gram, he'.cartan, ← he.cartan (e.symm i), e.apply_symm_apply, e.apply_symm_apply]
  have hx : ∀ x : V24, ∃ a : Fin (rkG cs) → ℚ, x = ∑ i, a i • F.α i := fun x =>
    ⟨fun i => b.repr x i, by
      conv_lhs => rw [← b.sum_repr x]
      exact Finset.sum_congr rfl fun i _ => by rw [Module.Basis.mk_apply]⟩
  refine ⟨f, fun x y => ?_, fun k => by rw [hf, e.symm_apply_apply]⟩
  obtain ⟨a, rfl⟩ := hx x
  obtain ⟨a', rfl⟩ := hx y
  simp only [map_sum, map_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, hg]

end Frm

/-- The component of the table. -/
def GT.toComp : GT → RootComp
  | .A n => .A n | .D n => .D n | .E6 => .E6 | .E7 => .E7 | .E8 => .E8

theorem relab_dOf : ∀ cs : List GT, ∃ e : Fin (rkG cs) ≃ Fin (rkL (cs.map GT.toComp)),
    Relab (diagOf (cs.map GT.toComp)) (dOf cs) e
  | [] => ⟨Equiv.refl _, Relab.refl' _⟩
  | t :: cs => by
    obtain ⟨e, he⟩ := relab_dOf cs
    have : ∃ e' : Fin t.rk ≃ Fin t.toComp.rank, Relab (compDiag t.toComp) (compG t) e' := by
      cases t <;> exact ⟨Equiv.refl _, Relab.refl' _⟩
    obtain ⟨e', he'⟩ := this
    exact ⟨_, Relab.sum he' he⟩

/-- **A lattice of class `i` has a frame on the components of class `i`.** -/
theorem exists_frm {A : AddSubgroup V24} (hA : GoodLatN A) {i : Fin 24} (hi : rootClass A i)
    (hcs : (niemeier.get i).comps = cs.map GT.toComp) : Nonempty (Frm A cs) := by
  obtain ⟨S, e, he⟩ : ∃ (S : SimpleSystem24 A) (e : Fin (rkL (cs.map GT.toComp)) ≃ Fin S.n),
      Relab S.D (diagOf (cs.map GT.toComp)) e := by
    rw [← hcs]; exact relab_class hA hi
  obtain ⟨e', he'⟩ := relab_dOf cs
  have hN : 0 < rL A 1 := by
    rw [hi.2.1]
    have := coxeter_pos' i hi.1
    omega
  have hr := he.trans he'
  let E := e'.trans e
  have hn : rkG cs = 24 := by
    have := Fintype.card_congr E
    simp only [Fintype.card_fin] at this
    rw [this, S.n_eq hA hN]
  exact ⟨{ α := fun k => S.α (E k), mem := fun k => (S.mem _).1
           gram := fun k l => by rw [S.gram, hr.cartan]
           indep := S.indep.comp _ E.injective
           span := fun r hr' => by
             obtain ⟨c, hc⟩ := S.span r hr'
             exact ⟨c ∘ E, by rw [hc]; exact (Fintype.sum_equiv E _ _ fun k => rfl).symm⟩
           rk := hn }⟩

include h in
/-- **A unique glue code gives a unique lattice.** -/
theorem isIsom_of_uniq {L : ℕ} (hL : L ≠ 0) (hd : ∀ t ∈ cs, t.size ∣ L) (hu : Uniq L cs) {A B : AddSubgroup V24}
    (hA : GoodLatN A) (hB : GoodLatN B) {i : Fin 24} (hiA : rootClass A i) (hiB : rootClass B i)
    (hcs : (niemeier.get i).comps = cs.map GT.toComp) : IsIsom A B := by
  obtain ⟨F⟩ := exists_frm hA hiA hcs
  obtain ⟨F'⟩ := exists_frm hB hiB hcs
  obtain ⟨e₁, e₂, he₁, he₂, heq⟩ := exists_relab h hL hd hu (F.wc h hA) (F'.wc h hB)
  obtain ⟨f, hf, hfα⟩ := F.exists_isom F' e₁.symm e₂.symm (Relab.symm' he₁) (Relab.symm' he₂)
  -- `f` carries the vector with coordinates `u ∘ e₁` to the one with coordinates `u ∘ e₂`
  have hvec : ∀ {A' : AddSubgroup V24} (G : Frm A' cs) {e : Fin (rkG cs) ≃ Fin (rkG cs)},
      Relab (dOf cs) (dOf cs) e → ∀ u : Fin (rkG cs) → ℤ,
      G.vec (u ∘ e) = ∑ k, (Mi cs *ᵥ fun i => (u i : ℚ)) k • G.α (e.symm k) := by
    intro A' G e he u
    rw [Frm.vec]
    refine Fintype.sum_equiv e _ _ fun k => ?_
    rw [e.symm_apply_apply]
    congr 1
    simp only [mulVec, dotProduct, Function.comp_apply]
    exact Fintype.sum_equiv e _ _ fun j => by rw [Mi_comp h he]
  have hfv : ∀ u : Fin (rkG cs) → ℤ, f (F.vec (u ∘ e₁)) = F'.vec (u ∘ e₂) := fun u => by
    rw [hvec F he₁, hvec F' he₂, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hfα]
  refine ⟨f, hf, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨u, rfl⟩ := F.exists_vec h hA hx
    have hu' : (u ∘ e₁.symm) ∘ e₁ = u := by funext i; simp
    have h1 := (heq (u ∘ e₁.symm)).1 (by rw [hu']; exact hx)
    have h2 := hfv (u ∘ e₁.symm)
    rw [hu'] at h2
    show f (F.vec u) ∈ B
    rw [h2]; exact h1
  · intro hy
    obtain ⟨u, rfl⟩ := F'.exists_vec h hB hy
    have hu' : (u ∘ e₂.symm) ∘ e₂ = u := by funext i; simp
    have h1 := (heq (u ∘ e₂.symm)).2 (by rw [hu']; exact hy)
    have h2 := hfv (u ∘ e₂.symm)
    rw [hu'] at h2
    exact ⟨_, h1, h2⟩

end RH.NiemeierClasses.Glue

#print axioms RH.NiemeierClasses.Glue.WC.ext
#print axioms RH.NiemeierClasses.Glue.good_code
#print axioms RH.NiemeierClasses.Glue.closed_WC
#print axioms RH.NiemeierClasses.Glue.exists_relab
#print axioms RH.NiemeierClasses.Glue.Frm.wc
#print axioms RH.NiemeierClasses.Glue.exists_frm
#print axioms RH.NiemeierClasses.Glue.isIsom_of_uniq
