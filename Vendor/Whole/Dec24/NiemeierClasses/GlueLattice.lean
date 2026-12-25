import Vendor.Whole.Dec24.NiemeierClasses.DiagramRelab
import Vendor.Whole.Dec24.NiemeierClasses.GlueComp

/-!
# Weight coordinates: the glue code of an overlattice of a root lattice

Tom, 2026-12-25 (the Niemeier job, item 4, step 3). For a list `cs` of components with diagram `dOf cs` and Cartan matrix `C`,
a vector is given by its weight coordinates `u ∈ ℤⁿ` (`uₖ = ½ x · αₖ`), the root lattice is `Rt = C ℤⁿ`, and `½ x · y` is
`pr u v = u · C⁻¹ v`.

* `rep cs w`: the weight of a glue word (`GlueWords.lean`), one minuscule weight per component.
* `rep_add`, `rep_ip`, `rep_root`, `exists_match`, `exists_supp`: the words with `addW`, `ipW` are `ℤⁿ / Rt`.
* `exists_op`: the moves `opAct` come from diagram automorphisms.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses.Glue

open Matrix RH.WittRoots RH.WittRoots.Diagram

/-! ## Diagrams of a list of types -/

/-- The diagram of a type. -/
def compG : (t : GT) → Diagram t.rk
  | .A n => aDiag n
  | .D n => dDiag n
  | .E6 => eDiag 6
  | .E7 => eDiag 7
  | .E8 => eDiag 8

theorem compG_adj (t : GT) (i j : Fin t.rk) : (compG t).adj i j = t.adj i j := by
  rw [Bool.eq_iff_iff]
  cases t with
  | A n => exact (aDiag_adj (n := n) i j).trans (by simp [RA, GT.adj])
  | D n => exact (dDiag_adj (n := n) i j).trans (by simp [RD, GT.adj, GT.eD])
  | E6 => revert i j; decide
  | E7 => revert i j; decide
  | E8 => revert i j; decide

theorem compG_cartan (t : GT) (i j : Fin t.rk) : (compG t).cartan i j = t.cN i j := by
  simp only [Diagram.cartan, Matrix.of_apply, GT.cN, compG_adj, Fin.ext_iff]

def rkG : List GT → ℕ
  | [] => 0
  | t :: cs => t.rk + rkG cs

/-- The diagram of a list of types. -/
def dOf : (cs : List GT) → Diagram (rkG cs)
  | [] => emptyDiag
  | t :: cs => sumD (compG t) (dOf cs)

/-! ## One component -/

section Comp

variable {t : GT} (h : GT.CompNum t)

/-- The root lattice in weight coordinates. -/
def Rt {n : ℕ} (D : Diagram n) : AddSubgroup (Fin n → ℤ) := (Matrix.mulVecLin D.cartan).toAddMonoidHom.range

theorem mem_Rt {n : ℕ} {D : Diagram n} {u : Fin n → ℤ} : u ∈ Rt D ↔ ∃ c, D.cartan *ᵥ c = u := Iff.rfl

/-- The weight of a label. -/
def repC (t : GT) (a : ℕ) : Fin t.rk → ℤ := fun i => if a ≠ 0 ∧ i.val = t.node a then 1 else 0

theorem repC_zero : repC t 0 = 0 := by funext i; simp [repC]

include h

theorem mN_repC {a : ℕ} (ha : a < t.size) (i : Fin t.rk) :
    ∑ k : Fin t.rk, (t.mN i k : ℤ) * repC t a k = t.mv i a := by
  by_cases h0 : a = 0
  · subst h0; simp [repC, GT.mv]
  · have hn := h.node_lt a ha h0
    rw [Finset.sum_eq_single (⟨t.node a, hn⟩ : Fin t.rk)]
    · simp [repC, GT.mv, h0]
    · intro b _ hb
      have : b.val ≠ t.node a := fun h' => hb (Fin.ext h')
      simp [repC, this]
    · simp

theorem size_smul (u : Fin t.rk → ℤ) (i : Fin t.rk) :
    ∑ j : Fin t.rk, t.cN i j * ∑ k : Fin t.rk, (t.mN j k : ℤ) * u k = t.size * u i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ k : Fin t.rk, ∑ j : Fin t.rk, t.cN i j * ((t.mN j k : ℤ) * u k) =
      (if i = k then (t.size : ℤ) else 0) * u k := fun k => by
    rw [← h.inv i k, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp [this]

/-- A weight whose root coordinates are integers is in the root lattice. -/
theorem mem_Rt_of_dvd {u : Fin t.rk → ℤ} (hu : ∀ i : Fin t.rk, (t.size : ℤ) ∣ ∑ k : Fin t.rk, (t.mN i k : ℤ) * u k) :
    u ∈ Rt (compG t) := by
  choose c hc using hu
  refine ⟨c, funext fun i => ?_⟩
  have h1 := size_smul h u i
  have hs : (t.size : ℤ) ≠ 0 := by exact_mod_cast t.size_pos.ne'
  apply mul_left_cancel₀ hs
  rw [← h1]
  show (t.size : ℤ) * ∑ j, (compG t).cartan i j * c j = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [compG_cartan, hc]; ring

theorem repC_add {a b : ℕ} (ha : a < t.size) (hb : b < t.size) :
    repC t a + repC t b - repC t (t.add a b) ∈ Rt (compG t) := by
  refine mem_Rt_of_dvd h fun i => ?_
  have := h.add a ha b hb i
  rw [← mN_repC h ha, ← mN_repC h hb, ← mN_repC h (GT.add_lt ha hb), ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib] at this
  refine this.trans (dvd_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  simp only [Pi.add_apply, Pi.sub_apply]; ring

/-- **Every weight is congruent to a label.** -/
theorem exists_label (u : Fin t.rk → ℤ) : ∃ a < t.size, u - repC t a ∈ Rt (compG t) := by
  let X : AddSubgroup (Fin t.rk → ℤ) :=
    { carrier := {u | ∃ a < t.size, u - repC t a ∈ Rt (compG t)}
      zero_mem' := ⟨0, t.size_pos, by rw [repC_zero, sub_zero]; exact zero_mem _⟩
      add_mem' := by
        rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
        refine ⟨t.add a b, GT.add_lt ha hb, ?_⟩
        have := add_mem (add_mem hx hy) (repC_add h ha hb)
        convert this using 1; abel
      neg_mem' := by
        rintro x ⟨a, ha, hx⟩
        obtain ⟨b, hb, hab⟩ := h.neg a ha
        refine ⟨b, hb, ?_⟩
        have h1 := repC_add h ha hb
        rw [hab, repC_zero, sub_zero] at h1
        have := neg_mem (add_mem hx h1)
        convert this using 1; abel }
  have hs : ∀ k : Fin t.rk, Pi.single k (1 : ℤ) ∈ X := fun k => by
    obtain ⟨a, ha, hk⟩ := h.red k
    refine ⟨a, ha, mem_Rt_of_dvd h fun i => ?_⟩
    have := hk i
    rw [← mN_repC h ha] at this
    refine this.trans (dvd_of_eq ?_)
    simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
  have hu : u = ∑ k, u k • Pi.single k (1 : ℤ) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  have : u ∈ X := by rw [hu]; exact sum_mem fun k _ => X.zsmul_mem (hs k) _
  exact this

/-- The inverse Cartan matrix. -/
def MiC (t : GT) : Matrix (Fin t.rk) (Fin t.rk) ℚ := Matrix.of fun i k => (t.mN i k : ℚ) / t.size

theorem cartan_MiC : (compG t).cartan.map (Int.cast : ℤ → ℚ) * MiC t = 1 := by
  have hs : (t.size : ℚ) ≠ 0 := by exact_mod_cast t.size_pos.ne'
  ext i k
  have h1 := h.inv i k
  have h2 : ∑ j : Fin t.rk, (t.cN i j : ℚ) * (t.mN j k : ℚ) = if i = k then (t.size : ℚ) else 0 := by
    have := congrArg (Int.cast : ℤ → ℚ) h1
    push_cast at this
    exact this
  rw [Matrix.mul_apply, Matrix.one_apply]
  have : ∀ j, (compG t).cartan.map (Int.cast : ℤ → ℚ) i j * MiC t j k = (t.cN i j : ℚ) * (t.mN j k : ℚ) / t.size :=
    fun j => by rw [Matrix.map_apply, compG_cartan, MiC, Matrix.of_apply]; ring
  simp only [this, ← Finset.sum_div, h2]
  split_ifs <;> simp [hs]

theorem repC_ip {a b : ℕ} (ha : a < t.size) (hb : b < t.size) :
    ∑ i, ∑ k, (repC t a i : ℚ) * MiC t i k * (repC t b k : ℚ) = (t.ip a b : ℚ) / t.size := by
  have h1 : ∀ i : Fin t.rk, ∑ k, (repC t a i : ℚ) * MiC t i k * (repC t b k : ℚ) =
      (repC t a i : ℚ) * ((t.mv i b : ℤ) : ℚ) / t.size := fun i => by
    rw [← mN_repC h hb]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [MiC, Matrix.of_apply]; ring
  simp only [h1, ← Finset.sum_div]
  congr 1
  rw [h.ip a ha b hb]
  by_cases h0 : a = 0
  · subst h0; simp [repC_zero]
  · have hn := h.node_lt a ha h0
    rw [Finset.sum_eq_single (⟨t.node a, hn⟩ : Fin t.rk)]
    · by_cases hb0 : b = 0 <;> simp [repC, GT.mv, h0, hb0]
    · intro c _ hc
      have : c.val ≠ t.node a := fun h' => hc (Fin.ext h')
      simp [repC, this]
    · simp

/-- A nonzero label is not in the root lattice. -/
theorem repC_root {a : ℕ} (ha : a < t.size) (hr : repC t a ∈ Rt (compG t)) : a = 0 := by
  by_contra h0
  obtain ⟨i, hi⟩ := h.ne a ha h0
  apply hi
  obtain ⟨c, hc⟩ := hr
  -- `M C = size · 1`
  have hMC : MiC t * (compG t).cartan.map (Int.cast : ℤ → ℚ) = 1 := mul_eq_one_comm.1 (cartan_MiC h)
  have hs : (t.size : ℚ) ≠ 0 := by exact_mod_cast t.size_pos.ne'
  have h1 : MiC t *ᵥ (fun k => (repC t a k : ℚ)) = fun k => (c k : ℚ) := by
    have : (fun k => (repC t a k : ℚ)) = (compG t).cartan.map (Int.cast : ℤ → ℚ) *ᵥ fun k => (c k : ℚ) := by
      funext k
      rw [← hc]
      simp [Matrix.mulVec, dotProduct]
    rw [this, mulVec_mulVec, hMC, one_mulVec]
  have h2 : ((t.mv i a : ℤ) : ℚ) = t.size * c i := by
    have h3 := congrFun h1 i
    rw [← h3, ← mN_repC h ha]
    push_cast
    simp only [Matrix.mulVec, dotProduct, MiC, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by field_simp
  exact ⟨c i, by exact_mod_cast h2⟩

/-- **The label automorphisms are induced by diagram automorphisms.** -/
theorem exists_aut (k : ℕ) : ∃ e : Fin t.rk ≃ Fin t.rk, Relab (compG t) (compG t) e ∧
    ∀ a < t.size, t.aut k a < t.size ∧ repC t (t.aut k a) = repC t a ∘ e := by
  by_cases hk : k < 2
  · let f : Fin t.rk → Fin t.rk := fun i => ⟨t.autN k i, (h.aut_lt k hk i).1⟩
    have hf : Function.Involutive f := fun i => Fin.ext (h.aut_lt k hk i).2
    refine ⟨hf.toPerm, fun i j => ?_, fun a ha => ?_⟩
    · rw [compG_adj, compG_adj]
      exact h.aut_adj k hk i j
    · obtain ⟨h1, h2, h3⟩ := h.aut_node k hk a ha
      refine ⟨h1, funext fun i => ?_⟩
      show repC t (t.aut k a) i = repC t a (f i)
      by_cases h0 : a = 0
      · rw [h2.2 h0, h0]; simp [repC]
      · have hn := h.node_lt a ha h0
        have h4 : t.aut k a ≠ 0 := fun h' => h0 (h2.1 h')
        have h5 : i.val = t.node (t.aut k a) ↔ (f i).val = t.node a := by
          rw [h3 h0]
          constructor
          · intro h'
            show t.autN k i = _
            rw [h']; exact (h.aut_lt k hk ⟨_, hn⟩).2
          · intro h'
            rw [← h']; exact (h.aut_lt k hk i).2.symm
        simp only [repC, h0, h4, h5, ne_eq, not_false_eq_true, true_and]
  · refine ⟨Equiv.refl _, Relab.refl' _, fun a ha => ?_⟩
    have : t.aut k a = a := by
      unfold GT.aut
      rw [if_pos ha, if_neg (by omega), if_neg (by omega)]
    rw [this]
    exact ⟨ha, rfl⟩

end Comp

/-! ## Lists of components -/

section Lists

variable {t : GT} {cs : List GT}

/-- The first component and the others. -/
def lA (t : GT) (cs : List GT) : (Fin (rkG (t :: cs)) → ℤ) →+ (Fin t.rk → ℤ) where
  toFun u i := u (Fin.castAdd (rkG cs) i)
  map_zero' := rfl
  map_add' _ _ := rfl

def rA (t : GT) (cs : List GT) : (Fin (rkG (t :: cs)) → ℤ) →+ (Fin (rkG cs) → ℤ) where
  toFun u i := u (Fin.natAdd t.rk i)
  map_zero' := rfl
  map_add' _ _ := rfl

def app {t : GT} {cs : List GT} (x : Fin t.rk → ℤ) (y : Fin (rkG cs) → ℤ) : Fin (rkG (t :: cs)) → ℤ := Fin.append x y

@[simp] theorem lA_app (x : Fin t.rk → ℤ) (y : Fin (rkG cs) → ℤ) : lA t cs (app x y) = x :=
  funext fun i => Fin.append_left x y i

@[simp] theorem rA_app (x : Fin t.rk → ℤ) (y : Fin (rkG cs) → ℤ) : rA t cs (app x y) = y :=
  funext fun i => Fin.append_right x y i

theorem ext_app {u v : Fin (rkG (t :: cs)) → ℤ} (h1 : lA t cs u = lA t cs v) (h2 : rA t cs u = rA t cs v) : u = v := by
  funext i
  refine Fin.addCases (m := t.rk) (n := rkG cs) (fun x => ?_) (fun x => ?_) i
  · exact congrFun h1 x
  · exact congrFun h2 x

/-- The weight of a word. -/
def rep : (cs : List GT) → List ℕ → Fin (rkG cs) → ℤ
  | t :: cs, a :: w => app (repC t a) (rep cs w)
  | _, _ => 0

theorem mem_Rt_cons {u : Fin (rkG (t :: cs)) → ℤ} :
    u ∈ Rt (dOf (t :: cs)) ↔ lA t cs u ∈ Rt (compG t) ∧ rA t cs u ∈ Rt (dOf cs) := by
  have key : ∀ c : Fin (rkG (t :: cs)) → ℤ,
      lA t cs ((dOf (t :: cs)).cartan *ᵥ c) = (compG t).cartan *ᵥ lA t cs c ∧
      rA t cs ((dOf (t :: cs)).cartan *ᵥ c) = (dOf cs).cartan *ᵥ rA t cs c := by
    intro c
    constructor <;> funext i
    · show ∑ j : Fin (t.rk + rkG cs), (sumD (compG t) (dOf cs)).cartan (Fin.castAdd _ i) j * c j = _
      rw [Fin.sum_univ_add]
      simp only [cartan_sumD_ll, cartan_sumD_lr, zero_mul, Finset.sum_const_zero, add_zero]
      rfl
    · show ∑ j : Fin (t.rk + rkG cs), (sumD (compG t) (dOf cs)).cartan (Fin.natAdd _ i) j * c j = _
      rw [Fin.sum_univ_add]
      simp only [cartan_sumD_rr, cartan_sumD_rl, zero_mul, Finset.sum_const_zero, zero_add]
      rfl
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨⟨_, (key c).1.symm⟩, ⟨_, (key c).2.symm⟩⟩
  · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    refine ⟨app c d, ext_app ?_ ?_⟩
    · exact (key (app c d)).1.trans (by rw [lA_app]; exact hc)
    · exact (key (app c d)).2.trans (by rw [rA_app]; exact hd)

/-- Two diagonal blocks. -/
def blk {a b : ℕ} (M : Matrix (Fin a) (Fin a) ℚ) (N : Matrix (Fin b) (Fin b) ℚ) : Matrix (Fin (a + b)) (Fin (a + b)) ℚ :=
  fun i k => Fin.addCases (motive := fun _ => ℚ) (fun x => Fin.addCases (motive := fun _ => ℚ) (fun y => M x y) (fun _ => 0) k)
    (fun x => Fin.addCases (motive := fun _ => ℚ) (fun _ => 0) (fun y => N x y) k) i

section Blk

variable {a b : ℕ} (M : Matrix (Fin a) (Fin a) ℚ) (N : Matrix (Fin b) (Fin b) ℚ)

theorem blk_ll (x y : Fin a) : blk M N (Fin.castAdd b x) (Fin.castAdd b y) = M x y := by simp [blk]
theorem blk_lr (x : Fin a) (y : Fin b) : blk M N (Fin.castAdd b x) (Fin.natAdd a y) = 0 := by simp [blk]
theorem blk_rl (x : Fin b) (y : Fin a) : blk M N (Fin.natAdd a x) (Fin.castAdd b y) = 0 := by simp [blk]
theorem blk_rr (x y : Fin b) : blk M N (Fin.natAdd a x) (Fin.natAdd a y) = N x y := by simp [blk]

end Blk

/-- The inverse Cartan matrix of the list. -/
def Mi : (cs : List GT) → Matrix (Fin (rkG cs)) (Fin (rkG cs)) ℚ
  | [] => 1
  | t :: cs => blk (MiC t) (Mi cs)

theorem Mi_ll (x y : Fin t.rk) : Mi (t :: cs) (Fin.castAdd (rkG cs) x) (Fin.castAdd (rkG cs) y) = MiC t x y :=
  blk_ll _ _ x y

theorem Mi_lr (x : Fin t.rk) (y : Fin (rkG cs)) : Mi (t :: cs) (Fin.castAdd (rkG cs) x) (Fin.natAdd t.rk y) = 0 :=
  blk_lr _ _ x y

theorem Mi_rl (x : Fin (rkG cs)) (y : Fin t.rk) : Mi (t :: cs) (Fin.natAdd t.rk x) (Fin.castAdd (rkG cs) y) = 0 :=
  blk_rl _ _ x y

theorem Mi_rr (x y : Fin (rkG cs)) : Mi (t :: cs) (Fin.natAdd t.rk x) (Fin.natAdd t.rk y) = Mi cs x y :=
  blk_rr _ _ x y

/-- The Cartan matrix in `ℚ`. -/
def Cq (cs : List GT) : Matrix (Fin (rkG cs)) (Fin (rkG cs)) ℚ := (dOf cs).cartan.map (Int.cast : ℤ → ℚ)

/-- The product `½ x · y` in weight coordinates. -/
def pr (cs : List GT) (u v : Fin (rkG cs) → ℤ) : ℚ := ∑ i, ∑ k, (u i : ℚ) * Mi cs i k * (v k : ℚ)

theorem pr_cons (u v : Fin (rkG (t :: cs)) → ℤ) : pr (t :: cs) u v =
    ∑ i, ∑ k, (lA t cs u i : ℚ) * MiC t i k * (lA t cs v k : ℚ) + pr cs (rA t cs u) (rA t cs v) := by
  show ∑ i : Fin (t.rk + rkG cs), ∑ k : Fin (t.rk + rkG cs), (u i : ℚ) * Mi (t :: cs) i k * (v k : ℚ) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.sum_univ_add, Mi_ll, Mi_lr, Mi_rl, Mi_rr, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, zero_add]
  rfl

theorem Cq_Mi : ∀ {cs : List GT}, (∀ t ∈ cs, GT.CompNum t) → Cq cs * Mi cs = 1
  | [], _ => by ext i; exact i.elim0
  | t :: cs, h => by
    have h1 := cartan_MiC (h t List.mem_cons_self)
    have h2 := Cq_Mi (cs := cs) fun x hx => h x (List.mem_cons_of_mem _ hx)
    ext i k
    show ∑ j : Fin (t.rk + rkG cs), (((sumD (compG t) (dOf cs)).cartan i j : ℤ) : ℚ) * Mi (t :: cs) j k = _
    rw [Fin.sum_univ_add]
    refine Fin.addCases (m := t.rk) (n := rkG cs) (fun x => ?_) (fun x => ?_) i <;>
      refine Fin.addCases (m := t.rk) (n := rkG cs) (fun y => ?_) (fun y => ?_) k <;>
      simp only [cartan_sumD_ll, cartan_sumD_lr, cartan_sumD_rl, cartan_sumD_rr, Mi_ll, Mi_lr,
        Mi_rl, Mi_rr, mul_zero, zero_mul, Int.cast_zero, Finset.sum_const_zero, add_zero,
        zero_add]
    · refine (congrFun (congrFun h1 x) y).trans ?_
      by_cases hxy : x = y
      · subst hxy; exact (Matrix.one_apply_eq _).trans (Matrix.one_apply_eq _).symm
      · exact (Matrix.one_apply_ne hxy).trans
          (Matrix.one_apply_ne fun h' => hxy (Fin.castAdd_injective _ _ h')).symm
    · exact (Matrix.one_apply_ne (castAdd_ne_natAdd x y)).symm
    · exact (Matrix.one_apply_ne (castAdd_ne_natAdd y x).symm).symm
    · refine (congrFun (congrFun h2 x) y).trans ?_
      by_cases hxy : x = y
      · subst hxy; exact (Matrix.one_apply_eq _).trans (Matrix.one_apply_eq _).symm
      · exact (Matrix.one_apply_ne hxy).trans
          (Matrix.one_apply_ne fun h' => hxy (Fin.natAdd_injective _ _ h')).symm

/-! ### Words and weights -/

theorem rep_zero : ∀ cs : List GT, rep cs (zeroW cs) = 0
  | [] => rfl
  | t :: cs => ext_app
      ((lA_app _ _).trans (repC_zero.trans (map_zero _).symm))
      ((rA_app _ _).trans ((rep_zero cs).trans (map_zero _).symm))

theorem rep_add : ∀ {cs : List GT}, (∀ t ∈ cs, GT.CompNum t) → ∀ {u v : List ℕ}, Valid cs u → Valid cs v →
    rep cs u + rep cs v - rep cs (addW cs u v) ∈ Rt (dOf cs)
  | [], _, _, _, _, _ => ⟨0, funext fun i => i.elim0⟩
  | t :: cs, h, a :: u, b :: v, hu, hv => by
    refine mem_Rt_cons.2 ⟨?_, ?_⟩
    · simp only [map_sub, map_add, rep, addW, lA_app]
      exact repC_add (h t List.mem_cons_self) hu.1 hv.1
    · simp only [map_sub, map_add, rep, addW, rA_app]
      exact rep_add (fun x hx => h x (List.mem_cons_of_mem _ hx)) hu.2 hv.2
  | _ :: _, _, [], _, hu, _ => hu.elim
  | _ :: _, _, _ :: _, [], _, hv => hv.elim

theorem rep_ip {L : ℕ} (hL : L ≠ 0) : ∀ {cs : List GT}, (∀ t ∈ cs, GT.CompNum t) → (∀ t ∈ cs, t.size ∣ L) →
    ∀ {u v : List ℕ}, Valid cs u → Valid cs v → pr cs (rep cs u) (rep cs v) = (ipW L cs u v : ℚ) / L
  | [], _, _, _, _, _, _ => by
    have : IsEmpty (Fin (rkG [])) := inferInstanceAs (IsEmpty (Fin 0))
    simp [pr, ipW]
  | t :: cs, h, hd, a :: u, b :: v, hu, hv => by
    rw [pr_cons]
    simp only [rep, lA_app, rA_app]
    rw [repC_ip (h t List.mem_cons_self) hu.1 hv.1,
      rep_ip hL (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun x hx => hd x (List.mem_cons_of_mem _ hx)) hu.2 hv.2]
    obtain ⟨m, hm⟩ := hd t List.mem_cons_self
    have hs : (t.size : ℚ) ≠ 0 := by exact_mod_cast t.size_pos.ne'
    have hm0 : (m : ℚ) ≠ 0 := by
      rintro h'
      have : m = 0 := by exact_mod_cast h'
      exact hL (by rw [hm, this, mul_zero])
    have hdiv : L / t.size = m := by rw [hm, Nat.mul_div_cancel_left _ t.size_pos]
    simp only [ipW, hdiv]
    have hLq : (L : ℚ) = t.size * m := by exact_mod_cast hm
    push_cast
    rw [hLq]
    field_simp
  | _ :: _, _, _, [], _, hu, _ => hu.elim
  | _ :: _, _, _, _ :: _, [], _, hv => hv.elim

theorem rep_root : ∀ {cs : List GT}, (∀ t ∈ cs, GT.CompNum t) → ∀ {w : List ℕ}, Valid cs w → rep cs w ∈ Rt (dOf cs) →
    w = zeroW cs
  | [], _, _, hw, _ => hw
  | t :: cs, h, a :: w, hw, hr => by
    obtain ⟨h1, h2⟩ := mem_Rt_cons.1 hr
    simp only [rep, lA_app, rA_app] at h1 h2
    show a :: w = 0 :: zeroW cs
    rw [repC_root (h t List.mem_cons_self) hw.1 h1, rep_root (fun x hx => h x (List.mem_cons_of_mem _ hx)) hw.2 h2]
  | _ :: _, _, [], hw, _ => hw.elim

/-- The weights that are zero on the components marked in `S`. -/
def Qs : (cs : List GT) → List Bool → AddSubgroup (Fin (rkG cs) → ℤ)
  | t :: cs, s :: S => (if s then (lA t cs).ker else ⊤) ⊓ (Qs cs S).comap (rA t cs)
  | _, _ => ⊤

/-- **Reduction to a word, keeping the values on `S`.** -/
theorem exists_match : ∀ {cs : List GT}, (∀ t ∈ cs, GT.CompNum t) → ∀ {S : List Bool} {v : List ℕ},
    S.length = cs.length → Valid cs v → ∀ {u : Fin (rkG cs) → ℤ}, u - rep cs v ∈ Qs cs S →
    ∃ w, Match cs S v w ∧ u - rep cs w ∈ Rt (dOf cs)
  | [], _, _, _, _, _, _, _ => ⟨[], rfl, ⟨0, funext fun i => i.elim0⟩⟩
  | t :: cs, h, s :: S, a :: v, hl, hv, u, hu => by
    obtain ⟨hu1, hu2⟩ := hu
    have hu3 : rA t cs u - rep cs v ∈ Qs cs S := by
      have h' : rA t cs (u - rep (t :: cs) (a :: v)) ∈ Qs cs S := hu2
      simpa only [map_sub, rep, rA_app] using h'
    obtain ⟨w, hw, hwr⟩ := exists_match (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by simpa using hl) hv.2 hu3
    have key : ∃ b < t.size, (s = true → b = a) ∧ lA t cs u - repC t b ∈ Rt (compG t) := by
      by_cases hs : s = true
      · subst hs
        have h' : lA t cs (u - rep (t :: cs) (a :: v)) = 0 := by simpa using hu1
        simp only [map_sub, rep, lA_app] at h'
        exact ⟨a, hv.1, fun _ => rfl, by rw [h']; exact zero_mem _⟩
      · obtain ⟨b, hb, hb'⟩ := exists_label (h t List.mem_cons_self) (lA t cs u)
        exact ⟨b, hb, fun h' => absurd h' hs, hb'⟩
    obtain ⟨b, hb, hbs, hbr⟩ := key
    refine ⟨b :: w, ⟨hb, hbs, hw⟩, mem_Rt_cons.2 ⟨?_, ?_⟩⟩
    · simpa only [map_sub, rep, lA_app] using hbr
    · simpa only [map_sub, rep, rA_app] using hwr
  | _ :: _, _, [], _, hl, _, _, _ => by simp at hl
  | _ :: _, _, _ :: _, [], _, hv, _, _ => hv.elim

theorem Qs_none : ∀ {cs : List GT} (u : Fin (rkG cs) → ℤ), u ∈ Qs cs (noneS cs)
  | [], _ => trivial
  | t :: cs, u => ⟨by simp, Qs_none (cs := cs) (rA t cs u)⟩

/-- Every weight is congruent to a word. -/
theorem exists_word (h : ∀ t ∈ cs, GT.CompNum t) (u : Fin (rkG cs) → ℤ) :
    ∃ w, Valid cs w ∧ u - rep cs w ∈ Rt (dOf cs) := by
  obtain ⟨w, hw, hr⟩ := exists_match h (S := noneS cs) (v := zeroW cs) (by simp [noneS]) (valid_zero cs) (Qs_none (u - _))
  exact ⟨w, hw.valid, hr⟩

/-- **A weight orthogonal mod `ℤ` to all weights off `S` is congruent to a word supported on `S`.** -/
theorem exists_supp : ∀ {cs : List GT}, (∀ t ∈ cs, GT.CompNum t) → ∀ {S : List Bool}, S.length = cs.length →
    ∀ {s : Fin (rkG cs) → ℤ}, (∀ q ∈ Qs cs S, ∃ z : ℤ, pr cs q s = z) →
    ∃ w, Match cs (S.map not) (zeroW cs) w ∧ s - rep cs w ∈ Rt (dOf cs)
  | [], _, _, _, _, _ => ⟨[], rfl, ⟨0, funext fun i => i.elim0⟩⟩
  | t :: cs, h, b :: S, hl, s, hs => by
    have ht := h t List.mem_cons_self
    obtain ⟨w, hw, hwr⟩ := exists_supp (cs := cs) (S := S) (s := rA t cs s)
      (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by simpa using hl) fun q hq => by
        obtain ⟨z, hz⟩ := hs (app 0 q) ⟨by cases b <;> simp, by
          show rA t cs (app 0 q) ∈ Qs cs S
          rw [rA_app]; exact hq⟩
        refine ⟨z, ?_⟩
        rw [pr_cons, lA_app, rA_app] at hz
        simpa using hz
    have key : ∃ a < t.size, ((!b) = true → a = 0) ∧ lA t cs s - repC t a ∈ Rt (compG t) := by
      by_cases hb : b = true
      · obtain ⟨a, ha, har⟩ := exists_label ht (lA t cs s)
        exact ⟨a, ha, fun h' => by simp [hb] at h', har⟩
      · refine ⟨0, t.size_pos, fun _ => rfl, ?_⟩
        rw [repC_zero, sub_zero]
        refine mem_Rt_of_dvd ht fun i => ?_
        obtain ⟨z, hz⟩ := hs (app (Pi.single i 1) 0) ⟨by simp [hb], by
          show rA t cs (app _ 0) ∈ Qs cs S
          rw [rA_app]; exact zero_mem _⟩
        rw [pr_cons, lA_app, rA_app] at hz
        have h0 : pr cs 0 (rA t cs s) = 0 := by simp [pr]
        rw [h0, add_zero, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at hz
        have hsz : (t.size : ℚ) ≠ 0 := by exact_mod_cast t.size_pos.ne'
        refine ⟨z, ?_⟩
        have h2 : ((∑ k : Fin t.rk, (t.mN i k : ℤ) * lA t cs s k : ℤ) : ℚ) = t.size * z := by
          rw [← hz, Finset.mul_sum]
          push_cast
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Pi.single_eq_same, MiC, Matrix.of_apply]
          push_cast
          field_simp
        exact_mod_cast h2
    obtain ⟨a, ha, ha0, har⟩ := key
    refine ⟨a :: w, ⟨ha, ha0, hw⟩, mem_Rt_cons.2 ⟨?_, ?_⟩⟩
    · simpa only [map_sub, rep, lA_app] using har
    · simpa only [map_sub, rep, rA_app] using hwr
  | _ :: _, _, [], hl, _, _ => by simp at hl

/-! ### Automorphisms -/

theorem rep_nil_left {w : List ℕ} : rep [] w = 0 := by cases w <;> rfl

/-- **A move is a diagram automorphism.** -/
theorem exists_op : ∀ {cs : List GT}, (∀ t ∈ cs, GT.CompNum t) → ∀ j k : ℕ,
    ∃ e : Fin (rkG cs) ≃ Fin (rkG cs), Relab (dOf cs) (dOf cs) e ∧
      ∀ w, Valid cs w → Valid cs (opAct cs j k w) ∧ rep cs (opAct cs j k w) = rep cs w ∘ e
  | [], _, j, k => ⟨Equiv.refl _, Relab.refl' _, fun w hw => ⟨by cases j <;> exact hw, funext fun i => i.elim0⟩⟩
  | t :: cs, h, j + 1, k => by
    obtain ⟨e, he, hw⟩ := exists_op (cs := cs) (fun x hx => h x (List.mem_cons_of_mem _ hx)) j k
    refine ⟨sumEquiv (Equiv.refl _) e, Relab.sum (Relab.refl' _) he, fun w hv => ?_⟩
    match w, hv with
    | a :: w, hv =>
      obtain ⟨h1, h2⟩ := hw w hv.2
      refine ⟨⟨hv.1, h1⟩, ext_app ?_ ?_⟩
      · show lA t cs (app _ _) = _
        rw [lA_app]
        funext i
        show _ = app (repC t a) (rep cs w) (sumEquiv (Equiv.refl _) e (Fin.castAdd _ i))
        rw [sumEquiv_castAdd]
        exact (congrFun (lA_app (cs := cs) (repC t a) (rep cs w)) i).symm
      · show rA t cs (app _ _) = _
        rw [rA_app, h2]
        funext i
        show _ = app (repC t a) (rep cs w) (sumEquiv (Equiv.refl _) e (Fin.natAdd _ i))
        rw [sumEquiv_natAdd]
        exact (congrFun (rA_app (cs := cs) (repC t a) (rep cs w)) (e i)).symm
  | t :: cs, h, 0, k => by
    have ht := h t List.mem_cons_self
    by_cases hk : k = 2
    · subst hk
      match cs, h with
      | [], h =>
        refine ⟨Equiv.refl _, Relab.refl' _, fun w hv => ?_⟩
        match w, hv with
        | a :: w, hv => exact ⟨hv, rfl⟩
      | t' :: cs, h =>
        by_cases htt : t = t'
        · subst htt
          have r1 := Relab.symm' (relab_assoc (compG t) (compG t) (dOf cs))
          have r2 := Relab.sum (relab_comm (compG t) (compG t)) (Relab.refl' (dOf cs))
          have r3 := relab_assoc (compG t) (compG t) (dOf cs)
          refine ⟨_, (r1.trans r2).trans r3, fun w hv => ?_⟩
          match w, hv with
          | a :: b :: w, hv =>
            have e0 : opAct (t :: t :: cs) 0 2 (a :: b :: w) = b :: a :: w := by simp [opAct]
            rw [e0]
            refine ⟨⟨hv.2.1, hv.1, hv.2.2⟩, funext fun i => ?_⟩
            have v1 : ∀ (x : Fin t.rk) (p q : ℕ), rep (t :: t :: cs) (p :: q :: w)
                (Fin.castAdd (t.rk + rkG cs) x) = repC t p x := fun x p q =>
              congrFun (lA_app (cs := t :: cs) (repC t p) (rep (t :: cs) (q :: w))) x
            have v2 : ∀ (x : Fin t.rk) (p q : ℕ), rep (t :: t :: cs) (p :: q :: w)
                (Fin.natAdd t.rk (Fin.castAdd (rkG cs) x)) = repC t q x := fun x p q =>
              (congrFun (rA_app (cs := t :: cs) (repC t p) (rep (t :: cs) (q :: w))) _).trans
                (congrFun (lA_app (cs := cs) (repC t q) (rep cs w)) x)
            have v3 : ∀ (x : Fin (rkG cs)) (p q : ℕ), rep (t :: t :: cs) (p :: q :: w)
                (Fin.natAdd t.rk (Fin.natAdd t.rk x)) = rep cs w x := fun x p q =>
              (congrFun (rA_app (cs := t :: cs) (repC t p) (rep (t :: cs) (q :: w))) _).trans
                (congrFun (rA_app (cs := cs) (repC t q) (rep cs w)) x)
            have s1 : ∀ x : Fin t.rk, (assocE t.rk t.rk (rkG cs)).symm (Fin.castAdd (rkG cs) (Fin.castAdd t.rk x)) =
                Fin.castAdd (t.rk + rkG cs) x := fun x => by rw [Equiv.symm_apply_eq, assocE_1]
            have s2 : ∀ x : Fin t.rk, (assocE t.rk t.rk (rkG cs)).symm (Fin.castAdd (rkG cs) (Fin.natAdd t.rk x)) =
                Fin.natAdd t.rk (Fin.castAdd (rkG cs) x) := fun x => by rw [Equiv.symm_apply_eq, assocE_2]
            have s3 : ∀ x : Fin (rkG cs), (assocE t.rk t.rk (rkG cs)).symm (Fin.natAdd (t.rk + t.rk) x) =
                Fin.natAdd t.rk (Fin.natAdd t.rk x) := fun x => by rw [Equiv.symm_apply_eq, assocE_3]
            rcases cases3 (a := t.rk) (b := t.rk) (c := rkG cs) i with ⟨x, rfl⟩ | ⟨x, rfl⟩ | ⟨x, rfl⟩
            · have ha : (assocE t.rk t.rk (rkG cs)).symm (sumEquiv finAddFlip (Equiv.refl _)
                  (assocE t.rk t.rk (rkG cs) (Fin.castAdd _ x))) =
                  Fin.natAdd t.rk (Fin.castAdd (rkG cs) x) := by
                rw [assocE_1, sumEquiv_castAdd, finAddFlip_apply_castAdd, s2]
              exact (v1 x _ _).trans ((congrArg (rep (t :: t :: cs) (a :: b :: w)) ha).trans (v2 x _ _)).symm
            · have ha : (assocE t.rk t.rk (rkG cs)).symm (sumEquiv finAddFlip (Equiv.refl _)
                  (assocE t.rk t.rk (rkG cs) (Fin.natAdd _ (Fin.castAdd _ x)))) =
                  Fin.castAdd (t.rk + rkG cs) x := by
                rw [assocE_2, sumEquiv_castAdd, finAddFlip_apply_natAdd, s1]
              exact (v2 x _ _).trans ((congrArg (rep (t :: t :: cs) (a :: b :: w)) ha).trans (v1 x _ _)).symm
            · have ha : (assocE t.rk t.rk (rkG cs)).symm (sumEquiv finAddFlip (Equiv.refl _)
                  (assocE t.rk t.rk (rkG cs) (Fin.natAdd _ (Fin.natAdd _ x)))) =
                  Fin.natAdd t.rk (Fin.natAdd t.rk x) := by
                rw [assocE_3, sumEquiv_natAdd, Equiv.refl_apply, s3]
              exact (v3 x _ _).trans ((congrArg (rep (t :: t :: cs) (a :: b :: w)) ha).trans (v3 x _ _)).symm
        · refine ⟨Equiv.refl _, Relab.refl' _, fun w hv => ?_⟩
          match w, hv with
          | a :: b :: w, hv =>
            have e0 : opAct (t :: t' :: cs) 0 2 (a :: b :: w) = a :: b :: w := by simp [opAct, htt]
            rw [e0]; exact ⟨hv, rfl⟩
    · obtain ⟨e, he, hw⟩ := exists_aut ht k
      refine ⟨sumEquiv e (Equiv.refl _), Relab.sum he (Relab.refl' _), fun w hv => ?_⟩
      match w, hv with
      | a :: w, hv =>
        have e0 : opAct (t :: cs) 0 k (a :: w) = t.aut k a :: w := by simp [opAct, hk]
        rw [e0]
        obtain ⟨h1, h2⟩ := hw a hv.1
        refine ⟨⟨h1, hv.2⟩, ext_app ?_ ?_⟩
        · show lA t cs (app _ _) = _
          rw [lA_app, h2]
          funext i
          show _ = app (repC t a) (rep cs w) (sumEquiv e (Equiv.refl _) (Fin.castAdd _ i))
          rw [sumEquiv_castAdd]
          exact (congrFun (lA_app (cs := cs) (repC t a) (rep cs w)) (e i)).symm
        · show rA t cs (app _ _) = _
          rw [rA_app]
          funext i
          show _ = app (repC t a) (rep cs w) (sumEquiv e (Equiv.refl _) (Fin.natAdd _ i))
          rw [sumEquiv_natAdd]
          exact (congrFun (rA_app (cs := cs) (repC t a) (rep cs w)) i).symm

end Lists

end RH.NiemeierClasses.Glue

#print axioms RH.NiemeierClasses.Glue.exists_label
#print axioms RH.NiemeierClasses.Glue.repC_root
#print axioms RH.NiemeierClasses.Glue.exists_aut
#print axioms RH.NiemeierClasses.Glue.Cq_Mi
#print axioms RH.NiemeierClasses.Glue.rep_add
#print axioms RH.NiemeierClasses.Glue.rep_ip
#print axioms RH.NiemeierClasses.Glue.rep_root
#print axioms RH.NiemeierClasses.Glue.exists_match
#print axioms RH.NiemeierClasses.Glue.exists_supp
#print axioms RH.NiemeierClasses.Glue.exists_op
