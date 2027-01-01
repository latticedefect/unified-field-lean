import Vendor.Whole.Jan01.CrystalStep.Config
import Vendor.Whole.Jan01.CrystalStep.Modes
import Vendor.Whole.Jan01.CrystalStep.HaarMoving

/-!
# The cost of the closed chain to second order

* `FM`: the matrices whose squares add up to the cost of the chain, and four numbers that fix the axes at the first layer, as functions of the entries of the fields. `SS_sq`: they do.
* `FM_strict`, **`LFM_io`**: their first derivatives at the flux, in the eight colours.
* **`sum_LFM`**: half the sum of the squares of those is the quadratic form `qC` of `Modes.lean`, colour by colour. `LFM_inj`: it has no flat direction.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open StatementsV3 Real Filter Topology
open scoped ComplexConjugate

/-! ## Products of matrices as functions of their entries -/

def mu (X Y : FF) : FF := fun a b => ∑ k, X a k * Y k b
def hh (X : FF) : FF := fun a b => conj (X b a)
def Ae (i : Fin 4) : FF := ent (Ar i)
/-- Conjugation by a relative link. -/
def tm (i : Fin 4) (X : FF) : FF := mu (mu (Ae i) X) (hh (Ae i))

theorem en_mul (g h : SUN 3) : en3 (g * h) = mu (en3 g) (en3 h) := by funext a b; show ((g : M3) * (h : M3)) a b = _; rw [Matrix.mul_apply]; rfl
theorem en_inv (g : SUN 3) : en3 g⁻¹ = hh (en3 g) := rfl
theorem ent_eq (g : SUN 3) : ent g = en3 g := rfl
theorem en_ta (i : Fin 4) (g : SUN 3) : en3 (ta i g) = tm i (en3 g) := by unfold ta; rw [en_mul, en_mul, en_inv]; rfl

theorem mu_one (X : FF) : mu X one3 = X := by funext a b; simp [mu, one3]
theorem one_mu (X : FF) : mu one3 X = X := by funext a b; simp [mu, one3]
theorem hh_one : hh one3 = one3 := by funext a b; unfold hh one3; by_cases h : a = b <;> simp [h, eq_comm]
theorem tm_one (i : Fin 4) : tm i one3 = one3 := by rw [← en3_one, ← en_ta, ta_one]

theorem tm_io (i : Fin 4) (ξ : Col) : tm i (io ξ) = io fun c => al i c * ξ c := by
  have h := Ar_io i ξ
  funext a b
  have h1 := congrFun (congrFun h a) b
  rw [Matrix.mul_apply] at h1
  simp only [Matrix.mul_apply] at h1
  exact h1

theorem hh_io (ξ : Col) : hh (io ξ) = -io ξ := by
  have hc := om_conj
  have hs := om_sum
  rw [io_apply]
  funext a b
  show conj (ioF ξ b a) = -ioF ξ a b
  fin_cases a <;> fin_cases b <;> simp [ioF, hc] <;> grind

/-! ### Smooth, and derivatives along a line -/

section smooth

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cd_mu {f g : E → FF} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) : ContDiff ℝ 1 fun x => mu (f x) (g x) := by
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  exact ContDiff.sum fun k _ => (contDiff_pi.1 (contDiff_pi.1 hf a) k).mul (contDiff_pi.1 (contDiff_pi.1 hg k) b)
theorem cd_hh {f : E → FF} (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 fun x => hh (f x) := by
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  exact Complex.conjCLE.contDiff.comp (contDiff_pi.1 (contDiff_pi.1 hf b) a)
theorem cd_tm (i : Fin 4) {f : E → FF} (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 fun x => tm i (f x) := cd_mu (cd_mu contDiff_const hf) contDiff_const

theorem ld_mu {f g : ℝ → FF} {f' g' : FF} (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0) (f0 : f 0 = one3) (g0 : g 0 = one3) : HasDerivAt (fun s => mu (f s) (g s)) (f' + g') 0 := by
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hasDerivAt_pi.1 (hasDerivAt_pi.1 hf a) k).mul (hasDerivAt_pi.1 (hasDerivAt_pi.1 hg k) b)
  have e : ∑ k, (f' a k * g 0 k b + f 0 a k * g' k b) = (f' + g') a b := by
    rw [f0, g0, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (congrFun (congrFun (mu_one f') a) b) (congrFun (congrFun (one_mu g') a) b)
  rw [← e]; exact h
theorem ld_hh {f : ℝ → FF} {f' : FF} (hf : HasDerivAt f f' 0) : HasDerivAt (fun s => hh (f s)) (hh f') 0 :=
  hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => (hasDerivAt_pi.1 (hasDerivAt_pi.1 hf b) a).star
theorem ld_tm (i : Fin 4) {f : ℝ → FF} {f' : FF} (hf : HasDerivAt f f' 0) : HasDerivAt (fun s => tm i (f s)) (tm i f') 0 := by
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_
  show HasDerivAt (fun s => ∑ k, (∑ l, Ae i a l * f s l k) * hh (Ae i) k b) (∑ k, (∑ l, Ae i a l * f' l k) * hh (Ae i) k b) 0
  exact HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (HasDerivAt.fun_sum (u := Finset.univ) fun l _ => (hasDerivAt_pi.1 (hasDerivAt_pi.1 hf l) k).const_mul (Ae i a l)).mul_const (hh (Ae i) k b)

end smooth

/-! ## The chain -/

variable {m : ℕ}

/-- The entries of a layer with `1` in front. -/
def exM (X : Fin 3 → FF) : Fin 4 → FF := Fin.cons one3 X
/-- What a face opens by. -/
def fcM (X Y : Fin 3 → FF) (i j : Fin 4) : FF := mu (exM X i) (tm i (exM Y j)) - mu (exM X j) (tm j (exM Y i))
/-- A layer in other axes. -/
def gaM (C : FF) (X : Fin 3 → FF) : Fin 3 → FF := fun j => mu (mu C (X j)) (hh (tm j.succ C))

def xM (M : Kap m → FF) (t : Fin (m + 1)) : Fin 3 → FF := fun j => M (Sum.inr (Sum.inl t, j))
def yM (M : Kap m → FF) (t : Fin (m + 1)) : Fin 3 → FF := fun j => M (Sum.inr (Sum.inr t, j))
def nM (M : Kap m → FF) : Fin (m + 1) → Fin 3 → FF := Fin.snoc (Fin.tail (xM M)) (gaM (M (Sum.inl ())) (xM M 0))

/-- The faces, with their entries; and the four colours. -/
abbrev Idx (m : ℕ) := (Fin (m + 1) × Fin 2 × (Fin 4 × Fin 4) × (Fin 3 × Fin 3)) ⊕ Fin 4

/-- The coordinate of the axes at a layer, colour by colour. -/
def axF (X : Fin 3 → FF) (c : Fin 4) : ℂ := lg c fun j => pr (X j - one3) c

/-- **What the cost is the sum of the squares of, and what fixes the axes.** -/
def FM (M : Kap m → FF) : Idx m → ℂ := Sum.elim
  (fun q => if q.2.2.1.1 < q.2.2.1.2 then fcM ((![xM M, nM M] : Fin 2 → Fin (m + 1) → Fin 3 → FF) q.2.1 q.1) (yM M q.1) q.2.2.1.1 q.2.2.1.2 q.2.2.2.1 q.2.2.2.2 else 0)
  fun c => axF (xM M 0) c

theorem enK_ex (u : Q3) (i : Fin 4) : en3 (ex u i) = exM (fun j => en3 (u j)) i := by
  refine Fin.cases ?_ (fun j => rfl) i
  show en3 1 = one3; exact en3_one

theorem fc_eq (u v : Q3) (i j : Fin 4) : fc u v i j = fcM (fun k => en3 (u k)) (fun k => en3 (v k)) i j := by
  unfold fc fcM; rw [ent_eq, ent_eq, en_mul, en_mul, en_ta, en_ta, enK_ex, enK_ex, enK_ex, enK_ex]

theorem nM_eq (w : Cfg m) (t : Fin (m + 1)) : nM (enK w) t = fun k => en3 (nx 0 w t k) := by
  unfold nM nx
  refine Fin.lastCases ?_ (fun i => ?_) t
  · rw [Fin.snoc_last, Fin.snoc_last, trn_zero]
    funext k
    show mu (mu (en3 (cc w)) (en3 (cX w 0 k))) (hh (tm k.succ (en3 (cc w)))) = en3 (cc w * cX w 0 k * (ta k.succ (cc w))⁻¹)
    rw [en_mul, en_mul, en_inv, en_ta]
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; rfl

theorem sQ_eq (u v : Q3) : sQ u v = 1 / 2 * ∑ p : Fin 4 × Fin 4, ∑ q : Fin 3 × Fin 3, ‖if p.1 < p.2 then fcM (fun k => en3 (u k)) (fun k => en3 (v k)) p.1 p.2 q.1 q.2 else 0‖ ^ 2 := by
  unfold sQ
  rw [Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp only [h, if_true, fc_eq]; unfold nsq; rw [Fintype.sum_prod_type]
  · simp only [h, if_false]; simp

/-- **The cost, and the axes, as a sum of squares.** -/
theorem SS_sq (w : Cfg m) : SS 0 w + 1 / 2 * ∑ c, ‖axF (fun j => en3 (cX w 0 j)) c‖ ^ 2 = 1 / 2 * ∑ k, ‖FM (enK w) k‖ ^ 2 := by
  rw [Fintype.sum_sum_type, mul_add]
  congr 1
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  unfold SS
  refine Finset.sum_congr rfl fun t _ => ?_
  have s := fun F : (Fin 4 × Fin 4) × (Fin 3 × Fin 3) → ℝ => Fintype.sum_prod_type F
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, mul_add, sQ_eq, sQ_eq, s, s]
  refine congrArg₂ (· + ·) rfl (congrArg (fun x : ℝ => 1 / 2 * x) (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_))
  show _ = ‖if p.1 < p.2 then fcM (nM (enK w) t) (yM (enK w) t) p.1 p.2 q.1 q.2 else 0‖ ^ 2
  rw [nM_eq]; rfl

/-! ### First derivatives -/

theorem cd_coord (k : Kap m) : ContDiff ℝ 1 fun M : Kap m → FF => M k := contDiff_apply ℝ FF k

theorem cd_lg (c : Fin 4) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → T3} (hf : ContDiff ℝ 1 f) : ContDiff ℝ 1 fun x => lg c (f x) := by
  unfold lg
  exact ((ContDiff.sum fun j _ => contDiff_const.mul (contDiff_pi.1 hf j)).neg).div_const _

theorem cd_exM {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : E → Fin 3 → FF} (hX : ∀ j, ContDiff ℝ 1 fun x => X x j) (i : Fin 4) : ContDiff ℝ 1 fun x => exM (X x) i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact contDiff_const
  · exact hX j

theorem cd_axF {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : E → Fin 3 → FF} (hX : ∀ j, ContDiff ℝ 1 fun x => X x j) (c : Fin 4) : ContDiff ℝ 1 fun x => axF (X x) c := by
  unfold axF
  refine cd_lg c (contDiff_pi.2 fun j => ?_)
  exact contDiff_pi.1 (pr.contDiff.comp ((hX j).sub contDiff_const)) c

theorem cd_gaM {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : E → FF} {X : E → Fin 3 → FF} (hC : ContDiff ℝ 1 C) (hX : ∀ j, ContDiff ℝ 1 fun x => X x j) (j : Fin 3) :
    ContDiff ℝ 1 fun x => gaM (C x) (X x) j := cd_mu (cd_mu hC (hX j)) (cd_hh (cd_tm _ hC))

theorem cd_FM : ContDiff ℝ 1 (FM (m := m)) := by
  have hx : ∀ t j, ContDiff ℝ 1 fun M : Kap m → FF => xM M t j := fun t j => cd_coord _
  have hy : ∀ t j, ContDiff ℝ 1 fun M : Kap m → FF => yM M t j := fun t j => cd_coord _
  have hn : ∀ t j, ContDiff ℝ 1 fun M : Kap m → FF => nM M t j := fun t j => by
    unfold nM
    refine Fin.lastCases ?_ (fun i => ?_) t
    · simp only [Fin.snoc_last]; exact cd_gaM (cd_coord _) (hx 0) j
    · simp only [Fin.snoc_castSucc]; exact hx i.succ j
  have hf : ∀ {X Y : (Kap m → FF) → Fin 3 → FF}, (∀ j, ContDiff ℝ 1 fun M => X M j) → (∀ j, ContDiff ℝ 1 fun M => Y M j) → ∀ i j a b, ContDiff ℝ 1 fun M => fcM (X M) (Y M) i j a b := fun hX hY i j a b => by
    have h := (cd_mu (cd_exM hX i) (cd_tm i (cd_exM hY j))).sub (cd_mu (cd_exM hX j) (cd_tm j (cd_exM hY i)))
    exact contDiff_pi.1 (contDiff_pi.1 h a) b
  refine contDiff_pi.2 fun k => ?_
  rcases k with ⟨t, s, ⟨i, j⟩, a, b⟩ | c
  · show ContDiff ℝ 1 fun M => if i < j then fcM ((![xM M, nM M] : Fin 2 → Fin (m + 1) → Fin 3 → FF) s t) (yM M t) i j a b else 0
    by_cases h : i < j
    · simp only [h, if_true]
      fin_cases s
      · exact hf (hx t) (hy t) i j a b
      · exact hf (hn t) (hy t) i j a b
    · simp only [h, if_false]; exact contDiff_const
  · exact cd_axF (hx 0) c

/-- Their derivative at the flux. -/
def LFM : (Kap m → FF) →L[ℝ] (Idx m → ℂ) := fderiv ℝ FM fun _ => one3

theorem FM_strict : HasStrictFDerivAt (FM (m := m)) LFM fun _ => one3 := cd_FM.contDiffAt.hasStrictFDerivAt one_ne_zero

theorem FM_zero : FM (m := m) (fun _ => one3) = 0 := by
  have h := SS_sq (1 : Cfg m)
  have e : enK (1 : Cfg m) = fun _ => one3 := funext fun _ => en3_one
  have hX : cX (1 : Cfg m) 0 = 1 := rfl
  have hs : SS 0 (1 : Cfg m) = 0 := by
    have h1 : sQ 1 1 = 0 := by
      have e1 : ∀ i, ex 1 i = 1 := fun i => by refine Fin.cases rfl (fun j => rfl) i
      unfold sQ fc; simp [e1, ta_one, nsq]
    have h2 : ∀ t, nx 0 (1 : Cfg m) t = 1 := fun t => by
      unfold nx
      refine Fin.lastCases ?_ (fun i => ?_) t
      · rw [Fin.snoc_last, trn_zero]; exact ga_one 1
      · rw [Fin.snoc_castSucc]; rfl
    unfold SS
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [h2, show cX (1 : Cfg m) t = 1 from rfl, show cY (1 : Cfg m) t = 1 from rfl, h1, add_zero]
  have ha : ∀ c, axF (fun j => en3 ((1 : Q3) j)) c = 0 := fun c => by
    unfold axF
    have : (fun j : Fin 3 => pr (en3 ((1 : Q3) j) - one3) c) = 0 := funext fun j => by rw [show en3 ((1 : Q3) j) = one3 from en3_one, sub_self, map_zero]; rfl
    rw [this]; simp [lg]
  rw [hs, hX, e] at h
  simp only [ha, norm_zero] at h
  have h2 : (0 : ℝ) + 1 / 2 * ∑ _c : Fin 4, (0 : ℝ) ^ 2 = 0 := by simp
  rw [h2] at h
  have h1 : ∑ k, ‖FM (m := m) (fun _ => one3) k‖ ^ 2 = 0 := by linarith
  funext k
  have := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h1 k (Finset.mem_univ k)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- The colours of the chain: the closing change of axes, and the layers. -/
def gC (ξ : Kap m → Col) (c : Fin 4) : ℂ := ξ (Sum.inl ()) c
def wC (ξ : Kap m → Col) (c : Fin 4) : Fin (m + 1) ⊕ Fin (m + 1) → T3 := fun b j => ξ (Sum.inr (b, j)) c

/-- The derivative of a face, in the colours. -/
def dfc (x y : Fin 4 → T3) (i j c : Fin 4) : ℂ := ez (x c) i - ez (x c) j + al i c * ez (y c) j - al j c * ez (y c) i

/-- **The first derivatives at the flux, in the eight colours.** -/
theorem LFM_io (ξ : Kap m → Col) : LFM (fun k => io (ξ k)) = Sum.elim
    (fun q => if q.2.2.1.1 < q.2.2.1.2 then io (dfc ((![fun c => wC ξ c (Sum.inl q.1), fun c => nxt c (gC ξ c) (fun t => wC ξ c (Sum.inl t)) q.1] : Fin 2 → Fin 4 → T3) q.2.1)
      (fun c => wC ξ c (Sum.inr q.1)) q.2.2.1.1 q.2.2.1.2) q.2.2.2.1 q.2.2.2.2 else 0) fun c => lg c (wC ξ c (Sum.inl 0)) := by
  -- along a line
  have hl : ∀ k, HasDerivAt (fun s : ℝ => one3 + s • io (ξ k)) (io (ξ k)) 0 := fun k => by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (io (ξ k))).const_add one3
    simpa using this
  have h0 : ∀ k, one3 + (0 : ℝ) • io (ξ k) = one3 := fun k => by rw [zero_smul, add_zero]
  have hline : HasDerivAt (fun s : ℝ => FM fun k => one3 + s • io (ξ k)) (LFM fun k => io (ξ k)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (fun k => one3 + s • io (ξ k) : Kap m → FF)) (fun k => io (ξ k)) 0 := hasDerivAt_pi.2 hl
    have h2 : HasFDerivAt (FM (m := m)) LFM ((fun s : ℝ => (fun k => one3 + s • io (ξ k) : Kap m → FF)) 0) := by
      have : (fun s : ℝ => (fun k => one3 + s • io (ξ k) : Kap m → FF)) 0 = fun _ => one3 := funext h0
      rw [this]; exact FM_strict.hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  -- one face
  have face : ∀ {X Y : ℝ → Fin 3 → FF} {x y : Fin 4 → T3}, (∀ j, HasDerivAt (fun s => X s j) (io fun c => x c j) 0) → (∀ j, X 0 j = one3) → (∀ j, HasDerivAt (fun s => Y s j) (io fun c => y c j) 0) → (∀ j, Y 0 j = one3) →
      ∀ i j, HasDerivAt (fun s => fcM (X s) (Y s) i j) (io (dfc x y i j)) 0 := fun {X Y x y} hX hX0 hY hY0 i j => by
    have ex1 : ∀ {Z : ℝ → Fin 3 → FF} {z : Fin 4 → T3}, (∀ j, HasDerivAt (fun s => Z s j) (io fun c => z c j) 0) → (∀ j, Z 0 j = one3) → ∀ i, HasDerivAt (fun s => exM (Z s) i) (io fun c => ez (z c) i) 0 ∧ exM (Z 0) i = one3 := fun {Z z} hZ hZ0 i => by
      refine Fin.cases ⟨?_, rfl⟩ (fun j => ⟨hZ j, hZ0 j⟩) i
      have : (fun c : Fin 4 => ez (z c) 0) = 0 := rfl
      rw [this, map_zero]; exact hasDerivAt_const _ _
    have p : ∀ i j, HasDerivAt (fun s => mu (exM (X s) i) (tm i (exM (Y s) j))) (io (fun c => ez (x c) i) + io fun c => al i c * ez (y c) j) 0 := fun i j => by
      have h := ld_mu (ex1 hX hX0 i).1 (ld_tm i (ex1 hY hY0 j).1) (ex1 hX hX0 i).2 (by rw [(ex1 hY hY0 j).2, tm_one])
      rwa [tm_io] at h
    have h := (p i j).sub (p j i)
    have e : io (fun c => ez (x c) i) + io (fun c => al i c * ez (y c) j) - (io (fun c => ez (x c) j) + io fun c => al j c * ez (y c) i) = io (dfc x y i j) := by
      rw [← map_add, ← map_add, ← map_sub]; congr 1; funext c; simp only [Pi.sub_apply, Pi.add_apply]; unfold dfc; ring
    rw [e] at h; exact h
  set Ms : ℝ → Kap m → FF := fun s k => one3 + s • io (ξ k) with hMs
  have hx : ∀ t j, HasDerivAt (fun s => xM (Ms s) t j) (io fun c => wC ξ c (Sum.inl t) j) 0 := fun t j => hl _
  have hy : ∀ t j, HasDerivAt (fun s => yM (Ms s) t j) (io fun c => wC ξ c (Sum.inr t) j) 0 := fun t j => hl _
  have hx0 : ∀ t j, xM (Ms 0) t j = one3 := fun t j => h0 _
  have hy0 : ∀ t j, yM (Ms 0) t j = one3 := fun t j => h0 _
  have hg : ∀ j, HasDerivAt (fun s => gaM (Ms s (Sum.inl ())) (xM (Ms s) 0) j) (io fun c => wC ξ c (Sum.inl 0) j + (1 - al j.succ c) * gC ξ c) 0 ∧ gaM (Ms 0 (Sum.inl ())) (xM (Ms 0) 0) j = one3 := fun j => by
    have h1 := ld_mu (hl (Sum.inl ())) (hx 0 j) (h0 _) (hx0 0 j)
    have e1 : mu (one3 + (0 : ℝ) • io (ξ (Sum.inl ()))) (xM (Ms 0) 0 j) = one3 := by rw [h0, hx0, mu_one]
    have h2 := ld_hh (ld_tm j.succ (hl (Sum.inl ())))
    have e2 : hh (tm j.succ (one3 + (0 : ℝ) • io (ξ (Sum.inl ())))) = one3 := by rw [h0, tm_one, hh_one]
    have h3 := ld_mu h1 h2 e1 e2
    rw [tm_io, hh_io, ← map_add, ← map_neg, ← map_add] at h3
    refine ⟨?_, by show mu _ _ = one3; rw [e1, e2, mu_one]⟩
    have e3 : (ξ (Sum.inl ()) + fun c => wC ξ c (Sum.inl 0) j) + -(fun c => al j.succ c * ξ (Sum.inl ()) c) = fun c => wC ξ c (Sum.inl 0) j + (1 - al j.succ c) * gC ξ c := by
      funext c
      show ξ (Sum.inl ()) c + wC ξ c (Sum.inl 0) j + -(al j.succ c * ξ (Sum.inl ()) c) = wC ξ c (Sum.inl 0) j + (1 - al j.succ c) * ξ (Sum.inl ()) c
      ring
    rw [e3] at h3
    exact h3
  have hn : ∀ t j, HasDerivAt (fun s => nM (Ms s) t j) (io fun c => nxt c (gC ξ c) (fun t => wC ξ c (Sum.inl t)) t j) 0 ∧ nM (Ms 0) t j = one3 := fun t j => by
    unfold nM nxt
    refine Fin.lastCases ?_ (fun i => ?_) t
    · simp only [Fin.snoc_last]; exact hg j
    · simp only [Fin.snoc_castSucc]; exact ⟨hx i.succ j, hx0 i.succ j⟩
  refine hline.unique (hasDerivAt_pi.2 fun k => ?_)
  rcases k with ⟨t, s, ⟨i, j⟩, a, b⟩ | c
  · show HasDerivAt (fun r => if i < j then fcM ((![xM (Ms r), nM (Ms r)] : Fin 2 → Fin (m + 1) → Fin 3 → FF) s t) (yM (Ms r) t) i j a b else 0) (if i < j then io (dfc ((![fun c => wC ξ c (Sum.inl t),
      fun c => nxt c (gC ξ c) (fun t => wC ξ c (Sum.inl t)) t] : Fin 2 → Fin 4 → T3) s) (fun c => wC ξ c (Sum.inr t)) i j) a b else 0) 0
    by_cases h : i < j
    · simp only [h, if_true]
      fin_cases s
      · exact hasDerivAt_pi.1 (hasDerivAt_pi.1 (face (hx t) (hx0 t) (hy t) (hy0 t) i j) a) b
      · exact hasDerivAt_pi.1 (hasDerivAt_pi.1 (face (fun j => (hn t j).1) (fun j => (hn t j).2) (hy t) (hy0 t) i j) a) b
    · simp only [h, if_false]; exact hasDerivAt_const _ _
  · show HasDerivAt (fun r => axF (xM (Ms r) 0) c) (lg c (wC ξ c (Sum.inl 0))) 0
    unfold axF
    have h1 : ∀ j, HasDerivAt (fun r => pr (xM (Ms r) 0 j - one3) c) (wC ξ c (Sum.inl 0) j) 0 := fun j => by
      have h2 := (pr.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((hx 0 j).sub_const one3))
      rw [pr_io] at h2
      exact hasDerivAt_pi.1 h2 c
    unfold lg
    exact ((HasDerivAt.fun_sum fun j _ => (h1 j).const_mul _).neg).div_const _

/-- **Half the sum of their squares is the form of the four colours.** -/
theorem sum_LFM (ξ : Kap m → Col) : 1 / 2 * ∑ k, ‖LFM (fun k => io (ξ k)) k‖ ^ 2 = ∑ c, qC c (gC ξ c) (wC ξ c) := by
  have one : ∀ x y : Fin 4 → T3, ∑ p : Fin 4 × Fin 4, ∑ q : Fin 3 × Fin 3, ‖if p.1 < p.2 then io (dfc x y p.1 p.2) q.1 q.2 else 0‖ ^ 2 = 6 * ∑ c, Qc c (x c) (y c) := fun x y => by
    have h1 : ∀ i j : Fin 4, ∑ q : Fin 3 × Fin 3, ‖if i < j then io (dfc x y i j) q.1 q.2 else 0‖ ^ 2 = if i < j then 6 * ∑ c, ‖dfc x y i j c‖ ^ 2 else 0 := fun i j => by
      by_cases h : i < j
      · simp only [h, if_true]; rw [← nsq_io, Fintype.sum_prod_type]; rfl
      · simp only [h, if_false]; simp
    rw [Fintype.sum_prod_type]
    simp only [h1]
    unfold Qc
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))) (t := (Finset.univ : Finset (Fin 4))) (f := fun c i => ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j), 6 * ‖ez (x c) i - ez (x c) j + al i c * ez (y c) j - al j c * ez (y c) i‖ ^ 2)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j <;> simp [h, dfc]
  rw [LFM_io, Fintype.sum_sum_type, mul_add]
  unfold qC
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type]
    have h2 : ∀ t : Fin (m + 1), ∑ q : Fin 2 × (Fin 4 × Fin 4) × (Fin 3 × Fin 3), ‖if q.2.1.1 < q.2.1.2 then io (dfc ((![fun c => wC ξ c (Sum.inl t), fun c => nxt c (gC ξ c) (fun t => wC ξ c (Sum.inl t)) t] : Fin 2 → Fin 4 → T3) q.1)
        (fun c => wC ξ c (Sum.inr t)) q.2.1.1 q.2.1.2) q.2.2.1 q.2.2.2 else 0‖ ^ 2 = 6 * ∑ c, (Qc c (wC ξ c (Sum.inl t)) (wC ξ c (Sum.inr t)) + Qc c (nxt c (gC ξ c) (fun t => wC ξ c (Sum.inl t)) t) (wC ξ c (Sum.inr t))) := fun t => by
      have s := fun F : (Fin 4 × Fin 4) × (Fin 3 × Fin 3) → ℝ => Fintype.sum_prod_type F
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, s, s, Finset.sum_add_distrib, mul_add]
      exact congrArg₂ (· + ·) (one (fun c => wC ξ c (Sum.inl t)) fun c => wC ξ c (Sum.inr t)) (one (fun c => nxt c (gC ξ c) (fun t => wC ξ c (Sum.inl t)) t) fun c => wC ξ c (Sum.inr t))
    have h3 := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (m + 1))) = Finset.univ) fun t _ => h2 t
    refine (congrArg (fun x : ℝ => 1 / 2 * x) h3).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]; ring
  · rw [← Finset.mul_sum]; rfl

theorem Qc_nonneg (c : Fin 4) (x y : T3) : 0 ≤ Qc c x y := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem qC_nonneg (c : Fin 4) (γ : ℂ) (W : Fin (m + 1) ⊕ Fin (m + 1) → T3) : 0 ≤ qC c γ W := by
  unfold qC; have := Finset.sum_nonneg fun t (_ : t ∈ (Finset.univ : Finset (Fin (m + 1)))) => add_nonneg (Qc_nonneg c (W (Sum.inl t)) (W (Sum.inr t))) (Qc_nonneg c (nxt c γ (fun t => W (Sum.inl t)) t) (W (Sum.inr t)))
  positivity

/-- Two layers of no cost in their modes. -/
theorem modes_zero {c : Fin 4} {z u : T3} (h : Qc c (mX c z) (mY c u) = 0) : (z 0 = 0 ∧ z 1 = 0) ∧ u 0 = 0 ∧ u 1 = 0 ∧ z 2 = u 2 := by
  rw [modes] at h
  obtain ⟨s0, s4⟩ := sS_mem c
  have a1 := kp_pos c
  have a2 := nA_pos c
  have a3 := nB_pos c
  have hr : ∀ a b : ℂ, (4 - sS c) * (‖a‖ ^ 2 + ‖b‖ ^ 2) ≤ 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 - 2 * sS c * (conj a * b).re := fun a b => by
    have h1 : (conj a * b).re ≤ ‖a‖ * ‖b‖ := (Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), mul_le_mul_of_nonneg_left h1 s0.le, mul_nonneg s0.le (sq_nonneg (‖a‖ - ‖b‖))]
  have b0 := hr (z 0) (u 0)
  have b1 := hr (z 1) (u 1)
  have p4 : 0 < 4 - sS c := by linarith
  have c0 : 0 ≤ (4 - sS c) * (‖z 0‖ ^ 2 + ‖u 0‖ ^ 2) := by positivity
  have c1 : 0 ≤ (4 - sS c) * (‖z 1‖ ^ 2 + ‖u 1‖ ^ 2) := by positivity
  have t0 : 0 ≤ nA c * (4 * ‖z 0‖ ^ 2 + 4 * ‖u 0‖ ^ 2 - 2 * sS c * (conj (z 0) * u 0).re) := mul_nonneg a2.le (c0.trans b0)
  have t1 : 0 ≤ nB c * (4 * ‖z 1‖ ^ 2 + 4 * ‖u 1‖ ^ 2 - 2 * sS c * (conj (z 1) * u 1).re) := mul_nonneg a3.le (c1.trans b1)
  have t2 : 0 ≤ (16 - sS c ^ 2) * ‖z 2 - u 2‖ ^ 2 := by positivity
  have e2 : ‖z 2 - u 2‖ ^ 2 = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) t2)).resolve_left a1.ne'
  have e0 := (mul_eq_zero.1 (le_antisymm (by linarith) t0)).resolve_left a2.ne'
  have e1 := (mul_eq_zero.1 (le_antisymm (by linarith) t1)).resolve_left a3.ne'
  have f0 := (mul_eq_zero.1 (le_antisymm (by linarith) c0)).resolve_left p4.ne'
  have f1 := (mul_eq_zero.1 (le_antisymm (by linarith) c1)).resolve_left p4.ne'
  have nz : ∀ a : ℂ, ‖a‖ ^ 2 = 0 → a = 0 := fun a h => norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  exact ⟨⟨nz _ (by nlinarith [sq_nonneg ‖z 0‖, sq_nonneg ‖u 0‖]), nz _ (by nlinarith [sq_nonneg ‖z 1‖, sq_nonneg ‖u 1‖])⟩, nz _ (by nlinarith [sq_nonneg ‖z 0‖, sq_nonneg ‖u 0‖]),
    nz _ (by nlinarith [sq_nonneg ‖z 1‖, sq_nonneg ‖u 1‖]), sub_eq_zero.1 (nz _ e2)⟩

/-- **The form of one colour has no flat direction.** -/
theorem qC_zero {c : Fin 4} {γ : ℂ} {W : Fin (m + 1) ⊕ Fin (m + 1) → T3} (h : qC c γ W = 0) : γ = 0 ∧ W = 0 := by
  have hq := fun t => add_nonneg (Qc_nonneg c (W (Sum.inl t)) (W (Sum.inr t))) (Qc_nonneg c (nxt c γ (fun t => W (Sum.inl t)) t) (W (Sum.inr t)))
  have hs := Finset.sum_nonneg fun t (_ : t ∈ (Finset.univ : Finset (Fin (m + 1)))) => hq t
  unfold qC at h
  have h1 : ‖lg c (W (Sum.inl 0))‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖lg c (W (Sum.inl 0))‖]
  have h2 : ∑ t, (Qc c (W (Sum.inl t)) (W (Sum.inr t)) + Qc c (nxt c γ (fun t => W (Sum.inl t)) t) (W (Sum.inr t))) = 0 := by nlinarith [sq_nonneg ‖lg c (W (Sum.inl 0))‖]
  have h3 := fun t => (Finset.sum_eq_zero_iff_of_nonneg fun t _ => hq t).1 h2 t (Finset.mem_univ t)
  have h4 : ∀ t, Qc c (W (Sum.inl t)) (W (Sum.inr t)) = 0 := fun t => by linarith [h3 t, Qc_nonneg c (W (Sum.inl t)) (W (Sum.inr t)), Qc_nonneg c (nxt c γ (fun t => W (Sum.inl t)) t) (W (Sum.inr t))]
  have h5 : ∀ t, Qc c (nxt c γ (fun t => W (Sum.inl t)) t) (W (Sum.inr t)) = 0 := fun t => by linarith [h3 t, h4 t]
  choose Z hZ using fun t => (mXe c).surjective (W (Sum.inl t))
  choose U hU using fun t => (mYe c).surjective (W (Sum.inr t))
  simp only [mXe_apply] at hZ
  simp only [mYe_apply] at hU
  have hWX : (fun t => W (Sum.inl t)) = fun t => mX c (Z t) := funext fun t => (hZ t).symm
  have a := fun t => modes_zero (c := c) (z := Z t) (u := U t) (by rw [hZ, hU]; exact h4 t)
  have b := fun t => modes_zero (c := c) (z := (Fin.snoc (Fin.tail Z) (Z 0 + Pi.single 2 γ) : Fin (m + 1) → T3) t) (u := U t) (by rw [← nxt_modes, hU, ← hWX]; exact h5 t)
  have z0 : Z 0 2 = 0 := by
    have h6 : lg c (W (Sum.inl 0)) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
    rw [← hZ, lg_mX] at h6; exact h6
  have hall : ∀ t, Z t 2 = 0 := by
    intro t
    induction t using Fin.induction with
    | zero => exact z0
    | succ i ih =>
      have h7 := (b i.castSucc).2.2.2
      rw [Fin.snoc_castSucc] at h7
      exact h7.trans ((a i.castSucc).2.2.2.symm.trans ih)
  have hγ : γ = 0 := by
    have h7 := (b (Fin.last m)).2.2.2
    rw [Fin.snoc_last, ← (a (Fin.last m)).2.2.2, hall, Pi.add_apply, z0, zero_add, Pi.single_eq_same] at h7
    exact h7
  have hZ0 : ∀ t, Z t = 0 := fun t => by
    funext k; fin_cases k
    · exact (a t).1.1
    · exact (a t).1.2
    · exact hall t
  have hU0 : ∀ t, U t = 0 := fun t => by
    funext k; fin_cases k
    · exact (a t).2.1
    · exact (a t).2.2.1
    · exact (a t).2.2.2.symm.trans (hall t)
  refine ⟨hγ, funext fun b => ?_⟩
  rcases b with t | t
  · rw [← hZ, hZ0, map_zero]; rfl
  · rw [← hU, hU0, map_zero]; rfl

/-- **The cost of the chain has no flat direction**, once the axes are fixed at one layer. -/
theorem LFM_inj (ξ : Kap m → Col) (h : (LFM fun k => io (ξ k)) = 0) : ξ = 0 := by
  have h1 := sum_LFM ξ
  rw [h] at h1
  simp only [Pi.zero_apply, norm_zero] at h1
  have h2 : ∑ c, qC c (gC ξ c) (wC ξ c) = 0 := by rw [← h1]; simp
  have h3 := fun c => qC_zero ((Finset.sum_eq_zero_iff_of_nonneg fun c _ => qC_nonneg c (gC ξ c) (wC ξ c)).1 h2 c (Finset.mem_univ c))
  funext k c
  rcases k with k | ⟨b, j⟩
  · exact (h3 c).1
  · exact congrFun (congrFun (h3 c).2 b) j

end RH.CrystalStep
