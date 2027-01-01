import Vendor.Whole.Jan01.FixedNetwork.Loops
import OpenaiYm.YM.Wilson.Law

/-!
# Two observables of the 4D torus for which the plaquettes cancel

The law is OpenAI's Wilson law on the torus `(ℤ/n)⁴` (`YM.Wilson.law`), for any gauge group, `n ≥ 3`. Time is the last axis.

* `eA`, `eM`, `eR`: the energy of the faces in the slice `0`, of those that leave it in time, of the others (`energy_split`). `eA` reads the slice `0`
  only, `eR` the other slices only (`eA_local`, `eR_local`).
* `eM_eq`: `eM` is a sum over the spatial links of the slices `1` and `-1`, each against the link of the slice `0` carried over by the time links (`hh`).
* `Phi b S`: the product of the loops of `S` in the slice `0`, times `e^{b eA}`; `Psi b T`: the product of the loops of `T` in the slice `1`, times
  `e^{b eR}`; both scaled into `[-1, 1]`. The loops are `n` plaquettes side by side.
* **`corr`**: `∫ Phi S · Psi T` under the Wilson law is `dd b S > 0` when `S = T`, and `0` otherwise. The plaquettes are on: they are divided out.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FixedNetwork

open MeasureTheory YM Finset YM.Lattice YM.Wilson YangMills.LatticeLetter
open scoped BigOperators

/-! ## Integrating some of the links first -/

section factor

variable {G : Gauge} {E : Type} [Fintype E] [DecidableEq E] (Q : E → Prop) [DecidablePred Q]

/-- **The links of `Q` integrated first**, when they enter one factor only. -/
theorem factor {A : (E → G.El) → ℝ} {H : (E → G.El) → ({e // Q e} → G.El)} {W : ({e // Q e} → G.El) → ({e // Q e} → G.El) → ℝ}
    (hA : Continuous A) (hH : Continuous H) (hW : Continuous fun p : ({e // Q e} → G.El) × ({e // Q e} → G.El) => W p.1 p.2)
    (hA' : ∀ U V : E → G.El, (∀ e, ¬ Q e → U e = V e) → A U = A V) (hH' : ∀ U V : E → G.El, (∀ e, ¬ Q e → U e = V e) → H U = H V) :
    ∫ U, A U * W (H U) (fun e => U e) ∂hM G E = ∫ U, A U * (∫ y, W (H U) y ∂hM G {e // Q e}) ∂hM G E := by
  let μ₁ : Measure ({e // Q e} → G.El) := Measure.pi fun _ => G.probHaar
  let μ₂ : Measure ({e // ¬ Q e} → G.El) := Measure.pi fun _ => G.probHaar
  let gl : ({e // Q e} → G.El) × ({e // ¬ Q e} → G.El) → (E → G.El) := fun z e => if h : Q e then z.1 ⟨e, h⟩ else z.2 ⟨e, h⟩
  have mp : MeasurePreserving gl (μ₁.prod μ₂) (hM G E) :=
    (measurePreserving_piEquivPiSubtypeProd (fun _ : E => G.probHaar) Q).symm
  have hgl : Continuous gl := continuous_pi fun e => by
    by_cases h : Q e
    · simp only [gl, dif_pos h]; exact (continuous_apply _).comp continuous_fst
    · simp only [gl, dif_neg h]; exact (continuous_apply _).comp continuous_snd
  have g1 : ∀ z (e : {e // Q e}), gl z e = z.1 e := fun z e => by simp only [gl, dif_pos e.2]
  have g2 : ∀ y y' r (e : E), ¬ Q e → gl (y, r) e = gl (y', r) e := fun y y' r e h => by simp only [gl, dif_neg h]
  have key : ∀ F : (E → G.El) → ℝ, Continuous F → ∫ U, F U ∂hM G E = ∫ r, ∫ y, F (gl (y, r)) ∂μ₁ ∂μ₂ := fun F hF => by
    have h1 : ∫ U, F U ∂hM G E = ∫ z, F (gl z) ∂μ₁.prod μ₂ := by
      conv_lhs => rw [← mp.map_eq]
      exact integral_map mp.measurable.aemeasurable hF.aestronglyMeasurable
    rw [h1]
    exact integral_prod_symm _ ((hF.comp hgl).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have hres : Continuous fun U : E → G.El => fun e : {e // Q e} => U e := continuous_pi fun e => continuous_apply _
  have hK : Continuous fun h : {e // Q e} → G.El => ∫ y, W h y ∂hM G {e // Q e} := by
    have h := continuous_parametric_integral_of_continuous (μ := hM G {e // Q e}) (s := Set.univ) (f := W) hW isCompact_univ
    simpa using h
  rw [key (fun U => A U * W (H U) fun e => U e) (hA.mul (hW.comp (hH.prodMk hres))),
    key (fun U => A U * ∫ y, W (H U) y ∂hM G {e // Q e}) (hA.mul (hK.comp hH))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  show ∫ y, A (gl (y, r)) * W (H (gl (y, r))) (fun e => gl (y, r) e) ∂μ₁ = ∫ y, A (gl (y, r)) * (∫ y', W (H (gl (y, r))) y' ∂hM G {e // Q e}) ∂μ₁
  have a1 : ∀ y, A (gl (y, r)) = A (gl (1, r)) := fun y => hA' _ _ (g2 y 1 r)
  have a2 : ∀ y, H (gl (y, r)) = H (gl (1, r)) := fun y => hH' _ _ (g2 y 1 r)
  have a3 : ∀ y, (fun e : {e // Q e} => gl (y, r) e) = y := fun y => funext fun e => g1 (y, r) e
  simp_rw [a1, a2, a3]
  have hp : IsProbabilityMeasure μ₁ := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : {e // Q e} => G.probHaar))
  rw [integral_const_mul, integral_const, probReal_univ, one_smul]

end factor

/-! ## The faces -/

variable {G : Gauge} {n : Side}

/-- The transport round a face, link by link. -/
theorem fv (U : Config G n) (x : Site n) (i j : Axis) (h : i < j) :
    faceValue U (x, ⟨(i, j), h⟩) = U (x, i) * U (x + step i, j) * (U (x + step j, i))⁻¹ * (U (x, j))⁻¹ := by
  have e1 : x + step i + step j - step i = x + step j := by abel
  have e2 : x + step i + step j + -step i - step j = x := by abel
  unfold faceValue square
  simp only [travel, Step.pos_read, Step.neg_read, Step.vec_pos, Step.vec_neg, mul_one, e1, e2, mul_assoc]

theorem price_le_two (g : G.El) : G.price g ≤ 2 := (G.price_range g).2

/-- The faces that leave the slice `0` in time. -/
def Fm (p : Face (Per n)) : Prop := p.2.val.2 = timeAxis ∧ (p.1 timeAxis = 0 ∨ p.1 timeAxis = -1)

/-- The faces in the slice `0`. -/
def Fa (p : Face (Per n)) : Prop := p.2.val.2 ≠ timeAxis ∧ p.1 timeAxis = 0

instance : DecidablePred (Fm (n := n)) := fun _ => by unfold Fm; infer_instance
instance : DecidablePred (Fa (n := n)) := fun _ => by unfold Fa; infer_instance

/-- The energy of the faces in the slice `0`. -/
def eA (U : Config G n) : ℝ := ∑ p : Face (Per n) with Fa p, G.price (faceValue U p)
/-- The energy of the faces that leave it in time. -/
def eM (U : Config G n) : ℝ := ∑ p : Face (Per n) with Fm p, G.price (faceValue U p)
/-- The energy of the other faces. -/
def eR (U : Config G n) : ℝ := ∑ p : Face (Per n) with ¬ Fa p ∧ ¬ Fm p, G.price (faceValue U p)

theorem energy_split (U : Config G n) : energy U = eA U + eM U + eR U := by
  unfold energy eA eM eR
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Face (Per n) => Fa p), add_assoc]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun p : Face (Per n) => ¬ Fa p) (fun p => Fm p), Finset.filter_filter, Finset.filter_filter]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun p _ => ⟨fun h => h.2, fun h => ⟨fun h2 => h2.1 h.1, h⟩⟩) fun _ _ => rfl

/-- The number that bounds the energy. -/
def Bd (n : Side) : ℝ := 2 * Fintype.card (Face (Per n))

theorem part_mem (s : Finset (Face (Per n))) (U : Config G n) :
    0 ≤ ∑ p ∈ s, G.price (faceValue U p) ∧ ∑ p ∈ s, G.price (faceValue U p) ≤ Bd n := by
  refine ⟨Finset.sum_nonneg fun p _ => (G.price_range _).1, ?_⟩
  calc ∑ p ∈ s, G.price (faceValue U p) ≤ ∑ _p ∈ s, (2 : ℝ) := Finset.sum_le_sum fun p _ => price_le_two _
    _ = s.card * 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Bd n := by
        have : (s.card : ℝ) ≤ Fintype.card (Face (Per n)) := by exact_mod_cast Finset.card_le_univ s
        unfold Bd; linarith

theorem continuous_part (s : Finset (Face (Per n))) : Continuous fun U : Config G n => ∑ p ∈ s, G.price (faceValue U p) := by
  unfold faceValue; fun_prop

/-! ## What the parts read -/

theorem one_ne_zero' (hn : 3 ≤ n.val) : (1 : Per n) ≠ 0 := by
  have : Fact (1 < n.val) := ⟨by omega⟩
  exact one_ne_zero

theorem one_ne_neg' (hn : 3 ≤ n.val) : (1 : Per n) ≠ -1 := by
  intro h
  have h2 : ((2 : ℕ) : Per n) = 0 := by
    have : (1 : Per n) + 1 = 0 := by nth_rw 1 [h]; exact neg_add_cancel 1
    rw [← this]; norm_num
  have h3 := (ZMod.natCast_eq_zero_iff 2 n.val).1 h2
  have := Nat.le_of_dvd (by norm_num) h3
  omega

theorem face_local {X : Set (Site n)} {p : Face (Per n)} (h : ∀ a b : ℕ, a ≤ 1 → b ≤ 1 → p.1 + a • step p.2.val.1 + b • step p.2.val.2 ∈ X) :
    LocalOn X fun U : Config G n => G.price (faceValue U p) := by
  intro U V hUV
  obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
  have h00 : x ∈ X := by simpa using h 0 0 (by norm_num) (by norm_num)
  have h10 : x + step i ∈ X := by simpa using h 1 0 (by norm_num) (by norm_num)
  have h01 : x + step j ∈ X := by simpa using h 0 1 (by norm_num) (by norm_num)
  have h11 : x + step i + step j ∈ X := by simpa using h 1 1 (by norm_num) (by norm_num)
  have h11' : x + step j + step i ∈ X := by rwa [add_right_comm]
  show G.price (faceValue U _) = G.price (faceValue V _)
  rw [fv, fv, hUV (x, i) h00 h10, hUV (x + step i, j) h10 h11, hUV (x + step j, i) h01 h11', hUV (x, j) h00 h01]

theorem sum_local {X : Set (Site n)} {s : Finset (Face (Per n))} (h : ∀ p ∈ s, LocalOn X fun U : Config G n => G.price (faceValue U p)) :
    LocalOn X fun U : Config G n => ∑ p ∈ s, G.price (faceValue U p) := fun U V hUV => Finset.sum_congr rfl fun p hp => h p hp U V hUV

theorem shift_time (x : Site n) (i j : Axis) (a b : ℕ) :
    (x + a • step i + b • step j : Site n) timeAxis = x timeAxis + (if i = timeAxis then (a : Per n) else 0) + (if j = timeAxis then (b : Per n) else 0) := by
  simp only [Pi.add_apply, Pi.smul_apply, step_apply, eq_comm (a := timeAxis)]
  split_ifs <;> simp

theorem first_ne_time (p : PlaqAxes) : p.val.1 ≠ timeAxis := fun h => by
  have h1 := p.2
  rw [h] at h1
  exact absurd h1 (not_lt.2 (Fin.le_last _))

theorem eA_local : LocalOn {x : Site n | x timeAxis = 0} (eA (G := G)) := sum_local fun p hp => face_local fun a b _ _ => by
  have h := (Finset.mem_filter.1 hp).2
  show (p.1 + a • step p.2.val.1 + b • step p.2.val.2 : Site n) timeAxis = 0
  rw [shift_time, if_neg (first_ne_time p.2), if_neg h.1, h.2]; simp

theorem eR_local : LocalOn {x : Site n | x timeAxis ≠ 0} (eR (G := G)) := sum_local fun p hp => face_local fun a b _ hb => by
  have h := (Finset.mem_filter.1 hp).2
  show (p.1 + a • step p.2.val.1 + b • step p.2.val.2 : Site n) timeAxis ≠ 0
  rw [shift_time, if_neg (first_ne_time p.2)]
  by_cases hj : p.2.val.2 = timeAxis
  · rw [if_pos hj, add_zero]
    have h2 : p.1 timeAxis ≠ 0 ∧ p.1 timeAxis ≠ -1 := not_or.1 fun h3 => h.2 ⟨hj, h3⟩
    interval_cases b
    · simpa using h2.1
    · intro h3; exact h2.2 (eq_neg_of_add_eq_zero_left (by simpa using h3))
  · rw [if_neg hj, add_zero, add_zero]
    exact fun h3 => h.1 ⟨hj, h3⟩

/-! ## The faces that leave the slice `0` -/

/-- The spatial links of the slices `1` and `-1`. -/
def Qe (e : Edge (Site n)) : Prop := e.2 ≠ timeAxis ∧ (e.1 timeAxis = 1 ∨ e.1 timeAxis = -1)

instance : DecidablePred (Qe (n := n)) := fun _ => by unfold Qe; infer_instance

/-- A link of the slice `0` carried to the slice `1` or `-1` by the time links. -/
def hh (U : Config G n) (e : {e : Edge (Site n) // Qe e}) : G.El :=
  if e.1.1 timeAxis = 1 then
    (U (e.1.1 - step timeAxis, timeAxis))⁻¹ * U (e.1.1 - step timeAxis, e.1.2) * U (e.1.1 - step timeAxis + step e.1.2, timeAxis)
  else U (e.1.1, timeAxis) * U (e.1.1 + step timeAxis, e.1.2) * (U (e.1.1 + step e.1.2, timeAxis))⁻¹

theorem continuous_hh : Continuous (hh (G := G) (n := n)) := continuous_pi fun e => by
  unfold hh
  split <;> fun_prop

theorem hh_indep (hn : 3 ≤ n.val) (U V : Config G n) (h : ∀ e, ¬ Qe e → U e = V e) : hh U = hh V := by
  funext ⟨⟨x, i⟩, hi, ht⟩
  have ht' : ∀ y : Site n, U (y, timeAxis) = V (y, timeAxis) := fun y => h _ fun q => q.1 rfl
  have h0 : ∀ y : Site n, y timeAxis = 0 → U (y, i) = V (y, i) := fun y hy => h _ fun q => by
    rcases q.2 with q | q <;> rw [show (y, i).1 timeAxis = y timeAxis from rfl, hy] at q
    · exact one_ne_zero' hn q.symm
    · exact one_ne_zero' hn (neg_eq_zero.1 q.symm)
  unfold hh
  simp only []
  split_ifs with h1
  · rw [ht', ht', h0 _ (by simp [h1])]
  · have h2 : x timeAxis = -1 := ht.resolve_left h1
    rw [ht', ht', h0 _ (by simp [h2])]

/-- **The energy of the faces that leave the slice `0` in time**, link by link. -/
theorem eM_eq (hn : 3 ≤ n.val) (U : Config G n) : eM U = ∑ e : {e : Edge (Site n) // Qe e}, G.price (hh U e * (U e)⁻¹) := by
  symm
  unfold eM
  have hlt : ∀ i : Axis, i ≠ timeAxis → i < timeAxis := fun i h => lt_of_le_of_ne (Fin.le_last i) h
  refine Finset.sum_bij (fun e _ => ((if e.1.1 timeAxis = 1 then e.1.1 - step timeAxis else e.1.1 : Site n), (⟨(e.1.2, timeAxis), hlt _ e.2.1⟩ : PlaqAxes)))
    (fun e _ => ?_) (fun e _ e' _ he => ?_) (fun p hp => ?_) (fun e _ => ?_)
  · rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, rfl, ?_⟩
    show (if e.1.1 timeAxis = 1 then e.1.1 - step timeAxis else e.1.1 : Site n) timeAxis = 0 ∨ _
    split_ifs with h
    · left; simp [h]
    · right; exact e.2.2.resolve_left h
  · obtain ⟨⟨x, i⟩, hi, ht⟩ := e
    obtain ⟨⟨x', i'⟩, hi', ht'⟩ := e'
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    have h3 : i = i' := congrArg (fun q : PlaqAxes => q.val.1) h2
    subst h3
    have h4 : x = x' := by
      change (if x timeAxis = 1 then x - step timeAxis else x) = (if x' timeAxis = 1 then x' - step timeAxis else x') at h1
      have hc : ∀ y y' : Site n, y timeAxis = 1 → y' timeAxis = -1 → y - step timeAxis ≠ y' := fun y y' e1 e2 e3 => by
        have := congrFun e3 timeAxis
        rw [Pi.sub_apply, e1, e2, step_apply, if_pos rfl, sub_self] at this
        exact one_ne_zero' hn (neg_eq_zero.1 this.symm)
      split_ifs at h1 with a b b
      · exact sub_left_injective h1
      · exact absurd h1 (hc _ _ a (ht'.resolve_left b))
      · exact absurd h1.symm (hc _ _ b (ht.resolve_left a))
      · exact h1
    subst h4; rfl
  · obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
    obtain ⟨hj, hx⟩ := (Finset.mem_filter.1 hp).2
    change j = timeAxis at hj
    subst hj
    change x timeAxis = 0 ∨ x timeAxis = -1 at hx
    rcases hx with hx | hx
    · refine ⟨⟨(x + step timeAxis, i), hij.ne, Or.inl (by simp [hx])⟩, Finset.mem_univ _, ?_⟩
      refine Prod.ext ?_ rfl
      show (if (x + step timeAxis : Site n) timeAxis = 1 then x + step timeAxis - step timeAxis else x + step timeAxis) = x
      rw [if_pos (by simp [hx]), add_sub_cancel_right]
    · refine ⟨⟨(x, i), hij.ne, Or.inr hx⟩, Finset.mem_univ _, ?_⟩
      refine Prod.ext ?_ rfl
      show (if x timeAxis = 1 then x - step timeAxis else x) = x
      rw [if_neg (by rw [hx]; exact (one_ne_neg' hn).symm)]
  · obtain ⟨⟨x, i⟩, hi, ht⟩ := e
    show G.price (hh U ⟨(x, i), hi, ht⟩ * (U (x, i))⁻¹) = G.price (faceValue U ((if x timeAxis = 1 then x - step timeAxis else x), ⟨(i, timeAxis), hlt i hi⟩))
    rw [fv]
    unfold hh
    simp only []
    split_ifs with h
    · rw [sub_add_cancel]
      rw [← G.price_conj (U (x - step timeAxis, timeAxis))⁻¹ (U (x - step timeAxis, i) * _ * _ * _)]
      congr 1; group
    · rw [← G.price_inv]
      congr 1; group

/-! ## The loops -/

/-- The site `(a, b, c)` at the time `t`. -/
def sit (a b c t : Per n) : Site n := ![a, b, c, t]

/-- The `n` plaquettes side by side in the slice `t`. -/
def ll (t : Per n) (a : Per n) (k : Fin 4) : Edge (Site n) :=
  ![(sit a 0 0 t, 1), (sit a 1 0 t, 2), (sit a 0 1 t, 1), (sit a 0 0 t, 2)] k

theorem ll_inj (hn : 3 ≤ n.val) (t : Per n) : Function.Injective fun q : Per n × Fin 4 => ll t q.1 q.2 := by
  have h1 := one_ne_zero' hn
  rintro ⟨a, k⟩ ⟨a', k'⟩ h
  have ha : a = a' := by
    have := congrArg (fun e : Edge (Site n) => e.1 0) h
    fin_cases k <;> fin_cases k' <;> simpa [ll, sit] using this
  subst ha
  have hb := congrArg (fun e : Edge (Site n) => e.1 1) h
  have hc := congrArg (fun e : Edge (Site n) => e.1 2) h
  have hd := congrArg (fun e : Edge (Site n) => e.2) h
  fin_cases k <;> fin_cases k' <;> first | rfl | (exfalso; simp [ll, sit, h1, h1.symm] at hb hc hd)

theorem ll_time (t a : Per n) (k : Fin 4) : (ll t a k).1 timeAxis = t := by
  fin_cases k <;> rfl

theorem ll_dir (t a : Per n) (k : Fin 4) : (ll t a k).2 ≠ timeAxis := by
  have h : (ll t a k).2 = ![1, 2, 1, 2] k := by fin_cases k <;> rfl
  rw [h]; clear h; revert k; decide

/-- The plaquettes of the slice `1`, as links of `Qe`. -/
def lq (a : Per n) (k : Fin 4) : {e : Edge (Site n) // Qe e} := ⟨ll 1 a k, ll_dir 1 a k, Or.inl (ll_time 1 a k)⟩

theorem lq_inj (hn : 3 ≤ n.val) : Function.Injective fun q : Per n × Fin 4 => lq (n := n) q.1 q.2 := fun _ _ h =>
  ll_inj hn 1 (congrArg Subtype.val h)

theorem ret_conj (u g : G.El) : ret G (u * g * u⁻¹) = ret G g := by unfold ret; rw [G.price_conj]

/-- **A loop of the slice `0` carried to the slice `1` has the same trace.** -/
theorem loops_hh (S : Finset (Per n)) (U : Config G n) : loops lq S (hh U) = loops (ll 0) S U := by
  unfold loops
  refine Finset.prod_congr rfl fun a _ => ?_
  have t3 : timeAxis = (3 : Axis) := rfl
  have s1 : ∀ b c : Per n, sit a b c 1 - step timeAxis = sit a b c 0 := fun b c => by
    funext i; fin_cases i <;> simp [sit, step_apply, t3]
  have s2 : sit a 0 0 0 + step (1 : Axis) = (sit a 1 0 0 : Site n) := by funext i; fin_cases i <;> simp [sit, step_apply, t3]
  have s3 : sit a 1 0 0 + step (2 : Axis) = (sit a 1 1 0 : Site n) := by funext i; fin_cases i <;> simp [sit, step_apply, t3]
  have s4 : sit a 0 1 0 + step (1 : Axis) = (sit a 1 1 0 : Site n) := by funext i; fin_cases i <;> simp [sit, step_apply, t3]
  have s5 : sit a 0 0 0 + step (2 : Axis) = (sit a 0 1 0 : Site n) := by funext i; fin_cases i <;> simp [sit, step_apply, t3]
  have h : ∀ k, hh U (lq a k) = (U ((ll 1 a k).1 - step timeAxis, timeAxis))⁻¹ * U ((ll 1 a k).1 - step timeAxis, (ll 1 a k).2) *
      U ((ll 1 a k).1 - step timeAxis + step (ll 1 a k).2, timeAxis) := fun k => by
    have h1 : (lq a k).1.1 timeAxis = 1 := ll_time 1 a k
    unfold hh; rw [if_pos h1]; rfl
  unfold rt lp
  rw [h, h, h, h]
  show ret G ((U (sit a 0 0 1 - step timeAxis, timeAxis))⁻¹ * U (sit a 0 0 1 - step timeAxis, 1) * U (sit a 0 0 1 - step timeAxis + step 1, timeAxis) *
      ((U (sit a 1 0 1 - step timeAxis, timeAxis))⁻¹ * U (sit a 1 0 1 - step timeAxis, 2) * U (sit a 1 0 1 - step timeAxis + step 2, timeAxis)) *
      ((U (sit a 0 1 1 - step timeAxis, timeAxis))⁻¹ * U (sit a 0 1 1 - step timeAxis, 1) * U (sit a 0 1 1 - step timeAxis + step 1, timeAxis))⁻¹ *
      ((U (sit a 0 0 1 - step timeAxis, timeAxis))⁻¹ * U (sit a 0 0 1 - step timeAxis, 2) * U (sit a 0 0 1 - step timeAxis + step 2, timeAxis))⁻¹) =
    ret G (U (sit a 0 0 0, 1) * U (sit a 1 0 0, 2) * (U (sit a 0 1 0, 1))⁻¹ * (U (sit a 0 0 0, 2))⁻¹)
  rw [s1, s1, s1, s2, s3, s4, s5, ← ret_conj (U (sit a 0 0 0, timeAxis))⁻¹ (U (sit a 0 0 0, 1) * _ * _ * _)]
  congr 1; group

/-! ## The two observables -/

/-- The product of the loops of `S` in the slice `0`, times `e^{b eA}`, scaled. -/
def Phi (b : ℝ) (S : Finset (Per n)) (U : Config G n) : ℝ := loops (ll 0) S U * (Real.exp (b * eA U) * Real.exp (-(b * Bd n)))

/-- The product of the loops of `T` in the slice `1`, times `e^{b eR}`, scaled. -/
def Psi (b : ℝ) (T : Finset (Per n)) (U : Config G n) : ℝ :=
  loops lq T (fun e : {e : Edge (Site n) // Qe e} => U e) * (Real.exp (b * eR U) * Real.exp (-(b * Bd n)))

theorem continuous_Phi (b : ℝ) (S : Finset (Per n)) : Continuous (Phi (G := G) b S) :=
  (continuous_loops _ S).mul ((Real.continuous_exp.comp (continuous_const.mul (continuous_part _))).mul continuous_const)

theorem continuous_res : Continuous fun (U : Config G n) (e : {e : Edge (Site n) // Qe e}) => U e := continuous_pi fun e => continuous_apply _

theorem continuous_Psi (b : ℝ) (T : Finset (Per n)) : Continuous (Psi (G := G) b T) :=
  ((continuous_loops _ T).comp continuous_res).mul ((Real.continuous_exp.comp (continuous_const.mul (continuous_part _))).mul continuous_const)

theorem scaled_le {b x y : ℝ} (hb : 0 ≤ b) (hx : |x| ≤ 1) (hy : y ≤ Bd n) : |x * (Real.exp (b * y) * Real.exp (-(b * Bd n)))| ≤ 1 := by
  rw [abs_mul, ← Real.exp_add, abs_of_pos (Real.exp_pos _)]
  have h : Real.exp (b * y + -(b * Bd n)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_le_mul_of_nonneg_left hy hb; linarith)
  exact mul_le_one₀ hx (Real.exp_pos _).le h

theorem abs_Phi_le {b : ℝ} (hb : 0 ≤ b) (S : Finset (Per n)) (U : Config G n) : |Phi b S U| ≤ 1 :=
  scaled_le hb (abs_loops_le _ S U) (part_mem _ U).2

theorem abs_Psi_le {b : ℝ} (hb : 0 ≤ b) (T : Finset (Per n)) (U : Config G n) : |Psi b T U| ≤ 1 :=
  scaled_le hb (abs_loops_le _ T _) (part_mem _ U).2

theorem loops_congr {E A : Type} {l : A → Fin 4 → E} {S : Finset A} {Y Y' : E → G.El} (h : ∀ a k, Y (l a k) = Y' (l a k)) : loops l S Y = loops l S Y' := by
  unfold loops rt lp
  exact Finset.prod_congr rfl fun a _ => by rw [h, h, h, h]

theorem ll_end (t a : Per n) (k : Fin 4) : ((ll t a k).1 + step (ll t a k).2 : Site n) timeAxis = t := by
  rw [Pi.add_apply, ll_time, step_apply, if_neg (ll_dir t a k).symm, add_zero]

theorem Phi_local (b : ℝ) (S : Finset (Per n)) : LocalOn {x : Site n | x timeAxis = 0} (Phi (G := G) b S) := fun U V h => by
  have h1 : loops (ll 0) S U = loops (ll 0) S V := loops_congr fun a k => h _ (ll_time 0 a k) (ll_end 0 a k)
  unfold Phi
  rw [eA_local U V h, h1]

theorem Psi_local (hn : 3 ≤ n.val) (b : ℝ) (T : Finset (Per n)) : LocalOn {x : Site n | x timeAxis ≠ 0} (Psi (G := G) b T) := fun U V h => by
  have h1 := one_ne_zero' hn
  have h2 : loops lq T (fun e : {e : Edge (Site n) // Qe e} => U e) = loops lq T (fun e : {e : Edge (Site n) // Qe e} => V e) :=
    loops_congr fun a k => h (ll 1 a k) (show (ll 1 a k).1 timeAxis ≠ 0 by rw [ll_time]; exact h1)
      (show ((ll 1 a k).1 + step (ll 1 a k).2 : Site n) timeAxis ≠ 0 by rw [ll_end]; exact h1)
  unfold Psi
  rw [eR_local U V h, h2]

/-! ## Their correlation -/

/-- A mean under the Wilson law. -/
theorem law_integral (b : ℝ) (f : Config G n → ℝ) : ∫ U, f U ∂law G n b = (partition G n b)⁻¹ * ∫ U, bare b U * f U ∂prior G n := by
  unfold law
  rw [integral_withDensity_eq_integral_toReal_smul (weight_meas b) (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  show (ENNReal.ofReal (bare b U / partition G n b)).toReal • f U = (partition G n b)⁻¹ * (bare b U * f U)
  rw [ENNReal.toReal_ofReal (div_pos (bare_pos _ U) (partition_pos _)).le, smul_eq_mul, div_eq_mul_inv]; ring

/-- The correlation of `Phi S` with `Psi S`. -/
def dd (G : Gauge) (n : Side) (b : ℝ) (S : Finset (Per n)) : ℝ :=
  (partition G n b)⁻¹ * (Real.exp (-(b * Bd n)) ^ 2 * (linkZ G b ^ Fintype.card {e : Edge (Site n) // Qe e} * letter G b ^ (4 * S.card) * qq G ^ S.card))

/-- **The correlation of the two observables under the Wilson law**: nothing off the diagonal, `dd b S` on it. -/
theorem corr (hn : 3 ≤ n.val) (hirr : ScalarCommutant G) (h0 : letter G 0 = 0) {b : ℝ} (hb : 0 ≤ b) (S T : Finset (Per n)) :
    ∫ U, Phi b S U * Psi b T U ∂law G n b = if S = T then dd G n b S else 0 := by
  rw [law_integral]
  set c := Real.exp (-(b * Bd n)) with hc
  set W : ({e : Edge (Site n) // Qe e} → G.El) → ({e : Edge (Site n) // Qe e} → G.El) → ℝ := fun h y => (∏ e, linkWeight G b (h e * (y e)⁻¹)) * loops lq T y with hW
  have e1 : ∀ U : Config G n, bare b U * (Phi b S U * Psi b T U) = c ^ 2 * (loops (ll 0) S U * W (hh U) fun e => U e) := fun U => by
    have h1 : bare b U * Real.exp (b * eA U) * Real.exp (b * eR U) = ∏ e : {e : Edge (Site n) // Qe e}, linkWeight G b (hh U e * (U e)⁻¹) := by
      unfold bare linkWeight
      rw [energy_split, ← Real.exp_sum, ← Finset.mul_sum, ← eM_eq hn, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [hW]; simp only []
    rw [← h1]; unfold Phi Psi; ring
  simp_rw [e1]
  rw [integral_const_mul]
  have hWc : Continuous fun p : ({e : Edge (Site n) // Qe e} → G.El) × ({e : Edge (Site n) // Qe e} → G.El) => W p.1 p.2 := by
    refine (continuous_finsetProd _ fun e _ => (continuous_linkWeight G b).comp ?_).mul ((continuous_loops _ T).comp continuous_snd)
    exact ((continuous_apply e).comp continuous_fst).mul ((continuous_apply e).comp continuous_snd).inv
  have hA' : ∀ U V : Config G n, (∀ e, ¬ Qe e → U e = V e) → loops (ll 0) S U = loops (ll 0) S V := fun U V h => loops_congr fun a k => h _ fun q => by
    rcases q.2 with q | q <;> rw [ll_time] at q
    · exact one_ne_zero' hn q.symm
    · exact one_ne_zero' hn (neg_eq_zero.1 q.symm)
  have h2 : ∫ U, loops (ll 0) S U * W (hh U) (fun e => U e) ∂prior G n =
      ∫ U, loops (ll 0) S U * (∫ y, W (hh U) y ∂hM G {e : Edge (Site n) // Qe e}) ∂prior G n :=
    factor (G := G) Qe (continuous_loops _ S) continuous_hh hWc hA' (hh_indep hn)
  have h3 : ∀ U : Config G n, ∫ y, W (hh U) y ∂hM G {e : Edge (Site n) // Qe e} =
      linkZ G b ^ Fintype.card {e : Edge (Site n) // Qe e} * letter G b ^ (4 * T.card) * loops (ll 0) T U := fun U => by
    rw [hW]; simp only []
    rw [kinetic_loops (lq_inj hn) hirr hb T (hh U), loops_hh]
  have h4 := integral_loops (G := G) (ll_inj hn 0) hirr h0 S T
  rw [h2]
  simp_rw [h3]
  have h5 : ∀ U : Config G n, loops (ll 0) S U * (linkZ G b ^ Fintype.card {e : Edge (Site n) // Qe e} * letter G b ^ (4 * T.card) * loops (ll 0) T U) =
      linkZ G b ^ Fintype.card {e : Edge (Site n) // Qe e} * letter G b ^ (4 * T.card) * (loops (ll 0) S U * loops (ll 0) T U) := fun U => by ring
  simp_rw [h5]
  rw [integral_const_mul]
  have h6 : ∫ U, loops (ll 0) S U * loops (ll 0) T U ∂prior G n = if S = T then qq G ^ S.card else 0 := h4
  rw [h6]
  unfold dd
  by_cases h : S = T
  · subst h; rw [if_pos rfl, if_pos rfl]
  · rw [if_neg h, if_neg h]; ring

end RH.FixedNetwork
