import Vendor.Whole.Dec27.ColourClimb.TwistGrows
import Vendor.Whole.Dec27.ColourOrbits.ColourCut

/-!
# A closed orbit on the vacuum of a lattice cut along it

Tom, 2026-12-27: "Bound it from above. Prove the string's tension is at most one quark link; thickness stays fixed".

`RH.FixedBox.act_trial` (Dec25) and `RH.ColourOrbits.Cut` do this for one plaquette. Here it is for any closed word `p` of links that uses none twice, on any slice `S`.

* **`glue_word`**: the weights on the links of a word put the targets in their places, one factor `k` for each link. By induction on the word.
* `sCut`, `tCut`, `cutL`: the actions without the plaquettes that contain a link of the word, and the kernel made of them. `cutL_free`: it does not see those links. `kernel_le_cutL`: it is at least the kernel of the lattice.
* **`act_word`**: let `χ` be the top function of the cut kernel, at `λ_c`, and `σ` the weights left out. The full step takes `ℓ χ/σ` to `k^n λ_c σ ℓ χ`, `ℓ = Re tr` along the word, `n` its length: an equality, at every coupling.
* `OrbitAbove.lean` uses it (**`orbit_above`**): if the turns of `ℓ` by the centre add to zero, there is a charged state with an eigenvalue of at least `k^n e^{-β D}` times the norm of the step, `D` a bound of the action left out.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

-- An import makes these instances everywhere; `PrimeOrbits` is stated with the decidable ones.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.ColourClimb

open Real MeasureTheory StatementsV3 Filter Function RH.OneBox RH.CentreFlux RH.ColourOrbits
open RH.TransferOperator hiding hol
open RH.HurwitzGauge (PlaqWeight wilson)
open RH.PrimeOrbits (sgn hol hol_update hol_congr continuous_hol)
open RH.PatchGap (pr av integral_av)

/-! ### A word of links -/

section word

variable {N : ℕ} {I : Type*} [Fintype I] [DecidableEq I] {w : SUN N → ℝ}

theorem mode_comm (m : Cut.Mode w) (a b : SUN N) : m.χ (a * b) = m.χ (b * a) := by
  rw [← m.conj b (a * b)]; congr 1; group

theorem glue_link (m : Cut.Mode w) (s : Bool) (R t : SUN N) : ∫ g, m.χ (sgn s g * R) * w (g * t⁻¹) ∂sunHaar N = m.k * m.χ (sgn s t * R) := by
  cases s
  · have h := m.glue R⁻¹ 1 t⁻¹
    simp only [mul_one, inv_inv] at h
    have e : ∀ g, m.χ (sgn false g * R) = m.χ (R⁻¹ * g) := fun g => by
      rw [← m.inv]; congr 1; simp [sgn]
    simp only [e]; exact h
  · have h := m.glue 1 R t⁻¹
    simpa only [sgn, one_mul, inv_inv, if_true] using h

/-- The weights on the links of a word. -/
def wp (w : SUN N → ℝ) (p : List (I × Bool)) (t v : I → SUN N) : ℝ := (p.map fun q => w (v q.1 * (t q.1)⁻¹)).prod

theorem continuous_wp (hw : Continuous w) (t : I → SUN N) : ∀ p : List (I × Bool), Continuous fun v => wp w p t v
  | [] => continuous_const
  | q :: p => by
    have h : (fun v => wp w (q :: p) t v) = fun v : I → SUN N => w (v q.1 * (t q.1)⁻¹) * wp w p t v := by funext v; simp [wp]
    rw [h]; exact (hw.comp ((continuous_apply q.1).mul continuous_const)).mul (continuous_wp hw t p)

/-- **The weights on a word put the targets in its place**, one factor `k` a link. -/
theorem glue_word (m : Cut.Mode w) (hw : Continuous w) (t : I → SUN N) (H : C(I → SUN N, ℝ)) : ∀ (p : List (I × Bool)), (p.map Prod.fst).Nodup → (∀ i ∈ p.map Prod.fst, ∀ v g, H (update v i g) = H v) → ∀ Q : SUN N,
    ∫ v, m.χ (hol v p * Q) * (wp w p t v * H v) ∂pr (sunHaar N) I = m.k ^ p.length * m.χ (hol t p * Q) * ∫ v, H v ∂pr (sunHaar N) I
  | [], _, _, Q => by simp [wp, hol, integral_const_mul]
  | (j, s) :: p, hp, hH, Q => by
    have h2 : j ∉ p.map Prod.fst := (List.nodup_cons.1 hp).1
    have hp' := (List.nodup_cons.1 hp).2
    let f : C(I → SUN N, ℝ) := ⟨fun v => m.χ (hol v ((j, s) :: p) * Q) * (wp w ((j, s) :: p) t v * H v),
      (m.cont.comp ((continuous_hol _).mul continuous_const)).mul ((continuous_wp hw t _).mul H.continuous)⟩
    have hwp : ∀ v g, wp w ((j, s) :: p) t (update v j g) = w (g * (t j)⁻¹) * wp w p t v := fun v g => by
      have e : ∀ q ∈ p, w (update v j g q.1 * (t q.1)⁻¹) = w (v q.1 * (t q.1)⁻¹) := fun q hq => by
        rw [update_of_ne (fun h => h2 (List.mem_map.2 ⟨q, hq, h⟩))]
      show (List.map _ ((j, s) :: p)).prod = _
      rw [List.map_cons, List.prod_cons, List.map_congr_left e, update_self]; rfl
    have hav : ∀ v, av (sunHaar N) j f v = m.k * (m.χ (hol v p * (Q * sgn s (t j))) * (wp w p t v * H v)) := fun v => by
      show ∫ g, m.χ (hol (update v j g) ((j, s) :: p) * Q) * (wp w ((j, s) :: p) t (update v j g) * H (update v j g)) ∂sunHaar N = _
      have e : ∀ g, m.χ (hol (update v j g) ((j, s) :: p) * Q) * (wp w ((j, s) :: p) t (update v j g) * H (update v j g)) =
          m.χ (sgn s g * (hol v p * Q)) * w (g * (t j)⁻¹) * (wp w p t v * H v) := fun g => by
        rw [hwp, hH j (by simp) v g]
        simp only [hol, hol_update h2, update_self, mul_assoc]
      simp only [e]
      rw [integral_mul_const, glue_link, mode_comm m (sgn s (t j)), mul_assoc (hol v p)]; ring
    calc ∫ v, m.χ (hol v ((j, s) :: p) * Q) * (wp w ((j, s) :: p) t v * H v) ∂pr (sunHaar N) I = ∫ v, av (sunHaar N) j f v ∂pr (sunHaar N) I := (integral_av (sunHaar N) j f).symm
      _ = m.k * (m.k ^ p.length * m.χ (hol t p * (Q * sgn s (t j))) * ∫ v, H v ∂pr (sunHaar N) I) := by
          simp only [hav]
          rw [integral_const_mul, glue_word m hw t H p hp' (fun i hi => hH i (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hi)) (Q * sgn s (t j))]
      _ = _ := by
          have e : m.χ (hol t p * (Q * sgn s (t j))) = m.χ (hol t ((j, s) :: p) * Q) := by
            rw [← mul_assoc, mode_comm]; simp only [hol, mul_assoc]
          rw [e, List.length_cons, pow_succ]; ring

end word

/-! ### The cut -/

section cut

variable {N : ℕ} {S : Type} [Fintype S] [DecidableEq S] (sh : Fin 3 → S → S) (F : Finset (S × Fin 3))

/-- The plaquette at `x` in the directions `i`, `j` contains a link of `F`. -/
def Touch (x : S) (i j : Fin 3) : Prop := (x, i) ∈ F ∨ (sh i x, j) ∈ F ∨ (sh j x, i) ∈ F ∨ (x, j) ∈ F

instance (x : S) (i j : Fin 3) : Decidable (Touch sh F x i j) := by unfold Touch; infer_instance

/-- The action of a slice without the plaquettes that touch `F`. -/
def sCut (U : Links N S) : ℝ := ∑ x : S, ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), if Touch sh F x i j then 0 else plaq N (sPlaq sh U x i j)

/-- The action between two slices without the plaquettes on `F`. -/
def tCut (U : Links N S) (W : Rungs N S) (V : Links N S) : ℝ := ∑ x : S, ∑ i : Fin 3, if (x, i) ∈ F then 0 else plaq N (tPlaq sh U W V x i)

theorem continuous_sCut : Continuous (sCut (N := N) sh F) := by
  unfold sCut sPlaq
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  split_ifs
  · exact continuous_const
  · exact (continuous_plaq N).comp (by fun_prop)

theorem continuous_tCut : Continuous fun p : (Links N S × Links N S) × Rungs N S => tCut sh F p.1.1 p.2 p.1.2 := by
  unfold tCut tPlaq
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun i _ => ?_
  split_ifs
  · exact continuous_const
  · exact (continuous_plaq N).comp (by fun_prop)

theorem sCut_le (U : Links N S) : sCut sh F U ≤ sAct sh U :=
  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by split_ifs; exacts [plaq_nonneg N _, le_rfl]

theorem tCut_le (U : Links N S) (W : Rungs N S) (V : Links N S) : tCut sh F U W V ≤ tAct sh U W V :=
  Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => by split_ifs; exacts [plaq_nonneg N _, le_rfl]

variable {F} in
theorem sCut_free {U U' : Links N S} (h : ∀ x i, (x, i) ∉ F → U x i = U' x i) : sCut sh F U = sCut sh F U' := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with ht
  · rfl
  · unfold Touch at ht
    push Not at ht
    obtain ⟨h1, h2, h3, h4⟩ := ht
    unfold sPlaq
    rw [h _ _ h1, h _ _ h2, h _ _ h3, h _ _ h4]

variable {F} in
theorem tCut_free {U U' V V' : Links N S} (W : Rungs N S) (h : ∀ x i, (x, i) ∉ F → U x i = U' x i) (h' : ∀ x i, (x, i) ∉ F → V x i = V' x i) : tCut sh F U W V = tCut sh F U' W V' := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  split_ifs with ht
  · rfl
  · unfold tPlaq; rw [h _ _ ht, h' _ _ ht]

theorem sCut_twist {c : S → Fin 3 → SUN N} (hc : CentralTwist sh c) (U : Links N S) : sCut sh F (twistLinks c U) = sCut sh F U := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  rw [sPlaq_twist' hc.central hc.shift U x (ne_of_lt (Finset.mem_filter.1 hj).2)]

theorem tCut_twist {c : S → Fin 3 → SUN N} (hc : CentralTwist sh c) (U : Links N S) (W : Rungs N S) (V : Links N S) : tCut sh F (twistLinks c U) W (twistLinks c V) = tCut sh F U W V := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  rw [tPlaq_twist' hc.central, plaq_conj]

theorem tCut_symm (U V : Links N S) (W : Rungs N S) : tCut sh F V (fun x => (W x)⁻¹) U = tCut sh F U W V := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  have h : plaq N (tPlaq sh V (fun x => (W x)⁻¹) U x i) = plaq N (tPlaq sh U W V x i) := by
    rw [← plaq_inv N (tPlaq sh U W V x i)]
    have h : (tPlaq sh U W V x i)⁻¹ = (W x) * ((W x)⁻¹ * (U x i * W (sh i x) * (V x i)⁻¹)) * (W x)⁻¹ := by unfold tPlaq; group
    rw [h, plaq_conj]
    congr 1
    unfold tPlaq; group
  rw [h]

/-- The time links of the cut kernel integrated out. -/
def stepCut (β : ℝ) (U V : Links N S) : ℝ := ∫ W, exp (-(β * tCut sh F U W V)) ∂rungHaar N S

theorem continuous_eCut (β : ℝ) : Continuous fun p : (Links N S × Links N S) × Rungs N S => exp (-(β * tCut sh F p.1.1 p.2 p.1.2)) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_tCut sh F)).neg

theorem continuous_stepCut (β : ℝ) : Continuous fun p : Links N S × Links N S => stepCut sh F β p.1 p.2 := by
  unfold stepCut
  have h := continuous_parametric_integral_of_continuous (μ := rungHaar N S) (s := Set.univ)
    (f := fun (p : Links N S × Links N S) (W : Rungs N S) => exp (-(β * tCut sh F p.1 W p.2))) (continuous_eCut sh F β) isCompact_univ
  simpa using h

/-- **The kernel of the cut lattice.** -/
def cutL (β : ℝ) : C(Links N S × Links N S, ℝ) :=
  ⟨fun p => exp (-(β / 2 * sCut sh F p.1)) * stepCut sh F β p.1 p.2 * exp (-(β / 2 * sCut sh F p.2)),
    ((Real.continuous_exp.comp (continuous_const.mul ((continuous_sCut sh F).comp continuous_fst)).neg).mul (continuous_stepCut sh F β)).mul
      (Real.continuous_exp.comp (continuous_const.mul ((continuous_sCut sh F).comp continuous_snd)).neg)⟩

theorem cutL_apply (β : ℝ) (U V : Links N S) : cutL sh F β (U, V) = exp (-(β / 2 * sCut sh F U)) * stepCut sh F β U V * exp (-(β / 2 * sCut sh F V)) := rfl

theorem icW {f : Rungs N S → ℝ} (hf : Continuous f) : Integrable f (rungHaar N S) := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem eCut_W (β : ℝ) (U V : Links N S) : Continuous fun W : Rungs N S => exp (-(β * tCut sh F U W V)) :=
  (continuous_eCut sh F β).comp (f := fun W : Rungs N S => ((U, V), W)) (by fun_prop)

theorem cutL_symm (β : ℝ) (U V : Links N S) : cutL sh F β (U, V) = cutL sh F β (V, U) := by
  have h : stepCut sh F β U V = stepCut sh F β V U := by
    unfold stepCut
    rw [← rungHaar_inv.integral_comp' (f := rungInv N S)]
    refine integral_congr_ae (Eventually.of_forall fun W => ?_)
    show exp (-(β * tCut sh F U (fun x => (W x)⁻¹) V)) = _
    rw [tCut_symm]
  rw [cutL_apply, cutL_apply, h]; ring

theorem cutL_pos (β : ℝ) (p : Links N S × Links N S) : 0 < cutL sh F β p :=
  mul_pos (mul_pos (exp_pos _) (integral_exp_pos (icW (eCut_W sh F β p.1 p.2)))) (exp_pos _)

variable {F} in
theorem cutL_free (β : ℝ) {U U' : Links N S} (h : ∀ x i, (x, i) ∉ F → U x i = U' x i) (V : Links N S) : cutL sh F β (U, V) = cutL sh F β (U', V) := by
  rw [cutL_apply, cutL_apply, sCut_free sh h]
  unfold stepCut
  simp only [tCut_free sh (F := F) (V := V) (V' := V) _ h fun _ _ _ => rfl]

theorem cutL_twist (β : ℝ) {c : S → Fin 3 → SUN N} (hc : CentralTwist sh c) (U V : Links N S) : cutL sh F β (twistLinks c U, twistLinks c V) = cutL sh F β (U, V) := by
  rw [cutL_apply, cutL_apply, sCut_twist sh F hc, sCut_twist sh F hc]
  unfold stepCut
  simp only [tCut_twist sh F hc]

/-- **The kernel of the lattice is at most the cut kernel.** -/
theorem kernel_le_cutL {β : ℝ} (hβ : 0 ≤ β) (p : Links N S × Links N S) : siteKernel N sh β p ≤ cutL sh F β p := by
  obtain ⟨U, V⟩ := p
  rw [siteKernel_apply, cutL_apply]
  have h1 : ∀ U : Links N S, exp (-(β / 2 * sAct sh U)) ≤ exp (-(β / 2 * sCut sh F U)) := fun U => exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (sCut_le sh F U) (by linarith)))
  have h2 : stepKernel sh β U V ≤ stepCut sh F β U V := by
    refine integral_mono (icW ((continuous_stepIntegrand sh β).comp (f := fun W : Rungs N S => ((U, V), W)) (by fun_prop))) (icW (eCut_W sh F β U V)) fun W => ?_
    exact exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (tCut_le sh F U W V) hβ))
  have h3 : 0 ≤ stepKernel sh β U V := integral_nonneg fun W => (exp_pos _).le
  exact mul_le_mul (mul_le_mul (h1 U) h2 h3 (exp_pos _).le) (h1 V) (exp_pos _).le (mul_nonneg (exp_pos _).le (h3.trans h2))

end cut

/-! ### The trial state -/

section trial

variable {N : ℕ} [NeZero N] {S : Type} [Fintype S] [DecidableEq S] (sh : Fin 3 → S → S) {β : ℝ}

/-- The links of a slice in one row. -/
def fl (U : Links N S) : S × Fin 3 → SUN N := fun l => U l.1 l.2

/-- And back. -/
def cur (v : S × Fin 3 → SUN N) : Links N S := fun x i => v (x, i)

theorem continuous_cur : Continuous (cur (N := N) (S := S)) := continuous_pi fun x => continuous_pi fun i => continuous_apply (x, i)

theorem integral_cur (Φ : Links N S → ℝ) : ∫ v, Φ (cur v) ∂pr (sunHaar N) (S × Fin 3) = ∫ U, Φ U ∂linkHaar N S :=
  (measurePreserving_curry (ι := S) (κ := Fin 3) (sunHaar N)).integral_comp' (f := MeasurableEquiv.curry S (Fin 3) (SUN N)) fun U => Φ U

/-- `Re tr` along a word. -/
def ell (p : List ((S × Fin 3) × Bool)) : C(Links N S, ℝ) :=
  ⟨fun U => qt N (hol (fl U) p), (qt N).continuous.comp ((continuous_hol p).comp (continuous_pi fun l => (continuous_apply l.2).comp (continuous_apply l.1)))⟩

/-- The links of a word. -/
def lk (p : List ((S × Fin 3) × Bool)) : Finset (S × Fin 3) := (p.map Prod.fst).toFinset

/-- The weight left out by the cut. -/
def sig (β : ℝ) (p : List ((S × Fin 3) × Bool)) (U : Links N S) : ℝ := exp (-(β / 2 * (sAct sh U - sCut sh (lk p) U)))

theorem continuous_sig (p : List ((S × Fin 3) × Bool)) : Continuous (sig (N := N) sh β p) :=
  Real.continuous_exp.comp (continuous_const.mul ((continuous_sAct sh).sub (continuous_sCut sh _))).neg

theorem sig_pos (p : List ((S × Fin 3) × Bool)) (U : Links N S) : 0 < sig sh β p U := exp_pos _

/-- The weight of the time plaquettes, those on the word apart. -/
theorem time_split (hβ : 0 ≤ β) {p : List ((S × Fin 3) × Bool)} (hp : (p.map Prod.fst).Nodup) (U : Links N S) (W : Rungs N S) (V : Links N S) :
    exp (-(β * tAct sh U W V)) = exp (-(β * tCut sh (lk p) U W V)) * wp (wilson N hβ).w p (fl (turn sh (fun x => (W x)⁻¹) U)) (fl V) := by
  have h1 : tAct sh U W V = tCut sh (lk p) U W V + ∑ l ∈ lk p, plaq N (tPlaq sh U W V l.1 l.2) := by
    have e : ∑ l ∈ lk p, plaq N (tPlaq sh U W V l.1 l.2) = ∑ x : S, ∑ i : Fin 3, if (x, i) ∈ lk p then plaq N (tPlaq sh U W V x i) else 0 := by
      rw [← Fintype.sum_prod_type' (f := fun x i => if (x, i) ∈ lk p then plaq N (tPlaq sh U W V x i) else 0), Finset.sum_ite_mem, Finset.univ_inter]
    rw [e, tCut, tAct, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have h2 : wp (wilson N hβ).w p (fl (turn sh (fun x => (W x)⁻¹) U)) (fl V) = ∏ l ∈ lk p, exp (-(β * plaq N (tPlaq sh U W V l.1 l.2))) := by
    unfold lk
    rw [List.prod_toFinset _ hp, List.map_map]
    unfold wp
    congr 1
    refine List.map_congr_left fun q _ => ?_
    show exp (-(β * plaq N (V q.1.1 q.1.2 * ((W q.1.1)⁻¹ * U q.1.1 q.1.2 * ((W (sh q.1.2 q.1.1))⁻¹)⁻¹)⁻¹))) = exp (-(β * plaq N (tPlaq sh U W V q.1.1 q.1.2)))
    rw [← plaq_conj N (W q.1.1) (V q.1.1 q.1.2 * _)]
    congr 4
    unfold tPlaq; group
  rw [h2, ← exp_sum, ← exp_add, h1, Finset.sum_neg_distrib, ← Finset.mul_sum]
  congr 1; ring

/-- **The full step on the trial state**, exactly. -/
theorem act_word (hβ : 0 ≤ β) {p : List ((S × Fin 3) × Bool)} (hp : (p.map Prod.fst).Nodup) (hg : ∀ g (U : Links N S), ell p (turn sh g U) = ell p U) {χ ψ : C(Links N S, ℝ)} {lc : ℝ}
    (hχ : act (linkHaar N S) (cutL sh (lk p) β) χ = lc • χ) (hfree : ∀ U U' : Links N S, (∀ x i, (x, i) ∉ lk p → U x i = U' x i) → χ U = χ U') (hψ : ∀ V, ψ V = ell p V * χ V / sig sh β p V) (U : Links N S) :
    act (linkHaar N S) (siteKernel N sh β) ψ U = (Cut.quarkMode N hβ).k ^ p.length * lc * (sig sh β p U * (ell p U * χ U)) := by
  set F := lk p with hF
  set k := (Cut.quarkMode N hβ).k
  let G : C(Links N S, ℝ) := ⟨fun V => exp (-(β / 2 * sCut sh F V)) * χ V, (Real.continuous_exp.comp (continuous_const.mul (continuous_sCut sh F)).neg).mul χ.continuous⟩
  have hG : ∀ U U' : Links N S, (∀ x i, (x, i) ∉ F → U x i = U' x i) → G U = G U' := fun U U' h => by
    show exp (-(β / 2 * sCut sh F U)) * χ U = exp (-(β / 2 * sCut sh F U')) * χ U'
    rw [sCut_free sh h, hfree U U' h]
  -- at fixed time links
  have key : ∀ W : Rungs N S, ∫ V, exp (-(β * tAct sh U W V)) * (ell p V * G V) ∂linkHaar N S = k ^ p.length * ell p U * ∫ V, exp (-(β * tCut sh F U W V)) * G V ∂linkHaar N S := fun W => by
    have cH : Continuous fun V : Links N S => exp (-(β * tCut sh F U W V)) * G V :=
      ((continuous_eCut sh F β).comp (f := fun V : Links N S => ((U, V), W)) (by fun_prop)).mul G.continuous
    let H : C(S × Fin 3 → SUN N, ℝ) := ⟨fun v => exp (-(β * tCut sh F U W (cur v))) * G (cur v), cH.comp continuous_cur⟩
    have hH : ∀ i ∈ p.map Prod.fst, ∀ v g, H (update v i g) = H v := fun i hi v g => by
      have h : ∀ x j, (x, j) ∉ F → cur (update v i g) x j = cur v x j := fun x j hx => by
        show update v i g (x, j) = v (x, j)
        exact update_of_ne (fun e => hx (by rw [hF, e]; exact List.mem_toFinset.2 hi)) _ _
      show exp (-(β * tCut sh F U W (cur (update v i g)))) * G (cur (update v i g)) = exp (-(β * tCut sh F U W (cur v))) * G (cur v)
      rw [tCut_free sh (F := F) (U := U) (U' := U) W (fun _ _ _ => rfl) h, hG _ _ h]
    have h1 := glue_word (Cut.quarkMode N hβ) (wilson N hβ).cont (fl (turn sh (fun x => (W x)⁻¹) U)) H p hp hH 1
    simp only [mul_one] at h1
    have h2 : (Cut.quarkMode N hβ).χ (hol (fl (turn sh (fun x => (W x)⁻¹) U)) p) = ell p U := hg _ U
    rw [h2] at h1
    rw [← integral_cur, ← integral_cur (fun V => exp (-(β * tCut sh F U W V)) * G V)]
    refine Eq.trans ?_ h1
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only
    rw [time_split sh hβ hp]
    show _ * wp _ p _ v * (qt N (hol v p) * G (cur v)) = qt N (hol v p) * (wp _ p _ v * (exp (-(β * tCut sh F U W (cur v))) * G (cur v)))
    ring
  have cj : Continuous fun q : Links N S × Rungs N S => exp (-(β * tAct sh U q.2 q.1)) * (ell p q.1 * G q.1) :=
    ((continuous_stepIntegrand sh β).comp (f := fun q : Links N S × Rungs N S => ((U, q.1), q.2)) (by fun_prop)).mul (((ell p).continuous.comp continuous_fst).mul (G.continuous.comp continuous_fst))
  have cj' : Continuous fun q : Links N S × Rungs N S => exp (-(β * tCut sh F U q.2 q.1)) * G q.1 :=
    ((continuous_eCut sh F β).comp (f := fun q : Links N S × Rungs N S => ((U, q.1), q.2)) (by fun_prop)).mul (G.continuous.comp continuous_fst)
  have s1 : ∫ V, stepKernel sh β U V * (ell p V * G V) ∂linkHaar N S = ∫ W, ∫ V, exp (-(β * tAct sh U W V)) * (ell p V * G V) ∂linkHaar N S ∂rungHaar N S := by
    rw [← integral_integral_swap (cj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact integral_congr_ae (Eventually.of_forall fun V => (integral_mul_const _ _).symm)
  have s2 : ∫ V, stepCut sh F β U V * G V ∂linkHaar N S = ∫ W, ∫ V, exp (-(β * tCut sh F U W V)) * G V ∂linkHaar N S ∂rungHaar N S := by
    rw [← integral_integral_swap (cj'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact integral_congr_ae (Eventually.of_forall fun V => (integral_mul_const _ _).symm)
  have s3 : lc * χ U = exp (-(β / 2 * sCut sh F U)) * ∫ V, stepCut sh F β U V * G V ∂linkHaar N S := by
    have h1 : lc * χ U = ∫ V, cutL sh F β (U, V) * χ V ∂linkHaar N S := by rw [← act_apply, hχ]; rfl
    rw [h1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    simp only
    rw [cutL_apply]
    show _ = exp (-(β / 2 * sCut sh F U)) * (stepCut sh F β U V * (exp (-(β / 2 * sCut sh F V)) * χ V))
    ring
  have hs : ∀ V : Links N S, exp (-(β / 2 * sAct sh V)) = sig sh β p V * exp (-(β / 2 * sCut sh F V)) := fun V => by
    unfold sig; rw [← exp_add]; congr 1; ring
  rw [act_apply]
  have s4 : ∫ V, siteKernel N sh β (U, V) * ψ V ∂linkHaar N S = exp (-(β / 2 * sAct sh U)) * ∫ V, stepKernel sh β U V * (ell p V * G V) ∂linkHaar N S := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun V => ?_)
    simp only
    rw [siteKernel_apply, hψ, hs V]
    show _ = exp (-(β / 2 * sAct sh U)) * (stepKernel sh β U V * (ell p V * (exp (-(β / 2 * sCut sh F V)) * χ V)))
    have := (sig_pos sh p V (β := β)).ne'
    field_simp
  rw [s4, s1]
  simp only [key]
  rw [integral_const_mul, ← s2, hs U]
  calc sig sh β p U * exp (-(β / 2 * sCut sh F U)) * (k ^ p.length * ell p U * ∫ V, stepCut sh F β U V * G V ∂linkHaar N S) =
        k ^ p.length * sig sh β p U * ell p U * (exp (-(β / 2 * sCut sh F U)) * ∫ V, stepCut sh F β U V * G V ∂linkHaar N S) := by ring
    _ = _ := by rw [← s3]; ring

end trial

end RH.ColourClimb

end
