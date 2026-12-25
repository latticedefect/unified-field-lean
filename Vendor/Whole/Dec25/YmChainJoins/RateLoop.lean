import Vendor.Whole.Dec25.YmChainJoins.RateTrace
import Vendor.Whole.Dec25.YmChainJoins.RateVolume

/-!
# The complex trace of a Polyakov loop: its second moment for `SU(N)`, and all parallel loops at once

`ctr g = tr g / N ∈ ℂ`.

* `unit_cvec`: the `2N²` real coordinates of a matrix make `Unit'` for every `SU(N)`, `N ≥ 1` (`FixedBox.unit_quat` is `SU(2)`).
* **`loop_norm_moment_ge`**: on a line of even length, at every coupling, `⟨|tr P / N|²⟩ ≥ 1/N²`. (With the real part alone
  the constant would be `1/(2N²)`, the general form of `loop_moment_ge`; for `N = 2` both read `1/4`.)
* **`polyakov_sq_ge_quarter`**: for `SU(2)`, the mean of `(tr P / 2)²` is at least `1/4` at every coupling: the normalised form
  of `loop_moment_ge`.
* `loops_step`: one time step moves all parallel loops of length `a` together by at most `2a` times its action:
  `∑_r |t(P_r) - t(P'_r)|² ≤ 2a · tAct`. (`FixedBox.loop_step` has `2a²` for one loop.) The loops use disjoint plaquettes.
* **`twAt_loop_le`**: the twisted partition function of the box `n × a × b × c` for a central `z` with `ctr (z g) = ω ctr g` is at
  most `(1 - 1/N² + ε) Z + exp(-(β / (2a)) |1 - ω|² b c ε / n)`: the exponent is the classical action of the twist.

Used by name: `halves`' pattern, `loopZ_halves`, `obs_congr`, `obs_loop`, `loop_moment_slice`, `loop_moment_ge`, `sline_twist`,
`iterate_rotate`, `twAt_le_of_charges`. The proofs of `loop_form_ge` and `moment_form_ge` repeat those of `loop_sq_ge` and
`loop_moment_ge` with a general positive form in place of a square of an inner product; the form is what is new.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000

noncomputable section

namespace RH.YmChainJoins

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.OneBox RH.CentreFlux
open scoped ComplexConjugate

/-! ## The matrix entries as unit vectors -/

section entries

variable {N : ℕ}

/-- A matrix entry over `√N`. -/
def ent (i : Fin N × Fin N) (g : SUN N) : ℂ := (g : Matrix (Fin N) (Fin N) ℂ) i.1 i.2 / (√(N : ℝ) : ℂ)

/-- The normalized trace. -/
def ctr (g : SUN N) : ℂ := Matrix.trace (g : Matrix (Fin N) (Fin N) ℂ) / N

theorem continuous_ent (i : Fin N × Fin N) : Continuous (ent (N := N) i) :=
  (continuous_subtype_val.matrix_elem i.1 i.2).div_const _

theorem continuous_ctr : Continuous (ctr (N := N)) := (continuous_subtype_val.matrix_trace).div_const _

theorem ctr_re (g : SUN N) : (ctr g).re = 1 - plaq N g := by
  unfold ctr plaq
  rw [Complex.div_natCast_re]; ring

theorem sqrt_mul_c (N : ℕ) : ((√(N : ℝ) : ℝ) : ℂ) * ((√(N : ℝ) : ℝ) : ℂ) = N := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg N), Complex.ofReal_natCast]

theorem ctr_inner (g h : SUN N) : ctr (g⁻¹ * h) = ∑ i, conj (ent i g) * ent i h := by
  have e : ∀ i : Fin N × Fin N, conj (ent i g) * ent i h =
      conj ((g : Matrix (Fin N) (Fin N) ℂ) i.1 i.2) * (h : Matrix (Fin N) (Fin N) ℂ) i.1 i.2 / N := fun i => by
    unfold ent
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, sqrt_mul_c]
  simp only [e]
  rw [← Finset.sum_div, Fintype.sum_prod_type_right]
  unfold ctr
  congr 1

variable [NeZero N]

theorem ctr_one : ctr (1 : SUN N) = 1 := by
  unfold ctr
  show Matrix.trace (1 : Matrix (Fin N) (Fin N) ℂ) / N = 1
  rw [Matrix.trace_one, Fintype.card_fin, div_self (Nat.cast_ne_zero.2 (NeZero.ne N))]

theorem ent_self (g : SUN N) : ∑ i, ‖ent i g‖ ^ 2 = 1 := by
  have h := ctr_inner g g
  rw [inv_mul_cancel, ctr_one] at h
  have h2 : ((∑ i, ‖ent i g‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [h, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_pow, ← Complex.conj_mul']
  exact_mod_cast h2

/-- The real coordinates of an element of `SU(N)`. -/
def cvec (j : (Fin N × Fin N) × Bool) (g : SUN N) : ℝ := if j.2 then (ent j.1 g).re else (ent j.1 g).im

theorem unit_cvec : Unit' (cvec (N := N)) where
  cont j := by
    unfold cvec
    split_ifs
    · exact Complex.continuous_re.comp (continuous_ent _)
    · exact Complex.continuous_im.comp (continuous_ent _)
  inner g h := by
    rw [← ctr_re, ctr_inner, Complex.re_sum]
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp [cvec]
  one := by
    have h := ctr_re (1 : SUN N)
    rw [ctr_one, Complex.one_re] at h
    linarith

theorem card_cvec : Fintype.card ((Fin N × Fin N) × Bool) = 2 * N ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

theorem norm_ctr_le (g : SUN N) : ‖ctr g‖ ≤ 1 := by
  have h := ctr_inner 1 g
  rw [inv_one, one_mul] at h
  have h1 : ‖ctr g‖ ≤ ∑ i, ‖ent i (1 : SUN N)‖ * ‖ent i g‖ := by
    rw [h]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_conj]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖ent i (1 : SUN N)‖) fun i => ‖ent i g‖
  rw [ent_self, ent_self, one_mul] at h2
  have h3 : 0 ≤ ∑ i, ‖ent i (1 : SUN N)‖ * ‖ent i g‖ :=
    Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-- **The normalized trace is Lipschitz for the length.** -/
theorem ctr_diff (g h : SUN N) : ‖ctr g - ctr h‖ ^ 2 ≤ len N (g * h⁻¹) ^ 2 := by
  have e0 : 2 * plaq N (g * h⁻¹) = ∑ i, ‖ent i h - ent i g‖ ^ 2 := by
    rw [plaq_mul_comm, two_plaq unit_cvec, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [cvec, if_true, Complex.sub_re, Complex.sub_im]
    simp
    ring
  rw [len_sq, e0]
  have h1 := ctr_inner 1 g
  have h2 := ctr_inner 1 h
  rw [inv_one, one_mul] at h1 h2
  have h3 : ‖ctr g - ctr h‖ ≤ ∑ i, ‖ent i (1 : SUN N)‖ * ‖ent i h - ent i g‖ := by
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [← mul_sub, norm_mul, Complex.norm_conj, norm_sub_rev]
  have h4 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖ent i (1 : SUN N)‖) fun i => ‖ent i h - ent i g‖
  rw [ent_self, one_mul] at h4
  exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans h4

theorem ctr_conj (g h : SUN N) : ctr (g * h * g⁻¹) = ctr h := by
  unfold ctr; rw [trace_conj_SUN]

/-- The centre multiplies the trace by a root of unity. -/
theorem ctr_centre (j : ℕ) (g : SUN N) : ctr (RH.ColourGlue.centre N ^ j * g) = RH.ColourGlue.root N ^ j * ctr g := by
  have h : ((RH.ColourGlue.centre N ^ j * g : SUN N) : Matrix (Fin N) (Fin N) ℂ) =
      RH.ColourGlue.root N ^ j • (g : Matrix (Fin N) (Fin N) ℂ) := by
    rw [coe_mul_SUN, SubmonoidClass.coe_pow]
    show (RH.ColourGlue.root N • (1 : Matrix (Fin N) (Fin N) ℂ)) ^ j * _ = _
    rw [smul_pow, one_pow, Matrix.smul_mul, Matrix.one_mul]
  unfold ctr
  rw [h, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

/-- The coordinates of `ent g ⊗ conj (ent g)`. -/
def wvec (α : ((Fin N × Fin N) × (Fin N × Fin N)) × Bool) (g : SUN N) : ℝ :=
  if α.2 then (ent α.1.1 g * conj (ent α.1.2 g)).re else (ent α.1.1 g * conj (ent α.1.2 g)).im

theorem continuous_wvec (α : ((Fin N × Fin N) × (Fin N × Fin N)) × Bool) : Continuous (wvec (N := N) α) := by
  have h : Continuous fun g : SUN N => ent α.1.1 g * conj (ent α.1.2 g) :=
    (continuous_ent _).mul (Complex.continuous_conj.comp (continuous_ent _))
  unfold wvec
  split_ifs
  · exact Complex.continuous_re.comp h
  · exact Complex.continuous_im.comp h

theorem norm_ctr_sq (g h : SUN N) : ‖ctr (g⁻¹ * h)‖ ^ 2 = ∑ α, wvec α g * wvec α h := by
  have e1 : ((‖ctr (g⁻¹ * h)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, conj (ent i g * conj (ent j g)) * (ent i h * conj (ent j h)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ctr_inner, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, Complex.conj_conj]; ring
  have e2 := congrArg Complex.re e1
  rw [Complex.ofReal_re] at e2
  rw [e2, Complex.re_sum]
  refine Eq.trans ?_ ((Fintype.sum_prod_type _).trans (Fintype.sum_prod_type _)).symm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [wvec, if_true, Complex.mul_re (conj _), Complex.conj_re, Complex.conj_im]
  simp
  ring

theorem wvec_diag (g : SUN N) : ∑ i, wvec ((i, i), true) g = 1 := by
  rw [← ent_self g]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [wvec, if_true]
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end entries

/-! ## A positive form of two halves -/

/-- `∫∫ ∑_α w_α(A) w_α(h) f(A) f(h) ≥ (1/M) ∫∫ f(A) f(h)` when `M` of the functions `w_α` add up to `1`. -/
theorem form_halves {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
    [BorelSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] {κ ι : Type} [Fintype κ] [Fintype ι] {w : κ → Y → ℝ}
    (hw : ∀ α, Continuous (w α)) {e : ι → κ} (he : Function.Injective e) (h1 : ∀ y, ∑ i, w (e i) y = 1) {f : Y → ℝ}
    (hf : Continuous f) :
    ∫ A, ∫ h, f A * f h ∂ν ∂ν ≤ Fintype.card ι * ∫ A, ∫ h, (∑ α, w α A * w α h) * (f A * f h) ∂ν ∂ν := by
  classical
  set m : κ → ℝ := fun α => ∫ y, w α y * f y ∂ν with hm
  have ci : ∀ α, Continuous fun y => w α y * f y := fun α => (hw α).mul hf
  have e1 : ∫ A, ∫ h, (∑ α, w α A * w α h) * (f A * f h) ∂ν ∂ν = ∑ α, m α ^ 2 := by
    have h3 : ∀ A, ∫ h, (∑ α, w α A * w α h) * (f A * f h) ∂ν = ∑ α, (w α A * f A) * m α := fun A => by
      have h2 : ∀ h, (∑ α, w α A * w α h) * (f A * f h) = ∑ α, (w α A * f A) * (w α h * f h) := fun h => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ => by ring
      simp only [h2]
      rw [integral_finsetSum (f := fun α h => (w α A * f A) * (w α h * f h)) _ fun α _ => cintF ν (continuous_const.mul (ci α))]
      exact Finset.sum_congr rfl fun α _ => integral_const_mul _ _
    simp only [h3]
    rw [integral_finsetSum (f := fun α A => (w α A * f A) * m α) _ fun α _ => cintF ν ((ci α).mul continuous_const)]
    exact Finset.sum_congr rfl fun α _ => by rw [integral_mul_const, sq]
  have e2 : ∫ A, ∫ h, f A * f h ∂ν ∂ν = (∑ i, m (e i)) ^ 2 := by
    have h2 : ∑ i, m (e i) = ∫ y, f y ∂ν := by
      rw [← integral_finsetSum _ fun i _ => cintF ν (ci (e i))]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [← Finset.sum_mul, h1, one_mul]
    rw [h2, sq, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun A => integral_const_mul _ _)
  rw [e1, e2]
  calc (∑ i, m (e i)) ^ 2 ≤ Fintype.card ι * ∑ i, m (e i) ^ 2 := by
        have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) fun i => m (e i)
        simpa using this
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [← Finset.sum_image (s := Finset.univ) (g := e) (f := fun α => m α ^ 2) fun a _ b _ h => he h]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

section chain

variable {N : ℕ} {S : Type} [Fintype S] (sh : Fin 3 → S → S) (β : ℝ)
  {κ ι : Type} [Fintype κ] [Fintype ι] {w : κ → SUN N → ℝ} {e : ι → κ} {f : SUN N → ℝ}

/-- `loop_sq_ge` for a positive form: at least `1/M` on every even closed chain. -/
theorem loop_form_ge (hw : ∀ α, Continuous (w α)) (he : Function.Injective e) (h1 : ∀ g, ∑ i, w (e i) g = 1)
    (hf : ∀ g h, f (g⁻¹ * h) ^ 2 = ∑ α, w α g * w α h) (hfc : Continuous f) (m : ℕ) (p : S) :
    loopZ (N := N) sh β (m + m + 1) (fun _ => 1) ≤
      Fintype.card ι * loopZ (N := N) sh β (m + m + 1) fun h => f (h p) ^ 2 := by
  rw [loopZ_halves sh β m continuous_const, loopZ_halves sh β m (Φ := fun h : Rungs N S => f (h p) ^ 2) (by fun_prop)]
  set ℓ := iter (pairM N S) (loopKer (N := N) sh β) m with hℓ
  have cℓ := ℓ.continuous
  have c1 : Continuous fun q : ((Links N S × Rungs N S × Links N S) × Rungs N S) × Rungs N S =>
      (1 : ℝ) * (ℓ ((q.1.2, q.1.1.1), q.1.1.2) * ℓ ((q.2, q.1.1.1), q.1.1.2)) := by fun_prop
  have c2 : Continuous fun q : ((Links N S × Rungs N S × Links N S) × Rungs N S) × Rungs N S =>
      f ((q.1.2 p)⁻¹ * q.2 p) ^ 2 * (ℓ ((q.1.2, q.1.1.1), q.1.1.2) * ℓ ((q.2, q.1.1.1), q.1.1.2)) := by fun_prop
  have d1 := contF (rungHaar N S) (f := fun (q : Links N S × Rungs N S × Links N S) A => ∫ h,
    (1 : ℝ) * (ℓ ((A, q.1), q.2) * ℓ ((h, q.1), q.2)) ∂rungHaar N S) (contF (rungHaar N S)
      (f := fun (q : (Links N S × Rungs N S × Links N S) × Rungs N S) h =>
        (1 : ℝ) * (ℓ ((q.2, q.1.1), q.1.2) * ℓ ((h, q.1.1), q.1.2))) c1)
  have d2 := contF (rungHaar N S) (f := fun (q : Links N S × Rungs N S × Links N S) A => ∫ h,
    f ((A p)⁻¹ * h p) ^ 2 * (ℓ ((A, q.1), q.2) * ℓ ((h, q.1), q.2)) ∂rungHaar N S) (contF (rungHaar N S)
      (f := fun (q : (Links N S × Rungs N S × Links N S) × Rungs N S) h =>
        f ((q.2 p)⁻¹ * h p) ^ 2 * (ℓ ((q.2, q.1.1), q.1.2) * ℓ ((h, q.1.1), q.1.2))) c2)
  have e1 := contF (pairM N S) (f := fun (U : Links N S) (y : Rungs N S × Links N S) => ∫ A, ∫ h,
    (1 : ℝ) * (ℓ ((A, U), y) * ℓ ((h, U), y)) ∂rungHaar N S ∂rungHaar N S) d1
  have e2 := contF (pairM N S) (f := fun (U : Links N S) (y : Rungs N S × Links N S) => ∫ A, ∫ h,
    f ((A p)⁻¹ * h p) ^ 2 * (ℓ ((A, U), y) * ℓ ((h, U), y)) ∂rungHaar N S ∂rungHaar N S) d2
  rw [← integral_const_mul]
  refine integral_mono (cintF _ e1) (cintF _ (continuous_const.mul e2)) fun U => ?_
  simp only
  rw [← integral_const_mul]
  refine integral_mono (cintF _ (d1.comp (f := fun y => (U, y)) (by fun_prop)))
    (cintF _ (continuous_const.mul (d2.comp (f := fun y => (U, y)) (by fun_prop)))) fun y => ?_
  have h := form_halves (rungHaar N S) (w := fun α (A : Rungs N S) => w α (A p))
    (fun α => (hw α).comp (continuous_apply p)) he (fun A => h1 (A p)) (f := fun A => ℓ ((A, U), y)) (by fun_prop)
  simp only [one_mul, hf]
  exact h

/-- `loop_moment_ge` for a positive form. -/
theorem moment_form_ge (hw : ∀ α, Continuous (w α)) (he : Function.Injective e) (h1 : ∀ g, ∑ i, w (e i) g = 1)
    (hf : ∀ g h, f (g⁻¹ * h) ^ 2 = ∑ α, w α g * w α h) (hfc : Continuous f)
    (n m b c : ℕ) (t : Fin n) (y : Fin b) (u : Fin c) :
    boxZ N β n (m + m + 2) b c ≤ Fintype.card ι * loopMoment N β f n (m + m + 2) b c (t, 0, y, u) := by
  set k := m + m + 1 with hk
  set e' : Fin n × Fin (k + 1) × Fin b × Fin c ≃ ZMod (k + 1) × Fin n × Fin b × Fin c :=
    ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩ with he'
  have h : ∀ (μ : Fin 4) (x : Fin n × Fin (k + 1) × Fin b × Fin c),
      e' (boxSh n (k + 1) b c μ x) = timeSh (k + 1) (sliceSh n b c) (Equiv.swap 0 1 μ) (e' x) := fun μ x => by
    fin_cases μ
    · rfl
    · exact Prod.ext (finRotate_apply x.2.1) rfl
    · rfl
    · rfl
  have hZ : boxZ N β n (k + 1) b c = loopZ (N := N) (sliceSh n b c) β k fun _ => 1 := by
    rw [← obs_loop (sliceSh n b c) β k continuous_const]
    have := obs_congr (N := N) _ (timeSh (k + 1) (sliceSh n b c)) e' (Equiv.swap 0 1) h β fun _ => 1
    refine Eq.trans ?_ this
    unfold boxZ siteZ
    simp only [one_mul]
  have hM : loopMoment N β f n (k + 1) b c (t, 0, y, u) =
      loopZ (sliceSh n b c) β k fun h => f (h (t, y, u)) ^ 2 := by
    rw [← obs_loop (sliceSh n b c) β k (Φ := fun h => f (h (t, y, u)) ^ 2)
      ((hfc.comp (f := fun h : Rungs N _ => h (t, y, u)) (continuous_apply (t, y, u))).pow 2)]
    unfold loopMoment
    rw [obs_congr _ (timeSh (k + 1) (sliceSh n b c)) e' (Equiv.swap 0 1) h β]
    simp only [line4_congr _ (timeSh (k + 1) (sliceSh n b c)) e' (Equiv.swap 0 1) h]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only
    congr 3
    exact line4_loop (sliceSh n b c) k U (t, y, u)
  show boxZ N β n (k + 1) b c ≤ _ * loopMoment N β f n (k + 1) b c (t, 0, y, u)
  rw [hZ, hM]
  exact loop_form_ge (sliceSh n b c) β hw he h1 hf hfc m (t, y, u)

end chain

/-- **`⟨|tr P / N|²⟩ ≥ 1/N²`** for the Polyakov loop on a line of even length, at every coupling, for every `SU(N)`. -/
theorem loop_norm_moment_ge (N : ℕ) [NeZero N] (β : ℝ) (n m b c : ℕ) (t : Fin n) (y : Fin b) (u : Fin c) :
    boxZ N β n (m + m + 2) b c ≤
      (N : ℝ) ^ 2 * loopMoment N β (fun g => ‖ctr g‖) n (m + m + 2) b c (t, 0, y, u) := by
  have h := moment_form_ge (f := fun g : SUN N => ‖ctr g‖) β continuous_wvec
    (e := fun i : Fin N × Fin N => ((i, i), true)) (fun a b h => congrArg (fun q => q.1.1) h) wvec_diag norm_ctr_sq
    continuous_ctr.norm n m b c t y u
  have e : (Fintype.card (Fin N × Fin N) : ℝ) = (N : ℝ) ^ 2 := by
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  rwa [e] at h

/-- **The normalised statement for `SU(2)`**: the mean of `(tr P / 2)²`, `P` the Polyakov loop on a line of even length
`2m + 2`, in the Gibbs state of the box, is at least `1/4` at every coupling. -/
theorem polyakov_sq_ge_quarter (β : ℝ) (n m b c : ℕ) (t : Fin n) (y : Fin b) (u : Fin c) :
    1 / 4 ≤ (∫ U, ((Matrix.trace (line4 (boxSh n (m + m + 2) b c) U 1 (m + m + 2) (t, 0, y, u) :
        Matrix (Fin 2) (Fin 2) ℂ)).re / 2) ^ 2 * Real.exp (-(β * act4 (boxSh n (m + m + 2) b c) U))
          ∂confM 2 (Fin n × Fin (m + m + 2) × Fin b × Fin c)) / boxZ 2 β n (m + m + 2) b c := by
  have hZ : 0 < boxZ 2 β n (m + m + 2) b c := siteZ_pos _ β
  have h := loop_moment_ge (f := fun g => 1 - plaq 2 g) β unit_quat.cont unit_quat.self (fun g h => unit_quat.inner g h)
    (continuous_const.sub (continuous_plaq 2)) n m b c t y u
  rw [Fintype.card_fin] at h
  rw [le_div_iff₀ hZ]
  have e : loopMoment 2 β (fun g => 1 - plaq 2 g) n (m + m + 2) b c (t, 0, y, u) =
      ∫ U, ((Matrix.trace (line4 (boxSh n (m + m + 2) b c) U 1 (m + m + 2) (t, 0, y, u) :
        Matrix (Fin 2) (Fin 2) ℂ)).re / 2) ^ 2 * Real.exp (-(β * act4 (boxSh n (m + m + 2) b c) U))
          ∂confM 2 (Fin n × Fin (m + m + 2) × Fin b × Fin c) := by
    unfold loopMoment plaq
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only
    push_cast
    ring_nf
  rw [← e]
  push_cast at h
  linarith

/-! ## One step moves all parallel loops together -/

section step

variable {N : ℕ} {ι : Type} [Fintype ι] {v : ι → SUN N → ℝ} {S : Type} [Fintype S] (sh : Fin 3 → S → S)

/-- `line_close` with each time plaquette of the strip kept. -/
theorem line_close_sum (hv : Unit' v) (U : Links N S) (W : Rungs N S) (V : Links N S) (i : Fin 3) (k : ℕ) (p : S) :
    len N (W p * sline sh V i k p * (W ((sh i)^[k] p))⁻¹ * (sline sh U i k p)⁻¹) ≤
      ∑ j ∈ Finset.range k, len N (tPlaq sh U W V ((sh i)^[j] p) i) := by
  induction k generalizing p with
  | zero => simp [sline, len, hv.one]
  | succ k ih =>
    have e : W p * sline sh V i (k + 1) p * (W ((sh i)^[k + 1] p))⁻¹ * (sline sh U i (k + 1) p)⁻¹ =
        tPlaq sh U W V p i * (U p i * (W (sh i p) * sline sh V i k (sh i p) * (W ((sh i)^[k] (sh i p)))⁻¹ *
          (sline sh U i k (sh i p))⁻¹) * (U p i)⁻¹) := by
      rw [Function.iterate_succ_apply, sline, sline, tPlaq]; group
    rw [e]
    refine (len_mul_le hv _ _).trans ?_
    rw [len_conj, Finset.sum_range_succ']
    have := ih (sh i p)
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    linarith

/-- A lower bound of the action of a step bounds the transfer kernel. -/
theorem siteKernel_le_of_step {β : ℝ} (hβ : 0 ≤ β) {q D : ℝ} (hq : 0 < q) (U V : Links N S)
    (h : ∀ W, D ≤ q * tAct sh U W V) : siteKernel N sh β (U, V) ≤ Real.exp (-(β / q * D)) := by
  have h1 : stepKernel sh β U V ≤ Real.exp (-(β / q * D)) := by
    have hc : Continuous fun W : Rungs N S => Real.exp (-(β * tAct sh U W V)) :=
      (continuous_stepIntegrand sh β).comp (f := fun W : Rungs N S => ((U, V), W))
        (continuous_const.prodMk continuous_id)
    have hle : ∀ W : Rungs N S, Real.exp (-(β * tAct sh U W V)) ≤ Real.exp (-(β / q * D)) := fun W => by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [div_mul_eq_mul_div, div_le_iff₀ hq]
      have := mul_le_mul_of_nonneg_left (h W) hβ
      linarith
    have := integral_mono (cintF (rungHaar N S) hc) (integrable_const _) hle
    rw [integral_const, probReal_univ, one_smul] at this
    exact this
  have h3 : ∀ U : Links N S, Real.exp (-(β / 2 * sAct sh U)) ≤ 1 := fun U =>
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) (sAct_nonneg sh U)))
  rw [siteKernel_apply]
  have h0 : 0 < stepKernel sh β U V := stepKernel_pos β U V
  calc _ ≤ 1 * stepKernel sh β U V * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (h3 U) h0.le) (h3 V)
        (Real.exp_pos _).le (by positivity)
    _ ≤ _ := by linarith

end step

section loops

variable {N : ℕ} [NeZero N] (A b c : ℕ)

/-- The normalized trace of the loop of length `A + 1` through `(0, r)`. -/
def lp (U : Links N (Fin (A + 1) × Fin b × Fin c)) (r : Fin b × Fin c) : ℂ :=
  ctr (sline (sliceSh (A + 1) b c) U 0 (A + 1) (0, r))

theorem continuous_lp (r : Fin b × Fin c) : Continuous fun U : Links N (Fin (A + 1) × Fin b × Fin c) => lp A b c U r :=
  continuous_ctr.comp (continuous_sline _ _ _ _)

/-- The strips above the parallel loops are disjoint: together they have each time plaquette of the direction once. -/
theorem sum_strips (G : Fin (A + 1) × Fin b × Fin c → ℝ) :
    ∑ r : Fin b × Fin c, ∑ j ∈ Finset.range (A + 1), G ((sliceSh (A + 1) b c 0)^[j] (0, r)) = ∑ p, G p := by
  refine Eq.trans ?_ (Fintype.sum_prod_type_right _).symm
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => congrArg G ?_
  refine (iterate_rotate A b c j (0 : ZMod (A + 1)) r).trans (Prod.ext ?_ rfl)
  show (0 : ZMod (A + 1)) + ((j : ℕ) : ZMod (A + 1)) = _
  rw [zero_add]
  exact ZMod.natCast_zmod_val (n := A + 1) j

/-- **One step moves all parallel loops together by at most `2a` times its action.** -/
theorem loops_step (U : Links N (Fin (A + 1) × Fin b × Fin c)) (W : Rungs N (Fin (A + 1) × Fin b × Fin c))
    (V : Links N (Fin (A + 1) × Fin b × Fin c)) :
    ∑ r, ‖lp A b c U r - lp A b c V r‖ ^ 2 ≤ 2 * ((A + 1 : ℕ) : ℝ) * tAct (sliceSh (A + 1) b c) U W V := by
  set sh := sliceSh (A + 1) b c with hsh
  have h1 : ∀ r, ‖lp A b c U r - lp A b c V r‖ ^ 2 ≤
      ((A + 1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (A + 1), 2 * plaq N (tPlaq sh U W V ((sh 0)^[j] (0, r)) 0) := fun r => by
    have a1 := line_close_sum sh (unit_cvec (N := N)) U W V 0 (A + 1) (0, r)
    rw [closed_rotate] at a1
    have a2 := ctr_diff (W (0, r) * sline sh V 0 (A + 1) (0, r) * (W (0, r))⁻¹) (sline sh U 0 (A + 1) (0, r))
    rw [ctr_conj] at a2
    have a3 := pow_le_pow_left₀ (len_nonneg _) a1 2
    have a4 := sq_sum_le_card_mul_sum_sq (s := Finset.range (A + 1))
      (f := fun j => len N (tPlaq sh U W V ((sh 0)^[j] (0, r)) 0))
    simp only [len_sq, Finset.card_range] at a4
    rw [norm_sub_rev]
    rw [len_sq] at a2 a3
    exact a2.trans (a3.trans a4)
  refine (Finset.sum_le_sum fun r _ => h1 r).trans ?_
  rw [← Finset.mul_sum, sum_strips A b c fun p => 2 * plaq N (tPlaq sh U W V p 0), ← Finset.mul_sum]
  have h2 : ∑ p, plaq N (tPlaq sh U W V p 0) ≤ tAct sh U W V :=
    Finset.sum_le_sum fun p _ => Finset.single_le_sum (f := fun i => plaq N (tPlaq sh U W V p i))
      (fun _ _ => plaq_nonneg N _) (Finset.mem_univ 0)
  have h3 : (0 : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- The real and imaginary parts of the loops, as one family. -/
def lpR (p : (Fin b × Fin c) × Bool) (U : Links N (Fin (A + 1) × Fin b × Fin c)) : ℝ :=
  if p.2 then (lp A b c U p.1).re else (lp A b c U p.1).im

theorem sum_lpR (U V : Links N (Fin (A + 1) × Fin b × Fin c)) :
    ∑ p, (lpR A b c p U - lpR A b c p V) ^ 2 = ∑ r, ‖lp A b c U r - lp A b c V r‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [lpR, if_true, Complex.sub_re, Complex.sub_im]
  simp
  ring

/-- The mean of `|tr P / N|²` over the parallel loops. -/
def lpF (U : Links N (Fin (A + 1) × Fin b × Fin c)) : ℝ := ((b * c : ℕ) : ℝ)⁻¹ * ∑ r, ‖lp A b c U r‖ ^ 2

/-- **The twisted partition function of a box against its Polyakov loops**, with the error explicit. `z` is central through its
action on the trace, `ctr (z g) = ω ctr g`; `hinv` says that the twist is a symmetry. -/
theorem twAt_loop_le {β : ℝ} (hβ : 0 ≤ β) {z : SUN N} {ω : ℂ} (hω : ∀ g, ctr (z * g) = ω * ctr g) (k m : ℕ)
    (hb : 0 < b) (hc : 0 < c)
    (hinv : ∀ x y, iter (linkHaar N (Fin (m + m + 2) × Fin b × Fin c)) (siteKernel N (sliceSh (m + m + 2) b c) β) (k + 1)
      (twistLinks (RH.OneBox.flip z (m + m + 2) b c) x, twistLinks (RH.OneBox.flip z (m + m + 2) b c) y) =
        iter (linkHaar N _) (siteKernel N (sliceSh (m + m + 2) b c) β) (k + 1) (x, y)) {ε : ℝ} (hε : 0 < ε) :
    twAt (linkHaar N (Fin (m + m + 2) × Fin b × Fin c)) (siteKernel N (sliceSh (m + m + 2) b c) β)
        (twistLinks (RH.OneBox.flip z (m + m + 2) b c)) (k + 2) ≤
      (1 - 1 / (N : ℝ) ^ 2 + ε) * boxZ N β (k + 2) (m + m + 2) b c +
        Real.exp (-(β / (2 * ((m + m + 2 : ℕ) : ℝ)) * (‖1 - ω‖ ^ 2 * ((b * c : ℕ) : ℝ)) * ε / (k + 2))) := by
  set A := m + m + 1 with hA
  have hbc : (0 : ℝ) < ((b * c : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hb hc
  have hN : (0 : ℝ) < (N : ℝ) ^ 2 := by have := NeZero.pos N; positivity
  have hcard : (Fintype.card (Fin b × Fin c) : ℝ) = ((b * c : ℕ) : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
  have : NeZero (k + 2) := ⟨by omega⟩
  have hZe := boxZ_eq_trZ N β (k + 2) (A + 1) b c
  have hFc : Continuous (lpF (N := N) A b c) := by
    unfold lpF
    exact continuous_const.mul (continuous_finsetSum _ fun r _ => (continuous_lp A b c r).norm.pow 2)
  have hF1 : ∀ x : Links N (Fin (A + 1) × Fin b × Fin c), lpF A b c x ≤ 1 := fun x => by
    unfold lpF
    rw [inv_mul_le_iff₀ hbc, mul_one]
    calc ∑ r, ‖lp A b c x r‖ ^ 2 ≤ ∑ _r : Fin b × Fin c, (1 : ℝ) :=
          Finset.sum_le_sum fun r _ => pow_le_one₀ (norm_nonneg _) (norm_ctr_le _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
  have hsF : ∀ x : Links N (Fin (A + 1) × Fin b × Fin c), ‖1 - ω‖ ^ 2 * ((b * c : ℕ) : ℝ) * lpF A b c x ≤
      ∑ p, (lpR A b c p x - lpR A b c p (twistLinks (RH.OneBox.flip z (A + 1) b c) x)) ^ 2 := fun x => by
    rw [sum_lpR]
    have h1 : ∀ r, ‖lp A b c x r - lp A b c (twistLinks (RH.OneBox.flip z (A + 1) b c) x) r‖ ^ 2 =
        ‖1 - ω‖ ^ 2 * ‖lp A b c x r‖ ^ 2 := fun r => by
      have h2 : lp A b c (twistLinks (RH.OneBox.flip z (A + 1) b c) x) r = ω * lp A b c x r := by
        unfold lp; rw [sline_twist, hω]
      rw [h2, ← one_sub_mul, norm_mul, mul_pow]
    simp only [h1]
    unfold lpF
    rw [← Finset.mul_sum]
    refine le_of_eq ?_
    field_simp
  have hmom : 1 / (N : ℝ) ^ 2 * trZ (linkHaar N (Fin (A + 1) × Fin b × Fin c))
      (siteKernel N (sliceSh (A + 1) b c) β) (k + 2) ≤
      ∫ x, lpF A b c x * iter (linkHaar N _) (siteKernel N (sliceSh (A + 1) b c) β) (k + 1) (x, x) ∂linkHaar N _ := by
    set G : Links N (Fin (A + 1) × Fin b × Fin c) → ℝ := fun x =>
      iter (linkHaar N _) (siteKernel N (sliceSh (A + 1) b c) β) (k + 1) (x, x) with hG
    have cG : Continuous G := (iter _ _ (k + 1)).continuous.comp (by fun_prop)
    have h1 : ∀ r : Fin b × Fin c, 1 / (N : ℝ) ^ 2 * boxZ N β (k + 2) (A + 1) b c ≤
        ∫ x, ‖lp A b c x r‖ ^ 2 * G x ∂linkHaar N _ := fun r => by
      have h2 := loop_norm_moment_ge N β (k + 2) m b c 0 r.1 r.2
      have h3 := loop_moment_slice (f := fun g : SUN N => ‖ctr g‖) β continuous_ctr.norm (k + 1) (A + 1) b c (0, r)
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hN, mul_comm]
      refine h2.trans (mul_le_mul_of_nonneg_left (le_of_eq h3) hN.le)
    have e1 : ∀ x, lpF A b c x * G x = ((b * c : ℕ) : ℝ)⁻¹ * ∑ r, ‖lp A b c x r‖ ^ 2 * G x := fun x => by
      unfold lpF; rw [mul_assoc, Finset.sum_mul]
    rw [← hZe]
    show _ ≤ ∫ x, lpF A b c x * G x ∂linkHaar N _
    simp only [e1]
    rw [integral_const_mul, integral_finsetSum (f := fun r x => ‖lp A b c x r‖ ^ 2 * G x) _ fun r _ => cintF _ (((continuous_lp A b c r).norm.pow 2).mul cG),
      le_inv_mul_iff₀ hbc]
    calc _ = ∑ _r : Fin b × Fin c, 1 / (N : ℝ) ^ 2 * boxZ N β (k + 2) (A + 1) b c := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ ≤ _ := Finset.sum_le_sum fun r _ => h1 r
  have h2A : (0 : ℝ) < 2 * ((A + 1 : ℕ) : ℝ) := by positivity
  have key := twAt_le_of_charges (g := twistLinks (RH.OneBox.flip z (A + 1) b c)) continuous_twistLinks hinv
    (siteKernel_symm _ β) (fun p => (siteKernel_pos β p).le) (siteKernel_nonneg _ hβ) (f := lpR A b c) hFc hF1
    (s := ‖1 - ω‖ ^ 2 * ((b * c : ℕ) : ℝ)) (by positivity) hsF (c := β / (2 * ((A + 1 : ℕ) : ℝ))) (div_nonneg hβ h2A.le)
    (fun x y => by
      rw [sum_lpR]
      exact siteKernel_le_of_step _ hβ h2A x y fun W => loops_step A b c x W y) hmom hε
  rw [← hZe] at key
  exact key

end loops

end RH.YmChainJoins

#print axioms RH.YmChainJoins.unit_cvec
#print axioms RH.YmChainJoins.loop_norm_moment_ge
#print axioms RH.YmChainJoins.polyakov_sq_ge_quarter
#print axioms RH.YmChainJoins.loops_step
#print axioms RH.YmChainJoins.twAt_loop_le
