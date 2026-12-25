import Vendor.Whole.Dec25.MagneticPath.WeightedSwap
import Vendor.Whole.Dec25.SpectralWeight.SlabFlip

/-!
# A volume-independent gap of the 4D step at every electric coupling, for a small magnetic one

Tom, 2026-12-25: "Go straight to 4D. Try it on the 4D transfer step at strong coupling; skip the 2D case".

The 4D transfer kernel has two parts: the plaquettes between two slices (electric, weight `τ`) and the plaquettes inside a slice
(magnetic, weight `σ`). `splitT σ τ L` is the step with the two weights apart; with one weight it is `RH.HurwitzGauge`'s
(`splitK_self`), and for Wilson's weight at equal couplings the tree's `transfer N L β` (`wilsonSplit_self`).

* **`split_hasRatio`**: if `128 (1 - c_σ²) ≤ c_τ²`, `c` the floors of the weights, the step has the ratio `1 - c_τ²/2` at every side `L`.
* **`wilsonSplit_hasRatio`**: for every `SU(N)`, every electric coupling `β ≥ 0` and magnetic coupling `0 ≤ s` with
  `512 s ≤ e^{-4β}`, the 4D step has the ratio `1 - e^{-4β}/2` at every side `L`.

The tree's 4D gaps so far (`uniformGap_small`, `β ≤ 1/160`; `RH.SpectralWeight`, `β ≤ 1/14`) have one coupling for both parts and need it
small. Here the electric coupling is free.

How it goes. The time links are rotated away (`act_oneK`, as in `TemporalGauge.lean`), so a link meets one electric cell above, one below
and four magnetic cells. Followed through time a link gives a chain with one way to go, of weight `1 - c_τ² < 1` a step; it can leave
through a magnetic cell only, of weight `1 - c_σ²`. `phi` weighs the magnetic cells by `16`, and `straight_le` and `meet_le` give the
factor `1 - c_τ²/2`. The rest is the argument of `eigen_pow_le` (`SmallCoupling.lean`).

**What is not here.** At `s = β` the condition is `512 β ≤ e^{-4β}`, which is strong coupling and weaker than what the tree has. The
bound does not reach the symmetric theory at weak coupling.

Used by name: `act_of_average`, `timeW_rotate_right`, `linkW_rotate_right`, `sliceW_rotate`, `sC`, `overS` (`TemporalGauge.lean`); `Lk`,
`Cl`, `lks`, `star_sum_le` (`SlabFlip.lean`); `exists_hasRatio_symm`, `hasRatio_of_eigen_symm` (`SymmetricGap.lean`). `cutL` repeats `cut`
of `SlabRatio.lean`, which another session was editing.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.MagneticPath

open MeasureTheory StatementsV3 Filter Topology Function RH.TransferOperator RH.HurwitzGauge RH.SpectralWeight

variable {N n L : ℕ} [NeZero L] (σ τ : PlaqWeight N)

/-! ## The step with its two parts -/

/-- **The 4D transfer kernel with its two parts apart**: the plaquettes of a slice carry the weight `σ` (the magnetic part), the
plaquettes between two slices the weight `τ` (the electric part). -/
def splitK (L : ℕ) [NeZero L] : C(SliceConfig N L × SliceConfig N L, ℝ) :=
  ⟨fun p => sliceW σ p.1 * linkW τ p.1 p.2 * sliceW σ p.2,
    (((continuous_sliceW σ).comp continuous_fst).mul (continuous_linkW τ)).mul
      ((continuous_sliceW σ).comp continuous_snd)⟩

theorem splitK_apply (U V : SliceConfig N L) : splitK σ τ L (U, V) = sliceW σ U * linkW τ U V * sliceW σ V := rfl

/-- With one weight it is the kernel of `RH.HurwitzGauge`. -/
theorem splitK_self (ω : PlaqWeight N) : splitK ω ω L = kernelW ω L := rfl

theorem splitK_symm (U V : SliceConfig N L) : splitK σ τ L (U, V) = splitK σ τ L (V, U) := by
  rw [splitK_apply, splitK_apply, linkW_symm]; ring

theorem splitK_pos (p : SliceConfig N L × SliceConfig N L) : 0 < splitK σ τ L p :=
  mul_pos (mul_pos (sliceW_pos σ p.1) (linkW_pos τ p.1 p.2)) (sliceW_pos σ p.2)

theorem splitK_ge (L : ℕ) [NeZero L] : ∃ c, 0 < c ∧ ∀ p, c ≤ splitK σ τ L p := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := SliceConfig N L × SliceConfig N L))
    (splitK σ τ L).continuous.continuousOn
  exact ⟨splitK σ τ L p, splitK_pos σ τ p, fun q => hp (Set.mem_univ q)⟩

/-- The transfer operator with its two parts apart. -/
def splitT (L : ℕ) [NeZero L] : L2 (sliceHaar N L) →L[ℝ] L2 (sliceHaar N L) := kerOp (sliceHaar N L) (splitK σ τ L)

/-! ## The time links rotated away -/

/-- The kernel with the time links equal to `1`. -/
def oneK (L : ℕ) [NeZero L] : C(SliceConfig N L × SliceConfig N L, ℝ) :=
  ⟨fun p => sliceW σ p.1 * timeOne τ p * sliceW σ p.2,
    (((continuous_sliceW σ).comp continuous_fst).mul (continuous_timeOne τ)).mul ((continuous_sliceW σ).comp continuous_snd)⟩

/-- One step with the full weight of the plaquettes of the slice it enters. -/
def stepK (L : ℕ) [NeZero L] : C(SliceConfig N L × SliceConfig N L, ℝ) :=
  ⟨fun p => timeOne τ p * sliceW σ p.2 ^ 2, (continuous_timeOne τ).mul (((continuous_sliceW σ).comp continuous_snd).pow 2)⟩

theorem splitK_eq_average (U V : SliceConfig N L) :
    splitK σ τ L (U, V) = ∫ W, oneK σ τ L (U, sliceRotate W V) ∂gaugeHaar N L := by
  have h : ∀ W : SliceGauge N L, oneK σ τ L (U, sliceRotate W V) = sliceW σ U * timeW τ U W V * sliceW σ V := fun W => by
    show sliceW σ U * timeOne τ (U, sliceRotate W V) * sliceW σ (sliceRotate W V) = _
    rw [← timeW_one, timeW_rotate_right, sliceW_rotate]
    simp
  simp only [h]
  rw [integral_mul_const, integral_const_mul]
  rfl

theorem splitK_rotate_left (g : SliceGauge N L) (U V : SliceConfig N L) :
    splitK σ τ L (sliceRotate g U, V) = splitK σ τ L (U, V) := by
  rw [splitK_symm, splitK_symm σ τ U V, splitK_apply, splitK_apply, linkW_rotate_right, sliceW_rotate]

/-- A function of a slice that a gauge rotation leaves unchanged. -/
def Inv (b : C(SliceConfig N L, ℝ)) : Prop := ∀ g U, b (sliceRotate g U) = b U

theorem inv_act (b : C(SliceConfig N L, ℝ)) : Inv (act (sliceHaar N L) (splitK σ τ L) b) := fun g U => by
  rw [act_apply, act_apply]; simp only [splitK_rotate_left]

theorem inv_sC : Inv (sC σ L) := fun g U => sliceW_rotate σ g U

theorem inv_eigen {f : C(SliceConfig N L, ℝ)} {κ : ℝ} (hκ : κ ≠ 0) (hf : act (sliceHaar N L) (splitK σ τ L) f = κ • f) :
    Inv f := fun g U => by
  have h1 : ∀ V, f V = κ⁻¹ * act (sliceHaar N L) (splitK σ τ L) f V := fun V => by
    rw [hf, ContinuousMap.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hκ]
  rw [h1, h1 U, inv_act]

attribute [local irreducible] oneK splitK sliceHaar gaugeHaar sliceRotate in
theorem act_oneK (b : C(SliceConfig N L, ℝ)) (hb : Inv b) :
    act (sliceHaar N L) (oneK σ τ L) b = act (sliceHaar N L) (splitK σ τ L) b :=
  act_of_average (X := SliceConfig N L) (Y := SliceGauge N L) (sliceHaar N L) (gaugeHaar N L) (r := sliceRotate)
    continuous_rotate_swap measurePreserving_sliceRotate (K := splitK σ τ L) (T := oneK σ τ L) (splitK_eq_average σ τ) b hb

theorem act_stepK (b : C(SliceConfig N L, ℝ)) :
    act (sliceHaar N L) (oneK σ τ L) (sC σ L * b) = sC σ L * act (sliceHaar N L) (stepK σ τ L) b := by
  ext U
  rw [ContinuousMap.mul_apply, act_apply, act_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show sliceW σ U * timeOne τ (U, V) * sliceW σ V * (sliceW σ V * b V) = sliceW σ U * (timeOne τ (U, V) * sliceW σ V ^ 2 * b V)
  ring

/-- `n` steps of `stepK` are `n` steps of the transfer kernel between the functions with the half weights moved to the ends. -/
theorem chain_stepK (k : ℕ) (a b : C(SliceConfig N L, ℝ)) (hb : Inv (sC σ L * b)) :
    chainZ (sliceHaar N L) (stepK σ τ L) k a b = chainZ (sliceHaar N L) (splitK σ τ L) k (overS σ a) (sC σ L * b) := by
  induction k generalizing b with
  | zero =>
    rw [chainZ_zero, chainZ_zero]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    show a U * b U = a U / sliceW σ U * (sliceW σ U * b U)
    have := (sliceW_pos σ U).ne'
    field_simp
  | succ k ih =>
    have h : sC σ L * act (sliceHaar N L) (stepK σ τ L) b = act (sliceHaar N L) (splitK σ τ L) (sC σ L * b) := by
      rw [← act_stepK, act_oneK σ τ _ hb]
    rw [chainZ_succ, chainZ_succ, ih _ (by rw [h]; exact inv_act σ τ _), h]

/-! ## The slab -/

/-- The links of the slab as its slices (`RH.SpectralWeight.cut`, restated on the settled part of that folder). -/
def cutL (N n L : ℕ) [NeZero L] : (Lk n L → SUN N) ≃ᵐ (Fin (n + 1) → SliceConfig N L) :=
  (MeasurableEquiv.curry (Fin (n + 1)) (SliceSite L × Fin 3) (SUN N)).trans
    (MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.curry (SliceSite L) (Fin 3) (SUN N))

theorem cutL_apply (z : Lk n L → SUN N) (t : Fin (n + 1)) (x : SliceSite L) (i : Fin 3) : cutL N n L z t x i = z (t, x, i) := rfl

theorem continuous_cutL (t : Fin (n + 1)) : Continuous fun z : Lk n L → SUN N => cutL N n L z t :=
  continuous_pi fun x => continuous_pi fun i => continuous_apply (t, x, i)

theorem measurePreserving_cutL (N n L : ℕ) [NeZero L] :
    MeasurePreserving (cutL N n L) (Measure.pi fun _ : Lk n L => sunHaar N) (Measure.pi fun _ : Fin (n + 1) => sliceHaar N L) := by
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrRight fun _ : Fin (n + 1) =>
      MeasurableEquiv.curry (SliceSite L) (Fin 3) (SUN N))
      (Measure.pi fun _ => Measure.pi fun _ : SliceSite L × Fin 3 => sunHaar N)
      (Measure.pi fun _ => sliceHaar N L) := measurePreserving_pi _ _ fun _ => measurePreserving_curry (sunHaar N)
  exact h2.comp (measurePreserving_curry (ι := Fin (n + 1)) (κ := SliceSite L × Fin 3) (sunHaar N))

/-- The weight of a cell: `τ` between two slices, `σ` in a slice. -/
def cellK (p : Cl n L) (z : Lk n L → SUN N) : ℝ :=
  match p with
  | Sum.inl _ => τ.w (hl p z)
  | Sum.inr _ => σ.w (hl p z)

/-- The floor of a cell. -/
def cellC : Cl n L → ℝ
  | Sum.inl _ => τ.c
  | Sum.inr _ => σ.c

theorem continuous_cellK (p : Cl n L) : Continuous (cellK (N := N) σ τ p) := by
  rcases p with c | c
  · exact τ.cont.comp (continuous_hl _)
  · exact σ.cont.comp (continuous_hl _)

theorem cellK_weight : CellWeight (lks (n := n) (L := L)) (cellK (N := N) σ τ) (cellC σ τ) where
  meas p := (continuous_cellK σ τ p).measurable
  dep p x y h := by rcases p with c | c <;> simp only [cellK, hl_congr _ h]
  pos p := by rcases p with c | c; exacts [τ.c_pos, σ.c_pos]
  lo p x := by rcases p with c | c; exacts [τ.lo _, σ.lo _]
  hi p x := by rcases p with c | c; exacts [τ.hi _, σ.hi _]

theorem prod_cellK (z : Lk n L → SUN N) :
    ∏ p, cellK σ τ p z = ∏ t : Fin n, stepK σ τ L (cutL N n L z t.castSucc, cutL N n L z t.succ) := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  show _ = timeOne τ (cutL N n L z t.castSucc, cutL N n L z t.succ) * sliceW σ (cutL N n L z t.succ) ^ 2
  congr 1
  · rw [Fintype.prod_prod_type]; rfl
  · unfold sliceW
    rw [Fintype.prod_prod_type, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold PlaqWeight.v
    rw [Real.sq_sqrt (σ.w_pos _).le]
    rfl

/-- The weight of `n` steps between `a` on the first slice and `b` on the last. -/
def slabK (a b : C(SliceConfig N L, ℝ)) (z : Lk n L → SUN N) : ℝ :=
  a (cutL N n L z 0) * b (cutL N n L z (Fin.last n)) * ∏ p, cellK σ τ p z

theorem continuous_slabK (a b : C(SliceConfig N L, ℝ)) : Continuous (slabK (n := n) σ τ a b) :=
  ((a.continuous.comp (continuous_cutL 0)).mul (b.continuous.comp (continuous_cutL (Fin.last n)))).mul
    (continuous_finsetProd _ fun p _ => continuous_cellK σ τ p)

theorem integral_slabK (a b : C(SliceConfig N L, ℝ)) :
    ∫ z, slabK σ τ a b z ∂(Measure.pi fun _ : Lk n L => sunHaar N) = chainZ (sliceHaar N L) (stepK σ τ L) n a b := by
  unfold chainZ
  rw [← (measurePreserving_cutL N n L).integral_comp' (f := cutL N n L)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show slabK σ τ a b z = _
  unfold slabK
  rw [prod_cellK]

theorem integral_slabK_two (a b a' b' : C(SliceConfig N L, ℝ)) :
    ∫ x : Lk n L → SUN N × SUN N, slabK σ τ a b (fun i => (x i).1) * slabK σ τ a' b' (fun i => (x i).2)
        ∂(Measure.pi fun _ : Lk n L => (sunHaar N).prod (sunHaar N)) =
      chainZ (sliceHaar N L) (stepK σ τ L) n a b * chainZ (sliceHaar N L) (stepK σ τ L) n a' b' := by
  rw [integral_two (sunHaar N) (slabK σ τ a b) (slabK σ τ a' b')]
  exact congrArg₂ (· * ·) (integral_slabK σ τ a b) (integral_slabK σ τ a' b')

theorem integrable_slabK_two (a b a' b' : C(SliceConfig N L, ℝ)) :
    Integrable (fun x : Lk n L → SUN N × SUN N => slabK σ τ a b (fun i => (x i).1) * slabK σ τ a' b' (fun i => (x i).2))
      (Measure.pi fun _ : Lk n L => (sunHaar N).prod (sunHaar N)) :=
  (((continuous_slabK σ τ a b).comp (by fun_prop)).mul
    ((continuous_slabK σ τ a' b').comp (by fun_prop))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A function of two copies, antisymmetric on the first slice and on the last. -/
def anti (a a' b b' : C(SliceConfig N L, ℝ)) (x : Lk n L → SUN N × SUN N) : ℝ :=
  (a (cutL N n L (fun i => (x i).1) 0) * a' (cutL N n L (fun i => (x i).2) 0) -
      a' (cutL N n L (fun i => (x i).1) 0) * a (cutL N n L (fun i => (x i).2) 0)) *
    (b (cutL N n L (fun i => (x i).1) (Fin.last n)) * b' (cutL N n L (fun i => (x i).2) (Fin.last n)) -
      b' (cutL N n L (fun i => (x i).1) (Fin.last n)) * b (cutL N n L (fun i => (x i).2) (Fin.last n)))

theorem prod_dwK (x : Lk n L → SUN N × SUN N) :
    ∏ p : Cl n L, dw (cellK σ τ) p x = (∏ p : Cl n L, cellK σ τ p fun i => (x i).1) * ∏ p : Cl n L, cellK σ τ p fun i => (x i).2 := by
  unfold dw; exact Finset.prod_mul_distrib

theorem integral_anti (a a' b b' : C(SliceConfig N L, ℝ)) :
    ∫ x, anti (n := n) a a' b b' x * ∏ p : Cl n L, dw (cellK σ τ) p x
        ∂(Measure.pi fun _ : Lk n L => (sunHaar N).prod (sunHaar N)) =
      2 * (chainZ (sliceHaar N L) (stepK σ τ L) n a b * chainZ (sliceHaar N L) (stepK σ τ L) n a' b' -
        chainZ (sliceHaar N L) (stepK σ τ L) n a b' * chainZ (sliceHaar N L) (stepK σ τ L) n a' b) := by
  have e : ∀ x : Lk n L → SUN N × SUN N, anti (n := n) a a' b b' x * ∏ p : Cl n L, dw (cellK σ τ) p x =
      (slabK σ τ a b (fun i => (x i).1) * slabK σ τ a' b' (fun i => (x i).2) -
        slabK σ τ a b' (fun i => (x i).1) * slabK σ τ a' b (fun i => (x i).2)) -
      (slabK σ τ a' b (fun i => (x i).1) * slabK σ τ a b' (fun i => (x i).2) -
        slabK σ τ a' b' (fun i => (x i).1) * slabK σ τ a b (fun i => (x i).2)) := fun x => by
    rw [prod_dwK]; unfold anti slabK; ring
  simp only [e]
  refine (integral_four (integrable_slabK_two σ τ a b a' b') (integrable_slabK_two σ τ a b' a' b)
    (integrable_slabK_two σ τ a' b a b') (integrable_slabK_two σ τ a' b' a b)).trans ?_
  rw [integral_slabK_two, integral_slabK_two, integral_slabK_two, integral_slabK_two]
  ring

/-- The links of the slice at the time `t`. -/
def atTime (t : Fin (n + 1)) : Finset (Lk n L) := Finset.univ.filter fun i => i.1 = t

theorem anti_swap (a a' b b' : C(SliceConfig N L, ℝ)) (C : Finset (Lk n L)) (h0 : atTime 0 ⊆ C)
    (h1 : Disjoint C (atTime (Fin.last n))) (x : Lk n L → SUN N × SUN N) :
    anti a a' b b' (swapOn C x) = -anti a a' b b' x := by
  have hC : ∀ y i, ((0, y, i) : Lk n L) ∈ C := fun y i => h0 (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
  have hn : ∀ y i, ((Fin.last n, y, i) : Lk n L) ∉ C := fun y i h =>
    Finset.disjoint_left.1 h1 h (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
  have a1 : cutL N n L (fun i => (swapOn C x i).1) 0 = cutL N n L (fun i => (x i).2) 0 := by
    funext y i; simp [cutL_apply, swapOn, hC y i]
  have a2 : cutL N n L (fun i => (swapOn C x i).2) 0 = cutL N n L (fun i => (x i).1) 0 := by
    funext y i; simp [cutL_apply, swapOn, hC y i]
  have b1 : cutL N n L (fun i => (swapOn C x i).1) (Fin.last n) = cutL N n L (fun i => (x i).1) (Fin.last n) := by
    funext y i; simp [cutL_apply, swapOn, hn y i]
  have b2 : cutL N n L (fun i => (swapOn C x i).2) (Fin.last n) = cutL N n L (fun i => (x i).2) (Fin.last n) := by
    funext y i; simp [cutL_apply, swapOn, hn y i]
  unfold anti
  rw [a1, a2, b1, b2]
  ring

theorem continuous_anti (a a' b b' : C(SliceConfig N L, ℝ)) : Continuous (anti (n := n) a a' b b') := by
  have c1 : ∀ t : Fin (n + 1), Continuous fun x : Lk n L → SUN N × SUN N => cutL N n L (fun i => (x i).1) t := fun t =>
    (continuous_cutL t).comp (f := fun (x : Lk n L → SUN N × SUN N) i => (x i).1) (by fun_prop)
  have c2 : ∀ t : Fin (n + 1), Continuous fun x : Lk n L → SUN N × SUN N => cutL N n L (fun i => (x i).2) t := fun t =>
    (continuous_cutL t).comp (f := fun (x : Lk n L → SUN N × SUN N) i => (x i).2) (by fun_prop)
  unfold anti
  exact (((a.continuous.comp (c1 _)).mul (a'.continuous.comp (c2 _))).sub
    ((a'.continuous.comp (c1 _)).mul (a.continuous.comp (c2 _)))).mul
      (((b.continuous.comp (c1 _)).mul (b'.continuous.comp (c2 _))).sub ((b'.continuous.comp (c1 _)).mul (b.continuous.comp (c2 _))))

theorem abs_anti_le (a a' b b' : C(SliceConfig N L, ℝ)) (x : Lk n L → SUN N × SUN N) :
    |anti a a' b b' x| ≤ 2 * (‖a‖ * ‖a'‖) * (2 * (‖b‖ * ‖b'‖)) := by
  have h1 : ∀ (f h : C(SliceConfig N L, ℝ)) (U V : SliceConfig N L), |f U * h V - h U * f V| ≤ 2 * (‖f‖ * ‖h‖) := fun f h U V => by
    have a1 : |f U * h V| ≤ ‖f‖ * ‖h‖ := by
      rw [abs_mul]; exact mul_le_mul (f.norm_coe_le_norm U) (h.norm_coe_le_norm V) (abs_nonneg _) (norm_nonneg _)
    have a2 : |h U * f V| ≤ ‖f‖ * ‖h‖ := by
      rw [abs_mul, mul_comm]; exact mul_le_mul (f.norm_coe_le_norm V) (h.norm_coe_le_norm U) (abs_nonneg _) (norm_nonneg _)
    have a3 := abs_sub (f U * h V) (h U * f V)
    linarith
  unfold anti
  rw [abs_mul]
  exact mul_le_mul (h1 _ _ _ _) (h1 _ _ _ _) (abs_nonneg _) (by positivity)

/-! ## The count -/

/-- The factor of a chain that ends on a cell. -/
def phi : Cl n L → ℝ
  | Sum.inl _ => 1
  | Sum.inr _ => 16

theorem one_le_phi (p : Cl n L) : 1 ≤ phi p := by rcases p with c | c <;> simp [phi]

/-- The ratio: `1 - (floor of the electric weight)²/2`. -/
def splitRate : ℝ := 1 - τ.c ^ 2 / 2

theorem tau_sq_le : τ.c ^ 2 ≤ 1 := pow_le_one₀ τ.c_pos.le τ.c_le_one

theorem splitRate_pos : 0 < splitRate τ := by have := tau_sq_le τ; unfold splitRate; linarith

theorem splitRate_lt : splitRate τ < 1 := by have := pow_pos τ.c_pos 2; unfold splitRate; linarith

theorem eps_sigma_nonneg : 0 ≤ 1 - σ.c ^ 2 := by have := tau_sq_le σ; linarith

theorem star_eps_le (i : Lk n L) :
    ∑ p ∈ star i, (1 - cellC σ τ p ^ 2) * phi p ≤ 2 * (1 - τ.c ^ 2) + 64 * (1 - σ.c ^ 2) := by
  have h1 := eps_sigma_nonneg τ
  have h2 := eps_sigma_nonneg σ
  refine (star_sum_le i (fun p => (1 - cellC σ τ p ^ 2) * phi p) (b₁ := 1 - τ.c ^ 2) (b₂ := 1 - τ.c ^ 2)
    (b₃ := 16 * (1 - σ.c ^ 2)) h1 h1 (by linarith) (fun c _ => ?_) (fun c _ => ?_) fun c _ => ?_).trans (le_of_eq (by ring))
  · simp [cellC, phi]
  · simp [cellC, phi]
  · simp only [cellC, phi]; linarith

theorem card_lks_le (q : Cl n L) : (lks q).card ≤ 4 := by
  rcases q with c | c
  · exact (Finset.card_insert_le _ _).trans (by simp)
  · exact Finset.card_image_le.trans (by simp)

theorem eps_phi_nonneg (p : Cl n L) : 0 ≤ (1 - cellC σ τ p ^ 2) * phi p := by
  refine mul_nonneg ?_ (zero_le_one.trans (one_le_phi p))
  rcases p with c | c; exacts [eps_sigma_nonneg τ, eps_sigma_nonneg σ]

theorem sum_biUnion_le' {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (s : Finset ι) (t : ι → Finset κ) {f : κ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg fun x _ => hf x
    linarith

/-- A step from any cell. -/
theorem meet_le (q : Cl n L) :
    ∑ p ∈ Finset.univ.filter fun p => Meet lks p q, (1 - cellC σ τ p ^ 2) * phi p ≤
      4 * (2 * (1 - τ.c ^ 2) + 64 * (1 - σ.c ^ 2)) := by
  have h1 := eps_sigma_nonneg τ
  have h2 := eps_sigma_nonneg σ
  have hsub : (Finset.univ.filter fun p => Meet lks p q) ⊆ (lks q).biUnion fun i => star i := fun p hp => by
    obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hp).2
    obtain ⟨hi1, hi2⟩ := Finset.mem_inter.1 hi
    exact Finset.mem_biUnion.2 ⟨i, hi2, Finset.mem_filter.2 ⟨Finset.mem_univ p, hi1⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => eps_phi_nonneg σ τ p).trans ?_
  refine (sum_biUnion_le' _ _ fun p => eps_phi_nonneg σ τ p).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => star_eps_le σ τ i).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_lks_le q) (by linarith)

/-- **A chain that came to an electric cell through one of its links must leave through the other**, by one electric cell or four
magnetic ones. -/
theorem straight_le (c : Fin n × SliceSite L × Fin 3) (q' : Cl n L) (hq : Meet lks (Sum.inl c) q') :
    ∑ p ∈ Finset.univ.filter fun p => Meet lks p (Sum.inl c) ∧ ¬ Meet lks p q', (1 - cellC σ τ p ^ 2) * phi p ≤
      (1 - τ.c ^ 2) + 64 * (1 - σ.c ^ 2) := by
  classical
  have h1 := eps_sigma_nonneg τ
  have h2 := eps_sigma_nonneg σ
  set g : Cl n L → ℝ := fun p => if p = Sum.inl c then 0 else (1 - cellC σ τ p ^ 2) * phi p with hg
  have hg0 : ∀ p, 0 ≤ g p := fun p => by simp only [hg]; split_ifs; exacts [le_rfl, eps_phi_nonneg σ τ p]
  obtain ⟨i, hi⟩ := hq
  obtain ⟨hi1, hi2⟩ := Finset.mem_inter.1 hi
  -- the other link
  have key : ∀ j, (∀ e ∈ lks (Sum.inl c : Cl n L), e = i ∨ e = j) → ∑ p ∈ star j, g p ≤ (1 - τ.c ^ 2) + 64 * (1 - σ.c ^ 2) →
      ∑ p ∈ Finset.univ.filter fun p => Meet lks p (Sum.inl c) ∧ ¬ Meet lks p q', (1 - cellC σ τ p ^ 2) * phi p ≤
        (1 - τ.c ^ 2) + 64 * (1 - σ.c ^ 2) := by
    intro j hj hle
    refine le_trans ?_ hle
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.univ.filter fun p =>
      Meet lks p (Sum.inl c) ∧ ¬ Meet lks p q') (f := g) ?_ fun p _ _ => hg0 p)
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p ≠ Sum.inl c := by
        rintro rfl; exact (Finset.mem_filter.1 hp).2.2 ⟨i, hi⟩
      simp only [hg, if_neg hne]
    · intro p hp
      obtain ⟨-, ⟨e, he⟩, hno⟩ := Finset.mem_filter.1 hp
      obtain ⟨he1, he2⟩ := Finset.mem_inter.1 he
      rcases hj e he2 with rfl | rfl
      · exact absurd ⟨e, Finset.mem_inter.2 ⟨he1, hi2⟩⟩ hno
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ p, he1⟩
  have hup : ∀ c', upL c' = (upL c : Lk n L) → c' = c := fun c' h => by
    simp only [upL, Prod.mk.injEq, Fin.succ_inj] at h; exact Prod.ext h.1 h.2
  have hlo : ∀ c', loL c' = (loL c : Lk n L) → c' = c := fun c' h => by
    simp only [loL, Prod.mk.injEq, Fin.castSucc_inj] at h; exact Prod.ext h.1 h.2
  have g1 : ∀ c', g (Sum.inl c') ≤ 1 - τ.c ^ 2 := fun c' => by
    simp only [hg]; split_ifs
    · exact h1
    · simp [cellC, phi]
  have g2 : ∀ c', g (Sum.inr c') ≤ 16 * (1 - σ.c ^ 2) := fun c' => by
    simp only [hg, cellC, phi, reduceCtorEq, if_false]; linarith
  simp only [lks, Finset.mem_insert, Finset.mem_singleton] at hi1
  rcases hi1 with rfl | rfl
  · refine key (loL c) (fun e he => by simpa [lks] using he) ?_
    refine (star_sum_le (loL c) g (b₁ := 1 - τ.c ^ 2) (b₂ := 0) (b₃ := 16 * (1 - σ.c ^ 2)) h1 le_rfl (by linarith)
      (fun c' _ => g1 c') (fun c' h => ?_) fun c' _ => g2 c').trans (le_of_eq (by ring))
    rw [hlo c' h]; simp [hg]
  · refine key (upL c) (fun e he => by simpa [lks, or_comm] using he) ?_
    refine (star_sum_le (upL c) g (b₁ := 0) (b₂ := 1 - τ.c ^ 2) (b₃ := 16 * (1 - σ.c ^ 2)) le_rfl h1 (by linarith)
      (fun c' h => ?_) (fun c' _ => g1 c') fun c' _ => g2 c').trans (le_of_eq (by ring))
    rw [hup c' h]; simp [hg]

theorem level_lks (p : Cl n L) : ∀ i ∈ lks p, ∀ j ∈ lks p, j.1.val ≤ i.1.val + 1 := by
  intro i hi j hj
  rcases p with c | c
  · simp only [lks, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [upL, loL] <;> omega
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hj
    rw [sEdge_time, sEdge_time]; omega

/-! ## The gap -/

/-- **The second eigenvalue decays at a rate that does not depend on the volume.** -/
theorem split_eigen_le (hq : 128 * (1 - σ.c ^ 2) ≤ τ.c ^ 2) {lam κ : ℝ} {Ω η : L2 (sliceHaar N L)} (hl : 0 < lam)
    (hκ : κ ≠ 0) (hΩ1 : ‖Ω‖ = 1) (hη1 : ‖η‖ = 1) (hΩ : splitT σ τ L Ω = lam • Ω) (hη : splitT σ τ L η = κ • η)
    (ho : inner ℝ Ω η = 0) (hle : ∀ g, ‖splitT σ τ L g‖ ≤ lam * ‖g‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, (|κ| / lam) ^ (k + 2) ≤ C * ((k + 2 : ℕ) * splitRate τ ^ k) := by
  obtain ⟨f, hf, hfe⟩ := exists_continuous_eigen (sliceHaar N L) (splitK σ τ L) hl.ne' hΩ
  obtain ⟨h, hh, hhe⟩ := exists_continuous_eigen (sliceHaar N L) (splitK σ τ L) hκ hη
  have hfi := inv_eigen σ τ hl.ne' hfe
  have hhi := inv_eigen σ τ hκ hhe
  have i1 : ∫ x, f x * f x ∂sliceHaar N L = 1 := by
    rw [← inner_cls, hf, real_inner_self_eq_norm_sq, hΩ1]; norm_num
  have i2 : ∫ x, h x * h x ∂sliceHaar N L = 1 := by
    rw [← inner_cls, hh, real_inner_self_eq_norm_sq, hη1]; norm_num
  have i3 : ∫ x, f x * h x ∂sliceHaar N L = 0 := by rw [← inner_cls, hf, hh, ho]
  have i4 : ∫ x, h x * f x ∂sliceHaar N L = 0 := by simpa only [mul_comm] using i3
  have ov : ∀ b : C(SliceConfig N L, ℝ), overS σ (sC σ L * b) = b := fun b => by
    ext U
    show sliceW σ U * b U / sliceW σ U = b U
    exact mul_div_cancel_left₀ _ (sliceW_pos σ U).ne'
  have ch : ∀ (m : ℕ) (a b : C(SliceConfig N L, ℝ)), Inv b →
      chainZ (sliceHaar N L) (stepK σ τ L) m (sC σ L * a) (overS σ b) = chainZ (sliceHaar N L) (splitK σ τ L) m a b :=
    fun m a b hb => by
      rw [chain_stepK σ τ m _ _ (by rw [sC_mul_overS]; exact hb), ov, sC_mul_overS]
  set M := 2 * (‖sC σ L * f‖ * ‖sC σ L * h‖) * (2 * (‖overS σ f‖ * ‖overS σ h‖)) with hM
  set D := ‖cls (sliceHaar N L) (overS σ 1)‖ * ‖cls (sliceHaar N L) (sC σ L)‖ with hD
  set V := Fintype.card (SliceSite L × Fin 3) with hV
  have e1 := eps_sigma_nonneg τ
  have e2 := eps_sigma_nonneg σ
  have hc1 := tau_sq_le τ
  have hα := splitRate_pos τ
  set B := 4 * (2 * (1 - τ.c ^ 2) + 64 * (1 - σ.c ^ 2)) with hBdef
  have hB0 : 0 ≤ B := by rw [hBdef]; linarith
  have hM0 : 0 ≤ M := by positivity
  have hD0 : 0 ≤ D := by positivity
  refine ⟨M * (32 * V * B) * D ^ 2, by positivity, fun k => ?_⟩
  have hJ : ∫ x, anti (n := k + 2) (sC σ L * f) (sC σ L * h) (overS σ f) (overS σ h) x * ∏ p : Cl (k + 2) L, dw (cellK σ τ) p x
      ∂(Measure.pi fun _ : Lk (k + 2) L => (sunHaar N).prod (sunHaar N)) = 2 * (lam ^ (k + 2) * κ ^ (k + 2)) := by
    rw [integral_anti, ch _ _ _ hfi, ch _ _ _ hhi, ch _ _ _ hhi, ch _ _ _ hfi, chainZ_eigen _ _ _ f hfe, chainZ_eigen _ _ _ h hhe,
      chainZ_eigen _ _ _ f hhe, chainZ_eigen _ _ _ h hfe, i1, i2, i3, i4]
    ring
  have hone : chainZ (sliceHaar N L) (stepK σ τ L) (k + 2) 1 1 ≤ D * lam ^ (k + 2) := by
    rw [chain_stepK σ τ _ _ _ (by rw [mul_one]; exact inv_sC σ), mul_one, chainZ_eq_inner]
    refine (real_inner_le_norm _ _).trans ?_
    have hp : ∀ (m : ℕ) (g : L2 (sliceHaar N L)), ‖(kerOp (sliceHaar N L) (splitK σ τ L) ^ m) g‖ ≤ lam ^ m * ‖g‖ := fun m g => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', pow_succ']
        exact (hle _).trans ((mul_le_mul_of_nonneg_left ih hl.le).trans (le_of_eq (by ring)))
    calc _ ≤ ‖cls (sliceHaar N L) (overS σ 1)‖ * (lam ^ (k + 2) * ‖cls (sliceHaar N L) (sC σ L)‖) :=
          mul_le_mul_of_nonneg_left (hp _ _) (norm_nonneg _)
      _ = _ := by rw [hD]; ring
  have hone0 : 0 ≤ chainZ (sliceHaar N L) (stepK σ τ L) (k + 2) 1 1 := by
    unfold chainZ
    refine integral_nonneg fun u => mul_nonneg (by simp) (Finset.prod_nonneg fun t _ => ?_)
    exact mul_nonneg (timeOne_pos τ _).le (sq_nonneg _)
  have hW : ∫ x, ∏ p : Cl (k + 2) L, dw (cellK σ τ) p x ∂(Measure.pi fun _ : Lk (k + 2) L => (sunHaar N).prod (sunHaar N)) ≤
      (D * lam ^ (k + 2)) * (D * lam ^ (k + 2)) := by
    have h1 : ∀ x : Lk (k + 2) L → SUN N × SUN N, ∏ p : Cl (k + 2) L, dw (cellK σ τ) p x =
        slabK σ τ 1 1 (fun i => (x i).1) * slabK σ τ 1 1 (fun i => (x i).2) := fun x => by
      rw [prod_dwK]; simp [slabK]
    simp only [h1]
    rw [integral_slabK_two]
    exact mul_le_mul hone hone hone0 (by positivity)
  have hb := weighted_swap_bound (sunHaar N) (cellK_weight (n := k + 2) (L := L) σ τ)
    (S₀ := atTime 0) (S₁ := atTime (Fin.last (k + 2))) (fun i => i.1.val)
    (fun i hi => by rw [(Finset.mem_filter.1 hi).2]; rfl) (k := k)
    (fun i hi => by rw [(Finset.mem_filter.1 hi).2]; exact le_of_eq rfl)
    level_lks (φ := phi) one_le_phi hα.le (B := B)
    (fun q => (meet_le σ τ q).trans (le_mul_of_one_le_right hB0 (one_le_phi q)))
    (fun q q' hqq => by
      rcases q with c | c
      · refine (straight_le σ τ c q' hqq).trans ?_
        simp only [phi, mul_one]; unfold splitRate; linarith
      · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => eps_phi_nonneg σ τ p)
          ((meet_le σ τ (Sum.inr c)).trans ?_)
        · exact Finset.mem_filter.2 ⟨Finset.mem_univ p, (Finset.mem_filter.1 hp).2.1⟩
        · simp only [phi]; unfold splitRate; linarith)
    (F := anti (sC σ L * f) (sC σ L * h) (overS σ f) (overS σ h)) (M := M)
    (continuous_anti _ _ _ _).measurable (abs_anti_le _ _ _ _) (anti_swap _ _ _ _)
  have hsum : (∑ p : Cl (k + 2) L, (1 - cellC σ τ p ^ 2) * phi p : ℝ) ≤ 32 * (V : ℝ) * ((k + 2 : ℕ) : ℝ) := by
    refine (Finset.sum_le_card_nsmul _ _ (16 : ℝ) fun p _ => ?_).trans (le_of_eq ?_)
    · rcases p with c | c <;> simp only [cellC, phi] <;> nlinarith [sq_nonneg τ.c, sq_nonneg σ.c]
    · rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ← hV]
      push_cast; ring
  rw [hJ, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hl, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
  have hlp : 0 < lam ^ (k + 2) := pow_pos hl _
  have hαk : 0 ≤ splitRate τ ^ k := pow_nonneg hα.le k
  have hb2 : 2 * (lam ^ (k + 2) * |κ| ^ (k + 2)) ≤
      M * (32 * V * (k + 2 : ℕ) * B * splitRate τ ^ k) * ((D * lam ^ (k + 2)) * (D * lam ^ (k + 2))) := by
    refine hb.trans (mul_le_mul ?_ hW (integral_nonneg fun x => Finset.prod_nonneg fun p _ =>
      ((cellK_weight σ τ).dw_pos p x).le) (by positivity))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hB0) hαk) hM0
  rw [div_pow, div_le_iff₀ hlp]
  have hX : 0 ≤ M * (32 * V * B) * D ^ 2 * ((k + 2 : ℕ) * splitRate τ ^ k) * lam ^ (k + 2) := by positivity
  have hb3 : 2 * |κ| ^ (k + 2) ≤ M * (32 * V * B) * D ^ 2 * ((k + 2 : ℕ) * splitRate τ ^ k) * lam ^ (k + 2) := by
    refine le_of_mul_le_mul_left ?_ hlp
    calc lam ^ (k + 2) * (2 * |κ| ^ (k + 2)) = 2 * (lam ^ (k + 2) * |κ| ^ (k + 2)) := by ring
      _ ≤ _ := hb2
      _ = _ := by ring
  have : 0 ≤ |κ| ^ (k + 2) := by positivity
  linarith

/-- **A volume-independent gap at every electric weight.** If the magnetic weight is close enough to constant for the floor of the
electric one, `128 (1 - c_σ²) ≤ c_τ²`, the 4D transfer operator has the ratio `1 - c_τ²/2` at every side `L`. -/
theorem split_hasRatio (hq : 128 * (1 - σ.c ^ 2) ≤ τ.c ^ 2) (L : ℕ) [NeZero L] : HasRatio (splitT σ τ L) (splitRate τ) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨c, hc, hKc⟩ := splitK_ge σ τ L
  obtain ⟨r₀, -, hr₀, lam, Ω, hl, hΩ1, hΩ, hf⟩ := exists_hasRatio_symm (sliceHaar N L) (splitK_symm σ τ) hc hKc
  have hsy := kerOp_symm (sliceHaar N L) (splitK_symm (L := L) σ τ)
  refine hasRatio_of_eigen_symm (kerOp_compact _ _) hsy hl hr₀ (splitRate_pos τ).le hΩ1 hΩ hf fun κ η hκ hη1 hη ho => ?_
  obtain ⟨C, hC, hb⟩ := split_eigen_le σ τ hq hl hκ hΩ1 hη1 hΩ hη ho (norm_le_of_ratio hsy hl hr₀.le hΩ1 hΩ hf)
  by_contra hcon
  push Not at hcon
  set ρ := |κ| / lam with hρ
  have hρ0 : 0 < ρ := div_pos (abs_pos.2 hκ) hl
  have hlt : splitRate τ < ρ := by rwa [hρ, lt_div_iff₀ hl]
  set s := splitRate τ / ρ with hsd
  have hs0 : 0 < s := div_pos (splitRate_pos τ) hρ0
  have hs1 : s < 1 := (div_lt_one hρ0).2 hlt
  have ht : Tendsto (fun k : ℕ => C / (ρ ^ 2 * s ^ 2) * (((k + 2 : ℕ) : ℝ) * s ^ (k + 2))) atTop (𝓝 0) := by
    have h1 := ((tendsto_self_mul_const_pow_of_lt_one hs0.le hs1).comp (tendsto_add_atTop_nat 2)).const_mul (C / (ρ ^ 2 * s ^ 2))
    simpa using h1
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds one_pos)).exists
  have h2 := hb k
  have h3 : splitRate τ ^ k = s ^ k * ρ ^ k := by rw [← mul_pow, hsd, div_mul_cancel₀ _ hρ0.ne']
  rw [h3] at h2
  have h4 : 0 < ρ ^ (k + 2) := pow_pos hρ0 _
  have h5 : C * ((k + 2 : ℕ) * (s ^ k * ρ ^ k)) = C / (ρ ^ 2 * s ^ 2) * (((k + 2 : ℕ) : ℝ) * s ^ (k + 2)) * ρ ^ (k + 2) := by
    field_simp; ring
  rw [h5] at h2
  nlinarith

/-! ## Wilson's weights -/

/-- **The 4D Wilson step with electric coupling `β` and magnetic coupling `s`**. -/
def wilsonSplit (N L : ℕ) [NeZero L] {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 ≤ β) : L2 (sliceHaar N L) →L[ℝ] L2 (sliceHaar N L) :=
  splitT (wilson N hs) (wilson N hβ) L

/-- At equal couplings it is the tree's transfer operator. -/
theorem wilsonSplit_self {β : ℝ} (hβ : 0 ≤ β) : wilsonSplit N L hβ hβ = transfer N L β := by
  unfold wilsonSplit splitT transfer
  rw [splitK_self, kernelW_wilson]

/-- **At every electric coupling `β ≥ 0`, however weak the theory, a small magnetic coupling keeps a gap that does not depend on the
volume**: for `512 s ≤ e^{-4β}` the 4D step has the ratio `1 - e^{-4β}/2` at every side `L`, for every `SU(N)`. -/
theorem wilsonSplit_hasRatio {s β : ℝ} (hs : 0 ≤ s) (hβ : 0 ≤ β) (h : 512 * s ≤ Real.exp (-(4 * β))) (L : ℕ) [NeZero L] :
    HasRatio (wilsonSplit N L hs hβ) (1 - Real.exp (-(4 * β)) / 2) := by
  have e : ∀ x : ℝ, Real.exp (-(2 * x)) ^ 2 = Real.exp (-(4 * x)) := fun x => by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h1 : 1 - Real.exp (-(4 * s)) ≤ 4 * s := by linarith [Real.add_one_le_exp (-(4 * s))]
  have h2 := split_hasRatio (wilson N hs) (wilson N hβ) (by
    show 128 * (1 - Real.exp (-(2 * s)) ^ 2) ≤ Real.exp (-(2 * β)) ^ 2
    rw [e, e]; linarith) L
  have h3 : splitRate (wilson N hβ) = 1 - Real.exp (-(4 * β)) / 2 := by
    show 1 - Real.exp (-(2 * β)) ^ 2 / 2 = _
    rw [e]
  rwa [h3] at h2

end RH.MagneticPath

#print axioms RH.MagneticPath.split_hasRatio
#print axioms RH.MagneticPath.wilsonSplit_self
#print axioms RH.MagneticPath.wilsonSplit_hasRatio
