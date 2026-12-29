import Vendor.Whole.Dec29.TwistedTorus.OneSite

/-!
# The tree gauge on the twisted box

A tree of links reaches every site: from `x` down in the direction `0`, then `1`, then `2`, then `3`. `tr x μ` says that the link `(x, μ)` is on it, `cut u` is the field `u` with the links of the tree set to `1`.

* `gauge_tree`: every field has a gauge transformation, read off the tree alone, that sets the tree to `1`.
* **`integral_cut`**: `∫ F = ∫ F ∘ cut` for every gauge invariant `F`, exactly: with the tree links held, the gauge transformation is a translation of the other links.
* `integral_free`: that is an integral over the links off the tree alone. `card_free`: there are `3|X| + 1` of them.

Why it is here: it takes out the gauge group with no determinant and no minimum that moves, whatever the size of the box.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwistedTorus

open Real StatementsV3 MeasureTheory Filter Topology Set RH.TransferOperator RH.OneBox RH.ToricCode

variable {t a l : ℕ}

/-! ## The tree -/

/-- The link `(x, μ)` is on the tree: it does not cross the wall and the lower coordinates of `x` are zero. -/
def tr (x : BX t a l) (μ : Fin 4) : Prop := ¬ wall μ x ∧ ∀ ν, ν < μ → crd x ν = 0

instance (x : BX t a l) (μ : Fin 4) : Decidable (tr x μ) := inferInstanceAs (Decidable (_ ∧ _))

/-- The field with the links of the tree set to `1`. -/
def cut (u : Lk (BX t a l)) : Lk (BX t a l) := fun x μ => if tr x μ then 1 else u x μ

theorem cut_tree {u : Lk (BX t a l)} {x : BX t a l} {μ : Fin 4} (h : tr x μ) : cut u x μ = 1 := if_pos h
theorem cut_free {u : Lk (BX t a l)} {x : BX t a l} {μ : Fin 4} (h : ¬ tr x μ) : cut u x μ = u x μ := if_neg h

theorem continuous_cut : Continuous (cut : Lk (BX t a l) → Lk (BX t a l)) := by
  refine continuous_pi fun x => continuous_pi fun μ => ?_
  unfold cut
  split_ifs <;> fun_prop

theorem crd_lt (x : BX t a l) (μ : Fin 4) : crd x μ < side t a l μ := by
  fin_cases μ
  · exact x.1.2
  · exact x.2.1.2
  · exact x.2.2.1.2
  · exact x.2.2.2.2

/-! ## The product along the tree -/

/-- The product of the first `n` terms. -/
def run (f : ℕ → SUN 2) : ℕ → SUN 2
  | 0 => 1
  | k + 1 => run f k * f k

theorem run_congr {f g : ℕ → SUN 2} : ∀ {n : ℕ}, (∀ k < n, f k = g k) → run f n = run g n
  | 0, _ => rfl
  | n + 1, h => by rw [run, run, run_congr fun k hk => h k (by omega), h n (by omega)]

variable [NeZero t] [NeZero a] [NeZero l]

/-- The site with given coordinates. -/
def pt (k : Fin 4 → ℕ) : BX t a l := (Fin.ofNat t (k 0), Fin.ofNat a (k 1), Fin.ofNat l (k 2), Fin.ofNat l (k 3))

theorem crd_pt {k : Fin 4 → ℕ} (h : ∀ μ, k μ < side t a l μ) : crd (pt k : BX t a l) = k := by
  funext μ
  fin_cases μ
  · exact Nat.mod_eq_of_lt (h 0)
  · exact Nat.mod_eq_of_lt (h 1)
  · exact Nat.mod_eq_of_lt (h 2)
  · exact Nat.mod_eq_of_lt (h 3)

theorem crd_injective : Function.Injective (crd : BX t a l → Fin 4 → ℕ) := fun x y h =>
  Prod.ext (Fin.ext (congrFun h 0)) (Prod.ext (Fin.ext (congrFun h 1)) (Prod.ext (Fin.ext (congrFun h 2)) (Fin.ext (congrFun h 3))))

theorem pt_crd (x : BX t a l) : pt (crd x) = x := crd_injective (crd_pt (crd_lt x))

/-- The product of the links of the tree from the origin to the site with the coordinates `c`. -/
def fr (u : Lk (BX t a l)) (c : Fin 4 → ℕ) : SUN 2 :=
  run (fun k => u (pt ![0, 0, 0, k]) 3) (c 3) * run (fun k => u (pt ![0, 0, k, c 3]) 2) (c 2) * run (fun k => u (pt ![0, k, c 2, c 3]) 1) (c 1) *
    run (fun k => u (pt ![k, c 1, c 2, c 3]) 0) (c 0)

theorem vec_eq {c : Fin 4 → ℕ} {k₀ k₁ k₂ k₃ : ℕ} (h0 : c 0 = k₀) (h1 : c 1 = k₁) (h2 : c 2 = k₂) (h3 : c 3 = k₃) : ![k₀, k₁, k₂, k₃] = c := by
  funext μ; fin_cases μ
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm
  · exact h3.symm

theorem fr_step (u : Lk (BX t a l)) {x : BX t a l} {μ : Fin 4} (h : tr x μ) : fr u (crd (shf t a l μ x)) = fr u (crd x) * u x μ := by
  obtain ⟨hw, h0⟩ := h
  rw [crd_off hw]
  have hx := pt_crd x
  unfold fr
  fin_cases μ
  · have e : pt ![crd x 0, crd x 1, crd x 2, crd x 3] = x := by rw [vec_eq rfl rfl rfl rfl, hx]
    simp [run, e, mul_assoc]
  · have z0 := h0 0 (by decide)
    have e : pt ![0, crd x 1, crd x 2, crd x 3] = x := by rw [vec_eq z0 rfl rfl rfl, hx]
    simp [run, e, z0, mul_assoc]
  · have z0 := h0 0 (by decide)
    have z1 := h0 1 (by decide)
    have e : pt ![0, 0, crd x 2, crd x 3] = x := by rw [vec_eq z0 z1 rfl rfl, hx]
    simp [run, e, z0, z1, mul_assoc]
  · have z0 := h0 0 (by decide)
    have z1 := h0 1 (by decide)
    have z2 := h0 2 (by decide)
    have e : pt ![0, 0, 0, crd x 3] = x := by rw [vec_eq z0 z1 z2 rfl, hx]
    simp [run, e, z0, z1, z2]

/-- The product reads the links of the tree alone. -/
theorem fr_congr {u v : Lk (BX t a l)} (h : ∀ x μ, tr x μ → u x μ = v x μ) (x : BX t a l) : fr u (crd x) = fr v (crd x) := by
  have hl := crd_lt x
  have hs : ∀ μ, 0 < side t a l μ := fun μ => (Nat.zero_le _).trans_lt (hl μ)
  have key : ∀ (μ : Fin 4) (c : Fin 4 → ℕ), (∀ ν, c ν < side t a l ν) → c μ + 1 < side t a l μ → (∀ ν, ν < μ → c ν = 0) → u (pt c) μ = v (pt c) μ := fun μ c hc h1 h2 =>
    h _ _ ⟨fun hw => by unfold wall at hw; rw [crd_pt hc] at hw; omega, fun ν hν => by rw [crd_pt hc]; exact h2 ν hν⟩
  have v4 : ∀ (k₀ k₁ k₂ k₃ : ℕ), k₀ < side t a l 0 → k₁ < side t a l 1 → k₂ < side t a l 2 → k₃ < side t a l 3 → ∀ ν, ![k₀, k₁, k₂, k₃] ν < side t a l ν := fun _ _ _ _ a0 a1 a2 a3 ν => by
    fin_cases ν
    · exact a0
    · exact a1
    · exact a2
    · exact a3
  unfold fr
  congr 1
  · congr 1
    · congr 1
      · refine run_congr fun k hk => key 3 _ (v4 _ _ _ _ (hs 0) (hs 1) (hs 2) (hk.trans (hl 3))) (lt_of_le_of_lt hk (hl 3)) fun ν hν => ?_
        fin_cases ν <;> first | rfl | exact absurd hν (by decide)
      · refine run_congr fun k hk => key 2 _ (v4 _ _ _ _ (hs 0) (hs 1) (hk.trans (hl 2)) (hl 3)) (lt_of_le_of_lt hk (hl 2)) fun ν hν => ?_
        fin_cases ν <;> first | rfl | exact absurd hν (by decide)
    · refine run_congr fun k hk => key 1 _ (v4 _ _ _ _ (hs 0) (hk.trans (hl 1)) (hl 2) (hl 3)) (lt_of_le_of_lt hk (hl 1)) fun ν hν => ?_
      fin_cases ν <;> first | rfl | exact absurd hν (by decide)
  · exact run_congr fun k hk => key 0 _ (v4 _ _ _ _ (hk.trans (hl 0)) (hl 1) (hl 2) (hl 3)) (lt_of_le_of_lt hk (hl 0)) fun ν hν => absurd hν (Fin.not_lt_zero ν)

/-! ## The gauge transformation of the tree -/

theorem T_off (g : BX t a l → SUN 2) {x : BX t a l} {μ : Fin 4} (h : ¬ wall μ x) : (bg t a l).T μ g x = g (shf t a l μ x) := by
  show bW μ x * g (shf t a l μ x) * (bW μ x)⁻¹ = _
  rw [bW_off h, one_mul, inv_one, mul_one]

/-- The gauge transformation read off the tree. -/
def tg (u : Lk (BX t a l)) : BX t a l → SUN 2 := fun x => fr u (crd x)

/-- **It sets the tree to `1`.** -/
theorem gauge_tree (u : Lk (BX t a l)) {x : BX t a l} {μ : Fin 4} (h : tr x μ) : (bg t a l).gact (tg u) u x μ = 1 := by
  show tg u x * u x μ * ((bg t a l).T μ (tg u) x)⁻¹ = 1
  rw [T_off _ h.1]
  show fr u (crd x) * u x μ * (fr u (crd (shf t a l μ x)))⁻¹ = 1
  rw [fr_step u h, mul_inv_cancel]

theorem cut_gauge (u : Lk (BX t a l)) : cut ((bg t a l).gact (tg u) u) = (bg t a l).gact (tg u) u := by
  funext x μ
  by_cases h : tr x μ
  · rw [cut_tree h, gauge_tree u h]
  · rw [cut_free h]

/-- The tree of `u` with the other links of `v`. -/
def mix (u v : Lk (BX t a l)) : Lk (BX t a l) := fun x μ => if tr x μ then u x μ else v x μ

theorem gauge_mix (u v : Lk (BX t a l)) : (bg t a l).gact (tg (mix u v)) (mix u v) = cut ((bg t a l).gact (tg u) v) := by
  have h1 : tg (mix u v) = tg u := by funext x; exact fr_congr (fun x μ h => if_pos h) x
  funext x μ
  by_cases h : tr x μ
  · rw [gauge_tree _ h, cut_tree h]
  · rw [cut_free h, h1]
    show tg u x * mix u v x μ * _ = tg u x * v x μ * _
    rw [show mix u v x μ = v x μ from if_neg h]

/-! ## The integral -/

omit [NeZero t] [NeZero a] [NeZero l] in
theorem mp_choose {κ A : Type} [Fintype κ] [MeasurableSpace A] (m : Measure A) [IsProbabilityMeasure m] {φ : κ → A × A → A} (h : ∀ k, MeasurePreserving (φ k) (m.prod m) m) :
    MeasurePreserving (fun (p : (κ → A) × (κ → A)) (k : κ) => φ k (p.1 k, p.2 k)) ((Measure.pi fun _ : κ => m).prod (Measure.pi fun _ : κ => m)) (Measure.pi fun _ : κ => m) :=
  (measurePreserving_pi _ _ h).comp (measurePreserving_arrowProdEquivProdArrow A A κ (fun _ => m) (fun _ => m)).symm

theorem mp_mix : MeasurePreserving (fun p : Lk (BX t a l) × Lk (BX t a l) => mix p.1 p.2) ((lkHaar (BX t a l)).prod (lkHaar (BX t a l))) (lkHaar (BX t a l)) := by
  refine mp_choose (Measure.pi fun _ : Fin 4 => sunHaar 2) (φ := fun x p μ => if tr x μ then p.1 μ else p.2 μ) fun x => ?_
  refine mp_choose (sunHaar 2) (φ := fun μ p => if tr x μ then p.1 else p.2) fun μ => ?_
  by_cases h : tr x μ
  · simp only [h, if_true]; exact measurePreserving_fst
  · simp only [h, if_false]; exact measurePreserving_snd

/-- **The tree gauge**: the integral of a gauge invariant function does not change when the links of the tree are set to `1`. -/
theorem integral_cut {F : Lk (BX t a l) → ℝ} (hF : Continuous F) (hg : ∀ g u, F ((bg t a l).gact g u) = F u) : ∫ u, F u ∂lkHaar (BX t a l) = ∫ u, F (cut u) ∂lkHaar (BX t a l) := by
  set H := lkHaar (BX t a l)
  have hc : Continuous fun u => F (cut u) := hF.comp continuous_cut
  have hmix : Continuous fun p : Lk (BX t a l) × Lk (BX t a l) => mix p.1 p.2 := by
    refine continuous_pi fun x => continuous_pi fun μ => ?_
    unfold mix
    split_ifs <;> fun_prop
  have h1 : ∫ u, F u ∂H = ∫ p, F (mix p.1 p.2) ∂(H.prod H) := by
    have h := integral_map mp_mix.measurable.aemeasurable (f := F) (by rw [(mp_mix (t := t) (a := a) (l := l)).map_eq]; exact hF.aestronglyMeasurable)
    rwa [(mp_mix (t := t) (a := a) (l := l)).map_eq] at h
  have hi : Integrable (fun p : Lk (BX t a l) × Lk (BX t a l) => F (mix p.1 p.2)) (H.prod H) := compact_integrable (hF.comp hmix)
  rw [h1, integral_prod _ hi]
  have h2 : ∀ u, ∫ v, F (mix u v) ∂H = ∫ v, F (cut v) ∂H := fun u => by
    have h3 : ∀ v, F (mix u v) = F (cut ((bg t a l).gact (tg u) v)) := fun v => by rw [← hg (tg (mix u v)) (mix u v), gauge_mix]
    simp only [h3]
    have hm := (bg t a l).mp_gact (tg u)
    have h := integral_map hm.measurable.aemeasurable (f := fun v => F (cut v)) (by rw [hm.map_eq]; exact hc.aestronglyMeasurable)
    rw [hm.map_eq] at h
    exact h.symm
  simp only [h2]
  rw [integral_const, probReal_univ, one_smul]

/-! ## The links off the tree -/

/-- The links off the tree. -/
abbrev Fr (t a l : ℕ) : Type := {e : BX t a l × Fin 4 // ¬ tr e.1 e.2}

/-- A field on the links off the tree, with `1` on the tree. -/
def ext (v : Fr t a l → SUN 2) : Lk (BX t a l) := fun x μ => if h : tr x μ then 1 else v ⟨(x, μ), h⟩

omit [NeZero t] [NeZero a] [NeZero l] in
theorem ext_res (u : Lk (BX t a l)) : ext (fun e : Fr t a l => u e.1.1 e.1.2) = cut u := by
  funext x μ
  unfold ext cut
  split_ifs <;> rfl

omit [NeZero t] [NeZero a] [NeZero l] in
theorem continuous_ext : Continuous (ext : (Fr t a l → SUN 2) → Lk (BX t a l)) := by
  refine continuous_pi fun x => continuous_pi fun μ => ?_
  unfold ext
  split_ifs <;> fun_prop

omit [NeZero t] [NeZero a] [NeZero l] in
theorem mp_res : MeasurePreserving (fun (u : Lk (BX t a l)) (e : Fr t a l) => u e.1.1 e.1.2) (lkHaar (BX t a l)) (siteHaar (Fr t a l)) := by
  have hm : Measurable fun (u : Lk (BX t a l)) (e : Fr t a l) => u e.1.1 e.1.2 := measurable_pi_lambda _ fun e => (measurable_pi_apply e.1.2).comp (measurable_pi_apply e.1.1)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h : (fun (u : Lk (BX t a l)) (e : Fr t a l) => u e.1.1 e.1.2) ⁻¹' Set.univ.pi s = Set.univ.pi fun x => Set.univ.pi fun μ => if h : tr x μ then Set.univ else s ⟨(x, μ), h⟩ := by
    ext u
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h x μ
      split_ifs with h1
      · trivial
      · exact h ⟨(x, μ), h1⟩
    · rintro h ⟨⟨x, μ⟩, h1⟩
      have := h x μ
      rwa [dif_neg h1] at this
  rw [h, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [← Fintype.prod_prod_type' (f := fun (x : BX t a l) (μ : Fin 4) => sunHaar 2 (if h : tr x μ then Set.univ else s ⟨(x, μ), h⟩)),
    ← Fintype.prod_subtype_mul_prod_subtype (fun e : BX t a l × Fin 4 => tr e.1 e.2)]
  have e1 : ∏ i : {e : BX t a l × Fin 4 // tr e.1 e.2}, sunHaar 2 (if h : tr i.1.1 i.1.2 then Set.univ else s ⟨(i.1.1, i.1.2), h⟩) = 1 :=
    Finset.prod_eq_one fun i _ => by rw [dif_pos i.2, measure_univ]
  rw [e1, one_mul]
  exact Finset.prod_congr rfl fun i _ => by rw [dif_neg i.2]

omit [NeZero t] [NeZero a] [NeZero l] in
/-- **The integral over the links off the tree.** -/
theorem integral_free {F : Lk (BX t a l) → ℝ} (hF : Continuous F) : ∫ u, F (cut u) ∂lkHaar (BX t a l) = ∫ v, F (ext v) ∂siteHaar (Fr t a l) := by
  have h := integral_map (mp_res (t := t) (a := a) (l := l)).measurable.aemeasurable (f := fun v => F (ext v)) (by rw [mp_res.map_eq]; exact (hF.comp continuous_ext).aestronglyMeasurable)
  rw [mp_res.map_eq] at h
  rw [h]
  simp only [ext_res]

omit [NeZero t] [NeZero a] [NeZero l] in
theorem count_wall (n : ℕ) (hn : 0 < n) : ∑ i : Fin n, (if (i : ℕ) + 1 = n then 0 else 1) + 1 = n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Fin.sum_univ_castSucc]
  have h : ∀ i : Fin m, (if ((i.castSucc : Fin (m + 1)) : ℕ) + 1 = m + 1 then 0 else 1) = 1 := fun i => if_neg (by have := i.2; simp only [Fin.val_castSucc]; omega)
  simp only [Nat.succ_eq_add_one, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, Fin.val_last, if_true, add_zero]

omit [NeZero t] [NeZero a] [NeZero l] in
theorem count_zero (n : ℕ) (hn : 0 < n) : ∑ i : Fin n, (if (i : ℕ) = 0 then 1 else 0) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Fin.sum_univ_succ]
  simp

omit [NeZero t] [NeZero a] [NeZero l] in
theorem sum_pair {α κ : Type} [Fintype α] [Fintype κ] (f : α → ℕ) (g : κ → ℕ) : ∑ x : α × κ, f x.1 * g x.2 = (∑ x, f x) * ∑ y, g y := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

omit [NeZero t] [NeZero a] [NeZero l] in
theorem count_sum {T A L : ℕ} (w0 : T + 1 = t) (w1 : A + 1 = a) (w2 : L + 1 = l) :
    T * (a * (l * l)) + 1 * (A * (l * l)) + 1 * (1 * (L * l)) + 1 * (1 * (1 * L)) + 1 = t * (a * (l * l)) := by
  subst w0 w1 w2; ring

/-- **There are `3|X| + 1` links off the tree.** -/
theorem card_free : Fintype.card (Fr t a l) = 3 * Fintype.card (BX t a l) + 1 := by
  have ht := NeZero.pos t
  have ha := NeZero.pos a
  have hl := NeZero.pos l
  have h1 : Fintype.card {e : BX t a l × Fin 4 // tr e.1 e.2} + Fintype.card (Fr t a l) = Fintype.card (BX t a l) * 4 := by
    rw [Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _), Fintype.card_prod, Fintype.card_fin]
  have h2 : Fintype.card {e : BX t a l × Fin 4 // tr e.1 e.2} + 1 = Fintype.card (BX t a l) := by
    rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right, Fin.sum_univ_four]
    have w0 := count_wall t ht
    have w1 := count_wall a ha
    have w2 := count_wall l hl
    have z0 := count_zero t ht
    have z1 := count_zero a ha
    have z2 := count_zero l hl
    set T := ∑ i : Fin t, (if (i : ℕ) + 1 = t then 0 else 1)
    set A := ∑ i : Fin a, (if (i : ℕ) + 1 = a then 0 else 1)
    set L := ∑ i : Fin l, (if (i : ℕ) + 1 = l then 0 else 1)
    have s0 : ∑ x : BX t a l, (if tr x 0 then 1 else 0) = T * (a * (l * l)) := by
      have h : ∀ x : BX t a l, (if tr x 0 then 1 else 0) = (if (x.1 : ℕ) + 1 = t then 0 else 1) * 1 := fun x => by
        have : tr x 0 ↔ ¬ ((x.1 : ℕ) + 1 = t) := ⟨fun h => h.1, fun h => ⟨h, fun ν hν => absurd hν (Fin.not_lt_zero ν)⟩⟩
        by_cases h : (x.1 : ℕ) + 1 = t <;> simp [this, h]
      simp only [h]
      rw [sum_pair (fun i : Fin t => if (i : ℕ) + 1 = t then 0 else 1) fun _ => 1]
      simp [T]
    have s1 : ∑ x : BX t a l, (if tr x 1 then 1 else 0) = 1 * (A * (l * l)) := by
      have h : ∀ x : BX t a l, (if tr x 1 then 1 else 0) = (if (x.1 : ℕ) = 0 then 1 else 0) * ((if (x.2.1 : ℕ) + 1 = a then 0 else 1) * 1) := fun x => by
        have : tr x 1 ↔ ¬ ((x.2.1 : ℕ) + 1 = a) ∧ (x.1 : ℕ) = 0 := ⟨fun h => ⟨h.1, h.2 0 (by decide)⟩, fun h => ⟨h.1, fun ν hν => by
          fin_cases ν <;> first | exact h.2 | exact absurd hν (by decide)⟩⟩
        by_cases h : (x.2.1 : ℕ) + 1 = a <;> by_cases h' : (x.1 : ℕ) = 0 <;> simp [this, h, h']
      simp only [h]
      rw [sum_pair (fun i : Fin t => if (i : ℕ) = 0 then 1 else 0) fun y : Fin a × Fin l × Fin l => (if (y.1 : ℕ) + 1 = a then 0 else 1) * 1, z0, sum_pair (fun i : Fin a => if (i : ℕ) + 1 = a then 0 else 1) fun _ => 1]
      simp [A]
    have s2 : ∑ x : BX t a l, (if tr x 2 then 1 else 0) = 1 * (1 * (L * l)) := by
      have h : ∀ x : BX t a l, (if tr x 2 then 1 else 0) = (if (x.1 : ℕ) = 0 then 1 else 0) * ((if (x.2.1 : ℕ) = 0 then 1 else 0) * ((if (x.2.2.1 : ℕ) + 1 = l then 0 else 1) * 1)) := fun x => by
        have : tr x 2 ↔ ¬ ((x.2.2.1 : ℕ) + 1 = l) ∧ (x.1 : ℕ) = 0 ∧ (x.2.1 : ℕ) = 0 := ⟨fun h => ⟨h.1, h.2 0 (by decide), h.2 1 (by decide)⟩, fun h => ⟨h.1, fun ν hν => by
          fin_cases ν <;> first | exact h.2.1 | exact h.2.2 | exact absurd hν (by decide)⟩⟩
        by_cases h : (x.2.2.1 : ℕ) + 1 = l <;> by_cases h' : (x.1 : ℕ) = 0 <;> by_cases h'' : (x.2.1 : ℕ) = 0 <;> simp [this, h, h', h'']
      simp only [h]
      rw [sum_pair (fun i : Fin t => if (i : ℕ) = 0 then 1 else 0) fun y : Fin a × Fin l × Fin l => (if (y.1 : ℕ) = 0 then 1 else 0) * ((if (y.2.1 : ℕ) + 1 = l then 0 else 1) * 1), z0,
        sum_pair (fun i : Fin a => if (i : ℕ) = 0 then 1 else 0) fun y : Fin l × Fin l => (if (y.1 : ℕ) + 1 = l then 0 else 1) * 1, z1, sum_pair (fun i : Fin l => if (i : ℕ) + 1 = l then 0 else 1) fun _ => 1]
      simp [L]
    have s3 : ∑ x : BX t a l, (if tr x 3 then 1 else 0) = 1 * (1 * (1 * L)) := by
      have h : ∀ x : BX t a l, (if tr x 3 then 1 else 0) =
          (if (x.1 : ℕ) = 0 then 1 else 0) * ((if (x.2.1 : ℕ) = 0 then 1 else 0) * ((if (x.2.2.1 : ℕ) = 0 then 1 else 0) * (if (x.2.2.2 : ℕ) + 1 = l then 0 else 1))) := fun x => by
        have : tr x 3 ↔ ¬ ((x.2.2.2 : ℕ) + 1 = l) ∧ (x.1 : ℕ) = 0 ∧ (x.2.1 : ℕ) = 0 ∧ (x.2.2.1 : ℕ) = 0 :=
          ⟨fun h => ⟨h.1, h.2 0 (by decide), h.2 1 (by decide), h.2 2 (by decide)⟩, fun h => ⟨h.1, fun ν hν => by
            fin_cases ν <;> first | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2 | exact absurd hν (by decide)⟩⟩
        by_cases h : (x.2.2.2 : ℕ) + 1 = l <;> by_cases h' : (x.1 : ℕ) = 0 <;> by_cases h'' : (x.2.1 : ℕ) = 0 <;> by_cases h3 : (x.2.2.1 : ℕ) = 0 <;> simp [this, h, h', h'', h3]
      simp only [h]
      rw [sum_pair (fun i : Fin t => if (i : ℕ) = 0 then 1 else 0) fun y : Fin a × Fin l × Fin l => (if (y.1 : ℕ) = 0 then 1 else 0) * ((if (y.2.1 : ℕ) = 0 then 1 else 0) * (if (y.2.2 : ℕ) + 1 = l then 0 else 1)), z0,
        sum_pair (fun i : Fin a => if (i : ℕ) = 0 then 1 else 0) fun y : Fin l × Fin l => (if (y.1 : ℕ) = 0 then 1 else 0) * (if (y.2 : ℕ) + 1 = l then 0 else 1), z1, sum_pair (fun i : Fin l => if (i : ℕ) = 0 then 1 else 0) (fun i : Fin l => if (i : ℕ) + 1 = l then 0 else 1), z2]
    rw [s0, s1, s2, s3]
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact count_sum w0 w1 w2
  omega

end RH.TwistedTorus

end

#print axioms RH.TwistedTorus.integral_cut
#print axioms RH.TwistedTorus.integral_free
#print axioms RH.TwistedTorus.card_free
