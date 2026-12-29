import Vendor.Whole.Dec29.HurwitzP2.Lattices

/-!
# The Hurwitz class number relation at `p²`

Tom, 2026-12-29: "Prove TowerShape". For every odd prime `p` and every `N`,

  **`12H(p²N) + (−N/p)·12H(N) + p·12H(N/p²) = (p + 1)·12H(N)`** (`hurwitz12_p2`; `H(N/p²) = 0` unless `p² ∣ N`),

the Hecke operator `T_{p²}` on Zagier's class-number series, in the tree's `RH.Gross23.hurwitz12`; `hurwitzH_p2` is the
same in `H = RH.WeilES.hurwitzH`.

The proof is a double count of the integer matrices `B` of determinant `p` with `f ∘ B = g`, `f` reduced of
discriminant `−N`, `g` reduced of discriminant `−p²N`, each weighted `(24/formAut f)(24/formAut g)`:

* by right cosets `B = Ar p o · γ` (`card_det_eq_sum`), the orbit count (`orbit_sum`) of each of the `p + 1` forms
  `f ∘ Ar p o` gives `24 (p + 1)` for every `f` (`sum_over_g`), so the total is `24 (p + 1) · 12H(N)`;
* by left cosets `B = δ · (Ar p o)ᵀ` (`card_det_eq_sum_left`), `f ∘ δ` is `g` read on a superlattice of index `p` on
  which `g` is integral (`act_Ar_transpose_iff`), and the orbit count of each such form gives `24 · sCount p g`
  (`sum_over_f`), so the total is `24 Σ_g (24/formAut g) · sCount p g`;
* `sCount p g = 1 + (−N/p)[p ∣ g] + (p − (−N/p))[p² ∣ g]` (`sCount_eq`), and the reduced forms of discriminant `−p²N`
  divisible by `k` are `k` times those of discriminant `−p²N/k²` (`sum_dvdAll`).
-/

set_option autoImplicit false

open scoped MatrixGroups Matrix

namespace RH.HurwitzP2

open RH.DeuringCount

/-- The weight `24/formAut f` of `hurwitz12`. -/
abbrev wt (f : ℤ × ℤ × ℤ) : ℕ := 24 / formAut f

/-- A positive definite form is positive at every nonzero vector. -/
theorem val_pos {f : ℤ × ℤ × ℤ} (h1 : 0 < f.1) (hd : disc f < 0) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < val f x y := by
  obtain ⟨a, b, c⟩ := f
  simp only [disc] at hd h1
  unfold val
  simp only
  have key : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) = (2 * a * x + b * y) ^ 2 - (b ^ 2 - 4 * a * c) * y ^ 2 := by
    ring
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := hxy.resolve_right (by simp)
    have : 0 < x ^ 2 := by positivity
    nlinarith
  · have hy2 : 0 < y ^ 2 := by positivity
    have h4 : 0 < 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) := by
      rw [key]; nlinarith [sq_nonneg (2 * a * x + b * y), mul_pos (neg_pos.2 hd) hy2]
    by_contra hc
    push Not at hc
    nlinarith

theorem reduced_pos {D : ℤ} {f : ℤ × ℤ × ℤ} (hf : IsReducedForm D f) : 0 < f.1 := by
  have := hf.1; omega

theorem reduced_disc {D : ℤ} {f : ℤ × ℤ × ℤ} (hf : IsReducedForm D f) : disc f = -D := hf.2.2.2.2.2

section Prime

variable (p : ℕ) [hp : Fact p.Prime]

/-- The matrices `B` of determinant `p` with `f ∘ B = g`. -/
noncomputable def pairCount (f g : ℤ × ℤ × ℤ) : ℕ :=
  Nat.card {B : Matrix (Fin 2) (Fin 2) ℤ // B.det = p ∧ act f B = g}

theorem act_Ar_pos {f : ℤ × ℤ × ℤ} (h1 : 0 < f.1) (hd : disc f < 0) (o : Option (ZMod p)) :
    0 < (act f (Ar p o)).1 := by
  cases o with
  | none =>
    show 0 < val f ((Ar p none) 0 0) ((Ar p none) 1 0)
    refine val_pos h1 hd (Or.inl ?_)
    simp [Ar, hp.out.ne_zero]
  | some i =>
    show 0 < val f ((Ar p (some i)) 0 0) ((Ar p (some i)) 1 0)
    refine val_pos h1 hd (Or.inl ?_)
    simp [Ar]

/-- **Over `g`, each `f` of discriminant `−N` meets the reduced forms with total weight `24 (p + 1)`.** -/
theorem sum_over_g (N : ℕ) (hN : 0 < N) (f : ℤ × ℤ × ℤ) (h1 : 0 < f.1) (hd : disc f = -N) :
    ∑ g ∈ reducedForms (p ^ 2 * N), wt g * pairCount p f g = 24 * (p + 1) := by
  have hdn : disc f < 0 := by rw [hd]; omega
  have hpN : 0 < p ^ 2 * N := Nat.mul_pos (pow_pos hp.out.pos 2) hN
  have hpN' : (0 : ℤ) < ((p ^ 2 * N : ℕ) : ℤ) := by exact_mod_cast hpN
  have hdisc : ∀ o, disc (act f (Ar p o)) = -((p ^ 2 * N : ℕ) : ℤ) := fun o => by
    rw [disc_act, det_Ar, hd]; push_cast; ring
  have hsplit : ∀ g, pairCount p f g = ∑ o, Nat.card {γ : SL(2, ℤ) // actS (act f (Ar p o)) γ = g} := by
    intro g
    rw [pairCount, card_det_eq_sum p (fun B => act f B = g) (fun o => ?_)]
    · simp only [actS, act_mul]
    · have := finite_fiber (act f (Ar p o)) g (act_Ar_pos p h1 hdn o) (by rw [hdisc o]; linarith)
      simpa only [actS, act_mul] using this
  simp_rw [hsplit, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun o _ => orbit_sum (p ^ 2 * N) hpN (act f (Ar p o)) (act_Ar_pos p h1 hdn o) (hdisc o)),
    Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card, smul_eq_mul, mul_comm]

/-- `δ ↦ δ⁻¹`: the `δ` with `f ∘ δ · (Ar p o)ᵀ = g` are the inverses of the `γ` with `down p o g ∘ γ = f`. -/
def leftEquiv (o : Option (ZMod p)) (f g : ℤ × ℤ × ℤ) (hI : IntAt p o g) :
    {δ : SL(2, ℤ) // act f ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (Ar p o)ᵀ) = g} ≃
      {γ : SL(2, ℤ) // actS (down p o g) γ = f} where
  toFun δ := ⟨δ.1⁻¹, by
    have h := δ.2
    rw [← act_mul, act_Ar_transpose_iff] at h
    rw [← h.2]
    exact actS_inv_actS f δ.1⟩
  invFun γ := ⟨γ.1⁻¹, by
    rw [← act_mul, act_Ar_transpose_iff]
    refine ⟨hI, ?_⟩
    show actS f γ.1⁻¹ = down p o g
    exact (congrArg (fun x => actS x γ.1⁻¹) γ.2).symm.trans (actS_inv_actS _ _)⟩
  left_inv δ := Subtype.ext (inv_inv δ.1)
  right_inv γ := Subtype.ext (inv_inv γ.1)

theorem left_isEmpty (o : Option (ZMod p)) (f g : ℤ × ℤ × ℤ) (hI : ¬ IntAt p o g) :
    IsEmpty {δ : SL(2, ℤ) // act f ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (Ar p o)ᵀ) = g} :=
  ⟨fun δ => by
    have h := δ.2
    rw [← act_mul, act_Ar_transpose_iff] at h
    exact hI h.1⟩

/-- `g` read on a superlattice of index `p` on which it is integral is positive definite of discriminant `−N`. -/
theorem down_spec (N : ℤ) (o : Option (ZMod p)) (g : ℤ × ℤ × ℤ) (hI : IntAt p o g) (hg1 : 0 < g.1)
    (hgd : disc g = -((p : ℤ) ^ 2 * N)) : 0 < (down p o g).1 ∧ disc (down p o g) = -N := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hact : act (down p o g) (Ar p o)ᵀ = g := (act_Ar_transpose_iff p o _ g).2 ⟨hI, rfl⟩
  refine ⟨?_, ?_⟩
  · cases o with
    | none =>
      rw [act_Ar_none_transpose] at hact
      have h := congrArg Prod.fst hact
      simp only at h
      rw [← h] at hg1
      have : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
      exact pos_of_mul_pos_left hg1 this.le
    | some i =>
      rw [act_Ar_some_transpose] at hact
      have h := congrArg Prod.fst hact
      simp only at h
      rw [h]; exact hg1
  · have h := congrArg disc hact
    rw [disc_act, Matrix.det_transpose, det_Ar, hgd] at h
    have : (p : ℤ) ^ 2 * disc (down p o g) = (p : ℤ) ^ 2 * (-N) := by linear_combination h
    exact mul_left_cancel₀ (pow_ne_zero 2 hp0) this

/-- **Over `f`, each `g` of discriminant `−p²N` meets the reduced forms with total weight `24 · sCount p g`.** -/
theorem sum_over_f (N : ℕ) (hN : 0 < N) (g : ℤ × ℤ × ℤ) (hg1 : 0 < g.1) (hgd : disc g = -((p : ℤ) ^ 2 * N)) :
    ∑ f ∈ reducedForms N, wt f * pairCount p f g = 24 * sCount p g := by
  have hc : ∀ (o : Option (ZMod p)) (f : ℤ × ℤ × ℤ),
      Nat.card {δ : SL(2, ℤ) // act f ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (Ar p o)ᵀ) = g} =
        if IntAt p o g then Nat.card {γ : SL(2, ℤ) // actS (down p o g) γ = f} else 0 := by
    intro o f
    split_ifs with hI
    · exact Nat.card_congr (leftEquiv p o f g hI)
    · have := left_isEmpty p o f g hI
      exact Nat.card_of_isEmpty
  have hfin : ∀ (f : ℤ × ℤ × ℤ) (o : Option (ZMod p)),
      Finite {δ : SL(2, ℤ) // act f ((δ : Matrix (Fin 2) (Fin 2) ℤ) * (Ar p o)ᵀ) = g} := by
    intro f o
    by_cases hI : IntAt p o g
    · obtain ⟨hpos, hdd⟩ := down_spec p N o g hI hg1 hgd
      rw [(leftEquiv p o f g hI).finite_iff]
      exact finite_fiber _ f hpos (by rw [hdd]; omega)
    · have := left_isEmpty p o f g hI
      infer_instance
  have hsplit : ∀ f, pairCount p f g = ∑ o : Option (ZMod p),
      if IntAt p o g then Nat.card {γ : SL(2, ℤ) // actS (down p o g) γ = f} else 0 := by
    intro f
    rw [pairCount, card_det_eq_sum_left p (fun B => act f B = g) (hfin f)]
    exact Finset.sum_congr rfl fun o _ => hc o f
  simp_rw [hsplit, Finset.mul_sum]
  rw [Finset.sum_comm]
  have ho : ∀ o : Option (ZMod p), ∑ f ∈ reducedForms N,
      wt f * (if IntAt p o g then Nat.card {γ : SL(2, ℤ) // actS (down p o g) γ = f} else 0) =
        if IntAt p o g then 24 else 0 := by
    intro o
    split_ifs with hI
    · obtain ⟨hpos, hdd⟩ := down_spec p N o g hI hg1 hgd
      exact orbit_sum N hN (down p o g) hpos hdd
    · simp
  rw [Finset.sum_congr rfl (fun o _ => ho o), sCount, Finset.card_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun o _ => by split_ifs <;> simp

/-- **The double count**: `(p + 1) · 12H(N) = Σ_{g reduced, disc −p²N} (24/formAut g) · sCount p g`. -/
theorem double_count (N : ℕ) (hN : 0 < N) :
    (p + 1) * RH.Gross23.hurwitz12 N = ∑ g ∈ reducedForms (p ^ 2 * N), wt g * sCount p g := by
  have key : ∑ f ∈ reducedForms N, ∑ g ∈ reducedForms (p ^ 2 * N), wt f * (wt g * pairCount p f g) =
      ∑ g ∈ reducedForms (p ^ 2 * N), ∑ f ∈ reducedForms N, wt g * (wt f * pairCount p f g) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun f _ => by ring
  have lhs : ∑ f ∈ reducedForms N, ∑ g ∈ reducedForms (p ^ 2 * N), wt f * (wt g * pairCount p f g) =
      24 * ((p + 1) * RH.Gross23.hurwitz12 N) := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun f hf => by
      rw [sum_over_g p N hN f (reduced_pos (isReducedForm_of_mem hf)) (reduced_disc (isReducedForm_of_mem hf))]]
    rw [← Finset.sum_mul, sum_reducedForms]
    ring
  have rhs : ∑ g ∈ reducedForms (p ^ 2 * N), ∑ f ∈ reducedForms N, wt g * (wt f * pairCount p f g) =
      24 * ∑ g ∈ reducedForms (p ^ 2 * N), wt g * sCount p g := by
    simp_rw [← Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg' := isReducedForm_of_mem hg
    rw [sum_over_f p N hN g (reduced_pos hg') (by rw [reduced_disc hg']; push_cast; ring)]
    ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 24) (lhs.symm.trans (key.trans rhs))

end Prime

/-! ## Content -/

/-- `k · f`. -/
def scale (k : ℤ) (f : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (k * f.1, k * f.2.1, k * f.2.2)

theorem formAut_scale {k : ℤ} (hk : k ≠ 0) (f : ℤ × ℤ × ℤ) : formAut (scale k f) = formAut f := by
  obtain ⟨a, b, c⟩ := f
  simp only [formAut, scale, mul_eq_zero, hk, false_or, mul_right_inj' hk]

theorem isReducedForm_scale_iff {k : ℤ} (hk : 0 < k) (M : ℤ) (f : ℤ × ℤ × ℤ) :
    IsReducedForm (k ^ 2 * M) (scale k f) ↔ IsReducedForm M f := by
  obtain ⟨a, b, c⟩ := f
  simp only [IsReducedForm, scale]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨?_, ?_, ?_, ?_, fun h => ?_, ?_⟩
    · by_contra hc; push Not at hc; nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
    · have := h5 (by rw [h]); nlinarith
    · have : k ^ 2 * (b ^ 2 - 4 * a * c) = k ^ 2 * (-M) := by linear_combination h6
      exact mul_left_cancel₀ (pow_ne_zero 2 hk.ne') this
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, fun h => ?_, by linear_combination k ^ 2 * h6⟩
    have : a = c := mul_left_cancel₀ hk.ne' h
    have := h5 this; positivity

/-- **The reduced forms of discriminant `−k²M` divisible by `k` are `k` times those of discriminant `−M`.** -/
theorem sum_dvdAll (k M : ℕ) (hk : 0 < k) :
    ∑ g ∈ (reducedForms (k ^ 2 * M)).filter (DvdAll (k : ℤ)), wt g = RH.Gross23.hurwitz12 M := by
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk
  have himg : (reducedForms (k ^ 2 * M)).filter (DvdAll (k : ℤ)) = (reducedForms M).image (scale k) := by
    ext ⟨g1, g2, g3⟩
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hg, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
      simp only at ha hb hc
      subst ha hb hc
      refine ⟨(a, b, c), mem_reducedForms ?_, rfl⟩
      have h := isReducedForm_of_mem hg
      rw [← isReducedForm_scale_iff hk0]
      push_cast at h
      exact h
    · rintro ⟨⟨a, b, c⟩, hf, he⟩
      simp only [scale, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine ⟨mem_reducedForms ?_, ⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩⟩
      push_cast
      exact (isReducedForm_scale_iff hk0 M (a, b, c)).2 (isReducedForm_of_mem hf)
  rw [himg, Finset.sum_image]
  · rw [← sum_reducedForms]
    exact Finset.sum_congr rfl fun f _ => by rw [wt, formAut_scale hk0.ne']
  · intro f _ f' _ h
    simp only [scale, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact Prod.ext (mul_left_cancel₀ hk0.ne' h1) (Prod.ext (mul_left_cancel₀ hk0.ne' h2) (mul_left_cancel₀ hk0.ne' h3))

/-- No reduced form of discriminant `−p²N` is divisible by `p²` unless `p² ∣ N`. -/
theorem filter_dvdAll_sq_empty (p N : ℕ) (hp : 0 < p) (hN : ¬ p ^ 2 ∣ N) :
    (reducedForms (p ^ 2 * N)).filter (DvdAll ((p : ℤ) ^ 2)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  rintro g hg ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩
  have hd := reduced_disc (isReducedForm_of_mem hg)
  obtain ⟨g1, g2, g3⟩ := g
  simp only at ha hb hc
  subst ha hb hc
  simp only [disc] at hd
  push_cast at hd
  apply hN
  have hp0 : (p : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne')
  have : (p : ℤ) ^ 2 * ((p : ℤ) ^ 2 * (4 * a * c - b ^ 2)) = (p : ℤ) ^ 2 * N := by linear_combination -hd
  have h' : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) := ⟨4 * a * c - b ^ 2, by push_cast; exact (mul_left_cancel₀ hp0 this).symm⟩
  exact_mod_cast h'

/-! ## The relation -/

/-- **The Hurwitz class number relation at `p²`**, for every odd prime `p` and every `N`:
`12H(p²N) + (−N/p)·12H(N) + p·[p² ∣ N]·12H(N/p²) = (p + 1)·12H(N)`. -/
theorem hurwitz12_p2 (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (N : ℕ) :
    (RH.Gross23.hurwitz12 (p ^ 2 * N) : ℤ) + legendreSym p (-(N : ℤ)) * RH.Gross23.hurwitz12 N +
      p * (if p ^ 2 ∣ N then (RH.Gross23.hurwitz12 (N / p ^ 2) : ℤ) else 0) =
        (p + 1) * RH.Gross23.hurwitz12 N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : RH.Gross23.hurwitz12 0 = 0 := by decide
    simp [h0]
  set L := legendreSym p (-(N : ℤ)) with hL
  have hdc := congrArg (Nat.cast : ℕ → ℤ) (double_count p N hN)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sum] at hdc
  -- expand `sCount`
  have hs : ∀ g ∈ reducedForms (p ^ 2 * N), (sCount p g : ℤ) = 1 + L * (if DvdAll p g then 1 else 0) +
      ((p : ℤ) - L) * (if DvdAll ((p : ℤ) ^ 2) g then 1 else 0) := fun g hg => by
    refine sCount_eq p hp2 N g ?_
    rw [reduced_disc (isReducedForm_of_mem hg)]; push_cast; ring
  rw [Finset.sum_congr rfl fun g hg => by rw [hs g hg]] at hdc
  simp only [mul_add, mul_one, Finset.sum_add_distrib] at hdc
  have e1 : ∑ g ∈ reducedForms (p ^ 2 * N), ((wt g : ℕ) : ℤ) = RH.Gross23.hurwitz12 (p ^ 2 * N) := by
    rw [← sum_reducedForms, Nat.cast_sum]
  have e2 : ∑ g ∈ reducedForms (p ^ 2 * N), ((wt g : ℕ) : ℤ) * (L * if DvdAll (p : ℤ) g then 1 else 0) =
      L * RH.Gross23.hurwitz12 N := by
    rw [← sum_dvdAll p N hp.out.pos, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> ring
  have e3 : ∑ g ∈ reducedForms (p ^ 2 * N), ((wt g : ℕ) : ℤ) * (((p : ℤ) - L) * if DvdAll ((p : ℤ) ^ 2) g then 1 else 0) =
      p * (if p ^ 2 ∣ N then (RH.Gross23.hurwitz12 (N / p ^ 2) : ℤ) else 0) := by
    have hsum : ∑ g ∈ reducedForms (p ^ 2 * N), ((wt g : ℕ) : ℤ) * (((p : ℤ) - L) * if DvdAll ((p : ℤ) ^ 2) g then 1 else 0) =
        ((p : ℤ) - L) * ∑ g ∈ (reducedForms (p ^ 2 * N)).filter (DvdAll ((p : ℤ) ^ 2)), ((wt g : ℕ) : ℤ) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> ring
    rw [hsum]
    split_ifs with hdvd
    · obtain ⟨M, hM⟩ := hdvd
      have hL0 : L = 0 := by
        rw [hL, legendreSym.eq_zero_iff, hM]
        push_cast
        rw [ZMod.natCast_self]; ring
      have hM' : N / p ^ 2 = M := by
        rw [hM, Nat.mul_div_cancel_left M (pow_pos hp.out.pos 2)]
      rw [hL0, sub_zero, hM']
      congr 1
      have h := sum_dvdAll (p ^ 2) M (pow_pos hp.out.pos 2)
      rw [show (p ^ 2) ^ 2 * M = p ^ 2 * N by rw [hM]; ring] at h
      push_cast at h
      rw [← h, Nat.cast_sum]
    · rw [filter_dvdAll_sq_empty p N hp.out.pos hdvd]
      simp
  rw [e1, e2, e3] at hdc
  linarith

/-- **The Hurwitz relation at `p²` for `H = hurwitz12/12`**: `H(p²N) + (−N/p) H(N) + p H(N/p²) = (p + 1) H(N)`. -/
theorem hurwitzH_p2 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (N : ℕ) :
    RH.WeilES.hurwitzH (p ^ 2 * N) + legendreSym p (-(N : ℤ)) * RH.WeilES.hurwitzH N +
      p * (if p ^ 2 ∣ N then RH.WeilES.hurwitzH (N / p ^ 2) else 0) = (p + 1) * RH.WeilES.hurwitzH N := by
  have h := congrArg (Int.cast : ℤ → ℚ) (hurwitz12_p2 p hp2 N)
  push_cast at h
  unfold RH.WeilES.hurwitzH
  split_ifs with hd
  · rw [if_pos hd] at h
    linear_combination h / 12
  · rw [if_neg hd] at h
    linear_combination h / 12

end RH.HurwitzP2
