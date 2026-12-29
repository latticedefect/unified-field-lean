import Vendor.Whole.Dec29.EichlerSelberg.HeckeOp

/-!
# Orbit sums under `M ↦ T M`, and the orbit principle

`T^k M = (a + kc, b + kd; c, d)` (`shiftT`). For `η` finite at determinant `p`, the orbit sum
`os η M = Σ_k η(T^k M)` is finite, `T`-invariant, and commutes with right multiplication (`os_right`).

* **`orbit_principle`**: if every orbit sum of `η` vanishes, then `Σ_{det M = p} η(M) Φ(M) = 0` for every `Φ` with
  `Φ(T M) = Φ(M)`: `η = ρ(T⁻¹ ·) − ρ` with `ρ(M) = Σ_{k ≥ 1} η(T^k M)`, finitely supported because the support of `η`
  meets each orbit in a set of diameter at most `2R` (`R` the box radius).
* **`descent`**: if `a(M) = a(MT) + a(MT')` and `a` vanishes when a bottom entry exceeds `R`, then `a(M) = 0`
  whenever `c, d > 0` (Popa–Zagier, proof of Lemma 2 and Theorem A).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelberg

open Mat

/-- `T^k M = (a + kc, b + kd; c, d)`. -/
def shiftT (k : ℤ) (M : Mat) : Mat := ⟨M.a + k * M.c, M.b + k * M.d, M.c, M.d⟩

theorem shiftT_zero (M : Mat) : shiftT 0 M = M := by ext <;> simp [shiftT]
theorem shiftT_shiftT (j k : ℤ) (M : Mat) : shiftT j (shiftT k M) = shiftT (j + k) M := by
  ext <;> simp [shiftT] <;> ring
theorem det_shiftT (k : ℤ) (M : Mat) : (shiftT k M).det = M.det := by simp only [shiftT, Mat.det]; ring
theorem shiftT_mul (k : ℤ) (M g : Mat) : shiftT k M * g = shiftT k (M * g) := by
  ext <;> simp [shiftT] <;> ring
theorem shiftT_neg (k : ℤ) (M : Mat) : shiftT k (-M) = -shiftT k M := by ext <;> simp [shiftT] <;> ring
theorem T_mul_eq (M : Mat) : T * M = shiftT 1 M := by ext <;> simp [T, shiftT]

theorem shiftT_injective {M : Mat} (h : M.c ≠ 0 ∨ M.d ≠ 0) : Function.Injective fun k : ℤ => shiftT k M := by
  intro j k hjk
  simp only [shiftT, Mat.mk.injEq] at hjk
  rcases h with h | h
  · exact mul_right_cancel₀ h (by linarith [hjk.1])
  · exact mul_right_cancel₀ h (by linarith [hjk.2.1])

theorem cd_ne_zero {M : Mat} {p : ℤ} (hp : p ≠ 0) (hd : M.det = p) : M.c ≠ 0 ∨ M.d ≠ 0 := by
  by_contra h; push Not at h
  apply hp; rw [← hd, Mat.det, h.1, h.2]; ring

/-- The orbit sum `Σ_k η(T^k M)`. -/
def os (η : Mat → ℤ) (M : Mat) : ℤ := ∑ᶠ k : ℤ, η (shiftT k M)

theorem finite_orbit {p : ℤ} (hp : p ≠ 0) {η : Mat → ℤ} (h : FinAt p η) {M : Mat} (hd : M.det = p) :
    (Function.support fun k : ℤ => η (shiftT k M)).Finite := by
  refine (h.preimage (shiftT_injective (cd_ne_zero hp hd)).injOn).subset fun k hk => ?_
  exact ⟨by simp only [Set.mem_setOf_eq, det_shiftT, hd], hk⟩

theorem os_shift (η : Mat → ℤ) (j : ℤ) (M : Mat) : os η (shiftT j M) = os η M := by
  unfold os
  simp only [shiftT_shiftT]
  exact finsum_comp_equiv (Equiv.addRight j) (f := fun k => η (shiftT k M))

theorem os_add {p : ℤ} (hp : p ≠ 0) {η η' : Mat → ℤ} (h1 : FinAt p η) (h2 : FinAt p η') {M : Mat}
    (hd : M.det = p) : os (η + η') M = os η M + os η' M := by
  unfold os
  exact finsum_add_distrib (finite_orbit hp h1 hd) (finite_orbit hp h2 hd)

theorem os_neg (η : Mat → ℤ) (M : Mat) : os (-η) M = -os η M := by
  unfold os
  exact finsum_neg_distrib _

theorem os_sub {p : ℤ} (hp : p ≠ 0) {η η' : Mat → ℤ} (h1 : FinAt p η) (h2 : FinAt p η') {M : Mat}
    (hd : M.det = p) : os (η - η') M = os η M - os η' M := by
  rw [sub_eq_add_neg, os_add hp h1 (finAt_neg h2) hd, os_neg, sub_eq_add_neg]

theorem os_right (η : Mat → ℤ) (g M : Mat) : os (fun N => η (N * g)) M = os η (M * g) := by
  unfold os
  simp only [shiftT_mul]

theorem os_negArg (η : Mat → ℤ) (M : Mat) : os (fun N => η (-N)) M = os η (-M) := by
  unfold os
  simp only [shiftT_neg]

theorem os_congr {η η' : Mat → ℤ} (h : ∀ M, η M = η' M) (M : Mat) : os η M = os η' M := by
  unfold os; simp only [h]

/-! ## The orbit principle -/

/-- `ρ(M) = Σ_{k ≥ 1} η(T^k M)`. -/
def tailSum (η : Mat → ℤ) (M : Mat) : ℤ := ∑ᶠ k : ℤ, if 1 ≤ k then η (shiftT k M) else 0

theorem tailSum_shift {p : ℤ} (hp : p ≠ 0) {η : Mat → ℤ} (h : FinAt p η) {M : Mat} (hd : M.det = p) :
    tailSum η (shiftT (-1) M) = η M + tailSum η M := by
  have hfin := finite_orbit hp h hd
  unfold tailSum
  simp only [shiftT_shiftT]
  -- reindex `k ↦ k + 1`
  have e1 : (∑ᶠ k : ℤ, if 1 ≤ k then η (shiftT (k + -1) M) else 0) =
      ∑ᶠ k : ℤ, if 0 ≤ k then η (shiftT k M) else 0 := by
    rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ)) (f := fun k : ℤ => if 1 ≤ k then η (shiftT (k + -1) M) else 0)]
    refine finsum_congr fun k => ?_
    simp only [Equiv.coe_addRight, show k + 1 + -1 = k by ring]
    by_cases hk : 0 ≤ k
    · rw [if_pos (by omega), if_pos hk]
    · rw [if_neg (by omega), if_neg hk]
  rw [e1]
  have e2 : ∀ k : ℤ, (if 0 ≤ k then η (shiftT k M) else 0) =
      (if k = 0 then η (shiftT k M) else 0) + (if 1 ≤ k then η (shiftT k M) else 0) := by
    intro k
    by_cases h0 : k = 0
    · subst h0; simp
    · by_cases h1 : 1 ≤ k
      · rw [if_pos (by omega), if_neg h0, if_pos h1, zero_add]
      · rw [if_neg (by omega), if_neg h0, if_neg h1, add_zero]
  have hs1 : (Function.support fun k : ℤ => if k = 0 then η (shiftT k M) else 0).Finite :=
    (Set.finite_singleton (0 : ℤ)).subset fun k hk => by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hk; exact hk.1
  have hs2 : (Function.support fun k : ℤ => if 1 ≤ k then η (shiftT k M) else 0).Finite :=
    hfin.subset fun k hk => by
      simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hk; exact hk.2
  rw [finsum_congr e2]
  rw [finsum_add_distrib hs1 hs2, finsum_eq_single _ (0 : ℤ) (fun k hk => if_neg hk), if_pos rfl, shiftT_zero]

/-- The support of `ρ = tailSum η` lies between two points of the support of `η` on an orbit, so in a bigger box. -/
theorem tailSum_inBox {p : ℤ} (hp : p ≠ 0) {η : Mat → ℤ} (h : FinAt p η) {R : ℤ} (hR : 0 ≤ R)
    (hbox : ∀ M : Mat, M.det = p → η M ≠ 0 → InBox R M) (hos : ∀ M : Mat, M.det = p → os η M = 0)
    {M : Mat} (hd : M.det = p) (hρ : tailSum η M ≠ 0) : InBox (R + 2 * R * R) M := by
  have hfin := finite_orbit hp h hd
  -- a point of the support beyond `M`
  obtain ⟨k, hk1, hk⟩ : ∃ k : ℤ, 1 ≤ k ∧ η (shiftT k M) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hρ
    unfold tailSum
    rw [finsum_eq_zero_of_forall_eq_zero]
    intro k
    split_ifs with hk
    · exact hc k hk
    · rfl
  -- and one at or before `M`
  obtain ⟨k', hk1', hk'⟩ : ∃ k' : ℤ, k' ≤ 0 ∧ η (shiftT k' M) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hρ
    rw [← hos M hd]
    unfold tailSum os
    refine finsum_congr fun j => ?_
    split_ifs with hj
    · rfl
    · exact (hc j (by omega)).symm
  have hN := hbox _ (by rw [det_shiftT, hd]) hk
  have hN' := hbox _ (by rw [det_shiftT, hd]) hk'
  obtain ⟨a, b, c, d⟩ := M
  simp only [shiftT, InBox] at hN hN' ⊢
  obtain ⟨hNa, hNb, hNc, hNd⟩ := hN
  obtain ⟨hNa', hNb', -, -⟩ := hN'
  have hcd := cd_ne_zero hp hd
  simp only at hcd
  rw [abs_le] at hNa hNb hNc hNd hNa' hNb'
  -- the two support points are at most `2R` apart
  have hkk : k - k' ≤ 2 * R := by
    rcases hcd with hc | hc
    · rcases lt_or_gt_of_ne hc with hc | hc <;> nlinarith
    · rcases lt_or_gt_of_ne hc with hc | hc <;> nlinarith
  have hk2 : k ≤ 2 * R := by omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> nlinarith

/-- `M ↦ T M` as an equivalence. -/
def shiftEquiv : Mat ≃ Mat where
  toFun := shiftT 1
  invFun := shiftT (-1)
  left_inv M := by rw [shiftT_shiftT]; simp [shiftT_zero]
  right_inv M := by rw [shiftT_shiftT]; simp [shiftT_zero]

/-- **The orbit principle**: a formal sum at determinant `p` whose orbit sums all vanish kills every `T`-invariant
`Φ`. -/
theorem orbit_principle {V : Type*} [AddCommGroup V] {p : ℤ} (hp : p ≠ 0) {η : Mat → ℤ} (h : FinAt p η) {R : ℤ}
    (hR : 0 ≤ R) (hbox : ∀ M : Mat, M.det = p → η M ≠ 0 → InBox R M)
    (hos : ∀ M : Mat, M.det = p → os η M = 0) (Φ : Mat → V) (hΦ : ∀ M, Φ (shiftT 1 M) = Φ M) :
    ∑ᶠ M : Mat, (if M.det = p then η M • Φ M else 0) = 0 := by
  set ρ := tailSum η with hρdef
  have hρfin : FinAt p ρ := (finite_inBox (R + 2 * R * R)).subset fun M hM =>
    tailSum_inBox hp h hR hbox hos hM.1 hM.2
  have hρ1 : FinAt p (fun M => ρ (shiftT (-1) M)) :=
    finAt_comp hρfin shiftEquiv.symm (fun M => det_shiftT _ _)
  have hsupp : ∀ f : Mat → ℤ, FinAt p f →
      (Function.support fun M : Mat => if M.det = p then f M • Φ M else 0).Finite := by
    intro f hf
    refine hf.subset fun M hM => ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hM
    exact ⟨hM.1, fun h0 => hM.2 (by rw [h0, zero_smul])⟩
  have e : ∀ M : Mat, (if M.det = p then η M • Φ M else 0) =
      (if M.det = p then ρ (shiftT (-1) M) • Φ M else 0) - (if M.det = p then ρ M • Φ M else 0) := by
    intro M
    split_ifs with hM
    · rw [← sub_smul, hρdef, tailSum_shift hp h hM, add_sub_cancel_right]
    · rw [sub_zero]
  rw [finsum_congr e, finsum_sub_distrib (hsupp _ hρ1) (hsupp _ hρfin), sub_eq_zero]
  rw [← finsum_comp_equiv shiftEquiv]
  refine finsum_congr fun M => ?_
  simp only [shiftEquiv, Equiv.coe_fn_mk, det_shiftT, shiftT_shiftT, show (-1 : ℤ) + 1 = 0 by norm_num, shiftT_zero,
    hΦ]

/-! ## Descent -/

/-- **Descent** (Popa–Zagier): if `a(M) = a(MT) + a(MT')` at determinant `p` and `a` vanishes once a bottom entry
exceeds `R`, then `a(M) = 0` whenever `c, d > 0`. -/
theorem descent {p : ℤ} (a : Mat → ℤ) (R : ℤ)
    (hR : ∀ M : Mat, M.det = p → a M ≠ 0 → |M.c| ≤ R ∧ |M.d| ≤ R)
    (hT : ∀ M : Mat, M.det = p → a M = a (M * T) + a (M * T')) :
    ∀ M : Mat, M.det = p → 0 < M.c → 0 < M.d → a M = 0 := by
  have hdetT : ∀ M : Mat, (M * T).det = M.det := fun M => by rw [det_mul]; simp [T, Mat.det]
  have hdetT' : ∀ M : Mat, (M * T').det = M.det := fun M => by rw [det_mul]; simp [T', Mat.det]
  suffices H : ∀ n : ℕ, ∀ M : Mat, M.det = p → 0 < M.c → 0 < M.d → 2 * R - (M.c + M.d) < n → a M = 0 by
    intro M hd hc hdd
    exact H (2 * R - (M.c + M.d) + 1).toNat M hd hc hdd (by omega)
  intro n
  induction n with
  | zero =>
    intro M hd hc hdd hn
    by_contra h0
    obtain ⟨h1, h2⟩ := hR M hd h0
    rw [abs_le] at h1 h2
    omega
  | succ n ih =>
    intro M hd hc hdd hn
    by_cases hbig : 2 * R < M.c + M.d
    · by_contra h0
      obtain ⟨h1, h2⟩ := hR M hd h0
      rw [abs_le] at h1 h2
      omega
    · rw [hT M hd]
      have e1 : (M * T).c = M.c := by simp [T]
      have e2 : (M * T).d = M.c + M.d := by simp [T]
      have e3 : (M * T').c = M.c + M.d := by simp [T']
      have e4 : (M * T').d = M.d := by simp [T']
      rw [ih (M * T) (by rw [hdetT, hd]) (by rw [e1]; exact hc) (by rw [e2]; omega) (by rw [e1, e2]; omega),
        ih (M * T') (by rw [hdetT', hd]) (by rw [e3]; omega) (by rw [e4]; exact hdd) (by rw [e3, e4]; omega)]
      rfl

end RH.EichlerSelberg
