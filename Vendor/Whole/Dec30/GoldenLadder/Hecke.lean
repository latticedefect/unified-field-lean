import Vendor.Whole.Dec30.GoldenLadder.OddRungs

/-!
# The Hecke recursion at one prime of `ℤ[φ]`

For a prime `π` of `ℤ[φ]` of norm `q`, with the two facts the counts so far rest on (every icosian whose reduced norm `π` divides
has a right factor of norm `π`, `PData.cover`, and that factor is unique up to a unit unless the icosian is `π` times an icosian,
`PData.uniq`), the counts at `π^k μ` for `π ∤ μ` obey Hecke's recursion

  `#T(π^{k+2} μ) + q · #T(π^k μ) = (q + 1) · #T(π^{k+1} μ)`,

and so `#T(π^k μ) = (1 + q + ⋯ + q^k) · #T(μ)` (`hecke`).

**Why.** Count the pairs `(z, w)` with `nrd z = π^{k+1} μ`, `nrd w = π`, by their product `x`. If `x` is not `π` times an icosian it
has one right factor of norm `π` up to a unit, so 120 pairs; its reduction is a matrix of rank one, with one line as kernel. If
`x = π x'`, every `w` of norm `π` is a right factor, `x = (x' w̄) w`, so `#T(π) = 120 (q + 1)` pairs; and those `x` are as many as the
`x'` of norm `π^k μ`.

* `PData π q`: the data at a prime: `gold π > 0`, `#T(π) = 120 (q + 1)`, `cover`, `uniq`. `uniq_of_assoc` derives `uniq` from the
  dichotomy "unit multiples or coprime" that `assoc_or_coprime` gives.
* `fiber_sum`: the double count. **`hecke_one`**: `#T(π μ) = (q + 1) #T(μ)` for `π ∤ μ`. **`hecke_two`**: the recursion.
  **`hecke`**: `#T(π^k μ) = σ_q(k) #T(μ)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell

/-- `π` divides `z` in `ℤ[φ]`. -/
def DvdZ (π z : Z2) : Prop := ∃ w : Z2, z = cm π w

/-- `x` is `π` times an icosian. -/
def InPiR (π : Z2) (x : IR) : Prop := ∃ z : IR, x = scl π * z

/-- `π^k` in `ℤ[φ]`. -/
def zp (π : Z2) : ℕ → Z2
  | 0 => (1, 0)
  | k + 1 => cm π (zp π k)

/-- `1 + q + ⋯ + q^k`. -/
def sigq (q k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), q ^ i

/-- **The data at a prime `π` of norm `q`.** -/
structure PData (π : Z2) (q : ℕ) : Prop where
  hpos : 0 < gold π
  card : (Tn π).card = 120 * (q + 1)
  cover : ∀ x : IR, DvdZ π (nrdZ x) → ∃ y g : IR, nrdZ g = π ∧ x = y * g
  uniq : ∀ x y y' b b' : IR, nrdZ b = π → nrdZ b' = π → x = y * b → x = y' * b' → ¬ InPiR π x →
    ∃ c : IR, nrdZ c = (1, 0) ∧ b' = c * b

theorem cm_one_left (z : Z2) : cm (1, 0) z = z := Prod.ext (by simp [cm]) (by simp [cm])

theorem cm_one_right (z : Z2) : cm z (1, 0) = z := by rw [cm_comm, cm_one_left]

theorem cm_cancel_left {π a b : Z2} (h : 0 < gold π) (e : cm π a = cm π b) : a = b :=
  cancel_gold h (by rw [cm_comm a, cm_comm b]; exact e)

theorem scl_ne_zero' {π : Z2} (h : 0 < gold π) : scl π ≠ 0 := by
  apply scl_ne_zero
  rintro rfl
  simp [gold] at h

theorem cancel_scl {π : Z2} (h : 0 < gold π) {a b : IR} (e : scl π * a = scl π * b) : a = b := by
  have h0 : ((scl π : IR) : Quaternion ℝ) ≠ 0 := fun h0 => scl_ne_zero' h (Subtype.ext h0)
  apply Subtype.ext
  have := congrArg Subtype.val e
  push_cast at this
  exact mul_left_cancel₀ h0 this

theorem nrdZ_scl_mul (π : Z2) (z : IR) : nrdZ (scl π * z) = cm (cm π π) (nrdZ z) := by
  rw [nrdZ_mul, nrdZ_scl]

/-- **Uniqueness of the right factor from the dichotomy.** -/
theorem uniq_of_assoc {π : Z2}
    (h : ∀ g g' : IR, nrdZ g = π → nrdZ g' = π →
      (∃ c : IR, nrdZ c = (1, 0) ∧ g' = c * g) ∨ ∃ a b : IR, 1 = a * g + b * g') :
    ∀ x y y' b b' : IR, nrdZ b = π → nrdZ b' = π → x = y * b → x = y' * b' → ¬ InPiR π x →
      ∃ c : IR, nrdZ c = (1, 0) ∧ b' = c * b := by
  intro x y y' b b' hb hb' hx hx' hn
  rcases h b b' hb hb' with h1 | ⟨α, β, h1⟩
  · exact h1
  · exfalso
    apply hn
    have e1 : b * hstar x = scl π * hstar y := by rw [hx, hstar_mul, ← mul_assoc, self_mul_hstar, hb]
    have e2 : b' * hstar x = scl π * hstar y' := by rw [hx', hstar_mul, ← mul_assoc, self_mul_hstar, hb']
    have hsx : hstar x = scl π * (α * hstar y + β * hstar y') := by
      calc hstar x = (α * b + β * b') * hstar x := by rw [← h1, one_mul]
        _ = α * (b * hstar x) + β * (b' * hstar x) := by noncomm_ring
        _ = _ := by rw [e1, e2, scl_central, scl_central, mul_add]
    refine ⟨hstar (α * hstar y + β * hstar y'), ?_⟩
    rw [← hstar_hstar x, hsx, hstar_mul, hstar_scl, ← scl_comm]

variable {π : Z2} {q : ℕ}

/-- The fibers of `(z, w) ↦ z w` over the icosians of norm `π λ`. -/
theorem fiber_card (D : PData π q) (lam : Z2) (x : IR) (hx : nrdZ x = cm π lam) :
    ((Tn lam ×ˢ Tn π).filter (fun zw : IR × IR => zw.1 * zw.2 = x)).card = if InPiR π x then 120 * (q + 1) else 120 := by
  classical
  split_ifs with hR
  · obtain ⟨x', rfl⟩ := hR
    have hx' : cm π (nrdZ x') = lam := by
      rw [nrdZ_scl_mul, cm_assoc] at hx
      exact cm_cancel_left D.hpos hx
    have e : (Tn lam ×ˢ Tn π).filter (fun zw : IR × IR => zw.1 * zw.2 = scl π * x') =
        (Tn π).image (fun w => (x' * hstar w, w)) := by
      ext ⟨z, w⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, mem_Tn, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hz, hw⟩, hzw⟩
        refine ⟨w, hw, ?_, rfl⟩
        apply cancel_scl D.hpos
        have e1 : z * (w * hstar w) = scl π * x' * hstar w := by rw [← mul_assoc, hzw]
        rw [self_mul_hstar, hw, ← scl_comm, mul_assoc] at e1
        exact e1.symm
      · rintro ⟨w', hw', rfl, rfl⟩
        refine ⟨⟨?_, hw'⟩, ?_⟩
        · rw [nrdZ_mul, nrdZ_hstar, hw', cm_comm, hx']
        · rw [mul_assoc, hstar_mul_self, hw', scl_comm]
    rw [e, Finset.card_image_of_injective _ (fun w w' h => congrArg Prod.snd h), D.card]
  · obtain ⟨y, g, hg, hxg⟩ := D.cover x ⟨lam, hx⟩
    have hy : nrdZ y = lam := by
      apply cancel_gold D.hpos
      rw [← hg, ← nrdZ_mul, ← hxg, hx, hg, cm_comm]
    have hg0 : g ≠ 0 := by
      rintro rfl
      have h1 := gold_nrdZ (0 : IR)
      rw [hg] at h1
      push_cast at h1
      simp only [map_zero] at h1
      linarith [D.hpos]
    have e : (Tn lam ×ˢ Tn π).filter (fun zw : IR × IR => zw.1 * zw.2 = x) =
        (Tn (1, 0)).image (fun c => (y * hstar c, c * g)) := by
      ext ⟨z, w⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, mem_Tn, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hz, hw⟩, hzw⟩
        obtain ⟨c, hc, hwc⟩ := D.uniq x y z g w hg hw hxg hzw.symm hR
        refine ⟨c, hc, ?_, hwc.symm⟩
        have e1 : (z * c) * g = y * g := by rw [mul_assoc, ← hwc, hzw, hxg]
        rw [← mul_right_cancel_IR hg0 e1, mul_assoc, mul_hstar_unit hc, mul_one]
      · rintro ⟨c, hc, rfl, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [nrdZ_mul, nrdZ_hstar, hc, hy, cm_one_right]
        · rw [nrdZ_mul, hc, hg, cm_one_left]
        · rw [mul_assoc, ← mul_assoc (hstar c), hstar_mul_unit hc, one_mul, hxg]
    rw [e, Finset.card_image_of_injective _ (fun c c' h => mul_right_cancel_IR hg0 (congrArg Prod.snd h)), card_Tn_one]

/-- **The double count**: `#T(λ) · 120 (q + 1) = 120 · #{not π times} + 120 (q + 1) · #{π times}`. -/
theorem fiber_sum (D : PData π q) (lam : Z2) :
    (Tn lam).card * (120 * (q + 1)) =
      120 * ((Tn (cm π lam)).filter (fun x => ¬ InPiR π x)).card +
        120 * (q + 1) * ((Tn (cm π lam)).filter (fun x => InPiR π x)).card := by
  classical
  have hmaps : ∀ zw ∈ Tn lam ×ˢ Tn π, zw.1 * zw.2 ∈ Tn (cm π lam) := by
    intro zw hzw
    rw [Finset.mem_product, mem_Tn, mem_Tn] at hzw
    rw [mem_Tn, nrdZ_mul, hzw.1, hzw.2, cm_comm]
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [Finset.card_product, D.card] at hcard
  have h1 : ∑ x ∈ Tn (cm π lam), ((Tn lam ×ˢ Tn π).filter (fun zw : IR × IR => zw.1 * zw.2 = x)).card =
      ∑ x ∈ Tn (cm π lam), (if InPiR π x then 120 * (q + 1) else 120) :=
    Finset.sum_congr rfl (fun x hx => fiber_card D lam x (mem_Tn.1 hx))
  rw [hcard, h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  simp only [smul_eq_mul]
  ring

theorem inPiR_card (D : PData π q) (lam : Z2) :
    ((Tn (cm π (cm π lam))).filter (fun x => InPiR π x)).card = (Tn lam).card := by
  classical
  have e : (Tn (cm π (cm π lam))).filter (fun x => InPiR π x) = (Tn lam).image (fun x' => scl π * x') := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, mem_Tn]
    constructor
    · rintro ⟨hx, x', rfl⟩
      refine ⟨x', ?_, rfl⟩
      rw [nrdZ_scl_mul, cm_assoc] at hx
      exact cm_cancel_left D.hpos (cm_cancel_left D.hpos hx)
    · rintro ⟨x', hx', rfl⟩
      exact ⟨by rw [nrdZ_scl_mul, hx', cm_assoc], x', rfl⟩
  rw [e, Finset.card_image_of_injective _ (fun a b h => cancel_scl D.hpos h)]

/-- **`#T(π μ) = (q + 1) #T(μ)`** for `π ∤ μ`. -/
theorem hecke_one (D : PData π q) (μ : Z2) (hμ : ¬ DvdZ π μ) : (Tn (cm π μ)).card = (q + 1) * (Tn μ).card := by
  classical
  have h := fiber_sum D μ
  have h0 : ((Tn (cm π μ)).filter (fun x => InPiR π x)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x hx ⟨x', rfl⟩
    apply hμ
    refine ⟨nrdZ x', ?_⟩
    have := mem_Tn.1 hx
    rw [nrdZ_scl_mul, cm_assoc] at this
    exact (cm_cancel_left D.hpos this).symm
  have hs := Finset.card_filter_add_card_filter_not (s := Tn (cm π μ)) (fun x => InPiR π x)
  rw [h0] at h hs
  nlinarith

/-- **Hecke's recursion**: `#T(π² λ) + q #T(λ) = (q + 1) #T(π λ)`. -/
theorem hecke_two (D : PData π q) (lam : Z2) :
    (Tn (cm π (cm π lam))).card + q * (Tn lam).card = (q + 1) * (Tn (cm π lam)).card := by
  classical
  have h := fiber_sum D (cm π lam)
  rw [inPiR_card D lam] at h
  have hs := Finset.card_filter_add_card_filter_not (s := Tn (cm π (cm π lam))) (fun x => InPiR π x)
  rw [inPiR_card D lam] at hs
  nlinarith

theorem sig_succ (q k : ℕ) : sigq q (k + 1) = sigq q k + q ^ (k + 1) := by
  simp only [sigq, Finset.sum_range_succ]

/-- **`#T(π^k μ) = (1 + q + ⋯ + q^k) #T(μ)`** for `π ∤ μ`. -/
theorem hecke (D : PData π q) (μ : Z2) (hμ : ¬ DvdZ π μ) (k : ℕ) :
    (Tn (cm (zp π k) μ)).card = sigq q k * (Tn μ).card := by
  have e : ∀ k, cm (zp π (k + 1)) μ = cm π (cm (zp π k) μ) := fun k => by simp only [zp, cm_assoc]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [zp, sigq, cm_one_left]
    | 1 =>
      rw [e 0]
      simp only [zp, cm_one_left]
      rw [hecke_one D μ hμ]
      simp only [sigq, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add]
      ring
    | k + 2 =>
      have h := hecke_two D (cm (zp π k) μ)
      rw [← e k, ← e (k + 1), ih (k + 1) (by omega), ih k (by omega)] at h
      have hs : sigq q (k + 2) + q * sigq q k = (q + 1) * sigq q (k + 1) := by
        rw [sig_succ q (k + 1), sig_succ q k]; ring
      have hs' := congrArg (fun t => t * (Tn μ).card) hs
      linarith

end RH.GoldenLadder

end
