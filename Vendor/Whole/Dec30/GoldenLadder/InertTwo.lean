import Vendor.Whole.Dec30.GoldenLadder.TwoCheck

/-!
# The inert prime 2: `600` icosians of reduced norm `2` and `2520` of reduced norm `4`

**What the tree had**, used here by name: the icosian ring and its arithmetic (`IR`, `rep`, `vecOf`, `nrdZ`, `hstar`, `scl`,
`Icosians.lean`), the fold of `E₈` onto it and its injectivity (`ico`, `A1_ico`, `A2_ico`, `A1_add`, `Alin_injective`,
`toSRE_injective`), the norm form in lattice coordinates (`qi_vecOf`), the 120 units (`card_Tn_one`), and the finite check of
`TwoCheck.lean`.

* `icoE`, the icosian of a lattice vector: an additive bijection `ℤ⁸ ≅ IR` with inverse `vecOf` (`icoE_add`, `icoE_injective`,
  `vecOf_add`).
* `EvI x`: `x` is twice an icosian, exactly when its lattice coordinates are even (`evI_iff_vec`), read off its doubled
  coordinates by the norm form and the dual basis (`vecOf_eq_bil`, `evI_iff_evenQ`).
* `nrdZ_add_two`: `nrd (a + 2c) = nrd a + 2 tr(a c̄) + 4 nrd c`, so the reduced norm modulo 2 depends only on the class.
* **`kill`**: an icosian not twice an icosian, with reduced norm `0` modulo `2`, times the conjugate of exactly one of the five
  steps `1 + u` is twice an icosian; then it is a right multiple of that step (`factor_of_evI`). This is the statement that its
  reduction is a matrix of rank one over `𝔽₄`, with one of the five lines as kernel.
* **`count_two`**: `120 · 5 = 600` icosians of reduced norm `2`: a unit times one of the five steps, in one way.
* **`count_four`**: `120 · 21 = 2520` of reduced norm `4`: the 120 doubled units and `120 · 20` products of two steps that do not
  turn back, by counting the `600 · 600` pairs.

**What it teaches.** At an inert prime the count is `N(2) + 1 = 5` lines, not `(p + 1)²`: one prime of norm 4 above 2, and its
residue field `𝔽₄` has a projective line of 5 points. On norm `4 = 2²` the count is `1 + 4 + 16 = 21` copies of the 600-cell, the
paths of length two on the tree of `PGL₂(ℚ₂(√5))` that do not turn back (`5 · 4 = 20`) and the one that does (`2` itself).
No division algorithm is needed: 256 classes, checked by the kernel.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell Real CartanMatrix
open scoped Matrix

local notation "φ" => goldenRatio

attribute [-instance] Classical.decEq Classical.propDecidable

/-! ### The icosians are `ℤ⁸` -/

theorem sreR_add (v w : Fin 8 → ℤ) : sreR (v + w) = sreR v + sreR w := by
  funext k
  simp only [sreR, toSRE, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  push_cast; ring

/-- The icosian of a lattice vector. -/
def icoE (v : Fin 8 → ℤ) : IR := ⟨R φ (ico v), (mem_iff _).2 ⟨v, rfl⟩⟩

theorem rep_icoE (v : Fin 8 → ℤ) : rep (icoE v) = ico v := rep_eq rfl

theorem icoE_add (v w : Fin 8 → ℤ) : icoE (v + w) = icoE v + icoE w := by
  apply Subtype.ext
  show R φ (ico (v + w)) = R φ (ico v) + R φ (ico w)
  rw [← A1_ico, ← A1_ico, ← A1_ico, sreR_add, A1_add]

theorem icoE_zero : icoE 0 = 0 := by simpa using icoE_add 0 0

theorem icoE_injective : Function.Injective icoE := by
  intro v w h
  have h1 : ico v = ico w := by rw [← rep_icoE, ← rep_icoE, h]
  have hA1 : A1 (sreR v) = A1 (sreR w) := by rw [A1_ico, A1_ico, h1]
  have hA2 : A2 (sreR v) = A2 (sreR w) := by rw [A2_ico, A2_ico, h1]
  have hs : sreR v = sreR w := Alin_injective (by
    show Avec (sreR v) = Avec (sreR w)
    simp only [Avec, hA1, hA2])
  apply toSRE_injective
  funext k
  have := congrFun hs k
  simp only [sreR] at this
  have : (toSRE v k : ℝ) = toSRE w k := by linarith
  exact_mod_cast this

theorem icoE_vecOf (x : IR) : icoE (vecOf x) = x := Subtype.ext (R_rep x)

theorem vecOf_icoE (v : Fin 8 → ℤ) : vecOf (icoE v) = v := icoE_injective (icoE_vecOf _)

theorem vecOf_add (x y : IR) : vecOf (x + y) = vecOf x + vecOf y :=
  icoE_injective (by rw [icoE_vecOf, icoE_add, icoE_vecOf, icoE_vecOf])

/-! ### Twice an icosian -/

/-- `x` is twice an icosian. -/
def EvI (x : IR) : Prop := ∃ y : IR, x = y + y

theorem evI_add_two {a c : IR} : EvI (a + (c + c)) ↔ EvI a := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y - c, by rw [show a = a + (c + c) - (c + c) by abel, hy]; abel⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y + c, by abel⟩

theorem evI_iff_vec (x : IR) : EvI x ↔ ∀ j, 2 ∣ vecOf x j := by
  constructor
  · rintro ⟨y, rfl⟩ j
    rw [vecOf_add, Pi.add_apply]
    exact ⟨vecOf y j, by ring⟩
  · intro h
    choose k hk using h
    refine ⟨icoE k, ?_⟩
    calc x = icoE (vecOf x) := (icoE_vecOf x).symm
      _ = icoE (k + k) := by congr 1; funext j; rw [Pi.add_apply, hk j]; ring
      _ = icoE k + icoE k := icoE_add k k

/-- The class modulo 2: the lattice coordinates modulo 2. -/
def resv (x : IR) : Fin 8 → ℤ := fun j => vecOf x j % 2

/-- Half the even part. -/
def halfv (x : IR) : Fin 8 → ℤ := fun j => vecOf x j / 2

theorem decomp (x : IR) : x = icoE (resv x) + (icoE (halfv x) + icoE (halfv x)) := by
  rw [← icoE_add, ← icoE_add]
  conv_lhs => rw [← icoE_vecOf x]
  congr 1; funext j; simp only [resv, halfv, Pi.add_apply]; omega

theorem add_self_eq (y : IR) : y + y = scl (2, 0) * y := by
  apply Subtype.ext
  show (y : Quaternion ℝ) + y = ((scl (2, 0) : IR) : Quaternion ℝ) * y
  rw [coe_scl]
  have hg : gold (2, 0) = 2 := by simp [gold]
  rw [hg, Quaternion.coe_mul_eq_smul, two_smul]

theorem cancel_two {a b : IR} (h : a + a = b + b) : a = b := by
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  push_cast at h'
  have e : (2 : ℝ) • (a : Quaternion ℝ) = (2 : ℝ) • (b : Quaternion ℝ) := by rw [two_smul, two_smul]; exact h'
  exact smul_right_injective _ two_ne_zero e

theorem nrdZ_add_self (y : IR) : nrdZ (y + y) = cm (4, 0) (nrdZ y) := by
  rw [add_self_eq, nrdZ_mul, nrdZ_scl]; rfl

/-! ### The reduced norm modulo 2 -/

theorem gold_add' (z w : Z2) : gold (z + w) = gold z + gold w := by
  simp only [gold, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem gold_sub' (z w : Z2) : gold (z - w) = gold z - gold w := by
  simp only [gold, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem gold_zsmul (n : ℤ) (z : Z2) : gold (n • z) = n * gold z := by
  simp only [gold, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; push_cast; ring

/-- `nrd (a + 2c) = nrd a + 2 tr(a c̄) + 4 nrd c`. -/
theorem nrdZ_add_two (a c : IR) :
    nrdZ (a + (c + c)) = nrdZ a + (2 : ℤ) • (nrdZ (a + c) - nrdZ a - nrdZ c) + (4 : ℤ) • nrdZ c := by
  apply gold_injective
  rw [gold_add', gold_add', gold_zsmul, gold_zsmul, gold_sub', gold_sub', gold_nrdZ, gold_nrdZ, gold_nrdZ, gold_nrdZ]
  push_cast
  simp only [Quaternion.normSq_def', Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]
  ring

theorem nrdZ_mod_two (a c : IR) :
    (nrdZ (a + (c + c))).1 % 2 = (nrdZ a).1 % 2 ∧ (nrdZ (a + (c + c))).2 % 2 = (nrdZ a).2 % 2 := by
  have h := nrdZ_add_two a c
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_sub, Prod.snd_sub] at h1 h2
  omega

/-! ### Reading the lattice coordinates from the doubled coordinates -/

theorem E8_transpose : E₈.transpose = E₈ := by decide +kernel

theorem E8_symm (v w : Fin 8 → ℤ) : v ⬝ᵥ (E₈ *ᵥ w) = w ⬝ᵥ (E₈ *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, E8_transpose, dotProduct_comm]

theorem nrdZ_add_fst (x y : IR) :
    (nrdZ (x + y)).1 = (nrdZ x).1 + (nrdZ y).1 + vecOf x ⬝ᵥ (E₈ *ᵥ vecOf y) := by
  have h1 := qi_vecOf x
  have h2 := qi_vecOf y
  have h3 := qi_vecOf (x + y)
  rw [vecOf_add] at h3
  have e : (vecOf x + vecOf y) ⬝ᵥ (E₈ *ᵥ (vecOf x + vecOf y)) =
      vecOf x ⬝ᵥ (E₈ *ᵥ vecOf x) + vecOf y ⬝ᵥ (E₈ *ᵥ vecOf y) + 2 * vecOf x ⬝ᵥ (E₈ *ᵥ vecOf y) := by
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, E8_symm (vecOf y) (vecOf x)]; ring
  linarith

theorem bilQ_rep (x y : IR) : bilQ (rep x) (rep y) = (nrdZ (x + y)).1 - (nrdZ x).1 - (nrdZ y).1 := by
  unfold bilQ
  rw [← rep_add, nrdRaw_eq, nrdRaw_eq, nrdRaw_eq]
  dsimp only
  omega

/-- **The lattice coordinates are the pairings with the dual basis.** -/
theorem vecOf_eq_bil (z : IR) (j : Fin 8) : vecOf z j = bilQ (rep z) (dualQ j) := by
  rw [dualQ_eq, ← rep_icoE, bilQ_rep, nrdZ_add_fst, vecOf_icoE]
  have hcol : E₈ *ᵥ (fun i => Cinv i j) = Pi.single j 1 := by
    funext k
    have e : (E₈ *ᵥ fun i => Cinv i j) k = (E₈ * Cinv) k j := rfl
    rw [e, E8_mul_Cinv, Matrix.one_apply, Pi.single_apply]
  rw [hcol, dotProduct_single, mul_one]; ring

theorem evI_iff_evenQ (z : IR) : EvI z ↔ evenQ (rep z) = true := by
  rw [evI_iff_vec, evenQ, decide_eq_true_iff]
  refine forall_congr' fun j => ?_
  rw [vecOf_eq_bil]
  omega

/-! ### The five steps -/

theorem half_twice (P : Q8) : P.twice.half = P := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩⟩ := P
  simp only [Q8.twice, Q8.half, halfZ, Q8.mk.injEq, Prod.mk_add_mk, Prod.mk.injEq]
  omega

theorem rep_mul' (x y : IR) : rep (x * y) = ((rep x).mulRaw (rep y)).half := by
  rw [← rep_mul, half_twice]

theorem stp_mem (i : Fin 5) : R φ (stp i) ∈ icosianRing := by
  rw [stp, R_add_vendored, R_one0_vendored]
  exact add_mem one_mem_ring (unit_mem (uu_mem i).1)

/-- **The step `1 + u` at 2**, as an icosian. -/
def stepG (i : Fin 5) : IR := ⟨R φ (stp i), stp_mem i⟩

theorem rep_stepG (i : Fin 5) : rep (stepG i) = stp i := rep_eq rfl

theorem nrdZ_stepG (i : Fin 5) : nrdZ (stepG i) = (2, 0) := by
  have h := nrdRaw_eq (stepG i)
  rw [rep_stepG, stp_nrdRaw] at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only at h1 h2
  exact Prod.ext (by simp only; omega) (by simp only; omega)

theorem stepG_ne_zero (i : Fin 5) : stepG i ≠ 0 := by
  intro h
  have := nrdZ_stepG i
  rw [h] at this
  have h0 := NI_eq_zero (0 : IR)
  have h1 : NI (0 : IR) = 4 := by simp only [NI, this, normN]; rfl
  have h2 := h0.2 rfl
  omega

/-! ### Each class of reduced norm `0` modulo 2 is killed by exactly one step -/

theorem evq_iff (x : IR) (i : Fin 5) : EvI (x * hstar (stepG i)) ↔ evq (resv x) i = true := by
  have e : x * hstar (stepG i) = icoE (resv x) * hstar (stepG i) +
      (icoE (halfv x) * hstar (stepG i) + icoE (halfv x) * hstar (stepG i)) := by
    conv_lhs => rw [decomp x]
    rw [add_mul, add_mul]
  rw [e, evI_add_two, evI_iff_evenQ, rep_mul', rep_icoE, rep_hstar, rep_stepG]
  rfl

theorem chk_fun (f : Fin 8 → Fin 2) : chk (fun j => ((f j : ℕ) : ℤ)) := by
  have h := chk_all (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)
  convert h using 2
  rename_i j
  fin_cases j <;> rfl

theorem chk_resv (x : IR) : chk (resv x) := by
  have hb : ∀ j, (resv x j).toNat < 2 := fun j => by
    have h0 := Int.emod_nonneg (vecOf x j) (by norm_num : (2 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos (vecOf x j) (by norm_num : (0 : ℤ) < 2)
    simp only [resv]; omega
  have e : resv x = fun j => (((⟨(resv x j).toNat, hb j⟩ : Fin 2) : ℕ) : ℤ) := by
    funext j
    have h0 := Int.emod_nonneg (vecOf x j) (by norm_num : (2 : ℤ) ≠ 0)
    simp only [resv] at h0 ⊢
    omega
  rw [e]
  exact chk_fun _

/-- **One step kills each class of reduced norm `0` modulo 2.** -/
theorem kill (x : IR) (hx : ¬ EvI x) (h1 : (nrdZ x).1 % 2 = 0) (h2 : (nrdZ x).2 % 2 = 0) :
    ∃ i, EvI (x * hstar (stepG i)) ∧ ∀ j, EvI (x * hstar (stepG j)) → j = i := by
  have hne : resv x ≠ 0 := by
    intro h0
    apply hx
    rw [decomp x, h0, icoE_zero, zero_add]
    exact ⟨_, rfl⟩
  have hnz : nz8 (ico (resv x)) = true := by
    have hm := nrdZ_mod_two (icoE (resv x)) (icoE (halfv x))
    rw [← decomp x] at hm
    have hr := nrdRaw_eq (icoE (resv x))
    rw [rep_icoE] at hr
    rw [nz8, decide_eq_true_iff, hr]
    simp only
    omega
  have hc := chk_resv x hne
  rw [hnz, if_pos rfl] at hc
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
  refine ⟨a, ?_, ?_⟩
  · rw [evq_iff]
    have : a ∈ Finset.univ.filter fun i : Fin 5 => evq (resv x) i = true := by rw [ha]; exact Finset.mem_singleton_self a
    exact (Finset.mem_filter.1 this).2
  · intro j hj
    rw [evq_iff] at hj
    have : j ∈ Finset.univ.filter fun i : Fin 5 => evq (resv x) i = true := Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
    rw [ha] at this
    exact Finset.mem_singleton.1 this

theorem factor_of_evI {x : IR} {i : Fin 5} (h : EvI (x * hstar (stepG i))) : ∃ y, x = y * stepG i := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y, cancel_two ?_⟩
  have e : x * (hstar (stepG i) * stepG i) = (y + y) * stepG i := by rw [← mul_assoc, hy]
  rw [hstar_mul_self, nrdZ_stepG, ← scl_comm, ← add_self_eq, add_mul] at e
  exact e

theorem evI_of_factor (y : IR) (i : Fin 5) : EvI (y * stepG i * hstar (stepG i)) :=
  ⟨y, by rw [mul_assoc, self_mul_hstar, nrdZ_stepG, ← scl_comm, ← add_self_eq]⟩

theorem not_evI {x : IR} {a : ℤ} (hx : nrdZ x = (a, 0)) (ha : a % 4 ≠ 0) : ¬ EvI x := by
  rintro ⟨y, rfl⟩
  rw [nrdZ_add_self] at hx
  have := congrArg Prod.fst hx
  simp only [cm] at this
  omega

theorem unit_of_cm {y : IR} {z : Z2} (hz : 0 < gold z) (h : cm (nrdZ y) z = z) : nrdZ y = (1, 0) :=
  cancel_gold hz (by rw [h]; simp [cm])

/-- **Every icosian of reduced norm 2 is a unit times one of the five steps.** -/
theorem two_form {w : IR} (hw : nrdZ w = (2, 0)) : ∃ c i, nrdZ c = (1, 0) ∧ w = c * stepG i := by
  obtain ⟨i, hi, -⟩ := kill w (not_evI hw (by norm_num)) (by rw [hw]; rfl) (by rw [hw]; rfl)
  obtain ⟨c, rfl⟩ := factor_of_evI hi
  refine ⟨c, i, unit_of_cm (z := (2, 0)) (by simp [gold]) ?_, rfl⟩
  rw [← nrdZ_stepG i, ← nrdZ_mul, hw, nrdZ_stepG]

/-! ### The counts -/

/-- **`600 = 120 · 5` icosians of reduced norm `2`.** -/
theorem count_two : (Tn (2, 0)).card = 600 := by
  classical
  have hT : Tn (2, 0) = (Tn (1, 0) ×ˢ (Finset.univ : Finset (Fin 5))).image (fun ci => ci.1 * stepG ci.2) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, mem_Tn, Finset.mem_univ, and_true, Prod.exists]
    constructor
    · intro hx
      obtain ⟨c, i, hc, rfl⟩ := two_form hx
      exact ⟨c, i, hc, rfl⟩
    · rintro ⟨c, i, hc, rfl⟩
      rw [nrdZ_mul, hc, nrdZ_stepG]; rfl
  rw [hT, Finset.card_image_of_injOn, Finset.card_product, card_Tn_one, Finset.card_univ, Fintype.card_fin]
  rintro ⟨c, i⟩ hci ⟨c', j⟩ hcj h
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_Tn] at hci hcj h
  have hx : nrdZ (c * stepG i) = (2, 0) := by rw [nrdZ_mul, hci.1, nrdZ_stepG]; rfl
  obtain ⟨k, -, hk⟩ := kill (c * stepG i) (not_evI hx (by norm_num)) (by rw [hx]; rfl) (by rw [hx]; rfl)
  have hik : i = k := hk i (evI_of_factor c i)
  have hjk : j = k := hk j (by rw [h]; exact evI_of_factor c' j)
  have hij : i = j := hik.trans hjk.symm
  subst hij
  rw [mul_right_cancel_IR (stepG_ne_zero i) h]

theorem hstar_mul_unit {c : IR} (hc : nrdZ c = (1, 0)) : hstar c * c = 1 := by rw [hstar_mul_self, hc, scl_one]

theorem mul_hstar_unit {c : IR} (hc : nrdZ c = (1, 0)) : c * hstar c = 1 := by rw [self_mul_hstar, hc, scl_one]

/-- **`2520 = 120 · 21` icosians of reduced norm `4`.** -/
theorem count_four : (Tn (4, 0)).card = 2520 := by
  classical
  have h2 := count_two
  have hmaps : ∀ zw ∈ Tn (2, 0) ×ˢ Tn (2, 0), zw.1 * zw.2 ∈ Tn (4, 0) := by
    intro zw hzw
    rw [Finset.mem_product, mem_Tn, mem_Tn] at hzw
    rw [mem_Tn, nrdZ_mul, hzw.1, hzw.2]; rfl
  have hfibE : ∀ x ∈ (Tn (4, 0)).filter EvI,
      ((Tn (2, 0) ×ˢ Tn (2, 0)).filter (fun zw : IR × IR => zw.1 * zw.2 = x)).card = 600 := by
    intro x hx
    obtain ⟨hx, hev⟩ := Finset.mem_filter.1 hx
    have hxn := mem_Tn.1 hx
    · -- `x = 2c`: one pair for each right factor
      obtain ⟨c, rfl⟩ := hev
      have hc : nrdZ c = (1, 0) := by
        rw [nrdZ_add_self] at hxn
        apply cancel_gold (c := (4, 0)) (by simp [gold])
        rw [cm_comm, hxn]; simp [cm]
      have e : (Tn (2, 0) ×ˢ Tn (2, 0)).filter (fun zw : IR × IR => zw.1 * zw.2 = c + c) =
          (Tn (2, 0)).image (fun w => (c * hstar w, w)) := by
        ext ⟨z, w⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, mem_Tn, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hz, hw⟩, hzw⟩
          refine ⟨w, hw, ?_, rfl⟩
          apply cancel_two
          have e1 : z * (w * hstar w) = (c + c) * hstar w := by rw [← mul_assoc, hzw]
          rw [self_mul_hstar, hw, ← scl_comm, ← add_self_eq, add_mul] at e1
          exact e1.symm
        · rintro ⟨w', hw', rfl, rfl⟩
          refine ⟨⟨?_, hw'⟩, ?_⟩
          · rw [nrdZ_mul, nrdZ_hstar, hc, hw']; rfl
          · rw [mul_assoc, hstar_mul_self, hw', ← scl_comm, ← add_self_eq]
      rw [e, Finset.card_image_of_injective _ (fun w w' h => congrArg Prod.snd h), h2]
  have hfibO : ∀ x ∈ (Tn (4, 0)).filter (fun x => ¬ EvI x),
      ((Tn (2, 0) ×ˢ Tn (2, 0)).filter (fun zw : IR × IR => zw.1 * zw.2 = x)).card = 120 := by
    intro x hx
    obtain ⟨hx, hev⟩ := Finset.mem_filter.1 hx
    have hxn := mem_Tn.1 hx
    · -- `x` not twice an icosian: one pair up to a unit
      obtain ⟨i, hi, hu⟩ := kill x hev (by rw [hxn]; rfl) (by rw [hxn]; rfl)
      obtain ⟨y, rfl⟩ := factor_of_evI hi
      have hy : nrdZ y = (2, 0) := by
        apply cancel_gold (c := (2, 0)) (by simp [gold])
        rw [← nrdZ_stepG i, ← nrdZ_mul, hxn, nrdZ_stepG]; rfl
      have e : (Tn (2, 0) ×ˢ Tn (2, 0)).filter (fun zw : IR × IR => zw.1 * zw.2 = y * stepG i) =
          (Tn (1, 0)).image (fun c => (y * hstar c, c * stepG i)) := by
        ext ⟨z, w⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, mem_Tn, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hz, hw⟩, hzw⟩
          obtain ⟨c, j, hc, rfl⟩ := two_form hw
          have hji : j = i := hu j (by rw [← hzw, ← mul_assoc]; exact evI_of_factor (z * c) j)
          subst hji
          refine ⟨c, hc, ?_, rfl⟩
          have e1 : (z * c) * stepG j = y * stepG j := by rw [mul_assoc, hzw]
          rw [← mul_right_cancel_IR (stepG_ne_zero j) e1, mul_assoc, mul_hstar_unit hc, mul_one]
        · rintro ⟨c, hc, rfl, rfl⟩
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · rw [nrdZ_mul, nrdZ_hstar, hc, hy]; rfl
          · rw [nrdZ_mul, hc, nrdZ_stepG]; rfl
          · rw [mul_assoc, ← mul_assoc (hstar c), hstar_mul_unit hc, one_mul]
      rw [e, Finset.card_image_of_injective _ (fun c c' h => mul_right_cancel_IR (stepG_ne_zero i) (congrArg Prod.snd h)),
        card_Tn_one]
  have hev : ((Tn (4, 0)).filter EvI).card = 120 := by
    have e : (Tn (4, 0)).filter EvI = (Tn (1, 0)).image (fun c => c + c) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, mem_Tn]
      constructor
      · rintro ⟨hx, c, rfl⟩
        refine ⟨c, ?_, rfl⟩
        rw [nrdZ_add_self] at hx
        apply cancel_gold (c := (4, 0)) (by simp [gold])
        rw [cm_comm, hx]; simp [cm]
      · rintro ⟨c, hc, rfl⟩
        exact ⟨by rw [nrdZ_add_self, hc]; rfl, c, rfl⟩
    rw [e, Finset.card_image_of_injective _ (fun c c' h => cancel_two h), card_Tn_one]
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [← Finset.sum_filter_add_sum_filter_not (Tn (4, 0)) EvI, Finset.sum_congr rfl hfibE, Finset.sum_congr rfl hfibO,
    Finset.sum_const, Finset.sum_const, Finset.card_product, h2, hev] at hcard
  have hsplit := Finset.card_filter_add_card_filter_not (s := Tn (4, 0)) EvI
  simp only [smul_eq_mul] at hcard
  omega

end RH.GoldenLadder

end
