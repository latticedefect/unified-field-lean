import Vendor.Whole.Dec30.GoldenLadder.PrimeCount

/-!
# `120 (ℓ² + 1)` icosians of reduced norm `ℓ`, at every inert prime `ℓ` of `ℤ[φ]`

Tom, 2026-12-30: "Every prime of ℤ[φ]", "Aim at 120 (N π + 1) for every prime π of ℤ[φ], starting from the two over 11".

A rational prime `ℓ ≡ ±2 (mod 5)` stays prime in `ℤ[φ]`: `x² = x + 1` has no root modulo `ℓ`, the residue field is `𝔽_{ℓ²}`, and
`N(ℓ) = ℓ²`. Here the count of the split primes (`RH.GoldenLadder.card_T`, `120 (p + 1)`) is carried to the inert ones, with `ZMod p`
replaced by a field `K` of `ℓ²` elements holding a root `r`.

**What was there**, used by name: the icosian ring as a type and its arithmetic, `RH.GoldenLadder.IR`, `rep`, `nrdZ`, `NI`, `scl`,
`hstar`, `bezout`, `inv_of_normN_one` (`Icosians.lean`); the totally positive units `tot_pos_unit` (`GoldenPrime.lean`); the scalar
units `uscl`, the finite sets `Tn`, the 120 units `card_Tn_one`, and the whole route of `card_T` (`PrimeCount.lean`), followed step by
step; the matrix map `RH.DLadder.Four.phi0`, `phi0_det`, `phi0_eq_zero`, `phi0_surj` (`ℍ(K) → M₂(K)`, any field with `σ² + τ² = −1`);
`twice_mem`, `scale`, `R_scale` (`ShellFiftyFive.lean`); Mathlib's `FiniteField.sq_add_sq` and `Module.card_eq_pow_finrank`.

* `IPrime ℓ K`: `ℓ` odd, `ℓ ≡ ±2 (mod 5)`, no root of `x² = x + 1` modulo `ℓ`, and a root `r` in a field `K` of `ℓ²` elements.
* `rdK_eq_zero_iff`: `a + b r = 0` in `K` exactly when `ℓ` divides `a` and `b`: `ℓ` is prime in `ℤ[φ]`.
* `normN_mod_five`: a norm of `ℤ[φ]` is `0` or `±1` modulo 5, so never `ℓ` or `ℓ³`.
* `rhoK`, `PhiK`: the icosians modulo `ℓ`, onto `ℍ(K)` and `M₂(K)`, `det Φ(x) = nrd(x)` modulo `ℓ`, kernel `ℓ · IR`.
* `gcd_cases_inert`, `cover_inert`, `assoc_or_coprime_inert`: the right gcd with `ℓ` is a step of norm `ℓ` or `ℓ` itself; two steps are
  unit multiples or coprime.
* `card_ker_K`: a nonzero singular `2 × 2` matrix over `K` kills `|K| = ℓ²` vectors.
* **`card_T_inert`**: **there are `120 (ℓ² + 1)` icosians of reduced norm `ℓ`**.

**What it teaches.** The count at a prime is `120 (N π + 1)` in both cases: the steps over `π` are the points of the projective line
over its residue field, `p + 1` at a split prime and `ℓ² + 1` at an inert one. The only new arithmetic is that `ℓ` and `ℓ³` are not
norms, the reason no step of norm `ℓ` alone exists: a right gcd with `ℓ` jumps from 1 to `ℓ²`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.IcosianPrimes

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell RH.GoldenLadder Real CartanMatrix
open scoped Matrix

local notation "φ" => goldenRatio
local notation "ψ" => goldenConj

/-! ### The data of an inert prime -/

/-- An inert prime `ℓ` of `ℤ[φ]`, with a field `K` of `ℓ²` elements holding a root `r` of `x² = x + 1`. -/
structure IPrime (ℓ : ℕ) (K : Type*) [Field K] [Fintype K] where
  r : K
  hr : r ^ 2 = r + 1
  hnr : ∀ s : ZMod ℓ, s ^ 2 ≠ s + 1
  hcard : Fintype.card K = ℓ ^ 2
  h2 : ℓ ≠ 2
  h5 : ℓ % 5 = 2 ∨ ℓ % 5 = 3

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K ℓ] (P : IPrime ℓ K)

/-- `a + b r` in `K`. -/
def rdK (r : K) (z : Z2) : K := (z.1 : K) + (z.2 : K) * r

theorem rdK_add (r : K) (x y : Z2) : rdK r (x + y) = rdK r x + rdK r y := by
  simp only [rdK, Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem rdK_sub (r : K) (x y : Z2) : rdK r (x - y) = rdK r x - rdK r y := by
  simp only [rdK, Prod.fst_sub, Prod.snd_sub]; push_cast; ring

theorem rdK_neg (r : K) (x : Z2) : rdK r (-x) = -rdK r x := by
  simp only [rdK, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

theorem rdK_cm {r : K} (hr : r ^ 2 = r + 1) (x y : Z2) : rdK r (cm x y) = rdK r x * rdK r y := by
  simp only [rdK, cm]; push_cast; linear_combination (-((x.2 : K) * y.2)) * hr

theorem two_ne_K (h2 : ℓ ≠ 2) : (2 : K) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K ℓ] at this
  exact h2 ((Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_two).1 this)

theorem ell_odd (h2 : ℓ ≠ 2) : ∃ k : ℤ, (ℓ : ℤ) = 2 * k + 1 := by
  obtain ⟨k, hk⟩ := hℓ.out.odd_of_ne_two h2
  exact ⟨k, by rw [hk]; push_cast; ring⟩

include P in
/-- **`ℓ` is prime in `ℤ[φ]`**: `a + b r = 0` in `K` exactly when `ℓ` divides `a` and `b`. -/
theorem rdK_eq_zero_iff (z : Z2) : rdK P.r z = 0 ↔ (ℓ : ℤ) ∣ z.1 ∧ (ℓ : ℤ) ∣ z.2 := by
  let f : ZMod ℓ →+* K := ZMod.castHom (dvd_refl ℓ) K
  have hf : ∀ n : ℤ, f n = (n : K) := fun n => map_intCast f n
  constructor
  · intro h
    have hb : ((z.2 : ℤ) : ZMod ℓ) = 0 := by
      by_contra hb
      set a : ZMod ℓ := (z.1 : ZMod ℓ)
      set b : ZMod ℓ := (z.2 : ZMod ℓ)
      have hfb : f b ≠ 0 := by
        intro h0; apply hb; exact (map_eq_zero_iff f f.injective).1 h0
      have hz2 : (z.2 : K) ≠ 0 := by rw [← hf]; exact hfb
      have hr' : P.r = f (-a / b) := by
        rw [map_div₀, map_neg, hf, hf, eq_div_iff hz2]
        simp only [rdK] at h
        linear_combination h
      apply P.hnr (-a / b)
      apply f.injective
      rw [map_pow, map_add, map_one, ← hr']
      exact P.hr
    refine ⟨?_, (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).1 hb⟩
    have hb' : (z.2 : K) = 0 := by rw [← hf]; simp [hb]
    simp only [rdK, hb', zero_mul, add_zero] at h
    exact (CharP.intCast_eq_zero_iff K ℓ _).1 h
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simp only [rdK, ha, hb]; push_cast
    rw [CharP.cast_eq_zero K ℓ]; ring

/-! ### Norms are `0, ±1` modulo 5 -/

theorem normN_mod_five (z : Z2) : normN z % 5 = 0 ∨ normN z % 5 = 1 ∨ normN z % 5 = 4 := by
  simp only [normN]
  have h1 := Int.emod_emod_of_dvd z.1 (by norm_num : (5 : ℤ) ∣ 5)
  rcases (by omega : z.1 % 5 = 0 ∨ z.1 % 5 = 1 ∨ z.1 % 5 = 2 ∨ z.1 % 5 = 3 ∨ z.1 % 5 = 4) with ha | ha | ha | ha | ha <;>
  rcases (by omega : z.2 % 5 = 0 ∨ z.2 % 5 = 1 ∨ z.2 % 5 = 2 ∨ z.2 % 5 = 3 ∨ z.2 % 5 = 4) with hb | hb | hb | hb | hb <;>
  · simp [pow_two, Int.add_emod, Int.sub_emod, Int.mul_emod, ha, hb]

include P in
theorem not_norm_ell (z : Z2) : normN z ≠ ℓ ∧ normN z ≠ (ℓ : ℤ) ^ 3 := by
  have h := normN_mod_five z
  have h5 := P.h5
  constructor
  · intro e; rw [e] at h; omega
  · intro e; rw [e] at h
    rcases h5 with h5 | h5
    · have : ((ℓ : ℤ) ^ 3) % 5 = 3 := by
        have hl : (ℓ : ℤ) % 5 = 2 := by exact_mod_cast h5
        rw [pow_succ, pow_two, Int.mul_emod, Int.mul_emod (ℓ : ℤ), hl]; norm_num
      omega
    · have : ((ℓ : ℤ) ^ 3) % 5 = 2 := by
        have hl : (ℓ : ℤ) % 5 = 3 := by exact_mod_cast h5
        rw [pow_succ, pow_two, Int.mul_emod, Int.mul_emod (ℓ : ℤ), hl]; norm_num
      omega

/-! ### The icosians modulo `ℓ` -/

/-- An icosian read modulo `ℓ`, as a quaternion over `K`. -/
def toHK (r : K) (x : Q8) : Quaternion K := ⟨rdK r x.x0, rdK r x.x1, rdK r x.x2, rdK r x.x3⟩

theorem toHK_mulRaw {r : K} (hr : r ^ 2 = r + 1) (x y : Q8) : toHK r (x.mulRaw y) = toHK r x * toHK r y := by
  ext
  · rw [Quaternion.re_mul]; simp only [toHK, Q8.mulRaw, rdK_add, rdK_sub, rdK_cm hr]
  · rw [Quaternion.imI_mul]; simp only [toHK, Q8.mulRaw, rdK_add, rdK_sub, rdK_cm hr]
  · rw [Quaternion.imJ_mul]; simp only [toHK, Q8.mulRaw, rdK_add, rdK_sub, rdK_cm hr]
  · rw [Quaternion.imK_mul]; simp only [toHK, Q8.mulRaw, rdK_add, rdK_sub, rdK_cm hr]

theorem normSq_toHK {r : K} (hr : r ^ 2 = r + 1) (x : Q8) : Quaternion.normSq (toHK r x) = rdK r x.nrdRaw := by
  rw [Quaternion.normSq_def']
  simp only [toHK, Q8.nrdRaw, rdK_add, rdK_cm hr]; ring

theorem toHK_twice (r : K) (w : Q8) : toHK r w.twice = (2 : K) • toHK r w := by
  ext
  · show rdK r (w.x0 + w.x0) = 2 * rdK r w.x0; rw [rdK_add]; ring
  · show rdK r (w.x1 + w.x1) = 2 * rdK r w.x1; rw [rdK_add]; ring
  · show rdK r (w.x2 + w.x2) = 2 * rdK r w.x2; rw [rdK_add]; ring
  · show rdK r (w.x3 + w.x3) = 2 * rdK r w.x3; rw [rdK_add]; ring

theorem toHK_add (r : K) (w w' : Q8) : toHK r (w.add w') = toHK r w + toHK r w' := by
  ext
  · show rdK r (w.x0 + w'.x0) = rdK r w.x0 + rdK r w'.x0; exact rdK_add _ _ _
  · show rdK r (w.x1 + w'.x1) = rdK r w.x1 + rdK r w'.x1; exact rdK_add _ _ _
  · show rdK r (w.x2 + w'.x2) = rdK r w.x2 + rdK r w'.x2; exact rdK_add _ _ _
  · show rdK r (w.x3 + w'.x3) = rdK r w.x3 + rdK r w'.x3; exact rdK_add _ _ _

theorem toHK_zq (r : K) : toHK r zq = 0 := by
  ext
  · show rdK r 0 = 0; simp [rdK]
  · show rdK r 0 = 0; simp [rdK]
  · show rdK r 0 = 0; simp [rdK]
  · show rdK r 0 = 0; simp [rdK]

/-- **The icosians modulo `ℓ`**, a ring map to the quaternions over `K`. -/
def rhoK : IR →+* Quaternion K where
  toFun x := (2 : K)⁻¹ • toHK P.r (rep x)
  map_one' := by
    show (2 : K)⁻¹ • toHK P.r (rep 1) = 1
    rw [rep_one]
    have h2 := two_ne_K (K := K) P.h2
    ext
    · show (2 : K)⁻¹ * rdK P.r one = 1; simp [rdK, one, h2]
    · show (2 : K)⁻¹ * rdK P.r zero = 0; simp [rdK, zero]
    · show (2 : K)⁻¹ * rdK P.r zero = 0; simp [rdK, zero]
    · show (2 : K)⁻¹ * rdK P.r zero = 0; simp [rdK, zero]
  map_mul' x y := by
    show (2 : K)⁻¹ • toHK P.r (rep (x * y)) = ((2 : K)⁻¹ • toHK P.r (rep x)) * ((2 : K)⁻¹ • toHK P.r (rep y))
    have h := congrArg (toHK P.r) (rep_mul x y)
    rw [toHK_mulRaw P.hr, toHK_twice] at h
    rw [smul_mul_smul_comm, ← h, smul_smul]
    congr 1
    field_simp [two_ne_K (K := K) P.h2]
  map_zero' := by show (2 : K)⁻¹ • toHK P.r (rep 0) = 0; rw [rep_zero, toHK_zq, smul_zero]
  map_add' x y := by
    show (2 : K)⁻¹ • toHK P.r (rep (x + y)) = (2 : K)⁻¹ • toHK P.r (rep x) + (2 : K)⁻¹ • toHK P.r (rep y)
    rw [rep_add, toHK_add, smul_add]

theorem rhoK_apply (x : IR) : rhoK P x = (2 : K)⁻¹ • toHK P.r (rep x) := rfl

theorem normSq_rhoK (x : IR) : Quaternion.normSq (rhoK P x) = rdK P.r (nrdZ x) := by
  rw [rhoK_apply, Quaternion.normSq_smul, normSq_toHK P.hr, nrdRaw_eq]
  have h2 := two_ne_K (K := K) P.h2
  simp only [rdK]; push_cast
  field_simp; ring

theorem rhoK_scl (z : Z2) : rhoK P (scl z) = ((rdK P.r z : K) : Quaternion K) := by
  rw [rhoK_apply, rep_scl]
  have h2 := two_ne_K (K := K) P.h2
  ext
  · show (2 : K)⁻¹ * rdK P.r (2 * z.1, 2 * z.2) = rdK P.r z
    simp only [rdK]; push_cast; field_simp
  · show (2 : K)⁻¹ * rdK P.r 0 = 0; simp [rdK]
  · show (2 : K)⁻¹ * rdK P.r 0 = 0; simp [rdK]
  · show (2 : K)⁻¹ * rdK P.r 0 = 0; simp [rdK]

/-- The scalar `ℓ`. -/
def qL (ℓ : ℕ) : Z2 := ((ℓ : ℤ), 0)

theorem rdK_qL : rdK P.r (qL ℓ) = 0 := (rdK_eq_zero_iff P _).2 ⟨dvd_refl _, dvd_zero _⟩

theorem cm_qL (w : Z2) : cm (qL ℓ) w = ((ℓ : ℤ) * w.1, (ℓ : ℤ) * w.2) := by
  simp only [cm, qL]; ext <;> simp

/-- **What dies modulo `ℓ` is `ℓ` times an icosian.** -/
theorem rhoK_eq_zero {x : IR} (h : rhoK P x = 0) : ∃ w : IR, x = scl (qL ℓ) * w := by
  have h2 := two_ne_K (K := K) P.h2
  have ht : toHK P.r (rep x) = 0 := by
    rw [rhoK_apply] at h; exact (smul_eq_zero.1 h).resolve_left (inv_ne_zero h2)
  have hz : ∀ z : Z2, rdK P.r z = 0 → ∃ w : Z2, z = cm (qL ℓ) w := fun z hz => by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (rdK_eq_zero_iff P z).1 hz
    exact ⟨(a, b), by rw [cm_qL]; ext <;> simp [ha, hb]⟩
  obtain ⟨w0, h0⟩ := hz _ (congrArg QuaternionAlgebra.re ht)
  obtain ⟨w1, h1⟩ := hz _ (congrArg QuaternionAlgebra.imI ht)
  obtain ⟨w2, h2'⟩ := hz _ (congrArg QuaternionAlgebra.imJ ht)
  obtain ⟨w3, h3⟩ := hz _ (congrArg QuaternionAlgebra.imK ht)
  set W : Q8 := ⟨w0, w1, w2, w3⟩
  have hxw : rep x = scale (qL ℓ) W := by
    have e : rep x = ⟨(rep x).x0, (rep x).x1, (rep x).x2, (rep x).x3⟩ := rfl
    rw [e]; simp only [scale, W]
    congr 1
  have hRx : (x : Quaternion ℝ) = gold (qL ℓ) • R φ W := by rw [← R_rep x, hxw, R_scale]
  have hgl : gold (qL ℓ) = (ℓ : ℝ) := by simp [gold, qL]
  obtain ⟨k, hk⟩ := ell_odd (ℓ := ℓ) P.h2
  have m1 : (ℓ : ℝ) • R φ W ∈ icosianRing := by rw [← hgl, ← hRx]; exact mem_ring x
  have m2 := twice_mem W
  rw [R_twice_vendored] at m2
  have hk' : (ℓ : ℝ) - (k : ℝ) * 2 = 1 := by
    have := congrArg (Int.cast : ℤ → ℝ) hk; push_cast at this; linarith
  have e : R φ W = (ℓ : ℝ) • R φ W - (k : ℤ) • ((2 : ℝ) • R φ W) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← sub_smul, hk', one_smul]
  have hW : R φ W ∈ icosianRing := by rw [e]; exact sub_mem m1 (AddSubgroup.zsmul_mem _ m2 _)
  refine ⟨⟨R φ W, hW⟩, Subtype.ext ?_⟩
  push_cast
  rw [hRx, coe_scl, Quaternion.coe_mul_eq_smul]

/-! ### Every quaternion over `K` is an icosian modulo `ℓ` -/

include P in
/-- Every element of `K` is `a + b r` for whole numbers `a`, `b`. -/
theorem rdK_surj (k : K) : ∃ z : Z2, rdK P.r z = k := by
  classical
  let f : ZMod ℓ →+* K := ZMod.castHom (dvd_refl ℓ) K
  let g : ZMod ℓ × ZMod ℓ → K := fun x => f x.1 + f x.2 * P.r
  have hg0 : ∀ x : ZMod ℓ × ZMod ℓ, g x = 0 → x = 0 := by
    intro x hx
    have e : rdK P.r ((x.1.val : ℤ), (x.2.val : ℤ)) = 0 := by
      have h1 : f x.1 = ((x.1.val : ℤ) : K) := by rw [← map_intCast f]; simp
      have h2 : f x.2 = ((x.2.val : ℤ) : K) := by rw [← map_intCast f]; simp
      simp only [rdK]; rw [← h1, ← h2]; exact hx
    obtain ⟨h1, h2⟩ := (rdK_eq_zero_iff P _).1 e
    have a0 : x.1 = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).2 h1; simpa using this
    have b0 : x.2 = 0 := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).2 h2; simpa using this
    exact Prod.ext a0 b0
  have hinj : Function.Injective g := by
    intro x y hxy
    have : g (x - y) = 0 := by
      simp only [g, Prod.fst_sub, Prod.snd_sub, map_sub]
      have := hxy; simp only [g] at this; linear_combination this
    exact sub_eq_zero.1 (hg0 _ this)
  have hcard : Fintype.card (ZMod ℓ × ZMod ℓ) = Fintype.card K := by
    rw [Fintype.card_prod, ZMod.card, P.hcard, pow_two]
  obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card g).2 ⟨hinj, hcard⟩).2 k
  refine ⟨((x.1.val : ℤ), (x.2.val : ℤ)), ?_⟩
  have h1 : f x.1 = ((x.1.val : ℤ) : K) := by rw [← map_intCast f]; simp
  have h2 : f x.2 = ((x.2.val : ℤ) : K) := by rw [← map_intCast f]; simp
  simp only [rdK]; rw [← h1, ← h2]; exact hx

theorem rhoK_surj (Q : Quaternion K) : ∃ x : IR, rhoK P x = Q := by
  obtain ⟨z0, h0⟩ := rdK_surj P Q.re
  obtain ⟨z1, h1⟩ := rdK_surj P Q.imI
  obtain ⟨z2, h2⟩ := rdK_surj P Q.imJ
  obtain ⟨z3, h3⟩ := rdK_surj P Q.imK
  let w : Q8 := ⟨z0, z1, z2, z3⟩
  refine ⟨⟨R φ w.twice, twice_mem w⟩, ?_⟩
  rw [rhoK_apply, rep_eq (x := ⟨R φ w.twice, twice_mem w⟩) rfl, toHK_twice, smul_smul,
    inv_mul_cancel₀ (two_ne_K (K := K) P.h2), one_smul]
  ext
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-! ### As `2 × 2` matrices -/

variable (σ τ : K) (hst : σ ^ 2 + τ ^ 2 = -1)

/-- **The icosians modulo `ℓ`, as `2 × 2` matrices over `K`.** -/
def PhiK : IR →+* Matrix (Fin 2) (Fin 2) K := (RH.DLadder.Four.phi0 σ τ hst).comp (rhoK P)

theorem PhiK_det (x : IR) : (PhiK P σ τ hst x).det = rdK P.r (nrdZ x) := by
  simp only [PhiK, RingHom.comp_apply]; rw [RH.DLadder.Four.phi0_det, normSq_rhoK]

theorem PhiK_surj (M : Matrix (Fin 2) (Fin 2) K) : ∃ x : IR, PhiK P σ τ hst x = M := by
  obtain ⟨Q, hQ⟩ := RH.DLadder.Four.phi0_surj (two_ne_K (K := K) P.h2) σ τ hst M
  obtain ⟨x, hx⟩ := rhoK_surj P Q
  exact ⟨x, by simp only [PhiK, RingHom.comp_apply, hx, hQ]⟩

theorem PhiK_scl : PhiK P σ τ hst (scl (qL ℓ)) = 0 := by
  simp only [PhiK, RingHom.comp_apply, rhoK_scl, rdK_qL P]; simp

theorem normN_qL : normN (qL ℓ) = (ℓ : ℤ) ^ 2 := by simp [normN, qL]

theorem gold_qL : gold (qL ℓ) = (ℓ : ℝ) := by simp [gold, qL]

theorem nrdZ_ne_of_dvd {g w : IR} (hg : nrdZ g = qL ℓ) (hw : g = scl (qL ℓ) * w) : False := by
  have h := congrArg normN (congrArg nrdZ hw)
  rw [hg, nrdZ_mul, nrdZ_scl, normN_cm, normN_cm, normN_qL] at h
  have hp1 : (1 : ℤ) < ℓ := by exact_mod_cast hℓ.out.one_lt
  have hp0 : ((ℓ : ℤ) ^ 2) ≠ 0 := by positivity
  have : ((ℓ : ℤ) ^ 2) * (normN (nrdZ w)) = 1 := by apply mul_left_cancel₀ hp0; linear_combination -h
  have := Int.eq_one_of_mul_eq_one_right (by positivity) this
  nlinarith

theorem PhiK_ne_zero {g : IR} (hg : nrdZ g = qL ℓ) : PhiK P σ τ hst g ≠ 0 := by
  intro h
  have h0 : rhoK P g = 0 := RH.DLadder.Four.phi0_eq_zero (two_ne_K (K := K) P.h2) σ τ hst _ h
  obtain ⟨w, hw⟩ := rhoK_eq_zero P h0
  exact nrdZ_ne_of_dvd hg hw

/-! ### The right gcd with `ℓ` -/

theorem NI_scl_qL : NI (scl (qL ℓ)) = ℓ ^ 4 := by
  have h := NI_int (scl (qL ℓ))
  rw [nrdZ_scl, normN_cm, normN_qL] at h
  have : ((NI (scl (qL ℓ)) : ℕ) : ℤ) = ((ℓ ^ 4 : ℕ) : ℤ) := by rw [h]; push_cast; ring
  exact_mod_cast this

/-- `ℓ` divides `z` when `z` vanishes modulo `ℓ`. -/
theorem div_qL {z : Z2} (hz : rdK P.r z = 0) : ∃ w : Z2, z = cm (qL ℓ) w := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := (rdK_eq_zero_iff P z).1 hz
  exact ⟨(a, b), by rw [cm_qL]; ext <;> simp [ha, hb]⟩

theorem cm_cancel {q a b : Z2} (hq : gold q ≠ 0) (h : cm q a = cm q b) : a = b := by
  apply gold_injective
  have := congrArg gold h
  rw [gold_cm, gold_cm] at this
  exact mul_left_cancel₀ hq this

/-- **The right gcd of `x` and `ℓ`**, when `ℓ` divides `nrd x`: a step of norm `ℓ`, or `ℓ` itself. -/
theorem gcd_cases_inert (x : IR) (hx : rdK P.r (nrdZ x) = 0) :
    (∃ y g : IR, nrdZ g = qL ℓ ∧ x = y * g) ∨ ∃ w : IR, x = w * scl (qL ℓ) := by
  obtain ⟨d, a, b, u, v, hd, hxu, hqv⟩ := bezout _ x (scl (qL ℓ)) rfl
  have hNq := NI_scl_qL (ℓ := ℓ)
  have hNd : NI d ∣ ℓ ^ 4 := ⟨NI v, by rw [← hNq, hqv, NI_mul, mul_comm]⟩
  obtain ⟨i, hi, hdi⟩ := (Nat.dvd_prime_pow hℓ.out).1 hNd
  have hp1 := hℓ.out.one_lt
  have hgq : gold (qL ℓ) ≠ 0 := by rw [gold_qL]; exact_mod_cast hℓ.out.ne_zero
  interval_cases i
  · -- `N d = 1`: impossible
    exfalso
    have hn1 : normN (nrdZ d) = 1 := normN_of_NI (by simpa using hdi)
    obtain ⟨he, -⟩ := inv_of_normN_one hn1
    set e := scl (conjZ (nrdZ d)) * hstar d
    have h1 : (1 : IR) = (e * a) * x + (e * b) * scl (qL ℓ) := by rw [← he, hd]; noncomm_ring
    obtain ⟨m, hm⟩ := div_qL P hx
    have hxx : x * hstar x = scl (qL ℓ) * scl m := by rw [self_mul_hstar, hm, scl_mul]
    have hsx : hstar x = scl (qL ℓ) * ((e * a) * scl m + (e * b) * hstar x) := by
      calc hstar x = ((e * a) * x + (e * b) * scl (qL ℓ)) * hstar x := by rw [← h1, one_mul]
        _ = (e * a) * (x * hstar x) + (e * b) * (scl (qL ℓ) * hstar x) := by noncomm_ring
        _ = _ := by rw [hxx, scl_central, scl_central, mul_add]
    set W := (e * a) * scl m + (e * b) * hstar x
    have hx2 : x = hstar W * scl (qL ℓ) := by
      rw [← hstar_hstar x, hsx, hstar_mul, hstar_scl]
    have h3 : (1 : IR) = ((e * a) * hstar W + e * b) * scl (qL ℓ) := by
      rw [h1]; nth_rewrite 1 [hx2]; noncomm_ring
    have h4 := congrArg NI h3
    rw [NI_one, NI_mul, hNq] at h4
    rcases Nat.eq_zero_or_pos (NI ((e * a) * hstar W + e * b)) with h5 | h5
    · rw [h5] at h4; omega
    · have : 1 < ℓ ^ 4 := Nat.one_lt_pow (by norm_num) hp1
      nlinarith
  · -- `N d = ℓ`: not a norm
    exfalso
    exact (not_norm_ell P (nrdZ d)).1 (normN_of_NI (by simpa using hdi))
  · -- `N d = ℓ²`: a step
    left
    have hdp : NI d = ℓ ^ 2 := hdi
    have hn : normN (nrdZ d) = (ℓ : ℤ) ^ 2 := by rw [normN_of_NI hdp]; push_cast; ring
    have hd0 : d ≠ 0 := by
      intro h; rw [h, (NI_eq_zero 0).2 rfl] at hdp; exact (pow_ne_zero 2 hℓ.out.ne_zero) hdp.symm
    have hvd : cm (nrdZ v) (nrdZ d) = cm (qL ℓ) (qL ℓ) := by rw [← nrdZ_mul, ← hqv, nrdZ_scl]
    have hv : NI v = ℓ ^ 2 := by
      have h := congrArg NI hqv
      rw [NI_mul, hNq, hdp] at h
      have h2 : ℓ ^ 2 * NI v = ℓ ^ 2 * ℓ ^ 2 := by rw [mul_comm, ← h]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h2
    have hnv : normN (nrdZ v) = (ℓ : ℤ) ^ 2 := by rw [normN_of_NI hv]; push_cast; ring
    -- `nrd d = ℓ ε` with `N ε = 1`
    have hε : ∃ ε : Z2, nrdZ d = cm (qL ℓ) ε ∧ normN ε = 1 := by
      have hz := congrArg (rdK P.r) hvd
      rw [rdK_cm P.hr, rdK_cm P.hr, rdK_qL P, mul_zero] at hz
      have hl2 : ((ℓ : ℤ) ^ 2) ≠ 0 := by positivity
      rcases mul_eq_zero.1 hz with hz | hz
      · obtain ⟨ε', hε'⟩ := div_qL P hz
        have hN' : normN ε' = 1 := by
          have h := congrArg normN hε'
          rw [normN_cm, hnv, normN_qL] at h
          exact mul_left_cancel₀ hl2 (by linarith)
        refine ⟨conjZ ε', ?_, by rw [show normN (conjZ ε') = normN ε' by simp only [normN, conjZ]; ring, hN']⟩
        rw [hε', cm_assoc] at hvd
        have h1 := cm_cancel hgq hvd
        have h2 : cm (conjZ ε') (cm ε' (nrdZ d)) = cm (conjZ ε') (qL ℓ) := by rw [h1]
        rw [← cm_assoc, cm_comm (conjZ ε') ε', cm_conjZ, hN'] at h2
        have h3 : cm (1, 0) (nrdZ d) = nrdZ d := by simp only [cm]; ext <;> simp
        rw [h3] at h2; rw [h2, cm_comm]
      · obtain ⟨ε, hε⟩ := div_qL P hz
        refine ⟨ε, hε, ?_⟩
        have h := congrArg normN hε
        rw [normN_cm, hn, normN_qL] at h
        exact mul_left_cancel₀ hl2 (by linarith)
    obtain ⟨ε, hε, hε1⟩ := hε
    have hgd : 0 < gold (nrdZ d) := by
      rw [gold_nrdZ]; exact normSq_pos' (fun h => hd0 (Subtype.ext h))
    have hεpos : 0 < gold ε := by
      have h1 : gold (nrdZ d) = gold (qL ℓ) * gold ε := by rw [hε, gold_cm]
      rw [gold_qL] at h1
      have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.out.pos
      by_contra hc; push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos hl.le hc
      linarith
    obtain ⟨k, hk⟩ := tot_pos_unit hε1 hεpos
    refine ⟨u * uscl k, uscl (-k) * d, ?_, ?_⟩
    · apply gold_injective
      rw [gold_nrdZ]
      push_cast
      rw [map_mul, coe_uscl, Quaternion.normSq_coe, ← gold_nrdZ, hε, gold_cm, hk, sq_zpow_phi]
      have : (φ ^ 2) ^ (-k) * (φ ^ 2) ^ k = 1 := by
        rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (pow_ne_zero 2 goldenRatio_ne_zero))]
      calc (φ ^ 2) ^ (-k) * (gold (qL ℓ) * (φ ^ 2) ^ k) = gold (qL ℓ) * ((φ ^ 2) ^ (-k) * (φ ^ 2) ^ k) := by ring
        _ = gold (qL ℓ) := by rw [this, mul_one]
    · rw [mul_assoc, ← mul_assoc (uscl k), uscl_mul_neg, one_mul]; exact hxu
  · -- `N d = ℓ³`: not a norm
    exfalso
    exact (not_norm_ell P (nrdZ d)).2 (by rw [normN_of_NI hdi]; push_cast; ring)
  · -- `N d = ℓ⁴`: `ℓ` itself
    right
    have hv : NI v = 1 := by
      have h := congrArg NI hqv
      rw [NI_mul, hNq, show NI d = ℓ ^ 4 from hdi] at h
      have h2 : ℓ ^ 4 * NI v = ℓ ^ 4 * 1 := by rw [mul_comm, ← h]; ring
      exact Nat.eq_of_mul_eq_mul_left (by positivity) h2
    obtain ⟨hev, -⟩ := inv_of_normN_one (normN_of_NI hv)
    set e := scl (conjZ (nrdZ v)) * hstar v
    have hde : d = e * scl (qL ℓ) := by rw [hqv, ← mul_assoc, hev, one_mul]
    exact ⟨u * e, by rw [hxu, hde, ← mul_assoc]⟩

omit [Fintype K] [DecidableEq K] in
theorem exists_sq_add_sq_K (l : ℕ) [hl : Fact l.Prime] (L : Type*) [Field L] [CharP L l] :
    ∃ σ τ : L, σ ^ 2 + τ ^ 2 = -1 := by
  haveI : NeZero l := ⟨hl.out.ne_zero⟩
  obtain ⟨a, b, hab⟩ := CharP.sq_add_sq L l (-1)
  exact ⟨a, b, by push_cast at hab; exact hab⟩

include P in
/-- **There is an icosian of reduced norm `ℓ`.** -/
theorem exists_norm_qL : ∃ g : IR, nrdZ g = qL ℓ := by
  obtain ⟨σ, τ, hst⟩ := exists_sq_add_sq_K ℓ K
  obtain ⟨x, hx⟩ := PhiK_surj P σ τ hst !![1, 0; 0, 0]
  have hdet : rdK P.r (nrdZ x) = 0 := by rw [← PhiK_det P σ τ hst, hx]; simp [Matrix.det_fin_two_of]
  rcases gcd_cases_inert P x hdet with ⟨y, g, hg, -⟩ | ⟨w, hw⟩
  · exact ⟨g, hg⟩
  · exfalso
    have h : PhiK P σ τ hst x = 0 := by rw [hw, map_mul, PhiK_scl, mul_zero]
    rw [hx] at h
    have := congrFun (congrFun h 0) 0
    simp at this

/-- **If `ℓ` divides `nrd x`, then `x` has a right factor of norm `ℓ`.** -/
theorem cover_inert (x : IR) (hx : rdK P.r (nrdZ x) = 0) : ∃ y g : IR, nrdZ g = qL ℓ ∧ x = y * g := by
  rcases gcd_cases_inert P x hx with h | ⟨w, hw⟩
  · exact h
  · obtain ⟨g₀, hg₀⟩ := exists_norm_qL P
    exact ⟨w * hstar g₀, g₀, hg₀, by rw [hw, mul_assoc, hstar_mul_self, hg₀]⟩

include P in
/-- **Two steps of norm `ℓ` are unit multiples of each other, or generate the unit left ideal.** -/
theorem assoc_or_coprime_inert {g g' : IR} (hg : nrdZ g = qL ℓ) (hg' : nrdZ g' = qL ℓ) :
    (∃ c : IR, nrdZ c = (1, 0) ∧ g' = c * g) ∨ ∃ a b : IR, 1 = a * g + b * g' := by
  obtain ⟨d, a, b, u, v, hd, hgu, hgv⟩ := bezout _ g g' rfl
  have hNI : ∀ {h : IR}, nrdZ h = qL ℓ → NI h = ℓ ^ 2 := fun {h} hh => by
    have := NI_int h; rw [hh, normN_qL] at this; exact_mod_cast this
  have hNg := hNI hg
  have hNg' := hNI hg'
  have h1 : NI d ∣ ℓ ^ 2 := ⟨NI u, by rw [← hNg, hgu, NI_mul, mul_comm]⟩
  obtain ⟨i, hi, hdi⟩ := (Nat.dvd_prime_pow hℓ.out).1 h1
  have hl2 : 0 < ℓ ^ 2 := pow_pos hℓ.out.pos 2
  interval_cases i
  · right
    obtain ⟨he, -⟩ := inv_of_normN_one (normN_of_NI (by simpa using hdi))
    exact ⟨(scl (conjZ (nrdZ d)) * hstar d) * a, (scl (conjZ (nrdZ d)) * hstar d) * b, by rw [← he, hd]; noncomm_ring⟩
  · exfalso
    exact (not_norm_ell P (nrdZ d)).1 (normN_of_NI (by simpa using hdi))
  · left
    have h : NI d = ℓ ^ 2 := hdi
    have hu : NI u = 1 := by
      have := congrArg NI hgu
      rw [NI_mul, hNg, h] at this
      exact Nat.eq_of_mul_eq_mul_right hl2 (by linarith : NI u * ℓ ^ 2 = 1 * ℓ ^ 2)
    have hu1 := normN_of_NI hu
    obtain ⟨heu, -⟩ := inv_of_normN_one hu1
    set eu := scl (conjZ (nrdZ u)) * hstar u
    have hd0 : 0 < gold (nrdZ d) := by
      have hd0 : d ≠ 0 := by
        intro h0; rw [h0, (NI_eq_zero 0).2 rfl] at h; exact (pow_ne_zero 2 hℓ.out.ne_zero) h.symm
      rw [gold_nrdZ]; exact normSq_pos' (fun h0 => hd0 (Subtype.ext h0))
    have huv : gold (nrdZ u) = gold (nrdZ v) := by
      have e1 : gold (nrdZ g) = gold (nrdZ u) * gold (nrdZ d) := by rw [hgu, nrdZ_mul, gold_cm]
      have e2 : gold (nrdZ g') = gold (nrdZ v) * gold (nrdZ d) := by rw [hgv, nrdZ_mul, gold_cm]
      rw [hg] at e1; rw [hg'] at e2
      exact mul_right_cancel₀ hd0.ne' (e1.symm.trans e2)
    refine ⟨v * eu, ?_, ?_⟩
    · apply gold_injective
      rw [nrdZ_mul, nrdZ_mul, nrdZ_scl, nrdZ_hstar, gold_cm, gold_cm, gold_cm, gold_conjZ, gold_one, ← huv]
      have h2 : gold (nrdZ u) * gold' (nrdZ u) = 1 := by rw [gold_mul_gold', hu1]; norm_num
      calc gold (nrdZ u) * (gold' (nrdZ u) * gold' (nrdZ u) * gold (nrdZ u))
          = (gold (nrdZ u) * gold' (nrdZ u)) ^ 2 := by ring
        _ = 1 := by rw [h2]; norm_num
    · calc g' = v * d := hgv
        _ = v * (eu * u) * d := by rw [heu, mul_one]
        _ = v * eu * g := by rw [hgu]; noncomm_ring

/-! ### The count -/

omit [CharP K ℓ] in
/-- **A nonzero singular `2 × 2` matrix over `K` kills `|K|` vectors.** -/
theorem card_ker_K (M : Matrix (Fin 2) (Fin 2) K) (hM : M ≠ 0) (hdet : M.det = 0) :
    (Finset.univ.filter (fun v : Fin 2 → K => M.mulVec v = 0)).card = Fintype.card K := by
  classical
  let Ker : Submodule K (Fin 2 → K) := LinearMap.ker M.mulVecLin
  have hmem : ∀ v, v ∈ Ker ↔ M.mulVec v = 0 := fun v => by simp [Ker, LinearMap.mem_ker]
  have hfin : (Finset.univ.filter (fun v : Fin 2 → K => M.mulVec v = 0)).card = Nat.card Ker := by
    have e : Ker ≃ {v : Fin 2 → K // M.mulVec v = 0} := Equiv.subtypeEquivRight hmem
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hN : Nat.card Ker = Nat.card K ^ Module.finrank K Ker := Module.natCard_eq_pow_finrank
  have hle : Module.finrank K Ker ≤ 2 := by
    have := Submodule.finrank_le Ker
    rwa [Module.finrank_fin_fun] at this
  have hne0 : Module.finrank K Ker ≠ 0 := by
    intro h0
    rw [Submodule.finrank_eq_zero] at h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have : v ∈ Ker := (hmem v).2 hv
    rw [h0] at this
    exact hv0 ((Submodule.mem_bot K).1 this)
  have hne2 : Module.finrank K Ker ≠ 2 := by
    intro h2
    have htop : Ker = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h2, Module.finrank_fin_fun])
    apply hM
    ext a b
    have := (hmem (Pi.single b 1)).1 (by rw [htop]; trivial)
    have := congrFun this a
    simpa [Matrix.mulVec_single_one] using this
  have h1 : Module.finrank K Ker = 1 := by omega
  rw [hfin, hN, h1, pow_one, Nat.card_eq_fintype_card]

theorem card_ker_PhiK {g : IR} (hg : nrdZ g = qL ℓ) :
    (Finset.univ.filter (fun v : Fin 2 → K => (PhiK P σ τ hst g).mulVec v = 0)).card = ℓ ^ 2 := by
  rw [card_ker_K _ (PhiK_ne_zero P σ τ hst hg) (by rw [PhiK_det, hg, rdK_qL P]), P.hcard]

theorem nrdZ_ne_zero_qL {g : IR} (hg : nrdZ g = qL ℓ) : g ≠ 0 := by
  intro h
  have := gold_qL (ℓ := ℓ)
  rw [← hg, gold_nrdZ, h] at this
  have hl : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.out.ne_zero
  simp at this
  exact hl this.symm

/-- **Each nonzero vector of `K²` is killed by exactly one unit orbit of steps: 120 of them.** -/
theorem card_A_inert (v : Fin 2 → K) (hv : v ≠ 0) :
    ((Tn (qL ℓ)).filter (fun g : IR => (PhiK P σ τ hst g).mulVec v = 0)).card = 120 := by
  classical
  have hex : ∃ g₀ ∈ Tn (qL ℓ), (PhiK P σ τ hst g₀).mulVec v = 0 := by
    obtain ⟨x, hx⟩ := PhiK_surj P σ τ hst !![v 1, -v 0; 0, 0]
    have hdetx : rdK P.r (nrdZ x) = 0 := by
      rw [← PhiK_det P σ τ hst, hx]; simp [Matrix.det_fin_two_of]
    obtain ⟨y, g, hg, hxy⟩ := cover_inert P x hdetx
    refine ⟨g, mem_Tn.2 hg, ?_⟩
    have hNne : (!![v 1, -v 0; 0, 0] : Matrix (Fin 2) (Fin 2) K) ≠ 0 := by
      intro h
      apply hv
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      simp at h00 h01
      ext i; fin_cases i <;> simp [h00, h01]
    have hNdet : (!![v 1, -v 0; 0, 0] : Matrix (Fin 2) (Fin 2) K).det = 0 := by simp [Matrix.det_fin_two_of]
    have hKx := card_ker_K _ hNne hNdet
    have hKg := card_ker_PhiK P σ τ hst hg
    have hsub : Finset.univ.filter (fun w : Fin 2 → K => (PhiK P σ τ hst g).mulVec w = 0) ⊆
        Finset.univ.filter (fun w : Fin 2 → K => (!![v 1, -v 0; 0, 0] : Matrix (Fin 2) (Fin 2) K).mulVec w = 0) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      rw [← hx, hxy, map_mul, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hKx, hKg, P.hcard])
    have hvmem : v ∈ Finset.univ.filter
        (fun w : Fin 2 → K => (!![v 1, -v 0; 0, 0] : Matrix (Fin 2) (Fin 2) K).mulVec w = 0) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
    rw [← heq] at hvmem
    simpa using hvmem
  obtain ⟨g₀, hg₀, hv₀⟩ := hex
  have hg₀n := mem_Tn.1 hg₀
  have hg0 := nrdZ_ne_zero_qL hg₀n
  have e : (Tn (qL ℓ)).filter (fun g : IR => (PhiK P σ τ hst g).mulVec v = 0) = (Tn (1, 0)).image (fun c => c * g₀) := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hg, hgv⟩
      rcases assoc_or_coprime_inert P hg₀n (mem_Tn.1 hg) with ⟨c, hc, hgc⟩ | ⟨a, b, h1⟩
      · exact ⟨c, mem_Tn.2 hc, hgc.symm⟩
      · exfalso
        apply hv
        have := congrArg (fun z : IR => (PhiK P σ τ hst z).mulVec v) h1
        simp only [map_one, Matrix.one_mulVec, map_add, map_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
          hv₀, hgv, Matrix.mulVec_zero, add_zero] at this
        exact this
    · rintro ⟨c, hc, rfl⟩
      refine ⟨mem_Tn.2 (by rw [nrdZ_mul, mem_Tn.1 hc, hg₀n]; exact Prod.ext (by simp [cm]) (by simp [cm])), ?_⟩
      rw [map_mul, ← Matrix.mulVec_mulVec, hv₀, Matrix.mulVec_zero]
  rw [e, Finset.card_image_of_injective _ (fun c c' h => mul_right_cancel_IR hg0 h), card_Tn_one]

include P in
/-- **`120 (ℓ² + 1)` icosians of reduced norm `ℓ`**, at an inert prime. -/
theorem card_T_inert : (Tn (qL ℓ)).card = 120 * (ℓ ^ 2 + 1) := by
  classical
  obtain ⟨σ, τ, hst⟩ := exists_sq_add_sq_K ℓ K
  let Vnz : Finset (Fin 2 → K) := Finset.univ.filter (fun v => v ≠ 0)
  have hVnz : Vnz.card = ℓ ^ 4 - 1 := by
    have h1 : (Finset.univ : Finset (Fin 2 → K)).card = ℓ ^ 4 := by
      rw [Finset.card_univ, Fintype.card_fun, P.hcard, Fintype.card_fin]; ring
    have h2' : Vnz = (Finset.univ : Finset (Fin 2 → K)).erase 0 := by ext v; simp [Vnz]
    rw [h2', Finset.card_erase_of_mem (Finset.mem_univ _), h1]
  have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := Tn (qL ℓ)) (t := Vnz) (fun (g : IR) (v : Fin 2 → K) => (PhiK P σ τ hst g).mulVec v = 0)
  have hL : ∀ g ∈ Tn (qL ℓ), (Finset.bipartiteAbove (fun (g : IR) (v : Fin 2 → K) =>
      (PhiK P σ τ hst g).mulVec v = 0) Vnz g).card = ℓ ^ 2 - 1 := by
    intro g hg
    have hK := card_ker_PhiK P σ τ hst (mem_Tn.1 hg)
    have e : Finset.bipartiteAbove (fun (g : IR) (v : Fin 2 → K) => (PhiK P σ τ hst g).mulVec v = 0) Vnz g =
        (Finset.univ.filter (fun v : Fin 2 → K => (PhiK P σ τ hst g).mulVec v = 0)).erase 0 := by
      ext v; simp [Finset.bipartiteAbove, Vnz, and_comm]
    rw [e, Finset.card_erase_of_mem (by simp), hK]
  have hR : ∀ v ∈ Vnz, (Finset.bipartiteBelow (fun (g : IR) (v : Fin 2 → K) =>
      (PhiK P σ τ hst g).mulVec v = 0) (Tn (qL ℓ)) v).card = 120 := by
    intro v hv
    have hv0 : v ≠ 0 := by simpa [Vnz] using hv
    exact card_A_inert P σ τ hst v hv0
  rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_const, Finset.sum_const, smul_eq_mul,
    smul_eq_mul, hVnz] at key
  have hp1 : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ hℓ.out.pos
  have hle : 1 ≤ ℓ ^ 4 := Nat.one_le_pow _ _ hℓ.out.pos
  have hne : ((ℓ : ℤ) ^ 2 - 1) ≠ 0 := by
    have : (2 : ℤ) ≤ ℓ := by exact_mod_cast hℓ.out.two_le
    nlinarith
  have key' : ((Tn (qL ℓ)).card : ℤ) * ((ℓ : ℤ) ^ 2 - 1) = 120 * ((ℓ : ℤ) ^ 4 - 1) := by
    have := congrArg (Nat.cast : ℕ → ℤ) key
    push_cast [Nat.cast_sub hp1, Nat.cast_sub hle] at this
    linarith
  have : ((Tn (qL ℓ)).card : ℤ) = 120 * ((ℓ : ℤ) ^ 2 + 1) := by
    apply mul_right_cancel₀ hne
    linear_combination key'
  exact_mod_cast this

/-! ### Every inert prime -/

section Every

open Polynomial

theorem not_sq_two : ¬ IsSquare ((2 : ℕ) : ZMod 5) := by decide

theorem not_sq_three : ¬ IsSquare ((3 : ℕ) : ZMod 5) := by decide

/-- **No root modulo an inert prime**: for `ℓ ≡ ±2 (mod 5)`, `ℓ ≠ 2`, `x² = x + 1` has no root modulo `ℓ` (quadratic reciprocity:
`5` is not a square modulo `ℓ` because `ℓ` is not one modulo `5`). -/
theorem no_root_mod (l : ℕ) [Fact l.Prime] (h2 : l ≠ 2) (h5 : l % 5 = 2 ∨ l % 5 = 3) : ∀ s : ZMod l, s ^ 2 ≠ s + 1 := by
  intro s hs
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hrec := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := l) (by norm_num) h2
  have hsq5 : IsSquare ((5 : ℕ) : ZMod l) := ⟨2 * s - 1, by push_cast; linear_combination (-4 : ZMod l) * hs⟩
  have h := hrec.2 hsq5
  rw [← ZMod.natCast_mod l 5] at h
  rcases h5 with h' | h' <;> rw [h'] at h
  · exact not_sq_two h
  · exact not_sq_three h

/-- **Every inert prime has its residue field**: `𝔽_ℓ[x]/(x² − x − 1)`, a field of `ℓ²` elements with the root of `x² = x + 1`. -/
theorem exists_IPrime (l : ℕ) [hl : Fact l.Prime] (h2 : l ≠ 2) (h5 : l % 5 = 2 ∨ l % 5 = 3) :
    ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : DecidableEq L) (_ : CharP L l), Nonempty (IPrime l L) := by
  classical
  haveI : NeZero l := ⟨hl.out.ne_zero⟩
  set f : Polynomial (ZMod l) := Polynomial.C 1 * X ^ 2 + Polynomial.C (-1) * X + Polynomial.C (-1) with hfdef
  have hdeg : f.natDegree = 2 := Polynomial.natDegree_quadratic one_ne_zero
  have hf0 : f ≠ 0 := by intro h; rw [h, natDegree_zero] at hdeg; omega
  have hirr : Irreducible f := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide)
    intro x hx
    apply no_root_mod l h2 h5 x
    simp only [hfdef, IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx
    linear_combination hx
  haveI : Fact (Irreducible f) := ⟨hirr⟩
  letI : Field (AdjoinRoot f) := AdjoinRoot.instField
  haveI : Module.Finite (ZMod l) (AdjoinRoot f) := (AdjoinRoot.powerBasis hf0).finite
  haveI : Finite (AdjoinRoot f) := Module.finite_of_finite (ZMod l)
  letI : Fintype (AdjoinRoot f) := Fintype.ofFinite _
  haveI : CharP (AdjoinRoot f) l := charP_of_injective_algebraMap (algebraMap (ZMod l) (AdjoinRoot f)).injective l
  have hcard : Fintype.card (AdjoinRoot f) = l ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := ZMod l), ZMod.card, PowerBasis.finrank (AdjoinRoot.powerBasis hf0),
      AdjoinRoot.powerBasis_dim, hdeg]
  have hr : (AdjoinRoot.root f) ^ 2 = AdjoinRoot.root f + 1 := by
    have h := AdjoinRoot.eval₂_root f
    simp only [hfdef, eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, map_one, map_neg, eval₂_one, eval₂_neg] at h
    linear_combination h
  exact ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨⟨AdjoinRoot.root f, hr, no_root_mod l h2 h5, hcard, h2, h5⟩⟩⟩

/-- **`120 (ℓ² + 1)` icosians of reduced norm `ℓ`, at every inert prime `ℓ ≡ ±2 (mod 5)`, `ℓ ≠ 2`.** -/
theorem count_inert (l : ℕ) [Fact l.Prime] (h2 : l ≠ 2) (h5 : l % 5 = 2 ∨ l % 5 = 3) :
    (Tn (qL l)).card = 120 * (l ^ 2 + 1) := by
  obtain ⟨L, _, _, _, _, ⟨P⟩⟩ := exists_IPrime l h2 h5
  exact card_T_inert P

/-- **The same for the icosians of squared length `ℓ` as real quaternions.** -/
theorem inert_count (l : ℕ) [Fact l.Prime] (h2 : l ≠ 2) (h5 : l % 5 = 2 ∨ l % 5 = 3) :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = l}.ncard = 120 * (l ^ 2 + 1) := by
  rw [← count_inert l h2 h5, ← Set.ncard_coe_finset]
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext t
  simp only [Set.mem_image, Finset.mem_coe, mem_Tn, Set.mem_setOf_eq]
  constructor
  · rintro ⟨ht, hn⟩
    refine ⟨⟨t, ht⟩, ?_, rfl⟩
    apply gold_injective
    rw [gold_nrdZ]
    simp [gold, qL, hn]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨mem_ring x, ?_⟩
    rw [← gold_nrdZ, hx]
    simp [gold, qL]

end Every

end RH.IcosianPrimes
