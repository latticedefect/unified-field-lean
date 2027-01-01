import Vendor.Whole.Jan01.EichlerTrace.PartD4b
import Vendor.Whole.Jan01.EichlerTrace.PartE

/-!
# Part D4c: the class group of `ℤ[ω]` counts the primitive reduced forms

`Φ : (a, b) ↦ [(a, (b − t)/2 + ω)]` from the primitive reduced forms of discriminant `t² − 4n = −e` to `ClassGroup ℤ[ω]`
is a bijection: injective by `act_eq_of_lat` and the tree's `RH.HurwitzP2.eq_of_reduced`; surjective by `exists_hnf`,
the tree's `RH.HurwitzP2.exists_reduced`, `lat_equiv` and `dvd_one_of_isInv`.
-/

set_option autoImplicit false

open scoped MatrixGroups nonZeroDivisors

namespace RH.EichlerTrace.D4

open QuadraticAlgebra RH.HurwitzP2 RH.DeuringCount FractionalIdeal

variable {t n : ℤ}

/-! ## Invertible ideals and their classes -/

section Inv

variable {R : Type*} [CommRing R]

theorem isInv_span_mul [IsDomain R] {x : R} (hx : x ≠ 0) {I : Ideal R} (h : IsInv I) :
    IsInv (Ideal.span {x} * I) := by
  obtain ⟨J, y, hy, hIJ⟩ := h
  exact ⟨J, x * y, mul_ne_zero hx hy, by rw [mul_assoc, hIJ, Ideal.span_singleton_mul_span_singleton]⟩

theorem isInv_of_span_mul {x : R} {I : Ideal R} (h : IsInv (Ideal.span {x} * I)) : IsInv I := by
  obtain ⟨J, y, hy, hIJ⟩ := h
  exact ⟨Ideal.span {x} * J, y, hy, by rw [← hIJ]; ring⟩

theorem ne_bot_of_isInv [IsDomain R] {I : Ideal R} (h : IsInv I) : I ≠ ⊥ := by
  rintro rfl
  obtain ⟨J, y, hy, hIJ⟩ := h
  rw [Ideal.bot_mul, eq_comm, Ideal.span_singleton_eq_bot] at hIJ
  exact hy hIJ

variable [IsDomain R]

theorem isUnit_coe_of_isInv {I : Ideal R} (h : IsInv I) :
    IsUnit (I : FractionalIdeal R⁰ (FractionRing R)) := by
  obtain ⟨J, x, hx, hIJ⟩ := h
  have hx' : algebraMap R (FractionRing R) x ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 hx
  have hu : IsUnit ((I : FractionalIdeal R⁰ (FractionRing R)) * (J : FractionalIdeal R⁰ (FractionRing R))) := by
    rw [← coeIdeal_mul, hIJ, coeIdeal_span_singleton]
    exact ⟨toPrincipalIdeal R (FractionRing R) (Units.mk0 _ hx'), by simp⟩
  exact isUnit_of_mul_isUnit_left hu

theorem isInv_of_isUnit {I : Ideal R} (h : IsUnit (I : FractionalIdeal R⁰ (FractionRing R))) : IsInv I := by
  obtain ⟨u, hu⟩ := h
  refine ⟨((u⁻¹ : (FractionalIdeal R⁰ (FractionRing R))ˣ) : FractionalIdeal R⁰ (FractionRing R)).num,
    ((u⁻¹ : (FractionalIdeal R⁰ (FractionRing R))ˣ) : FractionalIdeal R⁰ (FractionRing R)).den,
    nonZeroDivisors.coe_ne_zero _, ?_⟩
  apply coeIdeal_injective (K := FractionRing R)
  beta_reduce
  rw [coeIdeal_mul, coeIdeal_span_singleton, ← den_mul_self_eq_num' R⁰ (FractionRing R), ← hu,
    mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

/-- The class of an invertible ideal. -/
noncomputable def cls (I : Ideal R) (h : IsInv I) : ClassGroup R :=
  ClassGroup.mk (FractionRing R) (isUnit_coe_of_isInv h).unit

theorem cls_eq_iff {I J : Ideal R} (hI : IsInv I) (hJ : IsInv J) :
    cls I hI = cls J hJ ↔ ∃ x y : R, x ≠ 0 ∧ y ≠ 0 ∧ Ideal.span {x} * I = Ideal.span {y} * J :=
  ClassGroup.mk_eq_mk_of_coe_ideal (isUnit_coe_of_isInv hI).unit_spec (isUnit_coe_of_isInv hJ).unit_spec

theorem exists_cls (c : ClassGroup R) : ∃ (J : Ideal R) (hJ : IsInv J), cls J hJ = c := by
  refine ClassGroup.induction (FractionRing R) (fun u => ?_) c
  set I : FractionalIdeal R⁰ (FractionRing R) := (u : FractionalIdeal R⁰ (FractionRing R)) with hIu
  have hnum : spanSingleton R⁰ (algebraMap R (FractionRing R) I.den) * I = I.num := den_mul_self_eq_num' R⁰ _ I
  have hd : algebraMap R (FractionRing R) I.den ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 (nonZeroDivisors.coe_ne_zero _)
  have hU : IsUnit ((I.num : Ideal R) : FractionalIdeal R⁰ (FractionRing R)) := by
    rw [← hnum]
    exact IsUnit.mul ⟨toPrincipalIdeal R (FractionRing R) (Units.mk0 _ hd), by simp⟩ u.isUnit
  refine ⟨I.num, isInv_of_isUnit hU, ?_⟩
  rw [cls, eq_comm, ClassGroup.mk_eq_mk]
  refine ⟨Units.mk0 _ hd, ?_⟩
  apply Units.ext
  rw [Units.val_mul, coe_toPrincipalIdeal, IsUnit.unit_spec, Units.val_mk0, mul_comm]
  exact hnum

end Inv

/-! ## The forms of the index set -/

theorem two_dvd_sub {b t n a e : ℤ} (he : e = 4 * n - t ^ 2) (h : 4 * a ∣ b ^ 2 + e) : 2 ∣ b - t := by
  obtain ⟨q, hq⟩ := h
  have h2 : (2 : ℤ) ∣ (b - t) ^ 2 := ⟨2 * a * q - 2 * n + t ^ 2 - b * t, by rw [he] at hq; linear_combination hq⟩
  exact Int.prime_two.dvd_of_dvd_pow h2

/-- `k = (b − t)/2`. -/
def kOf (t b : ℤ) : ℤ := (b - t) / 2

theorem kOf_spec {b t n a e : ℤ} (he : e = 4 * n - t ^ 2) (h : 4 * a ∣ b ^ 2 + e) : b = 2 * kOf t b + t := by
  have := Int.mul_ediv_cancel' (two_dvd_sub he h)
  rw [kOf]; linarith

theorem c_spec {a b c k t n e : ℤ} (he : e = 4 * n - t ^ 2) (hb : b = 2 * k + t) (h : 4 * a * c = b ^ 2 + e) :
    a * c = k * k + t * k + n := by
  subst hb he
  apply mul_left_cancel₀ (four_ne_zero' ℤ)
  linear_combination h

/-! ## The bijection -/

/-- The primitive reduced forms of discriminant `−e`, as pairs `(a, b)` (the index set of `primClassNumber`). -/
noncomputable def primSet (e : ℕ) : Finset (Σ _ : ℕ, ℤ) := (redSet e).filter fun y => contentAt e y.1 y.2 = 1

theorem card_primSet (e : ℕ) : (primSet e).card = primClassNumber e := by
  rw [primSet, Finset.card_filter, ← sum_forms e (fun a b => if contentAt e a b = 1 then 1 else 0)]
  unfold primClassNumber
  simp only [ite_and]

theorem prim_data {e : ℕ} (he : (e : ℤ) = 4 * n - t ^ 2) {y : Σ _ : ℕ, ℤ} (hy : y ∈ primSet e) :
    ∃ k c : ℤ, 0 < (y.1 : ℤ) ∧ y.2 = 2 * k + t ∧ (y.1 : ℤ) * c = k * k + t * k + n ∧
      Int.gcd y.1 (Int.gcd (2 * k + t) c) = 1 ∧ IsReducedForm e (y.1, 2 * k + t, c) ∧ kOf t y.2 = k := by
  obtain ⟨a, b⟩ := y
  rw [primSet, Finset.mem_filter, mem_redSet] at hy
  obtain ⟨⟨⟨ha1, -⟩, ⟨hb1, hb2⟩, hr⟩, hcont⟩ := hy
  simp only at ha1 hb1 hb2 hr hcont ⊢
  have hb := kOf_spec he hr.1
  have hrc := red_c hr
  refine ⟨kOf t b, cAt e a b, by exact_mod_cast ha1, hb, c_spec he hb hrc, ?_, ?_, rfl⟩
  · rw [← hb, ← contentAt_eq']; exact hcont
  · rw [← hb]
    refine ⟨by simp only; exact_mod_cast ha1, hb1, hb2, hr.2.1, hr.2.2, by simp only; linarith⟩

section Count

variable [hF : Fact (0 < 4 * n - t ^ 2)]

theorem isInv_prim {e : ℕ} (he : (e : ℤ) = 4 * n - t ^ 2) {y : Σ _ : ℕ, ℤ} (hy : y ∈ primSet e) :
    IsInv (lat t n y.1 (kOf t y.2)) := by
  obtain ⟨k, c, ha, -, hc, hg, -, hk⟩ := prim_data he hy
  rw [hk]
  exact isInv_lat ha.ne' hc hg

/-- `Φ (a, b) = [(a, (b − t)/2 + ω)]`. -/
noncomputable def Φ (e : ℕ) (he : (e : ℤ) = 4 * n - t ^ 2) (y : primSet e) : ClassGroup (Ord t n) :=
  cls (lat t n y.1.1 (kOf t y.1.2)) (isInv_prim he y.2)

theorem Φ_injective (e : ℕ) (he : (e : ℤ) = 4 * n - t ^ 2) : Function.Injective (Φ (t := t) (n := n) e he) := by
  rintro ⟨y, hy⟩ ⟨y', hy'⟩ h
  obtain ⟨k, c, ha, hb, hc, -, hred, hk⟩ := prim_data he hy
  obtain ⟨k', c', ha', hb', hc', -, hred', hk'⟩ := prim_data he hy'
  unfold Φ at h
  rw [cls_eq_iff] at h
  obtain ⟨x, z, hx, hz, hxz⟩ := h
  simp only [hk, hk'] at hxz
  obtain ⟨γ, hγ⟩ := act_eq_of_lat ha ha' hc hc' hx hz hxz
  have h2 := eq_of_reduced hred' (by rw [hγ]; exact hred)
  rw [hγ] at h2
  obtain ⟨a, b⟩ := y
  obtain ⟨a', b'⟩ := y'
  simp only [Prod.mk.injEq] at h2 hb hb'
  obtain ⟨h2a, h2b, -⟩ := h2
  have haa : a = a' := by exact_mod_cast h2a
  have hbb : b = b' := by rw [hb, hb', h2b]
  subst haa hbb
  rfl

theorem Φ_surjective (e : ℕ) (he : (e : ℤ) = 4 * n - t ^ 2) : Function.Surjective (Φ (t := t) (n := n) e he) := by
  intro cl
  obtain ⟨J, hJ, rfl⟩ := exists_cls cl
  obtain ⟨g, a, k, hg, ha, ⟨c, hc⟩, hJeq⟩ := exists_hnf (ne_bot_of_isInv hJ)
  have hdisc : disc (a, 2 * k + t, c) = -(e : ℤ) := by
    simp only [disc]; rw [he]; linear_combination 4 * hc
  obtain ⟨γ, hγ⟩ := exists_reduced (a, 2 * k + t, c) ha (by rw [hdisc]; linarith [hF.out])
  rw [hdisc, neg_neg] at hγ
  set f' := actS (a, 2 * k + t, c) γ with hf'
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hγ
  have hdvd : 4 * f'.1 ∣ f'.2.1 ^ 2 + e := ⟨f'.2.2, by linarith⟩
  have hb' := kOf_spec he hdvd
  set k' := kOf t f'.2.1 with hk'
  have hc' : f'.1 * f'.2.2 = k' * k' + t * k' + n := c_spec he hb' (by linarith)
  have hdet := det_SL γ
  have heq := lat_equiv (t := t) (n := n) hc.symm (γ : Matrix (Fin 2) (Fin 2) ℤ) hdet (k' := k') hb'
  set w1 : Ord t n := ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : Ord t n) * (a : Ord t n) +
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : Ord t n) * sig k with hw1
  have hw : star w1 ≠ 0 := by
    intro h0
    rw [star_eq_zero] at h0
    have him := congrArg QuadraticAlgebra.im h0
    have hre := congrArg QuadraticAlgebra.re h0
    rw [hw1] at him hre
    simp only [im_add, im_mul, re_add, re_mul, re_intCast', im_intCast', re_sig, im_sig, im_zero,
      re_zero] at him hre
    have h10 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by linarith
    rw [h10] at hre hdet
    have h00 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 0 := by
      have : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * a = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right ha.ne'
    rw [h00] at hdet
    simp at hdet
  have key : Ideal.span {star w1} * J = Ideal.span {(g : Ord t n) * (a : Ord t n)} * lat t n f'.1 k' := by
    rw [hJeq, mul_left_comm, heq, ← mul_assoc, Ideal.span_singleton_mul_span_singleton]
    rfl
  have hinv' : IsInv (lat t n f'.1 k') := isInv_of_span_mul (key ▸ isInv_span_mul hw hJ)
  have hnat : ((f'.1.toNat : ℕ) : ℤ) = f'.1 := Int.toNat_of_nonneg (by linarith)
  have hcA : cAt e f'.1.toNat f'.2.1 = f'.2.2 :=
    cAt_of_eq (by omega) (by rw [hnat]; linarith)
  have hcont : contentAt e f'.1.toNat f'.2.1 = 1 := by
    obtain ⟨d1, d2, d3⟩ := content_dvd (N := e) (a := f'.1.toNat) (b := f'.2.1)
    rw [hnat] at d1
    rw [hcA] at d3
    have := dvd_one_of_isInv hc' hinv' d1 (hb' ▸ d2) d3
    exact_mod_cast Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by exact_mod_cast this))
  have hmem : (⟨f'.1.toNat, f'.2.1⟩ : Σ _ : ℕ, ℤ) ∈ primSet e := by
    rw [primSet, Finset.mem_filter, mem_redSet]
    dsimp only
    refine ⟨⟨⟨by omega, ?_⟩, ⟨by rw [hnat]; linarith, by rw [hnat]; linarith⟩, ?_⟩, hcont⟩
    · rw [Nat.le_sqrt]
      have : f'.1 * f'.1 ≤ (e : ℤ) := by nlinarith
      have h' : ((f'.1.toNat * f'.1.toNat : ℕ) : ℤ) ≤ (e : ℤ) := by push_cast; rw [hnat]; exact this
      exact_mod_cast h'
    · rw [isRedAt_of_eq (c := f'.2.2) (by omega) (by rw [hnat]; linarith), hnat]
      exact ⟨h4, h5⟩
  refine ⟨⟨_, hmem⟩, ?_⟩
  unfold Φ
  rw [cls_eq_iff]
  refine ⟨(g : Ord t n) * (a : Ord t n), star w1, mul_ne_zero (by exact_mod_cast hg.ne') (by exact_mod_cast ha.ne'),
    hw, ?_⟩
  simp only [hnat]
  exact key.symm

/-- **`#Pic(ℤ[ω]) = h(t² − 4n)`.** -/
theorem card_classGroup_ord (e : ℕ) (he : (e : ℤ) = 4 * n - t ^ 2) :
    Nat.card (ClassGroup (Ord t n)) = primClassNumber e := by
  rw [← card_primSet, ← Nat.card_eq_of_bijective (Φ e he) ⟨Φ_injective e he, Φ_surjective e he⟩,
    Nat.card_eq_finsetCard]

end Count

end RH.EichlerTrace.D4
