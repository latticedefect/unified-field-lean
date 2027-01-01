import Vendor.Whole.Jan01.EichlerTrace.PartD3v1

/-!
# Part D3v2: the ideal `𝔞(g)` of a family of local generators

`𝔞(g) = {y ∈ ℤ[ω] : g_w⁻¹ y ∈ ℤ_w[ω] ∀ w}` for `g : places → ℤ[ω] ∖ 0`, almost all local units (`IsFam`).
`dens` (local density), `isInv_aI` (invertible), `span_mul_aI_eq_iff` (when two are in one class, place by place),
`aI_latFam` (the ideal `(a, k + ω)` of a primitive form as an `𝔞`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open IsDedekindDomain NumberField QuadraticAlgebra
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_mem_ofFiniteIdele_iff_and_ofFiniteIdele_mul_mul_eq_of_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_one.RamMaxIdele

namespace RH.EichlerTrace.D3v

open RH.EichlerTrace.D4

variable {t n : ℤ} [hF : Fact (0 < 4 * n - t ^ 2)]

/-- The finite places of `ℚ`. -/
abbrev Pl := HeightOneSpectrum (𝓞 ℚ)

/-- A family of local generators: nonzero, almost all local units. -/
def IsFam (g : Pl → Ord t n) : Prop := (∀ w, g w ≠ 0) ∧ ∀ᶠ w in Filter.cofinite, UnitAt w (j (g w))

/-- **`𝔞(g) = {y : g_w⁻¹ y ∈ ℤ_w[ω] ∀ w}`.** -/
def aI (g : Pl → Ord t n) : Ideal (Ord t n) where
  carrier := {y | ∀ w, IntAt w ((j (g w))⁻¹ * j y)}
  add_mem' := by
    intro y y' hy hy' w
    simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
    exact (hy w).add (hy' w)
  zero_mem' := by intro w; simp only [map_zero, mul_zero]; exact IntAt_zero
  smul_mem' := by
    intro r y hy w
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    rw [mul_left_comm]; exact (IntAt_j r).mul (hy w)

theorem mem_aI {g : Pl → Ord t n} {y : Ord t n} : y ∈ aI g ↔ ∀ w, IntAt w ((j (g w))⁻¹ * j y) := Iff.rfl

/-! ## Density -/

/-- **`𝔞(g)` is locally `g_w ℤ_w[ω]`**: some `y ∈ 𝔞(g)` has `g_w⁻¹ y` a unit at `w`. -/
theorem dens {g : Pl → Ord t n} (hg : IsFam g) (w : Pl) : ∃ y ∈ aI g, UnitAt w ((j (g w))⁻¹ * j y) := by
  classical
  obtain ⟨hg0, hgu⟩ := hg
  have hfin := Filter.eventually_cofinite.1 hgu
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ∏ w' ∈ hfin.toFinset, dd ((j (g w'))⁻¹ * j (g w)) := ⟨_, rfl⟩
  have hN0 : N ≠ 0 := by rw [hNdef]; exact Finset.prod_ne_zero_iff.2 fun w' _ => dd_ne_zero _
  obtain ⟨r, D, hD, hND⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0 (ell w) (ell_prime w).ne_one
  have hgw := j_ne_zero (hg0 w)
  refine ⟨(D : Ord t n) * g w, fun w' => ?_, ?_⟩
  · rw [map_mul, map_natCast, mul_left_comm]
    by_cases hu : UnitAt w' (j (g w'))
    · exact (IntAt_natCast D).mul (hu.2.2.mul (IntAt_j _))
    by_cases hw : w' = w
    · subst hw; rw [inv_mul_cancel₀ hgw, mul_one]; exact IntAt_natCast D
    have hmem : w' ∈ hfin.toFinset := hfin.mem_toFinset.2 hu
    have hNq : IntAt w' ((N : KQ t n) * ((j (g w'))⁻¹ * j (g w))) := by
      obtain ⟨M, hM⟩ := Finset.dvd_prod_of_mem (fun w'' => dd ((j (g w''))⁻¹ * j (g w))) hmem
      rw [← hNdef] at hM
      rw [hM]
      push_cast
      rw [mul_comm (dd _ : KQ t n), mul_assoc]
      exact (IntAt_natCast M).mul (IntAt_dd_mul _)
    have hell := (UnitAt_ell_of_ne (t := t) (n := n) hw).pow r
    have e : (D : KQ t n) * ((j (g w'))⁻¹ * j (g w)) =
        ((ell w : KQ t n) ^ r)⁻¹ * ((N : KQ t n) * ((j (g w'))⁻¹ * j (g w))) := by
      rw [hND]; push_cast
      rw [mul_assoc, inv_mul_cancel_left₀ hell.1]
    rw [e]; exact hell.2.2.mul hNq
  · rw [map_mul, map_natCast, mul_left_comm, inv_mul_cancel₀ hgw, mul_one]
    exact UnitAt_natCast hD

theorem aI_ne_bot {g : Pl → Ord t n} (hg : IsFam g) : aI g ≠ ⊥ := by
  obtain ⟨y, hy, hu⟩ := dens hg (place 2 Nat.prime_two)
  intro h
  rw [h, Ideal.mem_bot] at hy
  apply hu.1
  rw [hy, map_zero, mul_zero]

/-! ## Invertibility -/

theorem key_incl {a k c d : ℤ} (hc : a * c = k * k + t * k + n) (hda : d ∣ a) (hdb : d ∣ 2 * k + t)
    (hdc : d ∣ c) : Ideal.span {sig k} * lat t n a k ≤ Ideal.span {(d : Ord t n)} * lat t n a k := by
  obtain ⟨a', rfl⟩ := hda
  obtain ⟨b', hb'⟩ := hdb
  obtain ⟨c', rfl⟩ := hdc
  rw [lat, span_mul_pair, span_mul_pair, Ideal.span_le]
  intro y hy
  rcases hy with rfl | rfl
  · rw [SetLike.mem_coe, Ideal.mem_span_pair]
    exact ⟨0, (a' : Ord t n), by push_cast; ring⟩
  · rw [SetLike.mem_coe, Ideal.mem_span_pair]
    refine ⟨-(c' : Ord t n), (b' : Ord t n), ?_⟩
    have h1 : sig k * sig k = ((2 * k + t : ℤ) : Ord t n) * sig k - ((k * k + t * k + n : ℤ) : Ord t n) := by
      rw [← sig_mul_star, ← sig_add_star]; ring
    rw [h1, hb', ← hc]
    push_cast; ring

theorem rc_inv_mul_natCast {m : ℕ} (hm : (m : ℚ) ≠ 0) : rc (m : ℚ)⁻¹ * (m : KQ t n) = 1 := by
  ext <;> simp [rc, re_mul, im_mul, hm]

theorem rc_inv_mul_intCast {m : ℤ} (hm : (m : ℚ) ≠ 0) : rc (m : ℚ)⁻¹ * (m : KQ t n) = 1 := by
  ext <;> simp [rc, re_mul, im_mul, hm]

theorem sig_ne_zero (k : ℤ) : (sig k : Ord t n) ≠ 0 := fun h => by
  have := congrArg QuadraticAlgebra.im h
  simp [sig] at this

/-- **`𝔞(g)` is invertible.** -/
theorem isInv_aI {g : Pl → Ord t n} (hg : IsFam g) : IsInv (aI g) := by
  obtain ⟨d, a, k, hd, ha, ⟨c, hc⟩, hJ⟩ := exists_hnf (aI_ne_bot hg)
  have hprim : Int.gcd a (Int.gcd (2 * k + t) c) = 1 := by
    by_contra hne1
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
    have hpa : (p : ℤ) ∣ a := Int.natCast_dvd.2 (hpd.trans (Int.gcd_dvd_natAbs_left _ _))
    have hpg : p ∣ Int.gcd (2 * k + t) c := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpb : (p : ℤ) ∣ 2 * k + t := Int.natCast_dvd.2 (hpg.trans (Int.gcd_dvd_natAbs_left _ _))
    have hpc : (p : ℤ) ∣ c := Int.natCast_dvd.2 (hpg.trans (Int.gcd_dvd_natAbs_right _ _))
    have key := key_incl (t := t) (n := n) hc.symm hpa hpb hpc
    rw [Int.cast_natCast] at key
    set w := place p hp
    obtain ⟨y0, hy0, hu⟩ := dens hg w
    have hmem : sig k * y0 ∈ Ideal.span {(p : Ord t n)} * aI g := by
      rw [hJ] at hy0 ⊢
      have h1 : sig k * y0 ∈ Ideal.span {sig k} * (Ideal.span {(d : Ord t n)} * lat t n a k) :=
        Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hy0
      have h2 : Ideal.span {sig k} * (Ideal.span {(d : Ord t n)} * lat t n a k) ≤
          Ideal.span {(p : Ord t n)} * (Ideal.span {(d : Ord t n)} * lat t n a k) := by
        calc Ideal.span {sig k} * (Ideal.span {(d : Ord t n)} * lat t n a k)
            = Ideal.span {(d : Ord t n)} * (Ideal.span {sig k} * lat t n a k) := by ring
          _ ≤ Ideal.span {(d : Ord t n)} * (Ideal.span {(p : Ord t n)} * lat t n a k) := Ideal.mul_mono_right key
          _ = _ := by ring
      exact h2 h1
    obtain ⟨y1, hy1, hy1e⟩ := Ideal.mem_span_singleton_mul.1 hmem
    set A := (j (g w))⁻¹ * j y0
    set B := (j (g w))⁻¹ * j y1
    have E : j (sig k) * A = (p : KQ t n) * B := by
      have := congrArg j hy1e
      rw [map_mul, map_mul, map_natCast] at this
      simp only [A, B]
      rw [mul_left_comm, ← this, mul_left_comm]
    have hσ : j (sig k) = (p : KQ t n) * (B * A⁻¹) := by
      rw [← mul_assoc]; exact (eq_mul_inv_iff_mul_eq₀ hu.1).2 E
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hI : IntAt w (rc (p : ℚ)⁻¹ * j (sig k : Ord t n)) := by
      rw [hσ, ← mul_assoc, rc_inv_mul_natCast hp0, one_mul]
      exact (hy1 w).mul hu.2.2
    have h2 := hI.2
    rw [rc_mul_im, j_im] at h2
    simp only [sig, Int.cast_one, mul_one, map_inv₀] at h2
    have hlt := val_ell_lt_one w
    rw [ell_place] at hlt
    have hv0 : w.valuation ℚ (p : ℚ) ≠ 0 := by simpa using hp0
    rw [inv_le_one₀ (pos_iff_ne_zero.2 hv0)] at h2
    exact absurd hlt (not_lt.2 h2)
  rw [hJ]
  have hd0 : (d : Ord t n) ≠ 0 := fun h => by
    have := congrArg QuadraticAlgebra.re h
    simp at this; omega
  exact isInv_span_mul hd0 (isInv_lat ha.ne' hc.symm hprim)

/-! ## Two ideals in one class -/

theorem intAt_of_span_eq {g g' : Pl → Ord t n} (hg : IsFam g) (hg' : IsFam g') {x1 x2 : Ord t n}
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (h : Ideal.span {x1} * aI g = Ideal.span {x2} * aI g') (w : Pl) :
    IntAt w ((j x1 * j (g w))⁻¹ * (j x2 * j (g' w))) := by
  obtain ⟨y0, hy0, hu⟩ := dens hg' w
  have hm : x2 * y0 ∈ Ideal.span {x1} * aI g := by
    rw [h]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hy0
  obtain ⟨y1, hy1, he⟩ := Ideal.mem_span_singleton_mul.1 hm
  have hG := j_ne_zero (hg.1 w)
  have hG' := j_ne_zero (hg'.1 w)
  have hX1 := j_ne_zero hx1
  have hY0 : j y0 ≠ 0 := fun h0 => hu.1 (by rw [h0, mul_zero])
  have he' := congrArg j he
  rw [map_mul, map_mul] at he'
  have E : (j x1 * j (g w))⁻¹ * (j x2 * j (g' w)) = ((j (g w))⁻¹ * j y1) * ((j (g' w))⁻¹ * j y0)⁻¹ := by
    field_simp
    linear_combination (-1 : KQ t n) * he'
  rw [E]
  exact (hy1 w).mul hu.2.2

theorem unitAt_of_span_eq {g g' : Pl → Ord t n} (hg : IsFam g) (hg' : IsFam g') {x1 x2 : Ord t n}
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) (h : Ideal.span {x1} * aI g = Ideal.span {x2} * aI g') (w : Pl) :
    UnitAt w ((j x1 * j (g w))⁻¹ * (j x2 * j (g' w))) := by
  refine ⟨mul_ne_zero (inv_ne_zero (mul_ne_zero (j_ne_zero hx1) (j_ne_zero (hg.1 w))))
    (mul_ne_zero (j_ne_zero hx2) (j_ne_zero (hg'.1 w))), intAt_of_span_eq hg hg' hx1 hx2 h w, ?_⟩
  have := intAt_of_span_eq hg' hg hx2 hx1 h.symm w
  rw [mul_inv, inv_inv, mul_comm]
  exact this

theorem span_le_of_unitAt {g g' : Pl → Ord t n} (hg : IsFam g) (hg' : IsFam g') {x1 x2 : Ord t n}
    (hx1 : x1 ≠ 0) (h : ∀ w, UnitAt w ((j x1 * j (g w))⁻¹ * (j x2 * j (g' w)))) :
    Ideal.span {x2} * aI g' ≤ Ideal.span {x1} * aI g := by
  intro y hy
  obtain ⟨y', hy', rfl⟩ := Ideal.mem_span_singleton_mul.1 hy
  have hX1 := j_ne_zero hx1
  have hloc : ∀ w, (j x1)⁻¹ * (j x2 * j y') =
      j (g w) * (((j x1 * j (g w))⁻¹ * (j x2 * j (g' w))) * ((j (g' w))⁻¹ * j y')) := by
    intro w
    have hG := j_ne_zero (hg.1 w)
    have hG' := j_ne_zero (hg'.1 w)
    field_simp
  obtain ⟨y1, hy1⟩ := exists_j_of_forall (κ := (j x1)⁻¹ * (j x2 * j y')) fun w => by
    rw [hloc w]; exact (IntAt_j _).mul ((h w).2.1.mul (hy' w))
  refine Ideal.mem_span_singleton_mul.2 ⟨y1, fun w => ?_, j_injective ?_⟩
  · have hG := j_ne_zero (hg.1 w)
    rw [hy1, hloc w, inv_mul_cancel_left₀ hG]
    exact (h w).2.1.mul (hy' w)
  · rw [map_mul, map_mul, hy1, mul_inv_cancel_left₀ hX1]

/-- **`(x₁)𝔞(g) = (x₂)𝔞(g')` iff `x₁ g_w`, `x₂ g'_w` differ by a unit at every `w`.** -/
theorem span_mul_aI_eq_iff {g g' : Pl → Ord t n} (hg : IsFam g) (hg' : IsFam g') {x1 x2 : Ord t n}
    (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) :
    Ideal.span {x1} * aI g = Ideal.span {x2} * aI g' ↔
      ∀ w, UnitAt w ((j x1 * j (g w))⁻¹ * (j x2 * j (g' w))) := by
  refine ⟨fun h => unitAt_of_span_eq hg hg' hx1 hx2 h, fun h => le_antisymm ?_ (span_le_of_unitAt hg hg' hx1 h)⟩
  refine span_le_of_unitAt hg' hg hx2 fun w => ?_
  have := (h w).inv
  rw [mul_inv, inv_inv, mul_comm] at this
  exact this

/-! ## The lattice `(a, k + ω)` of a primitive form -/

/-- Local generators of `(a, k + ω)`. -/
noncomputable def latFam (a k c : ℤ) (w : Pl) : Ord t n :=
  if (ell w : ℤ) ∣ a then (if (ell w : ℤ) ∣ c then sig (a + k) else sig k) else 1

theorem ell_injective : Function.Injective (ell : Pl → ℕ) := fun w w' h =>
  (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective (Subtype.ext h)

theorem finite_dvd {a : ℤ} (ha : a ≠ 0) : {w : Pl | (ell w : ℤ) ∣ a}.Finite := by
  have : {w : Pl | (ell w : ℤ) ∣ a} = ell ⁻¹' {m : ℕ | m ∣ a.natAbs} := by
    ext w; simp [Int.natCast_dvd]
  rw [this]
  refine Set.Finite.preimage ell_injective.injOn ?_
  exact (Nat.divisors a.natAbs).finite_toSet.subset fun m hm => by
    simp only [Set.mem_ofPred_eq] at hm
    simp [Nat.mem_divisors, hm, Int.natAbs_ne_zero.2 ha]

theorem isFam_latFam {a k c : ℤ} (ha : a ≠ 0) : IsFam (latFam (t := t) (n := n) a k c) := by
  refine ⟨fun w => ?_, ?_⟩
  · unfold latFam; split_ifs
    · exact sig_ne_zero _
    · exact sig_ne_zero _
    · exact one_ne_zero
  · rw [Filter.eventually_cofinite]
    refine (finite_dvd ha).subset fun w hw => ?_
    simp only [Set.mem_ofPred_eq] at hw ⊢
    by_contra hd
    apply hw
    unfold latFam; rw [if_neg hd, map_one]; exact UnitAt_one

/-- `σ⁻¹ a ∈ ℤ_w[ω]` when `N(σ) = a c₀`, `ℓ ∤ c₀`. -/
theorem intAt_sig_inv_mul {w : Pl} {a k0 c0 : ℤ} (hc : a * c0 = k0 * k0 + t * k0 + n) (hc0 : ¬ (ell w : ℤ) ∣ c0) :
    IntAt w ((j (sig k0 : Ord t n))⁻¹ * j (a : Ord t n)) := by
  have hv := (val_intCast_eq_one_iff w c0).2 hc0
  have hc00 : (c0 : ℚ) ≠ 0 := by intro h0; rw [h0, map_zero] at hv; exact zero_ne_one hv
  have hσ := j_ne_zero (sig_ne_zero (t := t) (n := n) k0)
  have e : (j (sig k0 : Ord t n))⁻¹ * j (a : Ord t n) = rc (c0 : ℚ)⁻¹ * j (star (sig k0)) := by
    rw [inv_mul_eq_iff_eq_mul₀ hσ]
    have h1 : j (sig k0 : Ord t n) * j (star (sig k0)) = j (a : Ord t n) * (c0 : KQ t n) := by
      rw [← map_mul, sig_mul_star, ← hc]; push_cast; simp
    rw [mul_left_comm, h1, mul_left_comm, rc_inv_mul_intCast hc00, mul_one]
  rw [e]
  exact (IntAt_rc (by rw [map_inv₀, hv, inv_one])).mul (IntAt_j _)

theorem sig_mem_lat {a k : ℤ} : (sig k : Ord t n) ∈ lat t n a k := Ideal.subset_span (by simp)

theorem a_mem_lat {a k : ℤ} : (a : Ord t n) ∈ lat t n a k := Ideal.subset_span (by simp)

theorem sig_add_eq (a k : ℤ) : (sig (a + k) : Ord t n) = (a : Ord t n) + sig k := by
  ext <;> simp [sig]

theorem dvd_of_local {a X : ℤ} (ha : a ≠ 0)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → ∃ d : ℤ, ¬ (p : ℤ) ∣ d ∧ a ∣ d * X) : a ∣ X := by
  have hg : 0 < Int.gcd a X := Int.gcd_pos_of_ne_zero_left X ha
  obtain ⟨g, a', X', hg0, hcop, rfl, rfl⟩ := Int.exists_gcd_one' hg
  have hg0' : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
  have h1 : a'.natAbs = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpa : (p : ℤ) ∣ a' := Int.natCast_dvd.2 hpd
    obtain ⟨d, hd, hdX⟩ := h p hp (dvd_mul_of_dvd_left hpa _)
    have h2 : a' ∣ d * X' := by
      rw [show d * (X' * g) = (d * X') * g by ring] at hdX
      exact (mul_dvd_mul_iff_right hg0').1 hdX
    exact hd (hpa.trans ((Int.isCoprime_iff_gcd_eq_one.2 hcop).dvd_of_dvd_mul_right h2))
  rcases Int.natAbs_eq a' with h2 | h2 <;> rw [h2, h1]
  · exact ⟨X', by push_cast; ring⟩
  · exact ⟨-X', by push_cast; ring⟩

/-- **`(a, k + ω) = 𝔞(latFam)`** for a primitive form `(a, 2k + t, c)`. -/
theorem aI_latFam {a k c : ℤ} (ha : a ≠ 0) (hc : a * c = k * k + t * k + n)
    (hp : Int.gcd a (Int.gcd (2 * k + t) c) = 1) : aI (latFam (t := t) (n := n) a k c) = lat t n a k := by
  have hdvd : a ∣ k * k + t * k + n := ⟨c, hc.symm⟩
  apply le_antisymm
  · intro y hy
    rw [mem_lat hdvd]
    refine dvd_of_local ha fun p hpp hpa => ?_
    set w := place p hpp
    have hℓ : (ell w : ℤ) = p := by rw [ell_place]
    have hgl : latFam (t := t) (n := n) a k c w ∈ lat t n a k := by
      unfold latFam
      rw [if_pos (by rw [hℓ]; exact hpa)]
      split_ifs
      · rw [sig_add_eq]; exact add_mem a_mem_lat sig_mem_lat
      · exact sig_mem_lat
    have hq := hy w
    set q := (j (latFam (t := t) (n := n) a k c w))⁻¹ * j y
    have hG := j_ne_zero ((isFam_latFam (t := t) (n := n) (k := k) (c := c) ha).1 w)
    obtain ⟨s, hs⟩ := exists_j_of_forall (κ := (dd q : KQ t n) * q) fun w' => IntAt_dd_mul q
    have hD : ¬ (p : ℤ) ∣ (dd q : ℤ) := by
      have h1 := (val_le_one_iff_den w q.re).1 hq.1
      have h2 := (val_le_one_iff_den w q.im).1 hq.2
      rw [ell_place] at h1 h2
      intro hd
      have hd' : p ∣ dd q := by exact_mod_cast hd
      rcases (Nat.Prime.dvd_mul hpp).1 hd' with h | h
      · exact h1 h
      · exact h2 h
    have hmem : (dd q : Ord t n) * y ∈ lat t n a k := by
      have e : (dd q : Ord t n) * y = latFam (t := t) (n := n) a k c w * s := by
        apply j_injective
        rw [map_mul, map_mul, map_natCast, hs]
        simp only [q]
        field_simp
      rw [e]; exact Ideal.mul_mem_right _ _ hgl
    rw [mem_lat hdvd] at hmem
    refine ⟨dd q, hD, ?_⟩
    have e2 : ((dd q : Ord t n) * y).re - k * ((dd q : Ord t n) * y).im = (dd q : ℤ) * (y.re - k * y.im) := by
      simp only [re_mul, im_mul, re_natCast, im_natCast]; ring
    rw [← e2]; exact hmem
  · rw [lat, Ideal.span_le]
    rintro _ (rfl | rfl) w
    · -- `a`
      unfold latFam
      split_ifs with h1 h2
      · refine intAt_sig_inv_mul (c0 := a + (2 * k + t) + c) (by rw [← sub_eq_zero]; linear_combination hc) ?_
        intro h3
        have hb : (ell w : ℤ) ∣ 2 * k + t := by
          have := dvd_sub (dvd_sub h3 h1) h2
          rwa [show a + (2 * k + t) + c - a - c = 2 * k + t by ring] at this
        have : ell w ∣ Int.gcd a (Int.gcd (2 * k + t) c) :=
          Nat.dvd_gcd (Int.natCast_dvd.1 h1) (Nat.dvd_gcd (Int.natCast_dvd.1 hb) (Int.natCast_dvd.1 h2))
        rw [hp] at this
        exact (ell_prime w).one_lt.ne' (Nat.dvd_one.1 this)
      · exact intAt_sig_inv_mul hc h2
      · rw [map_one, inv_one, one_mul]; exact IntAt_j _
    · -- `k + ω`
      unfold latFam
      split_ifs with h1 h2
      · have hc0 : ¬ (ell w : ℤ) ∣ a + (2 * k + t) + c := by
          intro h3
          have hb : (ell w : ℤ) ∣ 2 * k + t := by
            have := dvd_sub (dvd_sub h3 h1) h2
            rwa [show a + (2 * k + t) + c - a - c = 2 * k + t by ring] at this
          have : ell w ∣ Int.gcd a (Int.gcd (2 * k + t) c) :=
            Nat.dvd_gcd (Int.natCast_dvd.1 h1) (Nat.dvd_gcd (Int.natCast_dvd.1 hb) (Int.natCast_dvd.1 h2))
          rw [hp] at this
          exact (ell_prime w).one_lt.ne' (Nat.dvd_one.1 this)
        have hI := intAt_sig_inv_mul (t := t) (n := n) (w := w) (k0 := a + k) (c0 := a + (2 * k + t) + c)
          (by rw [← sub_eq_zero]; linear_combination hc) hc0
        have hσ := j_ne_zero (sig_ne_zero (t := t) (n := n) (a + k))
        have e : (j (sig (a + k) : Ord t n))⁻¹ * j (sig k) = 1 - (j (sig (a + k) : Ord t n))⁻¹ * j (a : Ord t n) := by
          have : (sig k : Ord t n) = sig (a + k) - (a : Ord t n) := by rw [sig_add_eq]; ring
          rw [this, map_sub, mul_sub, inv_mul_cancel₀ hσ]
        rw [e]; exact IntAt_one.sub hI
      · rw [inv_mul_cancel₀ (j_ne_zero (sig_ne_zero k))]; exact IntAt_one
      · rw [map_one, inv_one, one_mul]; exact IntAt_j _

end RH.EichlerTrace.D3v
