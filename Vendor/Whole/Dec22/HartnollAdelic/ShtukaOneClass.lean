import Mathlib
import Vendor.Nov02.DLadderFour
import Vendor.Oct31.ThermoJitter
import Vendor.Whole.Dec15.HurwitzShtuka.HurwitzShtuka

/-!
# One class in the Gaussian and Hurwitz shtukas: the ideal statement and the lattice statement

The moduli `RH.GaussianShtuka.gaussModuli` and `RH.HurwitzShtuka.d4Moduli` have one class (`X := Fin 1`), and their
shtukas send `L` and `L'` to it (`cls _ := 0`). One ideal class and one lattice class are different statements; this file
proves each where the record's Euclidean division reaches it.

* **`ℤ[i]`, ideals** (`gaussInt_principal`, `gaussInt_ideal_isometric`): every ideal of `ℤ[i]` is principal (`ℤ[i]` is
  Euclidean in Mathlib), so every ideal lattice `αℤ[i]` is `ℤ[i]` scaled by `N(α)`.
* **`ℤ²`, lattices** (`gauss_reduction`, `redForms_neg4_one_class`): every positive definite integral binary form
  `aX² + 2bXY + cY²` of determinant `ac − b² = 1` is `X² + Y²` in a basis of `ℤ²` (Gauss's reduction, by induction on
  `a`). This is the whole genus of `ℤ²`, not only its ideals; with `Thermo47.redForms_neg4_eq_vendored` the one reduced
  form of discriminant `−4` is the one class.
* **The Gaussian shtuka** (`gaussShtuka_one_class`): its `L'` is the image of `L = ℤ²` under the rotation by `π/π̄`, an
  isometry of `x² + y²`.
* **The Hurwitz order, ideals** (`hurwitz_left_principal`, `hurwitz_isPrincipalIdealRing`): every left ideal of the
  Hurwitz order is principal, by `RH.DLadder.Four.exists_divide` applied to an element of least norm.
* **The Hurwitz order, lattices** (`hurwitz_kneser_one_class`): on `ℍ(ℚ)` with the trace form `tr(x ȳ)` (`hurTr`), every
  Kneser neighbour of the Hurwitz order at `p` is `(1/p) E·𝒪·F` with `N(E) = N(F) = p`, the image of `𝒪` under the
  isometry `x ↦ E x F / p` (`hurSandwich`). The isotropic vector factors as `v = E H F` by `RH.DLadder.Four.cover`
  (Bézout's right gcd with `p`), and the identity `A tr(C ḡ) − tr(A ḡ) C = A C̄ g − g Ā C` (`sandwich_identity`) shows
  `x ↦ Ē x F̄ / p` takes the neighbour into `𝒪` and its inverse takes `𝒪` into the neighbour.
* **`D₄`** (`d4Coord`, `d4_eq_map`, `d4_kneser_one_class`, `d4Shtuka_one_class`): `q ↦ (1 + i) q` carries the Hurwitz
  order with `tr(x ȳ)` onto `D₄ ⊂ ℚ⁴` with the dot product, so every Kneser neighbour of `D₄`, at every prime, is the
  image of `D₄` under an isometry of the dot product; in particular the `L'` of `d4Shtuka p` is.

What is not here: that every lattice in the genus of `D₄` is isometric to `D₄` (the analogue of `gauss_reduction` in
rank `4`). The neighbour statement is what the one-leg Hecke count of `d4Moduli` uses. The capstone is `one_class`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BilliardBound

open Quaternion RH.AbsoluteShtuka

/-! ## 1. `ℤ[i]`: one ideal class -/

/-- **Every ideal of `ℤ[i]` is principal**: `ℤ[i]` is a Euclidean domain. -/
theorem gaussInt_principal (I : Ideal GaussianInt) : I.IsPrincipal :=
  IsPrincipalIdealRing.principal I

/-- **Every ideal lattice of `ℤ[i]` is `ℤ[i]` scaled**: `I = αℤ[i]`, and `N(αz) = N(α) N(z)`. -/
theorem gaussInt_ideal_isometric (I : Ideal GaussianInt) :
    ∃ α : GaussianInt, (I : Set GaussianInt) = Set.range (α * ·) ∧ ∀ z, (α * z).norm = α.norm * z.norm := by
  have := gaussInt_principal I
  obtain ⟨α, hα⟩ := Submodule.IsPrincipal.principal I
  refine ⟨α, ?_, fun z => Zsqrtd.norm_mul α z⟩
  ext x
  simp only [SetLike.mem_coe, Set.mem_range]
  rw [hα, Ideal.submodule_span_eq, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, mul_comm _ _⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, mul_comm _ _⟩

/-! ## 2. `ℤ²`: one lattice class (Gauss's reduction) -/

/-- The binary form `a X² + 2b XY + c Y²`. -/
def bform (a b c X Y : ℤ) : ℤ := a * X ^ 2 + 2 * b * X * Y + c * Y ^ 2

theorem gauss_reduction_aux : ∀ n : ℕ, ∀ a b c : ℤ, a = n → 0 < a → a * c - b ^ 2 = 1 →
    ∃ p q r s : ℤ, (p * s - q * r) ^ 2 = 1 ∧
      ∀ X Y : ℤ, bform a b c (p * X + q * Y) (r * X + s * Y) = X ^ 2 + Y ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c hn ha hdet
    by_cases h1 : a = 1
    · subst h1
      refine ⟨1, -b, 0, 1, by ring, fun X Y => ?_⟩
      have hc : c = 1 + b ^ 2 := by linarith
      subst hc
      unfold bform
      ring
    · have ha2 : 2 ≤ a := by omega
      obtain ⟨k, hk⟩ : ∃ k : ℤ, k = (2 * b + a) / (2 * a) := ⟨_, rfl⟩
      have hdm := Int.emod_add_mul_ediv (2 * b + a) (2 * a)
      have hr0 := Int.emod_nonneg (2 * b + a) (by omega : (2 * a) ≠ 0)
      have hr1 := Int.emod_lt_of_pos (2 * b + a) (by omega : 0 < 2 * a)
      rw [← hk] at hdm
      obtain ⟨b', hb'⟩ : ∃ b' : ℤ, b' = b - k * a := ⟨_, rfl⟩
      obtain ⟨c', hc'⟩ : ∃ c' : ℤ, c' = c - 2 * k * b + k ^ 2 * a := ⟨_, rfl⟩
      have hdet' : c' * a - b' ^ 2 = 1 := by rw [hb', hc']; linear_combination hdet
      have hlo : -a ≤ 2 * b' := by rw [hb']; nlinarith
      have hhi : 2 * b' < a := by rw [hb']; nlinarith
      have hc'pos : 0 < c' := by nlinarith [sq_nonneg b']
      have hc'lt : c' < a := by
        by_contra hge
        push Not at hge
        nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ a + 2 * b') (by linarith : (0 : ℤ) ≤ a - 2 * b')]
      obtain ⟨p, q, r, s, hd, hQ⟩ :=
        ih c'.toNat (by omega) c' b' a (by omega) hc'pos hdet'
      refine ⟨r - k * p, s - k * q, p, q, by linear_combination hd, fun X Y => ?_⟩
      have h := hQ X Y
      unfold bform at h ⊢
      rw [hb', hc'] at h
      linear_combination h

/-- **Gauss's reduction: one class of unimodular binary lattices.** A positive definite integral form
`a X² + 2b XY + c Y²` with `ac − b² = 1` is `X² + Y²` in a basis `(p, r), (q, s)` of `ℤ²` (`(ps − qr)² = 1`). On the
proof path: the one class of `gaussModuli` holds for the whole genus of `ℤ²`, not only for its `ℤ[i]`-ideals. -/
theorem gauss_reduction (a b c : ℤ) (ha : 0 < a) (hdet : a * c - b ^ 2 = 1) :
    ∃ p q r s : ℤ, (p * s - q * r) ^ 2 = 1 ∧
      ∀ X Y : ℤ, bform a b c (p * X + q * Y) (r * X + s * Y) = X ^ 2 + Y ^ 2 :=
  gauss_reduction_aux a.toNat a b c (by omega) ha hdet

/-- **The one reduced form of discriminant `−4` is the one class.** `redForms (-4) = {(1, 0, 1)}`, and every positive
definite form `a X² + B XY + c Y²` with `B² − 4ac = −4` is `X² + Y²` in a basis of `ℤ²`. -/
theorem redForms_neg4_one_class :
    Thermo47.redForms (-4) = {(1, 0, 1)} ∧
      ∀ a B c : ℤ, 0 < a → B ^ 2 - 4 * a * c = -4 → ∃ p q r s : ℤ, (p * s - q * r) ^ 2 = 1 ∧
        ∀ X Y : ℤ, a * (p * X + q * Y) ^ 2 + B * (p * X + q * Y) * (r * X + s * Y) + c * (r * X + s * Y) ^ 2 =
          X ^ 2 + Y ^ 2 := by
  refine ⟨Thermo47.redForms_neg4_eq_vendored, fun a B c ha hD => ?_⟩
  rcases Int.even_or_odd B with ⟨b, hb⟩ | ⟨b, hb⟩
  · subst hb
    have hdet : a * c - b ^ 2 = 1 := by linarith
    obtain ⟨p, q, r, s, hd, hQ⟩ := gauss_reduction a b c ha hdet
    refine ⟨p, q, r, s, hd, fun X Y => ?_⟩
    have h := hQ X Y
    unfold bform at h
    linear_combination h
  · subst hb
    have h5 : 4 * (b ^ 2 + b - a * c) = -5 := by linear_combination hD
    generalize b ^ 2 + b - a * c = t at h5
    omega

/-! ## 3. The Gaussian shtuka: its neighbour is a rotation of `ℤ²` -/

open RH.GaussianShtuka in
/-- **The Gaussian shtuka's `L'` is in the class of `L`**: `L = ℤ²` and `L' = (π/π̄)ℤ²`, the image of `ℤ²` under a map
preserving `x² + y²`. On the proof path: `gaussShtuka`'s class map sends both to the one class of `gaussModuli`. -/
theorem gaussShtuka_one_class (p : ℕ) (hp : p.Prime) (hp1 : p % 4 = 1) :
    (gaussShtuka p hp hp1).L = gaussL ∧ ∃ g : (Fin 2 → ℚ) →+ (Fin 2 → ℚ),
      (∀ x, g x 0 ^ 2 + g x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2) ∧ (gaussShtuka p hp hp1).L' = gaussL.map g :=
  ⟨rfl, (GaussData.ofPrime p hp hp1).rot, (GaussData.ofPrime p hp hp1).rot_isometry, rfl⟩

/-! ## 4. The Hurwitz order: one left ideal class -/

section Hurwitz

open RH.DLadder.Four

/-- **Every left ideal of the Hurwitz order is principal**: an element `y` of least norm generates it, since
`x = q y + r` with `N(r) < N(y)` (`RH.DLadder.Four.exists_divide`) puts `r` in the ideal. -/
theorem hurwitz_left_principal (I : Submodule ℌ ℌ) : ∃ y : ℌ, I = Submodule.span ℌ {y} := by
  classical
  by_cases h : ∃ x ∈ I, x ≠ 0
  · have hex : ∃ n, ∃ x ∈ I, x ≠ 0 ∧ nrm x = n := by
      obtain ⟨x, hx, hx0⟩ := h
      exact ⟨_, x, hx, hx0, rfl⟩
    obtain ⟨y, hy, hy0, hyn⟩ := Nat.find_spec hex
    refine ⟨y, le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 hy)⟩
    obtain ⟨q, r, hqr, hr⟩ := exists_divide x y hy0
    have hrI : r ∈ I := by
      have hr' : r = x - q • y := by rw [hqr, smul_eq_mul]; abel
      rw [hr']
      exact I.sub_mem hx (I.smul_mem q hy)
    by_cases hr0 : r = 0
    · rw [Submodule.mem_span_singleton]
      exact ⟨q, by rw [hqr, hr0, add_zero, smul_eq_mul]⟩
    · exact absurd (Nat.find_min' hex ⟨r, hrI, hr0, rfl⟩) (by omega)
  · refine ⟨0, ?_⟩
    rw [Submodule.span_zero_singleton, Submodule.eq_bot_iff]
    intro x hx
    by_contra hne
    exact h ⟨x, hx, hne⟩

/-- **The Hurwitz order is a (left) principal ideal ring.** -/
theorem hurwitz_isPrincipalIdealRing : IsPrincipalIdealRing ℌ :=
  ⟨fun I => ⟨hurwitz_left_principal I⟩⟩

theorem star_mem_Hur {x : ℍ[ℚ]} (hx : x ∈ Hur) : star x ∈ Hur := (hstar ⟨x, hx⟩).2

end Hurwitz

/-! ## 5. The trace form on `ℍ(ℚ)` and the sandwich identity -/

/-- **The trace form** `tr(x ȳ) = 2 Re(x ȳ)` on `ℍ(ℚ)`, twice the coordinate dot product. -/
def hurTr : LinearMap.BilinForm ℚ ℍ[ℚ] :=
  LinearMap.mk₂ ℚ (fun x y => 2 * (x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK))
    (fun x x' y => by simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]; ring)
    (fun c x y => by
      simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]; ring)
    (fun c x y => by
      simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul, smul_eq_mul]; ring)

theorem hurTr_apply (x y : ℍ[ℚ]) :
    hurTr x y = 2 * (x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK) := rfl

theorem hurTr_eq_re (x y : ℍ[ℚ]) : hurTr x y = 2 * (x * star y).re := by
  rw [hurTr_apply, Quaternion.re_mul]
  simp only [Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

theorem hurTr_symm (x y : ℍ[ℚ]) : hurTr x y = hurTr y x := by
  rw [hurTr_apply, hurTr_apply]
  ring

theorem hurTr_self (x : ℍ[ℚ]) : hurTr x x = 2 * normSq x := by
  rw [hurTr_apply, Quaternion.normSq_def']
  ring

/-- `tr(x ȳ) = N(x + y) − N(x) − N(y)`. -/
theorem hurTr_polar (x y : ℍ[ℚ]) : hurTr x y = normSq (x + y) - normSq x - normSq y := by
  rw [hurTr_apply, Quaternion.normSq_def', Quaternion.normSq_def', Quaternion.normSq_def']
  simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]
  ring

/-- `Re(ab) = Re(ba)`. -/
theorem re_mul_comm' (a b : ℍ[ℚ]) : (a * b).re = (b * a).re := by
  rw [Quaternion.re_mul, Quaternion.re_mul]
  ring

/-- **The sandwich identity**: `A tr(C ḡ) − tr(A ḡ) C = A C̄ g − g Ā C`, with `tr(z) = 2 Re z`. -/
theorem sandwich_identity (A C g : ℍ[ℚ]) :
    A * Quaternion.coe (2 * (C * star g).re) - Quaternion.coe (2 * (A * star g).re) * C =
      A * star C * g - g * (star A * C) := by
  ext <;>
  simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_coe, Quaternion.imI_coe,
    Quaternion.imJ_coe, Quaternion.imK_coe, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star] <;>
  ring

/-- **The sandwich** `x ↦ s (e x f)`, a `ℚ`-linear map of `ℍ(ℚ)`. -/
def hurSandwich (e f : ℍ[ℚ]) (s : ℚ) : ℍ[ℚ] →ₗ[ℚ] ℍ[ℚ] where
  toFun x := s • (e * x * f)
  map_add' x y := by rw [mul_add, add_mul, smul_add]
  map_smul' c x := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]
    rw [smul_comm]

theorem hurSandwich_apply (e f : ℍ[ℚ]) (s : ℚ) (x : ℍ[ℚ]) : hurSandwich e f s x = s • (e * x * f) := rfl

/-- `a ↑r b = r (a b)`. -/
theorem mul_coe_mul (a b : ℍ[ℚ]) (r : ℚ) : a * Quaternion.coe r * b = r • (a * b) := by
  rw [Quaternion.mul_coe_eq_smul, smul_mul_assoc]

/-- The sandwich by `e`, `f` of norm `P` preserves the norm. -/
theorem hurSandwich_normSq {e f : ℍ[ℚ]} {P : ℚ} (hP : P ≠ 0) (he : normSq e = P) (hf : normSq f = P) (x : ℍ[ℚ]) :
    normSq (hurSandwich e f P⁻¹ x) = normSq x := by
  rw [hurSandwich_apply, Quaternion.normSq_smul, map_mul, map_mul, he, hf]
  field_simp

/-- **The sandwich is an isometry of the trace form.** -/
theorem hurTr_sandwich {e f : ℍ[ℚ]} {P : ℚ} (hP : P ≠ 0) (he : normSq e = P) (hf : normSq f = P) (x y : ℍ[ℚ]) :
    hurTr (hurSandwich e f P⁻¹ x) (hurSandwich e f P⁻¹ y) = hurTr x y := by
  rw [hurTr_polar, hurTr_polar, ← map_add, hurSandwich_normSq hP he hf, hurSandwich_normSq hP he hf,
    hurSandwich_normSq hP he hf]

/-- The sandwich by `ā`, `b̄` undoes the sandwich by `a`, `b` when `ā a = b b̄ = P`. -/
theorem hurSandwich_cancel {a b : ℍ[ℚ]} {P : ℚ} (hP : P ≠ 0) (ha : star a * a = Quaternion.coe P)
    (hb : b * star b = Quaternion.coe P) (x : ℍ[ℚ]) :
    hurSandwich (star a) (star b) P⁻¹ (hurSandwich a b P⁻¹ x) = x := by
  rw [hurSandwich_apply, hurSandwich_apply, mul_smul_comm, smul_mul_assoc, smul_smul,
    show star a * (a * x * b) * star b = (star a * a) * x * (b * star b) by noncomm_ring, ha, hb,
    Quaternion.coe_mul_eq_smul, smul_mul_assoc, Quaternion.mul_coe_eq_smul, smul_smul, smul_smul,
    show P⁻¹ * P⁻¹ * P * P = 1 by field_simp, one_smul]

/-- The sandwich by `a`, `b` undoes the sandwich by `ā`, `b̄` when `a ā = b̄ b = P`. -/
theorem hurSandwich_cancel' {a b : ℍ[ℚ]} {P : ℚ} (hP : P ≠ 0) (ha : a * star a = Quaternion.coe P)
    (hb : star b * b = Quaternion.coe P) (x : ℍ[ℚ]) :
    hurSandwich a b P⁻¹ (hurSandwich (star a) (star b) P⁻¹ x) = x := by
  have h := hurSandwich_cancel (a := star a) (b := star b) hP (by rwa [star_star]) (by rwa [star_star]) x
  rwa [star_star, star_star] at h

/-! ## 6. Every Kneser neighbour of the Hurwitz order is a sandwich of it -/

section Neighbour

open RH.DLadder.Four

/-- **The isotropic vector factors**: for Kneser data on the Hurwitz order, `v = E H F` with `E, F, H` Hurwitz and
`N(E) = N(F) = p`, by `RH.DLadder.Four.cover` twice (a right factor of norm `p` of `v̄`, then of the cofactor). -/
theorem kneser_factor (K : KneserData hurTr) (hL : K.L = Hur.toAddSubgroup) :
    ∃ E F H : ℍ[ℚ], E ∈ Hur ∧ F ∈ Hur ∧ H ∈ Hur ∧ normSq E = K.p ∧ normSq F = K.p ∧ K.v = E * H * F := by
  have hv : K.v ∈ Hur := by
    have := K.hv
    rw [hL] at this
    exact this
  obtain ⟨z, hz⟩ := K.hvv
  set ν : ℌ := ⟨K.v, hv⟩ with hν_def
  have hn : ((nrm ν : ℕ) : ℤ) = (K.p : ℤ) ^ 2 * z := by
    have h1 : ((nrm ν : ℕ) : ℚ) = (K.p : ℚ) ^ 2 * z := by
      rw [nrm_cast]
      rw [hurTr_self] at hz
      show normSq K.v = _
      linarith
    exact_mod_cast h1
  have hp := K.hp
  have hdvd : K.p ∣ nrm (hstar ν) := by
    rw [nrm_hstar]
    have : (K.p : ℤ) ∣ (nrm ν : ℤ) := ⟨K.p * z, by rw [hn]; ring⟩
    exact_mod_cast this
  obtain ⟨y₁, g, hg, hyg⟩ := cover hp hdvd
  have hν : ν = hstar g * hstar y₁ := by rw [← hstar_mul, ← hyg, hstar_hstar]
  have hn1 : nrm ν = K.p * nrm (hstar y₁) := by rw [hν, nrm_mul, nrm_hstar, hg]
  have hdvd1 : K.p ∣ nrm (hstar y₁) := by
    have h2 : ((K.p : ℕ) : ℤ) * (nrm (hstar y₁) : ℤ) = (K.p : ℤ) * ((K.p : ℤ) * z) := by
      rw [← Nat.cast_mul, ← hn1, hn]
      ring
    have h3 : (nrm (hstar y₁) : ℤ) = (K.p : ℤ) * z :=
      mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) h2
    exact Int.natCast_dvd_natCast.mp ⟨z, h3⟩
  obtain ⟨h, f, hf, hhf⟩ := cover hp hdvd1
  refine ⟨(hstar g : ℍ[ℚ]), f, h, (hstar g).2, f.2, h.2, ?_, ?_, ?_⟩
  · rw [← nrm_cast, nrm_hstar, hg]
  · rw [← nrm_cast, hf]
  · have h4 : ν = hstar g * (h * f) := by rw [hν, hhf]
    have h5 := congrArg Subtype.val h4
    simp only [hν_def, Subring.coe_mul] at h5
    rw [h5, mul_assoc]

/-- **One lattice class among the Hurwitz neighbours.** For Kneser data at `p` on the Hurwitz order with the trace
form, the neighbour `L'` is the image of the Hurwitz order under the sandwich `x ↦ E x F / p` with `E`, `F` Hurwitz of
norm `p`, an isometry of `tr(x ȳ)` (`hurTr_sandwich`). On the proof path: the class map of `d4Moduli` sends every
one-leg modification of the Hurwitz lattice to its own class. -/
theorem hurwitz_kneser_one_class (K : KneserData hurTr) (hL : K.L = Hur.toAddSubgroup) :
    ∃ E F : ℍ[ℚ], E ∈ Hur ∧ F ∈ Hur ∧ normSq E = K.p ∧ normSq F = K.p ∧
      K.L' = Hur.toAddSubgroup.map (hurSandwich E F (K.p : ℚ)⁻¹).toAddMonoidHom := by
  obtain ⟨E, F, H, hE, hF, hH, hEn, hFn, hv⟩ := kneser_factor K hL
  refine ⟨E, F, hE, hF, hEn, hFn, ?_⟩
  obtain ⟨P, hP_def⟩ : ∃ P : ℚ, P = K.p := ⟨_, rfl⟩
  rw [← hP_def] at hEn hFn
  rw [← hP_def]
  have hP : P ≠ 0 := by rw [hP_def]; exact K.p_ne_zero
  have hEE : star E * E = Quaternion.coe P := by rw [Quaternion.star_mul_self, hEn]
  have hEE' : E * star E = Quaternion.coe P := by rw [Quaternion.self_mul_star, hEn]
  have hFF : star F * F = Quaternion.coe P := by rw [Quaternion.star_mul_self, hFn]
  have hFF' : F * star F = Quaternion.coe P := by rw [Quaternion.self_mul_star, hFn]
  have hstarv : star K.v = star F * star H * star E := by
    rw [hv, star_mul, star_mul, mul_assoc]
  have hyH : K.y ∈ Hur := by
    have := K.hy
    rw [hL] at this
    exact this
  have hyv : hurTr K.y K.v = 1 := K.hyv
  have hvy : hurTr K.v K.y = 1 := by rw [hurTr_symm]; exact hyv
  have hwdef : K.w = P⁻¹ • K.v := by rw [hP_def]; rfl
  have hw : K.w = hurSandwich E F P⁻¹ H := by
    rw [hwdef, hurSandwich_apply, hv]
  apply le_antisymm
  · -- the neighbour lies in the sandwich of the order
    intro x hx
    obtain ⟨m, hm, k, rfl⟩ := K.mem_L'_iff.1 hx
    have hm' : m ∈ K.L ∧ ∃ t : ℤ, hurTr m K.v = K.p * t := hm
    obtain ⟨hmL, t, ht⟩ := hm'
    rw [← hP_def] at ht
    have hmH : m ∈ Hur := by
      rw [hL] at hmL
      exact hmL
    -- `ψ m ∈ 𝒪` by the sandwich identity with `A = Ē m F̄`, `C = Ē y F̄`, `g = H`
    have key := sandwich_identity (star E * m * star F) (star E * K.y * star F) H
    have h1 : 2 * (star E * K.y * star F * star H).re = 1 := by
      refine Eq.trans ?_ hyv
      rw [hurTr_eq_re, hstarv,
        show star E * K.y * star F * star H = star E * (K.y * star F * star H) by noncomm_ring, re_mul_comm',
        show K.y * star F * star H * star E = K.y * (star F * star H * star E) by noncomm_ring]
    have h2 : 2 * (star E * m * star F * star H).re = P * t := by
      refine Eq.trans ?_ ht
      rw [hurTr_eq_re, hstarv,
        show star E * m * star F * star H = star E * (m * star F * star H) by noncomm_ring, re_mul_comm',
        show m * star F * star H * star E = m * (star F * star H * star E) by noncomm_ring]
    have h3 : star E * m * star F * star (star E * K.y * star F) = P • (star E * m * (star K.y * E)) := by
      rw [star_mul, star_mul, star_star, star_star,
        show star E * m * star F * (F * (star K.y * E)) = star E * m * (star F * F) * (star K.y * E) by noncomm_ring,
        hFF, mul_coe_mul]
    have h4 : star (star E * m * star F) * (star E * K.y * star F) = P • (F * star m * (K.y * star F)) := by
      rw [star_mul, star_mul, star_star, star_star,
        show F * (star m * E) * (star E * K.y * star F) = F * star m * (E * star E) * (K.y * star F) by noncomm_ring,
        hEE', mul_coe_mul]
    rw [h1, h2, h3, h4, Quaternion.coe_one, mul_one, Quaternion.coe_mul_eq_smul, smul_mul_assoc,
      mul_smul_comm] at key
    set Z : ℍ[ℚ] := (t : ℚ) • (star E * K.y * star F) + star E * m * (star K.y * E) * H -
      H * (F * star m * (K.y * star F)) with hZ
    have hA : star E * m * star F = P • Z := by
      rw [hZ]
      linear_combination (norm := module) key
    have hCH : star E * K.y * star F ∈ Hur :=
      Hur.mul_mem (Hur.mul_mem (star_mem_Hur hE) hyH) (star_mem_Hur hF)
    have hZH : Z ∈ Hur := by
      rw [hZ, Int.cast_smul_eq_zsmul]
      refine Hur.sub_mem (Hur.add_mem (zsmul_mem hCH t) ?_) ?_
      · exact Hur.mul_mem (Hur.mul_mem (Hur.mul_mem (star_mem_Hur hE) hmH)
          (Hur.mul_mem (star_mem_Hur hyH) hE)) hH
      · exact Hur.mul_mem hH (Hur.mul_mem (Hur.mul_mem hF (star_mem_Hur hmH)) (Hur.mul_mem hyH (star_mem_Hur hF)))
    have hψm : hurSandwich (star E) (star F) P⁻¹ m = Z := by
      rw [hurSandwich_apply, hA, smul_smul, inv_mul_cancel₀ hP, one_smul]
    have hψw : hurSandwich (star E) (star F) P⁻¹ K.w = H := by
      rw [hw, hurSandwich_cancel hP hEE hFF']
    refine AddSubgroup.mem_map.2 ⟨hurSandwich (star E) (star F) P⁻¹ (m + k • K.w), ?_, ?_⟩
    · rw [map_add, map_zsmul, hψm, hψw]
      exact Hur.add_mem hZH (zsmul_mem hH k)
    · exact hurSandwich_cancel' hP hEE' hFF _
  · -- the sandwich of the order lies in the neighbour
    intro x hx
    obtain ⟨k, hk, rfl⟩ := AddSubgroup.mem_map.1 hx
    have hkH : k ∈ Hur := hk
    have hA'H : E * k * F ∈ Hur := Hur.mul_mem (Hur.mul_mem hE hkH) hF
    obtain ⟨c, hc⟩ := K.integral (E * k * F) (by rw [hL]; exact hA'H) K.y K.hy
    obtain ⟨j, hj⟩ := K.integral k (by rw [hL]; exact hkH) H (by rw [hL]; exact hH)
    obtain ⟨z₀, hz₀⟩ := K.hvv
    rw [← hP_def] at hz₀
    have key := sandwich_identity (E * k * F) K.v K.y
    have h1 : 2 * (K.v * star K.y).re = 1 := by rw [← hurTr_eq_re]; exact hvy
    have h2 : 2 * (E * k * F * star K.y).re = c := by rw [← hurTr_eq_re]; exact hc
    have h3 : E * k * F * star K.v = P • (E * k * (star H * star E)) := by
      rw [hstarv,
        show E * k * F * (star F * star H * star E) = E * k * (F * star F) * (star H * star E) by noncomm_ring,
        hFF', mul_coe_mul]
    have h4 : star (E * k * F) * K.v = P • (star F * star k * (H * F)) := by
      rw [hv, star_mul, star_mul,
        show star F * (star k * star E) * (E * H * F) = star F * star k * (star E * E) * (H * F) by noncomm_ring,
        hEE, mul_coe_mul]
    rw [h1, h2, h3, h4, Quaternion.coe_one, mul_one, Quaternion.coe_mul_eq_smul, smul_mul_assoc,
      mul_smul_comm] at key
    set m₀ : ℍ[ℚ] := E * k * (star H * star E) * K.y - K.y * (star F * star k * (H * F)) with hm₀
    have hm₀H : m₀ ∈ Hur := by
      rw [hm₀]
      refine Hur.sub_mem (Hur.mul_mem ?_ hyH) (Hur.mul_mem hyH ?_)
      · exact Hur.mul_mem (Hur.mul_mem hE hkH) (Hur.mul_mem (star_mem_Hur hH) (star_mem_Hur hE))
      · exact Hur.mul_mem (Hur.mul_mem (star_mem_Hur hF) (star_mem_Hur hkH)) (Hur.mul_mem hH hF)
    have hA' : E * k * F = (c : ℚ) • K.v + P • m₀ := by
      rw [hm₀]
      linear_combination (norm := module) key
    have hx : hurSandwich E F P⁻¹ k = m₀ + c • K.w := by
      rw [hurSandwich_apply, hA', hwdef, ← Int.cast_smul_eq_zsmul ℚ c, smul_add, smul_smul, smul_smul,
        inv_mul_cancel₀ hP, one_smul, smul_smul, add_comm, mul_comm]
    -- `m₀ ∈ M`: `tr(m₀ v̄) = p (tr(k H̄) − 2 c z₀)`
    have hvP : K.v = P • hurSandwich E F P⁻¹ H := by
      rw [hurSandwich_apply, smul_smul, mul_inv_cancel₀ hP, one_smul, hv]
    have htr : hurTr m₀ K.v = P * (j - 2 * c * z₀) := by
      have e1 : m₀ = hurSandwich E F P⁻¹ k - c • K.w := by rw [hx]; abel
      have e2 : hurTr (hurSandwich E F P⁻¹ k) K.v = P * j := by
        rw [hvP, map_smul, hurTr_sandwich hP hEn hFn, hj, smul_eq_mul]
      have e3 : hurTr K.w K.v = 2 * P * z₀ := by
        rw [hwdef, map_smul, LinearMap.smul_apply, hz₀, smul_eq_mul]
        field_simp
      rw [e1, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, e2, e3, zsmul_eq_mul]
      ring
    have hm₀M : m₀ ∈ K.M := by
      show m₀ ∈ K.L ∧ ∃ z : ℤ, hurTr m₀ K.v = K.p * z
      exact ⟨by rw [hL]; exact hm₀H, j - 2 * c * z₀, by rw [htr, hP_def]; push_cast; ring⟩
    show hurSandwich E F P⁻¹ k ∈ K.L'
    rw [hx]
    exact K.mem_L'_iff.2 ⟨m₀, hm₀M, c, rfl⟩

end Neighbour

/-! ## 7. `D₄ = (1 + i)·𝒪`, and every Kneser neighbour of `D₄` is isometric to it -/

/-- **Coordinates of `(1 + i) q`**: `q = a + bi + cj + dk ↦ (a − b, a + b, c − d, c + d)`, a `ℚ`-linear equivalence
`ℍ(ℚ) ≃ ℚ⁴`. -/
def d4Coord : ℍ[ℚ] ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toFun q := ![q.re - q.imI, q.re + q.imI, q.imJ - q.imK, q.imJ + q.imK]
  invFun x := ⟨(x 0 + x 1) / 2, (x 1 - x 0) / 2, (x 2 + x 3) / 2, (x 3 - x 2) / 2⟩
  map_add' x y := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    funext i
    fin_cases i <;> simp <;> ring
  left_inv q := by
    ext <;> simp
  right_inv x := by
    funext i
    fin_cases i <;> simp <;> ring

theorem d4Coord_apply (q : ℍ[ℚ]) :
    d4Coord q = ![q.re - q.imI, q.re + q.imI, q.imJ - q.imK, q.imJ + q.imK] := rfl

/-- **`(1 + i)` carries the trace form to the dot product**: `(1 + i)x · (1 + i)y = tr(x ȳ)`. -/
theorem d4Coord_isometry (x y : ℍ[ℚ]) :
    RH.HurwitzShtuka.dotForm 4 (d4Coord x) (d4Coord y) = hurTr x y := by
  rw [RH.HurwitzShtuka.dotForm_apply, d4Coord_apply, d4Coord_apply, hurTr_apply, dotProduct, Fin.sum_univ_four]
  simp
  ring

/-- **`D₄ = (1 + i) 𝒪`**: the coordinates of `(1 + i)` times the Hurwitz order are exactly `D₄`. -/
theorem d4_eq_map : RH.HurwitzShtuka.d4 = RH.DLadder.Four.Hur.toAddSubgroup.map d4Coord.toLinearMap.toAddMonoidHom := by
  ext x
  rw [RH.HurwitzShtuka.mem_d4, AddSubgroup.mem_map]
  constructor
  · rintro ⟨y, ⟨t, ht⟩, rfl⟩
    refine ⟨RH.DLadder.Four.hq (t - y 3) (t - y 3 - y 0) (y 2) (y 3 - y 2), ⟨_, _, _, _, rfl⟩, ?_⟩
    have ht' : (y 0 : ℚ) + y 1 + y 2 + y 3 = 2 * t := by exact_mod_cast ht
    funext i
    fin_cases i <;>
      simp [d4Coord_apply, RH.DLadder.Four.hq_re, RH.DLadder.Four.hq_imI, RH.DLadder.Four.hq_imJ,
        RH.DLadder.Four.hq_imK, castVec] <;> linarith
  · rintro ⟨q, ⟨m, n, r, s, rfl⟩, rfl⟩
    refine ⟨![m - n, m + n + s, r, r + s], ⟨m + r + s, by simp; ring⟩, ?_⟩
    funext i
    fin_cases i <;>
      simp [d4Coord_apply, RH.DLadder.Four.hq_re, RH.DLadder.Four.hq_imI, RH.DLadder.Four.hq_imJ,
        RH.DLadder.Four.hq_imK, castVec] <;> ring

theorem mem_d4_of_hur {q : ℍ[ℚ]} (hq : q ∈ RH.DLadder.Four.Hur) : d4Coord q ∈ RH.HurwitzShtuka.d4 := by
  rw [d4_eq_map]
  exact ⟨q, hq, rfl⟩

theorem hur_of_mem_d4 {x : Fin 4 → ℚ} (hx : x ∈ RH.HurwitzShtuka.d4) : d4Coord.symm x ∈ RH.DLadder.Four.Hur := by
  rw [d4_eq_map] at hx
  obtain ⟨q, hq, rfl⟩ := hx
  simpa using hq

/-- **Kneser's neighbour commutes with an isometry**: the image of `M + ℤ v/p` under a linear isometry `ι` is the
neighbour of `ι L` at `ι v`. -/
theorem kneserL'_map {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (BV : LinearMap.BilinForm ℚ V) (BW : LinearMap.BilinForm ℚ W) (ι : V ≃ₗ[ℚ] W)
    (hι : ∀ x y, BW (ι x) (ι y) = BV x y) (L : AddSubgroup V) (p : ℕ) (v : V) :
    (kneserL' BV L p v).map ι.toLinearMap.toAddMonoidHom =
      kneserL' BW (L.map ι.toLinearMap.toAddMonoidHom) p (ι v) := by
  rw [kneserL', kneserL', AddSubgroup.map_sup, AddMonoidHom.map_zmultiples]
  congr 1
  · ext x
    constructor
    · rintro ⟨y, ⟨hyL, z, hz⟩, rfl⟩
      refine ⟨⟨y, hyL, rfl⟩, z, ?_⟩
      simpa [hι] using hz
    · rintro ⟨⟨y, hyL, rfl⟩, z, hz⟩
      refine ⟨y, ⟨hyL, z, ?_⟩, rfl⟩
      simpa [hι] using hz
  · simp

/-- **Kneser data on `D₄` read on the Hurwitz order** through `d4Coord`. -/
def toHurKneser (K : KneserData (RH.HurwitzShtuka.dotForm 4)) (hL : K.L = RH.HurwitzShtuka.d4) :
    KneserData hurTr where
  L := RH.DLadder.Four.Hur.toAddSubgroup
  p := K.p
  hp := K.hp
  v := d4Coord.symm K.v
  y := d4Coord.symm K.y
  hv := hur_of_mem_d4 (hL ▸ K.hv)
  hy := hur_of_mem_d4 (hL ▸ K.hy)
  hyv := by
    rw [← d4Coord_isometry, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact K.hyv
  hvv := by
    obtain ⟨z, hz⟩ := K.hvv
    exact ⟨z, by rw [← d4Coord_isometry, LinearEquiv.apply_symm_apply]; exact hz⟩
  symm := hurTr_symm
  integral := fun x hx y hy => by
    obtain ⟨z, hz⟩ := RH.HurwitzShtuka.d4_integral (d4Coord x) (mem_d4_of_hur hx) (d4Coord y) (mem_d4_of_hur hy)
    exact ⟨z, by rw [← d4Coord_isometry]; exact hz⟩
  even := fun x hx => by
    obtain ⟨z, hz⟩ := RH.HurwitzShtuka.d4_even (d4Coord x) (mem_d4_of_hur hx)
    exact ⟨z, by rw [← d4Coord_isometry]; exact hz⟩

/-- **One lattice class among the `D₄` neighbours.** Every Kneser neighbour of `D₄` with the dot product, at every
prime, is the image of `D₄` under a `ℚ`-linear isometry of the dot product: `D₄ = (1 + i) 𝒪`, and the neighbour is
`(1 + i)` times a sandwich `E 𝒪 F / p` of the Hurwitz order. On the proof path: the one class of `d4Moduli` holds for
each one-leg modification it counts. -/
theorem d4_kneser_one_class (K : KneserData (RH.HurwitzShtuka.dotForm 4)) (hL : K.L = RH.HurwitzShtuka.d4) :
    ∃ g : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ),
      (∀ x y, RH.HurwitzShtuka.dotForm 4 (g x) (g y) = RH.HurwitzShtuka.dotForm 4 x y) ∧
        K.L' = RH.HurwitzShtuka.d4.map g.toAddMonoidHom := by
  set K' := toHurKneser K hL
  obtain ⟨E, F, -, -, hEn, hFn, hK'⟩ := hurwitz_kneser_one_class K' rfl
  change normSq E = (K.p : ℚ) at hEn
  change normSq F = (K.p : ℚ) at hFn
  change K'.L' = RH.DLadder.Four.Hur.toAddSubgroup.map (hurSandwich E F (K.p : ℚ)⁻¹).toAddMonoidHom at hK'
  have hP : (K.p : ℚ) ≠ 0 := K.p_ne_zero
  set σ := hurSandwich E F (K.p : ℚ)⁻¹
  refine ⟨d4Coord.toLinearMap ∘ₗ σ ∘ₗ d4Coord.symm.toLinearMap, fun x y => ?_, ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [d4Coord_isometry, hurTr_sandwich hP hEn hFn, ← d4Coord_isometry, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  · have h1 : K.L' = (K'.L').map d4Coord.toLinearMap.toAddMonoidHom := by
      show kneserL' _ K.L K.p K.v = (kneserL' hurTr _ K.p (d4Coord.symm K.v)).map _
      rw [kneserL'_map hurTr _ d4Coord d4Coord_isometry, LinearEquiv.apply_symm_apply, hL, d4_eq_map]
      rfl
    rw [h1, hK', AddSubgroup.map_map, d4_eq_map, AddSubgroup.map_map]
    congr 1
    ext q
    simp [σ]

/-- **The `D₄` shtuka's `L'` is in the class of `L`**: at every odd prime `p`, `(d4Shtuka p).L = D₄` and its `L'` is the
image of `D₄` under an isometry of the dot product. -/
theorem d4Shtuka_one_class (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (RH.HurwitzShtuka.d4Shtuka p hp hp2).L = RH.HurwitzShtuka.d4 ∧
      ∃ g : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ),
        (∀ x y, RH.HurwitzShtuka.dotForm 4 (g x) (g y) = RH.HurwitzShtuka.dotForm 4 x y) ∧
          (RH.HurwitzShtuka.d4Shtuka p hp hp2).L' = RH.HurwitzShtuka.d4.map g.toAddMonoidHom :=
  ⟨rfl, d4_kneser_one_class (RH.HurwitzShtuka.d4Kneser p hp hp2) rfl⟩

/-! ## 8. The capstone -/

/-- **One class, ideal and lattice, for the Gaussian and Hurwitz shtukas.**
- `ℤ[i]`: every ideal is principal; every positive definite integral binary form of determinant `1` is `X² + Y²` in a
  basis of `ℤ²`; the Gaussian shtuka's `L'` is an isometric image of `L = ℤ²`.
- The Hurwitz order: every left ideal is principal; every Kneser neighbour of `D₄ = (1 + i)𝒪` is an isometric image of
  `D₄`, so the `D₄` shtuka's `L'` is, at every odd prime. -/
theorem one_class :
    (∀ I : Ideal GaussianInt, I.IsPrincipal) ∧
    (∀ a b c : ℤ, 0 < a → a * c - b ^ 2 = 1 → ∃ p q r s : ℤ, (p * s - q * r) ^ 2 = 1 ∧
      ∀ X Y : ℤ, bform a b c (p * X + q * Y) (r * X + s * Y) = X ^ 2 + Y ^ 2) ∧
    (∀ (p : ℕ) (hp : p.Prime) (hp1 : p % 4 = 1), ∃ g : (Fin 2 → ℚ) →+ (Fin 2 → ℚ),
      (∀ x, g x 0 ^ 2 + g x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2) ∧
        (RH.GaussianShtuka.gaussShtuka p hp hp1).L' = RH.GaussianShtuka.gaussL.map g) ∧
    IsPrincipalIdealRing RH.DLadder.Four.ℌ ∧
    (∀ K : KneserData (RH.HurwitzShtuka.dotForm 4), K.L = RH.HurwitzShtuka.d4 →
      ∃ g : (Fin 4 → ℚ) →ₗ[ℚ] (Fin 4 → ℚ),
        (∀ x y, RH.HurwitzShtuka.dotForm 4 (g x) (g y) = RH.HurwitzShtuka.dotForm 4 x y) ∧
          K.L' = RH.HurwitzShtuka.d4.map g.toAddMonoidHom) :=
  ⟨gaussInt_principal, gauss_reduction, fun p hp hp1 => (gaussShtuka_one_class p hp hp1).2,
    hurwitz_isPrincipalIdealRing, d4_kneser_one_class⟩

end RH.BilliardBound
