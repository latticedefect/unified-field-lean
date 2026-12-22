import Vendor.Whole.Dec21.FrontierDeSitter.RamifiedFrobenius
import Vendor.Whole.Dec14.CdBalance.CdGammaTwo
import Vendor.Whole.Dec21.FrontierDeSitter.FluxQuaternion
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Pizer's maximal order at the primes `p ≡ 1 mod 4`, and the sheet swap as Frobenius there

For a prime `p` take integers `q, c, s, t` with `q + 1 = 4s`, `qt = pc² + 1`, and `−q` not a square mod `p` (`Data`). In
`ℍ[ℚ, −p, −q]` (`i² = −p`, `j² = −q`, `k = ij`) the lattice `O = ℤ⟨(1 + j)/2, (i + k)/2, (j + ck)/q, k⟩` (Pizer, *An algorithm
for computing modular forms on `Γ₀(N)`*, Prop. 5.2) is
* **an order** (`isOrder_O2`): its product table is integral (`comb_mul`, with `s` and `t` where Pizer divides);
* **maximal** (`isMaximalOrder_O2`): an order `Λ ⊇ O` has integral traces against `O`, so `i x ∈ O` for `x ∈ Λ` (`dual`);
  `p` divides the norm of `i x`, and an element of `O` whose norm `p` divides is `i z` with `z ∈ O` (`prime_dvd_norm`,
  `mul_iQ`), so `x = z ∈ O`.

**The residue map** `resid2 : O → 𝔽_p[√−q] = 𝔽_{p²}` reads `re x + imJ x · √−q` mod `p`. It is a ring map onto
(`resid2_surjective`), and its kernel is the elements of norm divisible by `p`, the prime `iO` (`ker_resid2`). **The sheet
swap is Frobenius** (`pizer_star`) and so is **Atkin–Lehner**, conjugation by `i`, `i² = −p`: `i x = y i` with
`ρ y = ρ(x)^p` (`pizer_atkinLehner`).

Why it is here: with `RH.RamifiedFrobenius` (the orders `Λ₁` at `p ≡ 3 mod 4` and `Λ₀` at odd `p ≡ 2 mod 3`) and
`RH.FluxQuaternion` (the Hurwitz order at 2), this is the order that reaches the primes `p ≡ 1 mod 4`, so the sheet swap is
Frobenius at the ramified prime of a maximal order for every prime that has `Data`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PizerOrder

open scoped Quaternion
open _root_.QuaternionAlgebra RH.RamifiedFrobenius

/-- The auxiliary integers of Pizer's order at `p`. -/
structure Data (p : ℕ) where
  q : ℤ
  c : ℤ
  s : ℤ
  t : ℤ
  hq : q + 1 = 4 * s
  hq0 : 0 < q
  ht : q * t = p * c ^ 2 + 1
  hp2 : p ≠ 2
  hns : ∀ r : ZMod p, r ^ 2 ≠ -(q : ZMod p) + 0 * r

/-- `ℍ[ℚ, −p, −q]`. -/
abbrev Alg (p : ℕ) (q : ℤ) := QuaternionAlgebra ℚ (-(p : ℚ)) 0 (-(q : ℚ))

variable {p : ℕ} (D : Data p)

theorem q_ne : (D.q : ℚ) ≠ 0 := by
  have := D.hq0
  exact_mod_cast this.ne'

theorem s_eq : (D.s : ℚ) = (D.q + 1) / 4 := by
  have h : ((D.q + 1 : ℤ) : ℚ) = ((4 * D.s : ℤ) : ℚ) := by rw [D.hq]
  push_cast at h
  linarith

theorem t_eq : (D.t : ℚ) = (p * D.c ^ 2 + 1) / D.q := by
  have h : ((D.q * D.t : ℤ) : ℚ) = ((p * D.c ^ 2 + 1 : ℤ) : ℚ) := by rw [D.ht]
  push_cast at h
  rw [eq_div_iff (q_ne D)]
  linarith

/-! ## 1. The order -/

/-- `a (1 + j)/2 + b (i + k)/2 + u (j + ck)/q + v k`. -/
def comb (a b u v : ℤ) : Alg p D.q :=
  ⟨a / 2, b / 2, a / 2 + u / D.q, b / 2 + D.c * u / D.q + v⟩

@[simp] theorem comb_re (a b u v : ℤ) : (comb D a b u v).re = a / 2 := rfl
@[simp] theorem comb_imI (a b u v : ℤ) : (comb D a b u v).imI = b / 2 := rfl
@[simp] theorem comb_imJ (a b u v : ℤ) : (comb D a b u v).imJ = a / 2 + u / D.q := rfl
@[simp] theorem comb_imK (a b u v : ℤ) : (comb D a b u v).imK = b / 2 + D.c * u / D.q + v := rfl

/-- **The product table**: the product of two elements of `O` is in `O`. -/
theorem comb_mul (a b u v a' b' u' v' : ℤ) : comb D a b u v * comb D a' b' u' v' = comb D
    (a * a' * (1 - 2*D.s) + a * u' * (-1) + b * b' * (-2*(p : ℤ)*D.s) + b * u' * (-(p : ℤ)*D.c) + b * v' * (-(p : ℤ)*D.q) + u * a' * (-1) + u * b' * (-(p : ℤ)*D.c) + u * u' * (-2*D.t) + u * v' * (-2*(p : ℤ)*D.c) + v * b' * (-(p : ℤ)*D.q) + v * u' * (-2*(p : ℤ)*D.c) + v * v' * (-2*(p : ℤ)*D.q))
    (a * b' * (2*D.s) + a * u' * (D.c) + a * v' * (D.q) + b * a' * (1 - 2*D.s) + b * u' * (-1) + u * a' * (-D.c) + u * b' * (1) + u * v' * (2) + v * a' * (-D.q) + v * u' * (-2))
    (a * a' * (D.q*D.s) + a * u' * (2*D.s) + b * b' * ((p : ℤ)*D.q*D.s) + b * u' * ((p : ℤ)*D.c*(2*D.s - 1)) + b * v' * ((p : ℤ)*D.q*(2*D.s - 1)) + u * a' * (2*D.s) + u * b' * (2*(p : ℤ)*D.c*D.s) + u * u' * (D.q*D.t) + u * v' * ((p : ℤ)*D.q*D.c) + v * b' * (2*(p : ℤ)*D.q*D.s) + v * u' * ((p : ℤ)*D.q*D.c) + v * v' * ((p : ℤ)*D.q^2))
    (a * a' * (-D.c*D.s) + a * b' * (-D.s) + a * u' * (-D.c) + a * v' * (1 - 2*D.s) + b * a' * (D.s) + b * b' * (-(p : ℤ)*D.c*D.s) + b * u' * ((1 - 2*D.s)*D.t + 1) + b * v' * (-(p : ℤ)*D.c*(2*D.s - 1)) + u * b' * (-2*D.s*D.t) + u * u' * (-D.c*D.t) + u * v' * (-D.q*D.t) + v * a' * (2*D.s) + v * b' * (-2*(p : ℤ)*D.c*D.s) + v * u' * (2 - D.q*D.t) + v * v' * (-(p : ℤ)*D.q*D.c)) := by
  have hq := q_ne D
  ext <;> simp only [re_mul, imI_mul, imJ_mul, imK_mul, comb_re, comb_imI, comb_imJ, comb_imK] <;> push_cast <;>
    (try rw [s_eq D]) <;> (try rw [t_eq D]) <;> field_simp <;> ring

theorem comb_add (a b u v a' b' u' v' : ℤ) :
    comb D a b u v + comb D a' b' u' v' = comb D (a + a') (b + b') (u + u') (v + v') := by
  ext <;> simp <;> ring

theorem comb_zero : comb D 0 0 0 0 = 0 := by ext <;> simp

theorem zsmul_comb (n a b u v : ℤ) : n • comb D a b u v = comb D (n * a) (n * b) (n * u) (n * v) := by
  ext <;> simp <;> ring

theorem comb_one : comb D 2 0 (-D.q) D.c = 1 := by
  have hq := q_ne D
  ext <;> simp <;> field_simp <;> ring

/-- Membership in `O`. -/
def memO (x : Alg p D.q) : Prop := ∃ a b u v : ℤ, x = comb D a b u v

/-- **Pizer's order** `ℤ⟨(1 + j)/2, (i + k)/2, (j + ck)/q, k⟩`. -/
def O2 : Submodule ℤ (Alg p D.q) where
  carrier := {x | memO D x}
  add_mem' := by
    rintro _ _ ⟨a, b, u, v, rfl⟩ ⟨a', b', u', v', rfl⟩
    exact ⟨_, _, _, _, comb_add D a b u v a' b' u' v'⟩
  zero_mem' := ⟨0, 0, 0, 0, (comb_zero D).symm⟩
  smul_mem' := by
    rintro n _ ⟨a, b, u, v, rfl⟩
    exact ⟨_, _, _, _, zsmul_comb D n a b u v⟩

theorem mem_O2 {x : Alg p D.q} : x ∈ O2 D ↔ memO D x := Iff.rfl

theorem comb_mem (a b u v : ℤ) : comb D a b u v ∈ O2 D := ⟨a, b, u, v, rfl⟩

theorem isOrder_O2 : IsOrder (O2 D) where
  one_mem := ⟨2, 0, -D.q, D.c, (comb_one D).symm⟩
  mul_mem := by
    rintro _ _ ⟨a, b, u, v, rfl⟩ ⟨a', b', u', v', rfl⟩
    exact ⟨_, _, _, _, comb_mul D a b u v a' b' u' v'⟩
  spanTop := by
    refine top_unique fun x _ => ?_
    have hq := q_ne D
    have hO : ∀ a b u v : ℤ, comb D a b u v ∈ Submodule.span ℚ (O2 D : Set (Alg p D.q)) := fun a b u v =>
      Submodule.subset_span (comb_mem D a b u v)
    have hx : x = (2 * x.re) • comb D 1 0 0 0 + (2 * x.imI) • comb D 0 1 0 0 +
        (D.q * (x.imJ - x.re)) • comb D 0 0 1 0 + (x.imK - x.imI - D.c * (x.imJ - x.re)) • comb D 0 0 0 1 := by
      ext <;> simp <;> field_simp <;> ring
    rw [hx]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ (hO _ _ _ _)) (Submodule.smul_mem _ _ (hO _ _ _ _)))
      (Submodule.smul_mem _ _ (hO _ _ _ _))) (Submodule.smul_mem _ _ (hO _ _ _ _))
  fg := by
    rw [Submodule.fg_def]
    refine ⟨{comb D 1 0 0 0, comb D 0 1 0 0, comb D 0 0 1 0, comb D 0 0 0 1}, Set.toFinite _, ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl | rfl | rfl) <;> exact comb_mem D _ _ _ _
    · rintro _ ⟨a, b, u, v, rfl⟩
      have h : comb D a b u v = a • comb D 1 0 0 0 + b • comb D 0 1 0 0 + u • comb D 0 0 1 0 + v • comb D 0 0 0 1 := by
        ext <;> simp <;> ring
      rw [h]
      refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-! ## 2. The prime above `p` -/

/-- `i`, with `i² = −p`. -/
def iQ : Alg p D.q := ⟨0, 1, 0, 0⟩

theorem iQ_eq : iQ D = comb D 0 2 0 (-1) := by ext <;> simp [iQ]

theorem iQ_mem : iQ D ∈ O2 D := by rw [iQ_eq]; exact comb_mem D _ _ _ _

theorem iQ_sq : iQ D * iQ D = -(p : Alg p D.q) := by ext <;> simp [iQ]

/-- `i x = i z` forces `x = z`. -/
theorem iQ_cancel [Fact p.Prime] {x z : Alg p D.q} (h : iQ D * x = iQ D * z) : x = z := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h0 := congrArg QuaternionAlgebra.re h
  have h1 := congrArg QuaternionAlgebra.imI h
  have h2 := congrArg QuaternionAlgebra.imJ h
  have h3 := congrArg QuaternionAlgebra.imK h
  simp [iQ] at h0 h1 h2 h3
  ext
  · exact h1
  · rcases h0 with h0 | h0
    · exact h0
    · exact absurd h0 hp
  · exact h3
  · rcases h2 with h2 | h2
    · exact h2
    · exact absurd h2 hp

/-- **If `p` divides `a` and `u`, the element is `i z` with `z ∈ O`.** -/
theorem mul_iQ (a' b u' v : ℤ) : comb D (p * a') b (p * u') v =
    iQ D * comb D b (-a') (D.c * (p * u') + D.q * v) (-u' * D.t - D.c * v) := by
  have hq := q_ne D
  ext <;> simp [iQ] <;> (try rw [t_eq D]) <;> field_simp <;> ring

/-- The norm of an element of `O`, as an integer: `s a² + a u + t u² + p (s b² + q v² + b c u + q b v + 2 c u v)`. -/
def normO (a b u v : ℤ) : ℤ :=
  D.s * a ^ 2 + a * u + D.t * u ^ 2 + p * (D.s * b ^ 2 + D.q * v ^ 2 + b * D.c * u + D.q * b * v + 2 * D.c * u * v)

theorem nrd_comb (a b u v : ℤ) : nrd (comb D a b u v) = normO D a b u v := by
  have hq := q_ne D
  simp only [nrd, normO, comb_re, comb_imI, comb_imJ, comb_imK]
  push_cast
  rw [s_eq D, t_eq D]
  field_simp
  ring

theorem norm_four (a b u v : ℤ) : 4 * D.q * normO D a b u v =
    D.q * a ^ 2 + (D.q * a + 2 * u) ^ 2 + p * (D.q * b ^ 2 + (D.q * b + 2 * D.c * u + 2 * D.q * v) ^ 2) := by
  have h := D.hq
  have h' := D.ht
  simp only [normO]
  linear_combination (-(a ^ 2 * D.q)) * h + (4 * u ^ 2) * h' + (-(p * b ^ 2 * D.q)) * h

include D in
theorem two_ne [Fact p.Prime] : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  exact D.hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 ((CharP.cast_eq_zero_iff (ZMod p) p 2).1 h2))

theorem q_ne_zmod [Fact p.Prime] : (D.q : ZMod p) ≠ 0 := by
  intro h
  have := congrArg (Int.cast : ℤ → ZMod p) D.ht
  push_cast at this
  rw [h, zero_mul, ZMod.natCast_self, zero_mul, zero_add] at this
  exact zero_ne_one this

/-- **`p` divides `a` and `u` exactly when `p` divides `q a²+ (qa + 2u)²`**, since `−q` is not a square mod `p`. -/
theorem dvd_of_sq [Fact p.Prime] (a u : ℤ) (h : ((D.q * a ^ 2 + (D.q * a + 2 * u) ^ 2 : ℤ) : ZMod p) = 0) :
    (p : ℤ) ∣ a ∧ (p : ℤ) ∣ u := by
  push_cast at h
  have ha : (a : ZMod p) = 0 := by
    by_contra ha
    apply D.hns (((D.q : ZMod p) * a + 2 * u) * (a : ZMod p)⁻¹)
    field_simp
    linear_combination h
  rw [ha] at h
  have hc : (2 * (u : ZMod p)) ^ 2 = 0 := by linear_combination h
  have hu : (u : ZMod p) = 0 := by
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hc
    exact (mul_eq_zero.1 this).resolve_left (two_ne D)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ha, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hu⟩

/-- **An element of `O` whose norm `p` divides is `i z` with `z ∈ O`.** -/
theorem prime_dvd_norm [Fact p.Prime] (a b u v : ℤ) (h : (p : ℤ) ∣ normO D a b u v) :
    ∃ z ∈ O2 D, comb D a b u v = iQ D * z := by
  obtain ⟨k, hk⟩ := h
  have e := norm_four D a b u v
  have h0 : ((D.q * a ^ 2 + (D.q * a + 2 * u) ^ 2 : ℤ) : ZMod p) = 0 := by
    have : D.q * a ^ 2 + (D.q * a + 2 * u) ^ 2 =
        p * (4 * D.q * k - (D.q * b ^ 2 + (D.q * b + 2 * D.c * u + 2 * D.q * v) ^ 2)) := by
      rw [hk] at e; linear_combination (-1 : ℤ) * e
    rw [this]; push_cast; rw [ZMod.natCast_self, zero_mul]
  obtain ⟨⟨a', rfl⟩, ⟨u', rfl⟩⟩ := dvd_of_sq D a u h0
  exact ⟨_, comb_mem D _ _ _ _, mul_iQ D a' b u' v⟩

/-! ## 3. Maximal -/

/-- **The dual lattice**: if `x` has integral traces against `O`, then `i x ∈ O`. -/
theorem dual [Fact p.Prime] (x : Alg p D.q) (n0 n1 n2 n3 : ℤ) (h0 : 2 * (x * comb D 1 0 0 0).re = n0)
    (h1 : 2 * (x * comb D 0 1 0 0).re = n1) (h2 : 2 * (x * comb D 0 0 1 0).re = n2)
    (h3 : 2 * (x * comb D 0 0 0 1).re = n3) :
    iQ D * x = comb D (2 * n1 - n3) (2 * n0 - D.q * n2 + D.c * n3) (-D.q * n1 + 2 * D.s * n3)
      ((2 * D.s - 1) * n2 - n0 + D.c * n1 - D.c * n3) := by
  have hq := q_ne D
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [re_mul, comb_re, comb_imI, comb_imJ, comb_imK] at h0 h1 h2 h3
  push_cast at h0 h1 h2 h3
  ext <;> simp only [iQ, re_mul, imI_mul, imJ_mul, imK_mul, comb_re, comb_imI, comb_imJ, comb_imK] <;> push_cast <;>
    (try rw [s_eq D])
  · linear_combination (norm := skip) h1 - (1 / 2 : ℚ) * h3
    field_simp
    ring
  · linear_combination (norm := skip) h0 - ((D.q : ℚ) / 2) * h2 + ((D.c : ℚ) / 2) * h3
    field_simp
    ring
  · linear_combination (norm := skip) (2 * (((D.q : ℚ) + 1) / 4) / D.q - 1 / 2) * h3
    field_simp
    ring
  · linear_combination (norm := skip) (2 * (((D.q : ℚ) + 1) / 4) - 1 - (D.q : ℚ) / 2) * h2 +
      ((D.c : ℚ) * (2 * (((D.q : ℚ) + 1) / 4) / D.q - 1 / 2)) * h3
    field_simp
    ring

/-- **Pizer's order is maximal.** -/
theorem isMaximalOrder_O2 [Fact p.Prime] : IsMaximalOrder (O2 D) := by
  refine ⟨isOrder_O2 D, fun Λ hΛ hle => le_antisymm (fun x hx => ?_) hle⟩
  have hint : ∀ y ∈ Λ, (∃ n : ℤ, 2 * y.re = n) ∧ ∃ n : ℤ, nrd y = n := fun y hy =>
    RH.CdBalance.trd_nrd_int_gen y (RH.MaximalLam1.isIntegral_of_isOrder_vendored hΛ hy)
  have hb : ∀ a b u v : ℤ, comb D a b u v ∈ Λ := fun a b u v => hle (comb_mem D a b u v)
  obtain ⟨-, N, hN⟩ := hint x hx
  obtain ⟨⟨n0, h0⟩, -⟩ := hint _ (hΛ.mul_mem hx (hb 1 0 0 0))
  obtain ⟨⟨n1, h1⟩, -⟩ := hint _ (hΛ.mul_mem hx (hb 0 1 0 0))
  obtain ⟨⟨n2, h2⟩, -⟩ := hint _ (hΛ.mul_mem hx (hb 0 0 1 0))
  obtain ⟨⟨n3, h3⟩, -⟩ := hint _ (hΛ.mul_mem hx (hb 0 0 0 1))
  have hix := dual D x n0 n1 n2 n3 h0 h1 h2 h3
  have hn : ((normO D (2 * n1 - n3) (2 * n0 - D.q * n2 + D.c * n3) (-D.q * n1 + 2 * D.s * n3)
      ((2 * D.s - 1) * n2 - n0 + D.c * n1 - D.c * n3) : ℤ) : ℚ) = ((p * N : ℤ) : ℚ) := by
    rw [← nrd_comb, ← hix]
    push_cast
    rw [← hN]
    simp [nrd, iQ]
    ring
  have hdvd : (p : ℤ) ∣ normO D (2 * n1 - n3) (2 * n0 - D.q * n2 + D.c * n3) (-D.q * n1 + 2 * D.s * n3)
      ((2 * D.s - 1) * n2 - n0 + D.c * n1 - D.c * n3) := ⟨N, by exact_mod_cast hn⟩
  obtain ⟨z, hz, hzeq⟩ := prime_dvd_norm D _ _ _ _ hdvd
  rw [← hix] at hzeq
  rw [iQ_cancel D hzeq]
  exact hz

/-! ## 4. The residue map -/

/-- Twice `q` times a coordinate, as an integer. -/
def qtwice (y : ℚ) : ℤ := (2 * D.q * y).num

theorem qtwice_cast {y : ℚ} (h : ∃ k : ℤ, 2 * D.q * y = k) : (qtwice D y : ℚ) = 2 * D.q * y := by
  obtain ⟨k, hk⟩ := h
  rw [qtwice, hk, Rat.num_intCast]

/-- `O` as a subring. -/
def O2r [Fact p.Prime] : Subring (Alg p D.q) where
  carrier := {x | memO D x}
  mul_mem' hx hy := (isOrder_O2 D).mul_mem hx hy
  one_mem' := (isOrder_O2 D).one_mem
  add_mem' hx hy := (O2 D).add_mem hx hy
  zero_mem' := (O2 D).zero_mem
  neg_mem' hx := (O2 D).neg_mem hx

theorem coords2 {x : Alg p D.q} (hx : memO D x) : (∃ k : ℤ, 2 * x.re = k) ∧ (∃ k : ℤ, 2 * x.imI = k) ∧
    (∃ k : ℤ, 2 * D.q * x.imJ = k) ∧ ∃ k : ℤ, 2 * D.q * x.imK = k := by
  have hq := q_ne D
  obtain ⟨a, b, u, v, rfl⟩ := hx
  refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩, ⟨D.q * a + 2 * u, ?_⟩, ⟨D.q * b + 2 * D.c * u + 2 * D.q * v, ?_⟩⟩ <;> simp <;>
    field_simp <;> ring

/-- `𝔽_p[√−q]`. -/
abbrev Res2 := QuadraticAlgebra (ZMod p) (-(D.q : ZMod p)) 0

/-- The residue: `re x + imJ x · √−q` mod `p`. -/
def redFun2 [Fact p.Prime] (x : Alg p D.q) : Res2 D :=
  ⟨(twice x.re : ZMod p) * (2 : ZMod p)⁻¹, (qtwice D x.imJ : ZMod p) * ((2 : ZMod p)⁻¹ * (D.q : ZMod p)⁻¹)⟩

/-- **The residue map** `O → 𝔽_p[√−q]`, a ring map. -/
def resid2 [Fact p.Prime] : O2r D →+* Res2 D where
  toFun x := redFun2 D x
  map_one' := by
    have h1 : twice (1 : Alg p D.q).re = 2 := by simp [twice]
    have h2 : qtwice D (1 : Alg p D.q).imJ = 0 := by simp [qtwice]
    ext
    · simp only [redFun2, OneMemClass.coe_one, h1]; push_cast; rw [mul_inv_cancel₀ (two_ne D)]; rfl
    · simp only [redFun2, OneMemClass.coe_one, h2]; simp; rfl
  map_mul' x y := by
    obtain ⟨hx0, hx1, hx2, hx3⟩ := coords2 D x.2
    obtain ⟨hy0, hy1, hy2, hy3⟩ := coords2 D y.2
    obtain ⟨hz0, -, hz2, -⟩ := coords2 D (x * y).2
    have hxy : ((x * y : O2r D) : Alg p D.q) = (x : Alg p D.q) * y := rfl
    rw [hxy] at hz0 hz2
    have hq := q_ne D
    set X := (x : Alg p D.q)
    set Y := (y : Alg p D.q)
    have r0 : (2 * D.q * twice (X * Y).re : ℤ) = D.q * twice X.re * twice Y.re - qtwice D X.imJ * qtwice D Y.imJ -
        p * (D.q * twice X.imI * twice Y.imI + qtwice D X.imK * qtwice D Y.imK) := by
      have : (2 * D.q * twice (X * Y).re : ℚ) = D.q * twice X.re * twice Y.re - qtwice D X.imJ * qtwice D Y.imJ -
          p * (D.q * twice X.imI * twice Y.imI + qtwice D X.imK * qtwice D Y.imK) := by
        rw [twice_cast hz0, twice_cast hx0, twice_cast hx1, qtwice_cast D hx2, qtwice_cast D hx3, twice_cast hy0,
          twice_cast hy1, qtwice_cast D hy2, qtwice_cast D hy3]
        simp [re_mul]
        ring
      exact_mod_cast this
    have r1 : (2 * qtwice D (X * Y).imJ : ℤ) = twice X.re * qtwice D Y.imJ + qtwice D X.imJ * twice Y.re -
        p * (twice X.imI * qtwice D Y.imK - qtwice D X.imK * twice Y.imI) := by
      have : (2 * qtwice D (X * Y).imJ : ℚ) = twice X.re * qtwice D Y.imJ + qtwice D X.imJ * twice Y.re -
          p * (twice X.imI * qtwice D Y.imK - qtwice D X.imK * twice Y.imI) := by
        rw [qtwice_cast D hz2, twice_cast hx0, twice_cast hx1, qtwice_cast D hx2, qtwice_cast D hx3, twice_cast hy0,
          twice_cast hy1, qtwice_cast D hy2, qtwice_cast D hy3]
        simp [imJ_mul]
        ring
      exact_mod_cast this
    have s0 := congrArg (Int.cast : ℤ → ZMod p) r0
    have s1 := congrArg (Int.cast : ℤ → ZMod p) r1
    push_cast at s0 s1
    rw [ZMod.natCast_self, zero_mul, sub_zero] at s0 s1
    have t2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (two_ne D)
    have tq : (D.q : ZMod p) * (D.q : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (q_ne_zmod D)
    show redFun2 D (X * Y) = redFun2 D X * redFun2 D Y
    set h2 := (2 : ZMod p)⁻¹
    set hq' := (D.q : ZMod p)⁻¹
    set R := (twice (X * Y).re : ZMod p)
    set C := (qtwice D (X * Y).imJ : ZMod p)
    ext
    · simp only [redFun2, QuadraticAlgebra.re_mul]
      linear_combination (D.q : ZMod p) * h2 ^ 2 * hq' ^ 2 * s0 - R * h2 * t2 +
        (-2 * R * h2 ^ 2 * ((D.q : ZMod p) * hq' + 1) +
          (twice X.re : ZMod p) * (twice Y.re : ZMod p) * h2 ^ 2 * ((D.q : ZMod p) * hq' + 1)) * tq
    · simp only [redFun2, QuadraticAlgebra.im_mul]
      linear_combination h2 ^ 2 * hq' * s1 - C * h2 * hq' * t2
  map_zero' := by
    ext <;> simp [redFun2, twice, qtwice]
  map_add' x y := by
    obtain ⟨hx0, -, hx2, -⟩ := coords2 D x.2
    obtain ⟨hy0, -, hy2, -⟩ := coords2 D y.2
    obtain ⟨hz0, -, hz2, -⟩ := coords2 D (x + y).2
    have hxy : ((x + y : O2r D) : Alg p D.q) = (x : Alg p D.q) + y := rfl
    rw [hxy] at hz0 hz2
    have r0 : twice ((x : Alg p D.q) + y).re = twice (x : Alg p D.q).re + twice (y : Alg p D.q).re := by
      have : (twice ((x : Alg p D.q) + y).re : ℚ) = twice (x : Alg p D.q).re + twice (y : Alg p D.q).re := by
        rw [twice_cast hz0, twice_cast hx0, twice_cast hy0]; simp; ring
      exact_mod_cast this
    have r1 : qtwice D ((x : Alg p D.q) + y).imJ = qtwice D (x : Alg p D.q).imJ + qtwice D (y : Alg p D.q).imJ := by
      have : (qtwice D ((x : Alg p D.q) + y).imJ : ℚ) =
          qtwice D (x : Alg p D.q).imJ + qtwice D (y : Alg p D.q).imJ := by
        rw [qtwice_cast D hz2, qtwice_cast D hx2, qtwice_cast D hy2]; simp; ring
      exact_mod_cast this
    show redFun2 D ((x : Alg p D.q) + y) = redFun2 D x + redFun2 D y
    ext
    · simp only [redFun2, QuadraticAlgebra.re_add, r0]; push_cast; ring
    · simp only [redFun2, QuadraticAlgebra.im_add, r1]; push_cast; ring

theorem resid2_apply [Fact p.Prime] (x : O2r D) : resid2 D x = redFun2 D x := rfl

theorem twice_comb (a b u v : ℤ) : twice (comb D a b u v).re = a := by
  apply Rat.intCast_injective
  rw [twice_cast ⟨a, by rw [comb_re]; ring⟩, comb_re]
  ring

theorem qtwice_comb (a b u v : ℤ) : qtwice D (comb D a b u v).imJ = D.q * a + 2 * u := by
  have hq := q_ne D
  have key : 2 * (D.q : ℚ) * (comb D a b u v).imJ = ((D.q * a + 2 * u : ℤ) : ℚ) := by
    rw [comb_imJ]; push_cast; field_simp
  apply Rat.intCast_injective
  rw [qtwice_cast D ⟨_, key⟩, key]

/-- **The residue field is all of `𝔽_{p²}`.** -/
theorem resid2_surjective [Fact p.Prime] : Function.Surjective (resid2 D) := by
  intro w
  refine ⟨⟨comb D (2 * (w.re.val : ℤ)) 0 (D.q * ((w.im.val : ℤ) - (w.re.val : ℤ))) 0, comb_mem D _ _ _ _⟩, ?_⟩
  rw [resid2_apply]
  show redFun2 D (comb D _ _ _ _) = w
  have t2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (two_ne D)
  have tq : (D.q : ZMod p) * (D.q : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (q_ne_zmod D)
  ext
  · simp only [redFun2, twice_comb]; push_cast; rw [ZMod.natCast_zmod_val]; linear_combination w.re * t2
  · simp only [redFun2, qtwice_comb]; push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    linear_combination w.im * ((D.q : ZMod p) * (D.q : ZMod p)⁻¹) * t2 + w.im * tq

/-- The kernel's traces are in `pℤ`. -/
theorem hker2 [Fact p.Prime] (y : O2r D) (h : resid2 D y = 0) : ∃ k : ℤ, 2 * (y : Alg p D.q).re = p * k := by
  have h0 := congrArg QuadraticAlgebra.re h
  rw [resid2_apply] at h0
  simp only [redFun2, QuadraticAlgebra.re_zero] at h0
  have hinv : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero (two_ne D)
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((mul_eq_zero.1 h0).resolve_right hinv)
  refine ⟨k, ?_⟩
  rw [← twice_cast (coords2 D y.2).1, hk]
  push_cast
  ring

theorem htr2 [Fact p.Prime] : ∀ x ∈ O2r D, ∃ k : ℤ, 2 * x.re = k := fun _ hx => (coords2 D hx).1

theorem hnrd2 [Fact p.Prime] : ∀ x ∈ O2r D, ∃ n : ℤ, x * star x = n := by
  rintro x ⟨a, b, u, v, rfl⟩
  have hq := q_ne D
  refine ⟨normO D a b u v, ?_⟩
  ext
  · rw [QuaternionAlgebra.re_intCast]; simp [normO]; push_cast; rw [s_eq D, t_eq D]; field_simp; ring
  · rw [QuaternionAlgebra.imI_intCast]; simp; ring
  · rw [QuaternionAlgebra.imJ_intCast]; simp; field_simp; ring
  · rw [QuaternionAlgebra.imK_intCast]; simp; field_simp; ring

/-- **The sheet swap is Frobenius at `p`**: `ρ(x̄) = ρ(x)^p` on Pizer's order. -/
theorem pizer_star [Fact p.Prime] (x : O2r D) : resid2 D (starO (O2r D) (htr2 D) x) = resid2 D x ^ p := by
  haveI : Fact (∀ r : ZMod p, r ^ 2 ≠ -(D.q : ZMod p) + 0 * r) := ⟨D.hns⟩
  haveI : CharP (Res2 D) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (Res2 D)).injective p
  exact star_frobenius p (O2r D) (htr2 D) (hnrd2 D) (resid2 D) (hker2 D) x

/-- **Atkin–Lehner is Frobenius at `p`**: for `i` with `i² = −p`, `i x = y i` with `ρ y = ρ(x)^p`. -/
theorem pizer_atkinLehner [Fact p.Prime] (x : O2r D) :
    ∃ y : O2r D, iQ D * x = y * iQ D ∧ resid2 D y = resid2 D x ^ p := by
  obtain ⟨a, b, u, v, hx⟩ := x.2
  have hq := q_ne D
  refine ⟨⟨comb D a b (-D.q * a - u) (D.c * a - b - v), comb_mem D _ _ _ _⟩, ?_, ?_⟩
  · show iQ D * (x : Alg p D.q) = _ * iQ D
    rw [hx]
    ext <;> simp [iQ] <;> field_simp <;> ring
  · rw [← pizer_star D x, resid2_apply, resid2_apply]
    have e0 : (comb D a b (-D.q * a - u) (D.c * a - b - v)).re = (starO (O2r D) (htr2 D) x : Alg p D.q).re := by
      simp only [starO]; rw [hx]; simp
    have e1 : (comb D a b (-D.q * a - u) (D.c * a - b - v)).imJ = (starO (O2r D) (htr2 D) x : Alg p D.q).imJ := by
      simp only [starO]; rw [hx]; simp; field_simp; ring
    simp only [redFun2, e0, e1]

/-- **The kernel of the residue map is the prime `iO`, the elements of norm divisible by `p`.** -/
theorem ker_resid2 [Fact p.Prime] (y : O2r D) :
    (resid2 D y = 0 ↔ ∃ k : ℤ, nrd (y : Alg p D.q) = p * k) ∧
      (resid2 D y = 0 ↔ ∃ z ∈ O2 D, (y : Alg p D.q) = iQ D * z) := by
  obtain ⟨a, b, u, v, hy⟩ := y.2
  have hzero : resid2 D y = 0 ↔ (p : ℤ) ∣ a ∧ (p : ℤ) ∣ u := by
    rw [resid2_apply]
    show redFun2 D (y : Alg p D.q) = 0 ↔ _
    rw [hy]
    have t2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (two_ne D)
    have hinv2 : (2 : ZMod p)⁻¹ ≠ 0 := inv_ne_zero (two_ne D)
    have hinv : (2 : ZMod p)⁻¹ * (D.q : ZMod p)⁻¹ ≠ 0 := mul_ne_zero hinv2 (inv_ne_zero (q_ne_zmod D))
    constructor
    · intro h
      have hr := congrArg QuadraticAlgebra.re h
      have hi := congrArg QuadraticAlgebra.im h
      simp only [redFun2, twice_comb, qtwice_comb, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] at hr hi
      have ha := (mul_eq_zero.1 hr).resolve_right hinv2
      have hc := (mul_eq_zero.1 hi).resolve_right hinv
      refine ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ha, ?_⟩
      push_cast at ha hc
      rw [ha, mul_zero, zero_add] at hc
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((mul_eq_zero.1 hc).resolve_left (two_ne D))
    · rintro ⟨⟨a', rfl⟩, ⟨u', rfl⟩⟩
      ext <;> simp only [redFun2, twice_comb, qtwice_comb, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] <;>
        push_cast <;> rw [ZMod.natCast_self] <;> ring
  have hnorm : (∃ k : ℤ, nrd (y : Alg p D.q) = p * k) ↔ (p : ℤ) ∣ a ∧ (p : ℤ) ∣ u := by
    rw [hy, nrd_comb]
    constructor
    · rintro ⟨k, hk⟩
      have hk' : normO D a b u v = p * k := by exact_mod_cast hk
      have e := norm_four D a b u v
      apply dvd_of_sq D a u
      have : D.q * a ^ 2 + (D.q * a + 2 * u) ^ 2 =
          p * (4 * D.q * k - (D.q * b ^ 2 + (D.q * b + 2 * D.c * u + 2 * D.q * v) ^ 2)) := by
        rw [hk'] at e; linear_combination (-1 : ℤ) * e
      rw [this]; push_cast; rw [ZMod.natCast_self, zero_mul]
    · rintro ⟨⟨a', rfl⟩, ⟨u', rfl⟩⟩
      refine ⟨D.s * p * a' ^ 2 + p * a' * u' + D.t * p * u' ^ 2 + D.s * b ^ 2 + D.q * v ^ 2 + b * D.c * p * u' +
        D.q * b * v + 2 * D.c * p * u' * v, ?_⟩
      simp only [normO]; push_cast; ring
  refine ⟨hzero.trans hnorm.symm, hzero.trans ⟨?_, ?_⟩⟩
  · rintro ⟨⟨a', rfl⟩, ⟨u', rfl⟩⟩
    exact ⟨_, comb_mem D _ _ _ _, by rw [hy]; exact mul_iQ D a' b u' v⟩
  · rintro ⟨z, ⟨a2, b2, u2, v2, rfl⟩, hz⟩
    rw [hy] at hz
    have hq := q_ne D
    have hR : (comb D a b u v).re = (iQ D * comb D a2 b2 u2 v2).re := congrArg _ hz
    have hJ : (comb D a b u v).imJ = (iQ D * comb D a2 b2 u2 v2).imJ := congrArg _ hz
    simp only [iQ, re_mul, imJ_mul, comb_re, comb_imI, comb_imJ, comb_imK] at hR hJ
    have ea : (a : ℚ) = ((p * (-b2) : ℤ) : ℚ) := by push_cast; linear_combination 2 * hR
    have eu : (u : ℚ) = ((p * (-D.c * u2 - D.q * v2) : ℤ) : ℚ) := by
      push_cast
      linear_combination (norm := skip) (D.q : ℚ) * hJ - ((D.q : ℚ) / 2) * ea
      push_cast
      field_simp
      ring
    exact ⟨⟨-b2, by exact_mod_cast ea⟩, ⟨_, by exact_mod_cast eu⟩⟩

/-! ## 5. The data exist at every prime `p ≡ 1 mod 4` -/

/-- **Pizer's data exist at every prime `p ≡ 1 mod 4`.** Take a non-square `n` mod `p` and, by Dirichlet's theorem, a prime
`q ≡ 3 mod 4` with `q ≡ n mod p`. Then `−q` is not a square mod `p` (`−1` is), so by reciprocity `p` is not a square mod
`q`; neither is `−1`, so `−p` is, and `c = √−p / p` gives `q ∣ pc² + 1`. -/
theorem exists_data (p : ℕ) [hpf : Fact p.Prime] (hp4 : p % 4 = 1) : Nonempty (Data p) := by
  have hp := hpf.out
  have hp2 : p ≠ 2 := by omega
  -- a non-square mod p
  obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hn0 : n ≠ 0 := by rintro rfl; exact hn ⟨0, by simp⟩
  -- a prime q ≡ 3 mod 4, q ≡ n mod p
  have co4p : Nat.Coprime 4 p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    have := hp.two_le
    interval_cases p <;> omega
  obtain ⟨a, ha4, hap⟩ := Nat.chineseRemainder co4p 3 n.val
  have ha4' : a % 4 = 3 := ha4
  have hacop : a.Coprime (4 * p) := by
    apply Nat.Coprime.mul_right
    · have h2 : a.Coprime 2 := by rw [Nat.coprime_two_right]; exact Nat.odd_iff.2 (by omega)
      simpa using h2.pow_right 2
    · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hd
      apply hn0
      have : (a : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p a).2 hd
      rw [(ZMod.natCast_eq_natCast_iff a n.val p).2 hap, ZMod.natCast_zmod_val] at this
      exact this
  obtain ⟨q, -, hq, hqa⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (by omega : 4 * p ≠ 0) hacop
  haveI : Fact q.Prime := ⟨hq⟩
  have hq4 : q % 4 = 3 := by
    have := Nat.ModEq.of_mul_right p hqa
    unfold Nat.ModEq at this
    omega
  have hqn : (q : ZMod p) = n := by
    have := Nat.ModEq.of_mul_left 4 hqa
    rw [(ZMod.natCast_eq_natCast_iff q a p).2 this, (ZMod.natCast_eq_natCast_iff a n.val p).2 hap,
      ZMod.natCast_zmod_val]
  have hq2 : q ≠ 2 := by omega
  have hqp : q ≠ p := by omega
  -- −q is not a square mod p
  obtain ⟨i, hi⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 (by omega)
  have hns : ∀ r : ZMod p, r ^ 2 ≠ -((q : ℤ) : ZMod p) + 0 * r := by
    intro r hr
    apply hn
    refine ⟨i * r, ?_⟩
    rw [← hqn]
    push_cast at hr
    linear_combination hr + r ^ 2 * hi
  -- p is not a square mod q, −1 is not, so −p is
  have hpq : ¬IsSquare (p : ZMod q) := by
    rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 hq2, hqn]
    exact hn
  have hm1 : ¬IsSquare (-1 : ZMod q) := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff (ZMod q) q] at h
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 h)
  have hsq : IsSquare (((-1 * p : ℤ)) : ZMod q) := by
    have h1 : legendreSym q (-1) = -1 := (legendreSym.eq_neg_one_iff q).2 (by exact_mod_cast hm1)
    have h2 : legendreSym q (p : ℤ) = -1 := (legendreSym.eq_neg_one_iff q).2 (by exact_mod_cast hpq)
    have h3 : legendreSym q (-1 * p : ℤ) = 1 := by rw [legendreSym.mul, h1, h2]; norm_num
    exact (legendreSym.eq_one_iff q (by push_cast; rw [neg_one_mul]; exact neg_ne_zero.2 hp0)).1 h3
  obtain ⟨r, hr⟩ := hsq
  push_cast at hr
  set c : ℤ := ((r * (p : ZMod q)⁻¹).val : ℤ)
  have hc : ((p * c ^ 2 + 1 : ℤ) : ZMod q) = 0 := by
    simp only [c]
    push_cast
    rw [ZMod.natCast_zmod_val]
    field_simp
    linear_combination (-1 : ZMod q) * hr
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).1 hc
  exact ⟨⟨q, c, ((q + 1) / 4 : ℕ), t, by omega, by exact_mod_cast hq.pos, ht.symm, hp2, hns⟩⟩

/-! ## 6. Every prime -/

/-- **At every prime the sheet swap is Frobenius on a maximal order.** At 2 on the Hurwitz order (conjugation is `q ↦ q²`
modulo `1 + i`); at `p = 4m + 3` on `Λ₁`; at `p ≡ 1 mod 4` on Pizer's order. In the last two the order is maximal and the
residue map onto `𝔽_{p²}` carries conjugation to `z ↦ z^p`. -/
theorem frobenius_every_prime (p : ℕ) [Fact p.Prime] :
    (p = 2 ∧ IsMaximalOrder RH.CdBalance.hurwitzOrder ∧
      ∀ {a : DesertOctavian.V172.Q}, DesertOctavian.V172.IsHurwitz a →
        ∃ b, DesertOctavian.V172.IsHurwitz b ∧ star a = a ^ 2 + RH.FluxQuaternion.oneI * b) ∨
    (∃ (m : ℤ) (hpm : (p : ℤ) = 4 * m + 3), IsMaximalOrder (RH.Thesis.Ricci.CMOrders.Lam1 m) ∧
      Function.Surjective (resid hpm) ∧ ∀ x : O1 m, resid hpm (starO (O1 m) (htr m) x) = resid hpm x ^ p) ∨
    (∃ D : Data p, IsMaximalOrder (O2 D) ∧ Function.Surjective (resid2 D) ∧
      ∀ x : O2r D, resid2 D (starO (O2r D) (htr2 D) x) = resid2 D x ^ p) := by
  have hp : p.Prime := Fact.out
  rcases Nat.Prime.eq_two_or_odd hp with h2 | hodd
  · exact Or.inl ⟨h2, RH.CdBalance.isMaximalOrder_hurwitzOrder, fun ha => RH.FluxQuaternion.swap_frobenius ha⟩
  · by_cases h4 : p % 4 = 3
    · have hpm : (p : ℤ) = 4 * ((p / 4 : ℕ) : ℤ) + 3 := by push_cast; omega
      exact Or.inr (Or.inl ⟨_, hpm, maximal1 _ p hpm, resid_surjective hpm, family_star hpm⟩)
    · obtain ⟨D⟩ := exists_data p (by omega)
      exact Or.inr (Or.inr ⟨D, isMaximalOrder_O2 D, resid2_surjective D, pizer_star D⟩)

end RH.PizerOrder
