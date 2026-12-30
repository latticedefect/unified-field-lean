import Mathlib
import Vendor.Whole.Dec30.TwinPrime.HasseDavenport
import Vendor.Whole.Dec30.TwinPrime.OcticSums

/-!
# Anderson's method for the cubic Selberg sum

Tom, 2026-12-30: "Formalize Anderson. Build the Dixon–Anderson identity and P₃ = J·P₂ in Lean, then find Irr₃".

Notation: `𝔽_q`, `q ≡ 1 mod 8`, `χ` quadratic, `C` an octic character with `C² = χ̄₄`, `κ = C(−1) J₃(C)` with
`J₃(C) = Σ_{x + y + z = 1} C(x) C(y) C(z)`.

**Proved here** (standard axioms, printed in `Axioms.lean`):
* **Dixon–Anderson for every monic cubic** (`dixon_anderson`, `q` odd, `C ≠ 1`, `C³ ≠ 1`):
  `Σ_{β, γ} C(Res(f, X² + βX + γ)) = C(−1) J₃(C) · C(disc f) χ(disc f)`, with `Res` and `disc` written out (`res`, `disc3`).
  The three factorization types: split `f` by interpolation at its roots (`sum_quad_split`, `da_split`; a repeated root
  gives `0`, `sum_double`); `f = (X − a) h` by residues in `𝔽_{q²}` (`da_mixed`), where `Σ_{z} C(1 − Tr z) C(N z) = −J₃(C)`
  (`mixed_sum`); irreducible `f` by residues in `𝔽_{q³}` (`da_irred`), where `Σ_{Tr z = 1} C(N z) = J₃(C)` (`trNorm_cubic`).
  The last two use Hasse–Davenport (`RH.TwinPrime.HD.hasse_davenport`) through `gauss_param`, the Gauss sum of a fibre sum.
  The roots in the extensions are `θ, θ^q, θ^{q²}` (`cubic_roots`, `frob_fixed`), so `χ(disc f)` is the Stickelberger sign
  (`irred_disc_sq`, `mixed_disc`).
* **Dixon–Anderson for quadratics** (`da2`): `Σ_t C(t² + βt + γ) = C(−1) J(C, C) · C(disc) χ(disc)`.
* **The swap.** `C(−1) J₃(C) P₃(C χ) = Σ_g I(g)` (`P3_swap`), and for every monic quadratic `g`
  `I(g) = Σ_f χ(−f(0)) χ(f(1)) C(Res(f, g)) = C(−1) J(χ, χ, C, C) · (χC)(g(0) g(1)) · (Cχ)(disc g)` (`I4_eq`): four-point
  interpolation for split `g` (`sum_cubic_four`, `I4_split`), residues in `𝔽_{q²}` and `J_K = −J(χ, χ, C, C)` for irreducible
  `g` (`I4_irred`, `jacK_eq`), and `0` for `g` with a root at `0`, `1` or a double root (`I4_degen`).
* **Anderson's evaluation of `S₂`** (`S2_eq`): `S₂(α, α', Cχ) J(C, C) = J(α, α', C) J(αC, α'C)`.
* **Anderson's recursion** (`P3_eq_J_P2`, `anderson_P3`): for every `D` with `D⁴ = χ`, `P₃(D) = J(χ D², χ) · P₂(D)`, where
  `P_n(D) = Σ_{f monic, deg n} χ((−1)ⁿ f(0) f(1)) D(disc f)` and `χ D² = χ₄`, so `J(χ D², χ) = J(χ₄, χ) = J`.

**`Irr₃`**, now proved: `RH.TwinPrime.QuarticOctic.Irr3_eq`, with `selberg_cubic` (`SelbergNodes.lean`) and `Sel2_A`. The
hand derivation that found it: summing the recursion over both octic characters gives
`Sel₃/3 + 2 Irr₃ = J · Sel₂`, `Sel₂ = A`. The second relation is `Sel₃ = J · A + 4 J̄³`, equivalently
`Σ_f (N_F(f) − 1) χ(−f(0) f(1)) C(disc f) = 2 J̄³` (`N_F` the number of roots in `F`, the character of the standard
representation of `S₃` on Frobenius), so `Irr₃ = (A J − 2 J̄³)/3`. Its derivation (agent, 2026-12-30; each identity checked
numerically at `q = 17, 41`, and by the agent also at 73, 89, 97, 113): pair the three moving points with `0, 1, ∞`; the summand
is a product of `χ̄₄(μ(1 − μ))` over the three cross-ratios `u, v, s`; quotienting by the swap of moving and fixed points
gives `Sel₃ = J̄³ + X` with `X = Σ_{u, v, s} χ(D) L'(u) L'(v) L'(s)`, `D = (e₁ − e₃)² − 4(e₂ − 2e₃)`, `L'(u) = χ̄₄(u(1 − u))`;
the configurations with Frobenius swapping two pairs give `Ψ = −J̄³ − X'`, `X' = Σ_{u ∈ F, v ∈ 𝔽_{q²}} χ(D(u, v, v^q)) L'(u) L'(N v)`;
the swap-twisted configurations counted with two pairings give `X + X' = 2 J̄³`; and `Ψ = J · A` by this file's recursion with
the nodes `0, 1` replaced by `±√ν`. The fibre counts in the three quotient steps are argued, not yet written out.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime.Anderson

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `J₃(C) = Σ_{x, y} C(x) C(y) C(1 − x − y)`. -/
def J3 (C : MulChar F ℂ) : ℂ := ∑ x, ∑ y, C x * C y * C (1 - x - y)

/-- The value of `X² + βX + γ` at `t`. -/
def qv (β γ t : F) : F := t ^ 2 + β * t + γ

/-- **Dixon–Anderson, split case**: for distinct `a, b, c`,
`Σ_{β, γ} C(g(a) g(b) g(c)) = C((a − b)(a − c)) C((b − a)(b − c)) C((c − a)(c − b)) J₃(C)`. -/
theorem sum_quad_split (C : MulChar F ℂ) {a b c : F} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ β, ∑ γ, C (qv β γ a * qv β γ b * qv β γ c) =
      C ((a - b) * (a - c)) * C ((b - a) * (b - c)) * C ((c - a) * (c - b)) * J3 C := by
  have h1 : a - b ≠ 0 := sub_ne_zero.2 hab
  have h2 : a - c ≠ 0 := sub_ne_zero.2 hac
  have h3 : b - c ≠ 0 := sub_ne_zero.2 hbc
  have h1' : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have h2' : c - a ≠ 0 := sub_ne_zero.2 (Ne.symm hac)
  have h3' : c - b ≠ 0 := sub_ne_zero.2 (Ne.symm hbc)
  -- the change of variables `(x, y) ↦ (β, γ)`: `g(a) = (a − b)(a − c) x`, `g(b) = (b − a)(b − c) y`
  let u : F → F := fun x => (a - b) * (a - c) * x
  let v : F → F := fun y => (b - a) * (b - c) * y
  let βf : F × F → F := fun p => (u p.1 - v p.2 - a ^ 2 + b ^ 2) / (a - b)
  let γf : F × F → F := fun p => u p.1 - a ^ 2 - βf p * a
  let e : F × F ≃ F × F :=
    { toFun := fun p => (βf p, γf p)
      invFun := fun q => (qv q.1 q.2 a / ((a - b) * (a - c)), qv q.1 q.2 b / ((b - a) * (b - c)))
      left_inv := by
        rintro ⟨x, y⟩
        simp only [qv, βf, γf, u, v, Prod.mk.injEq]
        constructor <;> field_simp <;> ring
      right_inv := by
        rintro ⟨β, γ⟩
        simp only [qv, βf, γf, u, v, Prod.mk.injEq]
        constructor <;> field_simp <;> ring }
  have hval : ∀ p : F × F, qv (βf p) (γf p) a = u p.1 ∧ qv (βf p) (γf p) b = v p.2 ∧
      qv (βf p) (γf p) c = (c - a) * (c - b) * (1 - p.1 - p.2) := by
    rintro ⟨x, y⟩
    simp only [qv, βf, γf, u, v]
    refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩
  rw [← Fintype.sum_prod_type' (fun β γ => C (qv β γ a * qv β γ b * qv β γ c))]
  rw [← Fintype.sum_equiv e (fun p => C (qv (βf p) (γf p) a * qv (βf p) (γf p) b * qv (βf p) (γf p) c))
    (fun q => C (qv q.1 q.2 a * qv q.1 q.2 b * qv q.1 q.2 c)) (fun p => rfl)]
  rw [J3, mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  obtain ⟨ha, hb, hc⟩ := hval (x, y)
  simp only at ha hb hc
  rw [ha, hb, hc]
  simp only [u, v, map_mul]
  ring

/-! ## Gauss sums of fibre sums -/

/-- **The scaling lemma**: if `S(s) = Φ(s) S(1)` for `s ≠ 0` and `S(0) = 0`, then `Σ_s ψ(s) S(s) = g(Φ, ψ) S(1)`. -/
theorem sum_psi_scaling (ψ : AddChar F ℂ) (Φ : MulChar F ℂ) (S : F → ℂ) (h0 : S 0 = 0)
    (hs : ∀ s, s ≠ 0 → S s = Φ s * S 1) : ∑ s, ψ s * S s = gaussSum Φ ψ * S 1 := by
  rw [gaussSum, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : s = 0
  · subst h; simp [h0, MulChar.map_zero]
  · rw [hs s h]; ring

/-- A fibre sum invariant up to a nontrivial character under scaling vanishes on the zero fibre. -/
theorem eq_zero_of_scaling {Φ : MulChar F ℂ} (hΦ : Φ ≠ 1) {T : ℂ} (hT : ∀ t : F, t ≠ 0 → T = Φ t * T) : T = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : Fˣ, Φ u ≠ 1 := by
    by_contra h
    push Not at h
    apply hΦ
    ext u
    rw [h u, MulChar.one_apply_coe]
  set t : F := (u : F) with htdef
  have ht : Φ t ≠ 1 := hu
  have ht0 : t ≠ 0 := u.ne_zero
  have := hT t ht0
  have h1 : (1 - Φ t) * T = 0 := by linear_combination this
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Ne.symm ht))

/-- **`g(C)³ = g(C³) J₃(C)`** for `C³ ≠ 1`. -/
theorem gauss_cube (ψ : AddChar F ℂ) (C : MulChar F ℂ) (hC3 : C ^ 3 ≠ 1) :
    gaussSum C ψ ^ 3 = gaussSum (C ^ 3) ψ * J3 C := by
  -- the fibre sum `S(s) = Σ_{x + y + z = s} C(x) C(y) C(z)`
  let S : F → ℂ := fun s => ∑ x, ∑ y, C x * C y * C (s - x - y)
  have hS1 : S 1 = J3 C := rfl
  have hscale : ∀ s, s ≠ 0 → S s = (C ^ 3) s * S 1 := by
    intro s hs
    have he : Function.Bijective fun x : F => s * x :=
      Finite.injective_iff_bijective.1 fun a b h => mul_left_cancel₀ hs h
    simp only [S]
    rw [← Fintype.sum_bijective _ he (fun x => ∑ y, C (s * x) * C y * C (s - s * x - y))
      (fun x => ∑ y, C x * C y * C (s - x - y)) fun _ => rfl, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_bijective _ he (fun y => C (s * x) * C (s * y) * C (s - s * x - s * y))
      (fun y => C (s * x) * C y * C (s - s * x - y)) fun _ => rfl, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [show s - s * x - s * y = s * (1 - x - y) by ring, map_mul, map_mul, map_mul,
      MulChar.pow_apply' _ (by norm_num : (3 : ℕ) ≠ 0)]
    ring
  have hS0 : S 0 = 0 := by
    apply eq_zero_of_scaling hC3
    intro t ht
    have he : Function.Bijective fun x : F => t * x :=
      Finite.injective_iff_bijective.1 fun a b h => mul_left_cancel₀ ht h
    have step1 : S 0 = ∑ x, ∑ y, C (t * x) * C (t * y) * C (0 - t * x - t * y) := by
      simp only [S]
      rw [← Fintype.sum_bijective _ he (fun x => ∑ y, C (t * x) * C y * C (0 - t * x - y))
        (fun x => ∑ y, C x * C y * C (0 - x - y)) fun _ => rfl]
      refine sum_congr rfl fun x _ => ?_
      exact (Fintype.sum_bijective _ he (fun y => C (t * x) * C (t * y) * C (0 - t * x - t * y))
        (fun y => C (t * x) * C y * C (0 - t * x - y)) fun _ => rfl).symm
    conv_lhs => rw [step1]
    show _ = (C ^ 3) t * ∑ x, ∑ y, C x * C y * C (0 - x - y)
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [show (0 : F) - t * x - t * y = t * (0 - x - y) by ring, map_mul, map_mul, map_mul,
      MulChar.pow_apply' _ (by norm_num : (3 : ℕ) ≠ 0)]
    ring
  -- `g(C)³ = Σ_s ψ(s) S(s)`
  have hg3 : gaussSum C ψ ^ 3 = ∑ s, ψ s * S s := by
    have expand : gaussSum C ψ ^ 3 = ∑ x, ∑ y, ∑ z, (C x * ψ x) * (C y * ψ y) * (C z * ψ z) := by
      rw [pow_succ, pow_two, gaussSum, Finset.sum_mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
    have rhs : ∑ s, ψ s * S s = ∑ x, ∑ y, ∑ s, ψ s * (C x * C y * C (s - x - y)) := by
      simp only [S, mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun x _ => Finset.sum_comm
    rw [expand, rhs]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    symm
    refine Fintype.sum_equiv (Equiv.subRight (x + y)) _ _ (fun s => ?_)
    simp only [Equiv.subRight_apply]
    have hψ : ψ s = ψ x * ψ y * ψ (s - (x + y)) := by
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]; ring_nf
    rw [hψ, show s - x - y = s - (x + y) by ring]
    ring
  rw [hg3, sum_psi_scaling ψ (C ^ 3) S hS0 hscale, hS1]

/-! ## Trace-one norm sums over an extension -/

section Ext

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra F E]

/-- The trace-`s` norm sum `Σ_{Tr z = s} C(N z)`. -/
def trNorm (C : MulChar F ℂ) (s : F) : ℂ :=
  ∑ z ∈ (univ : Finset E).filter (fun z => Algebra.trace F E z = s), C (Algebra.norm F z)

theorem trNorm_scale (C : MulChar F ℂ) {s : F} (hs : s ≠ 0) :
    trNorm (E := E) C s = (C ^ Module.finrank F E) s * trNorm (E := E) C 1 := by
  classical
  unfold trNorm
  rw [mul_sum]
  symm
  refine Finset.sum_bij (fun z _ => algebraMap F E s * z) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [← Algebra.smul_def, map_smul, hz, smul_eq_mul, mul_one]
  · intro z _ w _ h
    exact mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap F E).injective).2 hs) h
  · intro w hw
    refine ⟨(algebraMap F E s)⁻¹ * w, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hw ⊢
      rw [← map_inv₀, ← Algebra.smul_def, map_smul, hw, smul_eq_mul, inv_mul_cancel₀ hs]
    · rw [← mul_assoc, mul_inv_cancel₀ ((map_ne_zero_iff _ (algebraMap F E).injective).2 hs), one_mul]
  · intro z _
    rw [map_mul, Algebra.norm_algebraMap, map_mul, MulChar.pow_apply' _ Module.finrank_pos.ne', map_pow]

theorem trNorm_zero (C : MulChar F ℂ) (hC : C ^ Module.finrank F E ≠ 1) : trNorm (E := E) C 0 = 0 := by
  classical
  apply eq_zero_of_scaling hC
  intro t ht
  unfold trNorm
  rw [mul_sum]
  symm
  refine Finset.sum_bij (fun z _ => algebraMap F E t * z) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rw [← Algebra.smul_def, map_smul, hz, smul_zero]
  · intro z _ w _ h
    exact mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap F E).injective).2 ht) h
  · intro w hw
    refine ⟨(algebraMap F E t)⁻¹ * w, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hw ⊢
      rw [← map_inv₀, ← Algebra.smul_def, map_smul, hw, smul_zero]
    · rw [← mul_assoc, mul_inv_cancel₀ ((map_ne_zero_iff _ (algebraMap F E).injective).2 ht), one_mul]
  · intro z _
    rw [map_mul, Algebra.norm_algebraMap, map_mul, MulChar.pow_apply' _ Module.finrank_pos.ne', map_pow]

/-- **`g_E(C ∘ N) = g(Cⁿ) · Σ_{Tr z = 1} C(N z)`** for `Cⁿ ≠ 1`, `n = [E : F]`. -/
theorem gaussE_eq (ψ : AddChar F ℂ) (C : MulChar F ℂ) (hC : C ^ Module.finrank F E ≠ 1) :
    ∑ z : E, C (Algebra.norm F z) * ψ (Algebra.trace F E z) =
      gaussSum (C ^ Module.finrank F E) ψ * trNorm (E := E) C 1 := by
  rw [← sum_psi_scaling ψ _ (trNorm (E := E) C) (trNorm_zero C hC) (fun s hs => trNorm_scale C hs)]
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun z : E => Algebra.trace F E z)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun s _ => ?_
  unfold trNorm
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [(mem_filter.1 hz).2]; ring

/-- **The irreducible-cubic case**: `Σ_{Tr z = 1} C(N z) = g(C)³ / g(C³) = J₃(C)` over `[E : F] = 3`. -/
theorem trNorm_cubic (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (C : MulChar F ℂ) (hC3 : C ^ 3 ≠ 1)
    (hg : gaussSum (C ^ 3) ψ ≠ 0) (h3 : Module.finrank F E = 3) : trNorm (E := E) C 1 = J3 C := by
  have hHD := RH.TwinPrime.HD.hasse_davenport C ψ hψ (E := E)
  rw [gaussE_eq ψ C (by rw [h3]; exact hC3), h3, gauss_cube ψ C hC3] at hHD
  have : gaussSum (C ^ 3) ψ * (trNorm (E := E) C 1 - J3 C) = 0 := by
    rw [mul_sub]; rw [hHD]; norm_num
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hg)

end Ext

/-! ## Gauss sums of fibre sums with a free coordinate -/

/-- **The fibre-sum Gauss relation.** For an `F`-module `W`, a linear form `T`, a character `φ` and `Φ : W → ℂ`
homogeneous of character `D` (`Φ(s • w) = D(s) Φ(w)`), with `φ D ≠ 1`:
`g(φ) · Σ_w Φ(w) ψ(T w) = g(φ D) · Σ_w φ(1 − T w) Φ(w)`. -/
theorem gauss_param {W : Type} [Fintype W] [AddCommGroup W] [Module F W] (ψ : AddChar F ℂ)
    (T : W →ₗ[F] F) (φ D : MulChar F ℂ) (Φ : W → ℂ) (hD : φ * D ≠ 1)
    (hΦ : ∀ s : F, s ≠ 0 → ∀ w, Φ (s • w) = D s * Φ w) :
    gaussSum φ ψ * ∑ w, Φ w * ψ (T w) = gaussSum (φ * D) ψ * ∑ w, φ (1 - T w) * Φ w := by
  let S : F → ℂ := fun s => ∑ w, φ (s - T w) * Φ w
  have hmul : ∀ t s : F, t ≠ 0 → S (t * s) = (φ * D) t * S s := by
    intro t s ht
    have he : Function.Bijective fun w : W => t • w :=
      ⟨fun a b h => smul_right_injective W ht h,
        fun w => ⟨t⁻¹ • w, by simp only [smul_smul, mul_inv_cancel₀ ht, one_smul]⟩⟩
    simp only [S]
    rw [← Fintype.sum_bijective _ he (fun w => φ (t * s - T (t • w)) * Φ (t • w))
      (fun w => φ (t * s - T w) * Φ w) fun _ => rfl, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [map_smul, smul_eq_mul, show t * s - t * T w = t * (s - T w) by ring, map_mul, hΦ t ht w,
      MulChar.mul_apply]
    ring
  have hscale : ∀ s, s ≠ 0 → S s = (φ * D) s * S 1 := fun s hs => by
    rw [← hmul s 1 hs, mul_one]
  have hS0 : S 0 = 0 := eq_zero_of_scaling hD fun t ht => by rw [← hmul t 0 ht, mul_zero]
  have hL : gaussSum φ ψ * ∑ w, Φ w * ψ (T w) = ∑ s, ψ s * S s := by
    simp only [S, gaussSum, sum_mul, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    refine Fintype.sum_equiv (Equiv.addRight (T w)) _ _ fun x => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, AddChar.map_add_eq_mul]
    ring
  rw [hL, sum_psi_scaling ψ _ S hS0 hscale]

/-- `J(φ₁, φ₂, φ₃) = Σ_{x + y + z = 1} φ₁(x) φ₂(y) φ₃(z)`. -/
def jac3 (φ₁ φ₂ φ₃ : MulChar F ℂ) : ℂ := ∑ x, ∑ y, φ₁ x * φ₂ y * φ₃ (1 - x - y)

theorem J3_eq_jac3 (C : MulChar F ℂ) : J3 C = jac3 C C C := rfl

/-- **`g(φ₁) g(φ₂) g(φ₃) = g(φ₃ φ₁ φ₂) J(φ₁, φ₂, φ₃)`** when `φ₃ φ₁ φ₂ ≠ 1`. -/
theorem gauss_jac3 (ψ : AddChar F ℂ) (φ₁ φ₂ φ₃ : MulChar F ℂ) (h : φ₃ * (φ₁ * φ₂) ≠ 1) :
    gaussSum φ₁ ψ * gaussSum φ₂ ψ * gaussSum φ₃ ψ = gaussSum (φ₃ * (φ₁ * φ₂)) ψ * jac3 φ₁ φ₂ φ₃ := by
  have key := gauss_param ψ (LinearMap.fst F F F + LinearMap.snd F F F) φ₃ (φ₁ * φ₂)
    (fun w => φ₁ w.1 * φ₂ w.2) h (fun s hs w => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, MulChar.mul_apply]; ring)
  have e1 : ∑ w : F × F, φ₁ w.1 * φ₂ w.2 * ψ ((LinearMap.fst F F F + LinearMap.snd F F F) w) =
      gaussSum φ₁ ψ * gaussSum φ₂ ψ := by
    rw [Fintype.sum_prod_type, gaussSum, gaussSum, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, AddChar.map_add_eq_mul]
    ring
  have e2 : ∑ w : F × F, φ₃ (1 - (LinearMap.fst F F F + LinearMap.snd F F F) w) * (φ₁ w.1 * φ₂ w.2) =
      jac3 φ₁ φ₂ φ₃ := by
    rw [Fintype.sum_prod_type, jac3]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, sub_add_eq_sub_sub]
    ring
  rw [e1, e2] at key
  linear_combination key

/-- **Dixon–Anderson, split case, three characters**: for distinct `a, b, c`,
`Σ_{β, γ} φ₁(g(a)) φ₂(g(b)) φ₃(g(c)) = φ₁((a − b)(a − c)) φ₂((b − a)(b − c)) φ₃((c − a)(c − b)) J(φ₁, φ₂, φ₃)`. -/
theorem sum_quad_split3 (φ₁ φ₂ φ₃ : MulChar F ℂ) {a b c : F} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ β, ∑ γ, φ₁ (qv β γ a) * φ₂ (qv β γ b) * φ₃ (qv β γ c) =
      φ₁ ((a - b) * (a - c)) * φ₂ ((b - a) * (b - c)) * φ₃ ((c - a) * (c - b)) * jac3 φ₁ φ₂ φ₃ := by
  have h1 : a - b ≠ 0 := sub_ne_zero.2 hab
  have h2 : a - c ≠ 0 := sub_ne_zero.2 hac
  have h3 : b - c ≠ 0 := sub_ne_zero.2 hbc
  have h1' : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have h2' : c - a ≠ 0 := sub_ne_zero.2 (Ne.symm hac)
  have h3' : c - b ≠ 0 := sub_ne_zero.2 (Ne.symm hbc)
  let u : F → F := fun x => (a - b) * (a - c) * x
  let v : F → F := fun y => (b - a) * (b - c) * y
  let βf : F × F → F := fun p => (u p.1 - v p.2 - a ^ 2 + b ^ 2) / (a - b)
  let γf : F × F → F := fun p => u p.1 - a ^ 2 - βf p * a
  let e : F × F ≃ F × F :=
    { toFun := fun p => (βf p, γf p)
      invFun := fun q => (qv q.1 q.2 a / ((a - b) * (a - c)), qv q.1 q.2 b / ((b - a) * (b - c)))
      left_inv := by
        rintro ⟨x, y⟩
        simp only [qv, βf, γf, u, v, Prod.mk.injEq]
        constructor <;> field_simp <;> ring
      right_inv := by
        rintro ⟨β, γ⟩
        simp only [qv, βf, γf, u, v, Prod.mk.injEq]
        constructor <;> field_simp <;> ring }
  have hval : ∀ p : F × F, qv (βf p) (γf p) a = u p.1 ∧ qv (βf p) (γf p) b = v p.2 ∧
      qv (βf p) (γf p) c = (c - a) * (c - b) * (1 - p.1 - p.2) := by
    rintro ⟨x, y⟩
    simp only [qv, βf, γf, u, v]
    refine ⟨by field_simp; ring, by field_simp; ring, by field_simp; ring⟩
  rw [← Fintype.sum_prod_type' (fun β γ => φ₁ (qv β γ a) * φ₂ (qv β γ b) * φ₃ (qv β γ c))]
  rw [← Fintype.sum_equiv e (fun p => φ₁ (qv (βf p) (γf p) a) * φ₂ (qv (βf p) (γf p) b) *
    φ₃ (qv (βf p) (γf p) c)) (fun q => φ₁ (qv q.1 q.2 a) * φ₂ (qv q.1 q.2 b) * φ₃ (qv q.1 q.2 c))
    (fun p => rfl)]
  rw [jac3, mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  obtain ⟨ha, hb, hc⟩ := hval (x, y)
  simp only at ha hb hc
  rw [ha, hb, hc]
  simp only [u, v, map_mul]
  ring

section Quad

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra F K]

/-- **Hasse–Davenport for `[K : F] = 2`**: `Σ_z C(N z) ψ(Tr z) = −g(C)²`. -/
theorem gauss_quad (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (C : MulChar F ℂ) (h2 : Module.finrank F K = 2) :
    ∑ z : K, C (Algebra.norm F z) * ψ (Algebra.trace F K z) = -gaussSum C ψ ^ 2 := by
  rw [RH.TwinPrime.HD.hasse_davenport C ψ hψ, h2]; ring

/-- **The trace-one norm sum over `[K : F] = 2`**: `Σ_{Tr z = 1} C(N z) = −J(C, C)`. -/
theorem trNorm_quad (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (C : MulChar F ℂ) (hC2 : C ^ 2 ≠ 1)
    (hg : gaussSum (C ^ 2) ψ ≠ 0) (h2 : Module.finrank F K = 2) :
    trNorm (E := K) C 1 = -jacobiSum C C := by
  have hHD := gauss_quad ψ hψ C h2 (K := K)
  rw [gaussE_eq ψ C (by rw [h2]; exact hC2), h2] at hHD
  have hJ := jacobiSum_mul_nontrivial (χ := C) (φ := C) (by rw [← sq]; exact hC2) ψ
  rw [← sq] at hJ
  have : gaussSum (C ^ 2) ψ * (trNorm (E := K) C 1 + jacobiSum C C) = 0 := by
    linear_combination hHD + hJ
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left hg)

/-- **The mixed case of Dixon–Anderson**: `Σ_{z ∈ K} C(1 − Tr z) C(N z) = −J₃(C)` over `[K : F] = 2`. -/
theorem mixed_sum (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (C : MulChar F ℂ) (hC3 : C ^ 3 ≠ 1)
    (hg : gaussSum (C ^ 3) ψ ≠ 0) (h2 : Module.finrank F K = 2) :
    ∑ z : K, C (1 - Algebra.trace F K z) * C (Algebra.norm F z) = -J3 C := by
  have h3 : C * C ^ 2 = C ^ 3 := (pow_succ' C 2).symm
  have key := gauss_param ψ (Algebra.trace F K) C (C ^ 2) (fun z => C (Algebra.norm F z))
    (by rw [h3]; exact hC3) (fun s hs z => by
      rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, h2, map_mul,
        MulChar.pow_apply' _ two_ne_zero, map_pow])
  rw [gauss_quad ψ hψ C h2, h3] at key
  have hc := gauss_cube ψ C hC3
  have : gaussSum (C ^ 3) ψ * (∑ z : K, C (1 - Algebra.trace F K z) * C (Algebra.norm F z) + J3 C) = 0 := by
    linear_combination -key - hc
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left hg)

end Quad

/-! ## Explicit cubics: resultant, discriminant, Vieta -/

/-- `Res(X³ + bX² + cX + d, X² + βX + γ)`: the cubic is `u η + v` modulo the quadratic, with
`u = β² − γ − bβ + c`, `v = βγ − bγ + d`, and the resultant is the norm `u² γ − β u v + v²`. -/
def res {R : Type} [CommRing R] (b c d β γ : R) : R :=
  (β ^ 2 - γ - b * β + c) ^ 2 * γ - β * (β ^ 2 - γ - b * β + c) * (β * γ - b * γ + d) +
    (β * γ - b * γ + d) ^ 2

/-- The discriminant of `X³ + bX² + cX + d`. -/
def disc3 {R : Type} [CommRing R] (b c d : R) : R :=
  b ^ 2 * c ^ 2 - 4 * c ^ 3 - 4 * b ^ 3 * d - 27 * d ^ 2 + 18 * b * c * d

theorem map_res {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (b c d β γ : R) :
    φ (res b c d β γ) = res (φ b) (φ c) (φ d) (φ β) (φ γ) := by
  simp only [res, map_add, map_sub, map_mul, map_pow]

theorem map_disc3 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (b c d : R) :
    φ (disc3 b c d) = disc3 (φ b) (φ c) (φ d) := by
  simp only [disc3, map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- The resultant at the roots: `Res(f, g) = g(r₁) g(r₂) g(r₃)`. -/
theorem res_vieta {R : Type} [CommRing R] (r₁ r₂ r₃ β γ : R) :
    res (-(r₁ + r₂ + r₃)) (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) (-(r₁ * r₂ * r₃)) β γ =
      (r₁ ^ 2 + β * r₁ + γ) * (r₂ ^ 2 + β * r₂ + γ) * (r₃ ^ 2 + β * r₃ + γ) := by
  unfold res; ring

theorem disc3_vieta {R : Type} [CommRing R] (r₁ r₂ r₃ : R) :
    disc3 (-(r₁ + r₂ + r₃)) (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) (-(r₁ * r₂ * r₃)) =
      ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
  unfold disc3; ring

theorem res_of_vieta {R : Type} [CommRing R] {b c d r₁ r₂ r₃ : R} (hb : b = -(r₁ + r₂ + r₃))
    (hc : c = r₁ * r₂ + r₁ * r₃ + r₂ * r₃) (hd : d = -(r₁ * r₂ * r₃)) (β γ : R) :
    res b c d β γ = (r₁ ^ 2 + β * r₁ + γ) * (r₂ ^ 2 + β * r₂ + γ) * (r₃ ^ 2 + β * r₃ + γ) := by
  subst hb hc hd; exact res_vieta r₁ r₂ r₃ β γ

theorem disc3_of_vieta {R : Type} [CommRing R] {b c d r₁ r₂ r₃ : R} (hb : b = -(r₁ + r₂ + r₃))
    (hc : c = r₁ * r₂ + r₁ * r₃ + r₂ * r₃) (hd : d = -(r₁ * r₂ * r₃)) :
    disc3 b c d = ((r₁ - r₂) * (r₁ - r₃) * (r₂ - r₃)) ^ 2 := by
  subst hb hc hd; exact disc3_vieta r₁ r₂ r₃

theorem res_qv (r₁ r₂ r₃ β γ : F) :
    res (-(r₁ + r₂ + r₃)) (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) (-(r₁ * r₂ * r₃)) β γ =
      qv β γ r₁ * qv β γ r₂ * qv β γ r₃ := res_vieta r₁ r₂ r₃ β γ

/-- **Vieta for a cubic with three distinct roots.** -/
theorem vieta3 {K : Type} [Field K] {b c d r₁ r₂ r₃ : K} (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃) (h₂₃ : r₂ ≠ r₃)
    (e₁ : r₁ ^ 3 + b * r₁ ^ 2 + c * r₁ + d = 0) (e₂ : r₂ ^ 3 + b * r₂ ^ 2 + c * r₂ + d = 0)
    (e₃ : r₃ ^ 3 + b * r₃ ^ 2 + c * r₃ + d = 0) :
    b = -(r₁ + r₂ + r₃) ∧ c = r₁ * r₂ + r₁ * r₃ + r₂ * r₃ ∧ d = -(r₁ * r₂ * r₃) := by
  have hA12 : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + b * (r₁ + r₂) + c = 0 := by
    have : (r₁ - r₂) * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + b * (r₁ + r₂) + c) = 0 := by
      linear_combination e₁ - e₂
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h₁₂)
  have hA13 : r₁ ^ 2 + r₁ * r₃ + r₃ ^ 2 + b * (r₁ + r₃) + c = 0 := by
    have : (r₁ - r₃) * (r₁ ^ 2 + r₁ * r₃ + r₃ ^ 2 + b * (r₁ + r₃) + c) = 0 := by
      linear_combination e₁ - e₃
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h₁₃)
  have hb : b = -(r₁ + r₂ + r₃) := by
    have : (r₂ - r₃) * (r₁ + r₂ + r₃ + b) = 0 := by linear_combination hA12 - hA13
    linear_combination (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h₂₃)
  have hc : c = r₁ * r₂ + r₁ * r₃ + r₂ * r₃ := by linear_combination hA12 - (r₁ + r₂) * hb
  exact ⟨hb, hc, by linear_combination e₁ - r₁ ^ 2 * hb - r₁ * hc⟩

/-- **Vieta for a quadratic with two distinct roots.** -/
theorem vieta2 {K : Type} [Field K] {s t r₁ r₂ : K} (h₁₂ : r₁ ≠ r₂)
    (e₁ : r₁ ^ 2 + s * r₁ + t = 0) (e₂ : r₂ ^ 2 + s * r₂ + t = 0) : s = -(r₁ + r₂) ∧ t = r₁ * r₂ := by
  have hs : s = -(r₁ + r₂) := by
    have : (r₁ - r₂) * (r₁ + r₂ + s) = 0 := by linear_combination e₁ - e₂
    linear_combination (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h₁₂)
  exact ⟨hs, by linear_combination e₁ - r₁ * hs⟩

/-! ## Frobenius -/

section Frob

variable {E : Type} [Field E] [Fintype E] [Algebra F E]

/-- An element fixed by `x ↦ x^q` lies in `F`. -/
theorem frob_fixed (x : E) (hx : x ^ Fintype.card F = x) : ∃ a : F, algebraMap F E a = x := by
  classical
  by_contra h
  push Not at h
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hP0 : (X ^ Fintype.card F - X : E[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero E hq
  have hdeg : (X ^ Fintype.card F - X : E[X]).natDegree = Fintype.card F :=
    FiniteField.X_pow_card_sub_X_natDegree_eq E hq
  let S : Finset E := insert x (univ.image (algebraMap F E))
  have hS : S ⊆ (X ^ Fintype.card F - X : E[X]).roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases mem_insert.1 hy with rfl | hy
    · exact hx
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hy
      rw [← map_pow, FiniteField.pow_card]
  have hcard : S.card = Fintype.card F + 1 := by
    rw [card_insert_of_notMem, card_image_of_injective _ (algebraMap F E).injective, card_univ]
    simpa using h
  have := (card_le_card hS).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  rw [hcard, hdeg] at this
  omega

/-- The Frobenius `F`-algebra map `x ↦ x^q`. -/
abbrev frob : E →ₐ[F] E := FiniteField.frobeniusAlgHom F E

theorem frob_apply (x : E) : frob (F := F) x = x ^ Fintype.card F := rfl

/-- `x^{q^n} = x` for `n = [E : F]`. -/
theorem pow_card_pow_finrank (x : E) : x ^ (Fintype.card F ^ Module.finrank F E) = x := by
  classical
  have h := FiniteField.pow_card x
  rwa [RH.TwinPrime.HD.card_E (F := F), Nat.card_eq_fintype_card] at h

/-- `N(x) = x · x^q · x^{q²}` over `[E : F] = 3`. -/
theorem norm_three (hE : Module.finrank F E = 3) (x : E) :
    algebraMap F E (Algebra.norm F x) = x * x ^ Fintype.card F * x ^ (Fintype.card F ^ 2) := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow, hE, Nat.card_eq_fintype_card]
  simp [prod_range_succ]

/-- `Tr(x) = x + x^q + x^{q²}` over `[E : F] = 3`. -/
theorem trace_three (hE : Module.finrank F E = 3) (x : E) :
    algebraMap F E (Algebra.trace F E x) = x + x ^ Fintype.card F + x ^ (Fintype.card F ^ 2) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hE, Nat.card_eq_fintype_card]
  simp [sum_range_succ]

/-- `N(x) = x · x^q` over `[E : F] = 2`. -/
theorem norm_two (hE : Module.finrank F E = 2) (x : E) :
    algebraMap F E (Algebra.norm F x) = x * x ^ Fintype.card F := by
  rw [FiniteField.algebraMap_norm_eq_prod_pow, hE, Nat.card_eq_fintype_card]
  simp [prod_range_succ]

/-- `Tr(x) = x + x^q` over `[E : F] = 2`. -/
theorem trace_two (hE : Module.finrank F E = 2) (x : E) :
    algebraMap F E (Algebra.trace F E x) = x + x ^ Fintype.card F := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow, hE, Nat.card_eq_fintype_card]
  simp [sum_range_succ]

/-- **The trace fibres have `|E|/q` elements**, given one trace-one element. -/
theorem card_trace_one {z₀ : E} (hz₀ : Algebra.trace F E z₀ = 1) :
    (univ.filter fun z : E => Algebra.trace F E z = 1).card * Fintype.card F = Fintype.card E := by
  classical
  have h1 : Fintype.card E = ∑ s : F, (univ.filter fun z : E => Algebra.trace F E z = s).card := by
    rw [← card_univ]; exact card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have h2 : ∀ s : F, (univ.filter fun z : E => Algebra.trace F E z = s).card =
      (univ.filter fun z : E => Algebra.trace F E z = 1).card := by
    intro s
    refine card_bij (fun z _ => z + (1 - s) • z₀) ?_ ?_ ?_
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      rw [map_add, map_smul, hz, hz₀, smul_eq_mul, mul_one]; ring
    · intro z _ w _ h; exact add_right_cancel h
    · intro w hw
      refine ⟨w - (1 - s) • z₀, ?_, by abel⟩
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      rw [map_sub, map_smul, hw, hz₀, smul_eq_mul, mul_one]; ring
  rw [h1, sum_congr rfl fun s _ => h2 s, sum_const, card_univ, smul_eq_mul, mul_comm]

end Frob

/-! ## Dixon–Anderson: the irreducible cubic -/

section Irred

variable {E : Type} [Field E] [Fintype E] [DecidableEq E] [Algebra F E]

/-- The roots of a cubic with a root `θ ∉ F` in `[E : F] = 3`: `θ, θ^q, θ^{q²}`, distinct, with Vieta. -/
theorem cubic_roots (hE : Module.finrank F E = 3) {θ : E} (hθ : ∀ a : F, algebraMap F E a ≠ θ)
    {b c d : F}
    (hf : θ ^ 3 + algebraMap F E b * θ ^ 2 + algebraMap F E c * θ + algebraMap F E d = 0) :
    θ ≠ θ ^ Fintype.card F ∧ θ ≠ θ ^ (Fintype.card F ^ 2) ∧
    θ ^ Fintype.card F ≠ θ ^ (Fintype.card F ^ 2) ∧
    algebraMap F E b = -(θ + θ ^ Fintype.card F + θ ^ (Fintype.card F ^ 2)) ∧
    algebraMap F E c = θ * θ ^ Fintype.card F + θ * θ ^ (Fintype.card F ^ 2) +
      θ ^ Fintype.card F * θ ^ (Fintype.card F ^ 2) ∧
    algebraMap F E d = -(θ * θ ^ Fintype.card F * θ ^ (Fintype.card F ^ 2)) := by
  set q := Fintype.card F with hq
  have hroot : ∀ x : E, x ^ 3 + algebraMap F E b * x ^ 2 + algebraMap F E c * x + algebraMap F E d = 0 →
      (x ^ q) ^ 3 + algebraMap F E b * (x ^ q) ^ 2 + algebraMap F E c * x ^ q + algebraMap F E d = 0 := by
    intro x hx
    have := congrArg (frob (F := F)) hx
    simpa only [map_add, map_mul, map_pow, AlgHom.commutes, map_zero, frob_apply] using this
  have h2 := hroot θ hf
  have h3 := hroot _ h2
  have hqq : (θ ^ q) ^ q = θ ^ (q ^ 2) := by rw [← pow_mul, sq]
  rw [hqq] at h3
  have h33 : θ ^ (q ^ 3) = θ := by have := pow_card_pow_finrank (F := F) θ; rwa [hE] at this
  have hfix : θ ^ q ≠ θ := fun h => by obtain ⟨a, ha⟩ := frob_fixed θ h; exact hθ a ha
  have n12 : θ ≠ θ ^ q := fun h => hfix h.symm
  have n13 : θ ≠ θ ^ (q ^ 2) := by
    intro h
    apply hfix
    have : (θ ^ (q ^ 2)) ^ q = θ := by rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, h33]
    rwa [← h] at this
  have n23 : θ ^ q ≠ θ ^ (q ^ 2) := by
    intro h
    apply hfix
    have e1 : (θ ^ q) ^ (q ^ 2) = θ := by rw [← pow_mul, show q * q ^ 2 = q ^ 3 by ring, h33]
    have e2 : (θ ^ (q ^ 2)) ^ (q ^ 2) = θ ^ q := by
      rw [← pow_mul, show q ^ 2 * q ^ 2 = q ^ 3 * q by ring, pow_mul, h33]
    rw [h, e2] at e1
    exact e1
  obtain ⟨hb, hc, hd⟩ := vieta3 n12 n13 n23 hf h2 h3
  exact ⟨n12, n13, n23, hb, hc, hd⟩

/-- **Dixon–Anderson, irreducible cubic**: if `f = X³ + bX² + cX + d` has a root `θ ∉ F` in `[E : F] = 3`, then
`Σ_{β, γ} C(Res(f, X² + βX + γ)) = C(−disc f) J₃(C)`. -/
theorem da_irred (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (C : MulChar F ℂ) (hC3 : C ^ 3 ≠ 1)
    (hg : gaussSum (C ^ 3) ψ ≠ 0) (hE : Module.finrank F E = 3) {θ : E}
    (hθ : ∀ a : F, algebraMap F E a ≠ θ) {b c d : F}
    (hf : θ ^ 3 + algebraMap F E b * θ ^ 2 + algebraMap F E c * θ + algebraMap F E d = 0) :
    ∑ β, ∑ γ, C (res b c d β γ) = C (-disc3 b c d) * J3 C := by
  obtain ⟨n12, n13, n23, hb, hc, hd⟩ := cubic_roots hE hθ hf
  set q := Fintype.card F with hq
  set r₂ := θ ^ q with hr₂
  set r₃ := θ ^ (q ^ 2) with hr₃
  have h33 : θ ^ (q ^ 3) = θ := by have := pow_card_pow_finrank (F := F) θ; rwa [hE] at this
  have hr₂q : r₂ ^ q = r₃ := by rw [hr₂, hr₃, ← pow_mul, sq]
  have hr₃q : r₃ ^ q = θ := by rw [hr₃, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring, h33]
  let G : F → F → E → E := fun β γ x => x ^ 2 + algebraMap F E β * x + algebraMap F E γ
  have hGq : ∀ β γ x, (G β γ x) ^ q = G β γ (x ^ q) := by
    intro β γ x
    show frob (F := F) (G β γ x) = _
    simp only [G, map_add, map_mul, map_pow, AlgHom.commutes, frob_apply, ← hq]
  have hpow2 : ∀ x : E, x ^ (q ^ 2) = (x ^ q) ^ q := fun x => by rw [← pow_mul, sq]
  have hres : ∀ β γ, res b c d β γ = Algebra.norm F (G β γ θ) := by
    intro β γ
    apply (algebraMap F E).injective
    rw [map_res, hb, hc, hd, res_vieta, norm_three hE, ← hq, hpow2, hGq, hGq, hr₂q]
  set D : E := (θ - r₂) * (θ - r₃) with hD
  have hD0 : D ≠ 0 := mul_ne_zero (sub_ne_zero.2 n12) (sub_ne_zero.2 n13)
  have hDq : D ^ q = (r₂ - r₃) * (r₂ - θ) := by
    show frob (F := F) D = _
    simp only [hD, map_mul, map_sub, frob_apply, ← hq, ← hr₂, hr₂q, hr₃q]
  have hDq2 : D ^ (q ^ 2) = (r₃ - θ) * (r₃ - r₂) := by
    rw [hpow2, hDq]
    show frob (F := F) ((r₂ - r₃) * (r₂ - θ)) = _
    simp only [map_mul, map_sub, frob_apply, ← hq, ← hr₂, hr₂q, hr₃q]
  have hND : Algebra.norm F D = -disc3 b c d := by
    apply (algebraMap F E).injective
    rw [norm_three hE, ← hq, hDq, hDq2, map_neg, map_disc3, hb, hc, hd, disc3_vieta]
    ring
  have n21 : r₂ - θ ≠ 0 := sub_ne_zero.2 (Ne.symm n12)
  have n31 : r₃ - θ ≠ 0 := sub_ne_zero.2 (Ne.symm n13)
  have n32 : r₃ - r₂ ≠ 0 := sub_ne_zero.2 (Ne.symm n23)
  have n12' : θ - r₂ ≠ 0 := sub_ne_zero.2 n12
  have n13' : θ - r₃ ≠ 0 := sub_ne_zero.2 n13
  have n23' : r₂ - r₃ ≠ 0 := sub_ne_zero.2 n23
  have htr : ∀ β γ, Algebra.trace F E (G β γ θ / D) = 1 := by
    intro β γ
    apply (algebraMap F E).injective
    rw [trace_three hE, ← hq, hpow2, div_pow, div_pow, hGq, hGq, hDq, hr₂q, map_one]
    rw [show ((r₂ - r₃) * (r₂ - θ)) ^ q = (r₃ - θ) * (r₃ - r₂) by
      show frob (F := F) ((r₂ - r₃) * (r₂ - θ)) = _
      simp only [map_mul, map_sub, frob_apply, ← hq, ← hr₂, hr₂q, hr₃q]]
    simp only [G, hD]
    field_simp
    ring
  have hinj : Function.Injective (fun p : F × F => G p.1 p.2 θ / D) := by
    rintro ⟨β, γ⟩ ⟨β', γ'⟩ h
    simp only at h
    have h' : G β γ θ = G β' γ' θ := (div_left_inj' hD0).1 h
    simp only [G] at h'
    by_cases hβ : β = β'
    · subst hβ
      have : algebraMap F E γ = algebraMap F E γ' := by linear_combination h'
      exact Prod.ext rfl ((algebraMap F E).injective this)
    · exfalso
      have hne : algebraMap F E β - algebraMap F E β' ≠ 0 :=
        sub_ne_zero.2 fun e => hβ ((algebraMap F E).injective e)
      apply hθ ((γ' - γ) / (β - β'))
      rw [map_div₀, map_sub, map_sub, div_eq_iff hne]
      linear_combination -h'
  have hcardF : (univ.filter fun z : E => Algebra.trace F E z = 1).card = q ^ 2 := by
    have h1 := card_trace_one (htr 0 0)
    have h2 : Fintype.card E = q ^ 3 := by
      classical
      rw [RH.TwinPrime.HD.card_E (F := F), hE, Nat.card_eq_fintype_card]
    rw [h2] at h1
    have : (univ.filter fun z : E => Algebra.trace F E z = 1).card * q = q ^ 2 * q := by
      rw [h1]; ring
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos this
  have himage : (univ : Finset (F × F)).image (fun p => G p.1 p.2 θ / D) =
      univ.filter fun z : E => Algebra.trace F E z = 1 := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨⟨β, γ⟩, -, rfl⟩ := mem_image.1 hz
      simp only [mem_filter, mem_univ, true_and]
      exact htr β γ
    · rw [hcardF, card_image_of_injective _ hinj, card_univ, Fintype.card_prod, sq]
  calc ∑ β, ∑ γ, C (res b c d β γ)
      = ∑ p : F × F, C (Algebra.norm F D) * C (Algebra.norm F (G p.1 p.2 θ / D)) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun β _ => sum_congr rfl fun γ _ => ?_
        rw [hres, ← map_mul, ← map_mul, show D * (G β γ θ / D) = G β γ θ by field_simp]
    _ = C (Algebra.norm F D) * trNorm (E := E) C 1 := by
        rw [← mul_sum, trNorm, ← himage, sum_image fun x _ y _ h => hinj h]
    _ = C (-disc3 b c d) * J3 C := by
        rw [hND, trNorm_cubic ψ hψ C hC3 hg hE]

/-- **Stickelberger for an irreducible cubic**: its discriminant is a nonzero square, so `χ(disc f) = 1`. -/
theorem irred_disc_sq (hE : Module.finrank F E = 3) {θ : E} (hθ : ∀ a : F, algebraMap F E a ≠ θ)
    {b c d : F}
    (hf : θ ^ 3 + algebraMap F E b * θ ^ 2 + algebraMap F E c * θ + algebraMap F E d = 0) :
    ∃ δ : F, δ ≠ 0 ∧ disc3 b c d = δ ^ 2 := by
  obtain ⟨n12, n13, n23, hb, hc, hd⟩ := cubic_roots hE hθ hf
  set q := Fintype.card F with hq
  set r₂ := θ ^ q with hr₂
  set r₃ := θ ^ (q ^ 2) with hr₃
  have h33 : θ ^ (q ^ 3) = θ := by have := pow_card_pow_finrank (F := F) θ; rwa [hE] at this
  have hr₂q : r₂ ^ q = r₃ := by rw [hr₂, hr₃, ← pow_mul, sq]
  have hr₃q : r₃ ^ q = θ := by rw [hr₃, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring, h33]
  set δE : E := (θ - r₂) * (r₂ - r₃) * (r₃ - θ) with hδE
  have hfix : δE ^ q = δE := by
    show frob (F := F) δE = _
    simp only [hδE, map_mul, map_sub, frob_apply, ← hq, ← hr₂, hr₂q, hr₃q]
    ring
  obtain ⟨δ, hδ⟩ := frob_fixed δE hfix
  refine ⟨δ, fun h0 => ?_, ?_⟩
  · rw [h0, map_zero] at hδ
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.2 n12) (sub_ne_zero.2 n23))
      (sub_ne_zero.2 (Ne.symm n13)) hδ.symm
  · apply (algebraMap F E).injective
    rw [map_disc3, hb, hc, hd, disc3_vieta, map_pow, hδ, hδE]
    ring

end Irred

/-! ## Dixon–Anderson: a linear times an irreducible quadratic -/

section Mixed

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra F K]

/-- **Dixon–Anderson, mixed case**: for `f = (X − a)(X² + sX + t)` with `X² + sX + t` having a root `θ ∉ F` in
`[K : F] = 2`, `Σ_{β, γ} C(Res(f, X² + βX + γ)) = −C(−disc f) J₃(C)`. -/
theorem da_mixed (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (C : MulChar F ℂ) (hC3 : C ^ 3 ≠ 1)
    (hg : gaussSum (C ^ 3) ψ ≠ 0) (hK : Module.finrank F K = 2) {θ : K}
    (hθ : ∀ a : F, algebraMap F K a ≠ θ) {a s t : F}
    (hh : θ ^ 2 + algebraMap F K s * θ + algebraMap F K t = 0) :
    ∑ β, ∑ γ, C (res (s - a) (t - a * s) (-(a * t)) β γ) =
      C (-disc3 (s - a) (t - a * s) (-(a * t))) * -J3 C := by
  set q := Fintype.card F with hq
  set r₂ := θ ^ q with hr₂
  have h22 : θ ^ (q ^ 2) = θ := by have := pow_card_pow_finrank (F := F) θ; rwa [hK] at this
  have hr₂q : r₂ ^ q = θ := by rw [hr₂, ← pow_mul, ← sq, h22]
  have hroot2 : r₂ ^ 2 + algebraMap F K s * r₂ + algebraMap F K t = 0 := by
    have := congrArg (frob (F := F)) hh
    simpa only [map_add, map_mul, map_pow, AlgHom.commutes, map_zero, frob_apply, ← hq, ← hr₂]
      using this
  have hfix : r₂ ≠ θ := fun h => by obtain ⟨x, hx⟩ := frob_fixed θ h; exact hθ x hx
  have n12 : θ ≠ r₂ := fun h => hfix h.symm
  obtain ⟨hs, ht⟩ := vieta2 n12 hh hroot2
  have na1 : algebraMap F K a ≠ θ := hθ a
  have hapow : (algebraMap F K a) ^ q = algebraMap F K a := by
    rw [← map_pow, hq, FiniteField.pow_card]
  have na2 : algebraMap F K a ≠ r₂ := by
    intro h
    apply na1
    calc algebraMap F K a = (algebraMap F K a) ^ q := hapow.symm
      _ = r₂ ^ q := by rw [h]
      _ = θ := hr₂q
  have d1 : θ - algebraMap F K a ≠ 0 := sub_ne_zero.2 (Ne.symm na1)
  have d2 : θ - r₂ ≠ 0 := sub_ne_zero.2 n12
  have d3 : r₂ - algebraMap F K a ≠ 0 := sub_ne_zero.2 (Ne.symm na2)
  have d4 : r₂ - θ ≠ 0 := sub_ne_zero.2 hfix
  let G : F → F → K → K := fun β γ x => x ^ 2 + algebraMap F K β * x + algebraMap F K γ
  have hGq : ∀ β γ x, (G β γ x) ^ q = G β γ (x ^ q) := by
    intro β γ x
    show frob (F := F) (G β γ x) = _
    simp only [G, map_add, map_mul, map_pow, AlgHom.commutes, frob_apply, ← hq]
  set D : K := (θ - algebraMap F K a) * (θ - r₂) with hD
  have hD0 : D ≠ 0 := mul_ne_zero d1 d2
  have hDq : D ^ q = (r₂ - algebraMap F K a) * (r₂ - θ) := by
    show frob (F := F) D = _
    simp only [hD, map_mul, map_sub, AlgHom.commutes, frob_apply, ← hq, ← hr₂, hr₂q]
  have hres : ∀ β γ, res (s - a) (t - a * s) (-(a * t)) β γ = qv β γ a * Algebra.norm F (G β γ θ) := by
    intro β γ
    apply (algebraMap F K).injective
    rw [map_res]
    simp only [map_sub, map_mul, map_neg]
    rw [res_of_vieta (r₁ := algebraMap F K a) (r₂ := θ) (r₃ := r₂) (by rw [hs]; ring)
      (by rw [hs, ht]; ring) (by rw [ht]; ring)]
    rw [norm_two hK, ← hq, hGq, ← hr₂]
    simp only [qv, G, map_add, map_mul, map_pow]
    ring
  have hqa : ∀ β γ, qv β γ a = (a ^ 2 + s * a + t) * (1 - Algebra.trace F K (G β γ θ / D)) := by
    intro β γ
    apply (algebraMap F K).injective
    rw [map_mul, map_sub, map_one, trace_two hK, ← hq, div_pow, hGq, hDq, ← hr₂]
    simp only [qv, G, map_add, map_mul, map_pow, hD]
    rw [hs, ht]
    field_simp
    ring
  have hinj : Function.Injective (fun p : F × F => G p.1 p.2 θ) := by
    rintro ⟨β, γ⟩ ⟨β', γ'⟩ h
    simp only [G] at h
    by_cases hβ : β = β'
    · subst hβ
      have : algebraMap F K γ = algebraMap F K γ' := by linear_combination h
      exact Prod.ext rfl ((algebraMap F K).injective this)
    · exfalso
      have hne : algebraMap F K β - algebraMap F K β' ≠ 0 :=
        sub_ne_zero.2 fun e => hβ ((algebraMap F K).injective e)
      apply hθ ((γ' - γ) / (β - β'))
      rw [map_div₀, map_sub, map_sub, div_eq_iff hne]
      linear_combination -h
  have hbij : Function.Bijective (fun p : F × F => G p.1 p.2 θ) := by
    classical
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [Fintype.card_prod, RH.TwinPrime.HD.card_E (F := F) (E := K), hK, Nat.card_eq_fintype_card, sq]
  have hDbij : Function.Bijective (fun z : K => D * z) :=
    ⟨fun x y h => mul_left_cancel₀ hD0 h, fun w => ⟨D⁻¹ * w, by field_simp⟩⟩
  have hhD : (a ^ 2 + s * a + t) * Algebra.norm F D = -disc3 (s - a) (t - a * s) (-(a * t)) := by
    apply (algebraMap F K).injective
    rw [map_mul, norm_two hK, ← hq, hDq, map_neg, map_disc3]
    simp only [map_sub, map_mul, map_neg, map_add, map_pow]
    rw [disc3_of_vieta (r₁ := algebraMap F K a) (r₂ := θ) (r₃ := r₂) (by rw [hs]; ring)
      (by rw [hs, ht]; ring) (by rw [ht]; ring), hs, ht, hD]
    ring
  calc ∑ β, ∑ γ, C (res (s - a) (t - a * s) (-(a * t)) β γ)
      = ∑ p : F × F, C ((a ^ 2 + s * a + t) * (1 - Algebra.trace F K (G p.1 p.2 θ / D)) *
          Algebra.norm F (G p.1 p.2 θ)) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun β _ => sum_congr rfl fun γ _ => ?_
        rw [hres, hqa]
    _ = ∑ w : K, C ((a ^ 2 + s * a + t) * (1 - Algebra.trace F K (w / D)) * Algebra.norm F w) :=
        Fintype.sum_bijective _ hbij _ _ fun p => rfl
    _ = ∑ z : K, C ((a ^ 2 + s * a + t) * (1 - Algebra.trace F K (D * z / D)) *
          Algebra.norm F (D * z)) :=
        (Fintype.sum_bijective _ hDbij _ _ fun z => rfl).symm
    _ = C ((a ^ 2 + s * a + t) * Algebra.norm F D) *
          ∑ z : K, C (1 - Algebra.trace F K z) * C (Algebra.norm F z) := by
        rw [mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [mul_div_cancel_left₀ z hD0, map_mul]
        simp only [map_mul]
        ring
    _ = C (-disc3 (s - a) (t - a * s) (-(a * t))) * -J3 C := by
        rw [hhD, mixed_sum ψ hψ C hC3 hg hK]

/-- **Stickelberger, mixed case**: `disc((X − a)(X² + sX + t)) = h(a)² (s² − 4t)` with `s² − 4t` a nonsquare, so
`χ(disc f) = −1`. -/
theorem mixed_disc (hF : ringChar F ≠ 2) {θ : K} (hθ : ∀ a : F, algebraMap F K a ≠ θ) {a s t : F}
    (hh : θ ^ 2 + algebraMap F K s * θ + algebraMap F K t = 0) :
    RH.TwinPrime.Octic.qc F (disc3 (s - a) (t - a * s) (-(a * t))) = -1 := by
  have hdisc : disc3 (s - a) (t - a * s) (-(a * t)) = (a ^ 2 + s * a + t) ^ 2 * (s ^ 2 - 4 * t) := by
    unfold disc3; ring
  have hha : a ^ 2 + s * a + t ≠ 0 := by
    intro h0
    have h0' : algebraMap F K (a ^ 2 + s * a + t) = 0 := by rw [h0, map_zero]
    simp only [map_add, map_mul, map_pow] at h0'
    have : (θ - algebraMap F K a) * (θ - algebraMap F K (-s - a)) = 0 := by
      simp only [map_sub, map_neg]; linear_combination hh - h0'
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hθ a (sub_eq_zero.1 h1).symm
    · exact hθ (-s - a) (sub_eq_zero.1 h1).symm
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h2K : (2 : K) ≠ 0 := by
    have := (map_ne_zero (algebraMap F K)).2 h2F; rwa [map_ofNat] at this
  have hns : ¬ IsSquare (s ^ 2 - 4 * t) := by
    rintro ⟨e, he⟩
    have he' : algebraMap F K (s ^ 2 - 4 * t) = algebraMap F K (e * e) := by rw [he]
    simp only [map_sub, map_mul, map_pow, map_ofNat] at he'
    have h2 : (2 * θ + algebraMap F K s - algebraMap F K e) * (2 * θ + algebraMap F K s + algebraMap F K e)
        = 0 := by linear_combination 4 * hh + he'
    rcases mul_eq_zero.1 h2 with h3 | h3
    · apply hθ ((e - s) / 2)
      rw [map_div₀, map_sub, map_ofNat, div_eq_iff h2K]
      linear_combination -h3
    · apply hθ ((-e - s) / 2)
      rw [map_div₀, map_sub, map_neg, map_ofNat, div_eq_iff h2K]
      linear_combination -h3
  rw [hdisc, RH.TwinPrime.Octic.qc_apply, map_mul, quadraticChar_sq_one' hha,
    quadraticChar_neg_one_iff_not_isSquare.2 hns]
  norm_num

end Mixed

/-! ## Dixon–Anderson: split cubics -/

/-- The two-point change of variables `(β, γ) ↦ (g(x), g(y))` for `x ≠ y`. -/
theorem sum_quad_two (Φ : F → F → ℂ) {x y : F} (hxy : x ≠ y) :
    ∑ β, ∑ γ, Φ (qv β γ x) (qv β γ y) = ∑ u, ∑ v, Φ u v := by
  have h : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  let e : F × F ≃ F × F :=
    { toFun := fun p => (qv p.1 p.2 x, qv p.1 p.2 y)
      invFun := fun w => ((w.2 - w.1 - y ^ 2 + x ^ 2) / (y - x),
        w.1 - x ^ 2 - (w.2 - w.1 - y ^ 2 + x ^ 2) / (y - x) * x)
      left_inv := by
        rintro ⟨β, γ⟩
        simp only [qv, Prod.mk.injEq]
        constructor <;> field_simp <;> ring
      right_inv := by
        rintro ⟨u, v⟩
        simp only [qv, Prod.mk.injEq]
        constructor <;> field_simp <;> ring }
  rw [← Fintype.sum_prod_type' (fun β γ => Φ (qv β γ x) (qv β γ y)), ← Fintype.sum_prod_type' Φ]
  exact Fintype.sum_equiv e _ _ fun p => rfl

/-- A cubic with a repeated root contributes `0`. -/
theorem sum_double (C : MulChar F ℂ) (hC : C ≠ 1) (hC3 : C ^ 3 ≠ 1) (x y : F) :
    ∑ β, ∑ γ, C (qv β γ x * qv β γ x * qv β γ y) = 0 := by
  by_cases hxy : x = y
  · subst hxy
    refine sum_eq_zero fun β _ => ?_
    have : ∑ γ, C (qv β γ x * qv β γ x * qv β γ x) = ∑ u, (C ^ 3) u := by
      refine Fintype.sum_equiv (Equiv.addLeft (x ^ 2 + β * x)) _ _ fun γ => ?_
      simp only [qv, Equiv.coe_addLeft, MulChar.pow_apply' _ (by norm_num : (3 : ℕ) ≠ 0), map_mul]
      ring
    rw [this, MulChar.sum_eq_zero_of_ne_one hC3]
  · rw [sum_quad_two (fun u v => C (u * u * v)) hxy]
    simp only [map_mul, ← mul_sum, MulChar.sum_eq_zero_of_ne_one hC, mul_zero, sum_const_zero]

/-- **Dixon–Anderson, split case** (with repeated roots). -/
theorem da_split (C : MulChar F ℂ) (hC : C ≠ 1) (hC3 : C ^ 3 ≠ 1) (a₁ a₂ a₃ : F) :
    ∑ β, ∑ γ, C (res (-(a₁ + a₂ + a₃)) (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) (-(a₁ * a₂ * a₃)) β γ) =
      C (-1) * J3 C * (C (disc3 (-(a₁ + a₂ + a₃)) (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) (-(a₁ * a₂ * a₃))) *
        RH.TwinPrime.Octic.qc F
          (disc3 (-(a₁ + a₂ + a₃)) (a₁ * a₂ + a₁ * a₃ + a₂ * a₃) (-(a₁ * a₂ * a₃)))) := by
  simp only [res_qv, disc3_vieta]
  by_cases h12 : a₁ = a₂
  · subst h12
    rw [sum_double C hC hC3 a₁ a₃]
    simp
  by_cases h13 : a₁ = a₃
  · subst h13
    rw [show (∑ β, ∑ γ, C (qv β γ a₁ * qv β γ a₂ * qv β γ a₁)) =
        ∑ β, ∑ γ, C (qv β γ a₁ * qv β γ a₁ * qv β γ a₂) from
      sum_congr rfl fun β _ => sum_congr rfl fun γ _ => by ring_nf, sum_double C hC hC3 a₁ a₂]
    simp
  by_cases h23 : a₂ = a₃
  · subst h23
    rw [show (∑ β, ∑ γ, C (qv β γ a₁ * qv β γ a₂ * qv β γ a₂)) =
        ∑ β, ∑ γ, C (qv β γ a₂ * qv β γ a₂ * qv β γ a₁) from
      sum_congr rfl fun β _ => sum_congr rfl fun γ _ => by ring_nf, sum_double C hC hC3 a₂ a₁]
    simp
  rw [sum_quad_split C h12 h13 h23]
  have hΔ : (a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃) ≠ 0 := by
    simp [sub_eq_zero, h12, h13, h23]
  have hq1 : RH.TwinPrime.Octic.qc F (((a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃)) ^ 2) = 1 := by
    rw [RH.TwinPrime.Octic.qc_apply, quadraticChar_sq_one' hΔ]; norm_num
  have hprod : (a₁ - a₂) * (a₁ - a₃) * ((a₂ - a₁) * (a₂ - a₃)) * ((a₃ - a₁) * (a₃ - a₂)) =
      -1 * ((a₁ - a₂) * (a₁ - a₃) * (a₂ - a₃)) ^ 2 := by ring
  rw [hq1, mul_one, ← map_mul C, ← map_mul C, hprod, map_mul]
  ring

/-! ## The Dixon–Anderson identity for every cubic -/

/-- A polynomial of degree 2 or 3 with no root in `F` has a root `θ ∉ F` in an extension of that degree. -/
theorem exists_ext_root (P : F[X]) (h2 : 2 ≤ P.natDegree) (h3 : P.natDegree ≤ 3)
    (hnr : ∀ x, ¬ IsRoot P x) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : DecidableEq E) (_ : Algebra F E) (θ : E),
      Module.finrank F E = P.natDegree ∧ aeval θ P = 0 ∧ ∀ a : F, algebraMap F E a ≠ θ := by
  have hirr : Irreducible P :=
    irreducible_of_degree_le_three_of_not_isRoot (by simp only [Finset.mem_Icc]; omega) hnr
  haveI := Fact.mk hirr
  have hP0 : P ≠ 0 := hirr.ne_zero
  let pb := AdjoinRoot.powerBasis hP0
  haveI : Module.Finite F (AdjoinRoot P) := pb.finite
  haveI : Finite (AdjoinRoot P) := Module.finite_of_finite F
  classical
  letI : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  refine ⟨AdjoinRoot P, inferInstance, inferInstance, inferInstance, inferInstance, AdjoinRoot.root P,
    ?_, ?_, ?_⟩
  · rw [pb.finrank, AdjoinRoot.powerBasis_dim]
  · rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  · intro a ha
    apply hnr a
    have h := AdjoinRoot.aeval_eq (f := P) P
    rw [AdjoinRoot.mk_self, ← ha, aeval_algebraMap_apply_eq_algebraMap_eval] at h
    exact (map_eq_zero_iff _ (algebraMap F _).injective).1 h

/-- **The Dixon–Anderson identity** for every monic cubic `f = X³ + bX² + cX + d` over `𝔽_q`, `q` odd:
`Σ_{β, γ} C(Res(f, X² + βX + γ)) = C(−1) J₃(C) · C(disc f) χ(disc f)`, for `C ≠ 1`, `C³ ≠ 1`. -/
theorem dixon_anderson (hF : ringChar F ≠ 2) (C : MulChar F ℂ) (hC : C ≠ 1) (hC3 : C ^ 3 ≠ 1) (b c d : F) :
    ∑ β, ∑ γ, C (res b c d β γ) =
      C (-1) * J3 C * (C (disc3 b c d) * RH.TwinPrime.Octic.qc F (disc3 b c d)) := by
  obtain ⟨ψ, hψ1⟩ : ∃ ψ : AddChar F ℂ, ψ 1 ≠ 1 := AddChar.exists_apply_ne_zero.2 one_ne_zero
  have hψ : ψ ≠ 1 := fun h => hψ1 (by rw [h, AddChar.one_apply])
  have hg : gaussSum (C ^ 3) ψ ≠ 0 :=
    gaussSum_ne_zero_of_nontrivial (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hC3
      (AddChar.IsPrimitive.of_ne_one hψ)
  by_cases hroot : ∃ a, a ^ 3 + b * a ^ 2 + c * a + d = 0
  · obtain ⟨a, ha⟩ := hroot
    obtain ⟨s, t, rfl, rfl, rfl⟩ : ∃ s t : F, b = s - a ∧ c = t - a * s ∧ d = -(a * t) :=
      ⟨b + a, c + a * (b + a), by ring, by ring, by linear_combination ha⟩
    by_cases hr2 : ∃ a₂, a₂ ^ 2 + s * a₂ + t = 0
    · obtain ⟨a₂, ha₂⟩ := hr2
      have e1 : s - a = -(a + a₂ + (-s - a₂)) := by ring
      have e2 : t - a * s = a * a₂ + a * (-s - a₂) + a₂ * (-s - a₂) := by linear_combination ha₂
      have e3 : -(a * t) = -(a * a₂ * (-s - a₂)) := by linear_combination -a * ha₂
      rw [e1, e2, e3]
      exact da_split C hC hC3 a a₂ (-s - a₂)
    · push Not at hr2
      obtain ⟨K, _, _, _, _, θ, hK, hθ, hθF⟩ :=
        exists_ext_root (Polynomial.C 1 * X ^ 2 + Polynomial.C s * X + Polynomial.C t)
          (by rw [natDegree_quadratic one_ne_zero]) (by rw [natDegree_quadratic one_ne_zero]; norm_num)
          (fun x hx => hr2 x (by simpa [IsRoot] using hx))
      rw [natDegree_quadratic one_ne_zero] at hK
      simp only [map_add, map_mul, aeval_C, aeval_X, aeval_X_pow, map_one, one_mul] at hθ
      rw [da_mixed ψ hψ C hC3 hg hK hθF hθ, mixed_disc hF hθF hθ, neg_eq_neg_one_mul (disc3 _ _ _),
        map_mul]
      ring
  · push Not at hroot
    obtain ⟨E, _, _, _, _, θ, hE, hθ, hθF⟩ :=
      exists_ext_root (Polynomial.C 1 * X ^ 3 + Polynomial.C b * X ^ 2 + Polynomial.C c * X +
        Polynomial.C d) (by rw [natDegree_cubic one_ne_zero]; norm_num)
        (by rw [natDegree_cubic one_ne_zero])
        (fun x hx => hroot x (by simpa [IsRoot] using hx))
    rw [natDegree_cubic one_ne_zero] at hE
    simp only [map_add, map_mul, aeval_C, aeval_X, aeval_X_pow, map_one, one_mul] at hθ
    obtain ⟨δ, hδ0, hδ⟩ := irred_disc_sq hE hθF hθ
    rw [da_irred ψ hψ C hC3 hg hE hθF hθ, hδ, RH.TwinPrime.Octic.qc_apply, quadraticChar_sq_one' hδ0,
      neg_eq_neg_one_mul (δ ^ 2), map_mul]
    push_cast
    ring

/-! ## Cubic interpolation -/

/-- The value of `X³ + bX² + cX + d` at `t`. -/
def cv (b c d t : F) : F := t ^ 3 + b * t ^ 2 + c * t + d

/-- A monic cubic is determined by its values at three distinct points. -/
theorem cv_bij3 {t₁ t₂ t₃ : F} (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃) (h₂₃ : t₂ ≠ t₃) :
    Function.Bijective (fun p : F × F × F =>
      (cv p.1 p.2.1 p.2.2 t₁, cv p.1 p.2.1 p.2.2 t₂, cv p.1 p.2.1 p.2.2 t₃)) := by
  refine Finite.injective_iff_bijective.1 ?_
  rintro ⟨b, c, d⟩ ⟨b', c', d'⟩ h
  simp only [Prod.mk.injEq, cv] at h
  obtain ⟨e1, e2, e3⟩ := h
  have hb : b = b' := by
    have k1 : (t₁ - t₂) * ((b - b') * (t₁ + t₂) + (c - c')) = 0 := by linear_combination e1 - e2
    have k2 : (t₁ - t₃) * ((b - b') * (t₁ + t₃) + (c - c')) = 0 := by linear_combination e1 - e3
    have k1' := (mul_eq_zero.1 k1).resolve_left (sub_ne_zero.2 h₁₂)
    have k2' := (mul_eq_zero.1 k2).resolve_left (sub_ne_zero.2 h₁₃)
    have : (t₂ - t₃) * (b - b') = 0 := by linear_combination k1' - k2'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h₂₃))
  subst hb
  have hc : c = c' := by
    have k1 : (t₁ - t₂) * (c - c') = 0 := by linear_combination e1 - e2
    exact sub_eq_zero.1 ((mul_eq_zero.1 k1).resolve_left (sub_ne_zero.2 h₁₂))
  subst hc
  have hd : d = d' := by linear_combination e1
  subst hd
  rfl

/-- **Three-point change of variables** for monic cubics. -/
theorem sum_cubic_three (Φ : F → F → F → ℂ) {t₁ t₂ t₃ : F} (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃)
    (h₂₃ : t₂ ≠ t₃) :
    ∑ b, ∑ c, ∑ d, Φ (cv b c d t₁) (cv b c d t₂) (cv b c d t₃) = ∑ u, ∑ v, ∑ w, Φ u v w := by
  have key := Fintype.sum_bijective _ (cv_bij3 h₁₂ h₁₃ h₂₃)
    (fun p : F × F × F => Φ (cv p.1 p.2.1 p.2.2 t₁) (cv p.1 p.2.1 p.2.2 t₂) (cv p.1 p.2.1 p.2.2 t₃))
    (fun p => Φ p.1 p.2.1 p.2.2) (fun p => rfl)
  simpa only [Fintype.sum_prod_type] using key

theorem sum_scale (f : F → ℂ) {a : F} (ha : a ≠ 0) : ∑ x, f x = ∑ x, f (a * x) :=
  (Fintype.sum_bijective _ ⟨fun x y h => mul_left_cancel₀ ha h, fun y => ⟨a⁻¹ * y, by field_simp⟩⟩
    (fun x => f (a * x)) f fun _ => rfl).symm

theorem sum_scale3 (G : F → F → F → ℂ) {a b c : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∑ u, ∑ v, ∑ w, G u v w = ∑ x, ∑ y, ∑ z, G (a * x) (b * y) (c * z) := by
  rw [sum_scale _ ha]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_scale _ hb]
  exact sum_congr rfl fun y _ => sum_scale _ hc

/-- `J(φ₁, φ₂, φ₃, φ₄) = Σ_{x + y + z + w = 1} φ₁(x) φ₂(y) φ₃(z) φ₄(w)`. -/
def jac4 (φ₁ φ₂ φ₃ φ₄ : MulChar F ℂ) : ℂ :=
  ∑ x, ∑ y, ∑ z, φ₁ x * φ₂ y * φ₃ z * φ₄ (1 - x - y - z)

/-- **Four-point Dixon–Anderson for cubics**: for distinct `t₁, …, t₄`,
`Σ_f Π φᵢ(f(tᵢ)) = Π φᵢ(H'(tᵢ)) · J(φ₁, φ₂, φ₃, φ₄)`, `H = Π (X − tᵢ)`. -/
theorem sum_cubic_four (φ₁ φ₂ φ₃ φ₄ : MulChar F ℂ) {t₁ t₂ t₃ t₄ : F} (h₁₂ : t₁ ≠ t₂) (h₁₃ : t₁ ≠ t₃)
    (h₁₄ : t₁ ≠ t₄) (h₂₃ : t₂ ≠ t₃) (h₂₄ : t₂ ≠ t₄) (h₃₄ : t₃ ≠ t₄) :
    ∑ b, ∑ c, ∑ d, φ₁ (cv b c d t₁) * φ₂ (cv b c d t₂) * φ₃ (cv b c d t₃) * φ₄ (cv b c d t₄) =
      φ₁ ((t₁ - t₂) * (t₁ - t₃) * (t₁ - t₄)) * φ₂ ((t₂ - t₁) * (t₂ - t₃) * (t₂ - t₄)) *
        φ₃ ((t₃ - t₁) * (t₃ - t₂) * (t₃ - t₄)) * φ₄ ((t₄ - t₁) * (t₄ - t₂) * (t₄ - t₃)) *
          jac4 φ₁ φ₂ φ₃ φ₄ := by
  have a12 := sub_ne_zero.2 h₁₂; have a13 := sub_ne_zero.2 h₁₃; have a14 := sub_ne_zero.2 h₁₄
  have a23 := sub_ne_zero.2 h₂₃; have a24 := sub_ne_zero.2 h₂₄; have a34 := sub_ne_zero.2 h₃₄
  have a21 := sub_ne_zero.2 h₁₂.symm; have a31 := sub_ne_zero.2 h₁₃.symm
  have a41 := sub_ne_zero.2 h₁₄.symm; have a32 := sub_ne_zero.2 h₂₃.symm
  have a42 := sub_ne_zero.2 h₂₄.symm; have a43 := sub_ne_zero.2 h₃₄.symm
  set H₁ := (t₁ - t₂) * (t₁ - t₃) * (t₁ - t₄) with hH₁
  set H₂ := (t₂ - t₁) * (t₂ - t₃) * (t₂ - t₄) with hH₂
  set H₃ := (t₃ - t₁) * (t₃ - t₂) * (t₃ - t₄) with hH₃
  set H₄ := (t₄ - t₁) * (t₄ - t₂) * (t₄ - t₃) with hH₄
  have n1 : H₁ ≠ 0 := by rw [hH₁]; exact mul_ne_zero (mul_ne_zero a12 a13) a14
  have n2 : H₂ ≠ 0 := by rw [hH₂]; exact mul_ne_zero (mul_ne_zero a21 a23) a24
  have n3 : H₃ ≠ 0 := by rw [hH₃]; exact mul_ne_zero (mul_ne_zero a31 a32) a34
  have n4 : H₄ ≠ 0 := by rw [hH₄]; exact mul_ne_zero (mul_ne_zero a41 a42) a43
  have hlag : ∀ b c d, cv b c d t₄ =
      H₄ * (1 - cv b c d t₁ / H₁ - cv b c d t₂ / H₂ - cv b c d t₃ / H₃) := by
    intro b c d
    simp only [cv, hH₁, hH₂, hH₃, hH₄]
    field_simp
    ring
  simp_rw [hlag]
  refine (sum_cubic_three (fun u v w => φ₁ u * φ₂ v * φ₃ w * φ₄ (H₄ * (1 - u / H₁ - v / H₂ - w / H₃)))
    h₁₂ h₁₃ h₂₃).trans ?_
  refine (sum_scale3 _ n1 n2 n3).trans ?_
  rw [jac4, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_div_cancel_left₀ x n1, mul_div_cancel_left₀ y n2, mul_div_cancel_left₀ z n3]
  simp only [map_mul]
  ring

/-- **`g(φ₁) g(φ₂) g(φ₃) g(φ₄) = g(φ₄ φ₁ φ₂ φ₃) J(φ₁, φ₂, φ₃, φ₄)`**. -/
theorem gauss_jac4 (ψ : AddChar F ℂ) (φ₁ φ₂ φ₃ φ₄ : MulChar F ℂ) (h : φ₄ * (φ₁ * φ₂ * φ₃) ≠ 1) :
    gaussSum φ₁ ψ * gaussSum φ₂ ψ * gaussSum φ₃ ψ * gaussSum φ₄ ψ =
      gaussSum (φ₄ * (φ₁ * φ₂ * φ₃)) ψ * jac4 φ₁ φ₂ φ₃ φ₄ := by
  let T : F × F × F →ₗ[F] F :=
    LinearMap.fst F F (F × F) + (LinearMap.fst F F F).comp (LinearMap.snd F F (F × F)) +
      (LinearMap.snd F F F).comp (LinearMap.snd F F (F × F))
  have key := gauss_param ψ T φ₄ (φ₁ * φ₂ * φ₃) (fun w => φ₁ w.1 * φ₂ w.2.1 * φ₃ w.2.2) h
    (fun s hs w => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, MulChar.mul_apply]; ring)
  have e1 : ∑ w : F × F × F, φ₁ w.1 * φ₂ w.2.1 * φ₃ w.2.2 * ψ (T w) =
      gaussSum φ₁ ψ * gaussSum φ₂ ψ * gaussSum φ₃ ψ := by
    have hexp : gaussSum φ₁ ψ * gaussSum φ₂ ψ * gaussSum φ₃ ψ =
        ∑ x, ∑ y, ∑ z, φ₁ x * ψ x * (φ₂ y * ψ y) * (φ₃ z * ψ z) := by
      rw [gaussSum, gaussSum, gaussSum, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun y _ => by rw [mul_sum]
    rw [hexp]
    simp only [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    simp only [T, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.comp_apply,
      AddChar.map_add_eq_mul]
    ring
  have e2 : ∑ w : F × F × F, φ₄ (1 - T w) * (φ₁ w.1 * φ₂ w.2.1 * φ₃ w.2.2) = jac4 φ₁ φ₂ φ₃ φ₄ := by
    simp only [Fintype.sum_prod_type, jac4, T, LinearMap.add_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, LinearMap.comp_apply]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    rw [show 1 - (x + y + z) = 1 - x - y - z by ring]
    ring
  rw [e1, e2] at key
  linear_combination key

section JK

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra F K]

/-- `J_K(χ, C) = Σ_{x + y + Tr z = 1} χ(x) χ(y) C(N z)` over `K`. -/
def jacK (χ C : MulChar F ℂ) : ℂ :=
  ∑ y, ∑ z : K, χ (1 - y - Algebra.trace F K z) * χ y * C (Algebra.norm F z)

/-- **`J_K = −J(χ, χ, C, C)`** over `[K : F] = 2`, by Hasse–Davenport. -/
theorem jacK_eq (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (χ C : MulChar F ℂ) (hK : Module.finrank F K = 2)
    (h : χ * (χ * (C * C)) ≠ 1) (hg : gaussSum (χ * (χ * (C * C))) ψ ≠ 0) :
    jacK (K := K) χ C = -jac4 χ χ C C := by
  let T : F × K →ₗ[F] F := LinearMap.fst F F K + (Algebra.trace F K).comp (LinearMap.snd F F K)
  have key := gauss_param ψ T χ (χ * (C * C)) (fun w => χ w.1 * C (Algebra.norm F w.2)) h
    (fun s hs w => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, MulChar.mul_apply]
      rw [Algebra.smul_def, map_mul, Algebra.norm_algebraMap, hK, map_mul, map_pow]
      ring)
  have e1 : ∑ w : F × K, χ w.1 * C (Algebra.norm F w.2) * ψ (T w) =
      gaussSum χ ψ * -gaussSum C ψ ^ 2 := by
    rw [← gauss_quad ψ hψ C hK, gaussSum, sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    simp only [T, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.comp_apply,
      AddChar.map_add_eq_mul]
    ring
  have e2 : ∑ w : F × K, χ (1 - T w) * (χ w.1 * C (Algebra.norm F w.2)) = jacK (K := K) χ C := by
    rw [jacK, Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
    simp only [T, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.comp_apply]
    rw [show 1 - (y + Algebra.trace F K z) = 1 - y - Algebra.trace F K z by ring]
    ring
  rw [e1, e2] at key
  have h4 := gauss_jac4 ψ χ χ C C (by
    rw [show C * (χ * χ * C) = χ * (χ * (C * C)) by ac_rfl]; exact h)
  rw [show C * (χ * χ * C) = χ * (χ * (C * C)) by ac_rfl] at h4
  have : gaussSum (χ * (χ * (C * C))) ψ * (jacK (K := K) χ C + jac4 χ χ C C) = 0 := by
    linear_combination -key - h4
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left hg)

end JK

/-! ## The swap: inner sums over cubics -/

/-- The inner sum of the swap, `I(g) = Σ_f χ(−f(0)) χ(f(1)) C(Res(f, g))` for `g = X² + βX + γ`. -/
def I4 (χ C : MulChar F ℂ) (β γ : F) : ℂ :=
  ∑ b, ∑ c, ∑ d, χ (-d) * χ (1 + b + c + d) * C (res b c d β γ)

/-- `Res(f, (X − η₁)(X − η₂)) = f(η₁) f(η₂)`. -/
theorem res_cv {R : Type} [CommRing R] (b c d η₁ η₂ : R) :
    res b c d (-(η₁ + η₂)) (η₁ * η₂) =
      (η₁ ^ 3 + b * η₁ ^ 2 + c * η₁ + d) * (η₂ ^ 3 + b * η₂ ^ 2 + c * η₂ + d) := by
  unfold res; ring

theorem cv_zero (b c d : F) : cv b c d 0 = d := by simp [cv]

theorem cv_one (b c d : F) : cv b c d 1 = 1 + b + c + d := by simp only [cv]; ring

/-- Shifting `c`: a factor `φ(f(1))` with `Σ φ = 0` kills the sum. -/
theorem sum_shift_c (A : F → F → ℂ) (φ : F → ℂ) (hφ : ∑ u, φ u = 0) :
    ∑ b, ∑ c, ∑ d, A b d * φ (1 + b + c + d) = 0 := by
  refine sum_eq_zero fun b _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun d _ => ?_
  rw [← mul_sum]
  have : ∑ c, φ (1 + b + c + d) = ∑ u, φ u :=
    Fintype.sum_equiv (Equiv.addRight (1 + b + d)) _ _ fun c => by
      simp only [Equiv.coe_addRight]; try ring_nf
  rw [this, hφ, mul_zero]

/-- **The swap sum, split nondegenerate `g`**: four-point interpolation at `0, 1, η₁, η₂`. -/
theorem I4_split (χ C : MulChar F ℂ) (hχ : χ = RH.TwinPrime.Octic.qc F) {η₁ η₂ : F} (h0₁ : η₁ ≠ 0)
    (h0₂ : η₂ ≠ 0) (h1₁ : η₁ ≠ 1) (h1₂ : η₂ ≠ 1) (h12 : η₁ ≠ η₂) :
    I4 χ C (-(η₁ + η₂)) (η₁ * η₂) = C (-1) * jac4 χ χ C C *
      ((χ * C) (η₁ * η₂ * (1 + -(η₁ + η₂) + η₁ * η₂)) *
        (C * χ) ((-(η₁ + η₂)) ^ 2 - 4 * (η₁ * η₂))) := by
  have hpt : ∀ b c d, χ (-d) * χ (1 + b + c + d) * C (res b c d (-(η₁ + η₂)) (η₁ * η₂)) =
      χ (-1) * (χ (cv b c d 0) * χ (cv b c d 1) * C (cv b c d η₁) * C (cv b c d η₂)) := by
    intro b c d
    rw [res_cv, cv_zero, cv_one, neg_eq_neg_one_mul d, map_mul, map_mul]
    simp only [cv]
    ring
  rw [I4]
  simp_rw [hpt, ← mul_sum]
  rw [sum_cubic_four χ χ C C (zero_ne_one) h0₁.symm h0₂.symm h1₁.symm h1₂.symm h12]
  have k1 : χ (-1) * χ ((0 - 1) * (0 - η₁) * (0 - η₂)) * χ ((1 - 0) * (1 - η₁) * (1 - η₂)) =
      χ (η₁ * η₂ * (1 + -(η₁ + η₂) + η₁ * η₂)) := by
    rw [← map_mul, ← map_mul]; congr 1; ring
  have k2 : C ((η₁ - 0) * (η₁ - 1) * (η₁ - η₂)) * C ((η₂ - 0) * (η₂ - 1) * (η₂ - η₁)) =
      C (-1) * C (η₁ * η₂ * (1 + -(η₁ + η₂) + η₁ * η₂)) * C ((-(η₁ + η₂)) ^ 2 - 4 * (η₁ * η₂)) := by
    rw [← map_mul, ← map_mul, ← map_mul]; congr 1; ring
  have k3 : χ ((-(η₁ + η₂)) ^ 2 - 4 * (η₁ * η₂)) = 1 := by
    rw [show (-(η₁ + η₂)) ^ 2 - 4 * (η₁ * η₂) = (η₁ - η₂) ^ 2 by ring, hχ,
      RH.TwinPrime.Octic.qc_apply, quadraticChar_sq_one' (sub_ne_zero.2 h12)]
    norm_num
  rw [MulChar.mul_apply, MulChar.mul_apply, k3]
  have e : χ (-1) * (χ ((0 - 1) * (0 - η₁) * (0 - η₂)) * χ ((1 - 0) * (1 - η₁) * (1 - η₂)) *
      C ((η₁ - 0) * (η₁ - 1) * (η₁ - η₂)) * C ((η₂ - 0) * (η₂ - 1) * (η₂ - η₁)) * jac4 χ χ C C) =
      (χ (-1) * χ ((0 - 1) * (0 - η₁) * (0 - η₂)) * χ ((1 - 0) * (1 - η₁) * (1 - η₂))) *
        (C ((η₁ - 0) * (η₁ - 1) * (η₁ - η₂)) * C ((η₂ - 0) * (η₂ - 1) * (η₂ - η₁))) * jac4 χ χ C C := by
    ring
  rw [e, k1, k2]
  ring

/-- **The swap sum, degenerate split `g`** (a root at `0` or `1`, or a double root): `I(g) = 0`. -/
theorem I4_degen (χ C : MulChar F ℂ) (hχ1 : χ ≠ 1) (hχC : χ * C ≠ 1) (hχC2 : χ * (C * C) ≠ 1)
    {η₁ η₂ : F} (h : η₁ = 0 ∨ η₂ = 0 ∨ η₁ = 1 ∨ η₂ = 1 ∨ η₁ = η₂) :
    I4 χ C (-(η₁ + η₂)) (η₁ * η₂) = 0 := by
  have hsχ : ∑ u, χ u = 0 := MulChar.sum_eq_zero_of_ne_one hχ1
  have hsχn : ∑ u, χ (-u) = 0 := by
    rw [← hsχ]; exact Fintype.sum_equiv (Equiv.neg F) _ _ fun u => rfl
  have hsym : ∀ x y : F, I4 χ C (-(x + y)) (x * y) = I4 χ C (-(y + x)) (y * x) := fun x y => by
    rw [add_comm, mul_comm]
  have three : ∀ (β γ η : F) (Ψ : F → F → F → ℂ), η ≠ 0 → η ≠ 1 →
      (∀ b c d, χ (-d) * χ (1 + b + c + d) * C (res b c d β γ) =
        Ψ (cv b c d 0) (cv b c d 1) (cv b c d η)) →
      I4 χ C β γ = ∑ u, ∑ v, ∑ w, Ψ u v w := by
    intro β γ η Ψ hη0 hη1 hΨ
    rw [I4]
    simp_rw [hΨ]
    exact sum_cubic_three Ψ zero_ne_one (Ne.symm hη0) (Ne.symm hη1)
  have case0 : ∀ η : F, I4 χ C (-(0 + η)) (0 * η) = 0 := by
    intro η
    by_cases hη0 : η = 0
    · subst hη0
      rw [I4]
      have := sum_shift_c (fun b d => χ (-d) * C (d * d)) χ hsχ
      rw [← this]
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
      rw [res_cv]; ring_nf
    by_cases hη1 : η = 1
    · subst hη1
      rw [I4]
      have := sum_shift_c (fun b d => χ (-d) * C d) (fun u => (χ * C) u)
        (MulChar.sum_eq_zero_of_ne_one hχC)
      rw [← this]
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
      rw [res_cv, MulChar.mul_apply]; simp only [map_mul]; ring_nf
    · rw [three _ _ η (fun u v w => χ (-u) * C (u * w) * χ v) hη0 hη1 (fun b c d => by
        rw [res_cv, cv_zero, cv_one]; simp only [cv]; ring_nf)]
      refine sum_eq_zero fun u _ => ?_
      rw [sum_comm]
      refine sum_eq_zero fun w _ => ?_
      rw [← mul_sum, hsχ, mul_zero]
  have case1 : ∀ η : F, I4 χ C (-(1 + η)) (1 * η) = 0 := by
    intro η
    by_cases hη0 : η = 0
    · subst hη0
      rw [hsym]
      exact case0 1
    by_cases hη1 : η = 1
    · subst hη1
      rw [I4]
      have := sum_shift_c (fun b d => χ (-d)) (fun u => (χ * (C * C)) u)
        (MulChar.sum_eq_zero_of_ne_one hχC2)
      rw [← this]
      refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
      rw [res_cv, MulChar.mul_apply, MulChar.mul_apply]; simp only [map_mul]; ring_nf
    · rw [three _ _ η (fun u v w => χ (-u) * (χ v * C (v * w))) hη0 hη1 (fun b c d => by
        rw [res_cv, cv_zero, cv_one]; simp only [cv]; ring_nf)]
      simp_rw [← mul_sum]
      rw [← sum_mul, hsχn, zero_mul]
  rcases h with h | h | h | h | h
  · subst h; exact case0 η₂
  · subst h; rw [hsym]; exact case0 η₁
  · subst h; exact case1 η₂
  · subst h; rw [hsym]; exact case1 η₁
  · subst h
    by_cases hη0 : η₁ = 0
    · subst hη0; exact case0 0
    by_cases hη1 : η₁ = 1
    · subst hη1; exact case1 1
    rw [three _ _ η₁ (fun u v w => χ (-u) * C (w * w) * χ v) hη0 hη1 (fun b c d => by
      rw [res_cv, cv_zero, cv_one]; simp only [cv]; ring_nf)]
    refine sum_eq_zero fun u _ => ?_
    rw [sum_comm]
    refine sum_eq_zero fun w _ => ?_
    rw [← mul_sum, hsχ, mul_zero]

section SwapK

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra F K]

/-- **The swap sum, irreducible `g`**: residues of the cubic at `0`, `1` and the root `θ ∈ K` of `g`,
`I(g) = χ(g(0) g(1)) C(−g(0) g(1) disc g) J_K(χ, C)`. -/
theorem I4_irred (χ C : MulChar F ℂ) (hK : Module.finrank F K = 2) {θ : K}
    (hθ : ∀ a : F, algebraMap F K a ≠ θ) {β γ : F}
    (hh : θ ^ 2 + algebraMap F K β * θ + algebraMap F K γ = 0) :
    I4 χ C β γ = χ (γ * (1 + β + γ)) * C (-(γ * (1 + β + γ) * (β ^ 2 - 4 * γ))) *
      jacK (K := K) χ C := by
  set q := Fintype.card F with hq
  set r₂ := θ ^ q with hr₂
  have h22 : θ ^ (q ^ 2) = θ := by have := pow_card_pow_finrank (F := F) θ; rwa [hK] at this
  have hr₂q : r₂ ^ q = θ := by rw [hr₂, ← pow_mul, ← sq, h22]
  have hroot2 : r₂ ^ 2 + algebraMap F K β * r₂ + algebraMap F K γ = 0 := by
    have := congrArg (frob (F := F)) hh
    simpa only [map_add, map_mul, map_pow, AlgHom.commutes, map_zero, frob_apply, ← hq, ← hr₂]
      using this
  have hfix : r₂ ≠ θ := fun h => by obtain ⟨x, hx⟩ := frob_fixed θ h; exact hθ x hx
  have n12 : θ ≠ r₂ := fun h => hfix h.symm
  obtain ⟨hs, ht⟩ := vieta2 n12 hh hroot2
  have hθ0 : θ ≠ 0 := fun h => hθ 0 (by rw [map_zero, h])
  have hθ1 : θ ≠ 1 := fun h => hθ 1 (by rw [map_one, h])
  have hr0 : r₂ ≠ 0 := by rw [hr₂]; exact pow_ne_zero _ hθ0
  have hr1 : r₂ ≠ 1 := fun h => hθ1 (by rw [← hr₂q, h, one_pow])
  have hg1K : 1 + -(θ + r₂) + θ * r₂ ≠ 0 := by
    rw [show 1 + -(θ + r₂) + θ * r₂ = (1 - θ) * (1 - r₂) by ring]
    exact mul_ne_zero (sub_ne_zero.2 (Ne.symm hθ1)) (sub_ne_zero.2 (Ne.symm hr1))
  have hg1 : 1 + β + γ ≠ 0 := fun h => hg1K (by
    have : algebraMap F K (1 + β + γ) = 0 := by rw [h, map_zero]
    rwa [map_add, map_add, map_one, hs, ht] at this)
  have d1 : θ - 1 ≠ 0 := sub_ne_zero.2 hθ1
  have d2 : θ - r₂ ≠ 0 := sub_ne_zero.2 n12
  have d3 : r₂ - 1 ≠ 0 := sub_ne_zero.2 hr1
  have d4 : r₂ - θ ≠ 0 := sub_ne_zero.2 hfix
  have d5 : 1 - θ ≠ 0 := sub_ne_zero.2 (Ne.symm hθ1)
  have d6 : 1 - r₂ ≠ 0 := sub_ne_zero.2 (Ne.symm hr1)
  let cK : F → F → F → K → K := fun b c d x =>
    x ^ 3 + algebraMap F K b * x ^ 2 + algebraMap F K c * x + algebraMap F K d
  have hcq : ∀ b c d x, (cK b c d x) ^ q = cK b c d (x ^ q) := by
    intro b c d x
    show frob (F := F) (cK b c d x) = _
    simp only [cK, map_add, map_mul, map_pow, AlgHom.commutes, frob_apply, ← hq]
  set H : K := θ * (θ - 1) * (θ - r₂) with hH
  have hH0 : H ≠ 0 := mul_ne_zero (mul_ne_zero hθ0 d1) d2
  have hHq : H ^ q = r₂ * (r₂ - 1) * (r₂ - θ) := by
    show frob (F := F) H = _
    simp only [hH, map_mul, map_sub, map_one, frob_apply, ← hq, ← hr₂, hr₂q]
  have hres : ∀ b c d, res b c d β γ = Algebra.norm F (cK b c d θ) := by
    intro b c d
    apply (algebraMap F K).injective
    rw [map_res, hs, ht, res_cv, norm_two hK, ← hq, hcq, ← hr₂]
  have hNH : Algebra.norm F H = -(γ * (1 + β + γ) * (β ^ 2 - 4 * γ)) := by
    apply (algebraMap F K).injective
    rw [norm_two hK, ← hq, hHq]
    simp only [map_neg, map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, hs, ht, hH]
    ring
  have hlag : ∀ b c d, -d =
      γ * (1 - (1 + b + c + d) / (1 + β + γ) - Algebra.trace F K (cK b c d θ / H)) := by
    intro b c d
    apply (algebraMap F K).injective
    simp only [map_neg, map_mul, map_sub, map_one, map_div₀, map_add]
    rw [trace_two hK, ← hq, div_pow, hcq, hHq, ← hr₂, hs, ht]
    simp only [cK, hH]
    field_simp
    ring
  let e : F × F × F → F × K := fun p =>
    ((1 + p.1 + p.2.1 + p.2.2) / (1 + β + γ), cK p.1 p.2.1 p.2.2 θ / H)
  have hinj : Function.Injective e := by
    rintro ⟨b, c, d⟩ ⟨b', c', d'⟩ h
    simp only [e, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have e1 : (b - b') + (c - c') + (d - d') = 0 := by
      have := (div_left_inj' hg1).1 h1; linear_combination this
    have e2 : cK b c d θ = cK b' c' d' θ := (div_left_inj' hH0).1 h2
    simp only [cK] at e2
    have e3 : algebraMap F K (c - c' - β * (b - b')) * θ + algebraMap F K (d - d' - γ * (b - b')) = 0 := by
      simp only [map_sub, map_mul]
      linear_combination e2 - (algebraMap F K b - algebraMap F K b') * hh
    have hc : c - c' - β * (b - b') = 0 := by
      by_contra hne
      apply hθ (-(d - d' - γ * (b - b')) / (c - c' - β * (b - b')))
      rw [map_div₀, map_neg, div_eq_iff ((_root_.map_ne_zero _).2 hne)]
      linear_combination -e3
    have hd : d - d' - γ * (b - b') = 0 := by
      rw [hc, map_zero, zero_mul, zero_add] at e3
      exact (map_eq_zero_iff _ (algebraMap F K).injective).1 e3
    have hb : (b - b') * (1 + β + γ) = 0 := by linear_combination e1 - hc - hd
    have hbb : b = b' := sub_eq_zero.1 ((mul_eq_zero.1 hb).resolve_right hg1)
    subst hbb
    have hcc : c = c' := by linear_combination hc
    have hdd : d = d' := by linear_combination hd
    subst hcc; subst hdd; rfl
  have hbij : Function.Bijective e := by
    classical
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      RH.TwinPrime.HD.card_E (F := F) (E := K), hK, Nat.card_eq_fintype_card]
    ring
  have hpt : ∀ b c d, χ (-d) * χ (1 + b + c + d) * C (res b c d β γ) =
      χ (γ * (1 + β + γ)) * C (Algebra.norm F H) *
        (χ (1 - (e (b, c, d)).1 - Algebra.trace F K (e (b, c, d)).2) * χ (e (b, c, d)).1 *
          C (Algebra.norm F (e (b, c, d)).2)) := by
    intro b c d
    simp only [e]
    rw [hlag b c d, hres b c d]
    set y := (1 + b + c + d) / (1 + β + γ) with hydef
    set z := cK b c d θ / H with hzdef
    have hy : 1 + b + c + d = (1 + β + γ) * y := by rw [hydef]; field_simp
    have hz : cK b c d θ = H * z := by rw [hzdef]; field_simp
    rw [hy, hz]
    simp only [map_mul]
    ring
  calc I4 χ C β γ
      = ∑ p : F × F × F, χ (γ * (1 + β + γ)) * C (Algebra.norm F H) *
          (χ (1 - (e p).1 - Algebra.trace F K (e p).2) * χ (e p).1 * C (Algebra.norm F (e p).2)) := by
        rw [I4]
        simp only [Fintype.sum_prod_type]
        exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => hpt b c d
    _ = ∑ w : F × K, χ (γ * (1 + β + γ)) * C (Algebra.norm F H) *
          (χ (1 - w.1 - Algebra.trace F K w.2) * χ w.1 * C (Algebra.norm F w.2)) :=
        Fintype.sum_bijective _ hbij _ _ fun p => rfl
    _ = χ (γ * (1 + β + γ)) * C (-(γ * (1 + β + γ) * (β ^ 2 - 4 * γ))) * jacK (K := K) χ C := by
        rw [← mul_sum, jacK, Fintype.sum_prod_type, hNH]

/-- A monic quadratic with a root `θ ∉ F` in `K` has nonsquare discriminant (`q` odd). -/
theorem quad_nonsq (hF : ringChar F ≠ 2) {θ : K} (hθ : ∀ a : F, algebraMap F K a ≠ θ) {s t : F}
    (hh : θ ^ 2 + algebraMap F K s * θ + algebraMap F K t = 0) : ¬ IsSquare (s ^ 2 - 4 * t) := by
  have h2F : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h2K : (2 : K) ≠ 0 := by
    have := (_root_.map_ne_zero (algebraMap F K)).2 h2F; rwa [map_ofNat] at this
  rintro ⟨e, he⟩
  have he' : algebraMap F K (s ^ 2 - 4 * t) = algebraMap F K (e * e) := by rw [he]
  simp only [map_sub, map_mul, map_pow, map_ofNat] at he'
  have h2 : (2 * θ + algebraMap F K s - algebraMap F K e) * (2 * θ + algebraMap F K s + algebraMap F K e)
      = 0 := by linear_combination 4 * hh + he'
  rcases mul_eq_zero.1 h2 with h3 | h3
  · apply hθ ((e - s) / 2)
    rw [map_div₀, map_sub, map_ofNat, div_eq_iff h2K]
    linear_combination -h3
  · apply hθ ((-e - s) / 2)
    rw [map_div₀, map_sub, map_neg, map_ofNat, div_eq_iff h2K]
    linear_combination -h3

end SwapK

theorem qc_ne_one (hF : ringChar F ≠ 2) : RH.TwinPrime.Octic.qc F ≠ 1 := by
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hF
  have ha0 : a ≠ 0 := fun h => ha (h ▸ ⟨0, by ring⟩)
  intro h
  have := congrArg (fun φ : MulChar F ℂ => φ a) h
  simp only [RH.TwinPrime.Octic.qc_apply, quadraticChar_neg_one_iff_not_isSquare.2 ha,
    MulChar.one_apply (Ne.isUnit ha0)] at this
  norm_num at this

/-- A nontrivial additive character with `g(φ) ≠ 0` for a given nontrivial `φ`. -/
theorem exists_psi (φ : MulChar F ℂ) (hφ : φ ≠ 1) :
    ∃ ψ : AddChar F ℂ, ψ ≠ 1 ∧ gaussSum φ ψ ≠ 0 := by
  obtain ⟨ψ, hψ1⟩ : ∃ ψ : AddChar F ℂ, ψ 1 ≠ 1 := AddChar.exists_apply_ne_zero.2 one_ne_zero
  have hψ : ψ ≠ 1 := fun h => hψ1 (by rw [h, AddChar.one_apply])
  exact ⟨ψ, hψ, gaussSum_ne_zero_of_nontrivial (Nat.cast_ne_zero.2 Fintype.card_ne_zero) hφ
    (AddChar.IsPrimitive.of_ne_one hψ)⟩

/-- **The swap sum for every quadratic `g = X² + βX + γ`**:
`I(g) = C(−1) J(χ, χ, C, C) · (χC)(g(0) g(1)) · (Cχ)(disc g)`. -/
theorem I4_eq (hF : ringChar F ≠ 2) (C : MulChar F ℂ) (hχC : RH.TwinPrime.Octic.qc F * C ≠ 1)
    (hχC2 : RH.TwinPrime.Octic.qc F * (C * C) ≠ 1)
    (hC2 : RH.TwinPrime.Octic.qc F * (RH.TwinPrime.Octic.qc F * (C * C)) ≠ 1) (β γ : F) :
    I4 (RH.TwinPrime.Octic.qc F) C β γ = C (-1) * jac4 (RH.TwinPrime.Octic.qc F)
      (RH.TwinPrime.Octic.qc F) C C * ((RH.TwinPrime.Octic.qc F * C) (γ * (1 + β + γ)) *
        (C * RH.TwinPrime.Octic.qc F) (β ^ 2 - 4 * γ)) := by
  set χ := RH.TwinPrime.Octic.qc F with hχdef
  have hχ1 : χ ≠ 1 := qc_ne_one hF
  by_cases hr : ∃ η, η ^ 2 + β * η + γ = 0
  · obtain ⟨η₁, h1⟩ := hr
    obtain ⟨η₂, rfl, rfl⟩ : ∃ η₂, β = -(η₁ + η₂) ∧ γ = η₁ * η₂ :=
      ⟨-β - η₁, by ring, by linear_combination h1⟩
    by_cases hdeg : η₁ = 0 ∨ η₂ = 0 ∨ η₁ = 1 ∨ η₂ = 1 ∨ η₁ = η₂
    · rw [I4_degen χ C hχ1 hχC hχC2 hdeg]
      have hz : (η₁ * η₂ * (1 + -(η₁ + η₂) + η₁ * η₂)) * ((-(η₁ + η₂)) ^ 2 - 4 * (η₁ * η₂)) = 0 := by
        rcases hdeg with h | h | h | h | h <;> subst h <;> ring
      rcases mul_eq_zero.1 hz with h | h
      · rw [h, MulChar.map_zero]; ring
      · rw [h, MulChar.map_zero]; ring
    · push Not at hdeg
      obtain ⟨h0₁, h0₂, h1₁, h1₂, h12⟩ := hdeg
      exact I4_split χ C hχdef h0₁ h0₂ h1₁ h1₂ h12
  · push Not at hr
    obtain ⟨K, _, _, _, _, θ, hK, hθ, hθF⟩ :=
      exists_ext_root (Polynomial.C 1 * X ^ 2 + Polynomial.C β * X + Polynomial.C γ)
        (by rw [natDegree_quadratic one_ne_zero]) (by rw [natDegree_quadratic one_ne_zero]; norm_num)
        (fun x hx => hr x (by simpa [IsRoot] using hx))
    rw [natDegree_quadratic one_ne_zero] at hK
    simp only [map_add, map_mul, aeval_C, aeval_X, aeval_X_pow, map_one, one_mul] at hθ
    obtain ⟨ψ, hψ, hg⟩ := exists_psi _ hC2
    rw [I4_irred χ C hK hθF hθ, jacK_eq ψ hψ χ C hK hC2 hg]
    have hχd : χ (β ^ 2 - 4 * γ) = -1 := by
      rw [hχdef, RH.TwinPrime.Octic.qc_apply,
        quadraticChar_neg_one_iff_not_isSquare.2 (quad_nonsq hF hθF hθ)]
      norm_num
    rw [MulChar.mul_apply, MulChar.mul_apply, hχd,
      neg_eq_neg_one_mul (γ * (1 + β + γ) * (β ^ 2 - 4 * γ)), map_mul, map_mul, map_mul]
    ring

/-! ## `P₃` and `P₂` -/

/-- `P₃(D) = Σ_{f monic cubic} χ(−f(0) f(1)) D(disc f)`. -/
def P3 (D : MulChar F ℂ) : ℂ :=
  ∑ b, ∑ c, ∑ d, RH.TwinPrime.Octic.qc F (-d) * RH.TwinPrime.Octic.qc F (1 + b + c + d) *
    D (disc3 b c d)

/-- `P₂(D) = Σ_{g monic quadratic} χ(g(0) g(1)) D(disc g)`. -/
def P2 (D : MulChar F ℂ) : ℂ :=
  ∑ β, ∑ γ, RH.TwinPrime.Octic.qc F γ * RH.TwinPrime.Octic.qc F (1 + β + γ) * D (β ^ 2 - 4 * γ)

/-- **The swap**: by Dixon–Anderson, `C(−1) J₃(C) · P₃(C χ) = Σ_g I(g)`. -/
theorem P3_swap (hF : ringChar F ≠ 2) (C : MulChar F ℂ) (hC : C ≠ 1) (hC3 : C ^ 3 ≠ 1) :
    C (-1) * J3 C * P3 (C * RH.TwinPrime.Octic.qc F) =
      ∑ β, ∑ γ, I4 (RH.TwinPrime.Octic.qc F) C β γ := by
  have hpt : ∀ b c d, C (-1) * J3 C * (RH.TwinPrime.Octic.qc F (-d) *
      RH.TwinPrime.Octic.qc F (1 + b + c + d) * (C * RH.TwinPrime.Octic.qc F) (disc3 b c d)) =
      ∑ β, ∑ γ, RH.TwinPrime.Octic.qc F (-d) * RH.TwinPrime.Octic.qc F (1 + b + c + d) *
        C (res b c d β γ) := by
    intro b c d
    simp_rw [← mul_sum]
    rw [dixon_anderson hF C hC hC3 b c d, MulChar.mul_apply]
    ring
  calc C (-1) * J3 C * P3 (C * RH.TwinPrime.Octic.qc F)
      = ∑ b, ∑ c, ∑ d, ∑ β, ∑ γ, RH.TwinPrime.Octic.qc F (-d) *
          RH.TwinPrime.Octic.qc F (1 + b + c + d) * C (res b c d β γ) := by
        rw [P3, mul_sum]
        refine sum_congr rfl fun b _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun d _ => hpt b c d
    _ = ∑ β, ∑ γ, ∑ b, ∑ c, ∑ d, RH.TwinPrime.Octic.qc F (-d) *
          RH.TwinPrime.Octic.qc F (1 + b + c + d) * C (res b c d β γ) := by
        have := Finset.sum_comm (s := (univ : Finset (F × F × F))) (t := (univ : Finset (F × F)))
          (f := fun p r => RH.TwinPrime.Octic.qc F (-p.2.2) *
            RH.TwinPrime.Octic.qc F (1 + p.1 + p.2.1 + p.2.2) * C (res p.1 p.2.1 p.2.2 r.1 r.2))
        simpa only [Fintype.sum_prod_type] using this
    _ = ∑ β, ∑ γ, I4 (RH.TwinPrime.Octic.qc F) C β γ := rfl

/-! ## Dixon–Anderson for quadratics, and the `S₂` sums -/

section Quad2

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Algebra F K]

/-- **Dixon–Anderson, irreducible quadratic**: `Σ_t C(g(t)) = C(−disc g) Σ_{Tr z = 1} C(N z)`. -/
theorem da2_irred (C : MulChar F ℂ) (hK : Module.finrank F K = 2) {θ : K}
    (hθ : ∀ a : F, algebraMap F K a ≠ θ) {β γ : F}
    (hh : θ ^ 2 + algebraMap F K β * θ + algebraMap F K γ = 0) :
    ∑ t, C (t ^ 2 + β * t + γ) = C (-(β ^ 2 - 4 * γ)) * trNorm (E := K) C 1 := by
  set q := Fintype.card F with hq
  set r₂ := θ ^ q with hr₂
  have h22 : θ ^ (q ^ 2) = θ := by have := pow_card_pow_finrank (F := F) θ; rwa [hK] at this
  have hr₂q : r₂ ^ q = θ := by rw [hr₂, ← pow_mul, ← sq, h22]
  have hroot2 : r₂ ^ 2 + algebraMap F K β * r₂ + algebraMap F K γ = 0 := by
    have := congrArg (frob (F := F)) hh
    simpa only [map_add, map_mul, map_pow, AlgHom.commutes, map_zero, frob_apply, ← hq, ← hr₂]
      using this
  have hfix : r₂ ≠ θ := fun h => by obtain ⟨x, hx⟩ := frob_fixed θ h; exact hθ x hx
  have n12 : θ ≠ r₂ := fun h => hfix h.symm
  obtain ⟨hs, ht⟩ := vieta2 n12 hh hroot2
  have d1 : θ - r₂ ≠ 0 := sub_ne_zero.2 n12
  have d2 : r₂ - θ ≠ 0 := sub_ne_zero.2 hfix
  have hapow : ∀ t : F, (algebraMap F K t) ^ q = algebraMap F K t := fun t => by
    rw [← map_pow, hq, FiniteField.pow_card]
  let Z : F → K := fun t => (θ - algebraMap F K t) / (θ - r₂)
  have hZq : ∀ t, (Z t) ^ q = (r₂ - algebraMap F K t) / (r₂ - θ) := by
    intro t
    show frob (F := F) (Z t) = _
    simp only [Z, map_div₀, map_sub, frob_apply, ← hq, ← hr₂, hapow, hr₂q]
  have htr : ∀ t, Algebra.trace F K (Z t) = 1 := by
    intro t
    apply (algebraMap F K).injective
    rw [trace_two hK, ← hq, hZq, map_one]
    simp only [Z]
    field_simp
    ring
  have hnorm : ∀ t, t ^ 2 + β * t + γ = Algebra.norm F (θ - r₂) * Algebra.norm F (Z t) := by
    intro t
    apply (algebraMap F K).injective
    rw [map_mul, norm_two hK, norm_two hK, ← hq, hZq]
    rw [show (θ - r₂) ^ q = r₂ - θ by
      show frob (F := F) (θ - r₂) = _
      simp only [map_sub, frob_apply, ← hq, ← hr₂, hr₂q]]
    simp only [map_add, map_mul, map_pow, hs, ht, Z]
    field_simp
    ring
  have hNd : Algebra.norm F (θ - r₂) = -(β ^ 2 - 4 * γ) := by
    apply (algebraMap F K).injective
    rw [norm_two hK, ← hq]
    rw [show (θ - r₂) ^ q = r₂ - θ by
      show frob (F := F) (θ - r₂) = _
      simp only [map_sub, frob_apply, ← hq, ← hr₂, hr₂q]]
    simp only [map_neg, map_sub, map_mul, map_pow, map_ofNat, hs, ht]
    ring
  have hinj : Function.Injective Z := by
    intro t t' h
    simp only [Z] at h
    have := (div_left_inj' d1).1 h
    exact (algebraMap F K).injective (by linear_combination -this)
  have hcard : (univ.filter fun z : K => Algebra.trace F K z = 1).card = q := by
    have h1 := card_trace_one (htr 0)
    have h2 : Fintype.card K = q ^ 2 := by
      classical
      rw [RH.TwinPrime.HD.card_E (F := F) (E := K), hK, Nat.card_eq_fintype_card]
    rw [h2] at h1
    have : (univ.filter fun z : K => Algebra.trace F K z = 1).card * q = q * q := by rw [h1]; ring
    exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos this
  have himage : (univ : Finset F).image Z = univ.filter fun z : K => Algebra.trace F K z = 1 := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨t, -, rfl⟩ := mem_image.1 hz
      simp only [mem_filter, mem_univ, true_and]
      exact htr t
    · rw [hcard, card_image_of_injective _ hinj, card_univ]
  calc ∑ t, C (t ^ 2 + β * t + γ) = ∑ t, C (Algebra.norm F (θ - r₂)) * C (Algebra.norm F (Z t)) := by
        refine sum_congr rfl fun t _ => ?_
        rw [hnorm, map_mul]
    _ = C (-(β ^ 2 - 4 * γ)) * trNorm (E := K) C 1 := by
        rw [← mul_sum, trNorm, ← himage, sum_image fun x _ y _ h => hinj h, hNd]

end Quad2

/-- **Dixon–Anderson for quadratics**: `Σ_t C(t² + βt + γ) = C(−1) J(C, C) · C(disc) χ(disc)`. -/
theorem da2 (hF : ringChar F ≠ 2) (C : MulChar F ℂ) (hC2 : C ^ 2 ≠ 1) (β γ : F) :
    ∑ t, C (t ^ 2 + β * t + γ) =
      C (-1) * jacobiSum C C * (C (β ^ 2 - 4 * γ) * RH.TwinPrime.Octic.qc F (β ^ 2 - 4 * γ)) := by
  by_cases hr : ∃ η, η ^ 2 + β * η + γ = 0
  · obtain ⟨η₁, h1⟩ := hr
    obtain ⟨η₂, rfl, rfl⟩ : ∃ η₂, β = -(η₁ + η₂) ∧ γ = η₁ * η₂ :=
      ⟨-β - η₁, by ring, by linear_combination h1⟩
    have hdisc : (-(η₁ + η₂)) ^ 2 - 4 * (η₁ * η₂) = (η₂ - η₁) ^ 2 := by ring
    rw [hdisc]
    by_cases h12 : η₁ = η₂
    · subst h12
      have : ∑ t, C (t ^ 2 + -(η₁ + η₁) * t + η₁ * η₁) = ∑ u, (C ^ 2) u := by
        refine Fintype.sum_equiv (Equiv.subRight η₁) _ _ fun t => ?_
        simp only [Equiv.subRight_apply, MulChar.pow_apply' _ two_ne_zero, ← map_pow]
        congr 1; ring
      rw [this, MulChar.sum_eq_zero_of_ne_one hC2, sub_self]
      simp
    · have hD : η₂ - η₁ ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
      have hbij : Function.Bijective (fun x : F => η₁ + (η₂ - η₁) * x) :=
        ⟨fun x y h => mul_left_cancel₀ hD (add_left_cancel h),
          fun t => ⟨(t - η₁) / (η₂ - η₁), by field_simp; ring⟩⟩
      rw [← Fintype.sum_bijective _ hbij (fun x => C ((η₁ + (η₂ - η₁) * x) ^ 2 +
        -(η₁ + η₂) * (η₁ + (η₂ - η₁) * x) + η₁ * η₂)) _ fun x => rfl]
      have hq1 : RH.TwinPrime.Octic.qc F ((η₂ - η₁) ^ 2) = 1 := by
        rw [RH.TwinPrime.Octic.qc_apply, quadraticChar_sq_one' hD]; norm_num
      rw [hq1, mul_one, jacobiSum, mul_sum, sum_mul]
      refine sum_congr rfl fun x _ => ?_
      rw [show (η₁ + (η₂ - η₁) * x) ^ 2 + -(η₁ + η₂) * (η₁ + (η₂ - η₁) * x) + η₁ * η₂ =
        -1 * (x * (1 - x)) * (η₂ - η₁) ^ 2 by ring]
      simp only [map_mul]
      try ring
  · push Not at hr
    obtain ⟨K, _, _, _, _, θ, hK, hθ, hθF⟩ :=
      exists_ext_root (Polynomial.C 1 * X ^ 2 + Polynomial.C β * X + Polynomial.C γ)
        (by rw [natDegree_quadratic one_ne_zero]) (by rw [natDegree_quadratic one_ne_zero]; norm_num)
        (fun x hx => hr x (by simpa [IsRoot] using hx))
    rw [natDegree_quadratic one_ne_zero] at hK
    simp only [map_add, map_mul, aeval_C, aeval_X, aeval_X_pow, map_one, one_mul] at hθ
    obtain ⟨ψ, hψ, hg⟩ := exists_psi _ hC2
    have hχd : RH.TwinPrime.Octic.qc F (β ^ 2 - 4 * γ) = -1 := by
      rw [RH.TwinPrime.Octic.qc_apply,
        quadraticChar_neg_one_iff_not_isSquare.2 (quad_nonsq hF hθF hθ)]
      norm_num
    rw [da2_irred C hK hθF hθ, trNorm_quad ψ hψ C hC2 hg hK, hχd,
      neg_eq_neg_one_mul (β ^ 2 - 4 * γ), map_mul]
    ring

/-- `S₂(α, α', D) = Σ_g α(g(0)) α'(g(1)) D(disc g)`. -/
def S2 (α α' D : MulChar F ℂ) : ℂ := ∑ β, ∑ γ, α γ * α' (1 + β + γ) * D (β ^ 2 - 4 * γ)

/-- **Anderson's evaluation of `S₂`**: `S₂(α, α', C χ) · J(C, C) = J(α, α', C) · J(α C, α' C)`. -/
theorem S2_eq (hF : ringChar F ≠ 2) (α α' C : MulChar F ℂ) (hα : α ≠ 1) (hα' : α' ≠ 1)
    (hC2 : C ^ 2 ≠ 1) :
    C (-1) * jacobiSum C C * S2 α α' (C * RH.TwinPrime.Octic.qc F) =
      C (-1) * jac3 α α' C * jacobiSum (α * C) (α' * C) := by
  -- the swap through Dixon–Anderson for quadratics
  have h1 : C (-1) * jacobiSum C C * S2 α α' (C * RH.TwinPrime.Octic.qc F) =
      ∑ t, ∑ β, ∑ γ, α γ * α' (1 + β + γ) * C (t ^ 2 + β * t + γ) := by
    have hR : ∑ t, ∑ β, ∑ γ, α γ * α' (1 + β + γ) * C (t ^ 2 + β * t + γ) =
        ∑ β, ∑ γ, ∑ t, α γ * α' (1 + β + γ) * C (t ^ 2 + β * t + γ) := by
      rw [sum_comm]
      exact sum_congr rfl fun β _ => sum_comm
    rw [hR, S2, mul_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun γ _ => ?_
    rw [← mul_sum, da2 hF C hC2 β γ, MulChar.mul_apply]
    ring
  -- the three-point sums
  have hshift : ∀ (φ : MulChar F ℂ) (γ : F), ∑ β, φ (1 + β + γ) = ∑ u, φ u := fun φ γ =>
    Fintype.sum_equiv (Equiv.addRight (1 + γ)) _ _ fun β => by
      simp only [Equiv.coe_addRight]; try ring_nf
  have h2 : ∀ t, ∑ β, ∑ γ, α γ * α' (1 + β + γ) * C (t ^ 2 + β * t + γ) =
      α t * α' (1 - t) * C (t * (t - 1)) * jac3 α α' C := by
    intro t
    by_cases ht0 : t = 0
    · subst ht0
      rw [MulChar.map_zero, zero_mul, zero_mul, zero_mul, sum_comm]
      refine sum_eq_zero fun γ _ => ?_
      have : ∑ β, α γ * α' (1 + β + γ) * C (0 ^ 2 + β * 0 + γ) =
          α γ * C γ * ∑ β, α' (1 + β + γ) := by
        rw [mul_sum]; refine sum_congr rfl fun β _ => ?_; ring_nf
      rw [this, hshift, MulChar.sum_eq_zero_of_ne_one hα', mul_zero]
    by_cases ht1 : t = 1
    · subst ht1
      rw [sub_self, MulChar.map_zero, mul_zero, zero_mul, zero_mul, sum_comm]
      have : ∀ γ, ∑ β, α γ * α' (1 + β + γ) * C (1 ^ 2 + β * 1 + γ) =
          α γ * ∑ u, (α' * C) u := by
        intro γ
        rw [← hshift (α' * C) γ, mul_sum]
        refine sum_congr rfl fun β _ => ?_
        rw [MulChar.mul_apply]; ring_nf
      rw [sum_congr rfl fun γ _ => this γ, ← sum_mul, MulChar.sum_eq_zero_of_ne_one hα, zero_mul]
    · have key := sum_quad_split3 α α' C (a := 0) (b := 1) (c := t) zero_ne_one (Ne.symm ht0)
        (Ne.symm ht1)
      simp only [qv] at key
      rw [show ((0 : F) - 1) * (0 - t) = t by ring, show ((1 : F) - 0) * (1 - t) = 1 - t by ring,
        show (t - 0) * (t - 1) = t * (t - 1) by ring] at key
      rw [← key]
      refine sum_congr rfl fun β _ => sum_congr rfl fun γ _ => ?_
      ring_nf
  rw [h1, sum_congr rfl fun t _ => h2 t, jacobiSum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [show t * (t - 1) = -1 * (t * (1 - t)) by ring, map_mul, map_mul, MulChar.mul_apply,
    MulChar.mul_apply]
  ring

/-! ## Anderson's recursion `P₃ = J · P₂` -/

/-- `g(φ) g(φ') = q` for `φ φ' = 1`, `φ ≠ 1`, `φ'(−1) = 1`. -/
theorem gauss_pair (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (φ φ' : MulChar F ℂ) (h : φ * φ' = 1) (hφ : φ ≠ 1)
    (h1 : φ' (-1) = 1) : gaussSum φ ψ * gaussSum φ' ψ = Fintype.card F := by
  have hφ' : φ' = φ⁻¹ := eq_inv_of_mul_eq_one_right h
  have key := gaussSum_mul_gaussSum_eq_card hφ (AddChar.IsPrimitive.of_ne_one hψ)
  have key2 := mul_gaussSum_inv_eq_gaussSum φ⁻¹ ψ
  subst hφ'
  rw [h1, one_mul] at key2
  rw [← key2]
  exact key

/-- **Anderson's recursion** for an octic `C` with `C⁴ = χ`: `P₃(C χ) = J(χ₄, χ) · P₂(C χ)`, `χ₄ = χ C²`. -/
theorem P3_eq_J_P2 (hF : ringChar F ≠ 2) (C : MulChar F ℂ) (hC4 : C ^ 4 = RH.TwinPrime.Octic.qc F) :
    P3 (C * RH.TwinPrime.Octic.qc F) =
      jacobiSum (RH.TwinPrime.Octic.qc F * (C * C)) (RH.TwinPrime.Octic.qc F) *
        P2 (C * RH.TwinPrime.Octic.qc F) := by
  set χ := RH.TwinPrime.Octic.qc F with hχdef
  have hχ1 : χ ≠ 1 := qc_ne_one hF
  have hχχ : χ * χ = 1 := MulChar.ext fun a => by
    rw [MulChar.mul_apply, MulChar.one_apply_coe, hχdef, RH.TwinPrime.Octic.qc_apply, ← Int.cast_mul,
      ← sq, quadraticChar_sq_one a.ne_zero, Int.cast_one]
  have hC4' : C * C * (C * C) = χ := by
    rw [← hC4]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hC1 : C ≠ 1 := fun h => hχ1 (by rw [← hC4, h, one_pow])
  have hCC : C * C ≠ 1 := fun h => hχ1 (by rw [← hC4', h, one_mul])
  have hC2 : C ^ 2 ≠ 1 := by rw [sq]; exact hCC
  have hC3 : C ^ 3 ≠ 1 := fun h => hCC (by
    have : C = χ := by rw [← hC4, pow_succ, h, one_mul]
    rw [this, hχχ])
  have hχC : χ * C ≠ 1 := fun h => hCC (by
    have : C = χ := by
      calc C = χ * χ * C := by rw [hχχ, one_mul]
        _ = χ * (χ * C) := mul_assoc _ _ _
        _ = χ := by rw [h, mul_one]
    rw [this, hχχ])
  have hχ4 : χ * (C * C) ≠ 1 := fun h => hχ1 (by
    have : C * C = χ := by
      calc C * C = χ * χ * (C * C) := by rw [hχχ, one_mul]
        _ = χ * (χ * (C * C)) := mul_assoc _ _ _
        _ = χ := by rw [h, mul_one]
    rw [← hC4', this, hχχ])
  obtain ⟨ψ, hψ1⟩ : ∃ ψ : AddChar F ℂ, ψ 1 ≠ 1 := AddChar.exists_apply_ne_zero.2 one_ne_zero
  have hψ : ψ ≠ 1 := fun h => hψ1 (by rw [h, AddChar.one_apply])
  have hcard : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have ng : ∀ φ : MulChar F ℂ, φ ≠ 1 → gaussSum φ ψ ≠ 0 := fun φ hφ =>
    gaussSum_ne_zero_of_nontrivial hcard hφ (AddChar.IsPrimitive.of_ne_one hψ)
  -- Gauss-sum relations
  have R4 : gaussSum (C * C) ψ * jac4 χ χ C C = gaussSum χ ψ * gaussSum χ ψ * gaussSum C ψ * gaussSum C ψ := by
    have := gauss_jac4 ψ χ χ C C (by rw [hχχ, one_mul]; exact hCC)
    rw [hχχ, one_mul] at this
    exact this.symm
  have Rq : gaussSum (C ^ 3) ψ * jac3 (χ * C) (χ * C) C =
      gaussSum (χ * C) ψ * gaussSum (χ * C) ψ * gaussSum C ψ := by
    have e : C * (χ * C * (χ * C)) = C ^ 3 := by
      calc C * (χ * C * (χ * C)) = χ * χ * (C * (C * C)) := by ac_rfl
        _ = C ^ 3 := by rw [hχχ, one_mul, pow_three]
    have := gauss_jac3 ψ (χ * C) (χ * C) C (by rw [e]; exact hC3)
    rw [e] at this
    exact this.symm
  have R44 : gaussSum χ ψ * jacobiSum (χ * (C * C)) (χ * (C * C)) =
      gaussSum (χ * (C * C)) ψ * gaussSum (χ * (C * C)) ψ := by
    have e : χ * (C * C) * (χ * (C * C)) = χ := by
      calc χ * (C * C) * (χ * (C * C)) = χ * (χ * (C * C * (C * C))) := by ac_rfl
        _ = χ := by rw [hC4', hχχ, mul_one]
    have := jacobiSum_mul_nontrivial (χ := χ * (C * C)) (φ := χ * (C * C)) (by rw [e]; exact hχ1) ψ
    rwa [e] at this
  have RCC : gaussSum (C * C) ψ * jacobiSum C C = gaussSum C ψ * gaussSum C ψ :=
    jacobiSum_mul_nontrivial hCC ψ
  have R3 := gauss_cube ψ C hC3
  have RJ : gaussSum (C * C) ψ * jacobiSum (χ * (C * C)) χ = gaussSum (χ * (C * C)) ψ * gaussSum χ ψ := by
    have e : χ * (C * C) * χ = C * C := by
      calc χ * (C * C) * χ = χ * χ * (C * C) := by ac_rfl
        _ = C * C := by rw [hχχ, one_mul]
    have := jacobiSum_mul_nontrivial (χ := χ * (C * C)) (φ := χ) (by rw [e]; exact hCC) ψ
    rwa [e] at this
  have Rχ : jac3 χ χ C = gaussSum χ ψ * gaussSum χ ψ := by
    have := gauss_jac3 ψ χ χ C (by rw [hχχ, mul_one]; exact hC1)
    rw [hχχ, mul_one] at this
    apply mul_left_cancel₀ (ng C hC1)
    linear_combination -this
  have R55 : gaussSum (C * C) ψ * jacobiSum (χ * C) (χ * C) = gaussSum (χ * C) ψ * gaussSum (χ * C) ψ := by
    have e : χ * C * (χ * C) = C * C := by
      calc χ * C * (χ * C) = χ * χ * (C * C) := by ac_rfl
        _ = C * C := by rw [hχχ, one_mul]
    have := jacobiSum_mul_nontrivial (χ := χ * C) (φ := χ * C) (by rw [e]; exact hCC) ψ
    rwa [e] at this
  have RQ : gaussSum (χ * (C * C)) ψ * gaussSum (C * C) ψ = gaussSum χ ψ * gaussSum χ ψ := by
    have hm : C (-1) * C (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
    have hCC1 : (C * C) (-1) = 1 := by rw [MulChar.mul_apply, hm]
    have hχm : χ (-1) = 1 := by
      rw [← hC4']; simp only [MulChar.mul_apply, hm, one_mul]
    have p1 := gauss_pair ψ hψ (χ * (C * C)) (C * C) (by
      calc χ * (C * C) * (C * C) = χ * (C * C * (C * C)) := mul_assoc _ _ _
        _ = 1 := by rw [hC4', hχχ]) hχ4 hCC1
    have p2 := gauss_pair ψ hψ χ χ hχχ hχ1 hχm
    rw [p1, p2]
  -- the Jacobi sums as ratios of Gauss sums
  have hG1 := ng C hC1
  have hG2 := ng (C * C) hCC
  have hG3 := ng (C ^ 3) hC3
  have hGq := ng χ hχ1
  have hJ4 : jac4 χ χ C C = gaussSum χ ψ * gaussSum χ ψ * gaussSum C ψ * gaussSum C ψ / gaussSum (C * C) ψ := by
    rw [eq_div_iff hG2]; linear_combination R4
  have hjq : jac3 (χ * C) (χ * C) C = gaussSum (χ * C) ψ * gaussSum (χ * C) ψ * gaussSum C ψ / gaussSum (C ^ 3) ψ := by
    rw [eq_div_iff hG3]; linear_combination Rq
  have hJ44 : jacobiSum (χ * (C * C)) (χ * (C * C)) =
      gaussSum (χ * (C * C)) ψ * gaussSum (χ * (C * C)) ψ / gaussSum χ ψ := by
    rw [eq_div_iff hGq]; linear_combination R44
  have hJ3 : J3 C = gaussSum C ψ ^ 3 / gaussSum (C ^ 3) ψ := by
    rw [eq_div_iff hG3]; linear_combination -R3
  have hJJ : jacobiSum (χ * (C * C)) χ = gaussSum (χ * (C * C)) ψ * gaussSum χ ψ / gaussSum (C * C) ψ := by
    rw [eq_div_iff hG2]; linear_combination RJ
  have hJ55 : jacobiSum (χ * C) (χ * C) = gaussSum (χ * C) ψ * gaussSum (χ * C) ψ / gaussSum (C * C) ψ := by
    rw [eq_div_iff hG2]; linear_combination R55
  have hG6 : gaussSum (χ * (C * C)) ψ = gaussSum χ ψ * gaussSum χ ψ / gaussSum (C * C) ψ := by
    rw [eq_div_iff hG2]; linear_combination RQ
  have hJCC : jacobiSum C C = gaussSum C ψ * gaussSum C ψ / gaussSum (C * C) ψ := by
    rw [eq_div_iff hG2]; linear_combination RCC
  have eG : jac4 χ χ C C * jac3 (χ * C) (χ * C) C * jacobiSum (χ * (C * C)) (χ * (C * C)) =
      J3 C * jacobiSum (χ * (C * C)) χ * jac3 χ χ C * jacobiSum (χ * C) (χ * C) := by
    rw [hJ4, hjq, hJ44, hJ3, hJJ, Rχ, hJ55, hG6]
    field_simp
    try ring
  -- the three structural identities
  have e1 : C (-1) * J3 C * P3 (C * χ) = C (-1) * jac4 χ χ C C * S2 (χ * C) (χ * C) (C * χ) := by
    rw [P3_swap hF C hC1 hC3, S2, mul_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun γ _ => ?_
    rw [I4_eq hF C hχC hχ4 (by rw [← mul_assoc, hχχ, one_mul]; exact hCC) β γ, map_mul]
    try ring
  have e2 := S2_eq hF (χ * C) (χ * C) C hχC hχC hC2
  rw [show χ * C * C = χ * (C * C) from mul_assoc _ _ _] at e2
  have e3 : C (-1) * jacobiSum C C * P2 (C * χ) = C (-1) * jac3 χ χ C * jacobiSum (χ * C) (χ * C) :=
    S2_eq hF χ χ C hχ1 hχ1 hC2
  have hc : C (-1) ≠ 0 := by
    have hm : C (-1) * C (-1) = 1 := by rw [← map_mul, neg_one_mul, neg_neg, map_one]
    exact left_ne_zero_of_mul_eq_one hm
  have hJ3ne : J3 C ≠ 0 := by
    rw [hJ3]; exact div_ne_zero (pow_ne_zero _ hG1) hG3
  have hJCCne : jacobiSum C C ≠ 0 := by
    rw [hJCC]; exact div_ne_zero (mul_ne_zero hG1 hG1) hG2
  have key : C (-1) * J3 C * jacobiSum C C *
      (P3 (C * χ) - jacobiSum (χ * (C * C)) χ * P2 (C * χ)) = 0 := by
    linear_combination jacobiSum C C * e1 + jac4 χ χ C C * e2 -
      J3 C * jacobiSum (χ * (C * C)) χ * e3 + C (-1) * eG
  have := (mul_eq_zero.1 key).resolve_left (mul_ne_zero (mul_ne_zero hc hJ3ne) hJCCne)
  exact sub_eq_zero.1 this

/-- **Anderson's recursion, both octic characters**: for every `D` with `D⁴ = χ`,
`P₃(D) = J(χ D², χ) · P₂(D)`, `J(χ D², χ) = J(χ₄, χ)`. -/
theorem anderson_P3 (hF : ringChar F ≠ 2) (D : MulChar F ℂ) (hD4 : D ^ 4 = RH.TwinPrime.Octic.qc F) :
    P3 D = jacobiSum (RH.TwinPrime.Octic.qc F * (D * D)) (RH.TwinPrime.Octic.qc F) * P2 D := by
  set χ := RH.TwinPrime.Octic.qc F with hχdef
  have hχχ : χ * χ = 1 := MulChar.ext fun a => by
    rw [MulChar.mul_apply, MulChar.one_apply_coe, hχdef, RH.TwinPrime.Octic.qc_apply, ← Int.cast_mul,
      ← sq, quadraticChar_sq_one a.ne_zero, Int.cast_one]
  have h4 : (D * χ) ^ 4 = χ := by
    rw [mul_pow, hD4, show χ ^ 4 = (χ * χ) * (χ * χ) by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc], hχχ, one_mul, mul_one]
  have hD : D * χ * χ = D := by rw [mul_assoc, hχχ, mul_one]
  have hDD : D * χ * (D * χ) = D * D := by
    calc D * χ * (D * χ) = D * D * (χ * χ) := by ac_rfl
      _ = D * D := by rw [hχχ, mul_one]
  have := P3_eq_J_P2 hF (D * χ) h4
  rwa [hD, hDD] at this

end RH.TwinPrime.Anderson
