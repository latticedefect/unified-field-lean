import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.QuadricLines
import Vendor.Whole.Dec30.TwinPrime.CubicReduction

/-!
# The surface `W` when `q ≡ 2 mod 3`: `|W*| = (q − 2)²`, and the degree-3 twin count

When `𝔽_q` has no cube root of unity but `1` (`q ≡ 2 mod 3`), `X² + X + 1` is irreducible and `K = 𝔽_q[ω]` is the field
with `q²` elements. The involution `σ : ω ↦ ω² = −1 − ω` fixes `𝔽_q`, and `N z = z σ(z)`, `Tr z = z + σ(z)`.

* **Coordinates.** `x ↦ U = x₁(1 − ω) + x₂(−1 − 2ω)` is a bijection `𝔽_q² → K` with `N U = 3 Q(x)` and
  `Tr U³ = −27 P(x)`, so `W* = {(U, U') ≠ 0 : N U = N U', Tr U³ − Tr U'³ = 27}`.
* **The torus.** `T = {t : N t = 1}` has `q + 1` points (`card_T`, from the tree's `RH.PlaneJoins.binCount`:
  `a² − ab + b² = 1` is `y² + (3/4) z² = 1`, and `−3` is not a square). Writing `U = t U'` gives
  `|W*| = Σ_{t ∈ T} #{U' : Tr((t³ − 1) U'³) = 27}`.
* **An explicit cube root** (`exists_cube_root`): for `t ∈ T` with `t³ ≠ 1`, `s = δ/(t − 1)` (`δ = 1 + 2ω`) has
  `σ(s) = t s`, so `(t³ − 1) s³` is `σ`-odd, `= λ δ` with `λ ∈ 𝔽_q*`, and `λ = μ³`: `(s/μ)³ (t³ − 1) = δ`.
* **The line count** (`card_trace_cube`): if `v³ c = δ`, then `#{u : Tr(c u³) = ν} = q − 2` for every `ν ≠ 0`. Scaling by
  `𝔽_q*` makes the `q − 1` nonzero levels equal; the zero level is `1 + 3(q − 1)`.
* **`card_surfW`**: `|W*| = (q + 1 − 3)(q − 2) = (q − 2)²`.
* **`nine_card_twin_cubic_two`**: `9 · N₂(q, 3) = q (q² − q − 2)` when `q ≡ 2 mod 3`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime.CubicTorus

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `X² + X + 1`. -/
def cyc : F[X] := X ^ 2 + X + 1

theorem cyc_eq : (cyc : F[X]) = C 1 * X ^ 2 + C 1 * X + C 1 := by simp [cyc]

theorem aeval_cyc {A : Type*} [CommRing A] [Algebra F A] (x : A) : aeval x (cyc : F[X]) = x ^ 2 + x + 1 := by
  simp [cyc]

theorem cyc_monic : (cyc : F[X]).Monic := by rw [cyc_eq]; exact leadingCoeff_quadratic one_ne_zero

theorem cyc_natDegree : (cyc : F[X]).natDegree = 2 := by rw [cyc_eq]; exact natDegree_quadratic one_ne_zero

/-- With no cube root of unity but `1`, and `3 ≠ 0`, `X² + X + 1` is irreducible. -/
theorem cyc_irreducible (hcube : ∀ x : F, x ^ 3 = 1 → x = 1) (h3 : (3 : F) ≠ 0) :
    Irreducible (cyc : F[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [cyc_natDegree]; simp
  · intro x hx
    simp only [cyc, IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hx
    have h1 : x ^ 3 = 1 := by linear_combination (x - 1) * hx
    have := hcube x h1
    subst this
    apply h3; linear_combination hx

section Field

variable [hirr : Fact (Irreducible (cyc : F[X]))]

local notation "𝕂" => AdjoinRoot (cyc : F[X])

noncomputable instance : DecidableEq 𝕂 := Classical.decEq _

/-- `ω`, a root of `X² + X + 1`. -/
def ω : 𝕂 := AdjoinRoot.root cyc

theorem hω : (ω : 𝕂) ^ 2 + ω + 1 = 0 := by
  rw [← aeval_cyc (F := F), ω, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

/-- `σ : ω ↦ −1 − ω`. -/
def σ : 𝕂 →ₐ[F] 𝕂 := AdjoinRoot.liftAlgHom (cyc : F[X]) (Algebra.ofId F 𝕂) (-1 - ω) (by
  show eval₂ (algebraMap F 𝕂) (-1 - ω) (cyc : F[X]) = 0
  rw [← aeval_def, aeval_cyc]; linear_combination hω (F := F))

theorem σ_ω : σ (ω : 𝕂) = -1 - ω := AdjoinRoot.liftAlgHom_root _ _ _ _

theorem σ_alg (a : F) : σ (algebraMap F 𝕂 a) = algebraMap F 𝕂 a := σ.commutes a

theorem σ_σ (z : 𝕂) : σ (σ z) = z := by
  have h : (σ.comp σ : 𝕂 →ₐ[F] 𝕂) = AlgHom.id F 𝕂 := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    change σ (σ ω) = ω
    rw [σ_ω, map_sub, map_neg, map_one, σ_ω]; ring
  exact DFunLike.congr_fun h z

theorem alg_inj : Function.Injective (algebraMap F 𝕂) := (algebraMap F 𝕂).injective

theorem no_root (c : F) : ¬ IsRoot (cyc : F[X]) c := by
  intro hroot
  have := degree_eq_one_of_irreducible_of_root hirr.out hroot
  rw [degree_eq_natDegree cyc_monic.ne_zero, cyc_natDegree] at this
  norm_num at this

theorem ω_ne_alg (c : F) : (ω : 𝕂) ≠ algebraMap F 𝕂 c := by
  intro h
  have : algebraMap F 𝕂 (eval c cyc) = 0 := by
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, aeval_cyc, ← h, hω]
  exact no_root (F := F) c ((map_eq_zero_iff _ alg_inj).1 this)

/-- The coordinates `(a, b) ↦ a + b ω`. -/
def e (ab : F × F) : 𝕂 := algebraMap F 𝕂 ab.1 + algebraMap F 𝕂 ab.2 * ω

theorem e_injective : Function.Injective (e : F × F → 𝕂) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [e] at h
  by_cases hb : b = b'
  · subst hb
    have : algebraMap F 𝕂 a = algebraMap F 𝕂 a' := by linear_combination h
    rw [alg_inj this]
  · exfalso
    have hb' : algebraMap F 𝕂 b - algebraMap F 𝕂 b' ≠ 0 := sub_ne_zero.2 (fun h' => hb (alg_inj h'))
    apply ω_ne_alg ((a' - a) / (b - b'))
    rw [map_div₀, map_sub, map_sub]
    field_simp
    linear_combination h

theorem e_surjective : Function.Surjective (e : F × F → 𝕂) := by
  intro z
  obtain ⟨p, hp, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq cyc_monic z
  have hdeg : p.natDegree ≤ 1 := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · have := natDegree_lt_natDegree hp0 hp
      rw [cyc_natDegree] at this; omega
  refine ⟨(p.coeff 0, p.coeff 1), ?_⟩
  conv_rhs => rw [eq_X_add_C_of_natDegree_le_one hdeg]
  simp only [e, ω, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  ring

noncomputable instance : Fintype 𝕂 := Fintype.ofBijective _ ⟨e_injective, e_surjective⟩

theorem card_K : Fintype.card 𝕂 = Fintype.card F ^ 2 := by
  rw [← Fintype.card_of_bijective ⟨e_injective, e_surjective⟩, Fintype.card_prod, sq]

theorem e_neg (ab : F × F) : -e ab = e (-ab.1, -ab.2) := by
  simp only [e, map_neg]; ring

theorem σ_e (ab : F × F) : σ (e ab) = e (ab.1 - ab.2, -ab.2) := by
  simp only [e, map_add, map_mul, σ_alg, σ_ω, map_sub, map_neg]; ring

/-- `σ`-fixed elements are in `𝔽_q`. -/
theorem eq_alg_of_σ (h2 : (2 : F) ≠ 0) {z : 𝕂} (hz : σ z = z) : ∃ a : F, z = algebraMap F 𝕂 a := by
  obtain ⟨⟨a, b⟩, rfl⟩ := e_surjective z
  rw [σ_e] at hz
  have h := e_injective hz
  simp only [Prod.mk.injEq] at h
  have hb : b = 0 := by
    have : (2 : F) * b = 0 := by linear_combination -h.2
    exact (mul_eq_zero.1 this).resolve_left h2
  exact ⟨a, by simp [e, hb]⟩

/-- `δ = 1 + 2ω`, with `σ δ = −δ`. -/
def δ : 𝕂 := 1 + 2 * ω

theorem σ_δ : σ (δ : 𝕂) = -δ := by
  simp only [δ, map_add, map_one, map_mul, map_ofNat, σ_ω]; ring

theorem δ_ne_zero : (δ : 𝕂) ≠ 0 := by
  have h1 : (δ : 𝕂) = e (1, 2) := by simp only [δ, e, map_one, map_ofNat]
  have h0 : (0 : 𝕂) = e (0, 0) := by simp [e]
  rw [h1, h0]; intro h
  have := e_injective h
  simp at this

/-- `σ`-odd elements are `𝔽_q`-multiples of `δ`. -/
theorem eq_δ_of_σ (z : 𝕂) (hz : σ z = -z) : ∃ l : F, z = algebraMap F 𝕂 l * δ := by
  obtain ⟨⟨a, b⟩, rfl⟩ := e_surjective z
  rw [σ_e, e_neg] at hz
  have h := e_injective hz
  simp only [Prod.mk.injEq] at h
  refine ⟨a, ?_⟩
  have hb : b = 2 * a := by linear_combination -h.1
  simp only [e, δ, hb, map_mul, map_ofNat]; ring

/-- The trace `z + σ z`. -/
def Tr (z : 𝕂) : 𝕂 := z + σ z

/-- The norm `z σ z`. -/
def N (z : 𝕂) : 𝕂 := z * σ z

theorem Tr_alg_mul (a : F) (z : 𝕂) : Tr (algebraMap F 𝕂 a * z) = algebraMap F 𝕂 a * Tr z := by
  simp only [Tr, map_mul, σ_alg]; ring

theorem Tr_sub (z w : 𝕂) : Tr z - Tr w = Tr (z - w) := by
  simp only [Tr, map_sub]; ring

theorem σ_Tr (z : 𝕂) : σ (Tr z) = Tr z := by
  simp only [Tr, map_add, σ_σ]; ring

theorem Tr_zero : Tr (0 : 𝕂) = 0 := by simp [Tr]

theorem Tr_eq_zero_iff (z : 𝕂) : Tr z = 0 ↔ σ z = -z := by
  simp only [Tr]; constructor <;> intro h <;> linear_combination h

theorem N_mul (z w : 𝕂) : N (z * w) = N z * N w := by
  simp only [N, map_mul]; ring

theorem σ_eq_zero_iff {z : 𝕂} : σ z = 0 ↔ z = 0 := by
  constructor
  · intro h; rw [← σ_σ z, h, map_zero]
  · rintro rfl; exact map_zero _

theorem N_eq_zero_iff (z : 𝕂) : N z = 0 ↔ z = 0 := by
  simp only [N, mul_eq_zero, σ_eq_zero_iff, or_self]

theorem N_e (ab : F × F) : N (e ab) = algebraMap F 𝕂 (ab.1 ^ 2 - ab.1 * ab.2 + ab.2 ^ 2) := by
  rw [N, σ_e]
  simp only [e, map_add, map_sub, map_mul, map_pow, map_neg]
  linear_combination (-(algebraMap F 𝕂 ab.2) ^ 2) * hω (F := F)

/-- `−3` is not a square. -/
theorem not_isSquare_neg_three (h2 : (2 : F) ≠ 0) : ¬ IsSquare (-3 : F) := by
  rintro ⟨s, hs⟩
  apply no_root (F := F) ((s - 1) / 2)
  rw [IsRoot.def, ← coe_aeval_eq_eval, aeval_cyc]
  field_simp
  linear_combination -hs

/-- **The torus has `q + 1` points.** -/
theorem card_T (hF : ringChar F ≠ 2) :
    ((univ.filter fun t : 𝕂 => N t = 1).card : ℤ) = Fintype.card F + 1 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h3 : (3 : F) ≠ 0 := by
    intro h; apply not_isSquare_neg_three h2; rw [show (-3 : F) = 0 * 0 by rw [h]; ring]; exact ⟨0, rfl⟩
  rw [card_filter, Nat.cast_sum]
  rw [← Fintype.sum_bijective e ⟨e_injective, e_surjective⟩
    (fun ab : F × F => ((if N (e ab) = 1 then 1 else 0 : ℕ) : ℤ)) _ (fun _ => rfl)]
  have hN : ∀ ab : F × F, (N (e ab) = 1 ↔ ab.1 ^ 2 - ab.1 * ab.2 + ab.2 ^ 2 = 1) := by
    intro ab; rw [N_e, ← map_one (algebraMap F 𝕂)]; exact (alg_inj).eq_iff
  simp_rw [hN]
  push_cast
  rw [Fintype.sum_prod_type' (fun a b => if a ^ 2 - a * b + b ^ 2 = 1 then (1 : ℤ) else 0)]
  -- `(a, b) ↦ (2a − b, b)`: `4(a² − ab + b²) = (2a − b)² + 3b²`
  have hsub : ∀ b : F, ∑ a : F, (if a ^ 2 - a * b + b ^ 2 = 1 then (1 : ℤ) else 0) =
      ∑ y : F, (if 1 * y ^ 2 + 3 * b ^ 2 = 4 then (1 : ℤ) else 0) := by
    intro b
    refine Fintype.sum_bijective (fun a => 2 * a - b) ?_ _ _ fun a => if_congr ?_ rfl rfl
    · refine ⟨fun a a' h => mul_left_cancel₀ h2 (by simpa using h), fun y => ⟨(y + b) / 2, ?_⟩⟩
      field_simp; ring
    · constructor
      · intro h; linear_combination 4 * h
      · intro h; apply mul_left_cancel₀ h4; linear_combination h
  rw [sum_comm, sum_congr rfl fun b _ => hsub b, sum_comm]
  rw [RH.PlaneJoins.binCount hF one_ne_zero h3 4, RH.PlaneJoins.nuQ, if_neg h4]
  have hchi : quadraticChar F (-(1 * 3)) = -1 := by
    rw [quadraticChar_neg_one_iff_not_isSquare, one_mul]
    exact not_isSquare_neg_three h2
  rw [hchi]; ring

/-! ## Cube roots -/

theorem cube_bijective (hcube : ∀ x : F, x ^ 3 = 1 → x = 1) : Function.Bijective (fun x : F => x ^ 3) := by
  refine Finite.injective_iff_bijective.1 fun x y h => ?_
  by_cases hy : y = 0
  · subst hy; simpa using h
  · have : (x / y) ^ 3 = 1 := by rw [div_pow, h, div_self (pow_ne_zero 3 hy)]
    have := hcube _ this
    rwa [div_eq_one_iff_eq hy] at this

theorem cube_eq_iff (m w : 𝕂) : w ^ 3 = m ^ 3 ↔ w = m ∨ w = m * ω ∨ w = m * (-1 - ω) := by
  have key : (w - m) * (w - m * ω) * (w - m * (-1 - ω)) = w ^ 3 - m ^ 3 := by
    linear_combination (m ^ 2 * (m - w)) * hω (F := F)
  constructor
  · intro h
    have h0 : (w - m) * (w - m * ω) * (w - m * (-1 - ω)) = 0 := by rw [key, h, sub_self]
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inl (sub_eq_zero.1 h2)
      · exact Or.inr (Or.inl (sub_eq_zero.1 h2))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h1))
  · intro h
    have h0 : (w - m) * (w - m * ω) * (w - m * (-1 - ω)) = 0 := by
      rcases h with rfl | rfl | rfl <;> ring
    rw [key] at h0; exact sub_eq_zero.1 h0

theorem ω_ne_one : (ω : 𝕂) ≠ 1 := by
  have := ω_ne_alg (F := F) 1; rwa [map_one] at this

theorem ω_ne_neg_two : (ω : 𝕂) ≠ -2 := by
  have := ω_ne_alg (F := F) (-2); rwa [map_neg, map_ofNat] at this

theorem ω_ne_σω (h2 : (2 : F) ≠ 0) : (ω : 𝕂) ≠ -1 - ω := by
  intro h
  apply ω_ne_alg (F := F) (-1 / 2)
  have h2' : (2 : 𝕂) ≠ 0 := by
    have := (map_ne_zero_iff (algebraMap F 𝕂) alg_inj).2 h2; rwa [map_ofNat] at this
  rw [map_div₀, map_neg, map_one, map_ofNat]
  field_simp
  linear_combination h

theorem card_cube_roots (h2 : (2 : F) ≠ 0) {m : 𝕂} (hm : m ≠ 0) :
    (univ.filter fun w : 𝕂 => w ^ 3 = m ^ 3).card = 3 := by
  have hset : (univ.filter fun w : 𝕂 => w ^ 3 = m ^ 3) = {m, m * ω, m * (-1 - ω)} := by
    ext w; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, cube_eq_iff]
  rw [hset]
  have h1 : m ≠ m * ω := fun h => ω_ne_one (F := F) (mul_left_cancel₀ hm (by rw [mul_one]; exact h.symm))
  have h2' : m ≠ m * (-1 - ω) := fun h => ω_ne_neg_two (F := F) (by
    have := mul_left_cancel₀ hm (show m * 1 = m * (-1 - ω) by rw [mul_one]; exact h)
    linear_combination this)
  have h3' : m * ω ≠ m * (-1 - ω) := fun h => ω_ne_σω h2 (mul_left_cancel₀ hm h)
  rw [card_insert_of_notMem (by simp [h1, h2']), card_insert_of_notMem (by simp [h3']), card_singleton]

/-- **An explicit cube root**: for `t ∈ T` with `t³ ≠ 1`, `δ = v³ (t³ − 1)` with `v = δ / ((t − 1) μ)`. -/
theorem exists_cube_root (h2 : (2 : F) ≠ 0) (hcube : ∀ x : F, x ^ 3 = 1 → x = 1) {t : 𝕂} (ht : N t = 1)
    (ht3 : t ^ 3 ≠ 1) : ∃ v : 𝕂, v ≠ 0 ∧ v ^ 3 * (t ^ 3 - 1) = δ := by
  have ht0 : t ≠ 0 := by rintro rfl; simp [N] at ht
  have ht1 : t - 1 ≠ 0 := by intro h; apply ht3; rw [sub_eq_zero.1 h, one_pow]
  have h1t : 1 - t ≠ 0 := by intro h; apply ht1; linear_combination -h
  have hσt : σ t = t⁻¹ := by rw [N] at ht; exact eq_inv_of_mul_eq_one_right ht
  have hs0 : δ / (t - 1) ≠ 0 := div_ne_zero δ_ne_zero ht1
  have hσs : σ (δ / (t - 1)) = t * (δ / (t - 1)) := by
    rw [map_div₀, σ_δ, map_sub, map_one, hσt]
    field_simp
    ring
  have hσy : σ ((t ^ 3 - 1) * (δ / (t - 1)) ^ 3) = -((t ^ 3 - 1) * (δ / (t - 1)) ^ 3) := by
    rw [map_mul, map_sub, map_pow, map_pow, map_one, hσt, hσs]
    field_simp
    ring
  obtain ⟨l, hl⟩ := eq_δ_of_σ _ hσy
  have hy0 : (t ^ 3 - 1) * (δ / (t - 1)) ^ 3 ≠ 0 := mul_ne_zero (sub_ne_zero.2 ht3) (pow_ne_zero 3 hs0)
  have hl0 : l ≠ 0 := by rintro rfl; apply hy0; rw [hl]; simp
  obtain ⟨μ, hμ⟩ := (cube_bijective hcube).2 l
  simp only at hμ
  have hμ0 : μ ≠ 0 := by rintro rfl; apply hl0; rw [← hμ]; ring
  have hμ0' : algebraMap F 𝕂 μ ≠ 0 := (map_ne_zero_iff _ alg_inj).2 hμ0
  refine ⟨δ / (t - 1) / algebraMap F 𝕂 μ, div_ne_zero hs0 hμ0', ?_⟩
  have hμ3 : algebraMap F 𝕂 μ ^ 3 = algebraMap F 𝕂 l := by rw [← map_pow, hμ]
  rw [div_pow, hμ3]
  have hl0' : algebraMap F 𝕂 l ≠ 0 := (map_ne_zero_iff _ alg_inj).2 hl0
  rw [div_mul_eq_mul_div, div_eq_iff hl0', mul_comm _ (t ^ 3 - 1), hl, mul_comm]

/-! ## The line count -/

theorem Tr_scale (c u : 𝕂) (μ : F) :
    Tr (c * (algebraMap F 𝕂 μ * u) ^ 3) = algebraMap F 𝕂 (μ ^ 3) * Tr (c * u ^ 3) := by
  rw [← Tr_alg_mul, map_pow]; congr 1; ring

/-- **`#{u : Tr(c u³) = ν} = q − 2`** for `ν ≠ 0`, when `v³ c = δ`. -/
theorem card_trace_cube (h2 : (2 : F) ≠ 0) (hcube : ∀ x : F, x ^ 3 = 1 → x = 1) {c v₀ : 𝕂} (hv₀ : v₀ ≠ 0)
    (hc : v₀ ^ 3 * c = δ) {ν : F} (hν : ν ≠ 0) :
    ((univ.filter fun u : 𝕂 => Tr (c * u ^ 3) = algebraMap F 𝕂 ν).card : ℤ) = Fintype.card F - 2 := by
  set f : F → ℤ := fun ν' => ((univ.filter fun u : 𝕂 => Tr (c * u ^ 3) = algebraMap F 𝕂 ν').card : ℤ)
    with hf
  -- (a) the nonzero levels are equal
  have hlevel : ∀ ν₁ ν₂ : F, ν₁ ≠ 0 → ν₂ ≠ 0 → f ν₁ = f ν₂ := by
    intro ν₁ ν₂ h₁ h₂
    obtain ⟨μ, hμ⟩ := (cube_bijective hcube).2 (ν₂ / ν₁)
    simp only at hμ
    have hμ0 : μ ≠ 0 := by rintro rfl; apply div_ne_zero h₂ h₁; rw [← hμ]; ring
    have hμ0' : algebraMap F 𝕂 μ ≠ 0 := (map_ne_zero_iff _ alg_inj).2 hμ0
    simp only [hf]
    congr 1
    refine card_bij (fun u _ => algebraMap F 𝕂 μ * u) (fun u hu => ?_) (fun u _ u' _ h => mul_left_cancel₀ hμ0' h)
      (fun u' hu' => ⟨u' / algebraMap F 𝕂 μ, ?_, by field_simp⟩)
    · simp only [mem_filter, mem_univ, true_and] at hu ⊢
      rw [Tr_scale, hu, ← map_mul, hμ, div_mul_cancel₀ _ h₁]
    · simp only [mem_filter, mem_univ, true_and] at hu' ⊢
      have := Tr_scale c (u' / algebraMap F 𝕂 μ) μ
      rw [mul_div_cancel₀ _ hμ0', hu', hμ] at this
      apply mul_left_cancel₀ ((map_ne_zero_iff _ alg_inj).2 (div_ne_zero h₂ h₁))
      rw [← this, ← map_mul, div_mul_cancel₀ _ h₁]
  -- (b) the levels add up to `q²`
  have htotal : ∑ ν' : F, f ν' = (Fintype.card F : ℤ) ^ 2 := by
    simp only [hf, card_filter, Nat.cast_sum]
    rw [sum_comm]
    have : ∀ u : 𝕂, ∑ ν' : F, (((if Tr (c * u ^ 3) = algebraMap F 𝕂 ν' then 1 else 0 : ℕ)) : ℤ) = 1 := by
      intro u
      obtain ⟨a, ha⟩ := eq_alg_of_σ h2 (σ_Tr (c * u ^ 3))
      rw [ha]
      simp_rw [(alg_inj).eq_iff]
      simp
    rw [sum_congr rfl fun u _ => this u, sum_const, card_univ, card_K]; push_cast; ring
  -- (c) the zero level
  have hzero : f 0 = 1 + 3 * ((Fintype.card F : ℤ) - 1) := by
    have hc' : c = δ / v₀ ^ 3 := by rw [eq_div_iff (pow_ne_zero 3 hv₀), mul_comm, hc]
    have hmem : ∀ w : 𝕂, Tr (c * (v₀ * w) ^ 3) = algebraMap F 𝕂 0 ↔ σ (w ^ 3) = w ^ 3 := by
      intro w
      rw [map_zero, Tr_eq_zero_iff, hc', mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 3 hv₀),
        map_mul, σ_δ]
      constructor
      · intro h; exact mul_left_cancel₀ (neg_ne_zero.2 δ_ne_zero) (by rw [h]; ring)
      · intro h; rw [h]; ring
    have hcount : f 0 = ((univ.filter fun w : 𝕂 => σ (w ^ 3) = w ^ 3).card : ℤ) := by
      simp only [hf]
      congr 1
      refine card_bij (fun w _ => w / v₀) (fun w hw => ?_) (fun w _ w' _ h => ?_) (fun w hw => ⟨v₀ * w, ?_, ?_⟩)
      · simp only [mem_filter, mem_univ, true_and] at hw ⊢
        rw [← hmem]; rwa [mul_div_cancel₀ _ hv₀]
      · exact (div_left_inj' hv₀).1 h
      · simp only [mem_filter, mem_univ, true_and] at hw ⊢; exact (hmem w).2 hw
      · field_simp
    rw [hcount]
    -- fibre over `a ∈ 𝔽_q`
    have hfib : ((univ.filter fun w : 𝕂 => σ (w ^ 3) = w ^ 3).card : ℤ) =
        ∑ a : F, ((univ.filter fun w : 𝕂 => w ^ 3 = algebraMap F 𝕂 a).card : ℤ) := by
      simp only [card_filter, Nat.cast_sum]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      by_cases hw : σ (w ^ 3) = w ^ 3
      · obtain ⟨a, ha⟩ := eq_alg_of_σ h2 hw
        rw [if_pos hw, ha]; simp_rw [(alg_inj).eq_iff]; simp
      · rw [if_neg hw]; push_cast
        refine (sum_eq_zero fun a _ => if_neg fun h => hw (by rw [h, σ_alg])).symm
    rw [hfib, ← sum_erase_add _ _ (mem_univ (0 : F))]
    have h0 : ((univ.filter fun w : 𝕂 => w ^ 3 = algebraMap F 𝕂 0).card : ℤ) = 1 := by
      have : (univ.filter fun w : 𝕂 => w ^ 3 = algebraMap F 𝕂 0) = {0} := by
        ext w; simp [map_zero, pow_eq_zero_iff]
      rw [this, card_singleton]; rfl
    have h3 : ∀ a ∈ univ.erase (0 : F), ((univ.filter fun w : 𝕂 => w ^ 3 = algebraMap F 𝕂 a).card : ℤ) = 3 := by
      intro a ha
      obtain ⟨μ, hμ⟩ := (cube_bijective hcube).2 a
      simp only at hμ
      have hμ0 : μ ≠ 0 := by rintro rfl; apply ne_of_mem_erase ha; rw [← hμ]; ring
      rw [← hμ, map_pow, card_cube_roots h2 ((map_ne_zero_iff _ alg_inj).2 hμ0)]; rfl
    rw [sum_congr rfl h3, h0, sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
      Nat.cast_sub Fintype.card_pos]
    push_cast; ring
  -- (d) assemble
  have hsplit : ∑ ν' : F, f ν' = f 0 + ((Fintype.card F : ℤ) - 1) * f ν := by
    rw [← sum_erase_add _ _ (mem_univ (0 : F)), add_comm]
    congr 1
    rw [sum_congr rfl fun ν' hν' => hlevel ν' ν (ne_of_mem_erase hν') hν, sum_const,
      card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hq : (1 : ℤ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have key : ((Fintype.card F : ℤ) - 1) * f ν = ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 2) := by
    linear_combination htotal - hsplit - hzero
  exact mul_left_cancel₀ (by linarith) key

/-! ## The surface -/

/-- `x ↦ U = x₁(1 − ω) + x₂(−1 − 2ω)`. -/
def U (x : F × F) : 𝕂 := algebraMap F 𝕂 x.1 * (1 - ω) + algebraMap F 𝕂 x.2 * (-1 - 2 * ω)

theorem σ_U (x : F × F) :
    σ (U x) = algebraMap F 𝕂 x.1 * (2 + ω) + algebraMap F 𝕂 x.2 * (1 + 2 * ω) := by
  simp only [U, map_add, map_mul, map_sub, map_neg, map_one, map_ofNat, σ_alg, σ_ω]; ring

theorem N_U (x : F × F) : N (U x) = algebraMap F 𝕂 (3 * cQ x) := by
  rw [N, σ_U]
  simp only [U, cQ, map_mul, map_add, map_pow, map_ofNat]
  linear_combination (-(algebraMap F 𝕂 x.1 + 2 * algebraMap F 𝕂 x.2) ^ 2) * hω (F := F)

theorem Tr_U3 (x : F × F) : Tr (U x ^ 3) = algebraMap F 𝕂 (-27 * cP x) := by
  rw [Tr, map_pow, σ_U]
  simp only [U, cP, map_mul, map_add, map_neg, map_ofNat]
  linear_combination (9 * algebraMap F 𝕂 x.1 * (algebraMap F 𝕂 x.1 + 2 * algebraMap F 𝕂 x.2) ^ 2) * hω (F := F)

theorem U_eq_e (x : F × F) : U x = e (x.1 - x.2, -x.1 - 2 * x.2) := by
  simp only [U, e, map_sub, map_neg, map_mul, map_ofNat]; ring

theorem U_bijective (h3 : (3 : F) ≠ 0) : Function.Bijective (U : F × F → 𝕂) := by
  have hL : Function.Bijective (fun x : F × F => (x.1 - x.2, -x.1 - 2 * x.2)) := by
    refine ⟨fun x y h => ?_, fun ab => ⟨((2 * ab.1 - ab.2) / 3, -(ab.1 + ab.2) / 3), ?_⟩⟩
    · simp only [Prod.mk.injEq] at h
      have h1 : (3 : F) * x.2 = 3 * y.2 := by linear_combination -h.2 - h.1
      have h2' := mul_left_cancel₀ h3 h1
      exact Prod.ext (by linear_combination h.1 + h2') h2'
    · ext <;> field_simp <;> ring
  have : (U : F × F → 𝕂) = e ∘ (fun x : F × F => (x.1 - x.2, -x.1 - 2 * x.2)) := funext U_eq_e
  rw [this]; exact Function.Bijective.comp (⟨e_injective, e_surjective⟩ : Function.Bijective (e : F × F → 𝕂)) hL

theorem U_zero : U (0 : F × F) = 0 := by simp [U]

theorem U_eq_zero_iff (h3 : (3 : F) ≠ 0) (x : F × F) : U x = 0 ↔ x = 0 := by
  rw [← U_zero]; exact (U_bijective h3).1.eq_iff

/-- **`|W*| = (q − 2)²`** when `q ≡ 2 mod 3`. -/
theorem card_surfW (hF : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0) (hcube : ∀ x : F, x ^ 3 = 1 → x = 1) :
    ((surfW : Finset ((F × F) × (F × F))).card : ℤ) = ((Fintype.card F : ℤ) - 2) ^ 2 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h27 : (27 : F) ≠ 0 := by
    rw [show (27 : F) = 3 * 3 * 3 by norm_num]; exact mul_ne_zero (mul_ne_zero h3 h3) h3
  have h27K : algebraMap F 𝕂 27 ≠ 0 := (map_ne_zero_iff _ alg_inj).2 h27
  -- (i) to `K`
  set S : Finset (𝕂 × 𝕂) := univ.filter fun w => w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ N w.1 = N w.2 ∧
    Tr (w.1 ^ 3) - Tr (w.2 ^ 3) = algebraMap F 𝕂 27 with hS
  have hi : (surfW : Finset ((F × F) × (F × F))).card = S.card := by
    refine card_bij (fun w _ => (U w.1, U w.2)) (fun w hw => ?_) (fun w _ w' _ h => ?_) (fun w hw => ?_)
    · simp only [surfW, hS, mem_filter, mem_univ, true_and] at hw ⊢
      obtain ⟨hx, hy, hQ, hP⟩ := hw
      refine ⟨fun h => hx ((U_eq_zero_iff h3 _).1 h), fun h => hy ((U_eq_zero_iff h3 _).1 h), ?_, ?_⟩
      · rw [N_U, N_U, hQ]
      · rw [Tr_U3, Tr_U3, ← map_sub, hP]; congr 1; ring
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext ((U_bijective h3).1 h.1) ((U_bijective h3).1 h.2)
    · obtain ⟨w1, w2⟩ := w
      obtain ⟨x, rfl⟩ := (U_bijective h3).2 w1
      obtain ⟨y, rfl⟩ := (U_bijective h3).2 w2
      refine ⟨(x, y), ?_, rfl⟩
      simp only [surfW, hS, mem_filter, mem_univ, true_and] at hw ⊢
      obtain ⟨h1, h2', hN, hT⟩ := hw
      refine ⟨fun h => h1 (by rw [h, U_zero]), fun h => h2' (by rw [h, U_zero]), ?_, ?_⟩
      · rw [N_U, N_U] at hN; exact mul_left_cancel₀ h3 (alg_inj hN)
      · rw [Tr_U3, Tr_U3, ← map_sub] at hT
        have := alg_inj hT
        apply mul_left_cancel₀ h27; linear_combination this
  -- (ii) `U = t U'`
  set S' : Finset (𝕂 × 𝕂) := univ.filter fun p => N p.1 = 1 ∧ p.2 ≠ 0 ∧
    Tr ((p.1 ^ 3 - 1) * p.2 ^ 3) = algebraMap F 𝕂 27 with hS'
  have hii : S.card = S'.card := by
    refine card_nbij' (fun p => (p.1 / p.2, p.2)) (fun p => (p.1 * p.2, p.2)) (fun p hp => ?_) (fun p hp => ?_)
      (fun p hp => ?_) (fun p hp => ?_)
    · simp only [hS, hS', mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hp ⊢
      obtain ⟨h1, h2', hN, hT⟩ := hp
      have hN2 : N p.2 ≠ 0 := fun h => h2' ((N_eq_zero_iff _).1 h)
      refine ⟨?_, h2', ?_⟩
      · apply mul_right_cancel₀ hN2; rw [← N_mul, div_mul_cancel₀ _ h2', hN, one_mul]
      · rw [← hT, Tr_sub]; congr 1; field_simp
    · simp only [hS, hS', mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hp ⊢
      obtain ⟨hN, h2', hT⟩ := hp
      have ht0 : p.1 ≠ 0 := by rintro h; rw [h] at hN; simp [N] at hN
      refine ⟨mul_ne_zero ht0 h2', h2', by rw [N_mul, hN, one_mul], ?_⟩
      rw [← hT, Tr_sub]; congr 1; ring
    · simp only [hS, mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hp
      ext <;> simp [div_mul_cancel₀ _ hp.2.1]
    · simp only [hS', mem_filter, mem_univ, true_and, coe_filter, Set.mem_setOf_eq] at hp
      ext <;> simp [mul_div_cancel_right₀ _ hp.2.1]
  -- (iii) sum over the torus
  set T : Finset 𝕂 := univ.filter fun t : 𝕂 => N t = 1 with hT
  have hiii : (S'.card : ℤ) = ∑ t ∈ T, if t ^ 3 = 1 then 0 else ((Fintype.card F : ℤ) - 2) := by
    rw [hS', card_filter, Nat.cast_sum, Fintype.sum_prod_type, ← sum_filter_add_sum_filter_not univ
      (fun t : 𝕂 => N t = 1)]
    have hout : ∑ t ∈ univ.filter (fun t : 𝕂 => ¬ N t = 1), ∑ u : 𝕂,
        (((if N (t, u).1 = 1 ∧ (t, u).2 ≠ 0 ∧ Tr (((t, u).1 ^ 3 - 1) * (t, u).2 ^ 3) = algebraMap F 𝕂 27
          then 1 else 0 : ℕ)) : ℤ) = 0 := by
      refine sum_eq_zero fun t ht => sum_eq_zero fun u _ => ?_
      rw [mem_filter] at ht; simp [ht.2]
    rw [hout, add_zero, ← hT]
    refine sum_congr rfl fun t ht => ?_
    rw [hT, mem_filter] at ht
    by_cases ht3 : t ^ 3 = 1
    · rw [if_pos ht3]
      refine sum_eq_zero fun u _ => ?_
      simp only [ht3, sub_self, zero_mul, Tr_zero]
      rw [if_neg]; · rfl
      rintro ⟨-, -, h⟩; exact h27K h.symm
    · rw [if_neg ht3]
      obtain ⟨v, hv0, hv⟩ := exists_cube_root h2 hcube ht.2 ht3
      rw [← card_trace_cube h2 hcube hv0 hv h27, card_filter, Nat.cast_sum]
      refine sum_congr rfl fun u _ => ?_
      simp only [ht.2, true_and]
      by_cases hu : u = 0
      · subst hu
        rw [if_neg (by simp), if_neg (by
          simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, Tr_zero]; exact fun h => h27K h.symm)]
      · simp only [hu, ne_eq, not_false_eq_true, true_and]
  -- (iv) the cube roots of unity in `T`
  have hT3 : T.filter (fun t => t ^ 3 = 1) = {1, ω, -1 - ω} := by
    ext t
    simp only [hT, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, h⟩
      have := (cube_eq_iff (F := F) 1 t).1 (by rw [h, one_pow])
      simpa using this
    · rintro (rfl | rfl | rfl)
      · exact ⟨by simp [N], by ring⟩
      · refine ⟨by rw [N, σ_ω]; linear_combination -hω (F := F), by linear_combination (ω - 1) * hω (F := F)⟩
      · refine ⟨by rw [N, map_sub, map_neg, map_one, σ_ω]; linear_combination -hω (F := F), ?_⟩
        linear_combination (-(ω + 2)) * hω (F := F)
  have hcard3 : ((T.filter fun t => t ^ 3 = 1).card : ℤ) = 3 := by
    rw [hT3]
    have := card_cube_roots (F := F) h2 (one_ne_zero (α := 𝕂))
    have hset : (univ.filter fun w : 𝕂 => w ^ 3 = 1 ^ 3) = {1, 1 * ω, 1 * (-1 - ω)} := by
      ext w; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, cube_eq_iff]
    rw [hset] at this; simp only [one_mul] at this; rw [this]; rfl
  rw [hi, hii, hiii, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
  have hTcard := card_T (F := F) hF
  rw [← hT] at hTcard
  have hsplit : ((T.filter fun t => ¬ t ^ 3 = 1).card : ℤ) = (T.card : ℤ) - 3 := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (card_filter_add_card_filter_not (s := T)
      (fun t : 𝕂 => t ^ 3 = 1))
    push_cast at h
    linarith
  rw [hsplit, hTcard]; ring

end Field

theorem cubeRoots_one_of (hcube : ∀ x : F, x ^ 3 = 1 → x = 1) : cubeRoots (1 : F) = 1 := by
  unfold cubeRoots
  rw [card_eq_one]
  refine ⟨1, ?_⟩
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨hcube x, fun h => by rw [h]; ring⟩

open Classical in
/-- **The twin count of `𝔽_q[t]` in degree 3, `q ≡ 2 mod 3`**: `9 · N₂(q, 3) = q (q² − q − 2)`. -/
theorem nine_card_twin_cubic_two (hF : ringChar F ≠ 2) (h3 : (3 : F) ≠ 0)
    (hcube : ∀ x : F, x ^ 3 = 1 → x = 1) :
    9 * ((univ.filter fun t : F × F × F => IsTwinPairFq (cubicPoly t)).card : ℤ) =
      Fintype.card F * ((Fintype.card F : ℤ) ^ 2 - Fintype.card F - 2) := by
  haveI : Fact (Irreducible (cyc : F[X])) := ⟨cyc_irreducible hcube h3⟩
  rw [nine_card_twin_cubic h3, card_surfW hF h3 hcube, cubeRoots_one_of hcube]
  push_cast; ring

end RH.TwinPrime.CubicTorus
