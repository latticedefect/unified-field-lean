import Vendor.Whole.Dec29.WeilES.TowerOne

/-!
# Weight-12 Eichler–Shimura as the input to `TowerLefschetz`, and the tower from its first floor

Tom, 2026-12-29: "one on weight-12 Eichler–Shimura from FLT's weight-2 version".

**FLT's weight-2 relation holds by construction.** In `Vendor/FLT/Definitions/Def_ModularCurve_CharLFrobeniusGeomLevelUnconditional.lean`,
`heckeFibreGeomLevelUnconditional` is *defined* as `F + V`, where `V = frobeniusPullbackGeomLevelUnconditional` sends a
place `v` to `ℓ · verOnPlaces(v)` and `verOnPlaces` is a chosen left inverse of `frobOnPlaces`. So `V ∘ F = ℓ`
(`frobeniusPullbackGeomLevelUnconditional_pushforward`) and
`ModularCurve.eichlerShimura_special_fibre_geom_level_unconditional` (`F∘F − T∘F + ℓ = 0` on divisors) is `rw` and `abel`.
The content of Eichler–Shimura there is the identification of that fibre with the reduction of the Hecke correspondence
`T_ℓ`, which is Kronecker's congruence `Φ_ℓ(X, Y) ≡ (X^ℓ − Y)(X − Y^ℓ) mod ℓ`. That is proved in the tree
(`RH.KroneckerVanishing.modularCurve_kroneckerCongruence`, Dec18, discharged into `RH.MixedEichlerShimura` by
`KroneckerDoors` and into 27 theorems by `RH.KroneckerFill`), and Eichler–Shimura on `J₀` is proved in the FLT tree
(`ModularCurve_frobeniusQuadratic_JZero`, `Vendor/FLT/P2M/Sol`). So weight 2 is a theorem here; only this one wrapper is
formal. The weight-`k` form of the formal step is `congruence_relation_formal` below;
it carries no `τ`. In weight 12 the relation must be read on the parabolic `H¹` with `Sym¹⁰` coefficients, together with
the Hecke eigenvalue `τ(p)` there.

**The named inputs, in their standard form.**
* `EichlerShimura12 p F V T`: on `H¹_par` of the `j`-line with `Sym¹⁰` coefficients, a 2-dimensional space
  (`dim S₁₂ = 1`), the Eichler–Shimura congruence relation `T_p = F + V` with `V ∘ F = p¹¹`, the Hecke eigenvalue
  `T_p = τ(p)` (Eichler–Shimura isomorphism `H¹_par ⊗ ℂ ≅ S₁₂ ⊕ S̄₁₂`, `S₁₂ = ℂΔ`), and Poincaré duality `det F = p¹¹`.
  A statement about a 2-dimensional Frobenius module only: it does not mention `towerSum`, and it holds for the companion
  matrix of `X² − τ(p)X + p¹¹` at every `p` (`eichlerShimura12_companion`).
* `LefschetzH1 p F`: the Grothendieck–Lefschetz trace formula on the `(A, B)` surface,
  `towerSum p n = −(pⁿ − 1)(1 + Tr Fⁿ)` (`H¹_c = Eis ⊕ H¹_par`, Frobenius `1` on the Eisenstein line, `pⁿ − 1` the
  `𝔾_m`-fibre). It does not mention `τ`.

**Proved here.**
* `trace_of_eichlerShimura12`: the congruence relation, the eigenvalue and the determinant force `Tr F = τ(p)`
  (Cayley–Hamilton: `(τ(p) − Tr F) F = 0` and `F ≠ 0`); `trace_pow_of_eichlerShimura12`: `Tr Fⁿ = αⁿ + βⁿ`.
* **`towerLefschetz_of_eichlerShimura12`**: `EichlerShimura12` and `LefschetzH1` give `TowerLefschetz p`, every prime `p`.
* `towerLefschetz_iff_eichlerShimura12`: the converse, so the two named statements are exactly what the tower needs.
* `TowerShape p` (`H¹_c = 1 ⊕` a rank-2 piece of determinant `p¹¹`, trace left free) and `TowerOne p` (`n = 1`):
  **`towerLefschetz_iff_shape_and_one`**, and **`towerLefschetz_of_shape_small`**: at `p ∈ {5, …, 19}` the shape alone
  gives `TowerLefschetz p` (the first floor is the kernel's `lefschetz_tau`, `RH.WeilES.towerSum_one_small`).
* **`towerLefschetz_of_lefschetzH1_small`**: at `p ∈ {5, …, 19}`, the trace formula with Poincaré duality
  (`det F = p¹¹`) gives `TowerLefschetz p` with no Hecke operator: the kernel's first floor stands in for `T_p = τ(p)`.
* `towerShape_of_multiset`, `lefschetzH1_of_multiset`: the same inputs in the multiset form of `RH.TauSheaf.Sym10Sheaf`
  and `RH.TauWeilII.htr_of_towerPointSide` (`towerSum p n = −(pⁿ − 1) Σ_{z ∈ H} zⁿ` with `H = {1, γ₁, γ₂}`).
-/

set_option autoImplicit false

noncomputable section

open RH.TowerCancellation RH.Rank16Holonomy

namespace RH.WeilES

/-! ## The formal step of FLT's relation, in any weight -/

/-- **The formal congruence step**: `T = F + V` and `V F = q` give `F F − T F + q = 0`, in any ring. FLT's
`eichlerShimura_special_fibre_geom_level_unconditional` is this with `q = ℓ` on divisors; in weight `k`, `q = p^{k−1}`. -/
theorem congruence_relation_formal {R : Type*} [Ring R] (F V T q : R) (hT : T = F + V) (hVF : V * F = q) :
    F * F - T * F + q = 0 := by
  rw [hT, add_mul, hVF]; abel

/-! ## `2 × 2` Frobenius modules -/

/-- Cayley–Hamilton for `2 × 2` matrices: `M² = (Tr M) M − (det M) 1`. -/
theorem sq_fin_two (M : Matrix (Fin 2) (Fin 2) ℂ) : M ^ 2 = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := Matrix.aeval_self_charpoly M
  rw [Matrix.charpoly_fin_two] at h
  simp only [map_add, map_sub, map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one] at h
  rw [← sub_eq_zero, ← h]
  simp only [smul_mul_assoc, one_mul, Matrix.trace, Matrix.det_fin_two]
  abel

/-- **`Tr Mⁿ = γ₁ⁿ + γ₂ⁿ`** for the roots `γ₁, γ₂` of `X² − (Tr M) X + det M`. -/
theorem trace_pow_eq_of_roots (M : Matrix (Fin 2) (Fin 2) ℂ) (γ₁ γ₂ : ℂ) (h1 : γ₁ + γ₂ = M.trace)
    (h2 : γ₁ * γ₂ = M.det) : ∀ m, (M ^ m).trace = γ₁ ^ m + γ₂ ^ m
  | 0 => by simp [Matrix.trace_one]; norm_num
  | 1 => by simp [h1]
  | m + 2 => by
    have hs : M ^ (m + 2) = M.trace • M ^ (m + 1) - M.det • M ^ m := by
      rw [pow_add, sq_fin_two, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, pow_succ]
    rw [hs, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, trace_pow_eq_of_roots M γ₁ γ₂ h1 h2 (m + 1),
      trace_pow_eq_of_roots M γ₁ γ₂ h1 h2 m, ← h1, ← h2, smul_eq_mul, smul_eq_mul]
    ring

/-- The roots of `X² − tX + d` in `ℂ`. -/
theorem exists_roots (t d : ℂ) : ∃ γ₁ γ₂ : ℂ, γ₁ + γ₂ = t ∧ γ₁ * γ₂ = d := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (t ^ 2 - 4 * d) (by norm_num : 0 < 2)
  exact ⟨(t + s) / 2, (t - s) / 2, by ring, by linear_combination (-1 / 4 : ℂ) * hs⟩

/-! ## The weight-12 Eichler–Shimura relation and the trace formula -/

/-- **The Eichler–Shimura relation in weight 12 at `p`**, on `H¹_par` of the `j`-line with `Sym¹⁰` coefficients (a
2-dimensional space since `dim S₁₂ = 1`), with Frobenius `F`, Verschiebung `V` and the Hecke operator `T = T_p`:
* `T_p = F + V`, the congruence relation (Kronecker's `T_p ≡ Frob + Frob^t mod p` on the `Sym¹⁰` sheaf);
* `V ∘ F = p¹¹` (`V^* F^* = p` on `H¹` of each fibre, so `p¹⁰` on `Sym¹⁰`, and `p` more from the correspondence);
* `T_p = τ(p)`: the Eichler–Shimura isomorphism `H¹_par ⊗ ℂ ≅ S₁₂ ⊕ S̄₁₂`, `S₁₂ = ℂΔ`, `T_p Δ = τ(p) Δ`;
* `det F = p¹¹`: Poincaré duality, the cup product `H¹_par × H¹_par → ℚ_ℓ(−11)` perfect and alternating. -/
def EichlerShimura12 (p : ℕ) (F V T : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  T = F + V ∧ V * F = ((p : ℂ) ^ 11) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    T = ((tau p : ℤ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧ F.det = (p : ℂ) ^ 11

/-- **The Grothendieck–Lefschetz trace formula for `Sym¹⁰` on the `(A, B)` surface**: for every `n ≥ 1`,
`towerSum p n = −(pⁿ − 1)(1 + Tr Fⁿ)`, with `H¹_c` of the `j`-line the Eisenstein line (Frobenius `1`) plus `H¹_par`
(Frobenius `F`), `H⁰_c = H²_c = 0`, and `pⁿ − 1` the `𝔾_m`-fibre of `(A, B) ↦ j`. -/
def LefschetzH1 (p : ℕ) [Fact p.Prime] (F : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ n, 1 ≤ n → (towerSum p n : ℂ) = -((p : ℂ) ^ n - 1) * (1 + (F ^ n).trace)

/-- **The congruence relation, the eigenvalue and Poincaré duality force `Tr F = τ(p)`.** -/
theorem trace_of_eichlerShimura12 {p : ℕ} (hp : p ≠ 0) {F V T : Matrix (Fin 2) (Fin 2) ℂ}
    (h : EichlerShimura12 p F V T) : F.trace = ((tau p : ℤ) : ℂ) := by
  obtain ⟨hT, hVF, hTt, hdet⟩ := h
  have hV : V = ((tau p : ℤ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - F := by rw [← hTt, hT]; abel
  have h1 : F ^ 2 = ((tau p : ℤ) : ℂ) • F - ((p : ℂ) ^ 11) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hV, sub_mul, smul_mul_assoc, one_mul] at hVF
    rw [sq, ← hVF]
    abel
  have h2 : (((tau p : ℤ) : ℂ) - F.trace) • F = 0 := by
    have h3 := h1.symm.trans (sq_fin_two F)
    rw [hdet] at h3
    rw [sub_smul, sub_eq_zero]
    exact sub_left_injective h3
  have hq : (p : ℂ) ^ 11 ≠ 0 := pow_ne_zero 11 (Nat.cast_ne_zero.2 hp)
  have hF0 : F ≠ 0 := by
    rintro rfl
    rw [Matrix.det_zero] at hdet
    exact hq hdet.symm
  rcases smul_eq_zero.1 h2 with h | h
  · exact (sub_eq_zero.1 h).symm
  · exact absurd h hF0

/-- **`Tr Fⁿ = αⁿ + βⁿ`** with `α + β = τ(p)`, `αβ = p¹¹`. -/
theorem trace_pow_of_eichlerShimura12 {p : ℕ} (hp : p ≠ 0) {F V T : Matrix (Fin 2) (Fin 2) ℂ}
    (h : EichlerShimura12 p F V T) (n : ℕ) : (F ^ n).trace = (powSum (tau p) ((p : ℤ) ^ 11) n : ℂ) := by
  obtain ⟨γ₁, γ₂, h1, h2⟩ := exists_roots ((tau p : ℤ) : ℂ) (((p : ℤ) ^ 11 : ℤ) : ℂ)
  rw [powSum_eq (tau p) ((p : ℤ) ^ 11) γ₁ γ₂ h1 h2 n]
  refine trace_pow_eq_of_roots F γ₁ γ₂ (by rw [h1, trace_of_eichlerShimura12 hp h]) ?_ n
  rw [h2, h.2.2.2]
  push_cast
  ring

/-- **Weight-12 Eichler–Shimura and the Lefschetz trace formula give the tower identity**, at every prime `p`. -/
theorem towerLefschetz_of_eichlerShimura12 (p : ℕ) [hp : Fact p.Prime] {F V T : Matrix (Fin 2) (Fin 2) ℂ}
    (h : EichlerShimura12 p F V T) (hL : LefschetzH1 p F) : TowerLefschetz p := by
  intro n hn
  have e := hL n hn
  rw [trace_pow_of_eichlerShimura12 hp.out.ne_zero h n] at e
  apply Int.cast_injective (α := ℂ)
  rw [e]
  push_cast
  ring

/-! ## Tests: the module statement is about a 2-dimensional module only, and the pair is exactly the tower -/

/-- The companion matrix of `X² − tX + d`. -/
def companion (t d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, -d; 1, t]

theorem companion_trace (t d : ℂ) : (companion t d).trace = t := by
  simp [companion, Matrix.trace_fin_two]

theorem companion_det (t d : ℂ) : (companion t d).det = d := by
  simp [companion, Matrix.det_fin_two]

/-- **The module statement holds at every `p`, with no point count**: the companion matrix of `X² − τ(p)X + p¹¹`, with
`V = τ(p) − F` and `T = τ(p)`, satisfies `EichlerShimura12`. So `EichlerShimura12` carries no information about
`towerSum`; all of it is in `LefschetzH1`. -/
theorem eichlerShimura12_companion (p : ℕ) :
    EichlerShimura12 p (companion ((tau p : ℤ) : ℂ) ((p : ℂ) ^ 11))
      (((tau p : ℤ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - companion ((tau p : ℤ) : ℂ) ((p : ℂ) ^ 11))
      (((tau p : ℤ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  refine ⟨by abel, ?_, rfl, companion_det _ _⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [companion, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

/-- **The pair is exactly the tower identity**: `TowerLefschetz p` holds iff some 2-dimensional Frobenius module satisfies
weight-12 Eichler–Shimura and the Lefschetz trace formula. -/
theorem towerLefschetz_iff_eichlerShimura12 (p : ℕ) [hp : Fact p.Prime] :
    TowerLefschetz p ↔ ∃ F V T : Matrix (Fin 2) (Fin 2) ℂ, EichlerShimura12 p F V T ∧ LefschetzH1 p F := by
  refine ⟨fun hT => ⟨_, _, _, eichlerShimura12_companion p, fun n hn => ?_⟩,
    fun ⟨F, V, T, h, hL⟩ => towerLefschetz_of_eichlerShimura12 p h hL⟩
  rw [trace_pow_of_eichlerShimura12 hp.out.ne_zero (eichlerShimura12_companion p) n, hT n hn]
  push_cast
  ring

/-! ## The shape and the first floor -/

/-- **The shape of `H¹_c`** (Eichler–Shimura without the trace): the Eisenstein root `1` and a rank-2 piece with
determinant `p¹¹` (Poincaré duality), its trace left free: `towerSum p n = −(pⁿ − 1)(1 + γ₁ⁿ + γ₂ⁿ)`, `γ₁γ₂ = p¹¹`. -/
def TowerShape (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ γ₁ γ₂ : ℂ, γ₁ * γ₂ = (p : ℂ) ^ 11 ∧
    ∀ n, 1 ≤ n → (towerSum p n : ℂ) = -((p : ℂ) ^ n - 1) * (1 + (γ₁ ^ n + γ₂ ^ n))

/-- **The first floor**: `towerSum p 1 = (p − 1)(−1 − τ(p))`, the `n = 1` instance of `TowerLefschetz`. -/
def TowerOne (p : ℕ) [Fact p.Prime] : Prop :=
  towerSum p 1 = ((p : ℤ) - 1) * (-1 - tau p)

/-- **The tower is its shape and its first floor.** -/
theorem towerLefschetz_iff_shape_and_one (p : ℕ) [hp : Fact p.Prime] :
    TowerLefschetz p ↔ TowerShape p ∧ TowerOne p := by
  constructor
  · intro hT
    obtain ⟨γ₁, γ₂, h1, h2⟩ := exists_roots ((tau p : ℤ) : ℂ) (((p : ℤ) ^ 11 : ℤ) : ℂ)
    refine ⟨⟨γ₁, γ₂, by rw [h2]; push_cast; ring, fun n hn => ?_⟩, ?_⟩
    · rw [← powSum_eq (tau p) ((p : ℤ) ^ 11) γ₁ γ₂ h1 h2 n, hT n hn]
      push_cast
      ring
    · have := hT 1 le_rfl
      show towerSum p 1 = _
      rw [this]
      simp [powSum]
  · rintro ⟨⟨γ₁, γ₂, h2, htr⟩, hone⟩
    have hp1 : (p : ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hp.out.one_lt.ne'
    have h1 : γ₁ + γ₂ = ((tau p : ℤ) : ℂ) := by
      have e := htr 1 le_rfl
      rw [hone] at e
      push_cast at e
      apply mul_left_cancel₀ hp1
      linear_combination e
    have h2' : γ₁ * γ₂ = (((p : ℤ) ^ 11 : ℤ) : ℂ) := by rw [h2]; push_cast; ring
    intro n hn
    apply Int.cast_injective (α := ℂ)
    rw [htr n hn, ← powSum_eq (tau p) ((p : ℤ) ^ 11) γ₁ γ₂ h1 h2' n]
    push_cast
    ring

/-- **At `p ∈ {5, 7, 11, 13, 17, 19}` the shape alone gives the tower**: the first floor is the kernel's. -/
theorem towerLefschetz_of_shape_small (p : ℕ) [Fact p.Prime] (hp : p ∈ [5, 7, 11, 13, 17, 19])
    (h : TowerShape p) : TowerLefschetz p :=
  (towerLefschetz_iff_shape_and_one p).2 ⟨h, towerSum_one_small p hp⟩

/-- **Poincaré duality and the trace formula give the shape**: the eigenvalues of `F` are the rank-2 roots. -/
theorem towerShape_of_lefschetzH1 (p : ℕ) [Fact p.Prime] {F : Matrix (Fin 2) (Fin 2) ℂ} (hdet : F.det = (p : ℂ) ^ 11)
    (hL : LefschetzH1 p F) : TowerShape p := by
  obtain ⟨γ₁, γ₂, h1, h2⟩ := exists_roots F.trace F.det
  refine ⟨γ₁, γ₂, h2.trans hdet, fun n hn => ?_⟩
  rw [hL n hn, trace_pow_eq_of_roots F γ₁ γ₂ h1 h2 n]

/-- **At `p ∈ {5, …, 19}`, no Hecke operator is needed**: the Lefschetz trace formula on a 2-dimensional `H¹_par` with
`det F = p¹¹` gives `TowerLefschetz p`. -/
theorem towerLefschetz_of_lefschetzH1_small (p : ℕ) [Fact p.Prime] (hp : p ∈ [5, 7, 11, 13, 17, 19])
    {F : Matrix (Fin 2) (Fin 2) ℂ} (hdet : F.det = (p : ℂ) ^ 11) (hL : LefschetzH1 p F) : TowerLefschetz p :=
  towerLefschetz_of_shape_small p hp (towerShape_of_lefschetzH1 p hdet hL)

/-! ## The multiset form of `RH.TauSheaf` and `RH.TauWeilII` -/

/-- **The multiset form of the shape**: `RH.TauSheaf.Sym10Sheaf` and `RH.TauWeilII.htr_of_towerPointSide` write the trace
formula as `towerSum p n = −(pⁿ − 1) Σ_{z ∈ H} zⁿ` (for `TauWeilII`, `H` is `h1cRoots` scaled by `p⁵`). If
`H = {1, γ₁, γ₂}` with `γ₁γ₂ = p¹¹`, that is `TowerShape p`. -/
theorem towerShape_of_multiset (p : ℕ) [Fact p.Prime] (γ₁ γ₂ : ℂ) (hγ : γ₁ * γ₂ = (p : ℂ) ^ 11)
    (htr : ∀ n, 1 ≤ n → (towerSum p n : ℂ) = -((p : ℂ) ^ n - 1) * (({1, γ₁, γ₂} : Multiset ℂ).map (· ^ n)).sum) :
    TowerShape p := by
  refine ⟨γ₁, γ₂, hγ, fun n hn => ?_⟩
  rw [htr n hn]
  simp [one_pow, add_assoc]

/-- **The multiset form of the trace formula on `H¹_par`**: `H = {1} + {γ₁, γ₂}` with `γ₁, γ₂` the eigenvalues of `F`
gives `LefschetzH1 p F`. -/
theorem lefschetzH1_of_multiset (p : ℕ) [Fact p.Prime] (F : Matrix (Fin 2) (Fin 2) ℂ) (γ₁ γ₂ : ℂ)
    (h1 : γ₁ + γ₂ = F.trace) (h2 : γ₁ * γ₂ = F.det)
    (htr : ∀ n, 1 ≤ n → (towerSum p n : ℂ) = -((p : ℂ) ^ n - 1) * (({1, γ₁, γ₂} : Multiset ℂ).map (· ^ n)).sum) :
    LefschetzH1 p F := by
  intro n hn
  rw [htr n hn, trace_pow_eq_of_roots F γ₁ γ₂ h1 h2 n]
  simp [one_pow, add_assoc]

end RH.WeilES
