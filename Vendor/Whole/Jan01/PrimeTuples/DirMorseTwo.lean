import Vendor.Whole.Jan01.PrimeTuples.DirMorse

/-!
# Part C2a: the Morse conditions along a direction `v` in characteristic 2, off one hypersurface `Φ = 0`

Tom, 2027-01-01: "we should have it in characteristic 2 and the integers". Part C2a of
`dag/plans/2027-01-01_prime_tuples_small_characteristic.md` ("Characteristic 2: the route").

For a field `F` of characteristic 2, `n ≥ 3` and distinct `h₁, …, h_m` of degree `< n` there are a separable `v` of degree
`n − 1` and a nonzero `Φ ∈ F[a₀, …, a_{n−2}]` of total degree `≤ 64 (m+1)² n²` such that off `Φ = 0`, with
`gᵢ = dirLine n a + hᵢ`: `gᵢ` is coprime to `v`; every `gᵢ + c v` (`c ∈ F̄`) has at least `n − 1` distinct roots; and at each
`c` at most one of the `gᵢ + c v` is inseparable (`RH.PrimeTuples.dir_good_lines_two`). These are the conclusions of
`RH.PrimeTuples.dir_good_lines` (`char ≠ 2`).

In characteristic 2 every `P''` vanishes, so `W = g'v + gv'` (`dirW`) has `W' = P''v + Pv'' = 0` (`derivative_dirW_two`):
`W = S²` over `F̄`, every root of `W` has even multiplicity (`roots_eq_two_nsmul`), and `E(s) = Res_X(W, g + s v)` is a square,
`E' = 0`, `E = expand 2 Ẽ` with `Ẽ = contract 2 E ∈ F[a][t]` (`Et`, `Egen_eq_expand`): `Ẽ` has the coefficients of `E`, so no
square roots of coefficients are needed. `Ẽ(t) = κ ∏_{S(σ)=0} (t − τ_σ²)`, `τ_σ = g(σ)/v(σ)`; Frobenius is injective, so `Ẽ`
squarefree says: `S` squarefree and its critical values distinct.

* A triple root of `P_c = g + cv` is seen by `U = D²g · v − g · D²v` (`dirU`, Hasse `D²`, the same for every `P_c`): at a
  double root `β`, `U(β) = v(β) D²P_c(β)`, and `D²P_c(β) = 0` iff the multiplicity is `≥ 3` (Taylor coefficients).
* Off `Φ = 0` (`spec_L`, `spec_one_two`): two distinct roots of `W` with one value would give a root of `E(a)` of
  multiplicity `≥ 4`, but `E(a).roots = 2 • N` with `N` nodup; `Res_X(W, U)(a) ≠ 0` excludes triple roots (`morse_two`).
* Generically (`K = Frac(F[a])^alg`): two roots of `W` with one value are two double roots (`gen_injOn`); a root of `W` is
  never a root of `v'` (else `g'(ρ) = 0` puts `a₁` over the other `aᵢ`, `gen_vderiv`); no root of `W` has multiplicity `≥ 4`
  (with `P_c = (X − ρ)² Q`, `W = (X − ρ)² (Q'v − Qv')`, and `Q'(ρ) v(ρ) = Q(ρ) v'(ρ)` solves `q₀`, `gen_mult_le_three`);
  `W, U` have no common root (`gen_coprime_WU`); two shifts share no value (`two_double_roots_three`, the `n ≥ 3` branches of
  `DirMorse.two_double_roots`, which never divide by `2`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeTuples

open Polynomial

namespace DirMorseTwo

open RH.ChowlaAll RH.ChowlaAll.ResNonzero RH.PrimeTuples.DirMorse

/-! ### Characteristic 2: second derivatives vanish, squares have zero derivative -/

section CharTwo

variable {R : Type*} [CommRing R] [CharP R 2]

theorem derivative_derivative_two (P : R[X]) : derivative (derivative P) = 0 := by
  ext k
  rw [coeff_derivative, coeff_derivative, coeff_zero]
  have h : (((k + 1 + 1) * (k + 1) : ℕ) : R) = 0 := by
    rw [CharP.cast_eq_zero_iff R 2]
    have := Nat.even_mul_succ_self (k + 1)
    rw [mul_comm] at this
    exact even_iff_two_dvd.1 this
  push_cast at h ⊢
  linear_combination P.coeff (k + 1 + 1) * h

theorem derivative_dirW_two (g v : R[X]) : derivative (dirW g v) = 0 := by
  rw [derivative_dirW, derivative_derivative_two, derivative_derivative_two, zero_mul, mul_zero, sub_zero]

theorem derivative_sq_two (B : R[X]) : derivative (B ^ 2) = 0 := by
  rw [derivative_pow, CharP.cast_eq_zero, C_0, zero_mul, zero_mul]

theorem derivative_C_mul_sq (κ : R) (B : R[X]) : derivative (C κ * B ^ 2) = 0 := by
  rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_sq_two, mul_zero]

end CharTwo

/-! ### Roots of a polynomial with zero derivative -/

section Roots

theorem two_le_count_of_deriv {L : Type*} [Field L] [DecidableEq L] {f : L[X]} (hf0 : f ≠ 0)
    (hf : derivative f = 0) {ρ : L} (hρ : ρ ∈ f.roots) : 2 ≤ f.roots.count ρ := by
  rw [count_roots]
  refine (one_lt_rootMultiplicity_iff_isRoot hf0).2 ⟨(mem_roots hf0).1 hρ, ?_⟩
  rw [hf]
  exact eval_zero

theorem count_two_nsmul_le {α : Type*} [DecidableEq α] {N : Multiset α} (hN : N.Nodup) (x : α) :
    (2 • N).count x ≤ 2 := by
  rw [Multiset.count_nsmul]
  have := Multiset.nodup_iff_count_le_one.1 hN x
  omega

theorem nodup_of_two_nsmul {α : Type*} [DecidableEq α] {N : Multiset α} (h : ∀ x, (2 • N).count x ≤ 3) :
    N.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  have := h x
  rw [Multiset.count_nsmul] at this
  omega

theorem count_map_le_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Multiset α} {f : α → β}
    (k : ℕ) (hinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) (hs : ∀ x ∈ s, s.count x ≤ k) (b : β) :
    (s.map f).count b ≤ k := by
  by_cases hb : b ∈ s.map f
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hb
    rw [Multiset.count_map_eq_count f s (fun x hx y hy hxy => hinj x hx y hy hxy) x hx]
    exact hs x hx
  · rw [Multiset.count_eq_zero.2 hb]
    exact Nat.zero_le _

variable {L : Type*} [Field L] [IsAlgClosed L] [CharP L 2]

/-- **`W = S²` at the level of roots**: a polynomial with zero derivative over an algebraically closed field of
characteristic 2 has every root with even multiplicity. -/
theorem roots_eq_two_nsmul {f : L[X]} (hf : derivative f = 0) :
    f.roots = 2 • ((contract 2 f).roots.map (frobeniusEquiv L 2).symm) := by
  conv_lhs => rw [← expand_contract 2 hf two_ne_zero]
  exact roots_expand

/-- `E = κ ∏_{W(ρ)=0} (X − f(ρ))` has zero derivative when `W` does: `E = κ R²`. -/
theorem derivative_C_mul_prod_two {W : L[X]} (hW : derivative W = 0) (f : L → L) (κ : L) :
    derivative (C κ * ((W.roots.map f).map fun r => X - C r).prod) = 0 := by
  rw [roots_eq_two_nsmul hW, Multiset.map_nsmul, Multiset.map_nsmul, Multiset.prod_nsmul]
  exact derivative_C_mul_sq κ _

end Roots

/-! ### The polynomial `U = D²g · v − g · D²v` and triple roots -/

/-- `U = D²g · v − g · D²v` (Hasse `D²`): the same for every `g + cv`; at a double root `β` of `P = g + cv`,
`U(β) = v(β) · D²P(β)`. -/
def dirU {R : Type*} [CommRing R] (g v : R[X]) : R[X] := hasseDeriv 2 g * v - g * hasseDeriv 2 v

theorem hasseDeriv_add_C_mul {R : Type*} [CommRing R] (k : ℕ) (g v : R[X]) (c : R) :
    hasseDeriv k (g + C c * v) = hasseDeriv k g + C c * hasseDeriv k v := by
  rw [map_add, ← smul_eq_C_mul, map_smul, smul_eq_C_mul]

theorem dirU_add {R : Type*} [CommRing R] (g v : R[X]) (c : R) : dirU (g + C c * v) v = dirU g v := by
  simp only [dirU, hasseDeriv_add_C_mul]
  ring

theorem hasseDeriv_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (k : ℕ) (p : R[X]) :
    (hasseDeriv k p).map φ = hasseDeriv k (p.map φ) := by
  ext j
  simp only [coeff_map, hasseDeriv_coeff, map_mul, map_natCast]

theorem dirU_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (g v : R[X]) :
    (dirU g v).map φ = dirU (g.map φ) (v.map φ) := by
  simp only [dirU, Polynomial.map_sub, Polynomial.map_mul, hasseDeriv_map]

section Triple

variable {L : Type*} [Field L]

/-- `P(β) = P'(β) = D²P(β) = 0` gives a root of order `≥ 3`, in every characteristic. -/
theorem two_lt_rootMultiplicity_hasse {P : L[X]} (hP0 : P ≠ 0) {β : L} (h0 : P.eval β = 0)
    (h1 : (derivative P).eval β = 0) (h2 : (hasseDeriv 2 P).eval β = 0) : 2 < P.rootMultiplicity β := by
  rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
  have h3 : 3 ≤ (taylor β P).natTrailingDegree := by
    refine le_natTrailingDegree (by rwa [Ne, taylor_eq_zero]) fun k hk => ?_
    rw [taylor_coeff]
    interval_cases k
    · rw [hasseDeriv_zero']; exact h0
    · rw [hasseDeriv_one']; exact h1
    · exact h2
  omega

/-- A root of order `≥ 3` is a root of `D²P`. -/
theorem hasse_two_eval_eq_zero {P : L[X]} {β : L} (h : 2 < P.rootMultiplicity β) : (hasseDeriv 2 P).eval β = 0 := by
  rw [← taylor_coeff]
  refine coeff_eq_zero_of_lt_natTrailingDegree ?_
  rw [taylor_apply, ← rootMultiplicity_eq_natTrailingDegree]
  exact h

end Triple

/-! ### Morse along `v` from distinct critical values and no triple root -/

section Morse

variable {L : Type*} [Field L]

/-- **Morse along `v`, in every characteristic.** If distinct roots of `W` have distinct values `g/v` and `U` does not
vanish on the roots of `W`, every `g + cv` has at least `n − 1` distinct roots: its repeated roots are roots of `W` with
`g/v = −c`, so at most one, and of multiplicity exactly 2. -/
theorem morse_two [IsAlgClosed L] [DecidableEq L] {n : ℕ} {g v : L[X]} (hg : g.Monic) (hgn : g.natDegree = n)
    (hvn : v.natDegree < n) (hW0 : dirW g v ≠ 0) (hvW : ∀ ρ ∈ (dirW g v).roots, v.eval ρ ≠ 0)
    (hinj : ∀ ρ ∈ (dirW g v).roots, ∀ ρ' ∈ (dirW g v).roots, g.eval ρ / v.eval ρ = g.eval ρ' / v.eval ρ' → ρ = ρ')
    (hU : ∀ ρ ∈ (dirW g v).roots, (dirU g v).eval ρ ≠ 0) (c : L) :
    n ≤ (g + C c * v).roots.toFinset.card + 1 := by
  obtain ⟨hPm, hPn⟩ := add_C_mul_monic hg hgn hvn c
  have hP0 : g + C c * v ≠ 0 := hPm.ne_zero
  have hmem : ∀ β ∈ (g + C c * v).roots - (g + C c * v).roots.dedup,
      β ∈ (dirW g v).roots ∧ g.eval β / v.eval β = -c ∧ (g + C c * v).rootMultiplicity β = 2 := by
    intro β hβ
    have hc := count_sub_dedup hP0 β
    have hpos : 0 < ((g + C c * v).roots - (g + C c * v).roots.dedup).count β := Multiset.count_pos.2 hβ
    have h1 : 1 < (g + C c * v).rootMultiplicity β := by omega
    obtain ⟨hr0, hr1⟩ := (one_lt_rootMultiplicity_iff_isRoot hP0).1 h1
    have e0 : (g + C c * v).eval β = 0 := hr0
    have e1 : (derivative (g + C c * v)).eval β = 0 := hr1
    have hWβ : (dirW g v).eval β = 0 := by
      rw [← dirW_add g v c, dirW, eval_sub, eval_mul, eval_mul, e0, e1]; ring
    have hβW : β ∈ (dirW g v).roots := (mem_roots hW0).2 hWβ
    have hv := hvW β hβW
    refine ⟨hβW, ?_, ?_⟩
    · rw [eval_add, eval_mul, eval_C] at e0
      field_simp
      linear_combination e0
    · by_contra hne
      have h3 : 2 < (g + C c * v).rootMultiplicity β := by omega
      have hD := hasse_two_eval_eq_zero h3
      apply hU β hβW
      rw [← dirU_add g v c, dirU, eval_sub, eval_mul, eval_mul, hD, e0]; ring
  have hcard : Multiset.card ((g + C c * v).roots - (g + C c * v).roots.dedup) ≤ 1 := by
    rcases Multiset.empty_or_exists_mem ((g + C c * v).roots - (g + C c * v).roots.dedup) with h0 | ⟨β, hβ⟩
    · rw [h0]; simp
    · have hrep : (g + C c * v).roots - (g + C c * v).roots.dedup =
          Multiset.replicate (Multiset.card ((g + C c * v).roots - (g + C c * v).roots.dedup)) β := by
        rw [Multiset.eq_replicate]
        refine ⟨rfl, fun γ hγ => ?_⟩
        obtain ⟨hγW, hγv, -⟩ := hmem γ hγ
        obtain ⟨hβW, hβv, -⟩ := hmem β hβ
        exact hinj γ hγW β hβW (by rw [hγv, hβv])
      have hcnt : ((g + C c * v).roots - (g + C c * v).roots.dedup).count β =
          Multiset.card ((g + C c * v).roots - (g + C c * v).roots.dedup) := by
        conv_lhs => rw [hrep]
        rw [Multiset.count_replicate_self]
      have := count_sub_dedup hP0 β
      have h2 := (hmem β hβ).2.2
      omega
  have hcardP : Multiset.card (g + C c * v).roots = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hPn]
  have h2 : Multiset.card ((g + C c * v).roots - (g + C c * v).roots.dedup) =
      Multiset.card (g + C c * v).roots - Multiset.card (g + C c * v).roots.dedup :=
    Multiset.card_sub (Multiset.dedup_le _)
  have h3 : Multiset.card (g + C c * v).roots.dedup ≤ Multiset.card (g + C c * v).roots :=
    Multiset.card_le_card (Multiset.dedup_le _)
  rw [Multiset.card_toFinset]
  omega

/-- **At a point off `Φ = 0`, over `F̄`, characteristic 2.** With `E = expand 2 Ẽ` the resultant `Res_X(W, g + s v)`,
`Ẽ` separable and `W, U` coprime: every `g + cv` has `≥ n − 1` distinct roots, and an inseparable one has `Ẽ(c²) = 0`. -/
theorem spec_L [IsAlgClosed L] [CharP L 2] [DecidableEq L] {n : ℕ} (hn : 2 ≤ n) {g v Et : L[X]} (hg : g.Monic)
    (hgn : g.natDegree = n) (hvn : v.natDegree + 1 = n) (hcop : IsCoprime g v) (hv : v.Separable)
    (hE : ∀ s, (expand L 2 Et).eval s = resultant (dirW g v) (g + C s * v) (2 * n - 2) n)
    (hsep : Et.Separable) (hWU : IsCoprime (dirW g v) (dirU g v)) :
    (∀ c, n ≤ (g + C c * v).roots.toFinset.card + 1) ∧ (∀ c, ¬ (g + C c * v).Separable → Et.eval (c ^ 2) = 0) := by
  have hvLn : v.natDegree = n - 2 + 1 := by omega
  obtain ⟨hWn, -⟩ := dirW_natDegree (k := n - 2) hg (by omega) hvLn
  have hW : (dirW g v).natDegree = 2 * n - 2 := by rw [hWn]; omega
  have hW0 : dirW g v ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hW; omega
  have hvW : ∀ ρ ∈ (dirW g v).roots, v.eval ρ ≠ 0 := fun ρ hρ => eval_v_ne_zero hv hcop ((mem_roots hW0).1 hρ)
  obtain ⟨κ, hκ, hEq⟩ := E_eq hW0 hW hgn (by omega) hvW hE
  have hN : (Et.roots.map (frobeniusEquiv L 2).symm).Nodup :=
    (nodup_roots hsep).map (frobeniusEquiv L 2).symm.injective
  have hEr : (dirW g v).roots.map (fun ρ => -(g.eval ρ / v.eval ρ)) =
      2 • (Et.roots.map (frobeniusEquiv L 2).symm) := by
    have hx : (expand L 2 Et).roots = 2 • (Et.roots.map (frobeniusEquiv L 2).symm) := roots_expand
    rw [← hx, hEq, roots_C_mul_prod hκ]
  have hWd := derivative_dirW_two g v
  have hinj : ∀ ρ ∈ (dirW g v).roots, ∀ ρ' ∈ (dirW g v).roots,
      g.eval ρ / v.eval ρ = g.eval ρ' / v.eval ρ' → ρ = ρ' := by
    intro ρ hρ ρ' hρ' hval
    by_contra hne
    have c1 := two_le_count_of_deriv hW0 hWd hρ
    have c2 := two_le_count_of_deriv hW0 hWd hρ'
    have hle : Multiset.replicate 2 ρ + Multiset.replicate 2 ρ' ≤ (dirW g v).roots := by
      rw [Multiset.le_iff_count]
      intro x
      rw [Multiset.count_add]
      by_cases hxρ : x = ρ
      · rw [hxρ, Multiset.count_replicate_self,
          Multiset.count_eq_zero.2 fun hm => hne (Multiset.eq_of_mem_replicate hm)]
        omega
      · rw [Multiset.count_eq_zero.2 fun hm => hxρ (Multiset.eq_of_mem_replicate hm)]
        by_cases hxρ' : x = ρ'
        · rw [hxρ', Multiset.count_replicate_self]; omega
        · rw [Multiset.count_eq_zero.2 fun hm => hxρ' (Multiset.eq_of_mem_replicate hm)]; omega
    have hle2 := Multiset.map_le_map (f := fun ρ => -(g.eval ρ / v.eval ρ)) hle
    rw [Multiset.map_add, Multiset.map_replicate, Multiset.map_replicate, hEr] at hle2
    have hf : -(g.eval ρ' / v.eval ρ') = -(g.eval ρ / v.eval ρ) := by rw [hval]
    simp only [hf] at hle2
    rw [← Multiset.replicate_add] at hle2
    have hc4 := Multiset.count_le_of_le (-(g.eval ρ / v.eval ρ)) hle2
    rw [Multiset.count_replicate_self] at hc4
    have := count_two_nsmul_le hN (-(g.eval ρ / v.eval ρ))
    omega
  have hU : ∀ ρ ∈ (dirW g v).roots, (dirU g v).eval ρ ≠ 0 := fun ρ hρ hU0 =>
    not_coprime_of_root ((mem_roots hW0).1 hρ) hU0 hWU
  refine ⟨fun c => morse_two hg hgn (by omega) hW0 hvW hinj hU c, fun c hns => ?_⟩
  have hz := res_zero_of_not_separable hW0 hW hgn (by omega) c hns
  rw [← hE, expand_eval] at hz
  exact hz

end Morse

/-! ### The generic point in characteristic 2 -/

section Generic

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]

theorem derivative_ne_zero_of_separable {v : F[X]} (hv : v.Separable) (hvd : 1 ≤ v.natDegree) :
    derivative v ≠ 0 := by
  intro h0
  have hc : IsCoprime v (derivative v) := hv
  rw [h0, isCoprime_zero_right] at hc
  have := natDegree_eq_zero_of_isUnit hc
  omega

/-- **Distinct roots of `W` have distinct values, generically**: two roots of `W` with one value `−c` are two double roots
of `P_c`, which would leave `≤ n − 2` distinct roots (`gen_distinct`). -/
theorem gen_injOn [IsAlgClosed K] {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n)
    (h : F[X]) (hh : h.natDegree < n) {a : Fin (n - 1) → K} (ha : AlgebraicIndependent F a) {g w : K[X]}
    (hg : g = dirLine n a + h.map (algebraMap F K)) (hw : w = v.map (algebraMap F K))
    (hW0 : dirW g w ≠ 0) (hvW : ∀ ρ ∈ (dirW g w).roots, w.eval ρ ≠ 0) :
    ∀ x ∈ (dirW g w).roots, ∀ y ∈ (dirW g w).roots, g.eval x / w.eval x = g.eval y / w.eval y → x = y := by
  classical
  have hgm : g.Monic ∧ g.natDegree = n := by
    rw [hg]; exact dirLine_add_monic (by omega) a (by rw [natDegree_map]; exact hh)
  have hwn : w.natDegree < n := by rw [hw, natDegree_map]; omega
  have hdist : ∀ c : K, n ≤ (g + C c * w).roots.toFinset.card + 1 := by
    intro c; rw [hg, hw]; exact gen_distinct hn hvn h hh ha c
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨hPm, hPn⟩ := add_C_mul_monic hgm.1 hgm.2 hwn (-(g.eval x / w.eval x))
  have hvx := hvW x hx
  have hvy := hvW y hy
  have hWx : (dirW g w).eval x = 0 := (mem_roots hW0).1 hx
  have hWy : (dirW g w).eval y = 0 := (mem_roots hW0).1 hy
  have hPx : (g + C (-(g.eval x / w.eval x)) * w).eval x = 0 := by
    simp only [eval_add, eval_mul, eval_C]; field_simp; ring
  have hPy : (g + C (-(g.eval x / w.eval x)) * w).eval y = 0 := by
    simp only [eval_add, eval_mul, eval_C, hxy]; field_simp; ring
  have h1 := (one_lt_rootMultiplicity_iff_isRoot hPm.ne_zero).2 ⟨hPx, deriv_eval_zero_of_W hWx hvx hPx⟩
  have h2' := (one_lt_rootMultiplicity_iff_isRoot hPm.ne_zero).2 ⟨hPy, deriv_eval_zero_of_W hWy hvy hPy⟩
  have := card_toFinset_add_two_le (two_le_of_two_double hPm.ne_zero hne h1 h2')
  have := hdist (-(g.eval x / w.eval x))
  omega

/-- **A root of `W` is not a root of `v'`, generically** (`n ≥ 3`): there `W(ρ) = g'(ρ) v(ρ)`, so `g'(ρ) = 0` with `ρ`
algebraic over `F`, and `g'(ρ) = a₁ + (terms in the other aᵢ)` puts `a₁` over the other `aᵢ`. -/
theorem gen_vderiv {n : ℕ} (hn : 3 ≤ n) {v : F[X]} (hv' : derivative v ≠ 0) (h : F[X])
    {a : Fin (n - 1) → K} (ha : AlgebraicIndependent F a) {g w : K[X]}
    (hg : g = dirLine n a + h.map (algebraMap F K)) (hw : w = v.map (algebraMap F K)) {ρ : K}
    (hW : (dirW g w).eval ρ = 0) (hvρ : w.eval ρ ≠ 0) : (derivative w).eval ρ ≠ 0 := by
  classical
  subst hg hw
  intro hd
  have hd' : aeval ρ (derivative v) = 0 := by
    rw [derivative_map, eval_map_algebraMap] at hd; exact hd
  have hg' : (derivative (dirLine n a + h.map (algebraMap F K))).eval ρ = 0 := by
    have := hW
    rw [dirW, eval_sub, eval_mul, eval_mul, hd, mul_zero, sub_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hvρ
  obtain ⟨i1, hi1⟩ : ∃ i1 : Fin (n - 1), (i1 : ℕ) = 1 := ⟨⟨1, by omega⟩, rfl⟩
  set S : Finset K := (Finset.univ.erase i1).image a with hS
  have hScard : S.card < n - 1 := by
    rw [hS]
    have h1 := Finset.card_image_le (s := Finset.univ.erase i1) (f := a)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hmem : ∀ j, j ≠ i1 → a j ∈ clF F (S : Set K) := fun j hj =>
    mem_clF_of_mem (Finset.mem_coe.2 (Finset.mem_image_of_mem a (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)))
  have hρ : ρ ∈ clF F (S : Set K) := mem_clF_of_root _ hv' hd'
  have hG0 : ∀ k, (dirLine n a + h.map (algebraMap F K) - C (a i1) * X).coeff k ∈ clF F (S : Set K) := by
    intro k
    rw [coeff_sub, coeff_add, coeff_dirLine, coeff_map, coeff_C_mul_X]
    by_cases hk1 : k = 1
    · have hlt : k < n - 1 := by omega
      rw [if_pos hk1, if_neg (show ¬ (k = n) by omega), zero_add, dif_pos hlt]
      have e : a ⟨k, hlt⟩ = a i1 := congrArg a (Fin.ext (hk1.trans hi1.symm))
      rw [e, add_sub_cancel_left]
      exact algebraMap_mem_clF _ _
    · rw [if_neg hk1, sub_zero]
      refine (clF F _).add_mem ((clF F _).add_mem ?_ ?_) (algebraMap_mem_clF _ _)
      · split_ifs
        · exact (clF F _).one_mem
        · exact (clF F _).zero_mem
      · split_ifs with hk
        · exact hmem _ fun h' => hk1 ((congrArg Fin.val h').trans hi1)
        · exact (clF F _).zero_mem
  have hsplit : (derivative (dirLine n a + h.map (algebraMap F K))).eval ρ =
      (derivative (dirLine n a + h.map (algebraMap F K) - C (a i1) * X)).eval ρ + a i1 := by
    rw [derivative_sub, derivative_C_mul_X, eval_sub, eval_C]; ring
  have ha1 : a i1 ∈ clF F (S : Set K) := by
    have e : a i1 = -(derivative (dirLine n a + h.map (algebraMap F K) - C (a i1) * X)).eval ρ := by
      rw [hsplit] at hg'; linear_combination hg'
    rw [e]
    exact (clF F _).neg_mem (eval_mem_of_coeff_mem (coeff_derivative_mem hG0) hρ)
  refine no_small ha S hScard fun i => ?_
  by_cases hi : i = i1
  · rw [hi]; exact ha1
  · exact hmem i hi

/-- **The algebraic core of "no root of `W` of order `≥ 4`".** If `P = (X − ρ)² Q` (monic of degree `n ≥ 3`) and
`Q'(ρ) u(ρ) = Q(ρ) u'(ρ)` with `u'(ρ) ≠ 0`, `u ∈ F[X]`, then `q₀` is solved from `ρ, q₁, …, q_{n−3}` and the coefficients of
`P` lie in a field with `n − 2` generators. -/
theorem sq_mul_coeff_mem {n : ℕ} (hn : 3 ≤ n) {P : K[X]} (hPm : P.Monic) (hPn : P.natDegree = n) {u : F[X]}
    {ρ : K} {Q : K[X]} (hQ : P = (X - C ρ) ^ 2 * Q) (hu : aeval ρ (derivative u) ≠ 0)
    (hQu : (derivative Q).eval ρ * aeval ρ u = Q.eval ρ * aeval ρ (derivative u)) :
    ∃ S : Finset K, S.card + 2 ≤ n ∧ ∀ k, P.coeff k ∈ clF F (S : Set K) := by
  classical
  have hXm : ((X - C ρ) ^ 2).Monic := (monic_X_sub_C ρ).pow 2
  have hQm : Q.Monic := hXm.of_mul_monic_left (hQ ▸ hPm)
  have hQn : Q.natDegree + 2 = n := by
    have := congrArg natDegree hQ
    rw [natDegree_mul hXm.ne_zero hQm.ne_zero, natDegree_pow, natDegree_X_sub_C, hPn] at this
    omega
  have hQe : Q = X * divX Q + C (Q.coeff 0) := (X_mul_divX_add Q).symm
  have hQ1c : ∀ k, (divX Q).coeff k = Q.coeff (k + 1) := fun k => coeff_divX
  set S : Finset K := insert ρ ((Finset.range (n - 3)).image fun k => Q.coeff (k + 1)) with hS
  have hScard : S.card + 2 ≤ n := by
    rw [hS]
    have h1 := Finset.card_insert_le ρ ((Finset.range (n - 3)).image fun k => Q.coeff (k + 1))
    have h2 := Finset.card_image_le (s := Finset.range (n - 3)) (f := fun k => Q.coeff (k + 1))
    rw [Finset.card_range] at h2
    omega
  set T := clF F (S : Set K)
  have hρT : ρ ∈ T := mem_clF_of_mem (by simp [S])
  have hQ1T : ∀ k, (divX Q).coeff k ∈ T := by
    intro k
    rw [hQ1c]
    rcases lt_trichotomy (k + 1) (n - 2) with hk | hk | hk
    · exact mem_clF_of_mem (Finset.mem_coe.2 (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem (fun k => Q.coeff (k + 1)) (Finset.mem_range.2 (by omega)))))
    · rw [hk, show n - 2 = Q.natDegree by omega, hQm.coeff_natDegree]; exact T.one_mem
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact T.zero_mem
  have hE1 : (divX Q).eval ρ ∈ T := eval_mem_of_coeff_mem hQ1T hρT
  have hE1' : (derivative (divX Q)).eval ρ ∈ T := eval_mem_of_coeff_mem (coeff_derivative_mem hQ1T) hρT
  have eQ : Q.eval ρ = ρ * (divX Q).eval ρ + Q.coeff 0 := by
    conv_lhs => rw [hQe]
    rw [eval_add, eval_mul, eval_X, eval_C]
  have eQ' : (derivative Q).eval ρ = (divX Q).eval ρ + ρ * (derivative (divX Q)).eval ρ := by
    conv_lhs => rw [hQe]
    simp only [derivative_add, derivative_mul, derivative_X, derivative_C, one_mul, add_zero, eval_add, eval_mul,
      eval_X]
  have hQ'T : (derivative Q).eval ρ ∈ T := by
    rw [eQ']; exact T.add_mem hE1 (T.mul_mem hρT hE1')
  have hq0 : Q.coeff 0 ∈ T := by
    refine mem_of_mul_mem hu (aeval_mem_clF _ hρT) ?_
    rw [show aeval ρ (derivative u) * Q.coeff 0 =
        (derivative Q).eval ρ * aeval ρ u - ρ * (divX Q).eval ρ * aeval ρ (derivative u) by
      rw [hQu, eQ]; ring]
    exact T.sub_mem (T.mul_mem hQ'T (aeval_mem_clF _ hρT))
      (T.mul_mem (T.mul_mem hρT hE1) (aeval_mem_clF _ hρT))
  have hQT : ∀ k, Q.coeff k ∈ T := by
    intro k
    rcases k with _ | k
    · exact hq0
    · rw [← hQ1c]; exact hQ1T k
  exact ⟨S, hScard, fun k => by rw [hQ]; exact coeff_sq_mul_mem hρT hQT k⟩

/-- **No root of `W` of order `≥ 4`, generically** (characteristic 2). At a root `ρ`, `P_c = (X − ρ)² Q` with
`c = −g(ρ)/v(ρ)`, and `P_c' = (X − ρ)² Q'` (`2 = 0`), so `W = (X − ρ)² (Q'v − Qv')`; order `≥ 4` gives
`Q'(ρ) v(ρ) = Q(ρ) v'(ρ)`, with `v'(ρ) ≠ 0` (`gen_vderiv`). -/
theorem gen_mult_le_three [IsAlgClosed K] [CharP K 2] {n : ℕ} (hn : 3 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n)
    (hv' : derivative v ≠ 0) (h : F[X]) (hh : h.natDegree < n) {a : Fin (n - 1) → K}
    (ha : AlgebraicIndependent F a) {g w : K[X]}
    (hg : g = dirLine n a + h.map (algebraMap F K)) (hw : w = v.map (algebraMap F K)) {ρ : K}
    (hW0 : dirW g w ≠ 0) (hWρ : (dirW g w).eval ρ = 0) (hvρ : w.eval ρ ≠ 0) :
    (dirW g w).rootMultiplicity ρ ≤ 3 := by
  have hvd := gen_vderiv hn hv' h ha hg hw hWρ hvρ
  by_contra h4
  push Not at h4
  have hgm : g.Monic ∧ g.natDegree = n := by
    rw [hg]; exact dirLine_add_monic (by omega) a (by rw [natDegree_map]; exact hh)
  have hwn : w.natDegree < n := by rw [hw, natDegree_map]; omega
  obtain ⟨hPm, hPn⟩ := add_C_mul_monic hgm.1 hgm.2 hwn (-(g.eval ρ / w.eval ρ))
  have hP0 : (g + C (-(g.eval ρ / w.eval ρ)) * w).eval ρ = 0 := by
    simp only [eval_add, eval_mul, eval_C]; field_simp; ring
  have hP1 := deriv_eval_zero_of_W hWρ hvρ hP0
  obtain ⟨Q, hQ⟩ : (X - C ρ) ^ 2 ∣ g + C (-(g.eval ρ / w.eval ρ)) * w :=
    (le_rootMultiplicity_iff hPm.ne_zero).1 ((one_lt_rootMultiplicity_iff_isRoot hPm.ne_zero).2 ⟨hP0, hP1⟩)
  have hWQ : dirW g w = (X - C ρ) ^ 2 * dirW Q w := by
    rw [← dirW_add g w (-(g.eval ρ / w.eval ρ)), hQ, dirW, dirW, derivative_mul, derivative_sq_two, zero_mul,
      zero_add]
    ring
  have h4' : 4 ≤ (dirW g w).rootMultiplicity ρ := h4
  have hdvd : (X - C ρ) ^ 2 * (X - C ρ) ^ 2 ∣ (X - C ρ) ^ 2 * dirW Q w := by
    rw [← pow_add, ← hWQ]; exact (le_rootMultiplicity_iff hW0).1 h4'
  have hne : (X - C ρ) ^ 2 ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero ρ)
  have hdvd2 := (mul_dvd_mul_iff_left hne).1 hdvd
  have hQρ : (dirW Q w).eval ρ = 0 := dvd_iff_isRoot.1 ((dvd_pow_self (X - C ρ) two_ne_zero).trans hdvd2)
  have hQw : (derivative Q).eval ρ * aeval ρ v = Q.eval ρ * aeval ρ (derivative v) := by
    rw [dirW, eval_sub, eval_mul, eval_mul, sub_eq_zero, hw, derivative_map, eval_map_algebraMap,
      eval_map_algebraMap] at hQρ
    exact hQρ
  have hvd' : aeval ρ (derivative v) ≠ 0 := by
    rw [hw, derivative_map, eval_map_algebraMap] at hvd; exact hvd
  obtain ⟨S, hS, hT⟩ := sq_mul_coeff_mem hn hPm hPn hQ hvd' hQw
  rw [hg, hw] at hT
  exact false_of_coeff_mem (by omega) hvn h ha _ S hS hT

/-- **`W` and `U` have no common root, generically**: a common root `β` is a triple root of `P_c`, `c = −g(β)/v(β)`. -/
theorem gen_coprime_WU [IsAlgClosed K] {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n)
    (h : F[X]) (hh : h.natDegree < n) {a : Fin (n - 1) → K} (ha : AlgebraicIndependent F a) {g w : K[X]}
    (hg : g = dirLine n a + h.map (algebraMap F K)) (hw : w = v.map (algebraMap F K))
    (hvW : ∀ ρ, (dirW g w).eval ρ = 0 → w.eval ρ ≠ 0) :
    IsCoprime (dirW g w) (dirU g w) := by
  classical
  have hgm : g.Monic ∧ g.natDegree = n := by
    rw [hg]; exact dirLine_add_monic (by omega) a (by rw [natDegree_map]; exact hh)
  have hwn : w.natDegree < n := by rw [hw, natDegree_map]; omega
  have hdist : ∀ c : K, n ≤ (g + C c * w).roots.toFinset.card + 1 := by
    intro c; rw [hg, hw]; exact gen_distinct hn hvn h hh ha c
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro β
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rw [coe_aeval_eq_eval] at h1 h2
  have hvβ := hvW β h1
  obtain ⟨hPm, hPn⟩ := add_C_mul_monic hgm.1 hgm.2 hwn (-(g.eval β / w.eval β))
  have hP0 : (g + C (-(g.eval β / w.eval β)) * w).eval β = 0 := by
    simp only [eval_add, eval_mul, eval_C]; field_simp; ring
  have hP1 := deriv_eval_zero_of_W h1 hvβ hP0
  have hP2 : (hasseDeriv 2 (g + C (-(g.eval β / w.eval β)) * w)).eval β = 0 := by
    have := h2
    rw [← dirU_add g w (-(g.eval β / w.eval β)), dirU, eval_sub, eval_mul, eval_mul, hP0, zero_mul,
      sub_zero] at this
    exact (mul_eq_zero.1 this).resolve_right hvβ
  have h3 := two_lt_rootMultiplicity_hasse hPm.ne_zero hP0 hP1 hP2
  have := card_toFinset_add_two_le (two_le_of_triple hPm.ne_zero h3)
  have := hdist (-(g.eval β / w.eval β))
  omega

/-- **Two shifts share no critical value, the algebraic core, `n ≥ 3`, every characteristic** (the branches of
`DirMorse.two_double_roots` that never divide by `2`). -/
theorem two_double_roots_three {n : ℕ} (hn : 3 ≤ n) {P : K[X]} (hPm : P.Monic)
    (hPn : P.natDegree = n) {δ : F[X]} (hδ : δ ≠ 0) (hδn : δ.natDegree < n) {ρ σ : K}
    (h1 : P.eval ρ = 0) (h1' : (derivative P).eval ρ = 0)
    (h3 : (P + δ.map (algebraMap F K)).eval σ = 0)
    (h3' : (derivative (P + δ.map (algebraMap F K))).eval σ = 0) :
    ∃ S : Finset K, S.card + 2 ≤ n ∧ ∀ k, P.coeff k ∈ clF F (S : Set K) := by
  classical
  have hP0 : P ≠ 0 := hPm.ne_zero
  obtain ⟨Q, hQ⟩ : (X - C ρ) ^ 2 ∣ P :=
    (le_rootMultiplicity_iff hP0).1 ((one_lt_rootMultiplicity_iff_isRoot hP0).2 ⟨h1, h1'⟩)
  have hXm : ((X - C ρ) ^ 2).Monic := (monic_X_sub_C ρ).pow 2
  have hQm : Q.Monic := hXm.of_mul_monic_left (hQ ▸ hPm)
  have hQn : Q.natDegree + 2 = n := by
    have := congrArg natDegree hQ
    rw [natDegree_mul hXm.ne_zero hQm.ne_zero, natDegree_pow, natDegree_X_sub_C, hPn] at this
    omega
  have hev : ∀ x, P.eval x = (x - ρ) ^ 2 * Q.eval x := fun x => by rw [hQ]; simp
  have hdev : ∀ x, (derivative P).eval x =
      2 * (x - ρ) * Q.eval x + (x - ρ) ^ 2 * (derivative Q).eval x := by
    intro x
    rw [hQ, derivative_mul, sq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one]
    ring
  have e3 : (σ - ρ) ^ 2 * Q.eval σ + aeval σ δ = 0 := by
    rw [eval_add, hev, eval_map_algebraMap] at h3; exact h3
  have e4 : 2 * (σ - ρ) * Q.eval σ + (σ - ρ) ^ 2 * (derivative Q).eval σ + aeval σ (derivative δ) = 0 := by
    rw [derivative_add, eval_add, hdev, derivative_map, eval_map_algebraMap] at h3'; exact h3'
  by_cases hρσ : ρ = σ
  · subst hρσ
    have hδρ : aeval ρ δ = 0 := by simpa using e3
    refine ⟨(Finset.range (n - 2)).image Q.coeff, ?_, fun k => ?_⟩
    · have := Finset.card_image_le (s := Finset.range (n - 2)) (f := Q.coeff)
      rw [Finset.card_range] at this
      omega
    · have hρT : ρ ∈ clF F (((Finset.range (n - 2)).image Q.coeff : Finset K) : Set K) :=
        mem_clF_of_root δ hδ hδρ
      rw [hQ]
      refine coeff_sq_mul_mem hρT (monic_coeff_mem hQm rfl fun j hj => ?_) k
      exact mem_clF_of_mem (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))
  have hd0 : σ - ρ ≠ 0 := sub_ne_zero.2 (Ne.symm hρσ)
  set d := σ - ρ with hd
  have hρd : ρ = σ - d := by rw [hd]; ring
  rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | h4
  · -- `n = 3`: `Q = X + q₀`, a cubic for `d`
    obtain ⟨q0, hq0⟩ : ∃ q0, Q.coeff 0 = q0 := ⟨_, rfl⟩
    have hQX : Q = X + C q0 := by rw [← hq0]; exact hQm.eq_X_add_C (by omega)
    have eQ : Q.eval σ = σ + q0 := by rw [hQX]; simp
    have eQ' : (derivative Q).eval σ = 1 := by rw [hQX]; simp
    rw [eQ] at e3
    rw [eQ, eQ'] at e4
    have hrel : d ^ 3 + aeval σ (derivative δ) * d + (-2 * aeval σ δ) = 0 := by
      linear_combination d * e4 - 2 * e3
    set T := clF F (({σ} : Finset K) : Set K)
    have hσT : σ ∈ T := mem_clF_of_mem (by simp)
    have hdT : d ∈ T := mem_clF_of_cubic (aeval_mem_clF _ hσT)
      (T.mul_mem (T.neg_mem (ofNat_mem T 2)) (aeval_mem_clF _ hσT)) hrel
    have hρT : ρ ∈ T := by rw [hρd]; exact T.sub_mem hσT hdT
    have hq0T : q0 ∈ T := mem_of_mul_mem (pow_ne_zero 2 hd0) (T.pow_mem hdT 2) (by
      rw [show d ^ 2 * q0 = -aeval σ δ - d ^ 2 * σ by linear_combination e3]
      exact T.sub_mem (T.neg_mem (aeval_mem_clF _ hσT)) (T.mul_mem (T.pow_mem hdT 2) hσT))
    refine ⟨{σ}, by simp, fun k => ?_⟩
    rw [hQ]
    refine coeff_sq_mul_mem hρT (monic_coeff_mem hQm (show Q.natDegree = 1 by omega) fun j hj => ?_) k
    rw [show j = 0 by omega, hq0]
    exact hq0T
  · -- `n ≥ 4`: `q₀, q₁` from `Q(σ)`, `Q'(σ)`
    obtain ⟨Q2, hQ2, hQ2c⟩ : ∃ Q2 : K[X], Q = X * (X * Q2 + C (Q.coeff 1)) + C (Q.coeff 0) ∧
        ∀ k, Q2.coeff k = Q.coeff (k + 2) := by
      refine ⟨divX (divX Q), ?_, fun k => by rw [coeff_divX, coeff_divX]⟩
      have e := X_mul_divX_add (divX Q)
      rw [coeff_divX, zero_add] at e
      rw [e, X_mul_divX_add]
    obtain ⟨q0, hq0⟩ : ∃ q0, Q.coeff 0 = q0 := ⟨_, rfl⟩
    obtain ⟨q1, hq1⟩ : ∃ q1, Q.coeff 1 = q1 := ⟨_, rfl⟩
    rw [hq0, hq1] at hQ2
    have eQ : Q.eval σ = σ * (σ * Q2.eval σ + q1) + q0 := by rw [hQ2]; simp
    have eQ' : (derivative Q).eval σ = q1 + 2 * σ * Q2.eval σ + σ ^ 2 * (derivative Q2).eval σ := by
      rw [hQ2]; simp [derivative_mul]; ring
    set S : Finset K := insert ρ (insert σ ((Finset.range (n - 4)).image fun k => Q.coeff (k + 2))) with hS
    have hScard : S.card + 2 ≤ n := by
      rw [hS]
      have h1 := Finset.card_insert_le ρ (insert σ ((Finset.range (n - 4)).image fun k => Q.coeff (k + 2)))
      have h2 := Finset.card_insert_le σ ((Finset.range (n - 4)).image fun k => Q.coeff (k + 2))
      have h3 := Finset.card_image_le (s := Finset.range (n - 4)) (f := fun k => Q.coeff (k + 2))
      rw [Finset.card_range] at h3
      omega
    set T := clF F (S : Set K)
    have hρT : ρ ∈ T := mem_clF_of_mem (by simp [S])
    have hσT : σ ∈ T := mem_clF_of_mem (by simp [S])
    have hQ2T : ∀ k, Q2.coeff k ∈ T := by
      intro k
      rw [hQ2c]
      rcases lt_trichotomy (k + 2) (n - 2) with hk | hk | hk
      · exact mem_clF_of_mem (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem (fun k => Q.coeff (k + 2)) (Finset.mem_range.2 (by omega))))))
      · rw [hk, show n - 2 = Q.natDegree by omega, hQm.coeff_natDegree]; exact T.one_mem
      · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact T.zero_mem
    have hE2 : Q2.eval σ ∈ T := eval_mem_of_coeff_mem hQ2T hσT
    have hE2' : (derivative Q2).eval σ ∈ T := eval_mem_of_coeff_mem (coeff_derivative_mem hQ2T) hσT
    have hdT : d ∈ T := T.sub_mem hσT hρT
    have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd0
    have hQσ : Q.eval σ ∈ T := mem_of_mul_mem hd2 (T.pow_mem hdT 2) (by
      rw [show d ^ 2 * Q.eval σ = -aeval σ δ by linear_combination e3]
      exact T.neg_mem (aeval_mem_clF _ hσT))
    have hQ'σ : (derivative Q).eval σ ∈ T := mem_of_mul_mem hd2 (T.pow_mem hdT 2) (by
      rw [show d ^ 2 * (derivative Q).eval σ = -(2 * d * Q.eval σ) - aeval σ (derivative δ) by
        linear_combination e4]
      exact T.sub_mem (T.neg_mem (T.mul_mem (T.mul_mem (ofNat_mem T 2) hdT) hQσ)) (aeval_mem_clF _ hσT))
    have hq1T : q1 ∈ T := by
      rw [show q1 = (derivative Q).eval σ - 2 * σ * Q2.eval σ - σ ^ 2 * (derivative Q2).eval σ by
        rw [eQ']; ring]
      exact T.sub_mem (T.sub_mem hQ'σ (T.mul_mem (T.mul_mem (ofNat_mem T 2) hσT) hE2))
        (T.mul_mem (T.pow_mem hσT 2) hE2')
    have hq0T : q0 ∈ T := by
      rw [show q0 = Q.eval σ - σ * (σ * Q2.eval σ + q1) by rw [eQ]; ring]
      exact T.sub_mem hQσ (T.mul_mem hσT (T.add_mem (T.mul_mem hσT hE2) hq1T))
    have hQT : ∀ k, Q.coeff k ∈ T := by
      intro k
      match k with
      | 0 => rw [hq0]; exact hq0T
      | 1 => rw [hq1]; exact hq1T
      | k + 2 => rw [← hQ2c]; exact hQ2T k
    refine ⟨S, hScard, fun k => ?_⟩
    rw [hQ]
    exact coeff_sq_mul_mem hρT hQT k

/-- **Two shifts share no critical value, generically, `n ≥ 3`, every characteristic.** -/
theorem gen_cross_two {n : ℕ} (hn : 3 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n)
    {hi hj : F[X]} (hne : hi ≠ hj) (hdi : hi.natDegree < n) (hdj : hj.natDegree < n)
    {a : Fin (n - 1) → K} (ha : AlgebraicIndependent F a) {s ρ σ : K}
    (h1 : (dirLine n a + hi.map (algebraMap F K) + C s * v.map (algebraMap F K)).eval ρ = 0)
    (h1' : (derivative (dirLine n a + hi.map (algebraMap F K) + C s * v.map (algebraMap F K))).eval ρ = 0)
    (h3 : (dirLine n a + hj.map (algebraMap F K) + C s * v.map (algebraMap F K)).eval σ = 0)
    (h3' : (derivative (dirLine n a + hj.map (algebraMap F K) + C s * v.map (algebraMap F K))).eval σ = 0) :
    False := by
  obtain ⟨hPm, hPn⟩ := line_monic (by omega) a (h := hi.map (algebraMap F K)) (v := v.map (algebraMap F K))
    (by rw [natDegree_map]; exact hdi) (by rw [natDegree_map]; omega) s
  have e : dirLine n a + hj.map (algebraMap F K) + C s * v.map (algebraMap F K) =
      dirLine n a + hi.map (algebraMap F K) + C s * v.map (algebraMap F K) + (hj - hi).map (algebraMap F K) := by
    rw [Polynomial.map_sub]; ring
  rw [e] at h3 h3'
  obtain ⟨S, hS, hT⟩ := two_double_roots_three hn hPm hPn (sub_ne_zero.2 (Ne.symm hne))
    ((natDegree_sub_le _ _).trans_lt (max_lt hdj hdi)) h1 h1' h3 h3'
  exact false_of_coeff_mem (by omega) hvn hi ha s S hS hT

end Generic

/-! ### `U`, `Ẽ` with the coefficients `a` as variables -/

section Poly

variable {F : Type*} [Field F]

/-- `Ẽ = contract 2 E`, `E(s) = Ẽ(s²)` in characteristic 2: it has the coefficients of `E`. -/
def Et (n : ℕ) (v h : F[X]) : (MvPolynomial (Fin (n - 1)) F)[X] := contract 2 (Egen n v h)

/-- `Res_X(W, U)`, `W = dirW g v`, `U = dirU g v`, over `F[a]`. -/
def resWU (n : ℕ) (v h : F[X]) : MvPolynomial (Fin (n - 1)) F :=
  resultant (dirW (GG n h) (vGen n v)) (dirU (GG n h) (vGen n v)) (2 * n - 2) (dirU (GG n h) (vGen n v)).natDegree

theorem totalDegree_coeff_hasseDeriv_le {τ : Type*} (A : (MvPolynomial τ F)[X]) (d : ℕ)
    (hA : ∀ j, (A.coeff j).totalDegree ≤ d) (k j : ℕ) : ((hasseDeriv k A).coeff j).totalDegree ≤ d := by
  rw [hasseDeriv_coeff]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [totalDegree_natCast, zero_add]
  exact hA _

theorem totalDegree_dirU_coeff (n : ℕ) (v h : F[X]) (k : ℕ) :
    ((dirU (GG n h) (vGen n v)).coeff k).totalDegree ≤ 1 := by
  rw [dirU, coeff_sub]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · simpa using totalDegree_coeff_mul_le (totalDegree_coeff_hasseDeriv_le _ _ (totalDegree_GG_coeff n h) 2)
      (fun j => (totalDegree_vGen_coeff n v j).le) k
  · simpa using totalDegree_coeff_mul_le (totalDegree_GG_coeff n h)
      (totalDegree_coeff_hasseDeriv_le _ _ (fun j => (totalDegree_vGen_coeff n v j).le) 2) k

theorem natDegree_GG {n : ℕ} (hn : 1 ≤ n) {h : F[X]} (hh : h.natDegree < n) : (GG n h).natDegree = n := by
  have e : (GG n h).map (algebraMap _ (KK F n)) = dirLine n (aK F n) + h.map (algebraMap F (KK F n)) := gK_eq n h
  rw [← natDegree_map_eq_of_injective (ιK_injective n), e]
  exact (dirLine_add_monic hn _ (by rw [natDegree_map]; exact hh)).2

theorem natDegree_dirU_le {n : ℕ} (hn : 1 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) {h : F[X]}
    (hh : h.natDegree < n) : (dirU (GG n h) (vGen n v)).natDegree ≤ 2 * n := by
  have hG := natDegree_GG hn hh
  have hV : (vGen n v).natDegree = v.natDegree :=
    natDegree_map_eq_of_injective (MvPolynomial.C_injective _ _) v
  rw [dirU]
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_mul_le.trans ?_
    have := natDegree_hasseDeriv_le (GG n h) 2
    omega
  · refine natDegree_mul_le.trans ?_
    have := natDegree_hasseDeriv_le (vGen n v) 2
    omega

theorem totalDegree_resWU_le {n : ℕ} (hn : 1 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) {h : F[X]}
    (hh : h.natDegree < n) : (resWU n v h).totalDegree ≤ 4 * n := by
  have := totalDegree_det_le (sylvester (dirW (GG n h) (vGen n v)) (dirU (GG n h) (vGen n v)) (2 * n - 2)
    (dirU (GG n h) (vGen n v)).natDegree) 1 fun i j =>
    sylvester_entry_le MvPolynomial.totalDegree _ _ _ _ 1 (totalDegree_dirW_coeff n v h)
      (totalDegree_dirU_coeff n v h) (by simp) i j
  rw [mul_one] at this
  have hU := natDegree_dirU_le hn hvn hh
  exact this.trans (by omega)

theorem Et_coeff_le (n : ℕ) (v h : F[X]) (j : ℕ) : ((Et n v h).coeff j).totalDegree ≤ 3 * n := by
  rw [Et, coeff_contract two_ne_zero]
  exact Egen_coeff_le n v h _

theorem Et_natDegree_le {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) (hv : v.Separable)
    {h : F[X]} (hh : h.natDegree < n) : (Et n v h).natDegree ≤ 2 * n - 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [Et, coeff_contract two_ne_zero]
  exact coeff_eq_zero_of_natDegree_lt ((Egen_natDegree_le hn hvn hv hh).trans_lt (by omega))

end Poly

/-! ### `Φ ≠ 0`: the generic point `K = Frac(F[a])^alg` in characteristic 2 -/

section GenericK

variable {F : Type*} [Field F]

theorem charP_KK (hF : ringChar F = 2) (n : ℕ) : CharP (KK F n) 2 := by
  have : CharP F 2 := ringChar.of_eq hF
  exact charP_of_injective_algebraMap (algebraMap F (KK F n)).injective 2

/-- **`E' = 0` in characteristic 2**: `E = κ ∏_{W(ρ)=0}(s + g(ρ)/v(ρ))` and every root of `W` is double. -/
theorem derivative_Egen (hF : ringChar F = 2) {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n)
    (hv : v.Separable) {h : F[X]} (hh : h.natDegree < n) : derivative (Egen n v h) = 0 := by
  have := charP_KK hF n
  obtain ⟨-, -, -, -, κ, -, hE⟩ := genK_form hn hvn hv hh
  apply Polynomial.map_injective _ (ιK_injective n)
  rw [Polynomial.map_zero, ← derivative_map, hE]
  exact derivative_C_mul_prod_two (derivative_dirW_two _ _) _ κ

/-- **`E(s) = Ẽ(s²)`.** -/
theorem Egen_eq_expand (hF : ringChar F = 2) {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n)
    (hv : v.Separable) {h : F[X]} (hh : h.natDegree < n) : Egen n v h = expand _ 2 (Et n v h) := by
  have : CharP F 2 := ringChar.of_eq hF
  exact (expand_contract 2 (derivative_Egen hF hn hvn hv hh) two_ne_zero).symm

theorem Et_ne_zero (hF : ringChar F = 2) {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n)
    (hv : v.Separable) {h : F[X]} (hh : h.natDegree < n) : Et n v h ≠ 0 := by
  intro h0
  have := Egen_eq_expand hF hn hvn hv hh
  rw [h0, map_zero] at this
  exact Egen_ne_zero hn hvn hv hh this

/-- **`Ẽ` is squarefree, generically**: `E.roots = 2 • (roots of Ẽ)^{1/2}` and every value of `E` has multiplicity
`≤ 3` (distinct roots of `W` have distinct values, and no root of `W` has order `≥ 4`). -/
theorem Et_sep (hF : ringChar F = 2) {n : ℕ} (hn : 3 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n)
    (hv : v.Separable) {h : F[X]} (hh : h.natDegree < n) :
    ((Et n v h).map (algebraMap _ (KK F n))).Separable := by
  classical
  have := charP_KK hF n
  obtain ⟨-, hW0, -, hvW, κ, hκ, hE⟩ := genK_form (by omega) hvn hv hh
  have hv' : derivative v ≠ 0 := derivative_ne_zero_of_separable hv (by omega)
  have hEx : (Egen n v h).map (algebraMap _ (KK F n)) = expand _ 2 ((Et n v h).map (algebraMap _ (KK F n))) := by
    rw [Egen_eq_expand hF (by omega) hvn hv hh, map_expand]
  have hEt0 : (Et n v h).map (algebraMap _ (KK F n)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (ιK_injective n)).2 (Et_ne_zero hF (by omega) hvn hv hh)
  rw [← nodup_roots_iff_of_splits hEt0 (IsAlgClosed.splits _)]
  have hroots : ((Egen n v h).map (algebraMap _ (KK F n))).roots =
      2 • (((Et n v h).map (algebraMap _ (KK F n))).roots.map (frobeniusEquiv (KK F n) 2).symm) := by
    rw [hEx]; exact roots_expand
  refine Multiset.Nodup.of_map (frobeniusEquiv (KK F n) 2).symm (nodup_of_two_nsmul fun x => ?_)
  rw [← hroots, hE, roots_C_mul_prod hκ]
  have hinj := gen_injOn (by omega) hvn h hh (aK_indep n) (gK_eq n h) (vK_eq n v) hW0 hvW
  refine count_map_le_of_injOn 3 (fun x hx y hy hxy => hinj x hx y hy (neg_injective hxy)) (fun ρ hρ => ?_) x
  rw [count_roots]
  exact gen_mult_le_three hn hvn hv' h hh (aK_indep n) (gK_eq n h) (vK_eq n v) hW0 ((mem_roots hW0).1 hρ)
    (hvW ρ hρ)

theorem Et_res_deriv_ne_zero (hF : ringChar F = 2) {n : ℕ} (hn : 3 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n)
    (hv : v.Separable) {h : F[X]} (hh : h.natDegree < n) :
    resultant (Et n v h) (derivative (Et n v h)) ≠ 0 := by
  refine res_ne_zero_of_map _ (ιK_injective n) ?_
  rw [← derivative_map]
  exact (separable_def _).mp (Et_sep hF hn hvn hv hh)

/-- **Two shifts share no root of `Ẽ`, generically**: a common root `t = s²` is a common root `s` of `Eᵢ`, `Eⱼ`. -/
theorem Et_res_ne_zero (hF : ringChar F = 2) {n : ℕ} (hn : 3 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n)
    (hv : v.Separable) {hi hj : F[X]} (hne : hi ≠ hj) (hdi : hi.natDegree < n) (hdj : hj.natDegree < n) :
    resultant (Et n v hi) (Et n v hj) ≠ 0 := by
  refine res_ne_zero_of_map _ (ιK_injective n) ?_
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (KK F n) (KK F n)]
  intro t
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rw [coe_aeval_eq_eval] at h1 h2
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t (by norm_num : 0 < 2)
  have e1 : ((Egen n v hi).map (algebraMap _ (KK F n))).eval s = 0 := by
    rw [Egen_eq_expand hF (by omega) hvn hv hdi, map_expand, expand_eval, hs]; exact h1
  have e2 : ((Egen n v hj).map (algebraMap _ (KK F n))).eval s = 0 := by
    rw [Egen_eq_expand hF (by omega) hvn hv hdj, map_expand, expand_eval, hs]; exact h2
  obtain ⟨ρ, hρ1, hρ2⟩ := genK_root (by omega) hvn hv hdi e1
  obtain ⟨σ, hσ1, hσ2⟩ := genK_root (by omega) hvn hv hdj e2
  rw [gK_eq, vK_eq] at hρ1 hρ2 hσ1 hσ2
  exact gen_cross_two hn hvn hne hdi hdj (aK_indep n) hρ1 hρ2 hσ1 hσ2

/-- **`W` and `U` have a nonzero resultant, generically.** -/
theorem resWU_ne_zero {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) (hv : v.Separable)
    {h : F[X]} (hh : h.natDegree < n) : resWU n v h ≠ 0 := by
  obtain ⟨-, hW0, hW, hvW, -⟩ := genK_form hn hvn hv hh
  have hco : IsCoprime (dirW (gK n h) (vK n v)) (dirU (gK n h) (vK n v)) :=
    gen_coprime_WU hn hvn h hh (aK_indep n) (gK_eq n h) (vK_eq n v)
      (fun ρ hρ => hvW ρ ((mem_roots hW0).2 hρ))
  have hUn : (dirU (gK n h) (vK n v)).natDegree = (dirU (GG n h) (vGen n v)).natDegree := by
    rw [gK, vK, ← dirU_map]; exact natDegree_map_eq_of_injective (ιK_injective n) _
  intro h0
  have := congrArg (algebraMap _ (KK F n)) h0
  rw [resWU, ← resultant_map_map, map_zero, dirW_map, dirU_map] at this
  exact res_ne_zero_of_coprime hW hUn hco this

end GenericK

/-! ### The bad-line polynomial -/

section Phi

variable {F : Type*} [Field F]

/-- The factors of one shift: `lc(Ẽ)`, `Res(Ẽ, Ẽ')`, `Res_X(g, v)` and `Res_X(W, U)`. -/
def PhiA2 (n : ℕ) (v h : F[X]) : MvPolynomial (Fin (n - 1)) F :=
  (Et n v h).leadingCoeff * resultant (Et n v h) (derivative (Et n v h)) *
    resultant (GG n h) (vGen n v) n (n - 1) * resWU n v h

/-- **The bad lines along `v` in characteristic 2**:
`Φ = ∏ᵢ lc(Ẽᵢ) Res(Ẽᵢ, Ẽᵢ') Res_X(gᵢ, v) Res_X(Wᵢ, Uᵢ) ∏_{j ≠ i} Res(Ẽᵢ, Ẽⱼ)`. -/
def dirPhi2 (n : ℕ) (v : F[X]) {m : ℕ} (h : Fin m → F[X]) : MvPolynomial (Fin (n - 1)) F :=
  ∏ i, (PhiA2 n v (h i) * ∏ j, if i = j then 1 else resultant (Et n v (h i)) (Et n v (h j)))

theorem dirPhi2_ne_zero (hF : ringChar F = 2) {n : ℕ} (hn : 3 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n)
    (hv : v.Separable) {m : ℕ} {h : Fin m → F[X]} (hinj : Function.Injective h) (hd : ∀ i, (h i).natDegree < n) :
    dirPhi2 n v h ≠ 0 := by
  unfold dirPhi2
  rw [Finset.prod_ne_zero_iff]
  intro i _
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (leadingCoeff_ne_zero.2 (Et_ne_zero hF (by omega) hvn hv (hd i)))
    (Et_res_deriv_ne_zero hF hn hvn hv (hd i))) (resGV_ne_zero (by omega) hvn hv (hd i)))
    (resWU_ne_zero (by omega) hvn hv (hd i))) ?_
  rw [Finset.prod_ne_zero_iff]
  intro j _
  split_ifs with hij
  · exact one_ne_zero
  · exact Et_res_ne_zero hF hn hvn hv (hinj.ne hij) (hd i) (hd j)

theorem PhiA2_totalDegree_le {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) (hv : v.Separable)
    {h : F[X]} (hh : h.natDegree < n) : (PhiA2 n v h).totalDegree ≤ 12 * n ^ 2 + 9 * n := by
  have c := Et_coeff_le n v h
  have c' := totalDegree_coeff_derivative_le _ _ c
  have d := Et_natDegree_le hn hvn hv hh
  have d' : (derivative (Et n v h)).natDegree ≤ 2 * n :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (d.trans (Nat.sub_le _ _)))
  have r := totalDegree_resultant_le _ _ _ c c'
  have r' : (resultant (Et n v h) (derivative (Et n v h))).totalDegree ≤ (2 * n + 2 * n) * (3 * n) :=
    r.trans (Nat.mul_le_mul_right _ (Nat.add_le_add (d.trans (Nat.sub_le _ _)) d'))
  have l : (Et n v h).leadingCoeff.totalDegree ≤ 3 * n := c _
  have g := totalDegree_resGV_le n v h
  have w := totalDegree_resWU_le (by omega) hvn hh
  unfold PhiA2
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _) _).trans ?_
  have r'' : (resultant (Et n v h) (derivative (Et n v h))).totalDegree ≤ 12 * n ^ 2 :=
    r'.trans (le_of_eq (by ring))
  have g' : (resultant (GG n h) (vGen n v) n (n - 1)).totalDegree ≤ 2 * n := g.trans (by omega)
  linarith

theorem resEt_totalDegree_le {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) (hv : v.Separable)
    {hi hj : F[X]} (hdi : hi.natDegree < n) (hdj : hj.natDegree < n) :
    (resultant (Et n v hi) (Et n v hj)).totalDegree ≤ 12 * n ^ 2 := by
  have r := totalDegree_resultant_le _ _ _ (Et_coeff_le n v hi) (Et_coeff_le n v hj)
  have di := (Et_natDegree_le hn hvn hv hdi).trans (Nat.sub_le _ _)
  have dj := (Et_natDegree_le hn hvn hv hdj).trans (Nat.sub_le _ _)
  refine r.trans ((Nat.mul_le_mul_right _ (Nat.add_le_add di dj)).trans ?_)
  nlinarith

theorem dirPhi2_totalDegree_le {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) (hv : v.Separable)
    {m : ℕ} {h : Fin m → F[X]} (hd : ∀ i, (h i).natDegree < n) :
    (dirPhi2 n v h).totalDegree ≤ 64 * (m + 1) ^ 2 * n ^ 2 := by
  unfold dirPhi2
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hB : ∀ i j, (if i = j then (1 : MvPolynomial (Fin (n - 1)) F) else
      resultant (Et n v (h i)) (Et n v (h j))).totalDegree ≤ 12 * n ^ 2 := by
    intro i j
    split_ifs
    · simp
    · exact resEt_totalDegree_le hn hvn hv (hd i) (hd j)
  have hi : ∀ i, (PhiA2 n v (h i) * ∏ j, if i = j then (1 : MvPolynomial (Fin (n - 1)) F) else
      resultant (Et n v (h i)) (Et n v (h j))).totalDegree ≤ 12 * n ^ 2 + 9 * n + m * (12 * n ^ 2) := by
    intro i
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (PhiA2_totalDegree_le hn hvn hv (hd i)) ?_)
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ j, (if i = j then (1 : MvPolynomial (Fin (n - 1)) F) else
          resultant (Et n v (h i)) (Et n v (h j))).totalDegree ≤ ∑ _j : Fin m, 12 * n ^ 2 :=
          Finset.sum_le_sum fun j _ => hB i j
      _ = m * (12 * n ^ 2) := by simp
  have hnn : n ≤ n ^ 2 := by nlinarith
  have hmn : m * n ≤ m * n ^ 2 := Nat.mul_le_mul_left _ hnn
  calc ∑ i, (PhiA2 n v (h i) * ∏ j, if i = j then (1 : MvPolynomial (Fin (n - 1)) F) else
        resultant (Et n v (h i)) (Et n v (h j))).totalDegree
      ≤ ∑ _i : Fin m, (12 * n ^ 2 + 9 * n + m * (12 * n ^ 2)) := Finset.sum_le_sum fun i _ => hi i
    _ = m * (12 * n ^ 2 + 9 * n + m * (12 * n ^ 2)) := by simp
    _ = 12 * (m * n ^ 2) + 9 * (m * n) + 12 * (m ^ 2 * n ^ 2) := by ring
    _ ≤ 12 * (m * n ^ 2) + 9 * (m * n ^ 2) + 12 * (m ^ 2 * n ^ 2) :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ hmn) _) _
    _ ≤ 64 * (m + 1) ^ 2 * n ^ 2 := by
      have e : 64 * (m + 1) ^ 2 * n ^ 2 = (12 * (m * n ^ 2) + 9 * (m * n ^ 2) + 12 * (m ^ 2 * n ^ 2)) +
          (52 * (m ^ 2 * n ^ 2) + 107 * (m * n ^ 2) + 64 * n ^ 2) := by ring
      rw [e]
      exact Nat.le_add_right _ _

end Phi

/-! ### At a point off `Φ = 0` -/

section Spec

variable {F : Type*} [Field F]

open Classical in
/-- **One shift at a good point, characteristic 2.** Where `PhiA2` does not vanish: `g = dirLine n a + h` is coprime to
`v`, `Ẽ(a)` keeps its degree, every `g + cv` has at least `n − 1` distinct roots over `F̄`, and an inseparable `g + cv`
has `Ẽ(a)(c²) = 0`. -/
theorem spec_one_two (hF : ringChar F = 2) {n : ℕ} (hn : 3 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n)
    (hv : v.Separable) {h : F[X]} (hh : h.natDegree < n) (a : Fin (n - 1) → F)
    (ha : MvPolynomial.eval a (PhiA2 n v h) ≠ 0) :
    IsCoprime (dirLine n a + h) v ∧
      MvPolynomial.eval a (Et n v h).leadingCoeff ≠ 0 ∧
      (∀ c : AlgebraicClosure F, n ≤ ((dirLine n a + h).map (algebraMap F (AlgebraicClosure F)) +
        C c * v.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card + 1) ∧
      (∀ c : AlgebraicClosure F, ¬ ((dirLine n a + h).map (algebraMap F (AlgebraicClosure F)) +
        C c * v.map (algebraMap F (AlgebraicClosure F))).Separable →
        (((Et n v h).map (MvPolynomial.eval a)).map (algebraMap F (AlgebraicClosure F))).eval (c ^ 2) = 0) := by
  have : CharP F 2 := ringChar.of_eq hF
  have : CharP (AlgebraicClosure F) 2 :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective 2
  have hPA := ha
  simp only [PhiA2, map_mul] at hPA
  have hlc := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hPA))
  have hr1 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hPA))
  have hr2 := right_ne_zero_of_mul (left_ne_zero_of_mul hPA)
  have hr3 := right_ne_zero_of_mul hPA
  have hfm := dirLine_add_monic (by omega) a hh
  have hcop : IsCoprime (dirLine n a + h) v := by
    apply isCoprime_of_resultant_ne_zero hfm.1.ne_zero (k := n - 1) (by omega)
    rw [hfm.2, ← GG_map_eval n h a, ← vGen_map_eval n v a, resultant_map_map]
    exact hr2
  have hsepEt : ((Et n v h).map (MvPolynomial.eval a)).Separable := by
    have := coprime_of_map_res (MvPolynomial.eval a) hlc hr1
    rw [← derivative_map] at this
    exact (separable_def _).mpr this
  have hvn' : v.natDegree = n - 2 + 1 := by omega
  obtain ⟨hWn, -⟩ := dirW_natDegree (k := n - 2) hfm.1 (by omega) hvn'
  have hWF0 : dirW (dirLine n a + h) v ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hWn; omega
  have hWa : (dirW (GG n h) (vGen n v)).map (MvPolynomial.eval a) = dirW (dirLine n a + h) v := by
    rw [dirW_map, GG_map_eval, vGen_map_eval]
  have hUa : (dirU (GG n h) (vGen n v)).map (MvPolynomial.eval a) = dirU (dirLine n a + h) v := by
    rw [dirU_map, GG_map_eval, vGen_map_eval]
  have hWU : IsCoprime (dirW (dirLine n a + h) v) (dirU (dirLine n a + h) v) := by
    apply isCoprime_of_resultant_ne_zero hWF0 (k := (dirU (GG n h) (vGen n v)).natDegree)
    · rw [← hUa]; exact natDegree_map_le
    · rw [show (dirW (dirLine n a + h) v).natDegree = 2 * n - 2 by rw [hWn]; omega, ← hWa, ← hUa,
        resultant_map_map]
      exact hr3
  have hgL : ((dirLine n a + h).map (algebraMap F (AlgebraicClosure F))).Monic ∧
      ((dirLine n a + h).map (algebraMap F (AlgebraicClosure F))).natDegree = n :=
    ⟨hfm.1.map _, by rw [hfm.1.natDegree_map, hfm.2]⟩
  have hEL : ∀ s, (expand _ 2 (((Et n v h).map (MvPolynomial.eval a)).map (algebraMap F (AlgebraicClosure F)))).eval s =
      resultant (dirW ((dirLine n a + h).map (algebraMap F (AlgebraicClosure F))) (v.map (algebraMap F (AlgebraicClosure F))))
        ((dirLine n a + h).map (algebraMap F (AlgebraicClosure F)) + C s * v.map (algebraMap F (AlgebraicClosure F)))
        (2 * n - 2) n := by
    intro s
    rw [← map_expand, ← map_expand, ← Egen_eq_expand hF (by omega) hvn hv hh, Polynomial.map_map, Egen_eval,
      ← Polynomial.map_map, ← Polynomial.map_map, GG_map_eval, vGen_map_eval]
  have hWUL : IsCoprime (dirW ((dirLine n a + h).map (algebraMap F (AlgebraicClosure F))) (v.map (algebraMap F (AlgebraicClosure F))))
      (dirU ((dirLine n a + h).map (algebraMap F (AlgebraicClosure F))) (v.map (algebraMap F (AlgebraicClosure F)))) := by
    rw [← dirW_map, ← dirU_map]
    exact hWU.map (mapRingHom (algebraMap F (AlgebraicClosure F)))
  have hcopL : IsCoprime ((dirLine n a + h).map (algebraMap F (AlgebraicClosure F)))
      (v.map (algebraMap F (AlgebraicClosure F))) := hcop.map (mapRingHom (algebraMap F (AlgebraicClosure F)))
  obtain ⟨hm, hs⟩ := spec_L (by omega) hgL.1 hgL.2 (by rw [natDegree_map]; exact hvn) hcopL hv.map hEL
    hsepEt.map hWUL
  exact ⟨hcop, hlc, hm, hs⟩

end Spec

end DirMorseTwo

open Classical in
/-- **The Morse conditions along a direction, off one hypersurface, in characteristic 2** (Carmon–Rudnick §3–4 for the
lines `f_a + t v`, with `W = g'v + gv' = S²`). For a field `F` of characteristic 2, `n ≥ 3` and distinct `h₁, …, h_m` of
degree `< n` there are a separable `v` of degree `n − 1` and a nonzero `Φ` in the `n − 1` coefficients, of total degree
`≤ 64 (m+1)² n²`, such that off `Φ = 0`, with `gᵢ = dirLine n a + hᵢ`: `gᵢ` is coprime to `v`; every `gᵢ + c v` (`c ∈ F̄`)
has at least `n − 1` distinct roots; and at each `c` at most one of the `gᵢ + c v` is inseparable. -/
theorem dir_good_lines_two {F : Type*} [Field F] (hF : ringChar F = 2) {n m : ℕ} (hn : 3 ≤ n)
    (h : Fin m → F[X]) (hinj : Function.Injective h) (hd : ∀ i, (h i).natDegree < n) :
    ∃ v : F[X], v.natDegree + 1 = n ∧ v.Separable ∧
      ∃ Φ : MvPolynomial (Fin (n - 1)) F, Φ ≠ 0 ∧ Φ.totalDegree ≤ 64 * (m + 1) ^ 2 * n ^ 2 ∧
        ∀ a : Fin (n - 1) → F, MvPolynomial.eval a Φ ≠ 0 →
          (∀ i, IsCoprime (dirLine n a + h i) v) ∧
          (∀ i (c : AlgebraicClosure F), n ≤ ((dirLine n a + h i).map (algebraMap F (AlgebraicClosure F)) +
              C c * v.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card + 1) ∧
          (∀ (c : AlgebraicClosure F) (i j : Fin m), i ≠ j →
            ((dirLine n a + h i).map (algebraMap F (AlgebraicClosure F)) + C c * v.map (algebraMap F (AlgebraicClosure F))).Separable ∨
            ((dirLine n a + h j).map (algebraMap F (AlgebraicClosure F)) + C c * v.map (algebraMap F (AlgebraicClosure F))).Separable) := by
  obtain ⟨v, hvn, hv⟩ := DirMorse.exists_dir (F := F) (by omega : 2 ≤ n)
  refine ⟨v, hvn, hv, DirMorseTwo.dirPhi2 n v h, DirMorseTwo.dirPhi2_ne_zero hF hn hvn hv hinj hd,
    DirMorseTwo.dirPhi2_totalDegree_le (by omega) hvn hv hd, fun a ha => ?_⟩
  have hfac : ∀ i, MvPolynomial.eval a (DirMorseTwo.PhiA2 n v (h i)) ≠ 0 ∧ ∀ j, i ≠ j →
      MvPolynomial.eval a (resultant (DirMorseTwo.Et n v (h i)) (DirMorseTwo.Et n v (h j))) ≠ 0 := by
    intro i
    have hΦ := ha
    unfold DirMorseTwo.dirPhi2 at hΦ
    rw [map_prod, Finset.prod_ne_zero_iff] at hΦ
    have hi := hΦ i (Finset.mem_univ _)
    rw [map_mul] at hi
    refine ⟨left_ne_zero_of_mul hi, fun j hij => ?_⟩
    have hj := right_ne_zero_of_mul hi
    rw [map_prod, Finset.prod_ne_zero_iff] at hj
    have := hj j (Finset.mem_univ _)
    rwa [if_neg hij] at this
  have hspec := fun i => DirMorseTwo.spec_one_two hF hn hvn hv (hd i) a (hfac i).1
  refine ⟨fun i => (hspec i).1, fun i c => (hspec i).2.2.1 c, fun c i j hij => ?_⟩
  by_contra hcon
  rw [not_or] at hcon
  have z1 := (hspec i).2.2.2 c hcon.1
  have z2 := (hspec j).2.2.2 c hcon.2
  have hcop : IsCoprime
      (((DirMorseTwo.Et n v (h i)).map (MvPolynomial.eval a)).map (algebraMap F (AlgebraicClosure F)))
      (((DirMorseTwo.Et n v (h j)).map (MvPolynomial.eval a)).map (algebraMap F (AlgebraicClosure F))) :=
    (DirMorse.coprime_of_map_res (MvPolynomial.eval a) (hspec i).2.1 ((hfac i).2 j hij)).map
      (mapRingHom (algebraMap F (AlgebraicClosure F)))
  exact DirMorse.not_coprime_of_root z1 z2 hcop

end RH.PrimeTuples

#print axioms RH.PrimeTuples.dir_good_lines_two
