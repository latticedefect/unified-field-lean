import Vendor.Whole.Jan01.PrimeTuples.DirCover
import Vendor.Whole.Jan01.ChowlaAll.Chowla

/-!
# Part F: the Morse conditions along a direction `v`, off one hypersurface `Φ = 0`

Tom, 2027-01-01: "now do characteristic p ≤ n". Part F of `dag/plans/2027-01-01_prime_tuples_small_characteristic.md`.

For a field `F` of characteristic `≠ 2`, `n ≥ 2` and distinct `h₁, …, h_m` of degree `< n` there are a separable `v` of degree
`n − 1` and a nonzero `Φ ∈ F[a₀, …, a_{n−2}]` of total degree `≤ 16 (m+1)² n²` such that off `Φ = 0`, with
`gᵢ = dirLine n a + hᵢ`: `gᵢ` is coprime to `v`; every `gᵢ + c v` (`c ∈ F̄`) has at least `n − 1` distinct roots; and at each
`c` at most one of the `gᵢ + c v` is inseparable (`RH.PrimeTuples.dir_good_lines`).

Carmon–Rudnick §3–4 along `v`. With `W = g'v − gv'` (`dirW`; `deg W = 2n − 2`, leading coefficient `lc v` in every
characteristic, and `W = P'v − Pv'` for every `P = g + cv`), `E(s) = Res_X(W, g + s v) = lc(v)ⁿ ∏_{W(ρ)=0} (g(ρ) + s v(ρ))`
(`res_eq_prod`, `E_eq`). If `E` is squarefree, a root of multiplicity `e` of `g + cv` is a root of `W` of order `≥ e − 1`
with `g/v = −c`, so `g + cv` has at most one double root (`morse_dir`); an inseparable `g + cv` is a root of `E`
(`res_zero_of_not_separable`). `Φ` is the product of `lc(Eᵢ)`, `Res(Eᵢ, Eᵢ')`, `Res(Eᵢ, Eⱼ)` (`i ≠ j`) and `Res_X(gᵢ, v)`.

Generically (`a` independent, in `K = Frac(F[a])^alg`) the transcendence argument needs no rank computation: the coefficients
of `P_s = g + s v` lie in the field of its roots and determine `(a, s)`, so `P_s` has `≥ n − 1` distinct roots
(`gen_distinct`); a double root of `W` is a triple root of some `P_s`, two roots of `W` with one value are two double roots
(`gen_nodup`). A shared value of two shifts is a double root `ρ` of `P` and `σ` of `P + δ`: with `P = (X − ρ)² Q` the
coefficients lie in a field with `n − 2` generators (`two_double_roots`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimeTuples

open Polynomial

namespace DirMorse

open RH.ChowlaAll RH.ChowlaAll.ResNonzero

/-! ### Coefficients in a subfield -/

section Coeff

variable {K : Type*} [Field K]

theorem coeff_mul_mem {T : Subfield K} {p q : K[X]} (hp : ∀ k, p.coeff k ∈ T) (hq : ∀ k, q.coeff k ∈ T)
    (k : ℕ) : (p * q).coeff k ∈ T := by
  rw [coeff_mul]
  exact T.sum_mem fun x _ => T.mul_mem (hp _) (hq _)

theorem coeff_X_sub_C_mem {T : Subfield K} {r : K} (hr : r ∈ T) (k : ℕ) : (X - C r).coeff k ∈ T := by
  rw [coeff_sub, coeff_X, coeff_C]
  refine T.sub_mem ?_ ?_
  · split_ifs
    · exact T.one_mem
    · exact T.zero_mem
  · split_ifs
    · exact hr
    · exact T.zero_mem

theorem coeff_prod_X_sub_C_mem {T : Subfield K} (s : Multiset K) (hs : ∀ x ∈ s, x ∈ T) :
    ∀ k, ((s.map fun r => X - C r).prod).coeff k ∈ T := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k
    rw [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs
    · exact T.one_mem
    · exact T.zero_mem
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact coeff_mul_mem (coeff_X_sub_C_mem (hs r (Multiset.mem_cons.2 (Or.inl rfl))))
      (ih fun x hx => hs x (Multiset.mem_cons.2 (Or.inr hx)))

theorem eval_mem_of_coeff_mem {T : Subfield K} {p : K[X]} (hp : ∀ k, p.coeff k ∈ T) {x : K} (hx : x ∈ T) :
    p.eval x ∈ T := by
  rw [eval_eq_sum_range]
  exact T.sum_mem fun k _ => T.mul_mem (hp k) (T.pow_mem hx k)

theorem coeff_derivative_mem {T : Subfield K} {p : K[X]} (hp : ∀ k, p.coeff k ∈ T) (k : ℕ) :
    (derivative p).coeff k ∈ T := by
  rw [coeff_derivative]
  exact T.mul_mem (hp _) (T.add_mem (natCast_mem T k) T.one_mem)

theorem coeff_sq_mul_mem {T : Subfield K} {ρ : K} (hρ : ρ ∈ T) {Q : K[X]} (hQ : ∀ k, Q.coeff k ∈ T) (k : ℕ) :
    ((X - C ρ) ^ 2 * Q).coeff k ∈ T := by
  rw [sq]
  exact coeff_mul_mem (coeff_mul_mem (coeff_X_sub_C_mem hρ) (coeff_X_sub_C_mem hρ)) hQ k

theorem monic_coeff_mem {T : Subfield K} {Q : K[X]} (hQ : Q.Monic) {d : ℕ} (hd : Q.natDegree = d)
    (hlow : ∀ k < d, Q.coeff k ∈ T) (k : ℕ) : Q.coeff k ∈ T := by
  rcases lt_trichotomy k d with hk | hk | hk
  · exact hlow k hk
  · rw [hk, ← hd, hQ.coeff_natDegree]; exact T.one_mem
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact T.zero_mem

end Coeff

/-! ### The polynomial `W = g'v − gv'` -/

/-- `W = g'v − gv'`: its roots are the critical points of `g/v`, and it is the same for every `g + cv`. -/
def dirW {R : Type*} [CommRing R] (g v : R[X]) : R[X] := derivative g * v - g * derivative v

theorem dirW_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (g v : R[X]) :
    (dirW g v).map φ = dirW (g.map φ) (v.map φ) := by
  simp only [dirW, Polynomial.map_sub, Polynomial.map_mul, derivative_map]

theorem dirW_add {R : Type*} [CommRing R] (g v : R[X]) (c : R) : dirW (g + C c * v) v = dirW g v := by
  simp only [dirW, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add]
  ring

theorem derivative_dirW {R : Type*} [CommRing R] (P v : R[X]) :
    derivative (dirW P v) = derivative (derivative P) * v - P * derivative (derivative v) := by
  simp only [dirW, derivative_sub, derivative_mul]
  ring

section Field

variable {L : Type*} [Field L]

theorem not_coprime_of_root {p q : L[X]} {x : L} (hp : p.eval x = 0) (hq : q.eval x = 0) : ¬ IsCoprime p q := by
  rintro ⟨u, w, huw⟩
  have := congrArg (eval x) huw
  simp [eval_add, eval_mul, hp, hq] at this

theorem add_C_mul_monic {n : ℕ} {g v : L[X]} (hg : g.Monic) (hgn : g.natDegree = n) (hvn : v.natDegree < n)
    (c : L) : (g + C c * v).Monic ∧ (g + C c * v).natDegree = n := by
  have hlt : (C c * v).degree < g.degree := by
    rw [degree_eq_natDegree hg.ne_zero, hgn]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (natDegree_C_mul_le c v).trans_lt hvn)
  exact ⟨hg.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, hgn]⟩

/-- **`deg W = 2n − 2`, leading coefficient `lc v`**, in every characteristic: `n · lc v − (n − 1) · lc v`. -/
theorem dirW_natDegree {k : ℕ} {g v : L[X]} (hg : g.Monic) (hgn : g.natDegree = k + 2)
    (hvn : v.natDegree = k + 1) :
    (dirW g v).natDegree = 2 * k + 2 ∧ (dirW g v).leadingCoeff = v.leadingCoeff := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hvn
  have hg1 : g.coeff (k + 1 + 1) = 1 := by rw [show k + 1 + 1 = k + 2 by ring, ← hgn]; exact hg.coeff_natDegree
  have hd1 : (derivative g).natDegree ≤ k + 1 := (natDegree_derivative_le g).trans (by omega)
  have hd2 : (derivative v).natDegree ≤ k := (natDegree_derivative_le v).trans (by omega)
  have hc1 : (derivative g * v).coeff (2 * k + 2) = ((k : L) + 2) * v.leadingCoeff := by
    rw [show 2 * k + 2 = (k + 1) + (k + 1) by ring, coeff_mul_add_eq_of_natDegree_le hd1 hvn.le, coeff_derivative, hg1,
      leadingCoeff, hvn]
    push_cast; ring
  have hc2 : (g * derivative v).coeff (2 * k + 2) = ((k : L) + 1) * v.leadingCoeff := by
    rw [show 2 * k + 2 = (k + 2) + k by ring, coeff_mul_add_eq_of_natDegree_le hgn.le hd2, coeff_derivative,
      show k + 2 = k + 1 + 1 by ring, hg1, leadingCoeff, hvn]
    ring
  have hc : (dirW g v).coeff (2 * k + 2) = v.leadingCoeff := by
    rw [dirW, coeff_sub, hc1, hc2]; ring
  have hle : (dirW g v).natDegree ≤ 2 * k + 2 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by omega)
  have hlc : v.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hv0
  have hn : (dirW g v).natDegree = 2 * k + 2 :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hc]; exact hlc)
  exact ⟨hn, by rw [leadingCoeff, hn, hc]⟩

/-- At a root of `W`, `v ≠ 0` when `g, v` are coprime and `v` is separable. -/
theorem eval_v_ne_zero {g v : L[X]} (hv : v.Separable) (hgv : IsCoprime g v) {ρ : L}
    (hW : (dirW g v).eval ρ = 0) : v.eval ρ ≠ 0 := by
  intro h0
  have h1 : g.eval ρ * (derivative v).eval ρ = 0 := by
    simp only [dirW, eval_sub, eval_mul, h0, mul_zero, zero_sub, neg_eq_zero] at hW
    exact hW
  rcases mul_eq_zero.1 h1 with h | h
  · exact not_coprime_of_root h h0 hgv
  · exact not_coprime_of_root h0 h ((separable_def v).mp hv)

/-- At a root `ρ` of `W` that is a root of `P = g + cv`, with `v(ρ) ≠ 0`, `ρ` is a double root of `P`. -/
theorem deriv_eval_zero_of_W {g v : L[X]} {c ρ : L} (hW : (dirW g v).eval ρ = 0) (hv : v.eval ρ ≠ 0)
    (hP : (g + C c * v).eval ρ = 0) : (derivative (g + C c * v)).eval ρ = 0 := by
  rw [← dirW_add g v c, dirW, eval_sub, eval_mul, eval_mul, hP, zero_mul, sub_zero] at hW
  exact (mul_eq_zero.1 hW).resolve_right hv

/-- **`E(s) = Res_X(W, g + s v)` is a product over the roots of `W`.** -/
theorem res_eq_prod [IsAlgClosed L] {n : ℕ} {g v : L[X]} (hW : (dirW g v).natDegree = 2 * n - 2)
    (hgn : g.natDegree = n) (hvn : v.natDegree < n) (s : L) :
    resultant (dirW g v) (g + C s * v) (2 * n - 2) n =
      (dirW g v).leadingCoeff ^ n * ((dirW g v).roots.map fun ρ => g.eval ρ + s * v.eval ρ).prod := by
  have hP : (g + C s * v).natDegree ≤ n :=
    (natDegree_add_le _ _).trans (max_le hgn.le ((natDegree_C_mul_le _ _).trans hvn.le))
  rw [← hW, resultant_eq_prod_eval _ _ n hP (IsAlgClosed.splits _)]
  congr 2
  refine Multiset.map_congr rfl fun ρ _ => ?_
  simp [eval_add, eval_mul, eval_C]

/-- **`E` as a polynomial in `s`**: `E = κ ∏_{W(ρ)=0} (s + g(ρ)/v(ρ))`, `κ ≠ 0`. -/
theorem E_eq [IsAlgClosed L] {n : ℕ} {g v E : L[X]} (hW0 : dirW g v ≠ 0)
    (hW : (dirW g v).natDegree = 2 * n - 2) (hgn : g.natDegree = n) (hvn : v.natDegree < n)
    (hvW : ∀ ρ ∈ (dirW g v).roots, v.eval ρ ≠ 0)
    (hE : ∀ s, E.eval s = resultant (dirW g v) (g + C s * v) (2 * n - 2) n) :
    ∃ κ : L, κ ≠ 0 ∧
      E = C κ * ((((dirW g v).roots.map fun ρ => -(g.eval ρ / v.eval ρ))).map fun r => X - C r).prod := by
  refine ⟨(dirW g v).leadingCoeff ^ n * ((dirW g v).roots.map fun ρ => v.eval ρ).prod, ?_, ?_⟩
  · refine mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.2 hW0)) (Multiset.prod_ne_zero fun h0 => ?_)
    obtain ⟨ρ, hρ, h⟩ := Multiset.mem_map.1 h0
    exact hvW ρ hρ h
  · refine Polynomial.funext fun s => ?_
    rw [hE, res_eq_prod hW hgn hvn, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Multiset.map_map,
      mul_assoc, ← Multiset.prod_map_mul]
    congr 2
    refine Multiset.map_congr rfl fun ρ hρ => ?_
    have hv := hvW ρ hρ
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
    field_simp
    ring

theorem roots_C_mul_prod {κ : L} (hκ : κ ≠ 0) (M : Multiset L) :
    (C κ * (M.map fun r => X - C r).prod).roots = M := by
  rw [roots_C_mul _ hκ, roots_multiset_prod_X_sub_C]

theorem C_mul_prod_ne_zero {κ : L} (hκ : κ ≠ 0) (M : Multiset L) : C κ * (M.map fun r => X - C r).prod ≠ 0 :=
  mul_ne_zero (C_ne_zero.2 hκ) (monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r).ne_zero

/-- **Morse along `v`.** If the values `g/v` at the roots of `W` are distinct, every `g + cv` has at least `n − 1` distinct
roots: a root of multiplicity `e` is a root of `W` of order `≥ e − 1`, with `g/v = −c` there. -/
theorem morse_dir [IsAlgClosed L] [DecidableEq L] {n : ℕ} {g v : L[X]} (hg : g.Monic) (hgn : g.natDegree = n)
    (hvn : v.natDegree < n) (hW0 : dirW g v ≠ 0) (hvW : ∀ ρ ∈ (dirW g v).roots, v.eval ρ ≠ 0)
    (hnd : ((dirW g v).roots.map fun ρ => g.eval ρ / v.eval ρ).Nodup) (c : L) :
    n ≤ (g + C c * v).roots.toFinset.card + 1 := by
  obtain ⟨hPm, hPn⟩ := add_C_mul_monic hg hgn hvn c
  have hP0 : g + C c * v ≠ 0 := hPm.ne_zero
  have hcard : Multiset.card (g + C c * v).roots = n := by rw [IsAlgClosed.card_roots_eq_natDegree, hPn]
  have hle : (g + C c * v).roots - (g + C c * v).roots.dedup ≤ (dirW g v).roots := by
    rw [Multiset.le_iff_count]
    intro β
    rw [Multiset.count_sub, Multiset.count_dedup]
    split_ifs with hβ
    · rw [count_roots, count_roots]
      have h1 := pow_rootMultiplicity_dvd (g + C c * v) β
      have h2 := pow_sub_one_dvd_derivative_of_pow_dvd h1
      have h3 : (X - C β) ^ ((g + C c * v).rootMultiplicity β - 1) ∣ g + C c * v :=
        (pow_dvd_pow _ (Nat.sub_le _ _)).trans h1
      have h4 : (X - C β) ^ ((g + C c * v).rootMultiplicity β - 1) ∣ dirW g v := by
        rw [← dirW_add g v c, dirW]
        exact dvd_sub (dvd_mul_of_dvd_left h2 _) (dvd_mul_of_dvd_left h3 _)
      exact (le_rootMultiplicity_iff hW0).mpr h4
    · simp [Multiset.count_eq_zero.mpr hβ]
  have hval : ∀ β ∈ (g + C c * v).roots - (g + C c * v).roots.dedup, g.eval β / v.eval β = -c := by
    intro β hβ
    have hβR : β ∈ (g + C c * v).roots := Multiset.mem_of_le (Multiset.sub_le_self _ _) hβ
    have hβW : β ∈ (dirW g v).roots := Multiset.mem_of_le hle hβ
    rw [mem_roots hP0, IsRoot.def, eval_add, eval_mul, eval_C] at hβR
    have hv := hvW β hβW
    field_simp
    linear_combination hβR
  have hnd2 : (((g + C c * v).roots - (g + C c * v).roots.dedup).map fun ρ => g.eval ρ / v.eval ρ).Nodup :=
    Multiset.nodup_of_le (Multiset.map_le_map hle) hnd
  have h1 : Multiset.card ((g + C c * v).roots - (g + C c * v).roots.dedup) ≤ 1 := by
    have hcnt := Multiset.nodup_iff_count_le_one.mp hnd2 (-c)
    have : Multiset.count (-c) (((g + C c * v).roots - (g + C c * v).roots.dedup).map
        fun ρ => g.eval ρ / v.eval ρ) = Multiset.card ((g + C c * v).roots - (g + C c * v).roots.dedup) := by
      rw [← Multiset.card_map (fun ρ => g.eval ρ / v.eval ρ)]
      refine Multiset.count_eq_card.mpr fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      exact (hval y hy).symm
    omega
  have h2 : Multiset.card ((g + C c * v).roots - (g + C c * v).roots.dedup) =
      Multiset.card (g + C c * v).roots - Multiset.card (g + C c * v).roots.dedup :=
    Multiset.card_sub (Multiset.dedup_le _)
  have h3 : Multiset.card (g + C c * v).roots.dedup ≤ Multiset.card (g + C c * v).roots :=
    Multiset.card_le_card (Multiset.dedup_le _)
  rw [Multiset.card_toFinset]
  omega

/-- **An inseparable `g + cv` is a root of `E`.** A repeated root of `P = g + cv` is a root of `W = P'v − Pv'`. -/
theorem res_zero_of_not_separable [IsAlgClosed L] {n : ℕ} {g v : L[X]} (hW0 : dirW g v ≠ 0)
    (hW : (dirW g v).natDegree = 2 * n - 2) (hgn : g.natDegree = n) (hvn : v.natDegree < n) (c : L)
    (hns : ¬ (g + C c * v).Separable) : resultant (dirW g v) (g + C c * v) (2 * n - 2) n = 0 := by
  rw [res_eq_prod hW hgn hvn]
  have hnc : ¬ IsCoprime (g + C c * v) (derivative (g + C c * v)) := hns
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed L L] at hnc
  push Not at hnc
  obtain ⟨r, h1, h2⟩ := hnc
  rw [coe_aeval_eq_eval] at h1 h2
  have hWr : (dirW g v).eval r = 0 := by
    rw [← dirW_add g v c, dirW, eval_sub, eval_mul, eval_mul, h1, h2]; ring
  refine mul_eq_zero_of_right _ (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨r, (mem_roots hW0).2 hWr, ?_⟩))
  simpa [eval_add, eval_mul, eval_C] using h1

/-! ### Few distinct roots -/

theorem count_sub_dedup [DecidableEq L] {P : L[X]} (hP0 : P ≠ 0) (ρ : L) :
    Multiset.count ρ (P.roots - P.roots.dedup) = P.rootMultiplicity ρ - 1 := by
  rw [Multiset.count_sub, Multiset.count_dedup, count_roots]
  split_ifs with hρ
  · rfl
  · have : ¬ P.IsRoot ρ := fun h => hρ ((mem_roots hP0).2 h)
    rw [rootMultiplicity_eq_zero this]

theorem card_toFinset_add_two_le [IsAlgClosed L] [DecidableEq L] {P : L[X]}
    (h : 2 ≤ Multiset.card (P.roots - P.roots.dedup)) : P.roots.toFinset.card + 2 ≤ P.natDegree := by
  have h2 : Multiset.card (P.roots - P.roots.dedup) = Multiset.card P.roots - Multiset.card P.roots.dedup :=
    Multiset.card_sub (Multiset.dedup_le _)
  have h3 : Multiset.card P.roots.dedup ≤ Multiset.card P.roots := Multiset.card_le_card (Multiset.dedup_le _)
  rw [Multiset.card_toFinset, ← IsAlgClosed.card_roots_eq_natDegree]
  omega

theorem two_le_of_two_double [DecidableEq L] {P : L[X]} (hP0 : P ≠ 0) {ρ σ : L} (hne : ρ ≠ σ)
    (hρ : 1 < P.rootMultiplicity ρ) (hσ : 1 < P.rootMultiplicity σ) :
    2 ≤ Multiset.card (P.roots - P.roots.dedup) := by
  have h1 : ρ ∈ P.roots - P.roots.dedup := Multiset.count_pos.1 (by rw [count_sub_dedup hP0]; omega)
  have h2 : σ ∈ (P.roots - P.roots.dedup).erase ρ :=
    (Multiset.mem_erase_of_ne (Ne.symm hne)).2 (Multiset.count_pos.1 (by rw [count_sub_dedup hP0]; omega))
  have h3 := Multiset.card_erase_add_one h1
  have h4 : 0 < Multiset.card ((P.roots - P.roots.dedup).erase ρ) := Multiset.card_pos_iff_exists_mem.2 ⟨σ, h2⟩
  omega

theorem two_le_of_triple [DecidableEq L] {P : L[X]} (hP0 : P ≠ 0) {ρ : L} (hρ : 2 < P.rootMultiplicity ρ) :
    2 ≤ Multiset.card (P.roots - P.roots.dedup) := by
  have := Multiset.count_le_card ρ (P.roots - P.roots.dedup)
  rw [count_sub_dedup hP0] at this
  omega

theorem two_lt_rootMultiplicity {P : L[X]} (hP0 : P ≠ 0) (h2 : (2 : L) ≠ 0) {ρ : L} (h0 : P.eval ρ = 0)
    (h1 : (derivative P).eval ρ = 0) (h2' : (derivative (derivative P)).eval ρ = 0) :
    2 < P.rootMultiplicity ρ := by
  refine lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors hP0 ?_ ?_
  · intro m hm
    interval_cases m
    · exact h0
    · exact h1
    · exact h2'
  · have : ((Nat.factorial 2 : ℕ) : L) = 2 := by norm_num [Nat.factorial]
    rw [this]
    exact mem_nonZeroDivisors_of_ne_zero h2

end Field

/-! ### The base points -/

section Line

variable {L : Type*} [Field L]

theorem coeff_dirLine {n : ℕ} (a : Fin (n - 1) → L) (j : ℕ) :
    (dirLine n a).coeff j = (if j = n then 1 else 0) + if hj : j < n - 1 then a ⟨j, hj⟩ else 0 := by
  simp only [dirLine, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  congr 1
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h.symm)
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [if_neg]
    intro h
    exact hj (by rw [h]; exact b.isLt)

theorem dirLine_add_monic {n : ℕ} (hn : 1 ≤ n) (a : Fin (n - 1) → L) {q : L[X]} (hq : q.natDegree < n) :
    (dirLine n a + q).Monic ∧ (dirLine n a + q).natDegree = n := by
  have hs : (∑ j : Fin (n - 1), C (a j) * X ^ (j : ℕ) + q).natDegree < n := by
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ hq)
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := n - 1) fun j _ => ?_) (by omega)
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := j.2; omega)
  have hd : (∑ j : Fin (n - 1), C (a j) * X ^ (j : ℕ) + q).degree < (n : WithBot ℕ) :=
    degree_le_natDegree.trans_lt (by exact_mod_cast hs)
  have e : dirLine n a + q = X ^ n + (∑ j : Fin (n - 1), C (a j) * X ^ (j : ℕ) + q) := by
    simp [dirLine, add_assoc]
  rw [e]
  refine ⟨monic_X_pow_add hd, ?_⟩
  rw [natDegree_add_eq_left_of_degree_lt (by simpa using hd), natDegree_X_pow]

theorem line_monic {n : ℕ} (hn : 1 ≤ n) (a : Fin (n - 1) → L) {h v : L[X]} (hh : h.natDegree < n)
    (hv : v.natDegree < n) (s : L) :
    (dirLine n a + h + C s * v).Monic ∧ (dirLine n a + h + C s * v).natDegree = n := by
  rw [add_assoc]
  exact dirLine_add_monic hn a ((natDegree_add_le _ _).trans_lt (max_lt hh ((natDegree_C_mul_le _ _).trans_lt hv)))

end Line

/-! ### The generic point: the transcendence argument -/

section Generic

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K]

/-- The coefficients of `P_s = dirLine n a + h + s v` determine `s` (its `X^{n−1}` coefficient is `h_{n−1} + s · lc v`)
and then every `aᵢ`. -/
theorem a_mem_of_coeff_mem {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) (h : F[X])
    (a : Fin (n - 1) → K) (s : K) {T : Subfield K} (hF : ∀ x : F, algebraMap F K x ∈ T)
    (hT : ∀ j, (dirLine n a + h.map (algebraMap F K) + C s * v.map (algebraMap F K)).coeff j ∈ T) :
    ∀ i, a i ∈ T := by
  have hv0 : v ≠ 0 := by rintro rfl; rw [natDegree_zero] at hvn; omega
  have hl : v.coeff (n - 1) ≠ 0 := by
    rw [show n - 1 = v.natDegree by omega]; exact leadingCoeff_ne_zero.2 hv0
  have hs : s ∈ T := by
    have h1 := hT (n - 1)
    rw [coeff_add, coeff_add, coeff_dirLine, coeff_map, coeff_C_mul, coeff_map,
      if_neg (show ¬ (n - 1 = n) by omega), dif_neg (show ¬ (n - 1 < n - 1) by omega), zero_add, zero_add] at h1
    refine mem_of_mul_mem ((_root_.map_ne_zero (algebraMap F K)).2 hl) (hF _) ?_
    have h2 := T.sub_mem h1 (hF (h.coeff (n - 1)))
    rw [add_sub_cancel_left, mul_comm] at h2
    exact h2
  intro i
  have h1 := hT i
  rw [coeff_add, coeff_add, coeff_dirLine, coeff_map, coeff_C_mul, coeff_map,
    if_neg (show ¬ ((i : ℕ) = n) by have := i.isLt; omega), dif_pos i.isLt, zero_add] at h1
  have h2 := T.sub_mem (T.sub_mem h1 (T.mul_mem hs (hF (v.coeff i)))) (hF (h.coeff i))
  rw [add_sub_cancel_right, add_sub_cancel_right] at h2
  exact h2

/-- **The contradiction.** The `n − 1` independent `aᵢ` cannot lie in a field with `≤ n − 2` generators. -/
theorem false_of_coeff_mem {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) (h : F[X])
    {a : Fin (n - 1) → K} (ha : AlgebraicIndependent F a) (s : K) (S : Finset K) (hS : S.card + 2 ≤ n)
    (hT : ∀ j, (dirLine n a + h.map (algebraMap F K) + C s * v.map (algebraMap F K)).coeff j ∈
      clF F (S : Set K)) : False :=
  no_small ha S (by omega) (a_mem_of_coeff_mem hn hvn h a s (fun x => algebraMap_mem_clF _ x) hT)

/-- **Generic Morse, along `v`.** Every `P_s = g + s v` has at least `n − 1` distinct roots: its coefficients lie in the
field of its roots and determine the `n − 1` independent `aᵢ`. -/
theorem gen_distinct [IsAlgClosed K] [DecidableEq K] {n : ℕ} (hn : 2 ≤ n) {v : F[X]}
    (hvn : v.natDegree + 1 = n) (h : F[X]) (hh : h.natDegree < n) {a : Fin (n - 1) → K}
    (ha : AlgebraicIndependent F a) (s : K) :
    n ≤ (dirLine n a + h.map (algebraMap F K) + C s * v.map (algebraMap F K)).roots.toFinset.card + 1 := by
  obtain ⟨hPm, -⟩ := line_monic (by omega) a (h := h.map (algebraMap F K)) (v := v.map (algebraMap F K))
    (by rw [natDegree_map]; exact hh) (by rw [natDegree_map]; omega) s
  by_contra hlt
  push Not at hlt
  set P := dirLine n a + h.map (algebraMap F K) + C s * v.map (algebraMap F K) with hP
  have hprod : (P.roots.map fun r => X - C r).prod = P :=
    ((IsAlgClosed.splits P).eq_prod_roots_of_monic hPm).symm
  have hT : ∀ j, P.coeff j ∈ clF F ((P.roots.toFinset : Finset K) : Set K) := by
    intro j
    have := coeff_prod_X_sub_C_mem (T := clF F ((P.roots.toFinset : Finset K) : Set K)) P.roots
      (fun x hx => mem_clF_of_mem (Finset.mem_coe.2 (Multiset.mem_toFinset.2 hx))) j
    rwa [hprod] at this
  exact false_of_coeff_mem hn hvn h ha s P.roots.toFinset (by omega) hT

/-- **`E` is squarefree at the generic point.** A double root `ρ` of `W` is a triple root of `P_c`, `c = −g(ρ)/v(ρ)`
(`char ≠ 2`); two roots of `W` with one value `−c` are two double roots of `P_c`. Either leaves `≤ n − 2` distinct roots. -/
theorem gen_nodup [IsAlgClosed K] (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n)
    (h : F[X]) (hh : h.natDegree < n) {a : Fin (n - 1) → K} (ha : AlgebraicIndependent F a) {g w : K[X]}
    (hg : g = dirLine n a + h.map (algebraMap F K)) (hw : w = v.map (algebraMap F K))
    (hW0 : dirW g w ≠ 0) (hvW : ∀ ρ ∈ (dirW g w).roots, w.eval ρ ≠ 0) :
    ((dirW g w).roots.map fun ρ => g.eval ρ / w.eval ρ).Nodup := by
  classical
  have hgm : g.Monic ∧ g.natDegree = n := by
    rw [hg]; exact dirLine_add_monic (by omega) a (by rw [natDegree_map]; exact hh)
  have hwn : w.natDegree < n := by rw [hw, natDegree_map]; omega
  have hdist : ∀ c : K, n ≤ (g + C c * w).roots.toFinset.card + 1 := by
    intro c; rw [hg, hw]; exact gen_distinct hn hvn h hh ha c
  refine Multiset.Nodup.map_on ?_ ?_
  · intro x hx y hy hxy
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
  · refine Multiset.nodup_iff_count_le_one.2 fun ρ => ?_
    rw [count_roots]
    by_contra hcnt
    push Not at hcnt
    obtain ⟨hW1, hW2⟩ := (one_lt_rootMultiplicity_iff_isRoot hW0).1 hcnt
    have hρ : ρ ∈ (dirW g w).roots := (mem_roots hW0).2 hW1
    have hvρ := hvW ρ hρ
    obtain ⟨hPm, hPn⟩ := add_C_mul_monic hgm.1 hgm.2 hwn (-(g.eval ρ / w.eval ρ))
    have hPρ : (g + C (-(g.eval ρ / w.eval ρ)) * w).eval ρ = 0 := by
      simp only [eval_add, eval_mul, eval_C]; field_simp; ring
    have hP1 := deriv_eval_zero_of_W hW1 hvρ hPρ
    have hP2 : (derivative (derivative (g + C (-(g.eval ρ / w.eval ρ)) * w))).eval ρ = 0 := by
      have := hW2
      rw [IsRoot.def, ← dirW_add g w (-(g.eval ρ / w.eval ρ)), derivative_dirW, eval_sub, eval_mul, eval_mul, hPρ,
        zero_mul, sub_zero] at this
      exact (mul_eq_zero.1 this).resolve_right hvρ
    have h3 := two_lt_rootMultiplicity hPm.ne_zero h2 hPρ hP1 hP2
    have := card_toFinset_add_two_le (two_le_of_triple hPm.ne_zero h3)
    have := hdist (-(g.eval ρ / w.eval ρ))
    omega

/-- **Two shifts share no critical value, the algebraic core.** If `P` (monic of degree `n`) has a double root `ρ` and
`P + δ` (`δ ∈ F[X]`, `δ ≠ 0`, `deg δ < n`) a double root `σ`, the coefficients of `P` lie in a field with `n − 2`
generators. Write `P = (X − ρ)² Q`. If `ρ = σ` then `δ(ρ) = 0`. If `ρ ≠ σ`: `Q(σ)`, `Q'(σ)` lie in `F(ρ, σ)` and give
`q₀, q₁` (`n ≥ 4`); for `n = 3`, `d = σ − ρ` is a root of `d³ + δ'(σ) d − 2δ(σ)`; for `n = 2`, `2d = −δ₁`. -/
theorem two_double_roots (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 2 ≤ n) {P : K[X]} (hPm : P.Monic)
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
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | h4
  · -- `n = 2`: `Q = 1`, `2d = −δ₁`
    have hQ1 : Q = 1 := eq_one_of_monic_natDegree_zero hQm (by omega)
    have hlin := eq_X_add_C_of_natDegree_le_one (show δ.natDegree ≤ 1 by omega)
    have ea : aeval σ δ = algebraMap F K (δ.coeff 1) * σ + algebraMap F K (δ.coeff 0) := by
      conv_lhs => rw [hlin]
      simp
    have eb : aeval σ (derivative δ) = algebraMap F K (δ.coeff 1) := by
      conv_lhs => rw [hlin]
      simp
    rw [hQ1, eval_one, ea] at e3
    rw [hQ1, eval_one, derivative_one, eval_zero, eb] at e4
    set T := clF F ((∅ : Finset K) : Set K)
    have hdT : d ∈ T := mem_of_mul_mem h2 (ofNat_mem T 2) (by
      rw [show 2 * d = -algebraMap F K (δ.coeff 1) by linear_combination e4]
      exact T.neg_mem (algebraMap_mem_clF _ _))
    have hδ1 : algebraMap F K (δ.coeff 1) ≠ 0 := by
      intro h0
      rw [h0] at e4
      have : 2 * d = 0 := by linear_combination e4
      exact hd0 ((mul_eq_zero.1 this).resolve_left h2)
    have hσT : σ ∈ T := mem_of_mul_mem hδ1 (algebraMap_mem_clF _ _) (by
      rw [show algebraMap F K (δ.coeff 1) * σ = -(d ^ 2) - algebraMap F K (δ.coeff 0) by
        linear_combination e3]
      exact T.sub_mem (T.neg_mem (T.pow_mem hdT 2)) (algebraMap_mem_clF _ _))
    have hρT : ρ ∈ T := by rw [hρd]; exact T.sub_mem hσT hdT
    refine ⟨∅, by simp, fun k => ?_⟩
    rw [hQ]
    refine coeff_sq_mul_mem hρT (fun j => ?_) k
    rw [hQ1, coeff_one]
    split_ifs
    · exact T.one_mem
    · exact T.zero_mem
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

/-- **Two shifts share no critical value, generically.** -/
theorem gen_cross (h2 : (2 : K) ≠ 0) {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n)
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
  obtain ⟨S, hS, hT⟩ := two_double_roots h2 hn hPm hPn (sub_ne_zero.2 (Ne.symm hne))
    ((natDegree_sub_le _ _).trans_lt (max_lt hdj hdi)) h1 h1' h3 h3'
  exact false_of_coeff_mem hn hvn hi ha s S hS hT

/-- **`g` and `v` are coprime, generically**: a common root `ρ` is algebraic over `F` and `g(ρ) = 0` puts `a₀` in the field
of the other `aᵢ`. -/
theorem gen_coprime [IsAlgClosed K] {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hv0 : v ≠ 0) (h : F[X])
    {a : Fin (n - 1) → K} (ha : AlgebraicIndependent F a) :
    IsCoprime (dirLine n a + h.map (algebraMap F K)) (v.map (algebraMap F K)) := by
  classical
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
  intro ρ
  by_contra hc
  push Not at hc
  obtain ⟨hg, hvρ⟩ := hc
  rw [coe_aeval_eq_eval, eval_add, eval_map_algebraMap] at hg
  rw [coe_aeval_eq_eval, eval_map_algebraMap] at hvρ
  set i0 : Fin (n - 1) := ⟨0, by omega⟩ with hi0
  set S : Finset K := (Finset.univ.erase i0).image a with hS
  have hScard : S.card < n - 1 := by
    rw [hS]
    have h1 := Finset.card_image_le (s := Finset.univ.erase i0) (f := a)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hρ : ρ ∈ clF F (S : Set K) := mem_clF_of_root v hv0 hvρ
  have hmem : ∀ j ∈ Finset.univ.erase i0, a j ∈ clF F (S : Set K) := fun j hj =>
    mem_clF_of_mem (Finset.mem_coe.2 (Finset.mem_image_of_mem a hj))
  have hev : (dirLine n a).eval ρ = ρ ^ n + a i0 + ∑ j ∈ Finset.univ.erase i0, a j * ρ ^ (j : ℕ) := by
    simp only [dirLine, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have : ρ ^ ((i0 : Fin (n - 1)) : ℕ) = 1 := by rw [hi0]; exact pow_zero ρ
    rw [this, mul_one, add_assoc]
  refine no_small ha S hScard fun i => ?_
  by_cases hi : i = i0
  · rw [hi, show a i0 = -(ρ ^ n + ∑ j ∈ Finset.univ.erase i0, a j * ρ ^ (j : ℕ) + aeval ρ h) by
      rw [hev] at hg; linear_combination hg]
    exact (clF F _).neg_mem ((clF F _).add_mem ((clF F _).add_mem ((clF F _).pow_mem hρ n)
      ((clF F _).sum_mem fun j hj => (clF F _).mul_mem (hmem j hj) ((clF F _).pow_mem hρ _)))
      (aeval_mem_clF h hρ))
  · exact hmem i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ _⟩)

end Generic

/-! ### Resultants under ring maps -/

section ResMap

theorem res_ne_zero_of_coprime {L : Type*} [Field L] {f g : L[X]} {m k : ℕ} (hm : f.natDegree = m)
    (hk : g.natDegree = k) (hc : IsCoprime f g) : resultant f g m k ≠ 0 := by
  subst hm hk
  exact resultant_ne_zero f g hc

theorem res_ne_zero_of_map {R L : Type*} [CommRing R] [Field L] (ι : R →+* L) (hι : Function.Injective ι)
    {f g : R[X]} (hc : IsCoprime (f.map ι) (g.map ι)) : resultant f g ≠ 0 := by
  intro h0
  have := congrArg ι h0
  rw [← resultant_map_map, map_zero] at this
  exact res_ne_zero_of_coprime (natDegree_map_eq_of_injective hι f) (natDegree_map_eq_of_injective hι g) hc this

theorem coprime_of_map_res {R L : Type*} [CommRing R] [Field L] (φ : R →+* L) {f g : R[X]}
    (hf : φ f.leadingCoeff ≠ 0) (hres : φ (resultant f g) ≠ 0) : IsCoprime (f.map φ) (g.map φ) := by
  have hnf := natDegree_map_of_leadingCoeff_ne_zero φ hf
  have hf0 : f.map φ ≠ 0 := by
    intro h0
    have := leadingCoeff_map_of_leadingCoeff_ne_zero φ hf
    rw [h0, leadingCoeff_zero] at this
    exact hf this.symm
  apply isCoprime_of_resultant_ne_zero hf0 (k := g.natDegree) natDegree_map_le
  rw [hnf, resultant_map_map]
  exact hres

end ResMap

/-! ### The coefficients `a` as variables -/

section Poly

variable {F : Type*} [Field F]

/-- `Xⁿ + Σ_{j<n−1} aⱼ Xʲ` with the `aⱼ` as variables. -/
def lineGen (n : ℕ) : (MvPolynomial (Fin (n - 1)) F)[X] :=
  X ^ n + ∑ j : Fin (n - 1), C (MvPolynomial.X j) * X ^ (j : ℕ)

/-- `g = dirLine n a + h`, with the `aⱼ` as variables. -/
def GG (n : ℕ) (h : F[X]) : (MvPolynomial (Fin (n - 1)) F)[X] := lineGen n + h.map MvPolynomial.C

/-- `v` over `F[a]`. -/
def vGen (n : ℕ) (v : F[X]) : (MvPolynomial (Fin (n - 1)) F)[X] := v.map MvPolynomial.C

/-- `E(s) = Res_X(W, g + s v)`, a polynomial in `s` with coefficients in `F[a]`. -/
def Egen (n : ℕ) (v h : F[X]) : (MvPolynomial (Fin (n - 1)) F)[X] :=
  resultant ((dirW (GG n h) (vGen n v)).map Polynomial.C)
    ((GG n h).map Polynomial.C + Polynomial.C (Polynomial.X : (MvPolynomial (Fin (n - 1)) F)[X]) *
      (vGen n v).map Polynomial.C) (2 * n - 2) n

theorem GG_map {L : Type*} [Field L] (n : ℕ) (h : F[X]) (χ : MvPolynomial (Fin (n - 1)) F →+* L) :
    (GG n h).map χ = dirLine n (fun j => χ (MvPolynomial.X j)) + h.map (χ.comp MvPolynomial.C) := by
  simp [GG, lineGen, dirLine, Polynomial.map_sum, Polynomial.map_map]

theorem vGen_map {L : Type*} [CommRing L] (n : ℕ) (v : F[X]) (χ : MvPolynomial (Fin (n - 1)) F →+* L) :
    (vGen n v).map χ = v.map (χ.comp MvPolynomial.C) := Polynomial.map_map _ _ _

theorem eval_comp_C {n : ℕ} (a : Fin (n - 1) → F) :
    (MvPolynomial.eval a).comp (MvPolynomial.C : F →+* MvPolynomial (Fin (n - 1)) F) = RingHom.id F := by
  ext x; simp

theorem GG_map_eval (n : ℕ) (h : F[X]) (a : Fin (n - 1) → F) : (GG n h).map (MvPolynomial.eval a) = dirLine n a + h := by
  rw [GG_map, eval_comp_C, Polynomial.map_id]
  have : (fun j => MvPolynomial.eval a (MvPolynomial.X j)) = a := funext fun j => by simp
  rw [this]

theorem vGen_map_eval (n : ℕ) (v : F[X]) (a : Fin (n - 1) → F) : (vGen n v).map (MvPolynomial.eval a) = v := by
  rw [vGen_map, eval_comp_C, Polynomial.map_id]

/-- **Specialisation of `E` at any ring map.** -/
theorem Egen_eval {L : Type*} [CommRing L] (n : ℕ) (v h : F[X]) (χ : MvPolynomial (Fin (n - 1)) F →+* L)
    (s : L) : ((Egen n v h).map χ).eval s = resultant (dirW ((GG n h).map χ) ((vGen n v).map χ))
      ((GG n h).map χ + C s * (vGen n v).map χ) (2 * n - 2) n := by
  have hθC : (eval₂RingHom χ s).comp Polynomial.C = χ := RingHom.ext fun x => by simp
  have hθX : eval₂RingHom χ s Polynomial.X = s := by simp
  rw [eval_map, ← coe_eval₂RingHom, Egen, ← resultant_map_map, Polynomial.map_map, hθC, dirW_map,
    Polynomial.map_add, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map, hθC, Polynomial.map_C, hθX]

/-! #### Degrees -/

theorem totalDegree_GG_coeff (n : ℕ) (h : F[X]) (k : ℕ) : ((GG n h).coeff k).totalDegree ≤ 1 := by
  rw [GG, lineGen, coeff_add, coeff_add, finsetSum_coeff, coeff_X_pow, coeff_map]
  refine (MvPolynomial.totalDegree_add _ _).trans
    (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · split_ifs <;> simp
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · rw [MvPolynomial.totalDegree_X]
    · simp
  · simp

theorem totalDegree_vGen_coeff (n : ℕ) (v : F[X]) (k : ℕ) : ((vGen n v).coeff k).totalDegree = 0 := by
  rw [vGen, coeff_map]; exact MvPolynomial.totalDegree_C _

theorem totalDegree_coeff_mul_le {τ : Type*} {A B : (MvPolynomial τ F)[X]} {d e : ℕ}
    (hA : ∀ j, (A.coeff j).totalDegree ≤ d) (hB : ∀ j, (B.coeff j).totalDegree ≤ e) (k : ℕ) :
    ((A * B).coeff k).totalDegree ≤ d + e := by
  rw [coeff_mul]
  exact MvPolynomial.totalDegree_finsetSum_le fun x _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hA _) (hB _))

theorem totalDegree_dirW_coeff (n : ℕ) (v h : F[X]) (k : ℕ) :
    ((dirW (GG n h) (vGen n v)).coeff k).totalDegree ≤ 1 := by
  rw [dirW, coeff_sub]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · simpa using totalDegree_coeff_mul_le (totalDegree_coeff_derivative_le _ _ (totalDegree_GG_coeff n h))
      (fun j => (totalDegree_vGen_coeff n v j).le) k
  · simpa using totalDegree_coeff_mul_le (totalDegree_GG_coeff n h)
      (totalDegree_coeff_derivative_le _ _ fun j => (totalDegree_vGen_coeff n v j).le) k

/-- `E` is a Sylvester determinant of size `3n − 2` whose entries have joint degree `≤ 1` in `(a, s)`. -/
theorem jdeg_Egen_le (n : ℕ) (v h : F[X]) :
    (jsymm (Fin (n - 1)) (Egen n v h)).totalDegree ≤ 2 * n - 2 + n := by
  rw [Egen, resultant, RingHom.map_det]
  refine (totalDegree_det_le _ 1 fun i j => ?_).trans (by rw [mul_one])
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  refine sylvester_entry_le (fun x => (jsymm (Fin (n - 1)) x).totalDegree) _ _ _ _ 1 (fun j => ?_) (fun j => ?_)
    (by simp) i j
  · rw [coeff_map]; exact (jdeg_C_le _).trans (totalDegree_dirW_coeff n v h j)
  · rw [coeff_add, coeff_map, coeff_C_mul, coeff_map, map_add, map_mul]
    refine (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((jdeg_C_le _).trans (totalDegree_GG_coeff n h j)) ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := (jdeg_C_le ((vGen n v).coeff j)).trans (totalDegree_vGen_coeff n v j).le
    have h2 := jdeg_X (F := F) (σ := Fin (n - 1))
    omega

theorem Egen_coeff_le (n : ℕ) (v h : F[X]) (j : ℕ) : ((Egen n v h).coeff j).totalDegree ≤ 3 * n :=
  (coeff_le_jdeg _ j).trans ((jdeg_Egen_le n v h).trans (by omega))

theorem totalDegree_resGV_le (n : ℕ) (v h : F[X]) :
    (resultant (GG n h) (vGen n v) n (n - 1)).totalDegree ≤ n + (n - 1) := by
  have := totalDegree_det_le (sylvester (GG n h) (vGen n v) n (n - 1)) 1 fun i j =>
    sylvester_entry_le MvPolynomial.totalDegree _ _ _ _ 1 (totalDegree_GG_coeff n h)
      (fun j => by rw [totalDegree_vGen_coeff]; exact zero_le_one) (by simp) i j
  rw [mul_one] at this
  exact this

end Poly

/-! ### The generic point `K = Frac(F[a])^alg` -/

section GenericK

variable {F : Type*} [Field F]

/-- The algebraic closure of `F(a₀, …, a_{n−2})`. -/
abbrev KK (F : Type*) [Field F] (n : ℕ) : Type _ :=
  AlgebraicClosure (FractionRing (MvPolynomial (Fin (n - 1)) F))

/-- The generic point. -/
def aK (F : Type*) [Field F] (n : ℕ) : Fin (n - 1) → KK F n :=
  fun j => algebraMap (MvPolynomial (Fin (n - 1)) F) (KK F n) (MvPolynomial.X j)

/-- `g` at the generic point. -/
def gK (n : ℕ) (h : F[X]) : (KK F n)[X] := (GG n h).map (algebraMap _ (KK F n))

/-- `v` at the generic point. -/
def vK (n : ℕ) (v : F[X]) : (KK F n)[X] := (vGen n v).map (algebraMap _ (KK F n))

theorem ιK_injective (n : ℕ) :
    Function.Injective (algebraMap (MvPolynomial (Fin (n - 1)) F) (KK F n)) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin (n - 1)) F) (FractionRing (MvPolynomial (Fin (n - 1)) F))
    (KK F n)]
  exact (algebraMap (FractionRing (MvPolynomial (Fin (n - 1)) F)) (KK F n)).injective.comp
    (IsFractionRing.injective _ _)

theorem aK_indep (n : ℕ) : AlgebraicIndependent F (aK F n) :=
  (MvPolynomial.algebraicIndependent_X (Fin (n - 1)) F).map'
    (f := IsScalarTower.toAlgHom F (MvPolynomial (Fin (n - 1)) F) (KK F n)) (ιK_injective n)

theorem ιK_comp_C (n : ℕ) :
    (algebraMap (MvPolynomial (Fin (n - 1)) F) (KK F n)).comp MvPolynomial.C = algebraMap F (KK F n) :=
  (IsScalarTower.algebraMap_eq F (MvPolynomial (Fin (n - 1)) F) (KK F n)).symm

theorem gK_eq (n : ℕ) (h : F[X]) : gK n h = dirLine n (aK F n) + h.map (algebraMap F (KK F n)) := by
  rw [gK, GG_map, ιK_comp_C]; rfl

theorem vK_eq (n : ℕ) (v : F[X]) : vK n v = v.map (algebraMap F (KK F n)) := by
  rw [vK, vGen_map, ιK_comp_C]

theorem two_ne_zero_K (hF : ringChar F ≠ 2) (n : ℕ) : (2 : KK F n) ≠ 0 := by
  have : algebraMap F (KK F n) 2 ≠ 0 := (_root_.map_ne_zero _).mpr (Ring.two_ne_zero hF)
  rwa [map_ofNat] at this

/-- **`E` at the generic point**: `g, v` coprime, `W ≠ 0` of degree `2n − 2`, `v ≠ 0` on the roots of `W`, and
`E = κ ∏_{W(ρ)=0} (s + g(ρ)/v(ρ))`. -/
theorem genK_form {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) (hv : v.Separable) {h : F[X]}
    (hh : h.natDegree < n) :
    IsCoprime (gK n h) (vK n v) ∧ dirW (gK n h) (vK n v) ≠ 0 ∧
      (dirW (gK n h) (vK n v)).natDegree = 2 * n - 2 ∧
      (∀ ρ ∈ (dirW (gK n h) (vK n v)).roots, (vK n v).eval ρ ≠ 0) ∧
      ∃ κ : KK F n, κ ≠ 0 ∧ (Egen n v h).map (algebraMap _ (KK F n)) =
        C κ * ((((dirW (gK n h) (vK n v)).roots.map fun ρ => -((gK n h).eval ρ / (vK n v).eval ρ))).map
          fun r => X - C r).prod := by
  have hg := gK_eq n h
  have hvK := vK_eq n v
  have hgm : (gK n h).Monic ∧ (gK n h).natDegree = n := by
    rw [hg]; exact dirLine_add_monic (by omega) _ (by rw [natDegree_map]; exact hh)
  have hvKn : (vK n v).natDegree = n - 2 + 1 := by rw [hvK, natDegree_map]; omega
  have hv0 : v ≠ 0 := by rintro rfl; rw [natDegree_zero] at hvn; omega
  have hcop : IsCoprime (gK n h) (vK n v) := by rw [hg, hvK]; exact gen_coprime hn hv0 h (aK_indep n)
  obtain ⟨hWn, -⟩ := dirW_natDegree (k := n - 2) hgm.1 (by omega) hvKn
  have hW : (dirW (gK n h) (vK n v)).natDegree = 2 * n - 2 := by rw [hWn]; omega
  have hW0 : dirW (gK n h) (vK n v) ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hW; omega
  have hvsep : (vK n v).Separable := by rw [hvK]; exact hv.map
  have hvW : ∀ ρ ∈ (dirW (gK n h) (vK n v)).roots, (vK n v).eval ρ ≠ 0 := fun ρ hρ =>
    eval_v_ne_zero hvsep hcop ((mem_roots hW0).1 hρ)
  obtain ⟨κ, hκ, hE⟩ := E_eq hW0 hW hgm.2 (by omega) hvW (fun s => Egen_eval n v h _ s)
  exact ⟨hcop, hW0, hW, hvW, κ, hκ, hE⟩

theorem Egen_ne_zero {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) (hv : v.Separable) {h : F[X]}
    (hh : h.natDegree < n) : Egen n v h ≠ 0 := by
  obtain ⟨-, -, -, -, κ, hκ, hE⟩ := genK_form hn hvn hv hh
  intro h0
  rw [h0, Polynomial.map_zero] at hE
  exact C_mul_prod_ne_zero hκ _ hE.symm

theorem Egen_natDegree_le {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) (hv : v.Separable)
    {h : F[X]} (hh : h.natDegree < n) : (Egen n v h).natDegree ≤ 2 * n - 2 := by
  obtain ⟨-, -, hW, -, κ, hκ, hE⟩ := genK_form hn hvn hv hh
  rw [← natDegree_map_eq_of_injective (ιK_injective n), hE, natDegree_C_mul hκ,
    natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]
  exact (card_roots' _).trans hW.le

/-- **`E` is squarefree, generically.** -/
theorem Egen_res_deriv_ne_zero (hF : ringChar F ≠ 2) {n : ℕ} (hn : 2 ≤ n) {v : F[X]}
    (hvn : v.natDegree + 1 = n) (hv : v.Separable) {h : F[X]} (hh : h.natDegree < n) :
    resultant (Egen n v h) (derivative (Egen n v h)) ≠ 0 := by
  refine res_ne_zero_of_map _ (ιK_injective n) ?_
  rw [← derivative_map]
  obtain ⟨-, hW0, -, hvW, κ, hκ, hE⟩ := genK_form hn hvn hv hh
  have hnd := gen_nodup (two_ne_zero_K hF n) hn hvn h hh (aK_indep n) (gK_eq n h) (vK_eq n v) hW0 hvW
  have hsep : ((Egen n v h).map (algebraMap _ (KK F n))).Separable := by
    rw [hE]
    apply (nodup_roots_iff_of_splits (C_mul_prod_ne_zero hκ _) (IsAlgClosed.splits _)).1
    rw [roots_C_mul_prod hκ]
    have e : ((dirW (gK n h) (vK n v)).roots.map fun ρ => -((gK n h).eval ρ / (vK n v).eval ρ)) =
        ((dirW (gK n h) (vK n v)).roots.map fun ρ => (gK n h).eval ρ / (vK n v).eval ρ).map Neg.neg := by
      rw [Multiset.map_map]; rfl
    rw [e]
    exact hnd.map neg_injective
  exact (separable_def _).mp hsep

/-- At the generic point, a root `s` of `E` is a double root `ρ` of `g + s v`. -/
theorem genK_root {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) (hv : v.Separable) {h : F[X]}
    (hh : h.natDegree < n) {s : KK F n} (hs : ((Egen n v h).map (algebraMap _ (KK F n))).eval s = 0) :
    ∃ ρ, (gK n h + C s * vK n v).eval ρ = 0 ∧ (derivative (gK n h + C s * vK n v)).eval ρ = 0 := by
  obtain ⟨-, hW0, -, hvW, κ, hκ, hE⟩ := genK_form hn hvn hv hh
  rw [hE] at hs
  have hs1 := (mem_roots (C_mul_prod_ne_zero hκ _)).2 hs
  rw [roots_C_mul_prod hκ] at hs1
  obtain ⟨ρ, hρ, hρs⟩ := Multiset.mem_map.1 hs1
  have hvρ := hvW ρ hρ
  have hPρ : (gK n h + C s * vK n v).eval ρ = 0 := by
    rw [← hρs]; simp only [eval_add, eval_mul, eval_C]; field_simp; ring
  exact ⟨ρ, hPρ, deriv_eval_zero_of_W ((mem_roots hW0).1 hρ) hvρ hPρ⟩

/-- **Two shifts share no root of `E`, generically.** -/
theorem Egen_res_ne_zero (hF : ringChar F ≠ 2) {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n)
    (hv : v.Separable) {hi hj : F[X]} (hne : hi ≠ hj) (hdi : hi.natDegree < n) (hdj : hj.natDegree < n) :
    resultant (Egen n v hi) (Egen n v hj) ≠ 0 := by
  refine res_ne_zero_of_map _ (ιK_injective n) ?_
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (KK F n) (KK F n)]
  intro s
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  rw [coe_aeval_eq_eval] at h1 h2
  obtain ⟨ρ, hρ1, hρ2⟩ := genK_root hn hvn hv hdi h1
  obtain ⟨σ, hσ1, hσ2⟩ := genK_root hn hvn hv hdj h2
  rw [gK_eq, vK_eq] at hρ1 hρ2 hσ1 hσ2
  exact gen_cross (two_ne_zero_K hF n) hn hvn hne hdi hdj (aK_indep n) hρ1 hρ2 hσ1 hσ2

/-- **`g` and `v` have a nonzero resultant, generically.** -/
theorem resGV_ne_zero {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) (hv : v.Separable)
    {h : F[X]} (hh : h.natDegree < n) : resultant (GG n h) (vGen n v) n (n - 1) ≠ 0 := by
  obtain ⟨hcop, -⟩ := genK_form hn hvn hv hh
  have hgn : (gK n h).natDegree = n := by
    rw [gK_eq]; exact (dirLine_add_monic (by omega) _ (by rw [natDegree_map]; exact hh)).2
  have hvKn : (vK n v).natDegree = n - 1 := by rw [vK_eq, natDegree_map]; omega
  intro h0
  have := congrArg (algebraMap _ (KK F n)) h0
  rw [← resultant_map_map, map_zero] at this
  exact res_ne_zero_of_coprime hgn hvKn hcop this

end GenericK

/-! ### The bad-line polynomial -/

section Phi

variable {F : Type*} [Field F]

/-- The factors of one shift: `lc(E)`, `Res(E, E')` and `Res_X(g, v)`. -/
def PhiA (n : ℕ) (v h : F[X]) : MvPolynomial (Fin (n - 1)) F :=
  (Egen n v h).leadingCoeff * resultant (Egen n v h) (derivative (Egen n v h)) *
    resultant (GG n h) (vGen n v) n (n - 1)

/-- **The bad lines along `v`**: `Φ = ∏ᵢ lc(Eᵢ) Res(Eᵢ, Eᵢ') Res_X(gᵢ, v) ∏_{j ≠ i} Res(Eᵢ, Eⱼ)`. -/
def dirPhi (n : ℕ) (v : F[X]) {m : ℕ} (h : Fin m → F[X]) : MvPolynomial (Fin (n - 1)) F :=
  ∏ i, (PhiA n v (h i) * ∏ j, if i = j then 1 else resultant (Egen n v (h i)) (Egen n v (h j)))

theorem dirPhi_ne_zero (hF : ringChar F ≠ 2) {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n)
    (hv : v.Separable) {m : ℕ} {h : Fin m → F[X]} (hinj : Function.Injective h) (hd : ∀ i, (h i).natDegree < n) :
    dirPhi n v h ≠ 0 := by
  unfold dirPhi
  rw [Finset.prod_ne_zero_iff]
  intro i _
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.2 (Egen_ne_zero hn hvn hv (hd i)))
    (Egen_res_deriv_ne_zero hF hn hvn hv (hd i))) (resGV_ne_zero hn hvn hv (hd i))) ?_
  rw [Finset.prod_ne_zero_iff]
  intro j _
  split_ifs with hij
  · exact one_ne_zero
  · exact Egen_res_ne_zero hF hn hvn hv (hinj.ne hij) (hd i) (hd j)

theorem PhiA_totalDegree_le {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) (hv : v.Separable)
    {h : F[X]} (hh : h.natDegree < n) : (PhiA n v h).totalDegree ≤ 12 * n ^ 2 + 5 * n := by
  have c := Egen_coeff_le n v h
  have c' := totalDegree_coeff_derivative_le _ _ c
  have d := Egen_natDegree_le hn hvn hv hh
  have d' : (derivative (Egen n v h)).natDegree ≤ 2 * n :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (d.trans (Nat.sub_le _ _)))
  have r := totalDegree_resultant_le _ _ _ c c'
  have r' : (resultant (Egen n v h) (derivative (Egen n v h))).totalDegree ≤ (2 * n + 2 * n) * (3 * n) :=
    r.trans (Nat.mul_le_mul_right _ (Nat.add_le_add (d.trans (Nat.sub_le _ _)) d'))
  have l := c (Egen n v h).natDegree
  have g := totalDegree_resGV_le n v h
  unfold PhiA
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _).trans ?_
  have l' : (Egen n v h).leadingCoeff.totalDegree ≤ 3 * n := l
  have r'' : (resultant (Egen n v h) (derivative (Egen n v h))).totalDegree ≤ 12 * n ^ 2 :=
    r'.trans (le_of_eq (by ring))
  have g' : (resultant (GG n h) (vGen n v) n (n - 1)).totalDegree ≤ 2 * n := g.trans (by omega)
  linarith

theorem resE_totalDegree_le {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) (hv : v.Separable)
    {hi hj : F[X]} (hdi : hi.natDegree < n) (hdj : hj.natDegree < n) :
    (resultant (Egen n v hi) (Egen n v hj)).totalDegree ≤ 12 * n ^ 2 := by
  have r := totalDegree_resultant_le _ _ _ (Egen_coeff_le n v hi) (Egen_coeff_le n v hj)
  have di := (Egen_natDegree_le hn hvn hv hdi).trans (Nat.sub_le _ _)
  have dj := (Egen_natDegree_le hn hvn hv hdj).trans (Nat.sub_le _ _)
  refine r.trans ((Nat.mul_le_mul_right _ (Nat.add_le_add di dj)).trans ?_)
  nlinarith

theorem dirPhi_totalDegree_le {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) (hv : v.Separable)
    {m : ℕ} {h : Fin m → F[X]} (hd : ∀ i, (h i).natDegree < n) :
    (dirPhi n v h).totalDegree ≤ 16 * (m + 1) ^ 2 * n ^ 2 := by
  unfold dirPhi
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hB : ∀ i j, (if i = j then (1 : MvPolynomial (Fin (n - 1)) F) else
      resultant (Egen n v (h i)) (Egen n v (h j))).totalDegree ≤ 12 * n ^ 2 := by
    intro i j
    split_ifs
    · simp
    · exact resE_totalDegree_le hn hvn hv (hd i) (hd j)
  have hi : ∀ i, (PhiA n v (h i) * ∏ j, if i = j then (1 : MvPolynomial (Fin (n - 1)) F) else
      resultant (Egen n v (h i)) (Egen n v (h j))).totalDegree ≤ 12 * n ^ 2 + 5 * n + m * (12 * n ^ 2) := by
    intro i
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (PhiA_totalDegree_le hn hvn hv (hd i)) ?_)
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ j, (if i = j then (1 : MvPolynomial (Fin (n - 1)) F) else
          resultant (Egen n v (h i)) (Egen n v (h j))).totalDegree ≤ ∑ _j : Fin m, 12 * n ^ 2 :=
          Finset.sum_le_sum fun j _ => hB i j
      _ = m * (12 * n ^ 2) := by simp
  calc ∑ i, (PhiA n v (h i) * ∏ j, if i = j then (1 : MvPolynomial (Fin (n - 1)) F) else
        resultant (Egen n v (h i)) (Egen n v (h j))).totalDegree
      ≤ ∑ _i : Fin m, (12 * n ^ 2 + 5 * n + m * (12 * n ^ 2)) := Finset.sum_le_sum fun i _ => hi i
    _ = m * (12 * n ^ 2 + 5 * n + m * (12 * n ^ 2)) := by simp
    _ = 12 * (m * n ^ 2) + m * (5 * n) + 12 * (m ^ 2 * n ^ 2) := by ring
    _ ≤ 12 * (m * n ^ 2) + m * (20 * n ^ 2) + 12 * (m ^ 2 * n ^ 2) :=
      Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by nlinarith)) _) _
    _ ≤ 16 * (m + 1) ^ 2 * n ^ 2 := by
      have e : 16 * (m + 1) ^ 2 * n ^ 2 = (12 * (m * n ^ 2) + m * (20 * n ^ 2) + 12 * (m ^ 2 * n ^ 2)) +
          (4 * (m ^ 2 * n ^ 2) + 16 * n ^ 2) := by ring
      rw [e]
      exact Nat.le_add_right _ _

end Phi

/-! ### At a point off `Φ = 0` -/

section Spec

variable {F : Type*} [Field F]

open Classical in
/-- **One shift at a good point.** Where `PhiA` does not vanish: `g = dirLine n a + h` is coprime to `v`, `E(a)` keeps its
degree, every `g + cv` has at least `n − 1` distinct roots over `F̄`, and an inseparable `g + cv` is a root of `E(a)`. -/
theorem spec_one {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hvn : v.natDegree + 1 = n) (hv : v.Separable) {h : F[X]}
    (hh : h.natDegree < n) (a : Fin (n - 1) → F) (ha : MvPolynomial.eval a (PhiA n v h) ≠ 0) :
    IsCoprime (dirLine n a + h) v ∧
      MvPolynomial.eval a (Egen n v h).leadingCoeff ≠ 0 ∧
      (∀ c : AlgebraicClosure F, n ≤ ((dirLine n a + h).map (algebraMap F (AlgebraicClosure F)) +
        C c * v.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card + 1) ∧
      (∀ c : AlgebraicClosure F, ¬ ((dirLine n a + h).map (algebraMap F (AlgebraicClosure F)) +
        C c * v.map (algebraMap F (AlgebraicClosure F))).Separable →
        (((Egen n v h).map (MvPolynomial.eval a)).map (algebraMap F (AlgebraicClosure F))).eval c = 0) := by
  have hPA := ha
  simp only [PhiA, map_mul] at hPA
  have hlc := left_ne_zero_of_mul (left_ne_zero_of_mul hPA)
  have hr1 := right_ne_zero_of_mul (left_ne_zero_of_mul hPA)
  have hr2 := right_ne_zero_of_mul hPA
  have hfm := dirLine_add_monic (by omega) a hh
  have hcop : IsCoprime (dirLine n a + h) v := by
    apply isCoprime_of_resultant_ne_zero hfm.1.ne_zero (k := n - 1) (by omega)
    rw [hfm.2, ← GG_map_eval n h a, ← vGen_map_eval n v a, resultant_map_map]
    exact hr2
  have hsepE : ((Egen n v h).map (MvPolynomial.eval a)).Separable := by
    have := coprime_of_map_res (MvPolynomial.eval a) hlc hr1
    rw [← derivative_map] at this
    exact (separable_def _).mpr this
  set ι := algebraMap F (AlgebraicClosure F) with hι
  have hgL : ((dirLine n a + h).map ι).Monic ∧ ((dirLine n a + h).map ι).natDegree = n :=
    ⟨hfm.1.map ι, by rw [hfm.1.natDegree_map, hfm.2]⟩
  have hvLn : (v.map ι).natDegree = n - 2 + 1 := by rw [natDegree_map]; omega
  have hcopL : IsCoprime ((dirLine n a + h).map ι) (v.map ι) := hcop.map (mapRingHom ι)
  obtain ⟨hWn, -⟩ := dirW_natDegree (k := n - 2) hgL.1 (by omega) hvLn
  have hW : (dirW ((dirLine n a + h).map ι) (v.map ι)).natDegree = 2 * n - 2 := by rw [hWn]; omega
  have hW0 : dirW ((dirLine n a + h).map ι) (v.map ι) ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hW; omega
  have hvW : ∀ ρ ∈ (dirW ((dirLine n a + h).map ι) (v.map ι)).roots, (v.map ι).eval ρ ≠ 0 := fun ρ hρ =>
    eval_v_ne_zero hv.map hcopL ((mem_roots hW0).1 hρ)
  have hEL : ∀ s, (((Egen n v h).map (MvPolynomial.eval a)).map ι).eval s =
      resultant (dirW ((dirLine n a + h).map ι) (v.map ι)) ((dirLine n a + h).map ι + C s * v.map ι)
        (2 * n - 2) n := by
    intro s
    rw [Polynomial.map_map, Egen_eval, ← Polynomial.map_map, ← Polynomial.map_map, GG_map_eval, vGen_map_eval]
  obtain ⟨κ, hκ, hEq⟩ := E_eq hW0 hW hgL.2 (by omega) hvW hEL
  have hnd : ((dirW ((dirLine n a + h).map ι) (v.map ι)).roots.map
      fun ρ => ((dirLine n a + h).map ι).eval ρ / (v.map ι).eval ρ).Nodup := by
    have hM := nodup_roots (hsepE.map (f := ι))
    rw [hEq, roots_C_mul_prod hκ] at hM
    have e : ((dirW ((dirLine n a + h).map ι) (v.map ι)).roots.map
        fun ρ => -(((dirLine n a + h).map ι).eval ρ / (v.map ι).eval ρ)) =
        ((dirW ((dirLine n a + h).map ι) (v.map ι)).roots.map
          fun ρ => ((dirLine n a + h).map ι).eval ρ / (v.map ι).eval ρ).map Neg.neg := by
      rw [Multiset.map_map]; rfl
    rw [e] at hM
    exact hM.of_map _
  refine ⟨hcop, hlc, fun c => morse_dir hgL.1 hgL.2 (by omega) hW0 hvW hnd c, fun c hns => ?_⟩
  rw [hEL]
  exact res_zero_of_not_separable hW0 hW hgL.2 (by omega) c hns

end Spec

/-! ### The direction `v` -/

theorem exists_dir {F : Type*} [Field F] {n : ℕ} (hn : 2 ≤ n) :
    ∃ v : F[X], v.natDegree + 1 = n ∧ v.Separable := by
  by_cases h0 : ((n - 1 : ℕ) : F) = 0
  · -- `p ∣ n − 1`: `v = X^{n−1} − X`, `v' = −1`
    have h2 : 2 ≤ n - 1 := by
      by_contra hlt
      have : n - 1 = 1 := by omega
      rw [this, Nat.cast_one] at h0
      exact one_ne_zero h0
    refine ⟨X ^ (n - 1) - X, ?_, ?_⟩
    · rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; omega), natDegree_X_pow]
      omega
    · rw [separable_def]
      have : derivative (X ^ (n - 1) - X : F[X]) = -1 := by
        rw [derivative_sub, derivative_X_pow, derivative_X, h0, C_0, zero_mul, zero_sub]
      rw [this]
      exact isCoprime_one_right.neg_right
  · -- `p ∤ n − 1`: `v = X^{n−1} − 1`
    refine ⟨X ^ (n - 1) - 1, ?_, X_pow_sub_one_separable_iff.2 h0⟩
    rw [← C_1, natDegree_X_pow_sub_C]
    omega

end DirMorse

open Classical in
/-- **The Morse conditions along a direction, off one hypersurface** (Carmon–Rudnick §3–4 for the lines `f_a + t v`). For a
field `F` of characteristic `≠ 2`, `n ≥ 2` and distinct `h₁, …, h_m` of degree `< n` there are a separable `v` of degree
`n − 1` and a nonzero `Φ` in the `n − 1` coefficients, of total degree `≤ 16 (m+1)² n²`, such that off `Φ = 0`, with
`gᵢ = dirLine n a + hᵢ`: `gᵢ` is coprime to `v`; every `gᵢ + c v` (`c ∈ F̄`) has at least `n − 1` distinct roots; and at
each `c` at most one of the `gᵢ + c v` is inseparable. -/
theorem dir_good_lines {F : Type*} [Field F] (hF : ringChar F ≠ 2) {n m : ℕ} (hn : 2 ≤ n)
    (h : Fin m → F[X]) (hinj : Function.Injective h) (hd : ∀ i, (h i).natDegree < n) :
    ∃ v : F[X], v.natDegree + 1 = n ∧ v.Separable ∧
      ∃ Φ : MvPolynomial (Fin (n - 1)) F, Φ ≠ 0 ∧ Φ.totalDegree ≤ 16 * (m + 1) ^ 2 * n ^ 2 ∧
        ∀ a : Fin (n - 1) → F, MvPolynomial.eval a Φ ≠ 0 →
          (∀ i, IsCoprime (dirLine n a + h i) v) ∧
          (∀ i (c : AlgebraicClosure F), n ≤ ((dirLine n a + h i).map (algebraMap F (AlgebraicClosure F)) +
              C c * v.map (algebraMap F (AlgebraicClosure F))).roots.toFinset.card + 1) ∧
          (∀ (c : AlgebraicClosure F) (i j : Fin m), i ≠ j →
            ((dirLine n a + h i).map (algebraMap F (AlgebraicClosure F)) + C c * v.map (algebraMap F (AlgebraicClosure F))).Separable ∨
            ((dirLine n a + h j).map (algebraMap F (AlgebraicClosure F)) + C c * v.map (algebraMap F (AlgebraicClosure F))).Separable) := by
  obtain ⟨v, hvn, hv⟩ := DirMorse.exists_dir (F := F) hn
  refine ⟨v, hvn, hv, DirMorse.dirPhi n v h, DirMorse.dirPhi_ne_zero hF hn hvn hv hinj hd,
    DirMorse.dirPhi_totalDegree_le hn hvn hv hd, fun a ha => ?_⟩
  have hfac : ∀ i, MvPolynomial.eval a (DirMorse.PhiA n v (h i)) ≠ 0 ∧ ∀ j, i ≠ j →
      MvPolynomial.eval a (resultant (DirMorse.Egen n v (h i)) (DirMorse.Egen n v (h j))) ≠ 0 := by
    intro i
    have hΦ := ha
    unfold DirMorse.dirPhi at hΦ
    rw [map_prod, Finset.prod_ne_zero_iff] at hΦ
    have hi := hΦ i (Finset.mem_univ _)
    rw [map_mul] at hi
    refine ⟨left_ne_zero_of_mul hi, fun j hij => ?_⟩
    have hj := right_ne_zero_of_mul hi
    rw [map_prod, Finset.prod_ne_zero_iff] at hj
    have := hj j (Finset.mem_univ _)
    rwa [if_neg hij] at this
  have hspec := fun i => DirMorse.spec_one hn hvn hv (hd i) a (hfac i).1
  refine ⟨fun i => (hspec i).1, fun i c => (hspec i).2.2.1 c, fun c i j hij => ?_⟩
  by_contra hcon
  rw [not_or] at hcon
  have z1 := (hspec i).2.2.2 c hcon.1
  have z2 := (hspec j).2.2.2 c hcon.2
  have hcop : IsCoprime
      (((DirMorse.Egen n v (h i)).map (MvPolynomial.eval a)).map (algebraMap F (AlgebraicClosure F)))
      (((DirMorse.Egen n v (h j)).map (MvPolynomial.eval a)).map (algebraMap F (AlgebraicClosure F))) :=
    (DirMorse.coprime_of_map_res (MvPolynomial.eval a) (hspec i).2.1 ((hfac i).2 j hij)).map
      (mapRingHom (algebraMap F (AlgebraicClosure F)))
  exact DirMorse.not_coprime_of_root z1 z2 hcop

end RH.PrimeTuples

#print axioms RH.PrimeTuples.dir_good_lines
