import Vendor.Whole.Jan01.PrimeTuples.DirAssembly
import Vendor.Whole.Jan01.PrimeTuples.DirMorseTwo
import Vendor.Whole.Jan01.PrimeTuples.DirGenusTwo

/-!
# Prime `k`-tuples over `𝔽_q[t]` in characteristic 2, degree `n ≥ 3`

Part C2d of `dag/plans/2027-01-01_prime_tuples_small_characteristic.md` (Tom, 2027-01-01: "we should have it in characteristic 2
and the integers"). For a finite field `F` with `q = 2^r` elements, `n ≥ 3` and distinct `h₁, …, h_m ∈ F[X]` of degree `< n`, the
number `N` of monic `f` of degree `n` with every `f + hᵢ` irreducible satisfies `|nᵐ N − qⁿ| ≤ C q^{n−1} √q`,
`C = (2m²n² + 1)((n!)ᵐ + nᵐ + 1) + 64(m+1)² n^{m+2}` (`RH.PrimeTuples.prime_tuples_char_two`). With
`RH.PrimeTuples.prime_tuples_odd` this is Bary-Soroker's count for every finite field in every degree `n ≥ 3`.

The assembly is `DirAssembly`'s. The lines run along the same direction `v`; the split into lines (`primeTupleCount_eq_dir`),
Schwartz–Zippel (`card_zeros_le`), the branch points over `k` (`dirBadCount_le`), the monodromy `S_nᵐ` (`dir_line_full`), the
Frobenius lift and class count (`dir_frobenius_lift`, `dir_frobenius_class_count`) and the twisted Weil bound (`dir_twisted_weil`)
carry no hypothesis on the characteristic. Two inputs change:

* the Morse, one-collision and coprimality conditions off `Φ = 0` are `RH.PrimeTuples.dir_good_lines_two` (`n ≥ 3`,
  `Φ.totalDegree ≤ 64(m+1)²n²`): every critical point is a double root of `W = g'v + gv' = S²`;
* the genus is `RH.PrimeTuples.dir_genus_le_two` (`2g ≤ 2m²n²|G|`): the transpositions are wild, and the divisor of `dt` at a
  ramified place has order `mult_β(W) ≤ 2n − 2`.

So a good line gives `|nᵐ A − q| ≤ (2m²n² + 1)((n!)ᵐ + nᵐ + 1) √q` (`AssemblyTwo.dir_line_bound_two`), and at most
`64(m+1)²n² q^{n−2}` lines are bad, each with `|nᵐ A − q| ≤ nᵐ q`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial RH.ChowlaAll

namespace RH.PrimeTuples.AssemblyTwo

open DirAssembly

open Classical in
/-- **One good line along `v`, in characteristic 2.** For a finite field `k` with `char k = 2`, distinct monic `gᵢ ∈ k[X]` of
degree `n ≥ 2` with `deg (gᵢ − gⱼ) < n`, `v` separable of degree `n − 1` and coprime to every `gᵢ`, with Morse blocks and one
collision at a time, `|nᵐ #{c : every gᵢ + c·v irreducible} − q| ≤ (2m²n² + 1)((n!)ᵐ + nᵐ + 1) √q`. `DirAssembly.dir_line_bound`
with the wild genus bound `dir_genus_le_two` (`2g ≤ 2m²n²|G|`) in place of `dir_genus_le`. -/
theorem dir_line_bound_two {k : Type} [Field k] [Fintype k] {m n : ℕ} (hn : 2 ≤ n) (h2 : ringChar k = 2)
    (g : Fin m → k[X]) (v : k[X]) (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hv : v.natDegree + 1 = n)
    (hvs : v.Separable) (hcop : ∀ i, IsCoprime (g i) v) (hinj : Function.Injective g)
    (hdiff : ∀ i j, (g i - g j).natDegree < n)
    (hmorse : ∀ i (c : Kbar k),
      n ≤ ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).roots.toFinset.card + 1)
    (hone : ∀ (c : Kbar k) (i j : Fin m), i ≠ j →
      ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable ∨
      ((g j).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable) :
    |(n : ℝ) ^ m * dirGoodCount g v - Fintype.card k| ≤
      (((2 * m ^ 2 * n ^ 2 + 1) * (n.factorial ^ m + n ^ m + 1) : ℕ) : ℝ) * Real.sqrt (Fintype.card k) := by
  classical
  have hvn : v.natDegree < n := by omega
  have := dirCover_isGalois g v hg hv hcop hinj
  have := dirCover_isCurveOver g v
  have hfg := dirCover_fg g v
  obtain ⟨ρ, hρ, hρinj⟩ := dir_exists_roots g v hg hv hcop hinj
  have hfull := dir_line_full hn g v hg hv hvs hcop hinj hfg hmorse hone ρ hρ hρinj
  obtain ⟨ψ, hψF, hψ, hψρ⟩ := dir_frobenius_lift g v hg hvn ρ hρ hρinj hfull
  have hψi : ψ.toRingHom.IsIntegral := hψF.isIntegral Fintype.card_ne_zero
  obtain ⟨hlow, hup⟩ := dir_frobenius_class_count hn g v hg hvn ρ hρ hρinj ψ hψi hψ hψρ
  have hweil := fun τ => dir_twisted_weil g v hfg ρ hρ ψ hψi hψF hψ hψρ τ
  have hgenus := dir_genus_le_two hn g v hg hv hvs hcop hinj h2 hfg hmorse hone
  have hbad := dirBadCount_le hn g v hg hv hcop hinj hdiff
  have hbij : Function.Bijective (DirMonodromy.blockHom hρ hρinj) :=
    ⟨blockHom_injective hρ hρinj, blockHom_surjective hρ hρinj hfull⟩
  have hG : Fintype.card (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) = n.factorial ^ m := by
    rw [Fintype.card_of_bijective hbij, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_perm, Fintype.card_fin]
  have hfr : Module.finrank (RatFunc (Kbar k)) (dirCover k g v) = n.factorial ^ m := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, hG]
  have hC := card_dirCycleClass hρ hρinj hn hbij
  rw [hG] at hlow hup
  rw [hfr] at hgenus
  -- the sum over the class
  set S := dirClassCount ρ ψ hψi with hSdef
  set γ := AlgebraicCurve.genusFF (Kbar k) (dirCover k g v) with hγ
  set q := Fintype.card k with hq
  set cC := Finset.univ.filter fun τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v => τ ∈ dirCycleClass ρ
    with hcC
  have hS : (S : ℝ) = ∑ τ ∈ cC, (dirTwistedCount ψ hψi τ : ℝ) := by
    rw [hSdef, dirClassCount, Nat.cast_sum, hcC, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs <;> simp
  set s := Real.sqrt (q : ℝ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have hSup : (S : ℝ) ≤ cC.card * ((q : ℝ) + 1 + 2 * γ * s) := by
    rw [hS]
    calc ∑ τ ∈ cC, (dirTwistedCount ψ hψi τ : ℝ) ≤ ∑ _τ ∈ cC, ((q : ℝ) + 1 + 2 * γ * s) :=
          Finset.sum_le_sum fun τ _ => by have := (abs_le.mp (hweil τ)).2; linarith
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hSlow : (cC.card : ℝ) * ((q : ℝ) + 1 - 2 * γ * s) ≤ S := by
    rw [hS]
    calc (cC.card : ℝ) * ((q : ℝ) + 1 - 2 * γ * s) = ∑ _τ ∈ cC, ((q : ℝ) + 1 - 2 * γ * s) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ ∈ cC, (dirTwistedCount ψ hψi τ : ℝ) :=
          Finset.sum_le_sum fun τ _ => by have := (abs_le.mp (hweil τ)).1; linarith
  -- the real numbers involved
  set A : ℝ := (dirGoodCount g v : ℝ) with hA
  set B : ℝ := (dirBadCount g v : ℝ) with hB
  set c : ℝ := (cC.card : ℝ) with hc
  set nm : ℝ := (n : ℝ) ^ m with hnm
  set N : ℝ := ((n.factorial : ℝ)) ^ m with hN
  set Kc : ℝ := 2 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 + 1 with hKc
  have hcpos : 0 < c := by
    rw [hc, hC]; positivity
  have hNc : N = nm * c := by
    rw [hN, hnm, hc, hC, ← Nat.mul_factorial_pred (by omega : n ≠ 0)]
    push_cast
    ring
  have hlowR : N * A ≤ S := by
    have := (Nat.cast_le (α := ℝ)).mpr hlow
    push_cast at this
    exact this
  have hupR : (S : ℝ) ≤ N * (A + B + 1) := by
    have := (Nat.cast_le (α := ℝ)).mpr hup
    push_cast at this
    exact this
  have hnm0 : 0 ≤ nm := by positivity
  have hN0 : 0 ≤ N := by positivity
  have hA0 : 0 ≤ A := by positivity
  have hgR : 2 * (γ : ℝ) ≤ Kc * N := by
    have := (Nat.cast_le (α := ℝ)).mpr hgenus
    push_cast at this
    rw [hKc]
    nlinarith
  have hbR : B + 1 ≤ Kc := by
    have := (Nat.cast_le (α := ℝ)).mpr hbad
    push_cast at this
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hnn : 2 * (m : ℝ) ^ 2 * n ≤ 2 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    rw [hB, hKc]
    linarith
  have hK1 : 1 ≤ Kc := by
    have : (0 : ℝ) ≤ 2 * (m : ℝ) ^ 2 * (n : ℝ) ^ 2 := by positivity
    rw [hKc]
    linarith
  -- upper: `nᵐ A ≤ q + 1 + 2γ√q`
  have e1 : nm * A ≤ q + 1 + 2 * γ * s := by
    have : c * (nm * A) ≤ c * ((q : ℝ) + 1 + 2 * γ * s) := by
      calc c * (nm * A) = N * A := by rw [hNc]; ring
        _ ≤ S := hlowR
        _ ≤ _ := hSup
    exact le_of_mul_le_mul_left this hcpos
  -- lower: `q + 1 − 2γ√q ≤ nᵐ (A + B + 1)`
  have e2 : (q : ℝ) + 1 - 2 * γ * s ≤ nm * (A + B + 1) := by
    have : c * ((q : ℝ) + 1 - 2 * γ * s) ≤ c * (nm * (A + B + 1)) := by
      calc c * ((q : ℝ) + 1 - 2 * γ * s) ≤ S := hSlow
        _ ≤ N * (A + B + 1) := hupR
        _ = _ := by rw [hNc]; ring
    exact le_of_mul_le_mul_left this hcpos
  have e3 : 2 * γ * s ≤ Kc * N * s := mul_le_mul_of_nonneg_right hgR hs0
  have e4 : 1 ≤ Kc * s := one_le_mul_of_one_le_of_one_le hK1 hs1
  have e5 : nm * (B + 1) ≤ Kc * nm * s := by
    calc nm * (B + 1) ≤ nm * Kc := mul_le_mul_of_nonneg_left hbR hnm0
      _ = Kc * nm * 1 := by ring
      _ ≤ Kc * nm * s := mul_le_mul_of_nonneg_left hs1 (by positivity)
  have e6 : 0 ≤ Kc * nm * s := by positivity
  have e7 : 0 ≤ Kc * N * s := by positivity
  have goal : |nm * A - q| ≤ Kc * (N + nm + 1) * s := by
    rw [abs_sub_le_iff]
    constructor
    · nlinarith
    · nlinarith
  have hRHS : (((2 * m ^ 2 * n ^ 2 + 1) * (n.factorial ^ m + n ^ m + 1) : ℕ) : ℝ) * Real.sqrt (Fintype.card k) =
      Kc * (N + nm + 1) * s := by
    rw [hKc, hN, hnm, hs, hq]
    push_cast
    ring
  rw [hRHS]
  exact goal

end RH.PrimeTuples.AssemblyTwo

namespace RH.PrimeTuples

open DirAssembly AssemblyTwo

/-- **Prime `m`-tuples over `𝔽_q[t]` in characteristic 2** (Bary-Soroker's count, `q` even). For a finite field `F` with `q`
elements and `char F = 2`, `n ≥ 3` and distinct `h₁, …, h_m ∈ F[X]` of degree `< n`, the number `N` of monic `f` of degree `n`
with every `f + hᵢ` irreducible satisfies
`|nᵐ N − qⁿ| ≤ ((2m²n² + 1)((n!)ᵐ + nᵐ + 1) + 64(m+1)² n^{m+2}) q^{n−1} √q`. The lines run along `v`
(`dir_good_lines_two`); the wild genus bound is `dir_genus_le_two`; the rest is `DirAssembly`'s, which has no hypothesis on the
characteristic. -/
theorem prime_tuples_char_two (F : Type) [Field F] [Fintype F] {n m : ℕ} (hn : 3 ≤ n)
    (hF : ringChar F = 2) (h : Fin m → F[X]) (hinj : Function.Injective h) (hd : ∀ i, (h i).natDegree < n) :
    |(n : ℝ) ^ m * primeTupleCount F n h - (Fintype.card F : ℝ) ^ n| ≤
      (((2 * m ^ 2 * n ^ 2 + 1) * (n.factorial ^ m + n ^ m + 1) + 64 * (m + 1) ^ 2 * n ^ (m + 2) : ℕ) : ℝ) *
        (Fintype.card F : ℝ) ^ (n - 1) * Real.sqrt (Fintype.card F) := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  set q := Fintype.card F with hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Fintype.card_pos
  have hs1 : (1 : ℝ) ≤ Real.sqrt q := Real.one_le_sqrt.mpr hq1
  have hcardA : (Finset.univ : Finset (Fin (n - 1) → F)).card = q ^ (n - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  -- the direction and the bad hypersurface
  obtain ⟨v, hv, hvs, Φ, hΦ0, hΦdeg, hΦ⟩ := dir_good_lines_two hF hn h hinj hd
  set bad : Finset (Fin (n - 1) → F) := Finset.univ.filter fun a => MvPolynomial.eval a Φ = 0 with hbad
  have hbadcard : bad.card ≤ 64 * (m + 1) ^ 2 * n ^ 2 * q ^ (n - 2) := by
    have h1 := card_zeros_le (by omega : 1 ≤ n - 1) hΦ0 hΦdeg
    have h2 : n - 1 - 1 = n - 2 := by omega
    rw [h2] at h1
    exact h1
  -- each line
  set X : ℝ := (((2 * m ^ 2 * n ^ 2 + 1) * (n.factorial ^ m + n ^ m + 1) : ℕ) : ℝ) * Real.sqrt q with hX
  have hX0 : 0 ≤ X := by positivity
  have hline : ∀ a : Fin (n - 1) → F,
      |(n : ℝ) ^ m * dirGoodCount (fun i => dirLine n a + h i) v - q| ≤
        X + if a ∈ bad then (n : ℝ) ^ m * q else 0 := by
    intro a
    by_cases ha : a ∈ bad
    · rw [if_pos ha]
      have hA : ((dirGoodCount (fun i => dirLine n a + h i) v : ℕ) : ℝ) ≤ q := by
        exact_mod_cast dirGoodCount_le (fun i => dirLine n a + h i) v
      have hnm1 : (1 : ℝ) ≤ (n : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hn1)
      have hq0 : (0 : ℝ) ≤ q := by positivity
      have h1 : (n : ℝ) ^ m * (dirGoodCount (fun i => dirLine n a + h i) v : ℕ) ≤ (n : ℝ) ^ m * q :=
        mul_le_mul_of_nonneg_left hA (by positivity)
      have h2 : (q : ℝ) ≤ (n : ℝ) ^ m * q := le_mul_of_one_le_left hq0 hnm1
      have h3 : (0 : ℝ) ≤ (n : ℝ) ^ m * (dirGoodCount (fun i => dirLine n a + h i) v : ℕ) := by positivity
      rw [abs_sub_le_iff]
      constructor <;> linarith
    · rw [if_neg ha, add_zero]
      have hΦa : MvPolynomial.eval a Φ ≠ 0 := fun h0 => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      obtain ⟨hcop, hmorse, hone⟩ := hΦ a hΦa
      exact dir_line_bound_two hn2 hF (fun i => dirLine n a + h i) v
        (fun i => DirMorse.dirLine_add_monic hn1 a (hd i)) hv hvs hcop
        (fun i j hij => hinj (add_left_cancel hij))
        (fun i j => by
          show ((dirLine n a + h i) - (dirLine n a + h j)).natDegree < n
          rw [add_sub_add_left_eq_sub]
          exact (natDegree_sub_le _ _).trans_lt (max_lt (hd _) (hd _)))
        hmorse hone
  -- the sum over the lines
  have hqn : (q : ℝ) ^ n = ∑ _a : Fin (n - 1) → F, (q : ℝ) := by
    rw [Finset.sum_const, hcardA, nsmul_eq_mul]
    push_cast
    rw [← pow_succ]
    congr 1
    omega
  have hqq : (q : ℝ) ^ (n - 2) * q = (q : ℝ) ^ (n - 1) := by
    rw [← pow_succ]
    congr 1
    omega
  have hbR : (bad.card : ℝ) ≤ 64 * ((m : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 * (q : ℝ) ^ (n - 2) := by
    exact_mod_cast hbadcard
  rw [primeTupleCount_eq_dir hn2 hv h, Nat.cast_sum, Finset.mul_sum, hqn, ← Finset.sum_sub_distrib]
  calc |∑ a : Fin (n - 1) → F, ((n : ℝ) ^ m * (dirGoodCount (fun i => dirLine n a + h i) v : ℕ) - q)|
      ≤ ∑ a : Fin (n - 1) → F, |(n : ℝ) ^ m * (dirGoodCount (fun i => dirLine n a + h i) v : ℕ) - q| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin (n - 1) → F, (X + if a ∈ bad then (n : ℝ) ^ m * q else 0) :=
        Finset.sum_le_sum fun a _ => hline a
    _ = (q : ℝ) ^ (n - 1) * X + bad.card * ((n : ℝ) ^ m * q) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcardA, nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (q : ℝ) ^ (n - 1) * X + (64 * ((m : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 * (q : ℝ) ^ (n - 2)) * ((n : ℝ) ^ m * q) := by
        gcongr
    _ = (q : ℝ) ^ (n - 1) * X + 64 * ((m : ℝ) + 1) ^ 2 * (n : ℝ) ^ (m + 2) * (q : ℝ) ^ (n - 1) := by
        rw [← hqq]
        ring
    _ ≤ (q : ℝ) ^ (n - 1) * X + 64 * ((m : ℝ) + 1) ^ 2 * (n : ℝ) ^ (m + 2) * (q : ℝ) ^ (n - 1) * Real.sqrt q :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hs1)
    _ = _ := by
        rw [hX]
        push_cast
        ring

end RH.PrimeTuples

#print axioms RH.PrimeTuples.prime_tuples_char_two
