import Vendor.Whole.Jan01.PrimeTuples.DirCover
import Vendor.Whole.Jan01.PrimeTuples.DirMorse
import Vendor.Whole.Jan01.PrimeTuples.DirLift
import Vendor.Whole.Jan01.PrimeTuples.DirInfinity
import Vendor.Whole.Jan01.PrimeTuples.DirMonodromy
import Vendor.Whole.Jan01.PrimeTuples.DirClasses
import Vendor.Whole.Jan01.PrimeTuples.DirGenus
import Vendor.Whole.Jan01.PrimeTuples.DirWeil
import Vendor.Whole.Jan01.PrimeTuples.Assembly
import Vendor.Whole.Jan01.ChowlaMany.Many

/-!
# Prime `k`-tuples over `𝔽_q[t]` for every odd `q` (Bary-Soroker, IMRN 2014)

Part G of `dag/plans/2027-01-01_prime_tuples_small_characteristic.md` (Tom, 2027-01-01: "now do characteristic p ≤ n").
For a finite field `F` with `q` elements and `char F ≠ 2`, `n ≥ 2` and distinct `h₁, …, h_m ∈ F[X]` of degree `< n`, the number
`N` of monic `f` of degree `n` with every `f + hᵢ` irreducible satisfies `|nᵐ N − qⁿ| ≤ C q^{n−1} √q`,
`C = (2m²n + 1)((n!)ᵐ + nᵐ + 1) + 16(m+1)² n^{m+2}` (`RH.PrimeTuples.prime_tuples_odd`). No condition relating `n` to the
characteristic: it contains `RH.PrimeTuples.prime_tuples_every_degree` (`n < char F`) up to the constant.

The lines run along a direction `v` (separable of degree `n − 1`, `RH.PrimeTuples.dir_good_lines`): every monic `f` of degree `n`
is `dirLine n a + t·v` for exactly one `(a, t) ∈ F^{n−1} × F` (`lineCoeffs_bijective`), so
`N = Σ_a #{t : every dirLine n a + hᵢ + t·v irreducible}` (`primeTupleCount_eq_dir`).

* **Good lines** (`Φ(a) ≠ 0`). The Morse, one-collision and coprimality conditions of `dir_good_lines` give the monodromy
  `S_nᵐ` (`dir_line_full`), so `|G| = (n!)ᵐ` and the class of `n`-cycles in every block has `((n − 1)!)ᵐ` elements
  (`card_dirCycleClass`); `dir_frobenius_class_count`, `dir_twisted_weil`, `dir_genus_le` (`2g ≤ 2m²n|G|`) and
  `dirBadCount ≤ 2m²n` (`dirBadCount_le`) give `|nᵐ A − q| ≤ (2m²n + 1)((n!)ᵐ + nᵐ + 1) √q` (`dir_line_bound`).
* **Bad lines** (`Φ(a) = 0`). At most `16(m+1)²n² q^{n−2}` of them (Schwartz–Zippel, `card_zeros_le`), each with
  `|nᵐ A − q| ≤ nᵐ q`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial RH.ChowlaAll

namespace RH.PrimeTuples.DirAssembly

/-! ### The split into lines along `v` -/

section Split

variable {F : Type} [Field F]

/-- A monic `f` of degree `n` is `monicOf n` of its lower coefficients. -/
theorem monicOf_coeffs {n : ℕ} {f : F[X]} (hm : f.Monic) (hd : f.natDegree = n) :
    monicOf n (fun j : Fin n => f.coeff j) = f := by
  ext k
  rw [coeff_monicOf]
  split_ifs with h1 h2
  · rfl
  · rw [h2, ← hd, hm.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]

/-- `(a, t) ↦` the lower coefficients of `dirLine n a + t·v`. -/
def lineCoeffs (n : ℕ) (v : F[X]) (p : (Fin (n - 1) → F) × F) : Fin n → F :=
  fun j => (dirLine n p.1 + C p.2 * v).coeff j

theorem monicOf_lineCoeffs {n : ℕ} (hn : 1 ≤ n) {v : F[X]} (hv : v.natDegree < n) (p : (Fin (n - 1) → F) × F) :
    monicOf n (lineCoeffs n v p) = dirLine n p.1 + C p.2 * v := by
  obtain ⟨hm, hd⟩ := DirMorse.dirLine_add_monic hn p.1 ((natDegree_C_mul_le _ _).trans_lt hv)
  exact monicOf_coeffs hm hd

/-- `(a, t) ↦ dirLine n a + t·v` is injective: `t` is read off the `X^{n−1}` coefficient, `t · lc v`, and then `a` off the
lower ones. -/
theorem lineCoeffs_injective {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hv : v.natDegree + 1 = n) :
    Function.Injective (lineCoeffs n v) := by
  rintro ⟨a, t⟩ ⟨b, s⟩ hab
  have he : dirLine n a + C t * v = dirLine n b + C s * v := by
    rw [← monicOf_lineCoeffs (by omega) (by omega) (a, t), ← monicOf_lineCoeffs (by omega) (by omega) (b, s), hab]
  have hv0 : v.leadingCoeff ≠ 0 := by
    rw [Ne, leadingCoeff_eq_zero]
    rintro rfl
    rw [natDegree_zero] at hv
    omega
  have hlc : v.coeff (n - 1) = v.leadingCoeff := by
    rw [leadingCoeff]
    congr 1
    omega
  have hn1 : ¬ (n - 1 = n) := by omega
  have hn2 : ¬ (n - 1 < n - 1) := lt_irrefl _
  have hts : t = s := by
    have h1 := congrArg (fun f => f.coeff (n - 1)) he
    simp only [coeff_add, coeff_C_mul, DirMorse.coeff_dirLine, hlc, hn1, hn2, if_false, dite_false,
      zero_add] at h1
    exact mul_right_cancel₀ hv0 h1
  subst hts
  have he' : dirLine n a = dirLine n b := add_right_cancel he
  have hab' : a = b := by
    funext j
    have h1 := congrArg (fun f => f.coeff (j : ℕ)) he'
    have hj1 : ¬ ((j : ℕ) = n) := by have := j.isLt; omega
    simp only [DirMorse.coeff_dirLine, hj1, j.isLt, if_false, dite_true, zero_add, Fin.eta] at h1
    exact h1
  rw [hab']

variable [Fintype F]

/-- Every monic `f` of degree `n` is `dirLine n a + t·v` for exactly one `(a, t)`. -/
theorem lineCoeffs_bijective {n : ℕ} (hn : 2 ≤ n) {v : F[X]} (hv : v.natDegree + 1 = n) :
    Function.Bijective (lineCoeffs n v) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨lineCoeffs_injective hn hv, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_succ]
  congr 1
  omega

/-- **The count, line by line along `v`**: `N = Σ_a #{t : every dirLine n a + hᵢ + t·v irreducible}`. -/
theorem primeTupleCount_eq_dir {n m : ℕ} (hn : 2 ≤ n) {v : F[X]} (hv : v.natDegree + 1 = n) (h : Fin m → F[X]) :
    primeTupleCount F n h = ∑ a : Fin (n - 1) → F, dirGoodCount (fun i => dirLine n a + h i) v := by
  classical
  rw [primeTupleCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
    ← (Equiv.ofBijective _ (lineCoeffs_bijective hn hv)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dirGoodCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Equiv.ofBijective_apply, monicOf_lineCoeffs (by omega) (by omega)]
  exact if_congr (forall_congr' fun i => by rw [add_right_comm]) rfl rfl

end Split

/-! ### The bad lines: Schwartz–Zippel -/

/-- A nonzero `Φ` in `N ≥ 1` variables of total degree `≤ D` has at most `D q^{N−1}` zeros in `F^N`. -/
theorem card_zeros_le {F : Type} [Field F] [Fintype F] [DecidableEq F] {N D : ℕ} (hN : 1 ≤ N)
    {Φ : MvPolynomial (Fin N) F} (hΦ : Φ ≠ 0) (hD : Φ.totalDegree ≤ D) :
    (Finset.univ.filter fun a : Fin N → F => MvPolynomial.eval a Φ = 0).card ≤ D * Fintype.card F ^ (N - 1) := by
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree hΦ (Finset.univ : Finset F)
  rw [Fintype.piFinset_univ, Finset.card_univ] at hSZ
  set Z := (Finset.univ.filter fun a : Fin N → F => MvPolynomial.eval a Φ = 0).card
  set q := Fintype.card F
  have hq : (0 : ℚ≥0) < q := by exact_mod_cast Fintype.card_pos
  have hpow : (q : ℚ≥0) ^ N = q * q ^ (N - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have key : (Z : ℚ≥0) ≤ Φ.totalDegree * q ^ (N - 1) := by
    rw [div_le_iff₀ (by positivity), hpow] at hSZ
    calc (Z : ℚ≥0) ≤ _ := hSZ
      _ = _ := by field_simp
  have : (Z : ℚ≥0) ≤ ((D * q ^ (N - 1) : ℕ) : ℚ≥0) := by
    refine key.trans ?_
    push_cast
    gcongr
  exact_mod_cast this

/-! ### The branch points over `k`: `dirBadCount ≤ 2 m² n` -/

section Bad

variable {k : Type} [Field k] [Fintype k]

/-- A point `c ∈ k` where `∏ᵢ (gᵢ + c·v)` is inseparable is in DirGenus' `dirBadSet` (some `gᵢ + c·v` inseparable, at most
`m(2n − 2)` points) or is `−gᵢ(β)/v(β)` with `(gᵢ − gⱼ)(β) = 0`, `i ≠ j` (a root shared by `gᵢ + c·v`, `gⱼ + c·v`, where
`v(β) ≠ 0` by coprimality; at most `m(m − 1)(n − 1)` points): at most `2 m² n` in all. -/
theorem dirBadCount_le {m n : ℕ} (hn : 2 ≤ n) (g : Fin m → k[X]) (v : k[X])
    (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hv : v.natDegree + 1 = n) (hcop : ∀ i, IsCoprime (g i) v)
    (hinj : Function.Injective g) (hdiff : ∀ i j, (g i - g j).natDegree < n) :
    dirBadCount g v ≤ 2 * m ^ 2 * n := by
  classical
  set ι := algebraMap k (Kbar k) with hι
  set T : Finset (Kbar k) := (Finset.univ : Finset (Fin m)).offDiag.biUnion fun q =>
    ((g q.1 - g q.2).map ι).roots.toFinset.image fun β => -((g q.1).map ι).eval β / (v.map ι).eval β with hT
  have hmem : ∀ c : k, ¬ (∏ i, (g i + C c * v)).Separable → ι c ∈ DirGenus.dirBadSet g v ∪ T := by
    intro c hc
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    obtain ⟨hb, hT'⟩ := hnot
    apply hc
    rw [← Polynomial.separable_map ι]
    have hmap : (∏ i, (g i + C c * v)).map ι = ∏ i, ((g i).map ι + C (ι c) * v.map ι) := by
      rw [Polynomial.map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C]
    rw [hmap]
    refine separable_prod (fun i j hij => ?_) (fun i => ?_)
    · show IsCoprime ((g i).map ι + C (ι c) * v.map ι) ((g j).map ι + C (ι c) * v.map ι)
      rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := Kbar k) (K := Kbar k)]
      intro β
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      simp only [coe_aeval_eq_eval, eval_add, eval_mul, eval_C] at h1 h2
      have hVβ : (v.map ι).eval β ≠ 0 := by
        intro h0
        rw [h0, mul_zero, add_zero] at h1
        exact FrobeniusLift.not_isCoprime_of_common_root h1 h0 ((isCoprime_map _).mpr (hcop i))
      apply hT'
      rw [hT, Finset.mem_biUnion]
      refine ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩, ?_⟩
      rw [Finset.mem_image]
      refine ⟨β, ?_, ?_⟩
      · rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero (sub_ne_zero.mpr (hinj.ne hij))), IsRoot.def,
          Polynomial.map_sub, eval_sub]
        linear_combination h1 - h2
      · rw [div_eq_iff hVβ]
        linear_combination -h1
    · by_contra hs
      exact hb (DirGenus.mem_dirBadSet_of_not_separable g v hg hv hcop (ι c) i hs)
  have heach : ∀ q : Fin m × Fin m, (((g q.1 - g q.2).map ι).roots.toFinset.image
      fun β => -((g q.1).map ι).eval β / (v.map ι).eval β).card ≤ n - 1 := fun q =>
    calc _ ≤ _ := Finset.card_image_le
      _ ≤ _ := Multiset.toFinset_card_le _
      _ ≤ _ := card_roots' _
      _ ≤ (g q.1 - g q.2).natDegree := natDegree_map_le
      _ ≤ n - 1 := by have := hdiff q.1 q.2; omega
  have hcardT : T.card ≤ (m * m - m) * (n - 1) := by
    calc T.card ≤ ∑ _q ∈ (Finset.univ : Finset (Fin m)).offDiag, (n - 1) :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ => heach q)
      _ = (m * m - m) * (n - 1) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  have hcardB := DirGenus.card_dirBadSet_le hn g v hg hv
  have hmm : m ≤ m * m := Nat.le_mul_self m
  calc dirBadCount g v ≤ (DirGenus.dirBadSet g v ∪ T).card := by
        unfold dirBadCount
        refine Finset.card_le_card_of_injOn ι (fun c hc => ?_) (fun x _ y _ hxy => ι.injective hxy)
        exact hmem c (Finset.mem_filter.mp hc).2
    _ ≤ (DirGenus.dirBadSet g v).card + T.card := Finset.card_union_le _ _
    _ ≤ m * (2 * n - 2) + (m * m - m) * (n - 1) := add_le_add hcardB hcardT
    _ ≤ 2 * m ^ 2 * n := by
        zify [hmm, (by omega : 2 ≤ 2 * n), (by omega : 1 ≤ n)]
        have h0 : (0 : ℤ) ≤ m := by positivity
        have hmmZ : (m : ℤ) ≤ m * m := by exact_mod_cast hmm
        have hn0 : (0 : ℤ) ≤ n := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hmmZ hn0]

/-- `dirGoodCount g v ≤ q`. -/
theorem dirGoodCount_le {m : ℕ} (g : Fin m → k[X]) (v : k[X]) : dirGoodCount g v ≤ Fintype.card k := by
  classical
  unfold dirGoodCount
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])

end Bad

/-! ### The group `S_nᵐ` on the cover along `v`, and its class of `n`-cycles -/

section Group

variable {k : Type} [Field k] {m n : ℕ} {g : Fin m → k[X]} {v : k[X]} {ρ : Fin m → Fin n → dirCover k g v}
  (hρ : ∀ i, (dirFactor k g v i).map (algebraMap (RatFunc (Kbar k)) (dirCover k g v)) = ∏ a, (X - C (ρ i a)))
  (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))

/-- A Galois element is determined by its action on the roots. -/
theorem blockHom_injective : Function.Injective (DirMonodromy.blockHom hρ hρinj) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  exact DirGenus.eq_one_of_blockHom_eq_one hρ hρinj σ fun i => congrFun hσ i

theorem blockHom_surjective (hfull : ∀ π : Fin m → Equiv.Perm (Fin n),
      ∃ τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v, ∀ i a, τ (ρ i a) = ρ i (π i a)) :
    Function.Surjective (DirMonodromy.blockHom hρ hρinj) := by
  intro π
  obtain ⟨τ, hτ⟩ := hfull π
  refine ⟨τ, funext fun i => Equiv.ext fun a => ?_⟩
  apply DirMonodromy.rho_injective hρinj i
  rw [← DirMonodromy.blockHom_spec hρ hρinj τ i a, hτ]

theorem mem_dirCycleClass_iff (τ : dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v) :
    τ ∈ dirCycleClass ρ ↔ ∀ i, (DirMonodromy.blockHom hρ hρinj τ i).IsCycle ∧
      (DirMonodromy.blockHom hρ hρinj τ i).support = Finset.univ := by
  simp only [dirCycleClass, Set.mem_ofPred_eq]
  constructor
  · intro hτ i
    obtain ⟨π, hπ, hc, hs⟩ := hτ i
    have : DirMonodromy.blockHom hρ hρinj τ i = π := Equiv.ext fun a =>
      DirMonodromy.rho_injective hρinj i (by rw [← DirMonodromy.blockHom_spec hρ hρinj τ i a, hπ])
    rw [this]
    exact ⟨hc, hs⟩
  · intro h i
    exact ⟨_, fun a => DirMonodromy.blockHom_spec hρ hρinj τ i a, (h i).1, (h i).2⟩

open Classical in
/-- With `G = S_nᵐ` through the roots, the class of elements that are an `n`-cycle on every block has `((n − 1)!)ᵐ`
elements. -/
theorem card_dirCycleClass [Fintype (dirCover k g v ≃ₐ[RatFunc (Kbar k)] dirCover k g v)] (hn : 2 ≤ n)
    (hbij : Function.Bijective (DirMonodromy.blockHom hρ hρinj)) :
    (Finset.univ.filter fun τ => τ ∈ dirCycleClass ρ).card = ((n - 1).factorial) ^ m := by
  set e := Equiv.ofBijective _ hbij
  have he : ∀ f, DirMonodromy.blockHom hρ hρinj (e.symm f) = f := fun f => e.apply_symm_apply f
  have hmap : (Finset.univ.filter fun τ => τ ∈ dirCycleClass ρ).map e.toEmbedding =
      Fintype.piFinset fun _ : Fin m =>
        Finset.univ.filter fun π : Equiv.Perm (Fin n) => π.IsCycle ∧ π.support = Finset.univ := by
    ext f
    rw [Finset.mem_map_equiv, Finset.mem_filter, mem_dirCycleClass_iff hρ hρinj, he, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter]
  rw [← Finset.card_map e.toEmbedding, hmap, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Assembly.card_fullCycles hn]

end Group

/-! ### One good line -/

open Classical in
/-- **One good line along `v`.** For a finite field `k` with `char k ≠ 2`, distinct monic `gᵢ ∈ k[X]` of degree `n ≥ 2` with
`deg (gᵢ − gⱼ) < n`, `v` separable of degree `n − 1` and coprime to every `gᵢ`, with Morse blocks and one collision at a time,
`|nᵐ #{c : every gᵢ + c·v irreducible} − q| ≤ (2m²n + 1)((n!)ᵐ + nᵐ + 1) √q`. -/
theorem dir_line_bound {k : Type} [Field k] [Fintype k] {m n : ℕ} (hn : 2 ≤ n) (h2 : ringChar k ≠ 2)
    (g : Fin m → k[X]) (v : k[X]) (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hv : v.natDegree + 1 = n)
    (hvs : v.Separable) (hcop : ∀ i, IsCoprime (g i) v) (hinj : Function.Injective g)
    (hdiff : ∀ i j, (g i - g j).natDegree < n)
    (hmorse : ∀ i (c : Kbar k),
      n ≤ ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).roots.toFinset.card + 1)
    (hone : ∀ (c : Kbar k) (i j : Fin m), i ≠ j →
      ((g i).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable ∨
      ((g j).map (algebraMap k (Kbar k)) + C c * v.map (algebraMap k (Kbar k))).Separable) :
    |(n : ℝ) ^ m * dirGoodCount g v - Fintype.card k| ≤
      (((2 * m ^ 2 * n + 1) * (n.factorial ^ m + n ^ m + 1) : ℕ) : ℝ) * Real.sqrt (Fintype.card k) := by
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
  have hgenus := dir_genus_le hn g v hg hv hvs hcop hinj h2 hfg hmorse hone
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
  set Kc : ℝ := 2 * (m : ℝ) ^ 2 * n + 1 with hKc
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
    rw [hB, hKc]
    linarith
  have hK1 : 1 ≤ Kc := by rw [hKc]; nlinarith [sq_nonneg (m : ℝ), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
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
  have hRHS : (((2 * m ^ 2 * n + 1) * (n.factorial ^ m + n ^ m + 1) : ℕ) : ℝ) * Real.sqrt (Fintype.card k) =
      Kc * (N + nm + 1) * s := by
    rw [hKc, hN, hnm, hs, hq]
    push_cast
    ring
  rw [hRHS]
  exact goal

end RH.PrimeTuples.DirAssembly

namespace RH.PrimeTuples

open DirAssembly

/-- **Prime `m`-tuples over `𝔽_q[t]` for every odd `q`** (Bary-Soroker, IMRN 2014). For a finite field `F` with `q` elements
and `char F ≠ 2`, `n ≥ 2` and distinct `h₁, …, h_m ∈ F[X]` of degree `< n`, the number `N` of monic `f` of degree `n` with every
`f + hᵢ` irreducible satisfies `|nᵐ N − qⁿ| ≤ ((2m²n + 1)((n!)ᵐ + nᵐ + 1) + 16(m+1)² n^{m+2}) q^{n−1} √q`, with no condition
relating `n` to the characteristic. -/
theorem prime_tuples_odd (F : Type) [Field F] [Fintype F] {n m : ℕ} (hn : 2 ≤ n)
    (hF : ringChar F ≠ 2) (h : Fin m → F[X]) (hinj : Function.Injective h) (hd : ∀ i, (h i).natDegree < n) :
    |(n : ℝ) ^ m * primeTupleCount F n h - (Fintype.card F : ℝ) ^ n| ≤
      (((2 * m ^ 2 * n + 1) * (n.factorial ^ m + n ^ m + 1) + 16 * (m + 1) ^ 2 * n ^ (m + 2) : ℕ) : ℝ) *
        (Fintype.card F : ℝ) ^ (n - 1) * Real.sqrt (Fintype.card F) := by
  classical
  have hn1 : 1 ≤ n := by omega
  set q := Fintype.card F with hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Fintype.card_pos
  have hs1 : (1 : ℝ) ≤ Real.sqrt q := Real.one_le_sqrt.mpr hq1
  have hcardA : (Finset.univ : Finset (Fin (n - 1) → F)).card = q ^ (n - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  -- the direction and the bad hypersurface
  obtain ⟨v, hv, hvs, Φ, hΦ0, hΦdeg, hΦ⟩ := dir_good_lines hF hn h hinj hd
  set bad : Finset (Fin (n - 1) → F) := Finset.univ.filter fun a => MvPolynomial.eval a Φ = 0 with hbad
  have hbadcard : bad.card ≤ 16 * (m + 1) ^ 2 * n ^ 2 * q ^ (n - 2) := by
    have h1 := card_zeros_le (by omega : 1 ≤ n - 1) hΦ0 hΦdeg
    have h2 : n - 1 - 1 = n - 2 := by omega
    rw [h2] at h1
    exact h1
  -- each line
  set X : ℝ := (((2 * m ^ 2 * n + 1) * (n.factorial ^ m + n ^ m + 1) : ℕ) : ℝ) * Real.sqrt q with hX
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
      exact dir_line_bound hn hF (fun i => dirLine n a + h i) v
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
  have hbR : (bad.card : ℝ) ≤ 16 * ((m : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 * (q : ℝ) ^ (n - 2) := by
    exact_mod_cast hbadcard
  rw [primeTupleCount_eq_dir hn hv h, Nat.cast_sum, Finset.mul_sum, hqn, ← Finset.sum_sub_distrib]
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
    _ ≤ (q : ℝ) ^ (n - 1) * X + (16 * ((m : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 * (q : ℝ) ^ (n - 2)) * ((n : ℝ) ^ m * q) := by
        gcongr
    _ = (q : ℝ) ^ (n - 1) * X + 16 * ((m : ℝ) + 1) ^ 2 * (n : ℝ) ^ (m + 2) * (q : ℝ) ^ (n - 1) := by
        rw [← hqq]
        ring
    _ ≤ (q : ℝ) ^ (n - 1) * X + 16 * ((m : ℝ) + 1) ^ 2 * (n : ℝ) ^ (m + 2) * (q : ℝ) ^ (n - 1) * Real.sqrt q :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hs1)
    _ = _ := by
        rw [hX]
        push_cast
        ring

end RH.PrimeTuples

#print axioms RH.PrimeTuples.prime_tuples_odd
