import Mathlib
import Vendor.Nov01.BrandtCharpoly
import Vendor.Whole.Dec31.ThesisCh4.OrbitThreshold

/-!
# Thesis chapter 4 (September text), §4.1.7: the characteristic polynomial of `B₂(167)` is `(T − 3)(T² + T − 1)Q_b(T)`

The chapter's "genuine spectral decomposition" `χ_{B₂}(T) = (T − 3)(T² + T − 1)Q_b(T)`, `deg Q_b = 12`, which the tree had only as
`charpoly_factor_annihilates_vendored` (the product annihilates `B`; its source called the equality "heavy").

**Proof.** Let `χ` be the characteristic polynomial and `p` the product. Both are monic of degree 15, so `r = χ − p` has degree
below 15. Cayley–Hamilton and the tree's annihilation give `r(B) = 0`. The vector `e₄` is cyclic: its fifteen iterates
`e₄, Be₄, …, B¹⁴e₄` are the columns of the Krylov matrix `K`, and an integer matrix `K'` (the adjugate) has
`K'K = 38625662592 · I` (kernel-checked). Since `r(B)e₄ = K·(coefficients of r)`, the coefficients vanish, so `r = 0`.

**Consequences, over `ℝ`.** `charpoly_real`: the characteristic polynomial of the real `B₂(167)` is
`(X − 3)(X² + X − 1)Q_b`. With `OrbitThreshold.orbitB_roots`, its fifteen roots are simple: `3`, the golden pair and the twelve
placed roots of `Q_b`, so the chapter's counts are counts of eigenvalues: **4 orbit-b eigenvalues with `|λ| > 2` and 8 with
`|λ| < 2` (`orbitB_four_eight`), and the Krein signature `(8⁺, 7⁻)` (`krein_signature`).**

**Used by name.** `RH.Connect.BrandtCharpoly.charpoly_factor_annihilates_vendored`, `brandt167`; `Matrix.aeval_self_charpoly`;
`RH.ThesisCh4.orbitB_roots`.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

noncomputable section

namespace RH.ThesisCh4

open Polynomial Matrix RH.Connect.BrandtCharpoly

/-- The product `(X − 3)(X² + X − 1)Q_b` over `ℤ`, expanded. -/
def cpZ : ℤ[X] :=
  X ^ 15 - 4 * X ^ 14 - 17 * X ^ 13 + 78 * X ^ 12 + 99 * X ^ 11 - 578 * X ^ 10 - 212 * X ^ 9 + 2066 * X ^ 8 + 10 * X ^ 7
    - 3778 * X ^ 6 + 550 * X ^ 5 + 3351 * X ^ 4 - 710 * X ^ 3 - 1113 * X ^ 2 + 324 * X + 27

/-- The thesis's `Q_b` over `ℤ`. -/
def qbZ : ℤ[X] :=
  X ^ 12 - 2 * X ^ 11 - 17 * X ^ 10 + 33 * X ^ 9 + 103 * X ^ 8 - 189 * X ^ 7 - 277 * X ^ 6 + 447 * X ^ 5
    + 363 * X ^ 4 - 433 * X ^ 3 - 205 * X ^ 2 + 120 * X + 9

theorem cpZ_factor : cpZ = (X - 3) * (X ^ 2 + X - 1) * qbZ := by
  unfold cpZ qbZ
  ring

theorem cpZ_natDegree : cpZ.natDegree = 15 := by
  unfold cpZ
  compute_degree!

theorem cpZ_monic : cpZ.Monic := by
  unfold cpZ
  monicity!

/-- `p(B) = 0`, written out in powers of `B`. -/
theorem aeval_cpZ : aeval brandt167 cpZ = 0 := by
  simp only [cpZ, map_add, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
  decide +kernel

/-- The Krylov matrix of `e₄`: column `j` is `Bʲ e₄`. -/
def krylov : Matrix (Fin 15) (Fin 15) ℤ := !![0, 0, 0, 2, 2, 20, 28, 176, 306, 1528, 3094, 13354, 30178, 117756, 288068; 0, 0, 1, 0, 9, 4, 74, 65, 611, 783, 5130, 8412, 43789, 85156, 378970; 0, 0, 0, 1, 1, 13, 18, 134, 228, 1284, 2524, 11941, 26099, 109516, 259150; 0, 1, 0, 6, 1, 41, 19, 301, 249, 2318, 2794, 18494, 28879, 151698, 284470; 1, 0, 3, 0, 17, 6, 116, 88, 860, 995, 6699, 10206, 53999, 99585, 446631; 0, 1, 0, 6, 1, 41, 20, 301, 266, 2317, 2977, 18480, 30521, 151574, 297906; 0, 0, 2, 1, 15, 9, 111, 96, 847, 1016, 6665, 10261, 53910, 99729, 446398; 0, 0, 1, 3, 7, 29, 57, 245, 501, 2030, 4490, 16936, 40329, 143126, 361769; 0, 1, 0, 5, 4, 34, 49, 258, 480, 2064, 4435, 17025, 40185, 143359, 361392; 0, 0, 0, 1, 1, 11, 21, 109, 271, 1057, 2959, 10115, 29904, 95697, 289878; 0, 0, 1, 0, 9, 5, 74, 82, 610, 966, 5116, 10054, 43665, 98592, 378134; 0, 0, 0, 0, 3, 3, 39, 54, 402, 684, 3852, 7572, 35823, 78297, 328548; 0, 0, 0, 0, 1, 3, 17, 55, 219, 709, 2475, 7909, 25933, 81770, 259237; 0, 0, 1, 1, 10, 14, 85, 147, 703, 1410, 5836, 13043, 49031, 118681, 417348; 0, 0, 0, 2, 3, 22, 41, 200, 429, 1742, 4118, 15070, 38167, 130863, 348136]

/-- The adjugate of `krylov`. -/
def krylovAdj : Matrix (Fin 15) (Fin 15) ℤ := !![-128974901616, -86259805632, 160212819888, 40518659808, 38625662592, -61733469600, 64482511104, 39530077488, 21214809792, -252566039088, -355434925824, 196984532448, 150462998928, 157322643984, 15561222336; -2600036166816, -111755221776, 2119538371104, 2307654274464, 0, -2988899930016, 354454298352, 965511379008, 719871318144, -339007694256, -3444108793488, 1212169589136, 534895099200, 1881444039552, -612386737776; 4193507267136, 2078909498160, -5392158875136, -747944432928, 0, 3576101946912, -465782396112, -3228699250656, -2828157513984, 501651889200, 7878351914928, -3618096421104, -980130878496, -5758371707616, 4792793396688; 9498113531280, 355269370896, -7831100203344, -7581587371776, 0, 11823614079552, -1546263482544, -5189432809968, -4242026707776, 2243928585888, 11757624466896, -4873794306480, -2247873634512, -3830934062736, 1666519742448; -11008934830080, -6205970304864, 15010396784064, 261312537024, 0, -10244956759488, 715452613920, 10710508963968, 9983644222464, -19508224032, -20208392104032, 9895411281888, 1886821402752, 14272948217088, -15054651200160; -14028834631680, -1364510901600, 13159005761088, 7527134755008, 0, -17477128772928, 1969030936224, 11038535418240, 9949994017920, -3655475363232, -17353977090912, 8388772916832, 3263703518592, 3741890701824, -5161197504672; 10357998685056, 5730082386336, -14029154251200, -45027119808, 0, 10291487545152, -560471133024, -10840210280064, -10246460425344, 4408325856, 18390396787488, -9284898062880, -1753758407808, -12159326627712, 14151358365408; 9172424733120, 1105857393696, -9225559981440, -3410399070144, 0, 11385067472064, -1144644377184, -8528356102464, -7974668401920, 2522726106912, 11342677569696, -5854785700896, -2129286709440, -1630890106560, 4371959398752; -4895633628864, -2401382570400, 6404461924608, 114401377728, 0, -5158362470976, 280195663968, 5300773866432, 5043961093248, -221176451232, -8202797447328, 4229813716128, 896161071168, 4743014823360, -6136794604512; -2853768788640, -351873805536, 2971846389600, 783578416896, 0, -3536389321344, 333984293280, 2889197799840, 2752810904448, -822621210048, -3511114488288, 1866429059616, 669533524704, 305821907424, -1498138149024; 1247792838336, 506055439296, -1563312047616, -59251471488, 0, 1379600221824, -83156901696, -1378446854400, -1320348750336, 133395958080, 1948429162944, -1021668842304, -249561886464, -909723944448, 1371101535936; 409626472464, 48972439296, -434221836048, -88776189216, 0, 507362857056, -46446561216, -434587587984, -418586667840, 122453209296, 500848691904, -270089756640, -97347623472, -22340420784, 223239379968; -159809474880, -52353206928, 192747278592, 10546731360, 0, -182931537888, 12250081008, 178849018656, 172384806528, -26107112592, -233831174544, 124202515536, 34233018336, 82835200800, -153134373744; -21795770304, -2495555568, 23327777088, 3936908448, 0, -26995703328, 2434055184, 23777040672, 23058794880, -6695772336, -26493193584, 14397167664, 5239963872, 343598112, -12045222288; 7971655824, 2119197168, -9338064912, -624013632, 0, 9345435264, -678343248, -9000739440, -8721421632, 1657744704, 11064380976, -5933808144, -1791109584, -2826152208, 6761150352]

def e4 : Fin 15 → ℤ := ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem krylov_col : ∀ j : Fin 15, (fun i => krylov i j) = brandt167 ^ (j : ℕ) *ᵥ e4 := by decide +kernel

theorem krylov_left_inv : krylovAdj * krylov = (38625662592 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) := by decide +kernel

/-- A polynomial of degree below 15 acting on `e₄` is `krylov` applied to its coefficients. -/
theorem aeval_e4 (r : ℤ[X]) (hr : r.natDegree < 15) :
    aeval brandt167 r *ᵥ e4 = krylov *ᵥ fun j => r.coeff j := by
  rw [aeval_eq_sum_range' hr]
  have h1 : (∑ j ∈ Finset.range 15, r.coeff j • brandt167 ^ j) *ᵥ e4
      = ∑ j ∈ Finset.range 15, r.coeff j • (brandt167 ^ j *ᵥ e4) := by
    induction (Finset.range 15) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih, Matrix.smul_mulVec]
  rw [h1, Finset.sum_range (fun j => r.coeff j • (brandt167 ^ j *ᵥ e4))]
  simp only [← krylov_col]
  ext i
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem cyclic_injective (c : Fin 15 → ℤ) (h : krylov *ᵥ c = 0) : c = 0 := by
  have h2 := congrArg (fun w => krylovAdj *ᵥ w) h
  simp only [Matrix.mulVec_mulVec, krylov_left_inv, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
  funext i
  have := congrFun h2 i
  simp at this
  exact this

/-- **The characteristic polynomial of `B₂(167)` is `(T − 3)(T² + T − 1)Q_b(T)`.** -/
theorem charpoly_eq : brandt167.charpoly = cpZ := by
  set r := brandt167.charpoly - cpZ with hr
  have hmon := Matrix.charpoly_monic brandt167
  have hdeg : brandt167.charpoly.natDegree = 15 := by
    rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hrdeg : r.natDegree < 15 := by
    by_cases h0 : r = 0
    · rw [h0]; simp
    · have := Polynomial.degree_sub_lt (p := brandt167.charpoly) (q := cpZ)
        (by rw [Polynomial.degree_eq_natDegree hmon.ne_zero, Polynomial.degree_eq_natDegree cpZ_monic.ne_zero,
          hdeg, cpZ_natDegree]) hmon.ne_zero (by rw [hmon.leadingCoeff, cpZ_monic.leadingCoeff])
      rw [← hr, Polynomial.degree_eq_natDegree h0, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg] at this
      exact_mod_cast this
  have haev : aeval brandt167 r = 0 := by
    rw [hr, map_sub, Matrix.aeval_self_charpoly, aeval_cpZ, sub_zero]
  have hc := cyclic_injective (fun j => r.coeff j) (by rw [← aeval_e4 r hrdeg, haev, Matrix.zero_mulVec])
  have hr0 : r = 0 := by
    ext n
    by_cases hn : n < 15
    · simpa using congrFun hc ⟨n, hn⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  exact sub_eq_zero.1 hr0

/-! ## Over `ℝ`: the spectrum, counted -/

theorem qbZ_map : qbZ.map (Int.castRingHom ℝ) = qb := by
  simp [qbZ, qb]

/-- **The characteristic polynomial of the real `B₂(167)` is `(X − 3)(X² + X − 1)Q_b`.** -/
theorem charpoly_real : BR.charpoly = (X - C 3) * (X ^ 2 + X - 1) * qb := by
  have : BR = brandt167.map (Int.castRingHom ℝ) := rfl
  rw [this, Matrix.charpoly_map, charpoly_eq, cpZ_factor, ← qbZ_map]
  simp [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add]
  left; left; exact (map_ofNat C 3).symm

/-- The golden roots `(−1 ± √5)/2`. -/
def gp : ℝ := (-1 + Real.sqrt 5) / 2
def gm : ℝ := (-1 - Real.sqrt 5) / 2

theorem golden_split : (X ^ 2 + X - 1 : ℝ[X]) = (X - C gp) * (X - C gm) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have e1 : gp + gm = -1 := by unfold gp gm; ring
  have e2 : gp * gm = -1 := by unfold gp gm; nlinarith
  have : (X - C gp) * (X - C gm) = X ^ 2 - C (gp + gm) * X + C (gp * gm) := by
    simp only [map_add, map_mul]; ring
  rw [this, e1, e2]; simp; ring

theorem gp_pos : 0 < gp := by
  unfold gp
  have : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

theorem gm_neg : gm < 0 := by
  unfold gm
  have := Real.sqrt_nonneg 5
  linarith

/-- The roots of `Q_b` are the twelve placed roots, once each. -/
theorem qb_roots_eq : ∃ x : Fin 12 → ℝ, StrictMono x ∧ qb.roots = Finset.univ.val.map x ∧
    (∀ i : Fin 12, (i : ℕ) < 2 ∨ 10 ≤ (i : ℕ) → 2 < |x i|) ∧
    (∀ i : Fin 12, 2 ≤ (i : ℕ) → (i : ℕ) < 10 → |x i| < 2) ∧
    (∀ i : Fin 12, (i : ℕ) < 6 → x i < 0) ∧ (∀ i : Fin 12, 6 ≤ (i : ℕ) → 0 < x i) ∧ (∀ i, |x i| < 3) := by
  obtain ⟨x, hm, hr, hall, hout, hin, hneg, hpos, h3⟩ := orbitB_roots
  refine ⟨x, hm, ?_, hout, hin, hneg, hpos, h3⟩
  have hnd : (Finset.univ.val.map x).Nodup := Multiset.Nodup.map hm.injective Finset.univ.nodup
  have hle : Finset.univ.val.map x ≤ qb.roots := by
    refine (Multiset.le_iff_subset hnd).2 fun z hz => ?_
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact (mem_roots qb_ne_zero).2 (hr i)
  have hcard : qb.roots.card ≤ (Finset.univ.val.map x).card := by
    have h1 := card_roots' qb
    rw [qb_natDegree] at h1
    simpa using h1
  exact (Multiset.eq_of_le_of_card_le hle hcard).symm

/-- **The orbit-b split at the isogeny threshold, as eigenvalue counts**: four roots of `Q_b` with `|λ| > 2`, eight with
`|λ| < 2`, all simple. -/
theorem orbitB_four_eight :
    (qb.roots.filter fun t => 2 < |t|).card = 4 ∧ (qb.roots.filter fun t => |t| < 2).card = 8 ∧ qb.roots.Nodup := by
  obtain ⟨x, hm, hx, hout, hin, -, -, -⟩ := qb_roots_eq
  refine ⟨?_, ?_, ?_⟩
  · rw [hx, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]
    have : (Finset.univ.filter ((fun t => 2 < |t|) ∘ x)) = Finset.univ.filter (fun i : Fin 12 => (i : ℕ) < 2 ∨ 10 ≤ (i : ℕ)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
      constructor
      · intro h; by_contra hc; push_neg at hc; have := hin i hc.1 hc.2; linarith
      · exact hout i
    rw [this]; decide
  · rw [hx, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val, Finset.card_val]
    have : (Finset.univ.filter ((fun t => |t| < 2) ∘ x)) = Finset.univ.filter (fun i : Fin 12 => 2 ≤ (i : ℕ) ∧ (i : ℕ) < 10) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
      constructor
      · intro h; by_contra hc; have := hout i (by omega); linarith
      · intro h; exact hin i h.1 h.2
    rw [this]; decide
  · rw [hx]
    exact Multiset.Nodup.map hm.injective Finset.univ.nodup

/-- **The fifteen eigenvalues of `B₂(167)`, with multiplicity**: `3`, the golden pair and the twelve roots of `Q_b`. -/
theorem charpoly_roots : BR.charpoly.roots = {3, gp, gm} + qb.roots := by
  rw [charpoly_real, golden_split]
  have h1 : (X - C (3 : ℝ)) ≠ 0 := X_sub_C_ne_zero 3
  have h2 : (X - C gp) * (X - C gm) ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  rw [roots_mul (mul_ne_zero (mul_ne_zero h1 h2) qb_ne_zero), roots_mul (mul_ne_zero h1 h2), roots_mul h2,
    roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  rfl

/-- **The Krein signature `(8⁺, 7⁻)`**: eight positive eigenvalues and seven negative, with multiplicity, none zero. -/
theorem krein_signature :
    (BR.charpoly.roots.filter fun t => 0 < t).card = 8 ∧ (BR.charpoly.roots.filter fun t => t < 0).card = 7 := by
  obtain ⟨x, -, hx, -, -, hneg, hpos, -⟩ := qb_roots_eq
  have hp : (Finset.univ.filter ((fun t : ℝ => 0 < t) ∘ x)) = Finset.univ.filter (fun i : Fin 12 => 6 ≤ (i : ℕ)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
    constructor
    · intro h; by_contra hc; push_neg at hc; have := hneg i hc; linarith
    · exact hpos i
  have hn : (Finset.univ.filter ((fun t : ℝ => t < 0) ∘ x)) = Finset.univ.filter (fun i : Fin 12 => (i : ℕ) < 6) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp]
    constructor
    · intro h; by_contra hc; push_neg at hc; have := hpos i hc; linarith
    · exact hneg i
  have g1 := gp_pos
  have g2 := gm_neg
  rw [charpoly_roots, hx]
  refine ⟨?_, ?_⟩
  · rw [Multiset.filter_add, Multiset.card_add, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val,
      Finset.card_val, hp, show (Finset.univ.filter fun i : Fin 12 => 6 ≤ (i : ℕ)).card = 6 by decide]
    simp [Multiset.filter_cons, Multiset.filter_singleton, g1, not_lt.2 g2.le]
  · rw [Multiset.filter_add, Multiset.card_add, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val,
      Finset.card_val, hn, show (Finset.univ.filter fun i : Fin 12 => (i : ℕ) < 6).card = 6 by decide]
    simp [Multiset.filter_cons, Multiset.filter_singleton, g2, not_lt.2 g1.le]

end RH.ThesisCh4
