import Vendor.Whole.Dec23.DeuringBridge.CMReductionSeven

/-!
# Supersingular exactly when the Hasse invariant vanishes, and the Hasse forms of the inert criteria

For a curve `W` over `𝔽_p`, `p` odd, `H_q` the Hasse invariant at `q` (the coefficient of `x^{q−1}` in `f^{(q−1)/2}`,
`f` the two-torsion polynomial):

* `hasseInvariant_map`: the Hasse invariant commutes with ring maps.
* `hasseInvariant_pow`: `H_{pⁿ} = H_pⁿ`, `n ≥ 1`. `f^{(p^{n+1}−1)/2} = g · (f^{(pⁿ−1)/2})ᵖ` with `g = f^{(p−1)/2}`, the
  `p`-th power is `expand p` over `𝔽_p`, and the coefficient of `x^{p^{n+1}−1}` only sees `g`'s coefficient at `p − 1`:
  `deg g ≤ 3(p−1)/2 < 2p − 1`.
* `hasse_eq_zero_of_noTorsion`: if `W` has no nonzero point of order `p` over any finite field of characteristic `p`, then
  `H_p = 0`. Otherwise `H_{p^{p−1}} = H_p^{p−1} = 1`, so `p ∣ #W(𝔽_{p^{p−1}})` (`RH.FreyStitch.natCard_points`) and Cauchy
  gives a point of order `p`.
* `hasse_eq_zero_iff_noTorsion`: with `RH.FreyStitch.noTorsion_of_hasse_eq_zero`, `H_p = 0` exactly when `W` has no point
  of order `p` over any finite field of characteristic `p`.
* `noTorsion_of_ratPointHom`: no `p`-torsion over an extension gives none below.
* `hasse_cm8`, `hasse_f8000`: at `q ≡ 5, 7 mod 8` the Hasse invariant of `y² = x³ + 4x² + 2x` (`j = 8000`) vanishes, in the
  record's form `[x^{q−1}] (x³ + 4x² + 2x)^{(q−1)/2} = 0`.
* `hasse_cm7`, `hasse_f3375`: where `−7` is not a square mod `q`, that of `y² = x³ − 35x − 98` (`j = −3375`) vanishes,
  `[x^{q−1}] (x³ − 35x − 98)^{(q−1)/2} = 0`.

Why it is here: it joins the record's Hasse invariant (`RH.FreyStitch`, the point counts of `natCard_points`) to
supersingularity over the closure (`DeuringEnd`, `DeuringFrobenius`), both ways, and gives the inert halves of the record's
criteria `RH.ClosedPolynomial.hasse_8000` and `hasse_3375`, which the coin formula `ssRootsTwo_eq_coins` takes.
-/

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve

namespace RH.OggShtuka

/-! ## 1. The Hasse invariant at `pⁿ` -/

/-- **The Hasse invariant commutes with ring maps.** -/
theorem hasseInvariant_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (W : WeierstrassCurve R) (q : ℕ) :
    (W.map f).hasseInvariant q = f (W.hasseInvariant q) := by
  have h : (W.map f).twoTorsionPolynomial = W.twoTorsionPolynomial.map f := by
    ext <;> simp only [WeierstrassCurve.twoTorsionPolynomial, Cubic.map, WeierstrassCurve.map_b₂,
      WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, map_mul, map_ofNat]
  rw [WeierstrassCurve.hasseInvariant, WeierstrassCurve.hasseInvariant, h, Cubic.map_toPoly, ← Polynomial.map_pow,
    Polynomial.coeff_map]

theorem natDegree_twoTorsion_le {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    W.twoTorsionPolynomial.toPoly.natDegree ≤ 3 := by
  simp only [Cubic.toPoly]
  compute_degree

/-- **`H_{p^{n+1}} = H_p^{n+1}`** for a curve over `𝔽_p`, `p` odd. -/
theorem hasseInvariant_pow_succ {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (W : WeierstrassCurve (ZMod p)) (n : ℕ) :
    W.hasseInvariant (p ^ (n + 1)) = W.hasseInvariant p ^ (n + 1) := by
  have hodd : p % 2 = 1 := (hp.out.eq_two_or_odd).resolve_left hp2
  have hp0 : 0 < p := hp.out.pos
  have hg : (W.twoTorsionPolynomial.toPoly ^ ((p - 1) / 2)).natDegree ≤ 3 * ((p - 1) / 2) :=
    natDegree_pow_le.trans ((Nat.mul_le_mul_left _ (natDegree_twoTorsion_le W)).trans_eq (mul_comm _ 3))
  induction n with
  | zero => simp
  | succ n ih =>
    have hexp : (p ^ (n + 2) - 1) / 2 = (p - 1) / 2 + p * ((p ^ (n + 1) - 1) / 2) := by
      obtain ⟨s, hs⟩ : Odd (p ^ (n + 1)) := (hp.out.odd_of_ne_two hp2).pow
      have hpn : p ^ (n + 2) = p * p ^ (n + 1) := by ring
      rw [hpn, hs]
      obtain ⟨P2, hP2⟩ : ∃ P2, P2 = p * s := ⟨_, rfl⟩
      have h1 : p * (2 * s + 1) = 2 * P2 + p := by rw [hP2]; ring
      have h2 : (2 * s + 1 - 1) / 2 = s := by omega
      rw [h1, h2, ← hP2]
      omega
    have hpow : p ≤ p ^ (n + 2) := Nat.le_self_pow (by omega) p
    rw [show n + 1 + 1 = n + 2 from rfl]
    simp only [WeierstrassCurve.hasseInvariant] at ih ⊢
    rw [hexp, pow_add, pow_mul', ← ZMod.expand_card, Polynomial.coeff_mul,
      Finset.sum_eq_single (p - 1, p ^ (n + 2) - p)]
    · have hmul : p ^ (n + 2) - p = p * (p ^ (n + 1) - 1) := by
        have : p ^ (n + 2) = p * p ^ (n + 1) := by ring
        rw [this, Nat.mul_sub_one]
      dsimp only
      rw [hmul, Polynomial.coeff_expand_mul' hp0, ih, ← pow_succ']
    · rintro ⟨j, k⟩ hjk hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hjk
      dsimp only
      rw [Polynomial.coeff_expand hp0]
      split_ifs with hk
      · have hj1 : p ∣ j + 1 := by
          have hsum : k + (j + 1) = p ^ (n + 2) := by omega
          have : p ∣ k + (j + 1) := by rw [hsum]; exact dvd_pow_self p (by omega)
          exact (Nat.dvd_add_right hk).mp this
        have hjne : j ≠ p - 1 := by
          intro hj
          apply hne
          rw [hj]
          congr 1
          omega
        have h2p : 2 * p ≤ j + 1 := by
          obtain ⟨c, hc⟩ := hj1
          rcases c with _ | _ | c
          · omega
          · exfalso; apply hjne; omega
          · nlinarith
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      · rw [mul_zero]
    · intro h
      exfalso
      apply h
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      dsimp only
      omega

/-- **`H_{pⁿ} = H_pⁿ`**, `n ≥ 1`. -/
theorem hasseInvariant_pow {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (W : WeierstrassCurve (ZMod p)) {n : ℕ}
    (hn : 1 ≤ n) : W.hasseInvariant (p ^ n) = W.hasseInvariant p ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact hasseInvariant_pow_succ hp2 W m

/-! ## 2. Supersingular exactly when the Hasse invariant vanishes -/

theorem isElliptic_map {K L : Type*} [Field K] [Field L] (f : K →+* L) (W : WeierstrassCurve K) [W.IsElliptic] :
    (W.map f).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]
  exact W.isUnit_Δ.map f

/-- **No `p`-torsion over every finite field gives Hasse invariant zero.** For `W` over `𝔽_p`, `p` odd: if `W ⊗ K` has
no nonzero point of order `p` for every finite field `K` over `𝔽_p`, then `H_p(W) = 0`. -/
theorem hasse_eq_zero_of_noTorsion {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (W : WeierstrassCurve (ZMod p))
    [W.IsElliptic]
    (h : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K],
      ∀ P : (W.map (algebraMap (ZMod p) K)).toAffine.Point, p • P = 0 → P = 0) :
    W.hasseInvariant p = 0 := by
  by_contra hH
  classical
  have hn : p - 1 ≠ 0 := by have := hp.out.two_le; omega
  let K := GaloisField p (p - 1)
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ (p - 1) := by
    rw [Fintype.card_eq_nat_card]
    exact GaloisField.card p (p - 1) hn
  have : (W.map (algebraMap (ZMod p) K)).IsElliptic := isElliptic_map _ W
  have hHK : (W.map (algebraMap (ZMod p) K)).hasseInvariant (Fintype.card K) = 1 := by
    rw [hcard, hasseInvariant_map, hasseInvariant_pow hp2 W (by omega), ZMod.pow_card_sub_one_eq_one hH, map_one]
  have hchar : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact hp2
  have hN := RH.FreyStitch.natCard_points hchar (W.map (algebraMap (ZMod p) K))
  rw [hHK, sub_self] at hN
  have hdvd : p ∣ Nat.card (W.map (algebraMap (ZMod p) K)).toAffine.Point := (CharP.cast_eq_zero_iff K p _).1 hN
  have : Finite (W.map (algebraMap (ZMod p) K)).toAffine.Point :=
    Finite.of_equiv _ (RH.FreyStitch.pointEquiv (W.map (algebraMap (ZMod p) K))).symm
  let _ := Fintype.ofFinite (W.map (algebraMap (ZMod p) K)).toAffine.Point
  obtain ⟨P, hP⟩ := exists_prime_addOrderOf_dvd_card (G := (W.map (algebraMap (ZMod p) K)).toAffine.Point) p
    (by rwa [← Nat.card_eq_fintype_card])
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [addOrderOf_zero] at hP
    exact hp.out.one_lt.ne' hP.symm
  have hpP : p • P = 0 := by
    have := addOrderOf_nsmul_eq_zero P
    rwa [hP] at this
  exact hP0 (h K P hpP)

/-- **Supersingular exactly when the Hasse invariant vanishes.** For `W` over `𝔽_p`, `p` odd: `H_p(W) = 0` exactly when
`W ⊗ K` has no nonzero point of order `p` for every finite field `K` over `𝔽_p`. -/
theorem hasse_eq_zero_iff_noTorsion {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (W : WeierstrassCurve (ZMod p))
    [W.IsElliptic] :
    W.hasseInvariant p = 0 ↔ ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Algebra (ZMod p) K],
      ∀ P : (W.map (algebraMap (ZMod p) K)).toAffine.Point, p • P = 0 → P = 0 := by
  refine ⟨fun hH K _ _ _ _ => ?_, hasse_eq_zero_of_noTorsion hp2 W⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  have : (W.map (algebraMap (ZMod p) K)).IsElliptic := isElliptic_map _ W
  obtain ⟨n, -, hn⟩ := FiniteField.card K p
  refine RH.FreyStitch.noTorsion_of_hasse_eq_zero hp2 _ ?_
  rw [hn, hasseInvariant_map, hasseInvariant_pow hp2 W (Nat.succ_le_of_lt n.pos), hH,
    zero_pow (by have := n.pos; omega), map_zero]

/-- **No `p`-torsion over an extension gives none below**: along any field map, the points embed. -/
theorem noTorsion_of_ratPointHom {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L] {p : ℕ}
    (f : K →+* L) (W : WeierstrassCurve K) (hL : ∀ P : (W.map f).toAffine.Point, p • P = 0 → P = 0) :
    ∀ P : W.toAffine.Point, p • P = 0 → P = 0 := by
  intro P hP
  apply WeierstrassCurve.ratPointMap_injective f
  have h0 := hL (WeierstrassCurve.ratPointHom f P) (by rw [← map_nsmul, hP, map_zero])
  rw [WeierstrassCurve.ratPointHom_apply] at h0
  rw [h0]
  rfl

/-! ## 3. The Hasse forms of the inert criteria -/

/-- **`j = 8000` at `q ≡ 5, 7 mod 8`: Hasse invariant zero.** -/
theorem hasse_cm8 {q : ℕ} [hq : Fact q.Prime] (hq8 : q % 8 = 5 ∨ q % 8 = 7) :
    (cm8 (ZMod q)).hasseInvariant q = 0 := by
  have hq2 : q ≠ 2 := by omega
  have : (cm8 (ZMod q)).IsElliptic := cm8_isElliptic hq2
  refine hasse_eq_zero_of_noTorsion hq2 _ fun K _ _ _ _ => ?_
  have hmap : (cm8 (ZMod q)).map (algebraMap (ZMod q) K) = cm8 K := by
    ext <;> simp only [cm8, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_ofNat]
  rw [hmap]
  classical
  have : CharP K q := charP_of_injective_algebraMap (algebraMap (ZMod q) K).injective q
  have : CharP (AlgebraicClosure K) q :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective q
  apply noTorsion_of_ratPointHom (algebraMap K (AlgebraicClosure K)) (cm8 K)
  have hmap' : (cm8 K).map (algebraMap K (AlgebraicClosure K)) = cm8 (AlgebraicClosure K) := by
    ext <;> simp only [cm8, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_ofNat]
  rw [hmap']
  exact cm8_supersingular hq8

/-- **`j = −3375` where `−7` is not a square mod `q`: Hasse invariant zero.** -/
theorem hasse_cm7 {q : ℕ} [hq : Fact q.Prime] (hq7 : ¬ IsSquare (-7 : ZMod q)) :
    (cm7 (ZMod q)).hasseInvariant q = 0 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hq7 ⟨1, rfl⟩
  have hq7' : q ≠ 7 := by
    rintro rfl
    exact hq7 ⟨0, by rw [mul_zero, neg_eq_zero]; exact_mod_cast ZMod.natCast_self 7⟩
  have : (cm7 (ZMod q)).IsElliptic := cm7_isElliptic hq2 hq7'
  refine hasse_eq_zero_of_noTorsion hq2 _ fun K _ _ _ _ => ?_
  have hmap : (cm7 (ZMod q)).map (algebraMap (ZMod q) K) = cm7 K := by
    ext <;> simp only [cm7, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_ofNat]
  rw [hmap]
  classical
  have : CharP K q := charP_of_injective_algebraMap (algebraMap (ZMod q) K).injective q
  have : CharP (AlgebraicClosure K) q :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective q
  apply noTorsion_of_ratPointHom (algebraMap K (AlgebraicClosure K)) (cm7 K)
  have hmap' : (cm7 K).map (algebraMap K (AlgebraicClosure K)) = cm7 (AlgebraicClosure K) := by
    ext <;> simp only [cm7, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg, map_ofNat]
  rw [hmap']
  exact cm7_supersingular hq7

/-- **The inert half of `hasse_8000`, in the record's form**: at a prime `q ≡ 5, 7 mod 8` the coefficient of `x^{q−1}` in
`(x³ + 4x² + 2x)^{(q−1)/2}` is zero mod `q`. -/
theorem hasse_f8000 {q : ℕ} [hq : Fact q.Prime] (hq8 : q % 8 = 5 ∨ q % 8 = 7) :
    ((X ^ 3 + 4 * X ^ 2 + 2 * X : (ZMod q)[X]) ^ ((q - 1) / 2)).coeff (q - 1) = 0 := by
  have hq2 : q ≠ 2 := by omega
  have h := hasse_cm8 hq8
  rw [WeierstrassCurve.hasseInvariant] at h
  have htt : (cm8 (ZMod q)).twoTorsionPolynomial.toPoly = C 4 * (X ^ 3 + 4 * X ^ 2 + 2 * X) := by
    simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, cm8, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, map_ofNat]
    ring
  rw [htt, mul_pow, ← C_pow, coeff_C_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (RH.FreyStitch.four_ne_zero_zmod hq2))

/-- **The inert half of `hasse_3375`, in the record's form**: at a prime `q` where `−7` is not a square, the coefficient of
`x^{q−1}` in `(x³ − 35x − 98)^{(q−1)/2}` is zero mod `q`. -/
theorem hasse_f3375 {q : ℕ} [hq : Fact q.Prime] (hq7 : ¬ IsSquare (-7 : ZMod q)) :
    ((X ^ 3 - 35 * X - 98 : (ZMod q)[X]) ^ ((q - 1) / 2)).coeff (q - 1) = 0 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact hq7 ⟨1, rfl⟩
  have h := hasse_cm7 hq7
  rw [WeierstrassCurve.hasseInvariant] at h
  have htt : (cm7 (ZMod q)).twoTorsionPolynomial.toPoly = C 4 * (X ^ 3 - 35 * X - 98) := by
    simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, cm7, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, map_ofNat]
    ring
  rw [htt, mul_pow, ← C_pow, coeff_C_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (RH.FreyStitch.four_ne_zero_zmod hq2))

end RH.OggShtuka
