import Vendor.Whole.Dec27.GLnPolarized.CompactRoute

/-!
# The root of the `U(N)` network from purity

Tom, 2026-12-31: "GLN is right mine it", "modify my shit to match or use".

The `SU(2)` network, the supersingular curves, has the ratio `2√q/(q + 1)` at every level (`RH.FltInputs.ramanujan_every_level`), and one `SU(2)` link has it at the matched coupling (`RH.PastExtremal.link_is_network`). `CarryOver.lean` says what is behind `SU(N)`: the eigenforms on the definite `U(N)` over a CM field,
"whose root is open". constantterm/gln has the missing half: every irreducible geometric Galois representation is pure at every place, for every embedding of its coefficients (`FrobPure` below; from their `PureRepresentations` and `GeometricRepresentations`, accepted 2026-12-30). grh-compact, compiled in this tree, attaches the
representation to the eigenform and shows that the Hecke polynomial kills Frobenius.

* **`hecke_eq_charpoly`** (no hypothesis on purity): where Frobenius has `N` different eigenvalues the Hecke polynomial of the eigenform is its characteristic polynomial.
* **`unitary_root`**: so on `FrobPure` every Hecke root there has absolute value `q^{w/2}`, under every embedding: Ramanujan for the eigenform. **`hecke_eigenvalue_le`**: its first Hecke eigenvalue is at most `N q^{w/2}`.
* `uRatio N q = N q^{(N−1)/2}/(1 + q + … + q^{N−1})`, the bound over the value of the constant form at weight `N − 1`. `uRatio_two`: at `N = 2` it is `2√q/(q + 1)`. **`uRatio_lt_one`**: it is below one for `q > 1`, `N ≥ 2`, and it does not see the level.

**`FrobPure`** is their theorem read in this tree's frame, not a copy: theirs is `IsCompatible.pure` (`Challenge.lean`, line 24255), stated on Weil–Deligne representations at every place; at an unramified place prime to `ℓ` the monodromy is zero and it says what is written here. It is a hypothesis on the given representation. That grh-compact's
representation is irreducible and geometric in their sense is part of what the hypothesis asks.

**What it does not say.** It is about the network, whose sites are lattice classes. It is not about the lattice gauge theory with many links.
-/

set_option autoImplicit false

noncomputable section

open NumberField Filter Polynomial

namespace RH.GLnRoots

/-! ## A polynomial that kills a matrix with different eigenvalues -/

theorem eq_charpoly_of_kills {k n : Type} [Field k] [IsAlgClosed k] [Fintype n] {M : Matrix n n k} {Q : k[X]} (h0 : aeval M Q = 0) (hQ : Q.IsMonicOfDegree (Fintype.card n)) (hs : M.charpoly.roots.Nodup) :
    Q = M.charpoly := by
  have hm := M.charpoly_monic
  have h1 : M.charpoly ∣ Q := by
    rw [(IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic hm]
    exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hQ.2.ne_zero _).2 ((Multiset.le_iff_subset hs).2 fun x hx => (mem_roots hQ.2.ne_zero).2 (isRoot_of_isRoot_charpoly h0 (isRoot_of_mem_roots hx)))
  exact eq_of_monic_of_dvd_of_natDegree_le hm hQ.2 h1 (by rw [hQ.1, M.charpoly_natDegree_eq_dim])

/-! ## The eigenform -/

section unitary

variable {K : Type} [Field K] [EmbeddedNumberField K] [CMType K] [WeilData K] {ℓ : Nat.Primes} [ThePrime (ℓ : ℕ)] [PadicIso (ℓ : ℕ)] {N : ℕ} [NeZero N]

/-- **Purity of a Galois representation at the place `p`** (constantterm/gln, read in this frame): every eigenvalue of the geometric Frobenius has absolute value `q^{w/2}` under every embedding. -/
def FrobPure (r : GalRep (ℓ : ℕ) K (Fin N)) (p : FinPlace K) (w : ℤ) : Prop :=
  ∀ A : ClosurePlace, _root_.IsPlaceOver (K := K) A p → A.valuation (ℓ : Ω) = 1 → ∀ s, _root_.IsFrob A (FinPlace.q p) s⁻¹ →
    ∀ α, (r s).1.charpoly.IsRoot α → ∀ e : PadicAlgCl (ℓ : ℕ) →+* ℂ, ‖e α‖ ^ 2 = (FinPlace.q p : ℝ) ^ w

variable {P : _} {κ : _} {f : _} {r : GalRep (ℓ : ℕ) K (Fin N)} {p : FinPlace K}

/-- **The Hecke polynomial of the eigenform is the characteristic polynomial of Frobenius**, where Frobenius has different eigenvalues. -/
theorem hecke_eq_charpoly (hf : f ∈ (stdSpace ..).forms κ) (he : IsEigenform f P) (hr : Attached P r) (hlev : f ∈ levelSpace (rightRegular ℂ ..) (maxCompactAt (Fin N) p) 1) {hp Q}
    (hQ : HasHeckePolyAt f p hp Q) {A : ClosurePlace} (hA : _root_.IsPlaceOver (K := K) A p) (hℓ : A.valuation (ℓ : Ω) = 1) {s} (hs : _root_.IsFrob A (FinPlace.q p) s⁻¹)
    (hd : (r s).1.charpoly.roots.Nodup) : Q.map (PadicIso.ιℓ : ℂ ≃+* PadicAlgCl (ℓ : ℕ)).toRingHom = (r s).1.charpoly := by
  have h1 := ((((sphericalCompat_std (n := Fin N) p hf he).2 hr hlev A hA).2.2 hp Q hQ s hs).1 hℓ)
  have h2 := hQ.isMonicOfDegree he.1
  exact eq_charpoly_of_kills h1 ⟨by rw [natDegree_map, h2.1], h2.2.map _⟩ hd

/-- **The root of the `U(N)` network**: Ramanujan for the eigenform at such a place, under every embedding, from purity. -/
theorem unitary_root (hf : f ∈ (stdSpace ..).forms κ) (he : IsEigenform f P) (hr : Attached P r) (hlev : f ∈ levelSpace (rightRegular ℂ ..) (maxCompactAt (Fin N) p) 1) {hp Q}
    (hQ : HasHeckePolyAt f p hp Q) {A : ClosurePlace} (hA : _root_.IsPlaceOver (K := K) A p) (hℓ : A.valuation (ℓ : Ω) = 1) {s} (hs : _root_.IsFrob A (FinPlace.q p) s⁻¹)
    (hd : (r s).1.charpoly.roots.Nodup) {w : ℤ} (hw : FrobPure r p w) {x : ℂ} (hx : Q.IsRoot x) (τ : ℂ →+* ℂ) : ‖τ x‖ ^ 2 = (FinPlace.q p : ℝ) ^ w := by
  have h1 := hecke_eq_charpoly hf he hr hlev hQ hA hℓ hs hd
  have h2 : (r s).1.charpoly.IsRoot ((PadicIso.ιℓ : ℂ ≃+* PadicAlgCl (ℓ : ℕ)) x) := by rw [← h1]; exact hx.map (f := (PadicIso.ιℓ : ℂ ≃+* PadicAlgCl (ℓ : ℕ)).toRingHom)
  have h3 := hw A hA hℓ s hs _ h2 (τ.comp (PadicIso.ιℓ : ℂ ≃+* PadicAlgCl (ℓ : ℕ)).symm.toRingHom)
  rwa [show (τ.comp (PadicIso.ιℓ : ℂ ≃+* PadicAlgCl (ℓ : ℕ)).symm.toRingHom) ((PadicIso.ιℓ : ℂ ≃+* PadicAlgCl (ℓ : ℕ)) x) = τ x from congrArg τ (RingEquiv.symm_apply_apply _ x)] at h3

end unitary

/-! ## The first Hecke eigenvalue -/

/-- The sum of the roots of a Hecke polynomial is its first eigenvalue. -/
theorem sum_roots_heckePoly {q N : ℕ} (hN : 1 ≤ N) {t : ℕ → ℂ} (h : (heckePoly q N t).IsMonicOfDegree N) : (heckePoly q N t).roots.sum = t 1 := by
  have h1 := (IsAlgClosed.splits (heckePoly q N t)).nextCoeff_eq_neg_sum_roots_of_monic h.2
  have h2 : (heckePoly q N t).nextCoeff = -t 1 := by
    rw [nextCoeff_of_natDegree_pos (by rw [h.1]; omega), h.1, heckePoly, finsetSum_coeff, Finset.sum_eq_single 1]
    · simp
    · intro j hj hj1
      rw [coeff_C_mul, coeff_X_pow, if_neg, mul_zero]
      have := Finset.mem_range.1 hj; omega
    · intro hj; exact absurd (Finset.mem_range.2 (by omega)) hj
  rw [h2] at h1; exact neg_injective h1.symm

theorem norm_sum_roots_le {Q : ℂ[X]} {N : ℕ} (hQ : Q.natDegree = N) {B : ℝ} (h : ∀ x, Q.IsRoot x → ‖x‖ ≤ B) (hB : 0 ≤ B) : ‖Q.roots.sum‖ ≤ N * B := by
  have h1 : ∀ s : Multiset ℂ, (∀ x ∈ s, ‖x‖ ≤ B) → ‖s.sum‖ ≤ Multiset.card s * B := fun s => by
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.sum_cons, Multiset.card_cons]
      have h2 := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
      have h3 := hs a (Multiset.mem_cons_self a s)
      push_cast; linarith [norm_add_le a s.sum]
  refine (h1 _ fun x hx => h x (isRoot_of_mem_roots hx)).trans (mul_le_mul_of_nonneg_right ?_ hB)
  rw [← hQ]; exact_mod_cast card_roots' Q

section unitary

variable {K : Type} [Field K] [EmbeddedNumberField K] [CMType K] [WeilData K] {ℓ : Nat.Primes} [ThePrime (ℓ : ℕ)] [PadicIso (ℓ : ℕ)] {N : ℕ} [NeZero N]
  {P : _} {κ : _} {f : _} {r : GalRep (ℓ : ℕ) K (Fin N)} {p : FinPlace K}

/-- **The first Hecke eigenvalue of the eigenform is at most `N q^{w/2}`.** -/
theorem hecke_eigenvalue_le (hf : f ∈ (stdSpace ..).forms κ) (he : IsEigenform f P) (hr : Attached P r) (hlev : f ∈ levelSpace (rightRegular ℂ ..) (maxCompactAt (Fin N) p) 1) {hp Q}
    (hQ : HasHeckePolyAt f p hp Q) {A : ClosurePlace} (hA : _root_.IsPlaceOver (K := K) A p) (hℓ : A.valuation (ℓ : Ω) = 1) {s} (hs : _root_.IsFrob A (FinPlace.q p) s⁻¹)
    (hd : (r s).1.charpoly.roots.Nodup) {w : ℤ} (hw : FrobPure r p w) : ∃ a : ℂ, heckeSplit (rightRegular ℂ ..) hp 1 f = a • f ∧ ‖a‖ ≤ N * √((FinPlace.q p : ℝ) ^ w) := by
  have h2 := hQ.isMonicOfDegree he.1
  obtain ⟨t, h3, h4⟩ := hQ.2
  refine ⟨t 1, h4 1, ?_⟩
  rw [Fintype.card_fin] at h2 h3
  have h5 := sum_roots_heckePoly (t := t) (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) (h3 ▸ h2)
  rw [← h5, ← h3]
  refine norm_sum_roots_le h2.1 (fun x hx => Real.le_sqrt_of_sq_le (le_of_eq ?_)) (Real.sqrt_nonneg _)
  exact unitary_root hf he hr hlev hQ hA hℓ hs hd hw hx (RingHom.id ℂ)

end unitary

/-! ## The ratio of the `U(N)` network -/

/-- The bound over the value of the constant form, `1 + q + … + q^{N−1}`, at weight `N − 1`. -/
def uRatio (N : ℕ) (q : ℝ) : ℝ := N * √q ^ (N - 1) / ∑ i ∈ Finset.range N, q ^ i

/-- At `N = 2` it is the ratio of the supersingular network. -/
theorem uRatio_two (q : ℝ) : uRatio 2 q = 2 * √q / (q + 1) := by
  unfold uRatio
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [add_comm]

/-- **It is below one**, and it does not see the level. -/
theorem uRatio_lt_one {N : ℕ} (hN : 2 ≤ N) {q : ℝ} (hq : 1 < q) : uRatio N q < 1 := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  set r := √q with hr
  have hr1 : 1 < r := (Real.lt_sqrt zero_le_one).2 (by linarith)
  have hr2 : r ^ 2 = q := Real.sq_sqrt (by linarith)
  have hS : 0 < ∑ i ∈ Finset.range (M + 2), q ^ i := Finset.sum_pos (fun i _ => pow_pos (by linarith) i) ⟨0, by simp⟩
  have h1 : 2 * ∑ i ∈ Finset.range (M + 2), q ^ i = ∑ i ∈ Finset.range (M + 2), (q ^ i + q ^ (M + 2 - 1 - i)) := by
    rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun i => q ^ i) (M + 2), two_mul]
  have h2 : ∀ i ∈ Finset.range (M + 2), 2 * r ^ (M + 1) ≤ q ^ i + q ^ (M + 2 - 1 - i) := fun i hi => by
    have hi := Finset.mem_range.1 hi
    have e : r ^ (M + 1) = r ^ i * r ^ (M + 2 - 1 - i) := by rw [← pow_add]; congr 1; omega
    rw [← hr2, ← pow_mul, ← pow_mul, mul_comm 2 i, mul_comm 2 (M + 2 - 1 - i), pow_mul, pow_mul, e]
    nlinarith [sq_nonneg (r ^ i - r ^ (M + 2 - 1 - i))]
  have h3 : 2 * r ^ (M + 1) < q ^ 0 + q ^ (M + 2 - 1 - 0) := by
    have h4 : 1 < r ^ (M + 1) := one_lt_pow₀ hr1 (by omega)
    have e : q ^ (M + 2 - 1 - 0) = (r ^ (M + 1)) ^ 2 := by rw [← hr2, ← pow_mul, ← pow_mul]; congr 1; omega
    rw [e, pow_zero]; nlinarith [sq_pos_of_pos (sub_pos.2 h4)]
  have h5 := Finset.sum_lt_sum h2 ⟨0, by simp, h3⟩
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← h1] at h5
  unfold uRatio
  rw [div_lt_one hS]
  show ((M + 2 : ℕ) : ℝ) * r ^ (M + 1) < _
  linarith

/-- **On the bound of `hecke_eigenvalue_le` at weight `N − 1`, the first Hecke eigenvalue is at most `uRatio N q` times the value of the constant form**, and `uRatio N q < 1` does not see the level: a gap for the `U(N)` network. -/
theorem ratio_of_bound {N : ℕ} (hN : 2 ≤ N) {q : ℕ} (hq : 1 < q) {a : ℂ} (h : ‖a‖ ≤ N * √((q : ℝ) ^ ((N - 1 : ℕ) : ℤ))) : ‖a‖ ≤ uRatio N q * ∑ i ∈ Finset.range N, (q : ℝ) ^ i ∧ uRatio N q < 1 := by
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  refine ⟨h.trans (le_of_eq ?_), uRatio_lt_one hN hq'⟩
  have hS : (∑ i ∈ Finset.range N, (q : ℝ) ^ i) ≠ 0 := (Finset.sum_pos (fun i _ => pow_pos (by linarith) i) ⟨0, by simp; omega⟩).ne'
  rw [uRatio, div_mul_cancel₀ _ hS, zpow_natCast, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), mul_comm (1 / 2 : ℝ)]

end RH.GLnRoots

end

#print axioms RH.GLnRoots.hecke_eq_charpoly
#print axioms RH.GLnRoots.unitary_root
#print axioms RH.GLnRoots.hecke_eigenvalue_le
#print axioms RH.GLnRoots.uRatio_lt_one
#print axioms RH.GLnRoots.ratio_of_bound
