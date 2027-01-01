import Vendor.Whole.Jan01.PrimeTuples.FamilyCover
import Vendor.Whole.Jan01.PrimeTuples.FrobeniusLift
import Vendor.Whole.Jan01.PrimeTuples.FrobeniusClasses
import Vendor.Whole.Jan01.PrimeTuples.GenusBound
import Vendor.Whole.Jan01.PrimeTuples.LineCover
import Vendor.Whole.Jan01.PrimeTuples.LineMonodromy
import Vendor.Whole.Jan01.PrimeTuples.TwistedWeil
import Vendor.Whole.Jan01.ChowlaMany.Many

/-!
# Prime `k`-tuples over `𝔽_q[t]` in every degree (Bary-Soroker, IMRN 2014)

Step 3b of `dag/plans/2027-01-01_prime_tuples_every_degree.md`. For a finite field `F` with `q` elements, `2 ≤ n < char F`
and distinct `h₁, …, h_m ∈ F[X]` of degree `< n`, the number `N` of monic `f` of degree `n` with every `f + hᵢ` irreducible
satisfies `|nᵐ N − qⁿ| ≤ C q^{n−1} √q`, `C = (m²n + 1)((n!)ᵐ + nᵐ + 1) + 10 m² n^{m+2}`
(`RH.PrimeTuples.prime_tuples_every_degree`).

Write `f = f_a + t`, `f_a = Xⁿ + Σ aᵢ X^{i+1}` (`RH.ChowlaAll.fam`): `N = Σ_a #{t : every f_a + hᵢ + t irreducible}`
(`primeTupleCount_eq`), one line `gᵢ = f_a + hᵢ` for each `a`.

* **Good lines.** Recentre at each `j`: `f_a + h_j = f_{a'} + h_j(0)` (`fam_add_eq`), shifts `hₗ − h_j`. Where ChowlaMany's
  `PhiMany` of the recentred shifts does not vanish at `a'`, `D(s) = disc(f_{a'} + s)` is separable and coprime to each
  `disc(f_{a'} + hₗ − h_j + s)` (`good_of_PhiMany`). Over `k̄`, `D = c ∏_{g'(ρ) = 0} (X + g(ρ))` (`discr_add_C_eq`), so the
  critical points are simple with distinct critical values (`nodup_criticalValues`), so every `g + c` has at least `n − 1`
  distinct roots (`morse_of_nodup`: a root of multiplicity `e` is a critical point of multiplicity `e − 1`); coprime
  discriminants give at most one inseparable block at each `c` (`centre_data`, `good_line`).
  On such a line the monodromy is `S_nᵐ` (`line_full`), so `|G| = (n!)ᵐ` and the class of `n`-cycles in every block has
  `((n − 1)!)ᵐ` elements (`card_cycleClass`); `frobenius_class_count`, the twisted Weil bound and the genus bound
  `2g ≤ (m²n + 1)|G|` with `badCount ≤ m²n` (`badCount_le`) give `|nᵐ A − q| ≤ (m²n + 1)((n!)ᵐ + nᵐ + 1) √q`
  (`line_bound`).
* **Bad lines.** At most `10 m² n² q^{n−2}` of them (Schwartz–Zippel, `RH.ChowlaMany.bad_card_le_many`, once per centre),
  each with `|nᵐ A − q| ≤ nᵐ q`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial RH.ChowlaAll

namespace RH.PrimeTuples

/-- The number of `c` with every `monicOf n c + hᵢ` irreducible: the prime `m`-tuples `f + h₁, …, f + h_m` of degree `n`. -/
def primeTupleCount (F : Type) [Field F] (n : ℕ) {m : ℕ} (h : Fin m → F[X]) : ℕ :=
  Nat.card {c : Fin n → F // ∀ i, Irreducible (monicOf n c + h i)}

end RH.PrimeTuples

namespace RH.PrimeTuples.Assembly

/-! ### Polynomials over a field -/

section Poly

variable {K : Type*} [Field K]

/-- A monic polynomial that is not separable has discriminant `0`. -/
theorem discr_eq_zero_of_not_separable {P : K[X]} (hm : P.Monic) (hs : ¬ P.Separable) : P.discr = 0 := by
  by_contra hd
  exact hs ((hm.isUnit_discr_iff_isCoprime_derivative).mp (isUnit_iff_ne_zero.mpr hd))

/-- A monic polynomial of degree `n ≥ 1` with `n ≠ 0` in `K` has nonzero derivative. -/
theorem derivative_ne_zero_of_monic {P : K[X]} {n : ℕ} (hm : P.Monic) (hdeg : P.natDegree = n) (hn : 1 ≤ n)
    (hn0 : (n : K) ≠ 0) : derivative P ≠ 0 := by
  intro h0
  have h1 : P.coeff n = 1 := by rw [← hdeg]; exact hm.coeff_natDegree
  have hc := congrArg (fun q => coeff q (n - 1)) h0
  rw [coeff_derivative, coeff_zero, Nat.sub_add_cancel hn, h1, one_mul, ← Nat.cast_add_one,
    Nat.sub_add_cancel hn] at hc
  exact hn0 hc

/-- `f_a + g` is monic of degree `n` when `deg g < n`. -/
theorem fam_add_monic {n : ℕ} (hn : 1 ≤ n) (a : Fin (n - 1) → K) {g : K[X]} (hg : g.natDegree < n) :
    (fam n a + g).Monic ∧ (fam n a + g).natDegree = n := by
  obtain ⟨hm, hdeg⟩ := fam_monic_natDegree hn a
  have hlt : g.degree < (fam n a).degree := by
    rw [degree_eq_natDegree hm.ne_zero, hdeg]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast hg)
  exact ⟨hm.add_of_left hlt, by rw [natDegree_add_eq_left_of_degree_lt hlt, hdeg]⟩

/-- Recentring: `f_a + g = f_{a'} + g(0)`, `a'ᵢ = aᵢ + g_{i+1}`. -/
theorem fam_add_eq {n : ℕ} (hn : 1 ≤ n) (a : Fin (n - 1) → K) {g : K[X]} (hg : g.natDegree < n) :
    fam n a + g = fam n (a + fun i : Fin (n - 1) => g.coeff ((i : ℕ) + 1)) + C (g.coeff 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : fam (m + 1) a = monicOf (m + 1) (Fin.cons 0 a : Fin (m + 1) → K) := by
    rw [monicOf_cons_eq, C_0, add_zero]
  rw [h1, RH.ChowlaMany.monicOf_add _ hg, ← monicOf_cons_eq]
  congr 1
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp
  · simp

/-- `(famGen + h)` at the point `a` is `f_a + h`. -/
theorem famGen_add_map (n : ℕ) (h : K[X]) (a : Fin (n - 1) → K) :
    (famGen n + h.map MvPolynomial.C).map (MvPolynomial.eval a) = fam n a + h := by
  have hC : (MvPolynomial.eval a).comp (MvPolynomial.C : K →+* MvPolynomial (Fin (n - 1)) K) = RingHom.id K := by
    ext x
    simp
  rw [Polynomial.map_add, famGen_map_eval, Polynomial.map_map, hC, Polynomial.map_id]

/-- `D_h` at the point `a`, moved to a field `L`, evaluated at `s`: `disc(f_a + h + s)`. -/
theorem Dspec_eval {L : Type*} [Field L] (ι : K →+* L) {n : ℕ} (hn : 1 ≤ n) {h : K[X]} (hd : h.natDegree < n)
    (a : Fin (n - 1) → K) (s : L) :
    (((Dgen n h).map (MvPolynomial.eval a)).map ι).eval s = discr ((fam n a + h).map ι + C s) := by
  rw [Polynomial.map_map, Dgen_map_eval hn hd, ← Polynomial.map_map, famGen_add_map]

/-- **Distinct critical values.** If `s ↦ disc(G + s)` is a separable polynomial, the critical points of `G` are simple and
its critical values distinct: `[G(ρ) : G'(ρ) = 0]`, with multiplicity, has no repetition. -/
theorem nodup_criticalValues [IsAlgClosed K] {G D : K[X]} (hG : G.Monic) (hn : 1 ≤ G.natDegree)
    (hG' : derivative G ≠ 0) (hD : D.Separable) (hDG : ∀ s, D.eval s = discr (G + C s)) :
    ((derivative G).roots.map (fun ρ => G.eval ρ)).Nodup := by
  classical
  obtain ⟨c, hc, hcs⟩ := discr_add_C_eq hG hn hG'
  set M : Multiset K := (derivative G).roots.map (fun ρ => -G.eval ρ) with hM
  have hDeq : D = C c * (M.map (fun b => X - C b)).prod := by
    refine Polynomial.funext fun s => ?_
    rw [hDG, hcs, eval_mul, eval_C, eval_multiset_prod, hM, Multiset.map_map, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun ρ _ => ?_
    simp [add_comm]
  have hnd := nodup_roots hD
  rw [hDeq, roots_C_mul _ hc, roots_multiset_prod_X_sub_C, hM] at hnd
  have he : (derivative G).roots.map (fun ρ => -G.eval ρ) =
      ((derivative G).roots.map (fun ρ => G.eval ρ)).map (fun x => -x) := by
    rw [Multiset.map_map]
    rfl
  rw [he] at hnd
  exact hnd.of_map _

open Classical in
/-- **Morse.** If the critical points of `G` are simple with distinct critical values, every `G + c` has at least
`deg G − 1` distinct roots: a root of multiplicity `e` is a critical point of multiplicity `≥ e − 1`, so `e ≤ 2`, and two
double roots would be two critical points with the critical value `−c`. -/
theorem morse_of_nodup [IsAlgClosed K] {G : K[X]} (hG : G.Monic) (hG' : derivative G ≠ 0)
    (hnd : ((derivative G).roots.map (fun ρ => G.eval ρ)).Nodup) (c : K) :
    G.natDegree ≤ (G + C c).roots.toFinset.card + 1 := by
  classical
  have hpos : 0 < G.natDegree := Nat.pos_of_ne_zero fun h0 => hG' (derivative_of_natDegree_zero h0)
  have hPm : (G + C c).Monic := hG.add_of_left (lt_of_le_of_lt degree_C_le (by
    rw [degree_eq_natDegree hG.ne_zero]; exact_mod_cast hpos))
  have hP0 : G + C c ≠ 0 := hPm.ne_zero
  set R := (G + C c).roots with hR
  have hcard : Multiset.card R = G.natDegree := by
    rw [hR, IsAlgClosed.card_roots_eq_natDegree, natDegree_add_C]
  have hle : R - R.dedup ≤ (derivative G).roots := by
    rw [Multiset.le_iff_count]
    intro β
    rw [Multiset.count_sub, Multiset.count_dedup]
    split_ifs with hβ
    · rw [hR, count_roots, count_roots]
      have hdvd := pow_sub_one_dvd_derivative_of_pow_dvd (pow_rootMultiplicity_dvd (G + C c) β)
      rw [derivative_add, derivative_C, add_zero] at hdvd
      exact (le_rootMultiplicity_iff hG').mpr hdvd
    · simp [Multiset.count_eq_zero.mpr hβ]
  have hval : ∀ β ∈ R - R.dedup, G.eval β = -c := by
    intro β hβ
    have hβR : β ∈ R := Multiset.mem_of_le (Multiset.sub_le_self _ _) hβ
    rw [hR, mem_roots hP0, IsRoot.def, eval_add, eval_C] at hβR
    linear_combination hβR
  have hnd2 : ((R - R.dedup).map (fun ρ => G.eval ρ)).Nodup :=
    Multiset.nodup_of_le (Multiset.map_le_map hle) hnd
  have h1 : Multiset.card (R - R.dedup) ≤ 1 := by
    have hcnt := Multiset.nodup_iff_count_le_one.mp hnd2 (-c)
    have : Multiset.count (-c) ((R - R.dedup).map (fun ρ => G.eval ρ)) = Multiset.card (R - R.dedup) := by
      rw [← Multiset.card_map (fun ρ => G.eval ρ) (R - R.dedup)]
      refine Multiset.count_eq_card.mpr fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
      exact (hval y hy).symm
    omega
  have h2 : Multiset.card (R - R.dedup) = Multiset.card R - Multiset.card R.dedup :=
    Multiset.card_sub (Multiset.dedup_le R)
  have h3 : Multiset.card R.dedup ≤ Multiset.card R := Multiset.card_le_card (Multiset.dedup_le R)
  rw [Multiset.card_toFinset]
  omega

end Poly

/-! ### On a line where the recentred `PhiMany` does not vanish -/

section GoodLine

variable {F : Type*} [Field F]

/-- Where `PhiMany` does not vanish, `D₀ = disc(f_a + s)` is separable and coprime to each `D_{hᵢ} = disc(f_a + hᵢ + s)`. -/
theorem good_of_PhiMany {n : ℕ} {k : ℕ} {h : Fin k → F[X]} (a : Fin (n - 1) → F)
    (ha : MvPolynomial.eval a (RH.ChowlaMany.PhiMany n h) ≠ 0) :
    ((Dgen n 0).map (MvPolynomial.eval a)).Separable ∧
      ∀ i, IsCoprime ((Dgen n 0).map (MvPolynomial.eval a)) ((Dgen n (h i)).map (MvPolynomial.eval a)) := by
  set φ := MvPolynomial.eval (R := F) a with hφ
  set G₀ := Dgen (F := F) n 0 with hG₀
  set D₀ := G₀.map φ with hD₀
  simp only [RH.ChowlaMany.PhiMany, map_mul, map_prod] at ha
  have hlc0 : φ G₀.leadingCoeff ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
  have hr00 : φ (resultant G₀ (derivative G₀)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
  have hprod := right_ne_zero_of_mul ha
  rw [Finset.prod_ne_zero_iff] at hprod
  have hlci : ∀ i, φ (Dgen n (h i)).leadingCoeff ≠ 0 := fun i =>
    left_ne_zero_of_mul (hprod i (Finset.mem_univ i))
  have hr0i : ∀ i, φ (resultant G₀ (Dgen n (h i))) ≠ 0 := fun i =>
    right_ne_zero_of_mul (hprod i (Finset.mem_univ i))
  have hnd0 : D₀.natDegree = G₀.natDegree := natDegree_map_of_leadingCoeff_ne_zero φ hlc0
  have hndi : ∀ i, ((Dgen n (h i)).map φ).natDegree = (Dgen n (h i)).natDegree := fun i =>
    natDegree_map_of_leadingCoeff_ne_zero φ (hlci i)
  have hD₀ne : D₀ ≠ 0 := by
    intro h0
    have : D₀.leadingCoeff = φ G₀.leadingCoeff := leadingCoeff_map_of_leadingCoeff_ne_zero φ hlc0
    rw [h0, leadingCoeff_zero] at this
    exact hlc0 this.symm
  refine ⟨?_, fun i => ?_⟩
  · have hder : derivative D₀ = (derivative G₀).map φ := derivative_map G₀ φ
    apply isCoprime_of_resultant_ne_zero hD₀ne (k := (derivative G₀).natDegree)
    · rw [hder]; exact natDegree_map_le
    · rw [hnd0, hder, resultant_map_map]; exact hr00
  · apply isCoprime_of_resultant_ne_zero hD₀ne le_rfl
    rw [hnd0, hndi i, hD₀, resultant_map_map]
    exact hr0i i

open Classical in
/-- **At the centre.** Where `PhiMany` of the shifts `shₗ` does not vanish at `a`, over `k̄`: every `f_a + c` has at least
`n − 1` distinct roots, and `f_a + c`, `f_a + shₗ + c` are never both inseparable. -/
theorem centre_data {n : ℕ} (hn : 2 ≤ n) (hn0 : (n : F) ≠ 0) (a : Fin (n - 1) → F) {k : ℕ}
    (sh : Fin k → F[X]) (hsh : ∀ l, (sh l).natDegree < n)
    (ha : MvPolynomial.eval a (RH.ChowlaMany.PhiMany n sh) ≠ 0) :
    (∀ c : AlgebraicClosure F,
      n ≤ ((fam n a).map (algebraMap F (AlgebraicClosure F)) + C c).roots.toFinset.card + 1) ∧
    (∀ l (c : AlgebraicClosure F), ((fam n a).map (algebraMap F (AlgebraicClosure F)) + C c).Separable ∨
      ((fam n a + sh l).map (algebraMap F (AlgebraicClosure F)) + C c).Separable) := by
  classical
  set ι := algebraMap F (AlgebraicClosure F) with hι
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hsep, hcop⟩ := good_of_PhiMany a ha
  obtain ⟨hfm, hfn⟩ := fam_monic_natDegree hn1 a
  set G := (fam n a).map ι with hG
  have hGm : G.Monic := hfm.map ι
  have hGn : G.natDegree = n := by rw [hG, hfm.natDegree_map, hfn]
  have hnK : (n : AlgebraicClosure F) ≠ 0 := by
    rw [← map_natCast ι n]
    exact (map_ne_zero ι).mpr hn0
  have hG' : derivative G ≠ 0 := derivative_ne_zero_of_monic hGm hGn hn1 hnK
  have hd0 : (0 : F[X]).natDegree < n := by rw [natDegree_zero]; omega
  have hD0 : ∀ s, (((Dgen n 0).map (MvPolynomial.eval a)).map ι).eval s = discr (G + C s) := by
    intro s
    rw [Dspec_eval ι hn1 hd0 a s, add_zero]
  have hnd := nodup_criticalValues hGm (by omega) hG' (hsep.map) hD0
  refine ⟨fun c => ?_, fun l c => ?_⟩
  · have := morse_of_nodup hGm hG' hnd c
    rwa [hGn] at this
  · by_contra hne
    rw [not_or] at hne
    obtain ⟨h1, h2⟩ := hne
    have hz1 : (((Dgen n 0).map (MvPolynomial.eval a)).map ι).eval c = 0 := by
      rw [hD0]
      exact discr_eq_zero_of_not_separable (monic_add_C_of_pos hGm (by omega) c) h1
    obtain ⟨hm', hn'⟩ := fam_add_monic hn1 a (hsh l)
    have hz2 : (((Dgen n (sh l)).map (MvPolynomial.eval a)).map ι).eval c = 0 := by
      rw [Dspec_eval ι hn1 (hsh l) a c]
      exact discr_eq_zero_of_not_separable
        (monic_add_C_of_pos (hm'.map ι) (by rw [hm'.natDegree_map, hn']; omega) c) h2
    have hc : IsCoprime (((Dgen n 0).map (MvPolynomial.eval a)).map ι)
        (((Dgen n (sh l)).map (MvPolynomial.eval a)).map ι) := (hcop l).map (mapRingHom ι)
    exact FrobeniusLift.not_isCoprime_of_common_root hz1 hz2 hc

open Classical in
/-- **A good line.** If at every centre `j` the recentred `PhiMany` does not vanish, the line `gᵢ = f_a + hᵢ` satisfies the
hypotheses of `line_full`: each `gᵢ + c` has at least `n − 1` distinct roots over `k̄`, and at each `c` at most one block is
inseparable. -/
theorem good_line {n m : ℕ} (hn : 2 ≤ n) (hn0 : (n : F) ≠ 0) (h : Fin (m + 1) → F[X])
    (hd : ∀ i, (h i).natDegree < n) (a : Fin (n - 1) → F)
    (hgood : ∀ j, MvPolynomial.eval (a + fun i : Fin (n - 1) => (h j).coeff ((i : ℕ) + 1))
      (RH.ChowlaMany.PhiMany n (fun l : Fin m => h (j.succAbove l) - h j)) ≠ 0) :
    (∀ i (c : AlgebraicClosure F),
      n ≤ ((fam n a + h i).map (algebraMap F (AlgebraicClosure F)) + C c).roots.toFinset.card + 1) ∧
    (∀ (c : AlgebraicClosure F) (i j : Fin (m + 1)), i ≠ j →
      ((fam n a + h i).map (algebraMap F (AlgebraicClosure F)) + C c).Separable ∨
        ((fam n a + h j).map (algebraMap F (AlgebraicClosure F)) + C c).Separable) := by
  set ι := algebraMap F (AlgebraicClosure F) with hι
  have hn1 : 1 ≤ n := by omega
  have hsh : ∀ j (l : Fin m), (h (j.succAbove l) - h j).natDegree < n := fun j l =>
    (natDegree_sub_le _ _).trans_lt (max_lt (hd _) (hd _))
  -- `f_a + h_j = f_{a'} + h_j(0)`
  have hj : ∀ j (c : AlgebraicClosure F), (fam n a + h j).map ι + C c =
      (fam n (a + fun i : Fin (n - 1) => (h j).coeff ((i : ℕ) + 1))).map ι + C (ι ((h j).coeff 0) + c) := by
    intro j c
    rw [fam_add_eq hn1 a (hd j), Polynomial.map_add, Polynomial.map_C, add_assoc, ← C_add]
  have hi : ∀ i j (c : AlgebraicClosure F), (fam n a + h i).map ι + C c =
      (fam n (a + fun i : Fin (n - 1) => (h j).coeff ((i : ℕ) + 1)) + (h i - h j)).map ι +
        C (ι ((h j).coeff 0) + c) := by
    intro i j c
    have e : fam n a + h i = fam n a + h j + (h i - h j) := by ring
    rw [e, fam_add_eq hn1 a (hd j), Polynomial.map_add, Polynomial.map_add, Polynomial.map_add,
      Polynomial.map_C, C_add]
    ring
  refine ⟨fun i c => ?_, fun c i j hij => ?_⟩
  · rw [hj i c]
    exact (centre_data hn hn0 _ _ (hsh i) (hgood i)).1 _
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
    rw [hj j c, hi (j.succAbove l) j c]
    exact ((centre_data hn hn0 _ _ (hsh j) (hgood j)).2 l _).symm

end GoodLine

/-! ### The branch points over `k`: `badCount ≤ m² n` -/

section Bad

variable {k : Type} [Field k] [Fintype k]

/-- A point `c ∈ k` where `∏ᵢ (gᵢ + c)` is inseparable is `−gᵢ(β)` with `gᵢ'(β) = 0` (GenusBound's `badSet`) or with
`(gᵢ − gⱼ)(β) = 0`, `i ≠ j`: at most `m (n − 1) + m (m − 1)(n − 1) ≤ m² n` of them. -/
theorem badCount_le {m n : ℕ} (hn : 1 ≤ n) (hp : n < ringChar k) (g : Fin m → k[X])
    (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hinj : Function.Injective g)
    (hdiff : ∀ i j, (g i - g j).natDegree < n) : badCount g ≤ m ^ 2 * n := by
  classical
  set ι := algebraMap k (Kbar k) with hι
  set p := ringChar k with hpdef
  have : CharP k p := ringChar.charP k
  have : CharP (Kbar k) p := charP_of_injective_algebraMap (algebraMap k (Kbar k)).injective p
  set T : Finset (Kbar k) := (Finset.univ : Finset (Fin m)).offDiag.biUnion fun q =>
    ((g q.1 - g q.2).map ι).roots.toFinset.image fun β => -((g q.1).map ι).eval β with hT
  have hmem : ∀ c : k, ¬ (∏ i, (g i + C c)).Separable → ι c ∈ GenusBound.badSet g ∪ T := by
    intro c hc
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    obtain ⟨hb, hT'⟩ := hnot
    apply hc
    rw [← Polynomial.separable_map ι]
    have hmap : (∏ i, (g i + C c)).map ι = ∏ i, ((g i).map ι + C (ι c)) := by
      rw [Polynomial.map_prod]
      exact Finset.prod_congr rfl fun i _ => by rw [Polynomial.map_add, Polynomial.map_C]
    rw [hmap]
    refine separable_prod (fun i j hij => ?_) (fun i => ?_)
    · show IsCoprime ((g i).map ι + C (ι c)) ((g j).map ι + C (ι c))
      rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := Kbar k) (K := Kbar k)]
      intro β
      by_contra hcon
      push Not at hcon
      obtain ⟨h1, h2⟩ := hcon
      simp only [coe_aeval_eq_eval, eval_add, eval_C] at h1 h2
      apply hT'
      rw [hT, Finset.mem_biUnion]
      refine ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩, ?_⟩
      rw [Finset.mem_image]
      refine ⟨β, ?_, by linear_combination -h1⟩
      rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero (sub_ne_zero.mpr (hinj.ne hij))), IsRoot.def,
        Polynomial.map_sub, eval_sub]
      linear_combination h1 - h2
    · by_contra hs
      exact hb (GenusBound.mem_badSet_of_not_separable g hn hg (p := p) (by omega) (ι c) i hs)
  have heach : ∀ q : Fin m × Fin m, (((g q.1 - g q.2).map ι).roots.toFinset.image
      fun β => -((g q.1).map ι).eval β).card ≤ n - 1 := fun q =>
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
  have hcardB := GenusBound.card_badSet_le g hg
  calc badCount g ≤ (GenusBound.badSet g ∪ T).card := by
        unfold badCount
        refine Finset.card_le_card_of_injOn ι (fun c hc => ?_) (fun x _ y _ hxy => ι.injective hxy)
        exact hmem c (Finset.mem_filter.mp hc).2
    _ ≤ (GenusBound.badSet g).card + T.card := Finset.card_union_le _ _
    _ ≤ m * (n - 1) + (m * m - m) * (n - 1) := add_le_add hcardB hcardT
    _ ≤ m ^ 2 * n := by
        rw [← add_mul, Nat.add_sub_cancel' (Nat.le_mul_self m), sq]
        exact Nat.mul_le_mul_left _ (Nat.sub_le n 1)

/-- `goodCount g ≤ q`. -/
theorem goodCount_le {m : ℕ} (g : Fin m → k[X]) : goodCount g ≤ Fintype.card k := by
  classical
  unfold goodCount
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])

end Bad

/-! ### The group `S_nᵐ` and its class of `n`-cycles -/

open Classical in
/-- The permutations of `Fin n` that are one `n`-cycle: `(n − 1)!` of them. -/
theorem card_fullCycles {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => π.IsCycle ∧ π.support = Finset.univ).card =
      (n - 1).factorial := by
  classical
  have h := Equiv.Perm.card_of_cycleType_singleton (α := Fin n) hn (by simp)
  rw [Fintype.card_fin, Nat.choose_self, mul_one] at h
  rw [← h]
  refine congrArg Finset.card (Finset.filter_congr fun π _ => ?_)
  constructor
  · rintro ⟨hc, hs⟩
    rw [hc.cycleType, hs, Finset.card_univ, Fintype.card_fin]
  · intro h1
    have hc : π.IsCycle := Equiv.Perm.card_cycleType_eq_one.mp (by rw [h1, Multiset.card_singleton])
    refine ⟨hc, ?_⟩
    apply Finset.eq_univ_of_card
    rw [← Equiv.Perm.sum_cycleType, h1, Multiset.sum_singleton, Fintype.card_fin]

section Group

variable {k : Type} [Field k] [Fintype k] {m n : ℕ} {g : Fin m → k[X]} {ρ : Fin m → Fin n → familyCover k g}
  (hρ : ∀ i, (familyFactor k g i).map (algebraMap (RatFunc (Kbar k)) (familyCover k g)) = ∏ a, (X - C (ρ i a)))
  (hρinj : Function.Injective (fun p : Fin m × Fin n => ρ p.1 p.2))

/-- A Galois element is determined by its action on the roots. -/
theorem blockHom_injective : Function.Injective (LineMonodromy.blockHom hρ hρinj) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  apply GenusBound.eq_one_of_forall_root g σ
  intro α hα
  obtain ⟨i, hi⟩ := GenusBound.exists_factor_root g hα
  obtain ⟨b, rfl⟩ := LineMonodromy.exists_eq_rho hρ i hi
  rw [LineMonodromy.blockHom_spec hρ hρinj σ i b, hσ]
  rfl

omit [Fintype k] in
theorem blockHom_surjective (hfull : ∀ π : Fin m → Equiv.Perm (Fin n),
      ∃ τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g, ∀ i a, τ (ρ i a) = ρ i (π i a)) :
    Function.Surjective (LineMonodromy.blockHom hρ hρinj) := by
  intro π
  obtain ⟨τ, hτ⟩ := hfull π
  refine ⟨τ, funext fun i => Equiv.ext fun a => ?_⟩
  apply LineMonodromy.rho_injective hρinj i
  rw [← LineMonodromy.blockHom_spec hρ hρinj τ i a, hτ]

omit [Fintype k] in
theorem mem_cycleClass_iff (τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) :
    τ ∈ cycleClass ρ ↔ ∀ i, (LineMonodromy.blockHom hρ hρinj τ i).IsCycle ∧
      (LineMonodromy.blockHom hρ hρinj τ i).support = Finset.univ := by
  simp only [cycleClass, Set.mem_ofPred_eq]
  constructor
  · intro hτ i
    obtain ⟨π, hπ, hc, hs⟩ := hτ i
    have : LineMonodromy.blockHom hρ hρinj τ i = π := Equiv.ext fun a =>
      LineMonodromy.rho_injective hρinj i (by rw [← LineMonodromy.blockHom_spec hρ hρinj τ i a, hπ])
    rw [this]
    exact ⟨hc, hs⟩
  · intro h i
    exact ⟨_, fun a => LineMonodromy.blockHom_spec hρ hρinj τ i a, (h i).1, (h i).2⟩

omit [Fintype k] in
open Classical in
/-- With `G = S_nᵐ` through the roots, the class of elements that are an `n`-cycle on every block has `((n − 1)!)ᵐ`
elements. -/
theorem card_cycleClass [Fintype (familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g)] (hn : 2 ≤ n)
    (hbij : Function.Bijective (LineMonodromy.blockHom hρ hρinj)) :
    (Finset.univ.filter fun τ => τ ∈ cycleClass ρ).card = ((n - 1).factorial) ^ m := by
  set e := Equiv.ofBijective _ hbij
  have he : ∀ f, LineMonodromy.blockHom hρ hρinj (e.symm f) = f := fun f => e.apply_symm_apply f
  have hmap : (Finset.univ.filter fun τ => τ ∈ cycleClass ρ).map e.toEmbedding =
      Fintype.piFinset fun _ : Fin m =>
        Finset.univ.filter fun π : Equiv.Perm (Fin n) => π.IsCycle ∧ π.support = Finset.univ := by
    ext f
    rw [Finset.mem_map_equiv, Finset.mem_filter, mem_cycleClass_iff hρ hρinj, he, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and, Finset.mem_filter]
  rw [← Finset.card_map e.toEmbedding, hmap, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, card_fullCycles hn]

end Group

/-! ### One line -/

open Classical in
/-- **One good line.** For distinct monic `gᵢ ∈ k[X]` of degree `n`, `2 ≤ n < char k`, with Morse blocks and one collision
at a time, `|nᵐ #{c : every gᵢ + c irreducible} − q| ≤ (m²n + 1)((n!)ᵐ + nᵐ + 1) √q`. -/
theorem line_bound {k : Type} [Field k] [Fintype k] {m n : ℕ} (hn : 2 ≤ n) (hp : n < ringChar k)
    (g : Fin m → k[X]) (hg : ∀ i, (g i).Monic ∧ (g i).natDegree = n) (hinj : Function.Injective g)
    (hdiff : ∀ i j, (g i - g j).natDegree < n)
    (hmorse : ∀ i (c : Kbar k), n ≤ ((g i).map (algebraMap k (Kbar k)) + C c).roots.toFinset.card + 1)
    (hone : ∀ (c : Kbar k) (i j : Fin m), i ≠ j →
      ((g i).map (algebraMap k (Kbar k)) + C c).Separable ∨ ((g j).map (algebraMap k (Kbar k)) + C c).Separable) :
    |(n : ℝ) ^ m * goodCount g - Fintype.card k| ≤
      (((m ^ 2 * n + 1) * (n.factorial ^ m + n ^ m + 1) : ℕ) : ℝ) * Real.sqrt (Fintype.card k) := by
  classical
  set p := ringChar k with hpdef
  have : CharP k p := ringChar.charP k
  have : CharP (Kbar k) p := charP_of_injective_algebraMap (algebraMap k (Kbar k)).injective p
  have hd : ∀ i, derivative (g i) ≠ 0 := fun i h0 =>
    GenusBound.derivative_ne_zero g (by omega) hg hp i (by rw [derivative_map, h0, Polynomial.map_zero])
  have := familyCover_isGalois g hg hd hinj
  have := familyCover_isCurveOver g
  have hfg := familyCover_fg g
  obtain ⟨ρ, hρ, hρinj⟩ := exists_roots g hg hd hinj
  have hfull := line_full hn g hg hinj hp hfg hmorse hone ρ hρ hρinj
  obtain ⟨ψ, hψF, hψ, hψρ⟩ := frobenius_lift g hg ρ hρ hρinj hfull
  have hψi : ψ.toRingHom.IsIntegral := hψF.isIntegral Fintype.card_ne_zero
  obtain ⟨hlow, hup⟩ := frobenius_class_count hn g hg hinj ρ hρ hρinj ψ hψi hψ hψρ
  have hweil := fun τ => twisted_weil g hfg ρ hρ ψ hψi hψF hψ hψρ τ
  have hgenus := genus_familyCover_le (by omega) g hg hinj hp hfg
  have hbad := badCount_le (by omega) hp g hg hinj hdiff
  have hbij : Function.Bijective (LineMonodromy.blockHom hρ hρinj) :=
    ⟨blockHom_injective hρ hρinj, blockHom_surjective hρ hρinj hfull⟩
  have hG : Fintype.card (familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g) = n.factorial ^ m := by
    rw [Fintype.card_of_bijective hbij, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_perm, Fintype.card_fin]
  have hfr : Module.finrank (RatFunc (Kbar k)) (familyCover k g) = n.factorial ^ m := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, hG]
  have hC := card_cycleClass hρ hρinj hn hbij
  rw [hG] at hlow hup
  rw [hfr] at hgenus
  -- the sum over the class
  set S := classCount ρ ψ hψi with hSdef
  set γ := AlgebraicCurve.genusFF (Kbar k) (familyCover k g) with hγ
  set q := Fintype.card k with hq
  set cC := Finset.univ.filter fun τ : familyCover k g ≃ₐ[RatFunc (Kbar k)] familyCover k g => τ ∈ cycleClass ρ
    with hcC
  have hS : (S : ℝ) = ∑ τ ∈ cC, (twistedCount ψ hψi τ : ℝ) := by
    rw [hSdef, classCount, Nat.cast_sum, hcC, Finset.sum_filter]
    refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs <;> simp
  set s := Real.sqrt (q : ℝ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have hSup : (S : ℝ) ≤ cC.card * ((q : ℝ) + 1 + 2 * γ * s) := by
    rw [hS]
    calc ∑ τ ∈ cC, (twistedCount ψ hψi τ : ℝ) ≤ ∑ _τ ∈ cC, ((q : ℝ) + 1 + 2 * γ * s) :=
          Finset.sum_le_sum fun τ _ => by have := (abs_le.mp (hweil τ)).2; linarith
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hSlow : (cC.card : ℝ) * ((q : ℝ) + 1 - 2 * γ * s) ≤ S := by
    rw [hS]
    calc (cC.card : ℝ) * ((q : ℝ) + 1 - 2 * γ * s) = ∑ _τ ∈ cC, ((q : ℝ) + 1 - 2 * γ * s) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ τ ∈ cC, (twistedCount ψ hψi τ : ℝ) :=
          Finset.sum_le_sum fun τ _ => by have := (abs_le.mp (hweil τ)).1; linarith
  -- the real numbers involved
  set A : ℝ := (goodCount g : ℝ) with hA
  set B : ℝ := (badCount g : ℝ) with hB
  set c : ℝ := (cC.card : ℝ) with hc
  set nm : ℝ := (n : ℝ) ^ m with hnm
  set N : ℝ := ((n.factorial : ℝ)) ^ m with hN
  set Kc : ℝ := (m : ℝ) ^ 2 * n + 1 with hKc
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
  have hgR : 2 * (γ : ℝ) ≤ Kc * N := by
    have := (Nat.cast_le (α := ℝ)).mpr hgenus
    push_cast at this
    exact this
  have hbR : B + 1 ≤ Kc := by
    have := (Nat.cast_le (α := ℝ)).mpr hbad
    push_cast at this
    rw [hB, hKc]
    linarith
  have hK1 : 1 ≤ Kc := by rw [hKc]; nlinarith [sq_nonneg (m : ℝ), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hnm0 : 0 ≤ nm := by positivity
  have hN0 : 0 ≤ N := by positivity
  have hA0 : 0 ≤ A := by positivity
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
  have hRHS : (((m ^ 2 * n + 1) * (n.factorial ^ m + n ^ m + 1) : ℕ) : ℝ) * Real.sqrt (Fintype.card k) =
      Kc * (N + nm + 1) * s := by
    rw [hKc, hN, hnm, hs, hq]
    push_cast
    ring
  rw [hRHS]
  exact goal

/-- Translating the variable does not change the number of zeros. -/
theorem card_filter_add_right {α : Type*} [AddGroup α] [Fintype α] (t : α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun a => P (a + t)).card = (Finset.univ.filter P).card :=
  Finset.card_equiv (Equiv.addRight t) fun a => by simp

/-- The count, line by line: `N = Σ_a #{t : every f_a + hᵢ + t irreducible}`. -/
theorem primeTupleCount_eq (F : Type) [Field F] [Fintype F] {n m : ℕ} (hn : 1 ≤ n) (h : Fin m → F[X]) :
    primeTupleCount F n h = ∑ a : Fin (n - 1) → F, goodCount (fun i => fam n a + h i) := by
  classical
  have h1 : (primeTupleCount F n h : ℤ) = ∑ c : Fin n → F,
      (fun f : F[X] => if ∀ i, Irreducible (f + h i) then (1 : ℤ) else 0) (monicOf n c) := by
    rw [primeTupleCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast
    rfl
  rw [sum_monicOf_eq hn (fun f : F[X] => if ∀ i, Irreducible (f + h i) then (1 : ℤ) else 0)] at h1
  have h2 : ∀ a : Fin (n - 1) → F, (∑ t : F, (if ∀ i, Irreducible (fam n a + C t + h i) then (1 : ℤ) else 0)) =
      (goodCount (fun i => fam n a + h i) : ℤ) := by
    intro a
    rw [goodCount, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    have e : ∀ i, fam n a + C t + h i = fam n a + h i + C t := fun i => add_right_comm _ _ _
    simp only [e]
  have h3 := h1.trans (Finset.sum_congr rfl fun a _ => h2 a)
  exact_mod_cast h3

end RH.PrimeTuples.Assembly

namespace RH.PrimeTuples

open Assembly

/-- **Prime `m`-tuples over `𝔽_q[t]` in every degree** (Bary-Soroker, IMRN 2014). For a finite field `F` with `q` elements,
`2 ≤ n < char F` and distinct `h₁, …, h_m ∈ F[X]` of degree `< n`, the number `N` of monic `f` of degree `n` with every
`f + hᵢ` irreducible satisfies `|nᵐ N − qⁿ| ≤ ((m²n + 1)((n!)ᵐ + nᵐ + 1) + 10 m² n^{m+2}) q^{n−1} √q`. -/
theorem prime_tuples_every_degree (F : Type) [Field F] [Fintype F] {n m : ℕ} (hn : 2 ≤ n)
    (hp : n < ringChar F) (h : Fin m → F[X]) (hinj : Function.Injective h) (hd : ∀ i, (h i).natDegree < n) :
    |(n : ℝ) ^ m * primeTupleCount F n h - (Fintype.card F : ℝ) ^ n| ≤
      (((m ^ 2 * n + 1) * (n.factorial ^ m + n ^ m + 1) + 10 * m ^ 2 * n ^ (m + 2) : ℕ) : ℝ) *
        (Fintype.card F : ℝ) ^ (n - 1) * Real.sqrt (Fintype.card F) := by
  classical
  have hn1 : 1 ≤ n := by omega
  set q := Fintype.card F with hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Fintype.card_pos
  have hs0 : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ Real.sqrt q := Real.one_le_sqrt.mpr hq1
  have hcardA : (Finset.univ : Finset (Fin (n - 1) → F)).card = q ^ (n - 1) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  -- no shifts
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h0 : primeTupleCount F n h = q ^ n := by
      rw [primeTupleCount, Nat.card_congr (Equiv.subtypeUnivEquiv fun c i => i.elim0), Nat.card_eq_fintype_card,
        Fintype.card_fun, Fintype.card_fin]
    rw [h0, pow_zero, one_mul, Nat.cast_pow, sub_self, abs_zero]
    positivity
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hn0 : (n : F) ≠ 0 := by
    rw [Ne, ringChar.spec]
    intro hdvd
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hF2 : ringChar F ≠ 2 := by omega
  -- the recentred bad-line polynomials
  set sh : Fin (m + 1) → Fin m → F[X] := fun j l => h (j.succAbove l) - h j with hsh
  set tl : Fin (m + 1) → Fin (n - 1) → F := fun j i => (h j).coeff ((i : ℕ) + 1) with htl
  set Φ : Fin (m + 1) → MvPolynomial (Fin (n - 1)) F := fun j => RH.ChowlaMany.PhiMany n (sh j) with hΦ
  have hshd : ∀ j l, (sh j l).natDegree < n := fun j l =>
    (natDegree_sub_le _ _).trans_lt (max_lt (hd _) (hd _))
  have hsh0 : ∀ j l, sh j l ≠ 0 := fun j l => sub_ne_zero.mpr (hinj.ne (Fin.succAbove_ne j l))
  have hΦ0 : ∀ j, Φ j ≠ 0 := fun j => RH.ChowlaMany.PhiMany_ne_zero hF2 hn (hsh0 j) (hshd j)
  set bad : Finset (Fin (n - 1) → F) :=
    Finset.univ.filter fun a => ∃ j, MvPolynomial.eval (a + tl j) (Φ j) = 0 with hbad
  have hbadcard : bad.card ≤ (m + 1) * (10 * (m + 1) * n ^ 2 * q ^ (n - 2)) := by
    calc bad.card ≤ (Finset.univ.biUnion fun j =>
          Finset.univ.filter fun a => MvPolynomial.eval (a + tl j) (Φ j) = 0).card := by
          apply Finset.card_le_card
          intro a ha
          obtain ⟨j, hj⟩ := (Finset.mem_filter.mp ha).2
          exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      _ ≤ ∑ j, (Finset.univ.filter fun a => MvPolynomial.eval (a + tl j) (Φ j) = 0).card :=
          Finset.card_biUnion_le
      _ = ∑ j, (Finset.univ.filter fun a => MvPolynomial.eval a (Φ j) = 0).card := by
          refine Finset.sum_congr rfl fun j _ => ?_
          exact card_filter_add_right (tl j) (fun a => MvPolynomial.eval a (Φ j) = 0)
      _ ≤ ∑ _j : Fin (m + 1), 10 * (m + 1) * n ^ 2 * q ^ (n - 2) :=
          Finset.sum_le_sum fun j _ => RH.ChowlaMany.bad_card_le_many hn (hshd j) (hΦ0 j)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- each line
  set X : ℝ := ((((m + 1) ^ 2 * n + 1) * (n.factorial ^ (m + 1) + n ^ (m + 1) + 1) : ℕ) : ℝ) * Real.sqrt q
    with hX
  have hX0 : 0 ≤ X := by positivity
  have hline : ∀ a : Fin (n - 1) → F,
      |(n : ℝ) ^ (m + 1) * goodCount (fun i => fam n a + h i) - q| ≤
        X + if a ∈ bad then (n : ℝ) ^ (m + 1) * q else 0 := by
    intro a
    by_cases ha : a ∈ bad
    · rw [if_pos ha]
      have hA : ((goodCount (fun i => fam n a + h i) : ℕ) : ℝ) ≤ q := by
        exact_mod_cast goodCount_le (fun i => fam n a + h i)
      have hA0 : (0 : ℝ) ≤ (goodCount (fun i => fam n a + h i) : ℕ) := Nat.cast_nonneg _
      have hnm1 : (1 : ℝ) ≤ (n : ℝ) ^ (m + 1) := one_le_pow₀ (by exact_mod_cast hn1)
      have hq0 : (0 : ℝ) ≤ q := by positivity
      have h1 : (n : ℝ) ^ (m + 1) * (goodCount (fun i => fam n a + h i) : ℕ) ≤ (n : ℝ) ^ (m + 1) * q :=
        mul_le_mul_of_nonneg_left hA (by positivity)
      have h2 : (q : ℝ) ≤ (n : ℝ) ^ (m + 1) * q := le_mul_of_one_le_left hq0 hnm1
      have h3 : (0 : ℝ) ≤ (n : ℝ) ^ (m + 1) * (goodCount (fun i => fam n a + h i) : ℕ) := by positivity
      rw [abs_sub_le_iff]
      constructor <;> linarith
    · rw [if_neg ha, add_zero]
      have hgood : ∀ j, MvPolynomial.eval (a + tl j) (Φ j) ≠ 0 := fun j hj =>
        ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj⟩)
      obtain ⟨hmorse, hone⟩ := good_line hn hn0 h hd a hgood
      exact line_bound hn hp (fun i => fam n a + h i) (fun i => fam_add_monic hn1 a (hd i))
        (fun i j hij => hinj (add_left_cancel hij))
        (fun i j => by
          show ((fam n a + h i) - (fam n a + h j)).natDegree < n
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
  have hbR : (bad.card : ℝ) ≤ ((m : ℝ) + 1) * (10 * ((m : ℝ) + 1) * (n : ℝ) ^ 2 * (q : ℝ) ^ (n - 2)) := by
    exact_mod_cast hbadcard
  rw [primeTupleCount_eq F hn1 h, Nat.cast_sum, Finset.mul_sum, hqn, ← Finset.sum_sub_distrib]
  calc |∑ a : Fin (n - 1) → F, ((n : ℝ) ^ (m + 1) * (goodCount (fun i => fam n a + h i) : ℕ) - q)|
      ≤ ∑ a : Fin (n - 1) → F, |(n : ℝ) ^ (m + 1) * (goodCount (fun i => fam n a + h i) : ℕ) - q| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin (n - 1) → F, (X + if a ∈ bad then (n : ℝ) ^ (m + 1) * q else 0) :=
        Finset.sum_le_sum fun a _ => hline a
    _ = (q : ℝ) ^ (n - 1) * X + bad.card * ((n : ℝ) ^ (m + 1) * q) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, hcardA, nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (q : ℝ) ^ (n - 1) * X + (((m : ℝ) + 1) * (10 * ((m : ℝ) + 1) * (n : ℝ) ^ 2 * (q : ℝ) ^ (n - 2))) *
          ((n : ℝ) ^ (m + 1) * q) := by
        gcongr
    _ = (q : ℝ) ^ (n - 1) * X + 10 * ((m : ℝ) + 1) ^ 2 * (n : ℝ) ^ (m + 1 + 2) * (q : ℝ) ^ (n - 1) := by
        rw [← hqq]
        ring
    _ ≤ (q : ℝ) ^ (n - 1) * X + 10 * ((m : ℝ) + 1) ^ 2 * (n : ℝ) ^ (m + 1 + 2) * (q : ℝ) ^ (n - 1) *
          Real.sqrt q := by
        exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hs1)
    _ = _ := by
        rw [hX]
        push_cast
        ring

end RH.PrimeTuples

#print axioms RH.PrimeTuples.prime_tuples_every_degree
