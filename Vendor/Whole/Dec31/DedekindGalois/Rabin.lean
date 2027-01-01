import Vendor.Whole.Dec31.DedekindGalois.ListPoly

/-!
# Irreducibility mod `p` from the Frobenius orbit of a root (Rabin's test), with the kernel's arithmetic

`irreducible_mod_of_frob`: a monic `f ∈ ℤ[X]` of degree `n > 0` is irreducible mod `p` if every root `y` of `f` in every
field of characteristic `p` has `y^{p^n} = y` and `y^{p^{n/q}} ≠ y` for every prime `q ∣ n`. Proof: an irreducible
factor `g` of `f mod p` of degree `d` has the root `y = root g` in `AdjoinRoot g`, a field with `p^d` elements, so
`y^{p^d} = y`; the Frobenius period of `y` divides `n` and `d` and is no proper divisor of `n`, so `n ∣ d ≤ n`, and `g`
is `f mod p` up to a unit. Then `irreducible_of_frob` gives `f` irreducible over `ℤ` (Mathlib's
`Monic.irreducible_of_irreducible_map`) and over `ℚ` (Gauss, `Monic.irreducible_iff_irreducible_map_fraction_map`).

The two hypotheses are read off `ListPoly`'s kernel computation: `chain_ev` (a chain `X^p, X^{p²}, …` modulo `f` and
`p`, each link checked by `decide`) and `frob_ne` (an inverse of `X^{p^m} − X` modulo `f`).
-/

set_option autoImplicit false

namespace RH.DedekindGalois

open Polynomial

/-- A chain of Frobenius powers: each list is the `p`-th power of the one before, modulo `f` and `p`. -/
def chainOK (p : ℕ) (t : List ℤ) : List ℤ → List (List ℤ) → Bool
  | _, [] => true
  | h, h' :: hs => eqz (powR p t h 64 p) h' && chainOK p t h' hs

theorem chain_ev {R : Type*} [CommRing R] (p : ℕ) [CharP R p] (t : List ℤ) (y : R) (hy : y ^ t.length = ev t y)
    (hp : p < 2 ^ 64) (hs : List (List ℤ)) :
    ∀ (h : List ℤ) (n : ℕ), chainOK p t h hs = true → ev h y = y ^ p ^ n →
      ∀ i (hi : i < hs.length), ev hs[i] y = y ^ p ^ (n + i + 1) := by
  induction hs with
  | nil => intro h n _ _ i hi; simp at hi
  | cons h' hs ih =>
    intro h n hc hh i hi
    simp only [chainOK, Bool.and_eq_true] at hc
    have h1 := frob_step p t y hy h h' n hp hh hc.1
    cases i with
    | zero => simpa using h1
    | succ i =>
      have := ih h' (n + 1) hc.2 h1 i (by simpa using hi)
      simp only [List.getElem_cons_succ]
      rw [this]; congr 2; omega

theorem iterate_pow_eq {K : Type*} [Monoid K] (p : ℕ) (y : K) (m : ℕ) : (fun x : K => x ^ p)^[m] y = y ^ p ^ m := by
  induction m generalizing y with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply, ih, ← pow_mul, pow_succ, mul_comm]

theorem exists_primeFactor_dvd_div {m n : ℕ} (hmn : m ∣ n) (hne : m ≠ n) (hn : 0 < n) :
    ∃ q ∈ n.primeFactors, m ∣ n / q := by
  obtain ⟨k, rfl⟩ := hmn
  have hk1 : k ≠ 1 := by rintro rfl; simp at hne
  have hk0 : k ≠ 0 := by rintro rfl; simp at hn
  refine ⟨k.minFac, ?_, ?_⟩
  · rw [Nat.mem_primeFactors]
    exact ⟨Nat.minFac_prime hk1, Dvd.dvd.mul_left (Nat.minFac_dvd k) m, hn.ne'⟩
  · rw [Nat.mul_div_assoc _ (Nat.minFac_dvd k)]
    exact Dvd.intro _ rfl

/-- **Rabin's test**: the Frobenius orbit of every root has length `n`, so `f mod p` is irreducible. -/
theorem irreducible_mod_of_frob (p : ℕ) [hp : Fact p.Prime] (f : ℤ[X]) (hf : f.Monic) (n : ℕ)
    (hdeg : f.natDegree = n) (hn : 0 < n)
    (h : ∀ (K : Type) [Field K] [CharP K p] (y : K), aeval y f = 0 →
      y ^ p ^ n = y ∧ ∀ q ∈ n.primeFactors, y ^ p ^ (n / q) ≠ y) :
    Irreducible (f.map (Int.castRingHom (ZMod p))) := by
  set F := f.map (Int.castRingHom (ZMod p)) with hFdef
  have hFm : F.Monic := hf.map _
  have hFdeg : F.natDegree = n := by rw [hFdef, hf.natDegree_map, hdeg]
  have hF0 : F ≠ 0 := hFm.ne_zero
  have hFu : ¬IsUnit F := by
    intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨g, hg, hgF⟩ := WfDvdMonoid.exists_irreducible_factor hFu hF0
  have : Fact (Irreducible g) := ⟨hg⟩
  let K := AdjoinRoot g
  have hg0 : g ≠ 0 := hg.ne_zero
  let pb := AdjoinRoot.powerBasis hg0
  have : Module.Finite (ZMod p) K := pb.finite
  have : Finite K := Module.finite_of_finite (ZMod p)
  let : Fintype K := Fintype.ofFinite K
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  set y : K := AdjoinRoot.root g
  have hyF : aeval y f = 0 := by
    have e : aeval y f = aeval y F := by
      rw [hFdef, show Int.castRingHom (ZMod p) = algebraMap ℤ (ZMod p) from rfl, aeval_map_algebraMap]
    rw [e, AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
    exact hgF
  obtain ⟨hyn, hyq⟩ := h K y hyF
  set d := g.natDegree
  have hcard : Fintype.card K = p ^ d := by
    rw [Module.card_fintype pb.basis, ZMod.card, Fintype.card_fin]
    rfl
  have hyd : y ^ p ^ d = y := by rw [← hcard]; exact FiniteField.pow_card y
  have hd0 : 0 < d := Irreducible.natDegree_pos hg
  have hdn : d ≤ n := hFdeg ▸ natDegree_le_of_dvd hgF hF0
  let φ : K → K := fun x => x ^ p
  have per : ∀ m, Function.IsPeriodicPt φ m y ↔ y ^ p ^ m = y := by
    intro m
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, φ, iterate_pow_eq]
  have hPn : Function.IsPeriodicPt φ n y := (per n).2 hyn
  have hPd : Function.IsPeriodicPt φ d y := (per d).2 hyd
  have hmn : Function.minimalPeriod φ y = n := by
    by_contra hne
    obtain ⟨q, hq, hdvd⟩ := exists_primeFactor_dvd_div hPn.minimalPeriod_dvd hne hn
    apply hyq q hq
    rw [← per]
    obtain ⟨c, hc⟩ := hdvd
    rw [hc]
    exact (Function.isPeriodicPt_minimalPeriod φ y).mul_const c
  have hnd : n ∣ d := hmn ▸ hPd.minimalPeriod_dvd
  have hdn' : d = n := le_antisymm hdn (Nat.le_of_dvd hd0 hnd)
  obtain ⟨u, hu⟩ := hgF
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact hF0 hu
  have hud : u.natDegree = 0 := by
    have := congrArg natDegree hu
    rw [natDegree_mul hg0 hu0] at this
    omega
  rw [eq_C_of_natDegree_eq_zero hud] at hu
  have hc0 : u.coeff 0 ≠ 0 := by
    intro hc; rw [hc, C_0, mul_zero] at hu; exact hF0 hu
  rw [hu]
  exact (irreducible_mul_isUnit (isUnit_C.2 (Ne.isUnit hc0))).2 hg

/-- Irreducible mod `p` and monic, so irreducible over `ℤ` and over `ℚ`. -/
theorem irreducible_of_frob (p : ℕ) [Fact p.Prime] (f : ℤ[X]) (hf : f.Monic) (n : ℕ)
    (hdeg : f.natDegree = n) (hn : 0 < n)
    (h : ∀ (K : Type) [Field K] [CharP K p] (y : K), aeval y f = 0 →
      y ^ p ^ n = y ∧ ∀ q ∈ n.primeFactors, y ^ p ^ (n / q) ≠ y) :
    Irreducible f ∧ Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hZ := hf.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) f
    (irreducible_mod_of_frob p f hf n hdeg hn h)
  exact ⟨hZ, (hf.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hZ⟩

end RH.DedekindGalois
