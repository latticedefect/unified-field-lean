module
-- PORT: Alpöge–Anonymous–Claude project-05, anonymised edition (Sutherland's release, `Arithmetic_part{6,7}of14`):
-- `src/P/M42112.lean`, readable `P/AbcPolynomialMethod/WittGroupRepresentations/SingleWittVector.lean`.
-- Apache-2.0; Lean proofs attributed to Levent Alpöge, an anonymous collaborator and Claude. Written by
-- intake/raw/plans_2026-12-25/alpoge_p05_port/tools/stage.py; the lines marked `-- PORT:` are the only changes.
public import AlpogeP05.P.M81871  -- PORT: their `P.M81871`
public import AlpogeZeros.PortShim  -- PORT: names of their pin missing at ours (Ports/AlpogeZeros/AlpogeZeros/PortShim.lean, imported, not copied)

@[expose] public section

namespace AlpogeP05  -- PORT: every name of this file is under `AlpogeP05` (the release codes are Ports/AlpogeZeros's too)

noncomputable section
namespace w357961.w560388.w846893.w769929
open MvPolynomial w548559.w582300

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def w984732 (v : v973332 dep) : v129527 A dep →ₐ[A] Polynomial A := aeval fun u => if u = v then Polynomial.X else 0

theorem w519672 (v : v973332 dep) (T : v129527 A dep) (s : ℕ) : (w984732 v T).coeff s = T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [w984732, aeval_C, coeff_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    simp [eq_comm]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, coeff_mul_X', w984732, aeval_X, ← w984732]
    by_cases hu : u = v
    · subst hu
      cases s with
      | zero => simp
      | succ s => simp [hP, Finsupp.single_add]
    · simp [hu]

def w622935 (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (l : ι) (i : ℕ) (τ : S) : w300491 p ι S := Pi.single l (w326395 p i τ)

theorem w062049 {S : Type} [CommRing S] (l l' : ι) (i j : ℕ) (τ : S) :
    (w622935 p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  unfold w622935
  by_cases h : l' = l
  · subst h
    simp [w109176]
  · simp [h]

theorem w947161 {S : Type} [CommRing S] [CharP S p] (l : ι) (i : ℕ) (τ : S) :
    p • w622935 p l i τ = w622935 p l (i + 1) (τ ^ p) := by
  funext l'
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  ext j
  cases j with
  | zero => simp [WittVector.mul_charP_coeff_zero, w062049]
  | succ j =>
    rw [WittVector.mul_charP_coeff_succ, w062049, w062049]
    simp [(Fact.out : p.Prime).ne_zero]

theorem w045327 (v : v973332 dep) (m : ℕ) (T : v129527 A dep) :
    ev A dep (w622935 p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) T = Polynomial.expand A m (w984732 v T) := by
  have : ev A dep (w622935 p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) =
      (Polynomial.expand A m).comp (w984732 v) := by
    refine algHom_ext fun u => ?_
    have hu : (u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) ↔ u = v := by
      rw [← Prod.ext_iff]
      exact Subtype.ext_iff.symm
    rw [w695311, w062049, AlgHom.comp_apply, w984732, aeval_X]
    simp only [hu]
    split_ifs <;> simp
  rw [this, AlgHom.comp_apply]

omit [DecidableEq ι] in
theorem w531735 {S : Type} [CommRing S] [Algebra A S] {T : v129527 A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : w300491 p ι S, ev A dep (x + y) T = ev A dep x T * ev A dep y T) (x : w300491 p ι S) (k : ℕ) :
    ev A dep (k • x) T = ev A dep x T ^ k := by
  induction k with
  | zero => rw [zero_smul, w413105, h0, map_one, pow_zero]
  | succ k ih => rw [succ_nsmul, h, ih, pow_succ]

theorem w420453 [CharP A p] {T : v129527 A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : w300491 p ι (Polynomial A), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (v : v973332 dep) (s : ℕ) :
    (ev A dep (w622935 p v.1.1 (v.1.2 + 1) (Polynomial.X ^ p : Polynomial A)) T).coeff (s * p) =
      T.coeff (Finsupp.single v s) ^ p := by
  have h1 := w045327 (p := p) v 1 T
  rw [pow_one, Polynomial.expand_one] at h1
  rw [← w947161, w531735 h0 h, h1, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos, w519672, frobenius_def]

theorem w563703 {S : Type} [CommRing S] [Algebra A S] (l : ι) (τ : S) (T : v129527 A dep) :
    ev A dep (w622935 p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  have : ev A dep (w622935 p l (dep l) τ) = ev A dep (0 : w300491 p ι S) := by
    refine algHom_ext fun u => ?_
    rw [w695311, w695311, w062049, ite_eq_right]
    · simp
    · rintro ⟨rfl, h⟩
      exact u.2.ne h
  rw [this, w413105]

end w357961.w560388.w846893.w769929

end  -- PORT: closes a section their file leaves open, before `end AlpogeP05`

end AlpogeP05  -- PORT: see the namespace line
