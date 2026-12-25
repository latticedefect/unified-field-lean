-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/Certificate/ZVArith.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
/-
Truncated list arithmetic in `ℤ` (length `50`) for certificate computations.

This module packages the shared list operations and coefficientwise lemmas used by both:
* `Dim24.Inequalities.Ineq2.GeOne.Ineq2Varphi` certificates, and
* `Dim24.Inequalities.VarphiNeg.GeOne` certificates.
-/
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)

import Mathlib.Data.List.GetD  -- PORT: was `public import Mathlib.Data.List.GetD`
import Mathlib.Data.List.OfFn  -- PORT: was `public import Mathlib.Data.List.OfFn`
import Mathlib.Algebra.BigOperators.Group.Finset.Basic  -- PORT: was `public import Mathlib.Algebra.BigOperators.Group.Finset.Basic`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
# Truncated list arithmetic in `ℤ`

This file defines list operations on length `NVarphi` (addition, scalar multiplication, and a
truncated Cauchy product) and proves coefficientwise lemmas for the extractor `coeffZV`.

## Main definitions
* `NVarphi`, `coeffZV`, `truncZV`
* `addZV`, `smulZV`, `mulZV`, `mulFunZV`

## Main statements
* `coeffZV_mulZV_trunc`
-/

namespace SpherePacking.Dim24.CertificateZV
/-- Number of coefficients used in the certificates (`n < 50`). -/
  -- PORT: dropped `@[expose]`
def NVarphi : ℕ := 50  -- PORT: dropped `public`

/-- Coefficient extraction from a truncated `ℤ` list (default `0` out of range). -/
  -- PORT: dropped `@[expose]`
def coeffZV (l : List ℤ) (n : ℕ) : ℤ :=  -- PORT: dropped `public`
  l.getD n 0

/-- Truncate a coefficient function to a list of length `NVarphi`. -/
  -- PORT: dropped `@[expose]`
def truncZV (a : ℕ → ℤ) : List ℤ :=  -- PORT: dropped `public`
  List.ofFn fun i : Fin NVarphi => a i.1

/-- Pointwise addition of truncated `ℤ` lists (length `NVarphi`). -/
  -- PORT: dropped `@[expose]`
def addZV (a b : List ℤ) : List ℤ :=  -- PORT: dropped `public`
  List.ofFn fun i : Fin NVarphi => coeffZV a i.1 + coeffZV b i.1

/-- Pointwise scalar multiplication of a truncated `ℤ` list (length `NVarphi`). -/
  -- PORT: dropped `@[expose]`
def smulZV (c : ℤ) (a : List ℤ) : List ℤ :=  -- PORT: dropped `public`
  List.ofFn fun i : Fin NVarphi => c * coeffZV a i.1

/-- Truncated Cauchy product of `ℤ` lists (length `NVarphi`). -/
  -- PORT: dropped `@[expose]`
def mulZV (a b : List ℤ) : List ℤ :=  -- PORT: dropped `public`
  List.ofFn fun i : Fin NVarphi =>
    let n := i.1
    Finset.sum (Finset.range (n + 1)) fun j => coeffZV a j * coeffZV b (n - j)

/-- Range-sum convolution on coefficient functions (Cauchy product coefficients). -/
  -- PORT: dropped `@[expose]`
def mulFunZV (a b : ℕ → ℤ) (n : ℕ) : ℤ :=  -- PORT: dropped `public`
  Finset.sum (Finset.range (n + 1)) fun j => a j * b (n - j)

private lemma coeffZV_ofFn (f : Fin NVarphi → ℤ) (i : Fin NVarphi) :
    coeffZV (List.ofFn f) i.1 = f i := by
  unfold coeffZV
  have hpos : i.1 < (List.ofFn f).length :=
    lt_of_lt_of_eq i.2 (Eq.symm (List.length_ofFn (f := f)))
  rw [List.getD_eq_getElem (l := List.ofFn f) (d := (0 : ℤ)) hpos]
  exact List.getElem_ofFn hpos

/-- Coefficient lookup for `List.ofFn f` at indices `n < NVarphi`. -/
lemma coeffZV_ofFn_lt (f : Fin NVarphi → ℤ) (n : ℕ) (hn : n < NVarphi) :  -- PORT: dropped `public`
    coeffZV (List.ofFn f) n = f ⟨n, hn⟩ :=
  coeffZV_ofFn (f := f) ⟨n, hn⟩

/-- Truncation preserves coefficients below `NVarphi`. -/
lemma coeffZV_trunc (a : ℕ → ℤ) (n : ℕ) (hn : n < NVarphi) :  -- PORT: dropped `public`
    coeffZV (truncZV a) n = a n := by
  simpa [truncZV] using (coeffZV_ofFn (f := fun i : Fin NVarphi => a i.1) ⟨n, hn⟩)

/-- Coefficientwise behavior of `addZV` below `NVarphi`. -/
lemma coeffZV_addZV (a b : List ℤ) (n : ℕ) (hn : n < NVarphi) :  -- PORT: dropped `public`
    coeffZV (addZV a b) n = coeffZV a n + coeffZV b n := by
  simpa [addZV] using
    (coeffZV_ofFn (f := fun i : Fin NVarphi => coeffZV a i.1 + coeffZV b i.1) ⟨n, hn⟩)

/-- Coefficientwise behavior of `smulZV` below `NVarphi`. -/
lemma coeffZV_smulZV (c : ℤ) (a : List ℤ) (n : ℕ) (hn : n < NVarphi) :  -- PORT: dropped `public`
    coeffZV (smulZV c a) n = c * coeffZV a n := by
  simpa [smulZV] using (coeffZV_ofFn (f := fun i : Fin NVarphi => c * coeffZV a i.1) ⟨n, hn⟩)

/-- Coefficient formula for `mulZV` below `NVarphi` (finite Cauchy product). -/
lemma coeffZV_mulZV (a b : List ℤ) (n : ℕ) (hn : n < NVarphi) :  -- PORT: dropped `public`
    coeffZV (mulZV a b) n =
      Finset.sum (Finset.range (n + 1)) (fun j => coeffZV a j * coeffZV b (n - j)) := by
  simpa [mulZV] using
    (coeffZV_ofFn (f := fun i : Fin NVarphi =>
      let n := i.1
      Finset.sum (Finset.range (n + 1)) (fun j => coeffZV a j * coeffZV b (n - j))) ⟨n, hn⟩)

/-- Truncated list multiplication agrees with coefficient-function convolution below `NVarphi`. -/
lemma coeffZV_mulZV_trunc (a b : ℕ → ℤ) (n : ℕ) (hn : n < NVarphi) :  -- PORT: dropped `public`
    coeffZV (mulZV (truncZV a) (truncZV b)) n = mulFunZV a b n := by
  have hmul := coeffZV_mulZV (a := truncZV a) (b := truncZV b) (n := n) hn
  refine hmul.trans ?_
  rw [mulFunZV]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjle : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
  have hjlt : j < NVarphi := lt_of_le_of_lt hjle hn
  have hnsub : n - j ≤ n := Nat.sub_le _ _
  have hnsub_lt : n - j < NVarphi := lt_of_le_of_lt hnsub hn
  rw [coeffZV_trunc (a := a) (n := j) (hn := hjlt)]
  rw [coeffZV_trunc (a := b) (n := n - j) (hn := hnsub_lt)]

end SpherePacking.Dim24.CertificateZV

end SPPort  -- PORT: see the namespace line
