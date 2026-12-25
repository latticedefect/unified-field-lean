-- PORT: from the math.inc Sphere-Packing-Lean corpus, from the lean_clean thesis copy (Lean v4.31), `intake/raw/thesis_rh/lean_clean/ClassicalRH/Vendored/SpherePacking/Dim24/Inequalities/AppendixA/BLeadingNumLowerBound/ZVArith.lean`
-- (Lean v4.31 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-24: "Move the dimension 24 proof in too".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.AppendixA.BLeadingCoeffs  -- PORT: was `public import SpherePacking.Dim24.Inequalities.AppendixA.BLeadingCoeffs`
import Vendor.Whole.Dec14.LeechLattice.SP.Dim24.Inequalities.Certificate.ZVArith  -- PORT: was `public import SpherePacking.Dim24.Inequalities.Certificate.ZVArith`

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with OpenAI's sphere-packing file or the tree)

/-!
Truncated list arithmetic in `ℤ` (length `BleadingCoeffs.QN`).

Several coefficient-table modules compute the first `BleadingCoeffs.QN` coefficients of various
`q`-series by rewriting into explicit `ℤ` formulas and then evaluating truncated list arithmetic.
This file provides the shared list operations and coefficientwise lemmas to avoid duplicated
definitions (and name clashes under the module system).
-/

namespace SpherePacking.Dim24.AppendixA

/-- Coefficient lookup for a truncated integer list, defaulting to `0` out of range. -/
def coeffZV (l : List ℤ) (n : ℕ) : ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  CertificateZV.coeffZV l n

/-- Truncate an integer coefficient function to a list of length `BleadingCoeffs.QN`. -/
def truncZV (a : ℕ → ℤ) : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  CertificateZV.truncZV a

/-- Coefficientwise addition on truncated integer lists. -/
def addZV (a b : List ℤ) : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  CertificateZV.addZV a b

/-- Scalar multiplication on truncated integer lists. -/
def smulZV (c : ℤ) (a : List ℤ) : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  CertificateZV.smulZV c a

/-- Negation on truncated integer lists (`negZV a = (-1) • a`). -/
def negZV (a : List ℤ) : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  smulZV (-1) a

/-- Subtraction on truncated integer lists (`subZV a b = a - b`). -/
def subZV (a b : List ℤ) : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  addZV a (negZV b)

/-- Truncated Cauchy product on integer lists, keeping coefficients up to `BleadingCoeffs.QN`. -/
def mulZV (a b : List ℤ) : List ℤ :=  -- PORT: dropped `@[expose]`, dropped `public`
  CertificateZV.mulZV a b

private lemma hn_cert {n : ℕ} (hn : n < BleadingCoeffs.QN) :
    n < CertificateZV.NVarphi := by
  simpa [BleadingCoeffs.QN, CertificateZV.NVarphi] using hn

/-- Coefficient lookup for `List.ofFn f` at indices `n < BleadingCoeffs.QN`. -/
lemma coeffZV_ofFn_lt (f : Fin BleadingCoeffs.QN → ℤ) (n : ℕ) (hn : n < BleadingCoeffs.QN) :  -- PORT: dropped `public`
    coeffZV (List.ofFn f) n = f ⟨n, hn⟩ := by
  simpa [coeffZV, CertificateZV.NVarphi] using!  -- PORT: `using` -> `using!` (our `simpa using` closes at reducible transparency)
    (CertificateZV.coeffZV_ofFn_lt (f := f) (n := n) (hn := hn_cert hn))

/-- Truncation preserves coefficients below `BleadingCoeffs.QN`. -/
lemma coeffZV_truncZV (a : ℕ → ℤ) (n : ℕ) (hn : n < BleadingCoeffs.QN) :  -- PORT: dropped `public`
    coeffZV (truncZV a) n = a n := by
  simpa [coeffZV, truncZV] using (CertificateZV.coeffZV_trunc (a:=a) (n:=n) (hn:=hn_cert hn))

/-- Coefficientwise behavior of `addZV` below `BleadingCoeffs.QN`. -/
lemma coeffZV_addZV (a b : List ℤ) (n : ℕ) (hn : n < BleadingCoeffs.QN) :  -- PORT: dropped `public`
    coeffZV (addZV a b) n = coeffZV a n + coeffZV b n := by
  simpa [coeffZV, addZV] using (CertificateZV.coeffZV_addZV (a:=a) (b:=b) (n:=n) (hn:=hn_cert hn))

/-- Coefficientwise behavior of `smulZV` below `BleadingCoeffs.QN`. -/
lemma coeffZV_smulZV (c : ℤ) (a : List ℤ) (n : ℕ) (hn : n < BleadingCoeffs.QN) :  -- PORT: dropped `public`
    coeffZV (smulZV c a) n = c * coeffZV a n := by
  simpa [coeffZV, smulZV] using (CertificateZV.coeffZV_smulZV (c:=c) (a:=a) (n:=n) (hn:=hn_cert hn))

/-- Coefficientwise behavior of `negZV` below `BleadingCoeffs.QN`. -/
lemma coeffZV_negZV (a : List ℤ) (n : ℕ) (hn : n < BleadingCoeffs.QN) :  -- PORT: dropped `public`
    coeffZV (negZV a) n = -coeffZV a n := by
  simpa [negZV] using (coeffZV_smulZV (c := (-1 : ℤ)) (a := a) (n := n) hn)

/-- Coefficientwise behavior of `subZV` below `BleadingCoeffs.QN`. -/
lemma coeffZV_subZV (a b : List ℤ) (n : ℕ) (hn : n < BleadingCoeffs.QN) :  -- PORT: dropped `public`
    coeffZV (subZV a b) n = coeffZV a n - coeffZV b n := by
  have hadd : coeffZV (addZV a (negZV b)) n = coeffZV a n + coeffZV (negZV b) n :=
    coeffZV_addZV (a := a) (b := negZV b) (n := n) hn
  have hneg : coeffZV (negZV b) n = -coeffZV b n := coeffZV_negZV (a := b) (n := n) hn
  simp [subZV, sub_eq_add_neg, hadd, hneg]

/-- Coefficient formula for `mulZV` below `BleadingCoeffs.QN` (finite Cauchy product). -/
lemma coeffZV_mulZV (a b : List ℤ) (n : ℕ) (hn : n < BleadingCoeffs.QN) :  -- PORT: dropped `public`
    coeffZV (mulZV a b) n =
      Finset.sum (Finset.range (n + 1)) fun j => coeffZV a j * coeffZV b (n - j) := by
  simpa [coeffZV, mulZV] using (CertificateZV.coeffZV_mulZV (a:=a) (b:=b) (n:=n) (hn:=hn_cert hn))

end SpherePacking.Dim24.AppendixA

end SPPort  -- PORT: see the namespace line
