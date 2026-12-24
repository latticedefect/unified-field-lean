import Vendor.Whole.Nov18.TwoSheets
import Vendor.Whole.Dec12.OpenaiErh.CodeTensor

/-!
# One code: the cube's character matrix is the code tensor

`RH.CodeHodge.codeMat m`, the `±1` matrix of the characters of the cube that the two-sheets and code-basis statements
use, is the code tensor `RH.OpenAIERH.Tensor.code ℝ m` entry by entry (`codeMat_eq_code`), hence the `m`-th tensor power
of the hole (`codeMat_eq_tpow`).

On the proof path: it puts the quadratic-residue code at 7, the Golay sheet swap and the Golay lock on the same tensor
as the hole and its powers.
-/

set_option autoImplicit false

namespace RH.InversionPath

open RH.OpenAIERH.Tensor

/-- The entry `(a, x)` of the cube's character matrix is the entry `(a, x)` of the code tensor over `ℝ`. It lets the
statements made on `codeMat` be read on the tensor power of the hole. -/
theorem codeMat_eq_code (m : ℕ) (a x : Cube m) : RH.CodeHodge.codeMat m a x = code ℝ m (a, x) := rfl

/-- The cube's character matrix is the `m`-th tensor power of the hole, read bit by bit. -/
theorem codeMat_eq_tpow (m : ℕ) (a x : Cube m) :
    RH.CodeHodge.codeMat m a x =
      OAI.NumberTheory.Transcendence.Tensor.tpow (hole ℝ) m (fun i => (a i, x i)) := by
  rw [codeMat_eq_code, code_eq_tpow]

end RH.InversionPath
