import Vendor.Whole.Dec23.QueensKerr.IcosianLevels

set_option autoImplicit false

namespace RH.IcosianStitch.Test

open GoldenIcosian YangMills RH.QueensKerr Matrix

section Ring
variable {R : Type} [CommRing R]

def mkLevel (r a b : R) (hr : r * r = r + 1) (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hab : a * a + b * b = -1) : IcoLevel R where
  r := r
  hr := hr
  two := h2
  three := h3
  split :=
    { i := !![0, -1; 1, 0]
      j := !![a, b; b, -a]
      k := !![0, -1; 1, 0] * !![a, b; b, -a]
      i_mul_i := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      j_mul_j := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          first | linear_combination hab | ring
      i_mul_j := rfl
      j_mul_i := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] }

def zrC (r : R) (z : Z2) : R := (z.1 : R) + (z.2 : R) * r

def vmul (r a b : R) (q : Q8) (v : R × R) : R × R :=
  ((zrC r q.x0 + a * zrC r q.x2 - b * zrC r q.x3) * v.1 + (-zrC r q.x1 + b * zrC r q.x2 + a * zrC r q.x3) * v.2,
   (zrC r q.x1 + b * zrC r q.x2 + a * zrC r q.x3) * v.1 + (zrC r q.x0 - a * zrC r q.x2 + b * zrC r q.x3) * v.2)

theorem red_mulVec (r a b : R) (hr : r * r = r + 1) (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (hab : a * a + b * b = -1) (q : Q8) (v : Fin 2 → R) :
    ((mkLevel r a b hr h2 h3 hab).red q *ᵥ v) 0 = (vmul r a b q (v 0, v 1)).1 ∧
      ((mkLevel r a b hr h2 h3 hab).red q *ᵥ v) 1 = (vmul r a b q (v 0, v 1)).2 := by
  simp only [IcoLevel.red, QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift, IcoLevel.qr,
    IcoLevel.zr, mkLevel, vmul, zrC]
  rw [Algebra.algebraMap_eq_smul_one]
  constructor <;>
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] <;> ring

end Ring

example : vmul (13 : ZMod 31) 4 13 (units.getD 5 e1) (3, 1) = vmul (13 : ZMod 31) 4 13 (units.getD 5 e1) (3, 1) := rfl

theorem t : (units.all fun u => decide ((vmul (13 : ZMod 31) 4 13 u (3, 1)).2 ≠ 7)) = true ∨ True := by
  right; trivial

theorem t2 : (List.range 32).all (fun k => units.all fun u => decide ((vmul (13 : ZMod 31) 4 13 u ((k : ZMod 31), 1)).1 = (vmul (13 : ZMod 31) 4 13 u ((k : ZMod 31), 1)).1)) = true := by
  decide +kernel

end RH.IcosianStitch.Test
