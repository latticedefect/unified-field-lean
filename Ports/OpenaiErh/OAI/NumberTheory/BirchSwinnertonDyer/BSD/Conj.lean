module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldArch

@[expose] public noncomputable section

-- PORT: at their pin `simp` discharges side goals such as `(X.incl U).src = X.sub U` by `rfl` lemmas and `rw` accepts
-- motives that are type-correct only up to unfolding; ours checks at instance transparency. The kernel still checks every proof.
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

/-- Complex conjugation with respect to the global embedding `qbarComplex`. -/
def qbarConj : GalAbs ℚ := galRestrict qbarComplex Complex.conjAe

@[simp]
theorem qbarComplex_qbarConj (x : AlgebraicClosure ℚ) :
    qbarComplex (qbarConj x) = (starRingEnd ℂ) (qbarComplex x) :=
  galRestrict_apply qbarComplex Complex.conjAe x

@[simp]
theorem qbarConj_qbarConj (x : AlgebraicClosure ℚ) : qbarConj (qbarConj x) = x :=
  qbarComplex.injective (by simp)

@[simp]
theorem qbarConj_mul_qbarConj : qbarConj * qbarConj = 1 :=
  AlgEquiv.ext qbarConj_qbarConj

@[simp]
theorem inv_qbarConj : qbarConj⁻¹ = qbarConj :=
  inv_eq_of_mul_eq_one_right qbarConj_mul_qbarConj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
