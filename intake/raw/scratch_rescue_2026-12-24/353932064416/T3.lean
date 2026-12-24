import Vendor.Whole.Nov17.LeechLock
open scoped MatrixGroups
#check @RH.LeechLock.LockOnLine
example {k : ℕ} (hk : 3 ≤ k) (f : CuspForm 𝒮ℒ (↑k : ℤ)) : Prop := RH.LeechLock.LockOnLine hk f
example {k : ℕ} (hk : 3 ≤ k) (f : CuspForm (MonoidHom.range (Matrix.SpecialLinearGroup.mapGL ℝ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℝ)) (↑k : ℤ)) : Prop := RH.LeechLock.LockOnLine hk f
#check (Matrix.SpecialLinearGroup.mapGL ℝ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.GeneralLinearGroup (Fin 2) ℝ)
#check @Matrix.SpecialLinearGroup.mapGL
