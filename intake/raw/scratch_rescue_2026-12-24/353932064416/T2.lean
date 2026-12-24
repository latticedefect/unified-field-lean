import Mathlib.Analysis.Quaternion
open scoped Quaternion
#synth Algebra ℝ ℍ[ℝ]
#synth SMulCommClass ℝ ℍ[ℝ] ℍ[ℝ]
#synth IsScalarTower ℝ ℍ[ℝ] ℍ[ℝ]
example (c : ℝ) (a b : ℍ[ℝ]) : a * (c • b) = c • (a * b) := mul_smul_comm c a b
