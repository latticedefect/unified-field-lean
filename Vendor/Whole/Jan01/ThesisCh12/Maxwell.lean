import Mathlib
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 12 (September text), §12.2.1a: the Maxwell stress identity with a field-dependent coupling (receipt 192)

The chapter's off-shell identity
`∇^μ T^{EM}_{μν} = F_{νρ} ∇_μ(Z F^{μρ}) − ¼ F² ∇_ν Z`, `T^{EM}_{μν} = Z(F_{μα}F_ν{}^α − ¼ η_{μν}F²)`,
checked in the receipt "from six independent components of `F`, all twenty-four components of `∂F` and independent `Z`,
`∂Z`, modulo the four components of `dF = 0`". Here the same statement at a point of flat space (Minkowski `η =
diag(−1, 1, 1, 1)`, where the covariant identity reduces in normal coordinates):

* `asym`, `Dt`: `F` from its six components, `∂_λF_{μν}` from twenty free numbers with the four components of `dF = 0`
  solved (`bianchi_holds`: the cyclic sum vanishes for every triple).
* `dT`: the first jet of `T^{EM}` by the product rule.
* **`maxwell_div`**: for every `ν`, `Σ_μ η^{μμ}∂_μT_{μν} = Σ_ρ η^{ρρ}F_{νρ} Σ_μ η^{μμ}∂_μ(ZF_{μρ}) − ¼F²∂_νZ`.

So on the Maxwell equation `∇_μ(ZF^{μν}) = J^ν` the divergence is the Lorentz force plus the exchange `−¼F²∇Z`, which
cancels against the scalar sector: the chapter's "the `F²∇Z/4` exchange cancels between the electromagnetic and scalar
sectors".
-/

set_option autoImplicit false

namespace RH.ThesisCh12.Maxwell

/-- The Minkowski signs. -/
def e : Fin 4 → ℝ := ![-1, 1, 1, 1]

/-- An antisymmetric `4 × 4` array from its six components `01, 02, 03, 12, 13, 23`. -/
def asym (v : Fin 6 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![0, v 0, v 1, v 2], ![-v 0, 0, v 3, v 4], ![-v 1, -v 3, 0, v 5], ![-v 2, -v 4, -v 5, 0]]

/-- `∂_λF_{μν}` from twenty free numbers: the four components of `dF = 0` solved for `∂₂F₀₁`, `∂₃F₀₁`, `∂₃F₀₂`,
`∂₃F₁₂`. -/
def Dt (d : Fin 4 → Fin 6 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![asym (d 0), asym (d 1), asym ![-d 0 3 + d 1 1, d 2 1, d 2 2, d 2 3, d 2 4, d 2 5],
    asym ![-d 0 4 + d 1 2, -d 0 5 + d 2 2, d 3 2, -d 1 5 + d 2 4, d 3 4, d 3 5]]

/-- **`dF = 0`**: `∂_λF_{μν} + ∂_μF_{νλ} + ∂_νF_{λμ} = 0` for every triple. -/
theorem bianchi_holds (d : Fin 4 → Fin 6 → ℝ) (l μ ν : Fin 4) : Dt d l μ ν + Dt d μ ν l + Dt d ν l μ = 0 := by
  fin_cases l <;> fin_cases μ <;> fin_cases ν <;> simp [Dt, asym] <;> ring

/-- `F² = F_{αβ}F^{αβ}`. -/
def F2 (F : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ α, ∑ β, e α * e β * F α β ^ 2

/-- The first jet `∂_λT_{μν}` of `T_{μν} = Z(F_{μα}F_ν{}^α − ¼η_{μν}F²)`, by the product rule. -/
noncomputable def dT (F : Fin 4 → Fin 4 → ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (Z : ℝ) (dZ : Fin 4 → ℝ) (l μ ν : Fin 4) : ℝ :=
  dZ l * (∑ α, e α * F μ α * F ν α - 1 / 4 * (if μ = ν then e μ else 0) * F2 F) +
    Z * (∑ α, e α * (D l μ α * F ν α + F μ α * D l ν α) -
      1 / 4 * (if μ = ν then e μ else 0) * (2 * ∑ α, ∑ β, e α * e β * F α β * D l α β))

/-- **The Maxwell stress identity**: `∂^μT_{μν} = F_{νρ}∂_μ(ZF^{μρ}) − ¼F²∂_νZ`, off shell, with `dF = 0`. -/
theorem maxwell_div (a : Fin 6 → ℝ) (d : Fin 4 → Fin 6 → ℝ) (Z : ℝ) (dZ : Fin 4 → ℝ) (ν : Fin 4) :
    ∑ μ, e μ * dT (asym a) (Dt d) Z dZ μ μ ν =
      ∑ ρ, e ρ * asym a ν ρ * (∑ μ, e μ * (dZ μ * asym a μ ρ + Z * Dt d μ μ ρ)) - 1 / 4 * F2 (asym a) * dZ ν := by
  fin_cases ν <;> simp [dT, F2, Dt, asym, e, Fin.sum_univ_four] <;> ring

/-! ## The scalar sector (receipt 191) -/

/-- A symmetric `4 × 4` array from its ten components. -/
def sym (h : Fin 10 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![h 0, h 1, h 2, h 3], ![h 1, h 4, h 5, h 6], ![h 2, h 5, h 7, h 8], ![h 3, h 6, h 8, h 9]]

/-- The first jet of one field's stress `K(∂_μΦ∂_νΦ − ½η_{μν}(∂Φ)²) − η_{μν}W`, with gradient `p`, Hessian `H` and
`W_{,Φ} = w`. -/
noncomputable def dTs (K w : ℝ) (p : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → ℝ) (l μ ν : Fin 4) : ℝ :=
  K * (H l μ * p ν + p μ * H l ν - (if μ = ν then e μ else 0) * ∑ α, e α * p α * H l α) -
    (if μ = ν then e μ else 0) * w * p l

/-- **The scalar stress identity**: `∂^μT_{μν} = (K□Φ − W_{,Φ})∂_νΦ`, off shell, one field. -/
theorem scalar_div (K w : ℝ) (p : Fin 4 → ℝ) (h : Fin 10 → ℝ) (ν : Fin 4) :
    ∑ μ, e μ * dTs K w p (sym h) μ μ ν = (K * ∑ μ, e μ * sym h μ μ - w) * p ν := by
  fin_cases ν <;> simp [dTs, sym, e, Fin.sum_univ_four] <;> ring

/-- **Many fields**: `∂^μT^Φ_{μν} = Σ_a E_a ∂_νΦ_a`, `E_a = K_a□Φ_a − W_{,a}`. If a field `u` is prescribed (its own
equation not imposed) and the others solve theirs, the divergence is `E_u ∂_νu`, in general not zero: the chapter's
obstruction, which a conserved theory removes by giving `u` its equation. -/
theorem fields_div {n : ℕ} (K w : Fin n → ℝ) (p : Fin n → Fin 4 → ℝ) (h : Fin n → Fin 10 → ℝ) (ν : Fin 4) :
    ∑ μ, e μ * ∑ a, dTs (K a) (w a) (p a) (sym (h a)) μ μ ν =
      ∑ a, (K a * ∑ μ, e μ * sym (h a) μ μ - w a) * p a ν := by
  rw [Finset.sum_congr rfl (fun μ _ => Finset.mul_sum _ _ _), Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => scalar_div (K a) (w a) (p a) (h a) ν

/-! ## The perfect square (receipt 194) -/

/-- The first jet `∂_λT_{μν}` of the auxiliary-field stress of `L = −∂f·∂σ + λf(∂σ)² + ½f² − W(σ)`,
`T_{μν} = ∂_μf∂_νσ + ∂_νf∂_μσ − 2λf∂_μσ∂_νσ + η_{μν}L`, with gradients `s`, `q`, Hessians `S`, `Q`, `W'(σ) = w`. -/
noncomputable def dTps (lam f w : ℝ) (s q : Fin 4 → ℝ) (S Q : Fin 4 → Fin 4 → ℝ) (l μ ν : Fin 4) : ℝ :=
  Q l μ * s ν + q μ * S l ν + Q l ν * s μ + q ν * S l μ -
    2 * lam * (q l * s μ * s ν + f * S l μ * s ν + f * s μ * S l ν) +
    (if μ = ν then e μ else 0) *
      (-(∑ α, e α * (Q l α * s α + q α * S l α)) + lam * q l * (∑ α, e α * s α * s α) +
        2 * lam * f * (∑ α, e α * s α * S l α) + f * q l - w * s l)

/-- **The perfect-square stress identity**: `∂^μT_{μν} = E_σ∂_νσ + E_f∂_νf` off shell, with
`E_σ = □f − 2λ∇_μ(f∇^μσ) − W'` and `E_f = f + X`, `X = □σ + λ(∂σ)²`. So the square changes the scalar dynamics and keeps
the stress exchange: on both equations the stress is conserved. -/
theorem ps_div (lam f w : ℝ) (s q : Fin 4 → ℝ) (hS hQ : Fin 10 → ℝ) (ν : Fin 4) :
    ∑ μ, e μ * dTps lam f w s q (sym hS) (sym hQ) μ μ ν =
      (∑ μ, e μ * sym hQ μ μ - 2 * lam * (∑ μ, e μ * (q μ * s μ + f * sym hS μ μ)) - w) * s ν +
        (f + (∑ μ, e μ * sym hS μ μ) + lam * (∑ μ, e μ * s μ * s μ)) * q ν := by
  fin_cases ν <;> simp [dTps, sym, e, Fin.sum_univ_four] <;> ring

end RH.ThesisCh12.Maxwell
