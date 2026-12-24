import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonProjectedResponse.NextTotal

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3 MeasureTheory R35.Next YMCentre.Toy2D YMCentre.StrongCoupling
open YMCentre.Compactified (halfReTr)

-- A one-sided secant bound, including equality of marks and zero increment.
example (d x m : ℝ) (hd : 0 ≤ d) (h : x - m ≤ 2) :
    d * (x - m) ^ 2 * Real.exp (d * x) ≤
      (1 + 2 * d) * (x - m) * (Real.exp (d * x) - Real.exp (d * m)) :=
  exponential_increment d x m hd h
example (V S : SUN 2) :
    R35.Next.reflect V (R35.Next.reflect V S) = S :=
  reflect_involutive V S
example (V : SUN 2) (f : SUN 2 → ℝ) :
    (∫ S, f (R35.Next.reflect V S) ∂sunHaar 2) = ∫ S, f S ∂sunHaar 2 :=
  integral_reflect V f
example (g V S : SUN 2) :
    halfReTr (g * S) - halfReTr (g * R35.Next.reflect V S) =
      2 * halfReTr (S * V⁻¹) * halfReTr (g * V) :=
  trace_reflect g V S

-- No sign condition on the original coupling, and all six directions enter.
example (β c : ℝ) (T : Fin 6 → SUN 2) (V : SUN 2) :
    3 * (∫ g, Real.exp (β * ∑ i, halfReTr (g * T i)) ∂sunHaar 2) ≤
      (4 + 6 * |β|) * (3 + 2 * (6 * |β|)) *
        (∫ g, (halfReTr (g * V) - c)^2 *
          Real.exp (β * ∑ i, halfReTr (g * T i)) ∂sunHaar 2) :=
  tilt_loss β c T V
example (β : ℝ) (T : Fin 6 → SUN 2) (V : SUN 2) (i : Fin 6) (g : SUN 2) :
    tilt β T g = tilt β (Function.update T i (R35.Next.reflect V (T i))) g *
      Real.exp (2 * β * halfReTr (T i * V⁻¹) * halfReTr (g * V)) :=
  tilt_reflected β T V i g

-- Test sign and normalizers against the explicit integral of the new law.
example (V : SUN 2) (w₀ w₁ : SUN 2 → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (h₀ : Continuous w₀) (h₁ : Continuous w₁) (hp₀ : ∀ g, 0 < w₀ g) (hp₁ : ∀ g, 0 < w₁ g)
    (h : ∀ g, w₁ g = w₀ g * Real.exp (d * halfReTr (g * V))) :
    d * (∫ g, (halfReTr (g * V) - R35.Next.mean V w₀)^2 * w₁ g ∂sunHaar 2) ≤
      (1 + 2 * d) * (R35.Next.mean V w₁ - R35.Next.mean V w₀) *
        (∫ g, w₁ g ∂sunHaar 2) :=
  mean_response V w₀ w₁ hd h₀ h₁ hp₀ hp₁ h

example (β : ℝ) (T S : Fin 6 → SUN 2) (V : SUN 2) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ g, tilt β S g = tilt β T g * Real.exp (d * halfReTr (g * V))) :
    3 * d / ((1 + 2*d) * ((4 + 6*|β|) * (3 + 2*(6*|β|)))) ≤
      R35.Next.mean V (tilt β S) - R35.Next.mean V (tilt β T) :=
  tilt_response β T S V hd h
example (β : ℝ) (T S : Fin 6 → SUN 2) (V : SUN 2) {d : ℝ} (hd : 0 < d)
    (h : ∀ g, tilt β S g = tilt β T g * Real.exp (d * halfReTr (g * V))) :
    R35.Next.mean V (tilt β T) < R35.Next.mean V (tilt β S) :=
  tilt_response_strict β T S V hd h
example (β : ℝ) (T : Fin 6 → SUN 2) (V : SUN 2) (i : Fin 6)
    (hs : 0 ≤ 2 * β * halfReTr (T i * V⁻¹)) :
    6 * β * halfReTr (T i * V⁻¹) ≤
      (1 + 4*|β|) * (4 + 6*|β|) * (3 + 12*|β|) *
        (R35.Next.mean V (tilt β T) - R35.Next.mean V (tilt β (reflected V T i))) :=
  reflected_pos β T V i hs

example (β : ℝ) (T : Fin 6 → SUN 2) (V : SUN 2) (i : Fin 6) :
    (6 * β)^2 * halfReTr (T i * V⁻¹)^2 ≤
      ((1 + 4*|β|) * (4 + 6*|β|) * (3 + 12*|β|))^2 *
        (R35.Next.mean V (tilt β T) - R35.Next.mean V (tilt β (reflected V T i)))^2 :=
  reflected_square β T V i

example (A V : SUN 2) (f : SUN 2 → ℝ) :
    (∫ h, f (neighbor A V h) ∂sunHaar 2) = ∫ h, f h ∂sunHaar 2 :=
  integral_neighbor A V f

-- The lattice geometry includes size two and all three outgoing choices.
example (U : LatticeConfig 2 2) (x : LatticeSite 2) (ρ : Fin 4) (i : Fin 3) (h : SUN 2) :
    staple (updateLink U x (otherDir ρ i) h) x ρ =
      Function.update (staple U x ρ) (Fin.castAdd 3 i)
        (front U x ρ (otherDir ρ i) * h⁻¹) :=
  adjacent_staples le_rfl U x ρ i h

variable {L : ℕ} [NeZero L]

example (hL : 2 ≤ L) (β : ℝ) (U : LatticeConfig 2 L) (x : LatticeSite L) (ρ : Fin 4) :
    0 < ∫ g, Real.exp (-wilsonAction 2 L β (updateLink U x ρ g)) ∂sunHaar 2 :=
  R35.Loss.normalizer_pos hL β U x ρ

example (hL : 2 ≤ L) (β : ℝ) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (ρ : Fin 4) (V : SUN 2) :
    (∫ g, halfReTr (g * V) *
       Real.exp (-wilsonAction 2 L β (updateLink U x ρ g)) ∂sunHaar 2) /
      (∫ g, Real.exp (-wilsonAction 2 L β (updateLink U x ρ g)) ∂sunHaar 2) =
        R35.Next.mean V (tilt β (staple U x ρ)) :=
  physicalMean_eq hL β U x ρ V

-- A change of the actual transverse link, including the orientation h⁻¹.
example (hL : 2 ≤ L) (β : ℝ) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (ρ : Fin 4) (i : Fin 3) (V h : SUN 2) :
    let σ := otherDir ρ i
    let A := front U x ρ σ
    let m := fun y => physicalMean β (updateLink U x σ y) x ρ V
    (6 * β)^2 * halfReTr (A * h⁻¹ * V⁻¹)^2 ≤
      ((1 + 4*|β|) * (4 + 6*|β|) * (3 + 12*|β|))^2 *
        (m h - m ((R35.Next.reflect V (A * h⁻¹))⁻¹ * A))^2 :=
  adjacent_square hL β U x ρ i V h

example (hL : 2 ≤ L) (β c : ℝ) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (ρ : Fin 4) (i : Fin 3) (V : SUN 2) :
    9 * β^2 ≤ 4 * ((1 + 4*|β|) * (4 + 6*|β|) * (3 + 12*|β|))^2 *
      (∫ h, (physicalMean β (updateLink U x (otherDir ρ i) h) x ρ V - c)^2 ∂sunHaar 2) :=
  average_error hL β c U x ρ i V

-- Signed amplitude and shift, including zero, with both actual action weights.
example (hL : 2 ≤ L) (β a c : ℝ) (U : LatticeConfig 2 L)
    (x : LatticeSite L) (ρ : Fin 4) (i : Fin 3) (V : SUN 2) :
    let σ := otherDir ρ i
    let m := fun h => physicalMean β (updateLink U x σ h) x ρ V
    let w := fun h => Real.exp (-wilsonAction 2 L β (updateLink U x σ h))
    9 * β^2 * Real.exp (-12 * |β|) * a^2 * (∫ h, w h ∂sunHaar 2) ≤
      4 * ((1 + 4*|β|) * (4 + 6*|β|) * (3 + 12*|β|))^2 *
        (∫ h, (a * m h - c)^2 * w h ∂sunHaar 2) :=
  collar_scaled hL β a c U x ρ i V

-- A varying exterior frame is not required to be constant in the first link.
local notation "Ω" => LatticeConfig 2 L
local notation "E" => wilsonExpectation 2 L

example (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L)
    (ρ : Fin 4) (i : Fin 3) {a P : Ω → ℝ} {V : Ω → SUN 2}
    (ha : Continuous a) (hp : Continuous P) (hv : Continuous V)
    (he : ∀ (U : Ω) (g : SUN 2),
      let W := updateLink U x (otherDir ρ i) g
      a W = a U ∧ P W = P U ∧ V W = V U) :
    9 * β^2 * Real.exp (-12 * |β|) * E β (fun U => a U ^ 2) ≤
      4 * (factor β)^2 * E β (fun U => (a U * physicalMean β U x ρ (V U) - P U)^2) :=
  wilson_projected_loss hL β x ρ i ha hp hv he

example (β : ℝ) (U : Ω) (x : LatticeSite L) (ρ : Fin 4)
    {F : Ω → ℝ} {a : ℝ} {V : SUN 2}
    (h : ∀ g : SUN 2, F (updateLink U x ρ g) = a * halfReTr (g * V)) :
    let w := fun g => Real.exp (-wilsonAction 2 L β (updateLink U x ρ g))
    (∫ g, F (updateLink U x ρ g) * w g ∂sunHaar 2) / (∫ g, w g ∂sunHaar 2) =
      a * physicalMean β U x ρ V :=
  project_linear β U x ρ h

example (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (ρ : Fin 4) (i : Fin 3)
    {F P : Ω → ℝ} (hf : Continuous F) (hp : Continuous P)
    (hF : ∀ U : Ω, ∃ (a : ℝ) (V : SUN 2), ∀ h g : SUN 2,
      F (updateLink (updateLink U x (otherDir ρ i) h) x ρ g) = a * halfReTr (g * V))
    (hP : ∀ (U : Ω) (h : SUN 2), P (updateLink U x (otherDir ρ i) h) = P U) :
    9 * β^2 * Real.exp (-12 * |β|) * E β (fun U => F U ^ 2) ≤
      4 * (factor β)^2 * E β (fun U => (R35.Next.project β x ρ F U - P U)^2) :=
  wilson_projected_ratio hL β x ρ i hf hp hF hP

example {ι : Type*} (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (ρ : Fin 4) (i : Fin 3)
    (s : Finset ι) (w : ι → ℝ) (F : ι → Ω → ℝ) {P : Ω → ℝ}
    (hf : ∀ j ∈ s, Continuous (F j)) (hp : Continuous P)
    (hF : ∀ j ∈ s, ∀ U : Ω, ∃ (a : ℝ) (V : SUN 2), ∀ h g : SUN 2,
      F j (updateLink (updateLink U x (otherDir ρ i) h) x ρ g) = a * halfReTr (g * V))
    (hP : ∀ (U : Ω) (h : SUN 2), P (updateLink U x (otherDir ρ i) h) = P U) :
    let S := fun U => ∑ j ∈ s, w j * F j U
    9 * β^2 * Real.exp (-12 * |β|) * E β (fun U => S U ^ 2) ≤
      4 * (factor β)^2 * E β (fun U => (R35.Next.project β x ρ S U - P U)^2) :=
  wilson_projected_signed hL β x ρ i s w F hf hp hF hP

-- Orthogonal addition uses invariance under the original link instead.
example (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (ρ : Fin 4)
    {F P : Ω → ℝ} (hf : Continuous F) (hp : Continuous P)
    (hP : ∀ (U : Ω) (g : SUN 2), P (updateLink U x ρ g) = P U) :
    E β (fun U => (F U - P U)^2) =
      E β (fun U => (F U - R35.Next.project β x ρ F U)^2) +
      E β (fun U => (R35.Next.project β x ρ F U - P U)^2) :=
  project_split hL β x ρ hf hp hP

example {ι : Type*} (hL : 2 ≤ L) (β : ℝ) (x : LatticeSite L) (ρ : Fin 4) (i : Fin 3)
    (s : Finset ι) (w : ι → ℝ) (F : ι → Ω → ℝ) {P : Ω → ℝ}
    (hf : ∀ j ∈ s, Continuous (F j)) (hp : Continuous P)
    (hF : ∀ j ∈ s, ∀ U : Ω, ∃ (a : ℝ) (V : SUN 2), ∀ h g : SUN 2,
      F j (updateLink (updateLink U x (otherDir ρ i) h) x ρ g) = a * halfReTr (g * V))
    (hP : ∀ (U : Ω) (g : SUN 2), P (updateLink U x ρ g) = P U)
    (hQ : ∀ (U : Ω) (h : SUN 2), P (updateLink U x (otherDir ρ i) h) = P U) :
    let S := fun U => ∑ j ∈ s, w j * F j U
    (3 / ((1 + 6*|β|) * (3 + 2*(6*|β|))) +
      9*β^2 * Real.exp (-12*|β|) / (4 * (factor β)^2)) * E β (fun U => S U ^ 2) ≤
        E β (fun U => (S U - P U)^2) :=
  total_signed hL β x ρ i s w F hf hp hF hP hQ

#print axioms R35.Next.incrementBound
#print axioms R35.Next.exponential_increment
#print axioms R35.Next.mass
#print axioms R35.Next.moment
#print axioms R35.Next.mean
#print axioms R35.Next.mass_pos
#print axioms R35.Next.mean_mul_mass
#print axioms R35.Next.mean_lower
#print axioms R35.Next.centered_moment
#print axioms R35.Next.mean_response
#print axioms R35.Next.response
#print axioms R35.Next.tilt
#print axioms R35.Next.continuous_tilt
#print axioms R35.Next.tilt_pos
#print axioms R35.Next.tilt_loss
#print axioms R35.Next.tilt_response
#print axioms R35.Next.tilt_response_strict
#print axioms R35.Next.physicalMean
#print axioms R35.Next.physical_weight
#print axioms R35.Next.physicalMean_eq
#print axioms R35.Next.physicalMean_continuous_dir
#print axioms R35.Next.physicalMean_continuous
#print axioms R35.Next.link_average_lower
#print axioms R35.Next.reflect
#print axioms R35.Next.reflect_involutive
#print axioms R35.Next.continuous_reflect
#print axioms R35.Next.integral_reflect
#print axioms R35.Next.reflect_sign
#print axioms R35.Next.trace_reflect
#print axioms R35.Next.reflected
#print axioms R35.Next.reflected_twice
#print axioms R35.Next.tilt_reflected
#print axioms R35.Next.factor
#print axioms R35.Next.reflected_pos
#print axioms R35.Next.reflected_square
#print axioms R35.Next.neighbor
#print axioms R35.Next.neighbor_coord
#print axioms R35.Next.neighbor_involutive
#print axioms R35.Next.continuous_neighbor
#print axioms R35.Next.integral_coord
#print axioms R35.Next.integral_neighbor
#print axioms R35.Next.front
#print axioms R35.Next.adjacent_staples
#print axioms R35.Next.adjacent_square
#print axioms R35.Next.average_error
#print axioms R35.Next.collar_error
#print axioms R35.Next.collar_scaled
#print axioms R35.Next.wilson_projected_loss
#print axioms R35.Next.project
#print axioms R35.Next.project_continuous
#print axioms R35.Next.project_linear
#print axioms R35.Next.wilson_projected_ratio
#print axioms R35.Next.wilson_projected_signed
#print axioms R35.Next.project_update
#print axioms R35.Next.project_split
#print axioms R35.Next.total_signed
#print axioms R35.Loss.wilson_signed_loss
#print axioms R35.Loss.signed_trace
#print axioms R35.Loss.normalizer_pos
#print axioms R35.Loss.direction
#print axioms YMCentre.StrongCoupling.fourD_link_boltzmann_collapse
