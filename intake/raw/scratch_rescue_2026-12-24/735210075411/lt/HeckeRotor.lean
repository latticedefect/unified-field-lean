import Vendor.Whole.Dec14.HeckeLeeYang.HeckeLeeYang
import Mathlib

/-!
# Frozen statements

This file imports only Mathlib. It contains the definitions and the statements of all theorems and
corollaries of the paper, and no proofs. `LeeYang/Solution.lean` proves every statement.

* The number of spin components is `D = m + 2`, so `m : ℕ` ranges over all `D ≥ 2`. Index `0` is the
  first component and the indices `i.succ`, `i : Fin (m + 1)`, are the transverse ones.
* `V` is any finite type. A sum over unordered pairs `{x, y}` is written as one half of the sum over
  the ordered pairs `x ≠ y`, with symmetric couplings.
-/

open MvPolynomial MeasureTheory Filter Topology

namespace Challenge

universe u

/-! ### Definitions -/

/-- `Ω = {h ∈ ℂ^D : Re h₁ > |Im h_⊥|}`. -/
def Omega (m : ℕ) : Set (Fin (m + 2) → ℂ) :=
  {h | Real.sqrt (∑ i : Fin (m + 1), (h i.succ).im ^ 2) < (h 0).re}

/-- The unit sphere `S^{D-1}` in `ℝ^D`. -/
abbrev Sph (m : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1

/-- The uniform probability measure on `S^{D-1}`. -/
noncomputable def sigma (m : ℕ) : Measure (Sph m) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).toSphere

/-- The coordinates of a spin. -/
noncomputable def co {m : ℕ} (s : Sph m) (j : Fin (m + 2)) : ℝ :=
  (s : EuclideanSpace ℝ (Fin (m + 2))) j

/-- The coordinates of a spin as complex numbers. -/
noncomputable def cvec {m : ℕ} (s : Sph m) : Fin (m + 2) → ℂ :=
  fun j => ((s : EuclideanSpace ℝ (Fin (m + 2))) j : ℂ)

/-- The bilinear product `h·s = ∑ⱼ hⱼ sⱼ`. -/
def dot {m : ℕ} (h s : Fin (m + 2) → ℂ) : ℂ := ∑ j, h j * s j

/-- The partition function (1.1). -/
noncomputable def Z {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (h : V → Fin (m + 2) → ℂ) : ℂ :=
  ∫ s : V → Sph m, Complex.exp
    (1 / 2 * ∑ x, ∑ y, (if x = y then 0 else J x y * dot (cvec (s x)) (cvec (s y))) +
      ∑ x, dot (h x) (cvec (s x))) ∂(Measure.pi fun _ => sigma m)

/-- The coupling `J s₁ s₁' + s_⊥·K s_⊥'`. -/
def aform {m : ℕ} (J : ℝ) (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (s s' : Fin (m + 2) → ℂ) : ℂ :=
  J * (s 0 * s' 0) + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), s i.succ * (K i j * s' j.succ)

/-- The partition function with anisotropic couplings. -/
noncomputable def Zan {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (K : V → V → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (h : V → Fin (m + 2) → ℂ) : ℂ :=
  ∫ s : V → Sph m, Complex.exp
    (1 / 2 * ∑ x, ∑ y, (if x = y then 0 else aform (J x y) (K x y) (cvec (s x)) (cvec (s y))) +
      ∑ x, dot (h x) (cvec (s x))) ∂(Measure.pi fun _ => sigma m)

/-- The energy in a real field. -/
noncomputable def E {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (h : V → Fin (m + 2) → ℝ) (s : V → Sph m) : ℝ :=
  1 / 2 * ∑ x, ∑ y, (if x = y then 0 else J x y * ∑ j, co (s x) j * co (s y) j) +
    ∑ x, ∑ j, h x j * co (s x) j

/-- The expectation `⟨A⟩_h` in a real field. -/
noncomputable def mean {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (h : V → Fin (m + 2) → ℝ) (A : (V → Sph m) → ℝ) : ℝ :=
  (∫ s, A s * Real.exp (E J h s) ∂(Measure.pi fun _ => sigma m)) /
    ∫ s, Real.exp (E J h s) ∂(Measure.pi fun _ => sigma m)

/-- The uniform real field `t e₁`. -/
def unif (m : ℕ) (V : Type u) (t : ℝ) : V → Fin (m + 2) → ℝ := fun _ j => if j = 0 then t else 0

/-- The magnetization `M(t) = ∑ₓ ⟨s_{x,1}⟩_t`. -/
noncomputable def M (m : ℕ) {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (t : ℝ) : ℝ :=
  ∑ x, mean J (unif m V t) fun s => co (s x) 0

/-- The transverse susceptibility `∑_{x,y} ⟨s_{x,2} s_{y,2}⟩_t`. -/
noncomputable def chiPerp (m : ℕ) {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ) (t : ℝ) : ℝ :=
  ∑ x, ∑ y, mean J (unif m V t) fun s => co (s x) (Fin.succ 0) * co (s y) (Fin.succ 0)

/-- `S = ∑ₓ cₓ s_{x,1}`. -/
noncomputable def S {m : ℕ} {V : Type u} [Fintype V] (c : V → ℝ) (s : V → Sph m) : ℝ :=
  ∑ x, c x * co (s x) 0

/-- The derivative of `log Z` with respect to `h_{x,i}`. -/
noncomputable def dlogZ {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (h : V → Fin (m + 2) → ℂ) (x : V) (i : Fin (m + 2)) : ℂ :=
  logDeriv (fun w : ℂ => Z J fun v k => h v k + w * if v = x ∧ k = i then 1 else 0) 0

/-- The second derivative of `log Z` with respect to `h_{x,i}` and `h_{y,j}`. -/
noncomputable def ddlogZ {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (h : V → Fin (m + 2) → ℂ) (x : V) (i : Fin (m + 2)) (y : V) (j : Fin (m + 2)) : ℂ :=
  deriv (fun t : ℂ => dlogZ J (fun v k => h v k + t * if v = y ∧ k = j then 1 else 0) x i) 0

/-- The box in `ℤ^ν` with lower corner `a` and side lengths `N`. -/
noncomputable def lbox {ν : ℕ} (a : Fin ν → ℤ) (N : Fin ν → ℕ) : Finset (Fin ν → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (a i) (a i + N i)

/-- The partition function of the finite set `Λ ⊂ ℤ^ν` with couplings `J(x - y)` in the uniform field `h`. -/
noncomputable def ZL {m ν : ℕ} (J : (Fin ν → ℤ) → ℝ) (Λ : Finset (Fin ν → ℤ)) (h : Fin (m + 2) → ℂ) : ℂ :=
  Z (V := Λ) (fun x y => J (x.1 - y.1)) fun _ => h

/-- The point `(X₀(q), X(q)) = (1 + q·q, 1 - q·q, 2q)`; `none` is the index of `X₀`. -/
noncomputable def Xq {m : ℕ} (q : Fin (m + 1) → ℂ) : Option (Fin (m + 2)) → ℂ :=
  fun o => o.elim (1 + ∑ i, q i ^ 2) (Fin.cons (1 - ∑ i, q i ^ 2) fun i => 2 * q i)

/-- The Lie norm `L(q) = (|q|² + (|q|⁴ - |q·q|²)^{1/2})^{1/2}`. -/
noncomputable def lieNorm {m : ℕ} (q : Fin (m + 1) → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖q i‖ ^ 2 + Real.sqrt ((∑ i, ‖q i‖ ^ 2) ^ 2 - ‖∑ i, q i ^ 2‖ ^ 2))

/-- The Euler operator in `X₁, …, X_D`. -/
noncomputable def euler {m : ℕ} (P : MvPolynomial (Option (Fin (m + 2))) ℂ) :
    MvPolynomial (Option (Fin (m + 2))) ℂ :=
  ∑ j, X (some j) * pderiv (some j) P

/-- The Laplacian `X₀² ∑ⱼ ∂ⱼ² - E² - (D - 2) E` on homogeneous polynomials in `(X₀, X)`. -/
noncomputable def lap {m : ℕ} (P : MvPolynomial (Option (Fin (m + 2))) ℂ) :
    MvPolynomial (Option (Fin (m + 2))) ℂ :=
  X none ^ 2 * ∑ j, pderiv (some j) (pderiv (some j) P) - euler (euler P) - (m : ℂ) • euler P

/-- The value at `x` of `e^{tΔ} P = ∑ₖ tᵏ Δᵏ P / k!`. -/
noncomputable def heat {m : ℕ} (P : MvPolynomial (Option (Fin (m + 2))) ℂ) (t : ℝ)
    (x : Option (Fin (m + 2)) → ℂ) : ℂ :=
  ∑' k : ℕ, ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * eval x (lap^[k] P)

/-- The point `(1, s)` for `s` on the real sphere. -/
noncomputable def onSphere {m : ℕ} (s : Sph m) : Option (Fin (m + 2)) → ℂ :=
  fun o => o.elim 1 fun i => ((s : EuclideanSpace ℝ (Fin (m + 2))) i : ℂ)

/-- The linear form `(1, iv)·s`. -/
noncomputable def gform {m : ℕ} (v : Fin (m + 1) → ℝ) (s : Fin (m + 2) → ℂ) : ℂ :=
  s 0 + ∑ i : Fin (m + 1), Complex.I * v i * s i.succ

/-- Theorem 1.1, second part. -/
def Thm_1_1_b : Prop := ∀ (m : ℕ) (V : Type u) [Fintype V] [DecidableEq V] (J : V → V → ℝ),
  (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) → ∀ c : V → ℝ, (∀ x, 0 ≤ c x) →
    ∀ e : EuclideanSpace ℝ (Fin (m + 2)), ‖e‖ = 1 → ∀ z : ℂ,
      Z J (fun x j => z * c x * ((e j : ℝ) : ℂ)) = 0 → z.re = 0

/-- Corollary 1.5(c). `n` is any integer with `n ≤ d(x, y)`; the distance may be infinite. -/
def Cor_1_5_c : Prop := ∀ (m : ℕ) (K : ℝ) (C : Set ℂ), IsCompact C → C ⊆ {z | 0 < z.re} →
  ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (V : Type u) [Fintype V] [DecidableEq V] (J : V → V → ℝ),
    (∀ x y, J x y = J y x) → (∀ x y, 0 ≤ J x y) → (∀ x, ∑ y ∈ Finset.univ.erase x, J x y ≤ K) →
      ∀ z ∈ C, ∀ (x y : V) (i j : Fin (m + 2)) (n : ℕ),
        (n : ℕ∞) ≤ (SimpleGraph.fromRel fun x y => 0 < J x y).edist x y →
          ‖ddlogZ J (fun _ k => if k = 0 then z else 0) x i y j‖ ≤ A * Real.exp (-μ * n)

end Challenge

open RH.HeckeLeeYang

/-- Rotors with any number of components on the classes of a genus, coupled by a Hecke operator. -/
theorem hecke_rotor (H : Challenge.Thm_1_1_b.{0}) {n : ℕ} {m : Fin n → ℝ} {B : Fin n → Fin n → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hB : ∀ i j, 0 ≤ B i j) (hrec : ∀ i j, m i * B i j = m j * B j i) {β : ℝ} (hβ : 0 ≤ β)
    (D : ℕ) (e : EuclideanSpace ℝ (Fin (D + 2))) (he : ‖e‖ = 1) (z : ℂ)
    (h0 : Challenge.Z (fun i j => β * flux m B i j) (fun _ j => z * ((1 : ℝ) : ℂ) * ((e j : ℝ) : ℂ)) = 0) : z.re = 0 :=
  H D (Fin n) _ (fun i j => by rw [flux_symm hrec i j]) (fun i j => mul_nonneg hβ (flux_nonneg hm hB i j))
    (fun _ => 1) (fun _ => zero_le_one) e he z h0

/-- The decay rate depends on the number of components, the bound on the row sums and the field, not on the level. -/
theorem hecke_rotor_decay (H : Challenge.Cor_1_5_c.{0}) (D : ℕ) (K : ℝ) (z : ℂ) (hz : 0 < z.re) :
    ∃ A μ : ℝ, 0 < A ∧ 0 < μ ∧ ∀ (n : ℕ) (m : Fin n → ℝ) (B : Fin n → Fin n → ℝ), (∀ i, 0 ≤ m i) →
      (∀ i j, 0 ≤ B i j) → (∀ i j, m i * B i j = m j * B j i) →
      (∀ i, ∑ j ∈ Finset.univ.erase i, flux m B i j ≤ K) → ∀ (x y : Fin n) (i j : Fin (D + 2)) (d : ℕ),
        (d : ℕ∞) ≤ (SimpleGraph.fromRel fun x y => 0 < flux m B x y).edist x y →
          ‖Challenge.ddlogZ (flux m B) (fun _ k => if k = 0 then z else 0) x i y j‖ ≤ A * Real.exp (-μ * d) := by
  obtain ⟨A, μ, hA, hμ, h⟩ := H D K {z} isCompact_singleton (by simpa using hz)
  exact ⟨A, μ, hA, hμ, fun n m B hm hB hrec hK x y i j d hd =>
    h (Fin n) (flux m B) (flux_symm hrec) (flux_nonneg hm hB) hK z rfl x y i j d hd⟩

#print axioms hecke_rotor
#print axioms hecke_rotor_decay
