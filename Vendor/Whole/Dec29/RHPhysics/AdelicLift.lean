import Vendor.Whole.Dec29.GLnWaves.Join
import Vendor.Whole.Dec29.GLnGalois.Representation

/-!
# The adelic lift of thesis chapter 13, on constantterm/gln's theorems

Tom, 2026-12-29: "are you sure we should have all prime and L functions", "we should then.. or have the input to do it".

Chapter 13 (§13.1.3, §13.1.19, §13.8 `open:adelic-lift`) proves graph-RH locally: at every good prime `q` the Brandt matrix gives
the inverse local factor `det(1 − uB_q + qu²) = (1 − u)(1 − qu) ∏_f (1 − a_f(q)u + qu²)` of `ζ(s)ζ(s − 1) ∏_f L(f, s)`, and
Deligne puts the cusp roots on `|u| = q^{−½}`. It then lists what the lift to the global statement needs, "none of which a finite
determinant supplies": **(i)** the product over all finite places; **(ii)** the ramified place, where the local factor has degree
one; **(iii)** the archimedean factor; **(iv)** the analytic continuation and functional equation of the assembled product, "which
is where the global zeros live". The photon factor `ζ(s)ζ(s − 1)` is RH (`RH.Physics.photon_spine`, `k = 1, 2`). For the cusp
factors the tree has the input: constantterm/gln's theorem on classical eigenforms, joined as named statements in
`Vendor/Whole/Dec29/GLnWaves` and `GLnGalois` (hypotheses here, proved in that repository, not compiled in this tree). Its
`Complete` is the chapter's four items exactly: an Euler product over every prime (i) whose factor at `p ∣ M` comes from
`X² − b_p X + ψ(p)` with `ψ(p) = 0`, so of degree at most one (ii), the factors `Γ_ℝ(s + μ)` and the conductor `M^{s/2}` (iii), and
`Λ` entire with `Λ(s) = ε·conj Λ(1 − s̄)` (iv). Its theorem puts every zero of `Λ` on the line.

* **`adelic_lift`** (on `EigenformSource`): every weight-two Hecke eigenform `f` of level `N` with trivial character comes from
  a newform of level `M ∣ N`, trivial character, the same eigenvalues off `N`, whose completed `L`-function has (i)–(iv) and
  every zero on `Re s = ½`; its Euler factor at a good prime is the thesis's pencil `1 − λu + pu²` at `λ = √p·b_p`,
  `u = p^{−(s + ½)}` (`euler_good_pencil`), and at a bad prime it is `1 − b_p p^{−s}` (`euler_bad`).
* **`adelic_lift_local`** (on `EigenformRepresentation`, `RepresentationRamanujan`): at every prime `p ∤ N` every root of that
  pencil has `|u|² = 1/p`: graph-RH's circle, for the form.
* **`adelic_lift_symmetric`** (on `EigenformRepresentation`): at squarefree level, level 167 included, every symmetric power
  `L(Sym^m f, s)` has its completed function with every zero on the line.

**The four lines.** In the arithmetic normalisation of `L(f, s)` (`a_p = √p·b_p`, `L(f, s) = Λ(s − ½)` up to its Gamma factors)
the global object `ζ(s)ζ(s − 1)∏_f L(f, s)` has its zeros on `Re s = ½, 1, 3/2`, while its local roots, in `u = q^{−s}`, sit on
`Re s = 0, ½, 1` (the Ward pair `u = 1, 1/q` and the cusp circle). Each global line is its local line moved by `½`.

**What it does not say, and where the Brandt side stands.** Nothing here proves the theorem of constantterm/gln;
`EigenformSource`, `EigenformRepresentation` and `RepresentationRamanujan` are hypotheses. The Brandt side reaches `J₀(p)` at every
prime level with no hypothesis: `RH.Physics.frobenius_trace_every_level` (`BrandtFrobenius.lean`, on the FLT tree's toric part of
`J₀(p)`, Eichler–Shimura and Weil polynomial) puts every cusp eigenvalue of the Brandt step at `ℓ` at `α + ᾱ` for a root `α` of the
Weil polynomial of `X₀(p)` mod `ℓ`; and `RH.Physics.brandt_galois_every_level` (`BrandtHecke.lean`, on FLT's transfer of Hecke relations
from `S₂(Γ₀(N))` to `J₀(N)` and the finiteness of the weight-two Hecke algebra) puts every such eigenvalue at a Galois conjugate of an
eigenvalue of `T_ℓ` on `S₂(Γ₀(p))`. The join is `RH.Physics.brandt_adelic_every_level` (`EigenformDictionary.lean`): every such eigenvalue is a Galois conjugate of
`√ℓ · b(ℓ)` for a newform of level dividing `p` whose completed `L`-function is on the line; `RH.Physics.brandt_adelic_exact` (`HeckeLattice.lean`)
removes "conjugate": the Brandt eigenvalues are real, and every root of `T_ℓ`'s integral characteristic polynomial on the period lattice
is an eigenvalue or the conjugate of one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Physics

open Complex RH.GLnWaves
open RH.GLnGalois.GeneralLinearForms.MainStatements₂ (symmetric CuspidalRep)
open scoped UpperHalfPlane ComplexConjugate

/-! ## 1. The trivial character and the Euler factors -/

theorem one_char_apply_coprime {M p : ℕ} (hp : p.Prime) (hpM : ¬p ∣ M) : (1 : DirichletCharacter ℂ M) (p : ZMod M) = 1 :=
  MulChar.one_apply ((ZMod.isUnit_iff_coprime p M).2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpM))

theorem one_char_apply_dvd {M p : ℕ} (hp : p.Prime) (hpM : p ∣ M) : (1 : DirichletCharacter ℂ M) (p : ZMod M) = 0 := by
  apply MulChar.map_nonunit
  rw [ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd hp, not_not]
  exact hpM

/-- At a good prime the Euler factor is `1 − b_p X + X²`. -/
theorem euler_good {M p : ℕ} (hp : p.Prime) (hpM : ¬p ∣ M) (b : ℕ → ℂ) (X : ℂ) :
    ((roots (1 : DirichletCharacter ℂ M) b p).map fun z => 1 - z * X).prod = 1 - b p * X + X ^ 2 := by
  rw [roots, one_char_apply_coprime hp hpM]
  exact prod_roots (b p) X

/-- **The ramified place** (§13.1.3 item (ii)): at a prime dividing the level the Euler factor is `1 − b_p X`, of degree at most
one. -/
theorem euler_bad {M p : ℕ} (hp : p.Prime) (hpM : p ∣ M) (b : ℕ → ℂ) (X : ℂ) :
    ((roots (1 : DirichletCharacter ℂ M) b p).map fun z => 1 - z * X).prod = 1 - b p * X := by
  rw [roots, one_char_apply_dvd hp hpM]
  obtain ⟨α, β, hab, hs, hm⟩ := RH.GLnGalois.two_pair (b p) 0
  rw [hab, ← hs]
  rcases mul_eq_zero.1 hm with rfl | rfl
  · by_cases hβ : β = 0
    · subst hβ; simp [Multiset.filter_singleton]
    · simp [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton, hβ]
  · by_cases hα : α = 0
    · subst hα; simp [Multiset.filter_singleton]
    · simp [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton, hα]

/-- `p^{−s} = √p · p^{−(s + ½)}`. -/
theorem cpow_neg_eq_sqrt_mul {p : ℕ} (hp : 0 < p) (s : ℂ) :
    (p : ℂ) ^ (-s) = ((√(p : ℝ) : ℝ) : ℂ) * (p : ℂ) ^ (-(s + 1 / 2)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hsq : ((√(p : ℝ) : ℝ) : ℂ) = (p : ℂ) ^ (1 / 2 : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hp0.le]
    push_cast
    rfl
  rw [hsq, ← Complex.cpow_add _ _ hne]
  ring_nf

/-- **The Euler factor at a good prime is the Bass pencil**: `1 − b_p p^{−s} + p^{−2s} = 1 − λu + pu²` at `λ = √p·b_p` and
`u = p^{−(s + ½)}`, the thesis's `det(1 − uB_p + pu²)` factor of one cusp form. -/
theorem euler_good_pencil {M p : ℕ} (hp : p.Prime) (hpM : ¬p ∣ M) (b : ℕ → ℂ) (s : ℂ) :
    ((roots (1 : DirichletCharacter ℂ M) b p).map fun z => 1 - z * (p : ℂ) ^ (-s)).prod =
      1 - ((√(p : ℝ) : ℝ) * b p) * (p : ℂ) ^ (-(s + 1 / 2)) + p * ((p : ℂ) ^ (-(s + 1 / 2))) ^ 2 := by
  rw [euler_good hp hpM, cpow_neg_eq_sqrt_mul hp.pos]
  have h2 : ((√(p : ℝ) : ℝ) : ℂ) ^ 2 = p := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
  linear_combination ((p : ℂ) ^ (-(s + 1 / 2))) ^ 2 * h2

/-! ## 2. The global lift -/

/-- **The adelic lift for weight two** (§13.1.3, §13.8), on constantterm/gln's `EigenformSource`. A Hecke eigenform `f` of weight
two, level `N` and trivial character comes from a normalised newform `g` of level `M ∣ N`, trivial character and the eigenvalues of
`f` at every prime `p ∤ N`, whose completed `L`-function `Λ` is entire, has its functional equation and its Euler product over
every prime with Gamma factors and conductor (`Complete`: items (i)–(iv)), and has **every zero on `Re s = ½`**. At a prime
`p ∤ M` its Euler factor is the pencil `1 − λu + pu²`, `λ = √p·b_p`, `u = p^{−(s+½)}`; at `p ∣ M` it is `1 − b_p p^{−s}`. -/
theorem adelic_lift (hE : EigenformSource) {N : ℕ} {f : ℍ → ℂ} {a : ℕ → ℂ}
    (hf : IsEigenform (.hol 1) (1 : DirichletCharacter ℂ N) f a) :
    ∃ (M : ℕ) (g : ℍ → ℂ) (b : ℕ → ℂ) (e : ℕ) (η : ℂ) (Λ : ℂ → ℂ),
      M ∣ N ∧ Normal (.hol 1) (1 : DirichletCharacter ℂ M) g b e η ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ N → b p = a p) ∧
      Complete (roots (1 : DirichletCharacter ℂ M) b) (Kind.shifts e 1 (.hol 1)) M (sign (.hol 1) e η) Λ ∧
      (∀ s, Λ s = 0 → s.re = 1 / 2) ∧
      (∀ p : ℕ, p.Prime → ¬p ∣ M → ∀ s : ℂ,
        ((roots (1 : DirichletCharacter ℂ M) b p).map fun z => 1 - z * (p : ℂ) ^ (-s)).prod =
          1 - ((√(p : ℝ) : ℝ) * b p) * (p : ℂ) ^ (-(s + 1 / 2)) + p * ((p : ℂ) ^ (-(s + 1 / 2))) ^ 2) ∧
      (∀ p : ℕ, p.Prime → p ∣ M → ∀ s : ℂ,
        ((roots (1 : DirichletCharacter ℂ M) b p).map fun z => 1 - z * (p : ℂ) ^ (-s)).prod = 1 - b p * (p : ℂ) ^ (-s)) := by
  obtain ⟨M, ψ, g, b, e, η, hS⟩ := hE _ _ _ _ _ hf
  obtain ⟨hMN, hψ⟩ := hS.character
  have : NeZero N := ⟨hf.pos.ne'⟩
  obtain rfl : ψ = 1 := (DirichletCharacter.changeLevel_eq_one_iff hMN).1 hψ
  obtain ⟨Λ, hz, hΛ⟩ := hS.completion
  exact ⟨M, g, b, e, η, Λ, hMN, hS.normal, fun p hp hpN => (hS.eigenvalues p hp hpN).symm, hΛ, hz,
    fun p hp hpM s => euler_good_pencil hp hpM b s, fun p hp hpM s => euler_bad hp hpM b _⟩

/-! ## 3. The local circle, for the form -/

/-- **Graph-RH's circle for every weight-two form** (§13.1.1), on constantterm/gln's `EigenformRepresentation` and
`RepresentationRamanujan`: at every prime `p ∤ N`, every root `u` of the pencil `1 − λu + pu²`, `λ = √p·a_p`, has
`|u|² = 1/p`, i.e. `Re s = ½` under `u = p^{−s}`. -/
theorem adelic_lift_local (hR : RH.GLnGalois.EigenformRepresentation) (hT : RH.GLnGalois.RepresentationRamanujan)
    {N : ℕ} {f : ℍ → ℂ} {a : ℕ → ℂ} (hf : IsEigenform (.hol 1) (1 : DirichletCharacter ℂ N) f a)
    {p : ℕ} (hp : p.Prime) (hpN : ¬p ∣ N) {u : ℂ}
    (hu : 1 - ((√(p : ℝ) : ℝ) * a p) * u + p * u ^ 2 = 0) : ‖u‖ ^ 2 = 1 / p := by
  obtain ⟨M, ψ, g, b, e, η, hS⟩ := hR _ _ _ _ _ hf
  obtain ⟨hMN, hψ⟩ := hS.character
  have : NeZero N := ⟨hf.pos.ne'⟩
  obtain rfl : ψ = 1 := (DirichletCharacter.changeLevel_eq_one_iff hMN).1 hψ
  have hpM : ¬p ∣ M := fun hd => hpN (hd.trans hMN)
  obtain ⟨σ, -, -, hv⟩ := hS.representation
  obtain ⟨v, -, hvp⟩ := RH.GLnGalois.exists_place hp
  have h1 := hT σ v (by rw [(hv v).2, hvp, Nat.factorization_eq_zero_of_not_dvd hpM])
  rw [(hv v).1, hvp, roots, one_char_apply_coprime hp hpM] at h1
  obtain ⟨α, β, hab, hs, hm⟩ := RH.GLnGalois.two_pair (b p) 1
  have hα : α ≠ 0 := left_ne_zero_of_mul (hm ▸ one_ne_zero)
  have hβ : β ≠ 0 := right_ne_zero_of_mul (hm ▸ one_ne_zero)
  rw [hab] at h1
  have n1 := h1 α (Multiset.mem_filter.2 ⟨by simp, hα⟩)
  have n2 := h1 β (Multiset.mem_filter.2 ⟨by simp, hβ⟩)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set r : ℂ := ((√(p : ℝ) : ℝ) : ℂ) with hr
  have hr2 : r ^ 2 = p := by
    rw [hr, ← Complex.ofReal_pow, Real.sq_sqrt hp0.le]; push_cast; rfl
  have hfac : (1 - r * α * u) * (1 - r * β * u) = 0 := by
    rw [hS.eigenvalues p hp hpN, ← hs] at hu
    linear_combination hu + r ^ 2 * u ^ 2 * hm + u ^ 2 * hr2
  have hnr : ‖r‖ = √(p : ℝ) := by rw [hr, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have key : ∀ z : ℂ, ‖z‖ = 1 → 1 - r * z * u = 0 → ‖u‖ ^ 2 = 1 / p := by
    intro z hz h0
    have h3 : ‖r * z * u‖ = 1 := by rw [show r * z * u = 1 by linear_combination -h0, norm_one]
    rw [norm_mul, norm_mul, hz, mul_one, hnr] at h3
    have hs0 : 0 < √(p : ℝ) := Real.sqrt_pos.2 hp0
    have hu' : ‖u‖ = 1 / √(p : ℝ) := by field_simp; linarith
    rw [hu', div_pow, Real.sq_sqrt hp0.le, one_pow]
  rcases mul_eq_zero.1 hfac with h | h
  · exact key α n1 h
  · exact key β n2 h

/-! ## 4. Every symmetric power at squarefree level -/

/-- **Every symmetric power is lossless at squarefree level** (level 167 is prime), on constantterm/gln's
`EigenformRepresentation`: for a weight-two eigenform of squarefree level `N` and trivial character there is a newform level
`M ∣ N` and eigenvalues `b` (equal to those of `f` off `N`) such that for every `m ≥ 1` the completed `L`-function of `Sym^m` is
entire, has its functional equation and Euler product, and has every zero on `Re s = ½`. -/
theorem adelic_lift_symmetric (hR : RH.GLnGalois.EigenformRepresentation) {N : ℕ} {f : ℍ → ℂ} {a : ℕ → ℂ}
    (hf : IsEigenform (.hol 1) (1 : DirichletCharacter ℂ N) f a) (hN : Squarefree N) :
    ∃ (M : ℕ) (b : ℕ → ℂ) (e : ℕ) (η : ℂ), M ∣ N ∧ (∀ p : ℕ, p.Prime → ¬p ∣ N → b p = a p) ∧
      ∀ m ≥ 1, ∃ Λ : ℂ → ℂ, (∀ s, Λ s = 0 → s.re = 1 / 2) ∧
        Complete (fun p => symmetric m (roots (1 : DirichletCharacter ℂ M) b p)) (Kind.shifts e m (.hol 1)) (M ^ m)
          (Complex.I ^ ⌊(Kind.shifts e m (.hol 1)).sum.re⌋ * η ^ m) Λ := by
  obtain ⟨M, ψ, g, b, e, η, hS⟩ := hR _ _ _ _ _ hf
  obtain ⟨hMN, hψ⟩ := hS.character
  have : NeZero N := ⟨hf.pos.ne'⟩
  obtain rfl : ψ = 1 := (DirichletCharacter.changeLevel_eq_one_iff hMN).1 hψ
  exact ⟨M, b, e, η, hMN, fun p hp hpN => (hS.eigenvalues p hp hpN).symm,
    hS.symmetricPowers (hN.squarefree_of_dvd hMN) rfl⟩

end RH.Physics
