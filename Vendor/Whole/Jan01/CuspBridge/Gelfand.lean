import Vendor.Whole.Jan01.CuspBridge.Cartan

/-!
# Cusp bridge, part B5 (first piece): Gelfand's trick for `(GL_n(K), GL_n(O))`

Tom, 2027-01-01: "do the bridge". Plan: `dag/plans/2027-01-01_cusp_bridge_plan.md`, part B5.

* §1, for any group `G`, subgroup `H` and anti-involution `θ` with `θ H ⊆ H` that fixes every double coset
  (`θ x ∈ H x H`): the convolution `conv H f f' x = ∑ᶠ y ∈ G/H, f(y) f'(y⁻¹x)` of bi-`H`-invariant functions is
  bi-`H`-invariant (`conv_left`, `conv_right`), `conv f f' ∘ θ = conv (f' ∘ θ) (f ∘ θ)` (`conv_theta`), and the convolution of
  bi-invariant functions is **commutative** (`conv_comm`). This is the Hecke algebra's product with `H` of mass one; on
  functions with finitely many cosets in their support it is the usual product, and the identities hold for all functions.
* §2, for `GL_n(K)`, `K₀ = GL_n(O)`: the transpose `tr` is an anti-involution with `tr K₀ = K₀` (`tr_mem_K0`), it fixes every
  double coset (`tr_mem_double_coset`, from the Cartan decomposition: diagonal matrices are symmetric), hence
  **the spherical Hecke algebra of `GL_n(K)` is commutative** (`spherical_hecke_comm`, main, (b)).

**Duplicates.** The commutativity of the spherical Hecke algebra duplicates Alpöge's `hecke_algebra_GL_commutative`
(statement `Formalism.UG.HeckeCommGL`, `Ports/AlpogeRow0b/Formalism/SatakeDualWeyl/StatementE.lean`, proved in
`AdelicIwasawaHecke/` and re-exported in `KpqSubgroupCompact.lean`), over `v.adicCompletion F` with `GLint (Fin n) (Ov F v)`;
his `conv` is the same finsum as `conv` here.

Not proved here: (c), that an irreducible unitary `σ : HilbRep (MGL n K)` has at most a line of `K₀`-fixed vectors. What it
still needs is in the report of this part. No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Satake
open scoped Matrix

namespace RH.CuspBridge

/-! ## 1. Gelfand's trick for an abstract group -/

section abstract

variable {G : Type*} [Group G] (H : Subgroup G) {R : Type*} [CommRing R]

/-- Left- and right-`H`-invariance. -/
def BiInv (f : G → R) : Prop := (∀ k ∈ H, ∀ x, f (k * x) = f x) ∧ ∀ k ∈ H, ∀ x, f (x * k) = f x

/-- Convolution over `G/H`, `H` of mass one: `(f ⋆ f')(x) = ∑ᶠ y ∈ G/H, f(y) f'(y⁻¹ x)`. -/
def conv (f f' : G → R) (x : G) : R := ∑ᶠ y : G ⧸ H, f y.out * f' (y.out⁻¹ * x)

variable {H}

theorem conv_term_mk {f f' : G → R} (hf : ∀ k ∈ H, ∀ x, f (x * k) = f x)
    (hf' : ∀ k ∈ H, ∀ x, f' (k * x) = f' x) (x a : G) :
    f (QuotientGroup.mk a : G ⧸ H).out * f' ((QuotientGroup.mk a : G ⧸ H).out⁻¹ * x) = f a * f' (a⁻¹ * x) := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul H a
  rw [hk, hf _ k.2, mul_inv_rev, mul_assoc, hf' _ (H.inv_mem k.2)]

theorem conv_right {f f' : G → R} (hf' : ∀ k ∈ H, ∀ x, f' (x * k) = f' x) (k : G) (hk : k ∈ H) (x : G) :
    conv H f f' (x * k) = conv H f f' x := by
  unfold conv
  congr 1
  funext y
  rw [← mul_assoc, hf' _ hk]

theorem conv_left {f f' : G → R} (hf : BiInv H f) (hf' : ∀ k ∈ H, ∀ x, f' (k * x) = f' x)
    (k : G) (hk : k ∈ H) (x : G) : conv H f f' (k * x) = conv H f f' x := by
  unfold conv
  rw [← finsum_comp_equiv (MulAction.toPerm (⟨k, hk⟩ : H) : G ⧸ H ≃ G ⧸ H)]
  congr 1
  funext y
  induction y using QuotientGroup.induction_on with
  | H a =>
    show f ((QuotientGroup.mk (k * a) : G ⧸ H)).out * f' ((QuotientGroup.mk (k * a) : G ⧸ H).out⁻¹ * (k * x)) =
      f (QuotientGroup.mk a : G ⧸ H).out * f' ((QuotientGroup.mk a : G ⧸ H).out⁻¹ * x)
    rw [conv_term_mk hf.2 hf' (k * x) (k * a), conv_term_mk hf.2 hf' x a, hf.1 _ hk,
      mul_inv_rev, mul_assoc, inv_mul_cancel_left]

variable (H) in
/-- Hypotheses on an anti-involution `θ` of `G` preserving `H`. -/
structure AntiInv (θ : G → G) : Prop where
  mul : ∀ a b, θ (a * b) = θ b * θ a
  invol : ∀ a, θ (θ a) = a
  mem : ∀ h ∈ H, θ h ∈ H

theorem AntiInv.one {θ : G → G} (hθ : AntiInv H θ) : θ 1 = 1 := by
  have h : θ 1 * θ 1 = θ 1 * 1 := by rw [mul_one, ← hθ.mul, mul_one]
  exact mul_left_cancel h

theorem AntiInv.inv {θ : G → G} (hθ : AntiInv H θ) (a : G) : θ a⁻¹ = (θ a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hθ.mul, mul_inv_cancel, hθ.one]

/-- The bijection `yH ↦ x θ(y)⁻¹ H` of `G/H`. -/
def thetaEquiv {θ : G → G} (hθ : AntiInv H θ) (x : G) : G ⧸ H ≃ G ⧸ H where
  toFun := Quotient.lift (s := QuotientGroup.leftRel H) (fun a => (QuotientGroup.mk (x * (θ a)⁻¹) : G ⧸ H))
    (fun a b hab0 => by
    have hab : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.1 hab0
    show (QuotientGroup.mk (x * (θ a)⁻¹) : G ⧸ H) = QuotientGroup.mk (x * (θ b)⁻¹)
    rw [QuotientGroup.eq]
    have e : (x * (θ a)⁻¹)⁻¹ * (x * (θ b)⁻¹) = θ ((a⁻¹ * b)⁻¹) := by
      rw [show (a⁻¹ * b)⁻¹ = b⁻¹ * a by group, hθ.mul, hθ.inv]; group
    rw [e]; exact hθ.mem _ (H.inv_mem hab))
  invFun := Quotient.lift (s := QuotientGroup.leftRel H) (fun b => (QuotientGroup.mk (θ (b⁻¹ * x)) : G ⧸ H))
    (fun a b hab0 => by
    have hab : a⁻¹ * b ∈ H := QuotientGroup.leftRel_apply.1 hab0
    show (QuotientGroup.mk (θ (a⁻¹ * x)) : G ⧸ H) = QuotientGroup.mk (θ (b⁻¹ * x))
    rw [QuotientGroup.eq]
    have e : θ (b⁻¹ * x) = θ (a⁻¹ * x) * θ ((a⁻¹ * b)⁻¹) := by
      rw [← hθ.mul]; congr 1; group
    rw [e, ← mul_assoc, inv_mul_cancel, one_mul]; exact hθ.mem _ (H.inv_mem hab))
  left_inv y := by
    induction y using QuotientGroup.induction_on with
    | H a =>
      show (QuotientGroup.mk (θ ((x * (θ a)⁻¹)⁻¹ * x)) : G ⧸ H) = QuotientGroup.mk a
      rw [show (x * (θ a)⁻¹)⁻¹ * x = θ a by group, hθ.invol]
  right_inv y := by
    induction y using QuotientGroup.induction_on with
    | H b =>
      show (QuotientGroup.mk (x * (θ (θ (b⁻¹ * x)))⁻¹) : G ⧸ H) = QuotientGroup.mk b
      rw [hθ.invol, show x * (b⁻¹ * x)⁻¹ = b by group]

theorem thetaEquiv_mk {θ : G → G} (hθ : AntiInv H θ) (x a : G) :
    thetaEquiv hθ x (QuotientGroup.mk a) = QuotientGroup.mk (x * (θ a)⁻¹) := rfl

/-- `(f ⋆ f')(θ x) = ((f' ∘ θ) ⋆ (f ∘ θ))(x)`, written for `θ`-invariant `f`, `f'`. -/
theorem conv_theta {θ : G → G} (hθ : AntiInv H θ) {f f' : G → R} (hf : BiInv H f) (hf' : BiInv H f')
    (hfθ : ∀ x, f (θ x) = f x) (hf'θ : ∀ x, f' (θ x) = f' x) (x : G) :
    conv H f f' (θ x) = conv H f' f x := by
  unfold conv
  conv_rhs => rw [← finsum_comp_equiv (thetaEquiv hθ x)]
  congr 1
  funext y
  beta_reduce
  induction y using QuotientGroup.induction_on with
  | H a =>
    rw [thetaEquiv_mk, conv_term_mk hf.2 hf'.1, conv_term_mk hf'.2 hf.1,
      show (x * (θ a)⁻¹)⁻¹ * x = θ a by group, hfθ, ← hf'θ (a⁻¹ * θ x), hθ.mul, hθ.invol, hθ.inv, mul_comm]

/-- **Gelfand's trick.** If an anti-involution `θ` preserving `H` fixes every double coset `H x H`, the convolution of
bi-`H`-invariant functions is commutative. -/
theorem conv_comm {θ : G → G} (hθ : AntiInv H θ)
    (hdc : ∀ x, ∃ k₁ ∈ H, ∃ k₂ ∈ H, θ x = k₁ * x * k₂) {f f' : G → R} (hf : BiInv H f) (hf' : BiInv H f') :
    conv H f f' = conv H f' f := by
  have inv_theta : ∀ {φ : G → R}, BiInv H φ → ∀ x, φ (θ x) = φ x := by
    intro φ hφ x
    obtain ⟨k₁, hk₁, k₂, hk₂, e⟩ := hdc x
    rw [e, hφ.2 _ hk₂, hφ.1 _ hk₁]
  funext x
  obtain ⟨k₁, hk₁, k₂, hk₂, e⟩ := hdc x
  have hc : conv H f f' (θ x) = conv H f f' x := by
    rw [e, conv_right hf'.2 _ hk₂, conv_left hf hf'.1 _ hk₁]
  rw [← hc, conv_theta hθ hf hf' (inv_theta hf) (inv_theta hf')]

end abstract

/-! ## 2. `GL_n(K)` and `GL_n(O)` -/

section gl

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}

/-- The transpose on `GL_n(K)`. -/
def tr (g : MGL n K) : MGL n K :=
  ⟨g.valᵀ, (g⁻¹).valᵀ, by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩

theorem tr_val (g : MGL n K) : (tr g).val = g.valᵀ := rfl

theorem tr_inv_val (g : MGL n K) : ((tr g)⁻¹).val = (g⁻¹).valᵀ := rfl

theorem tr_mem_K0 (g : MGL n K) (hg : g ∈ K0 K n) : tr g ∈ K0 K n := by
  rw [mem_K0_iff] at hg ⊢
  exact ⟨fun i j => hg.1 j i, fun i j => hg.2 j i⟩

theorem tr_antiInv : AntiInv (K0 K n) (tr (K := K) (n := n)) where
  mul a b := Units.ext (by rw [tr_val, Units.val_mul, Units.val_mul, Matrix.transpose_mul]; rfl)
  invol a := Units.ext (by rw [tr_val, tr_val, Matrix.transpose_transpose])
  mem h hh := tr_mem_K0 h hh

theorem tr_diagPow (ϖ : Kˣ) (m : Fin n → ℤ) : tr (diagPow ϖ m) = diagPow ϖ m :=
  Units.ext (by rw [tr_val, diagPow_val, Matrix.diagonal_transpose])

/-- **The transpose fixes every double coset `K₀ g K₀`** (from the Cartan decomposition). -/
theorem tr_mem_double_coset (ϖ : Kˣ) (hϖ : IsUnif ϖ) (g : MGL n K) :
    ∃ k₁ ∈ K0 K n, ∃ k₂ ∈ K0 K n, tr g = k₁ * g * k₂ := by
  obtain ⟨a, ha, b, hb, m, -, e⟩ := cartan ϖ hϖ g
  have hθ := tr_antiInv (K := K) (n := n)
  refine ⟨tr b * a⁻¹, (K0 K n).mul_mem (tr_mem_K0 b hb) ((K0 K n).inv_mem ha),
    b⁻¹ * tr a, (K0 K n).mul_mem ((K0 K n).inv_mem hb) (tr_mem_K0 a ha), ?_⟩
  have hD : diagPow ϖ m = a⁻¹ * g * b⁻¹ := by rw [e]; group
  calc tr g = tr b * diagPow ϖ m * tr a := by rw [e, hθ.mul, hθ.mul, tr_diagPow, mul_assoc]
    _ = tr b * a⁻¹ * g * (b⁻¹ * tr a) := by rw [hD]; group

/-- **(b) The spherical Hecke algebra of `GL_n(K)` is commutative**: the convolution over `GL_n(K)/GL_n(O)` of any two
bi-`GL_n(O)`-invariant functions commutes. -/
theorem spherical_hecke_comm (ϖ : Kˣ) (hϖ : IsUnif ϖ) {R : Type*} [CommRing R] {f f' : MGL n K → R}
    (hf : BiInv (K0 K n) f) (hf' : BiInv (K0 K n) f') : conv (K0 K n) f f' = conv (K0 K n) f' f :=
  conv_comm tr_antiInv (tr_mem_double_coset ϖ hϖ) hf hf'

end gl

end RH.CuspBridge

#print axioms RH.CuspBridge.conv_comm
#print axioms RH.CuspBridge.tr_mem_double_coset
#print axioms RH.CuspBridge.spherical_hecke_comm
