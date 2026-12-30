import Mathlib
import Vendor.Whole.Dec30.TwinPrime.QuarticReduction

/-!
# Degree 4 over `𝔽_q` is degree 2 over `𝔽_{q²}`: the norm criterion

Let `ν ∈ 𝔽_q` be a non-square (`q` odd), `K = 𝔽_q[ι]`, `ι² = ν`, with conjugation `σ : ι ↦ −ι`. For `s ∈ 𝔽_q`, `v ∈ K` put
`g_{s,v} = X² + sι X + v ∈ K[X]`; then `g_{s,v} · g_{−s,σv}` is the depressed quartic `X⁴ + bX² + cX + d` with
`(b, c, d) = nmQ s v = (2v₁ − νs², −2νs v₂, v₁² − νv₂²)`, `v = v₁ + v₂ι` (`map_depQuartic_nmQ`).

* **`irreducible_of_rootless`**: if `g_{s,v}` has no root in `K`, then `X⁴ + bX² + cX + d` is irreducible over `𝔽_q`.
* **`card_norm_reps`**: `#{(s, v) : nmQ s v = (b, c, d), g_{s,v} rootless in K} = 2` if `X⁴ + bX² + cX + d` is irreducible,
  and `0` otherwise.

So the degree-4 twin count over `𝔽_q` becomes a count of pairs of quadratics over `𝔽_{q²}`.
-/

set_option autoImplicit false

noncomputable section

open Polynomial Finset

namespace RH.TwinPrime.Quartic

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- `X² − ν`. -/
def sqPoly (ν : F) : F[X] := X ^ 2 - C ν

theorem sqPoly_eq (ν : F) : sqPoly ν = C 1 * X ^ 2 + C 0 * X + C (-ν) := by simp [sqPoly, sub_eq_add_neg]

theorem aeval_sqPoly {A : Type*} [CommRing A] [Algebra F A] (ν : F) (x : A) :
    aeval x (sqPoly ν) = x ^ 2 - algebraMap F A ν := by
  simp [sqPoly]

theorem sqPoly_monic (ν : F) : (sqPoly ν).Monic := by rw [sqPoly_eq]; exact leadingCoeff_quadratic one_ne_zero

theorem sqPoly_natDegree (ν : F) : (sqPoly ν).natDegree = 2 := by
  rw [sqPoly_eq]; exact natDegree_quadratic one_ne_zero

/-- `X² − ν` is irreducible when `ν` is not a square. -/
theorem sqPoly_irreducible {ν : F} (hν : ¬ IsSquare ν) : Irreducible (sqPoly ν) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [sqPoly_natDegree]; simp
  · intro x hx
    simp only [sqPoly, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] at hx
    exact hν ⟨x, by linear_combination -hx⟩

section Field

variable {ν : F} [hirr : Fact (Irreducible (sqPoly ν))]

local notation "𝕂" => AdjoinRoot (sqPoly ν)

noncomputable instance : DecidableEq 𝕂 := Classical.decEq _

/-- `ι`, a root of `X² − ν`. -/
def ι : 𝕂 := AdjoinRoot.root (sqPoly ν)

theorem hι : (ι : 𝕂) ^ 2 = algebraMap F 𝕂 ν := by
  have h := AdjoinRoot.aeval_eq (f := sqPoly ν) X
  rw [AdjoinRoot.mk_X] at h
  have h0 : aeval (AdjoinRoot.root (sqPoly ν)) (sqPoly ν) = 0 := by
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [aeval_sqPoly] at h0
  rw [ι]; linear_combination h0

theorem not_isSquare_ν : ¬ IsSquare ν := by
  rintro ⟨r, hr⟩
  have hroot : IsRoot (sqPoly ν) r := by simp [sqPoly, hr]; ring
  have := degree_eq_one_of_irreducible_of_root hirr.out hroot
  rw [degree_eq_natDegree (sqPoly_monic ν).ne_zero, sqPoly_natDegree] at this
  norm_num at this

/-- `σ : ι ↦ −ι`. -/
def σ : 𝕂 →ₐ[F] 𝕂 := AdjoinRoot.liftAlgHom (sqPoly ν) (Algebra.ofId F 𝕂) (-ι) (by
  show eval₂ (algebraMap F 𝕂) (-ι) (sqPoly ν) = 0
  rw [← aeval_def, aeval_sqPoly]; linear_combination hι (ν := ν))

theorem σ_ι : σ (ι : 𝕂) = -ι := AdjoinRoot.liftAlgHom_root _ _ _ _

theorem σ_alg (a : F) : σ (algebraMap F 𝕂 a) = algebraMap F 𝕂 a := σ.commutes a

theorem σ_σ (z : 𝕂) : σ (σ z) = z := by
  have h : (σ.comp σ : 𝕂 →ₐ[F] 𝕂) = AlgHom.id F 𝕂 := by
    apply AdjoinRoot.algHom_ext
    rw [AlgHom.comp_apply, AlgHom.id_apply]
    change σ (σ ι) = ι
    rw [σ_ι, map_neg, σ_ι, neg_neg]
  exact DFunLike.congr_fun h z

/-- `σ` as an algebra automorphism. -/
def σE : 𝕂 ≃ₐ[F] 𝕂 := AlgEquiv.ofAlgHom σ σ (AlgHom.ext σ_σ) (AlgHom.ext σ_σ)

theorem σE_apply (z : 𝕂) : σE z = σ z := rfl

theorem alg_inj : Function.Injective (algebraMap F 𝕂) := (algebraMap F 𝕂).injective

/-- The coordinates `(a, b) ↦ a + b ι`. -/
def e (ab : F × F) : 𝕂 := algebraMap F 𝕂 ab.1 + algebraMap F 𝕂 ab.2 * ι

theorem ι_ne_alg (c : F) : (ι : 𝕂) ≠ algebraMap F 𝕂 c := by
  intro h
  apply not_isSquare_ν (ν := ν)
  refine ⟨c, alg_inj (ν := ν) ?_⟩
  rw [map_mul, ← h, ← sq, hι]

theorem e_injective : Function.Injective (e : F × F → 𝕂) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [e] at h
  by_cases hb : b = b'
  · subst hb
    have : algebraMap F 𝕂 a = algebraMap F 𝕂 a' := by linear_combination h
    rw [alg_inj this]
  · exfalso
    have hb' : algebraMap F 𝕂 b - algebraMap F 𝕂 b' ≠ 0 := sub_ne_zero.2 (fun h' => hb (alg_inj h'))
    apply ι_ne_alg (ν := ν) ((a' - a) / (b - b'))
    rw [map_div₀, map_sub, map_sub]
    field_simp
    linear_combination h

theorem e_surjective : Function.Surjective (e : F × F → 𝕂) := by
  intro z
  obtain ⟨p, hp, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq (sqPoly_monic ν) z
  have hdeg : p.natDegree ≤ 1 := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · have := natDegree_lt_natDegree hp0 hp
      rw [sqPoly_natDegree] at this; omega
  refine ⟨(p.coeff 0, p.coeff 1), ?_⟩
  conv_rhs => rw [eq_X_add_C_of_natDegree_le_one hdeg]
  simp only [e, ι, map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X, AdjoinRoot.algebraMap_eq]
  ring

noncomputable instance : Fintype 𝕂 := Fintype.ofBijective _ ⟨e_injective, e_surjective⟩

theorem card_K : Fintype.card 𝕂 = Fintype.card F ^ 2 := by
  rw [← Fintype.card_of_bijective ⟨e_injective, e_surjective⟩, Fintype.card_prod, sq]

theorem σ_e (ab : F × F) : σ (e ab : 𝕂) = e (ab.1, -ab.2) := by
  simp only [e, map_add, map_mul, σ_alg, σ_ι, map_neg]; ring

/-- `σ`-fixed elements are in `𝔽_q`. -/
theorem eq_alg_of_σ (h2 : (2 : F) ≠ 0) {z : 𝕂} (hz : σ z = z) : ∃ a : F, z = algebraMap F 𝕂 a := by
  obtain ⟨⟨a, b⟩, rfl⟩ := e_surjective z
  rw [σ_e] at hz
  have h := e_injective hz
  simp only [Prod.mk.injEq] at h
  have hb : b = 0 := by
    have : (2 : F) * b = 0 := by linear_combination -h.2
    exact (mul_eq_zero.1 this).resolve_left h2
  exact ⟨a, by simp [e, hb]⟩

/-- `σ`-odd elements are `𝔽_q`-multiples of `ι`. -/
theorem eq_ι_of_σ (h2 : (2 : F) ≠ 0) {z : 𝕂} (hz : σ z = -z) : ∃ s : F, z = algebraMap F 𝕂 s * ι := by
  obtain ⟨⟨a, b⟩, rfl⟩ := e_surjective z
  rw [σ_e] at hz
  have h : (e (a, -b) : 𝕂) = e (-a, -b) := by rw [hz]; simp only [e, map_neg]; ring
  have h' := e_injective h
  simp only [Prod.mk.injEq] at h'
  have ha : a = 0 := by
    have : (2 : F) * a = 0 := by linear_combination h'.1
    exact (mul_eq_zero.1 this).resolve_left h2
  exact ⟨b, by simp [e, ha]⟩

/-- **Every element of `𝔽_q` is a square in `K`.** -/
theorem isSquare_alg (hF : ringChar F ≠ 2) (a : F) : IsSquare (algebraMap F 𝕂 a) := by
  by_cases ha : IsSquare a
  · obtain ⟨r, hr⟩ := ha; exact ⟨algebraMap F 𝕂 r, by rw [hr, map_mul]⟩
  · have hν := not_isSquare_ν (ν := ν)
    have hν0 : ν ≠ 0 := by rintro rfl; exact hν ⟨0, by ring⟩
    have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by ring⟩
    have hq : IsSquare (a / ν) := by
      have h1 : quadraticChar F (a / ν) * quadraticChar F ν = quadraticChar F a := by
        rw [← map_mul, div_mul_cancel₀ a hν0]
      rw [quadraticChar_neg_one_iff_not_isSquare.2 ha, quadraticChar_neg_one_iff_not_isSquare.2 hν] at h1
      rw [← quadraticChar_one_iff_isSquare (div_ne_zero ha0 hν0)]
      linarith
    obtain ⟨r, hr⟩ := hq
    refine ⟨algebraMap F 𝕂 r * ι, ?_⟩
    have : a = ν * (r * r) := by rw [← hr]; field_simp
    rw [this, map_mul, map_mul, ← hι]; ring

/-! ## The norm of a quadratic over `K` -/

/-- `g_{s,v} = X² + sι X + v`. -/
def gq (s : F) (v : 𝕂) : 𝕂[X] := X ^ 2 + C (algebraMap F 𝕂 s * ι) * X + C v

theorem gq_monic (s : F) (v : 𝕂) : (gq s v).Monic := by unfold gq; monicity!

theorem gq_natDegree (s : F) (v : 𝕂) : (gq s v).natDegree = 2 := by unfold gq; compute_degree!

theorem gq_coeff_one (s : F) (v : 𝕂) : (gq s v).coeff 1 = algebraMap F 𝕂 s * ι := by
  simp [gq, coeff_X, coeff_C]

theorem gq_coeff_zero (s : F) (v : 𝕂) : (gq s v).coeff 0 = v := by
  simp [gq, coeff_X, coeff_C]

theorem gq_eval (s : F) (v x : 𝕂) : (gq s v).eval x = x ^ 2 + algebraMap F 𝕂 s * ι * x + v := by
  simp [gq]

omit [Fintype F] [DecidableEq F] in
/-- The coefficients `(b, c, d)` of `g_{s,v} g_{−s,σv}`, `v = v₁ + v₂ ι`. -/
def nmQ (ν : F) (s : F) (ab : F × F) : F × F × F :=
  (2 * ab.1 - ν * s ^ 2, -2 * ν * s * ab.2, ab.1 ^ 2 - ν * ab.2 ^ 2)

/-- **`g_{s,v} · g_{−s,σv} = X⁴ + bX² + cX + d`**, `(b, c, d) = nmQ s v`. -/
theorem map_depQuartic_nmQ (s : F) (ab : F × F) :
    (depQuartic (nmQ ν s ab)).map (algebraMap F 𝕂) = gq s (e ab) * gq (-s) (σ (e ab)) := by
  have hC : (C (ι : 𝕂)) ^ 2 = C (algebraMap F 𝕂 ν) := by rw [← C_pow, hι]
  rw [σ_e]
  simp only [depQuartic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
  simp only [nmQ, gq, e, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, C_add, C_mul, C_sub, C_neg, C_pow]
  linear_combination (C (algebraMap F 𝕂 s) ^ 2 * X ^ 2 + 2 * C (algebraMap F 𝕂 s) * C (algebraMap F 𝕂 ab.2) * X
    + C (algebraMap F 𝕂 ab.2) ^ 2) * hC

/-- `g_{−s,σv}(x) = σ(g_{s,v}(σx))`. -/
theorem gq_conj_eval (s : F) (v x : 𝕂) : (gq (-s) (σ v)).eval x = σ ((gq s v).eval (σ x)) := by
  simp only [gq_eval, map_add, map_mul, map_pow, σ_alg, σ_ι, σ_σ, map_neg]; ring

theorem rootless_conj {s : F} {v : 𝕂} (h : ∀ x : 𝕂, (gq s v).eval x ≠ 0) (x : 𝕂) : (gq (-s) (σ v)).eval x ≠ 0 := by
  rw [gq_conj_eval]; intro h0
  exact h (σ x) ((map_eq_zero_iff σ (σE (ν := ν)).injective).1 h0)

theorem irreducible_gq {s : F} {v : 𝕂} (h : ∀ x : 𝕂, (gq s v).eval x ≠ 0) : Irreducible (gq s v) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [gq_natDegree]; simp
  · intro x hx; exact h x hx

theorem depQuartic_natDegree (t : F × F × F) : (depQuartic t).natDegree = 4 := by
  unfold depQuartic; compute_degree!

/-- If `g_{s,v}` has `𝔽_q` coefficients and no root in `K`, contradiction. -/
theorem not_rootless_of_alg (hF : ringChar F ≠ 2) {s : F} {v : 𝕂} {P : F[X]}
    (hP : P.map (algebraMap F 𝕂) = gq s v) (h : ∀ x : 𝕂, (gq s v).eval x ≠ 0) : False := by
  have h1 := congrArg (fun p => p.coeff 1) hP
  have h0 := congrArg (fun p => p.coeff 0) hP
  simp only [coeff_map, gq_coeff_one, gq_coeff_zero] at h1 h0
  have hs : s = 0 := by
    by_contra hs
    apply ι_ne_alg (ν := ν) (P.coeff 1 / s)
    rw [map_div₀, h1, mul_div_right_comm, div_self ((map_ne_zero_iff _ (alg_inj (ν := ν))).2 hs), one_mul]
  obtain ⟨w, hw⟩ := isSquare_alg (ν := ν) hF (-P.coeff 0)
  apply h w
  rw [gq_eval, hs, ← h0, ← sq] at *
  rw [map_zero, zero_mul, zero_mul, add_zero, ← hw, map_neg]; ring

/-- **The norm of a rootless quadratic over `K` is irreducible over `𝔽_q`.** -/
theorem irreducible_of_rootless (hF : ringChar F ≠ 2) {s : F} {ab : F × F}
    (h : ∀ x : 𝕂, (gq s (e ab)).eval x ≠ 0) : Irreducible (depQuartic (nmQ ν s ab)) := by
  set f := depQuartic (nmQ ν s ab)
  have hf1 : f ≠ 1 := fun h1 => by
    have := depQuartic_natDegree (nmQ ν s ab); rw [show depQuartic (nmQ ν s ab) = f from rfl, h1] at this; simp at this
  rw [(depQuartic_monic _).irreducible_iff_lt_natDegree_lt hf1]
  intro P hPm hdeg hdvd
  rw [depQuartic_natDegree, Finset.mem_Ioc] at hdeg
  have hg := irreducible_gq h
  have hg' := irreducible_gq (rootless_conj h)
  have hdvdK : P.map (algebraMap F 𝕂) ∣ gq s (e ab) * gq (-s) (σ (e ab)) := by
    rw [← map_depQuartic_nmQ]; exact Polynomial.map_dvd _ hdvd
  have hPm' : (P.map (algebraMap F 𝕂)).Monic := hPm.map _
  have hPdeg : (P.map (algebraMap F 𝕂)).natDegree = P.natDegree := natDegree_map_eq_of_injective alg_inj _
  have hPu : ¬ IsUnit (P.map (algebraMap F 𝕂)) := by
    intro hu; have := natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨i, hi, hidvd⟩ := WfDvdMonoid.exists_irreducible_factor hPu hPm'.ne_zero
  have hdeg_i : ∀ g : 𝕂[X], Irreducible g → g.natDegree = 2 → i ∣ g → i.natDegree = 2 := by
    intro g hgi hg2 hig
    rw [← hg2]; exact natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (hi.associated_of_dvd hgi hig))
  have hi2 : i.natDegree = 2 := by
    rcases hi.prime.dvd_or_dvd (hidvd.trans hdvdK) with hig | hig
    · exact hdeg_i _ hg (gq_natDegree _ _) hig
    · exact hdeg_i _ hg' (gq_natDegree _ _) hig
  have hile : i.natDegree ≤ P.natDegree := by rw [← hPdeg]; exact natDegree_le_of_dvd hidvd hPm'.ne_zero
  have hP2 : P.natDegree = 2 := by omega
  -- `P.map` is irreducible of degree 2, hence equal to `g` or `ḡ`
  have hPassoc : Associated i (P.map (algebraMap F 𝕂)) :=
    associated_of_dvd_of_natDegree_le hidvd hPm'.ne_zero (by rw [hPdeg, hP2, hi2])
  have hPirr : Irreducible (P.map (algebraMap F 𝕂)) := hPassoc.irreducible hi
  rcases hPirr.prime.dvd_or_dvd hdvdK with hgd | hgd
  · have := eq_of_monic_of_associated hPm' (gq_monic _ _) (hPirr.associated_of_dvd hg hgd)
    exact not_rootless_of_alg hF this h
  · have := eq_of_monic_of_associated hPm' (gq_monic _ _) (hPirr.associated_of_dvd hg' hgd)
    exact not_rootless_of_alg hF this (rootless_conj h)

/-! ## The converse: an irreducible quartic is a norm, in exactly two ways -/

theorem map_eval_alg (f : F[X]) (a : F) :
    (f.map (algebraMap F 𝕂)).eval (algebraMap F 𝕂 a) = algebraMap F 𝕂 (f.eval a) := by
  rw [eval_map, eval₂_at_apply]

theorem map_map_σ (f : F[X]) : (f.map (algebraMap F 𝕂)).map (σ : 𝕂 →ₐ[F] 𝕂).toRingHom = f.map (algebraMap F 𝕂) := by
  rw [Polynomial.map_map]; congr 1; exact RingHom.ext fun a => σ_alg a

theorem eval_map_σ (p : 𝕂[X]) (x : 𝕂) : (p.map (σ : 𝕂 →ₐ[F] 𝕂).toRingHom).eval (σ x) = σ (p.eval x) := by
  rw [eval_map]; exact eval₂_at_apply (p := p) (σ : 𝕂 →ₐ[F] 𝕂).toRingHom x

theorem not_irreducible_of_dvd_deg2 {f : F[X]} (hf : f.Monic) (h4 : f.natDegree = 4) {Q : F[X]} (hQ : Q.Monic)
    (hQ2 : Q.natDegree = 2) (hdvd : Q ∣ f) : ¬ Irreducible f := by
  have hf1 : f ≠ 1 := by rintro rfl; simp at h4
  rw [hf.irreducible_iff_lt_natDegree_lt hf1]
  push_neg
  exact ⟨Q, hQ, by rw [h4, hQ2]; decide, hdvd⟩

/-- **An irreducible depressed quartic has no root in `K`.** -/
theorem no_root_K (hF : ringChar F ≠ 2) {t : F × F × F} (hirr_f : Irreducible (depQuartic t)) (x : 𝕂) :
    ((depQuartic t).map (algebraMap F 𝕂)).eval x ≠ 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  intro hx
  obtain ⟨⟨a, b⟩, rfl⟩ := e_surjective x
  by_cases hb : b = 0
  · have : (e (a, b) : 𝕂) = algebraMap F 𝕂 a := by simp [e, hb]
    rw [this, map_eval_alg, map_eq_zero_iff _ alg_inj] at hx
    have := degree_eq_one_of_irreducible_of_root hirr_f hx
    rw [degree_eq_natDegree (depQuartic_monic t).ne_zero, depQuartic_natDegree] at this
    norm_num at this
  · set f := depQuartic t
    have hx' : (f.map (algebraMap F 𝕂)).eval (σ (e (a, b))) = 0 := by
      rw [← map_map_σ, eval_map_σ, hx, map_zero]
    have hne : (e (a, b) : 𝕂) ≠ σ (e (a, b)) := by
      rw [σ_e]; intro h
      have := e_injective h
      simp only [Prod.mk.injEq] at this
      exact hb (by
        have : (2 : F) * b = 0 := by linear_combination this.2
        exact (mul_eq_zero.1 this).resolve_left h2)
    have hcop : IsCoprime (X - C (e (a, b))) (X - C (σ (e (a, b)))) :=
      isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hne).isUnit
    have hd1 : X - C (e (a, b)) ∣ f.map (algebraMap F 𝕂) := dvd_iff_isRoot.2 hx
    have hd2 : X - C (σ (e (a, b))) ∣ f.map (algebraMap F 𝕂) := dvd_iff_isRoot.2 hx'
    have hprod := hcop.mul_dvd hd1 hd2
    set Q : F[X] := X ^ 2 - C (2 * a) * X + C (a ^ 2 - ν * b ^ 2)
    have hQ : Q.map (algebraMap F 𝕂) = (X - C (e (a, b))) * (X - C (σ (e (a, b)))) := by
      have hC : (C (ι : 𝕂)) ^ 2 = C (algebraMap F 𝕂 ν) := by rw [← C_pow, hι]
      rw [σ_e]
      simp only [Q, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
      simp only [e, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat, C_add, C_mul, C_sub, C_neg, C_pow]
      linear_combination (C (algebraMap F 𝕂 b)) ^ 2 * hC
    rw [← hQ, map_dvd_map'] at hprod
    have hQm : Q.Monic := by simp only [Q]; monicity!
    have hQ2 : Q.natDegree = 2 := by simp only [Q]; compute_degree!
    exact not_irreducible_of_dvd_deg2 (depQuartic_monic t) (depQuartic_natDegree t) hQm hQ2 hprod hirr_f

/-- A monic quadratic is `X² + c₁ X + c₀`. -/
theorem monic_quadratic_eq {R : Type*} [CommRing R] {g : R[X]} (hg : g.Monic) (h2 : g.natDegree = 2) :
    g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  conv_lhs => rw [g.as_sum_range' 3 (by omega)]
  have hc2 : g.coeff 2 = 1 := by rw [← h2]; exact hg
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, ← C_mul_X_pow_eq_monomial, hc2, C_1, one_mul,
    pow_one, pow_zero, mul_one]
  ring

theorem quad_mul_quad {R : Type*} [CommRing R] (u v u' v' : R) :
    (X ^ 2 + C u * X + C v) * (X ^ 2 + C u' * X + C v') =
      X ^ 4 + C (u + u') * X ^ 3 + C (v + v' + u * u') * X ^ 2 + C (u * v' + u' * v) * X + C (v * v') := by
  simp only [C_add, C_mul]; ring

theorem quartic_coeff_eq {R : Type*} [CommRing R] {a3 a2 a1 a0 b3 b2 b1 b0 : R}
    (h : (X ^ 4 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0 : R[X]) =
      X ^ 4 + C b3 * X ^ 3 + C b2 * X ^ 2 + C b1 * X + C b0) :
    a3 = b3 ∧ a2 = b2 ∧ a1 = b1 ∧ a0 = b0 := by
  have e3 := congrArg (fun p => p.coeff 3) h
  have e2 := congrArg (fun p => p.coeff 2) h
  have e1 := congrArg (fun p => p.coeff 1) h
  have e0 := congrArg (fun p => p.coeff 0) h
  simp [coeff_X_pow, coeff_X, coeff_C] at e3 e2 e1 e0
  exact ⟨e3, e2, e1, e0⟩

theorem map_depQuartic_eq (t : F × F × F) : (depQuartic t).map (algebraMap F 𝕂) =
    X ^ 4 + C 0 * X ^ 3 + C (algebraMap F 𝕂 t.1) * X ^ 2 + C (algebraMap F 𝕂 t.2.1) * X +
      C (algebraMap F 𝕂 t.2.2) := by
  simp [depQuartic]

omit [Fintype F] [DecidableEq F] in
theorem depQuartic_injective : Function.Injective (depQuartic : F × F × F → F[X]) := by
  rintro ⟨b, c, d⟩ ⟨b', c', d'⟩ h
  have e2 := congrArg (fun p => p.coeff 2) h
  have e1 := congrArg (fun p => p.coeff 1) h
  have e0 := congrArg (fun p => p.coeff 0) h
  simp [depQuartic, coeff_X_pow, coeff_X, coeff_C] at e2 e1 e0
  simp [e2, e1, e0]

theorem σ_injective : Function.Injective (σ : 𝕂 →ₐ[F] 𝕂).toRingHom := fun _ _ h => (σE (ν := ν)).injective h

/-- **An irreducible depressed quartic is the norm of a rootless `g_{s,v}`.** -/
theorem exists_norm_rep (hF : ringChar F ≠ 2) {t : F × F × F} (hirr_f : Irreducible (depQuartic t)) :
    ∃ s : F, ∃ ab : F × F, nmQ ν s ab = t ∧ ∀ x : 𝕂, (gq s (e ab)).eval x ≠ 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  set f := depQuartic t with hf
  set fK := f.map (algebraMap F 𝕂) with hfK
  have hfKm : fK.Monic := (depQuartic_monic t).map _
  have hfK4 : fK.natDegree = 4 := by rw [hfK, natDegree_map_eq_of_injective alg_inj, depQuartic_natDegree]
  have hdvdF : f ∣ X ^ (Nat.card F) ^ 4 - X :=
    (hirr_f.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := 4)).1 (by rw [depQuartic_natDegree])
  have hdvdK : fK ∣ X ^ (Nat.card 𝕂) ^ 2 - X := by
    have hc : (Nat.card 𝕂) ^ 2 = (Nat.card F) ^ 4 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_K]; ring
    rw [hc]
    have := Polynomial.map_dvd (algebraMap F 𝕂) hdvdF
    rwa [Polynomial.map_sub, Polynomial.map_pow, map_X] at this
  have hnot : ¬ Irreducible fK := by
    intro hK
    have := hK.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hdvdK
    rw [hfK4] at this; norm_num at this
  have hfK1 : fK ≠ 1 := by intro h; rw [h] at hfK4; simp at hfK4
  rw [hfKm.irreducible_iff_lt_natDegree_lt hfK1] at hnot
  push_neg at hnot
  obtain ⟨g, hgm, hgdeg, hgdvd⟩ := hnot
  rw [hfK4, Finset.mem_Ioc] at hgdeg
  have hroot_free : ∀ x : 𝕂, g.eval x ≠ 0 := by
    intro x hx
    apply no_root_K hF hirr_f x
    obtain ⟨k, hk⟩ := hgdvd
    rw [← hfK, hk, eval_mul, hx, zero_mul]
  have hg2 : g.natDegree = 2 := by
    rcases (by omega : g.natDegree = 1 ∨ g.natDegree = 2) with h1 | h1
    · exfalso
      have hgX := hgm.eq_X_add_C h1
      apply hroot_free (-g.coeff 0)
      rw [hgX]; simp
    · exact h1
  have hgirr : Irreducible g :=
    irreducible_of_degree_le_three_of_not_isRoot (by rw [hg2]; simp) (fun x hx => hroot_free x hx)
  set gb := g.map (σ : 𝕂 →ₐ[F] 𝕂).toRingHom with hgb
  have hgbm : gb.Monic := hgm.map _
  have hgb2 : gb.natDegree = 2 := by rw [hgb, natDegree_map_eq_of_injective σ_injective, hg2]
  have hgbdvd : gb ∣ fK := by rw [hfK, ← map_map_σ]; exact Polynomial.map_dvd _ hgdvd
  -- `g` and its conjugate are different
  have hne : ¬ g ∣ gb := by
    intro hd
    have heq : gb = g := eq_of_monic_of_dvd_of_natDegree_le hgm hgbm hd (by rw [hg2, hgb2])
    have hc1 : σ (g.coeff 1) = g.coeff 1 := by
      have := congrArg (fun p => p.coeff 1) heq; simpa [hgb, coeff_map] using this
    have hc0 : σ (g.coeff 0) = g.coeff 0 := by
      have := congrArg (fun p => p.coeff 0) heq; simpa [hgb, coeff_map] using this
    obtain ⟨c1, hc1'⟩ := eq_alg_of_σ h2 hc1
    obtain ⟨c0, hc0'⟩ := eq_alg_of_σ h2 hc0
    have hG : (X ^ 2 + C c1 * X + C c0 : F[X]).map (algebraMap F 𝕂) = g := by
      conv_rhs => rw [monic_quadratic_eq hgm hg2]
      simp [hc1', hc0']
    have hGd : (X ^ 2 + C c1 * X + C c0 : F[X]) ∣ f := by
      rw [← map_dvd_map' (algebraMap F 𝕂), hG]; exact hgdvd
    exact not_irreducible_of_dvd_deg2 (depQuartic_monic t) (depQuartic_natDegree t) (by monicity!)
      (by compute_degree!) hGd hirr_f
  have hcop : IsCoprime g gb := (hgirr.coprime_iff_not_dvd).2 hne
  have hfeq : fK = g * gb := eq_of_monic_of_dvd_of_natDegree_le (hgm.mul hgbm) hfKm (hcop.mul_dvd hgdvd hgbdvd)
    (by rw [natDegree_mul hgm.ne_zero hgbm.ne_zero, hg2, hgb2, hfK4])
  -- coordinates of `g`
  set u := g.coeff 1
  set v := g.coeff 0
  have hgq : g = X ^ 2 + C u * X + C v := monic_quadratic_eq hgm hg2
  have hgbq : gb = X ^ 2 + C (σ u) * X + C (σ v) := by
    rw [hgb, hgq]; simp
  have hcoef := hfeq
  rw [hgq, hgbq, quad_mul_quad, hfK, map_depQuartic_eq] at hcoef
  obtain ⟨h3, -, -, -⟩ := quartic_coeff_eq hcoef
  obtain ⟨s, hs⟩ := eq_ι_of_σ h2 (show σ u = -u by linear_combination -h3)
  obtain ⟨ab, hab⟩ := e_surjective v
  have hgeq : g = gq s (e ab) := by rw [hgq, gq, hs, hab]
  have hgbeq : gb = gq (-s) (σ (e ab)) := by
    rw [hgbq, gq, hs, hab, map_mul, σ_alg, σ_ι, map_neg]; ring_nf
  refine ⟨s, ab, ?_, by rw [← hgeq]; exact hroot_free⟩
  apply depQuartic_injective
  apply Polynomial.map_injective _ (alg_inj (ν := ν))
  rw [map_depQuartic_nmQ, ← hgeq, ← hgbeq, ← hfeq]

/-- `g_{s,v}` has no root in `K`. -/
def Rootless (p : F × (F × F)) : Prop := ∀ x : 𝕂, (gq p.1 (e p.2)).eval x ≠ 0

/-- Two rootless `g_{s,v}` with the same norm are equal or conjugate. -/
theorem norm_rep_unique (hF : ringChar F ≠ 2) {s s' : F} {ab ab' : F × F} (hn : nmQ ν s' ab' = nmQ ν s ab)
    (h : ∀ x : 𝕂, (gq s (e ab)).eval x ≠ 0) (h' : ∀ x : 𝕂, (gq s' (e ab')).eval x ≠ 0) :
    (s', ab') = (s, ab) ∨ (s', ab') = (-s, (ab.1, -ab.2)) := by
  have hm : gq s' (e ab' : 𝕂) * gq (-s') (σ (e ab')) = gq s (e ab) * gq (-s) (σ (e ab)) := by
    rw [← map_depQuartic_nmQ, ← map_depQuartic_nmQ, hn]
  have hirr' := irreducible_gq h'
  have hd : gq s' (e ab') ∣ gq s (e ab) * gq (-s) (σ (e ab)) := ⟨_, hm.symm⟩
  have hcoef : ∀ {r : F} {w : 𝕂}, gq s' (e ab') ∣ gq r w → s' = r ∧ (e ab' : 𝕂) = w := by
    intro r w hdv
    have heq := eq_of_monic_of_dvd_of_natDegree_le (gq_monic _ _) (gq_monic r w) hdv
      (by rw [gq_natDegree, gq_natDegree])
    have h1 := congrArg (fun p => p.coeff 1) heq
    have h0 := congrArg (fun p => p.coeff 0) heq
    simp only [gq_coeff_one, gq_coeff_zero] at h1 h0
    refine ⟨alg_inj (ν := ν) (mul_right_cancel₀ ?_ h1.symm), h0.symm⟩
    intro h0'; apply ι_ne_alg (ν := ν) 0; rw [h0', map_zero]
  rcases hirr'.prime.dvd_or_dvd hd with hd1 | hd1
  · obtain ⟨hs, he⟩ := hcoef hd1
    left; rw [hs, e_injective he]
  · obtain ⟨hs, he⟩ := hcoef hd1
    right; rw [σ_e] at he; rw [hs, e_injective he]

open Classical in
/-- **`#{(s, v) : g_{s,v} g_{−s,σv} = X⁴ + bX² + cX + d, g_{s,v} rootless in K} = 2 · [irreducible]`.** -/
theorem card_norm_reps (hF : ringChar F ≠ 2) (t : F × F × F) :
    ((univ.filter fun p : F × (F × F) => nmQ ν p.1 p.2 = t ∧ Rootless (ν := ν) p).card) =
      if Irreducible (depQuartic t) then 2 else 0 := by
  split_ifs with hirr_f
  · obtain ⟨s, ab, hn, hr⟩ := exists_norm_rep (ν := ν) hF hirr_f
    have hne : (s, ab) ≠ (-s, (ab.1, -ab.2)) := by
      intro h
      simp only [Prod.mk.injEq] at h
      have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
      have hs : s = 0 := by
        have : (2 : F) * s = 0 := by linear_combination h.1
        exact (mul_eq_zero.1 this).resolve_left h2
      have hb : ab.2 = 0 := by
        have h' := congrArg Prod.snd h.2
        simp only at h'
        have : (2 : F) * ab.2 = 0 := by linear_combination h'
        exact (mul_eq_zero.1 this).resolve_left h2
      apply not_rootless_of_alg (ν := ν) hF (P := X ^ 2 + C ab.1) _ hr
      rw [gq, hs, e, hb]; simp
    have hset : (univ.filter fun p : F × (F × F) => nmQ ν p.1 p.2 = t ∧ Rootless (ν := ν) p) =
        {(s, ab), (-s, (ab.1, -ab.2))} := by
      ext ⟨s', ab'⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hn', hr'⟩
        exact norm_rep_unique hF (hn'.trans hn.symm) hr hr'
      · rintro (h | h) <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
        · exact ⟨hn, hr⟩
        · refine ⟨by rw [← hn]; simp only [nmQ]; ext <;> simp <;> ring, ?_⟩
          have : (e (ab.1, -ab.2) : 𝕂) = σ (e ab) := (σ_e ab).symm
          show ∀ x : 𝕂, (gq (-s) (e (ab.1, -ab.2))).eval x ≠ 0
          rw [this]; exact rootless_conj hr
    rw [hset, card_pair hne]
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨s, ab⟩ - ⟨hn, hr⟩
    exact hirr_f (hn ▸ irreducible_of_rootless hF hr)

/-! ## The twin count as a count of norm pairs -/

open Classical in
/-- **The norm pairs**: `(g, h)`, both rootless over `K`, with `N h = N g + 1`. -/
def normPairs : Finset ((F × (F × F)) × (F × (F × F))) :=
  univ.filter fun pp => nmQ ν pp.2.1 pp.2.2 = bump (nmQ ν pp.1.1 pp.1.2) ∧
    Rootless (ν := ν) pp.1 ∧ Rootless (ν := ν) pp.2

open Classical in
/-- **Degree 4 over `𝔽_q` is degree 2 over `𝔽_{q²}`**: `4 M = #{(g, h) rootless over K : N h = N g + 1}`. -/
theorem four_card_depTwinQ (hF : ringChar F ≠ 2) :
    4 * (depTwinQ : Finset (F × F × F)).card = (normPairs (ν := ν)).card := by
  have hinner : ∀ p : F × (F × F),
      (univ.filter fun p' : F × (F × F) => nmQ ν p'.1 p'.2 = bump (nmQ ν p.1 p.2) ∧ Rootless (ν := ν) p').card =
        if Irreducible (depQuartic (bump (nmQ ν p.1 p.2))) then 2 else 0 := fun p => card_norm_reps hF _
  have h1 : (normPairs (ν := ν)).card = ∑ p ∈ univ.filter (Rootless (ν := ν)),
      (if Irreducible (depQuartic (bump (nmQ ν p.1 p.2))) then 2 else 0) := by
    rw [normPairs, card_filter, Fintype.sum_prod_type, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : Rootless (ν := ν) p
    · rw [if_pos hp, ← hinner p, card_filter]
      refine sum_congr rfl fun p' _ => if_congr ?_ rfl rfl
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hp, h.2⟩⟩
    · rw [if_neg hp]
      exact sum_eq_zero fun p' _ => if_neg fun h => hp h.2.1
  rw [h1, ← sum_fiberwise' (univ.filter (Rootless (ν := ν))) (fun p => nmQ ν p.1 p.2)
    (fun t => if Irreducible (depQuartic (bump t)) then 2 else 0)]
  simp only [sum_const, smul_eq_mul]
  have hfib : ∀ t : F × F × F, ((univ.filter (Rootless (ν := ν))).filter fun p => nmQ ν p.1 p.2 = t).card =
      if Irreducible (depQuartic t) then 2 else 0 := by
    intro t; rw [filter_filter, ← card_norm_reps (ν := ν) hF t]; congr 1; ext p; simp only [mem_filter, and_comm]
  simp only [hfib]
  rw [depTwinQ, card_filter, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  by_cases ha : Irreducible (depQuartic t) <;> by_cases hb : Irreducible (depQuartic (bump t)) <;> simp [ha, hb]

end Field

end RH.TwinPrime.Quartic
