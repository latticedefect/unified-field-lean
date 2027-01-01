import Vendor.Whole.Jan01.PlaneSeven.Maximal
import Vendor.Whole.Jan01.PlaneSeven.TwoLoops
import Vendor.Whole.Dec14.CdBalance.CdBalance

/-!
# The network's cell 12 is the `−7` curve

Tom, 2027-01-01: "keep chasing, prove cell 12 is the −7 curve".

`Maximal.lean` has a supersingular curve in characteristic 167 whose endomorphism ring is the lattice of cell 12 of `B₂(167)`. Here it is named.

**Proved here**, no hypothesis.
* `loop_cards`: a loop `f` of degree 2 in that ring, `f² + f + 2 = 0`, and its partner `−1 − f` each kill exactly one point of order 2. Together they have `2 · 2 = 4` points,
  all of the points of order 2; if one of them killed none, the other would kill all four and be twice an endomorphism, of norm `1/2`.
* **`cell_twelve_j`**: every elliptic curve in characteristic 167 whose endomorphism ring is the lattice of cell 12 has `j = −3375` (`j_of_two_loops`).
* **`cell_twelve_is_cm7`**: the endomorphism ring of `cm7`, `y² = x³ − 35x − 98`, in characteristic 167 **is** the lattice of cell 12.

So the cell of the network with the two golden loops, the curve with multiplication by `ℤ[(1 + √−7)/2]`, and the lattice `Gz 12` are one object, and on it the 7 of `144 − 7` is
the discriminant of the loop (`loop_disc`) and the number of colours that the loop moves (`loop_turns_corner`).

**Not here.** A map from the golden plane of `B₂(167)`: its vectors vanish at cell 12. That `137` is the strength of light is chapter 6's reading.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PlaneSeven

open QuaternionAlgebra RH.LevelTheta WeierstrassCurve
open scoped Quaternion

/-- Two maps with `f g = g f = 2` and `f + g = −1` share the points of order 2 between their kernels. -/
theorem card_kernels {A : Type*} [AddCommGroup A] (F G : A →+ A) (h1 : ∀ P, G (F P) = 2 • P) (h2 : ∀ P, F (G P) = 2 • P) (hs : ∀ P, F P + G P = -P) :
    Nat.card F.ker * Nat.card G.ker = Nat.card {P : A // 2 • P = 0} := by
  rw [← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective (fun x => ⟨x.1.1 + x.2.1, ?_⟩) ⟨?_, ?_⟩)
  · have a : F x.1.1 = 0 := x.1.2
    have b : G x.2.1 = 0 := x.2.2
    rw [nsmul_add, ← h1, ← h2 x.2.1, a, b, map_zero, map_zero, add_zero]
  · rintro ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ ⟨⟨P', hP'⟩, ⟨Q', hQ'⟩⟩ e
    have e' : P + Q = P' + Q' := congrArg Subtype.val e
    have hP : F P = 0 := hP
    have hP' : F P' = 0 := hP'
    have hQ : G Q = 0 := hQ
    have hQ' : G Q' = 0 := hQ'
    have hd : P - P' = Q' - Q := by rw [sub_eq_sub_iff_add_eq_add, e', add_comm]
    have a : F (P - P') = 0 := by rw [map_sub, hP, hP', sub_zero]
    have b : G (P - P') = 0 := by rw [hd, map_sub, hQ, hQ', sub_zero]
    have h := hs (P - P')
    rw [a, b, add_zero] at h
    have h0 : P - P' = 0 := neg_eq_zero.1 h.symm
    have hPP : P = P' := sub_eq_zero.1 h0
    have hQQ : Q = Q' := by rw [h0] at hd; exact (sub_eq_zero.1 hd.symm).symm
    subst hPP hQQ
    rfl
  · rintro ⟨P, hP⟩
    refine ⟨⟨⟨-G P, ?_⟩, ⟨-F P, ?_⟩⟩, Subtype.ext ?_⟩
    · show F (-G P) = 0
      rw [map_neg, h2, hP, neg_zero]
    · show G (-F P) = 0
      rw [map_neg, h1, hP, neg_zero]
    · show -G P + -F P = P
      rw [← neg_add, add_comm, hs, neg_neg]

section curve

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] [Fact (Nat.Prime 167)] [CharP κ 167]

theorem natCast_ne (n : ℕ) (h : ¬ 167 ∣ n) : (n : κ) ≠ 0 := fun e => h ((CharP.cast_eq_zero_iff κ 167 n).1 e)

/-- No endomorphism of norm 2 of the ring of cell 12 is twice another. -/
theorem not_double {X : WeierstrassCurve κ} {θ : ↥(rationalEndSubring κ X) →+* ℍ[ℚ, -7, -167]} (hr : Set.range θ = (O12 : Set ℍ[ℚ, -7, -167]))
    {u h : ↥(rationalEndSubring κ X)} (hu : nrd (θ u) = 2) : u ≠ 2 * h := by
  rintro rfl
  have hm : θ h ∈ O12 := by rw [← SetLike.mem_coe, ← hr]; exact ⟨h, rfl⟩
  obtain ⟨z, hz⟩ := mem_O12.1 hm
  have n2 : nrd (2 : ℍ[ℚ, -7, -167]) = 4 := by
    simp [nrd, QuaternionAlgebra.re_ofNat]
    norm_num
  rw [map_mul, map_ofNat, RH.CdBalance.nrd_mul, n2, ← hz, nrd_emb, qf_twelve] at hu
  have : (4 * (z 0 ^ 2 + 2 * z 1 ^ 2 + 24 * z 2 ^ 2 + 48 * z 3 ^ 2 + (z 0 * z 1 + z 0 * z 3 - z 1 * z 2 + z 1 * z 3 - 24 * (z 2 * z 3))) : ℤ) = 2 := by
    have : ((4 * (z 0 ^ 2 + 2 * z 1 ^ 2 + 24 * z 2 ^ 2 + 48 * z 3 ^ 2 + (z 0 * z 1 + z 0 * z 3 - z 1 * z 2 + z 1 * z 3 - 24 * (z 2 * z 3))) : ℤ) : ℚ) = ((2 : ℤ) : ℚ) := by
      push_cast at hu ⊢
      linarith
    exact_mod_cast this
  omega

/-- If a map of degree 2 kills no point of order 2, its partner is twice an endomorphism. -/
theorem double_of_trivial {X : WeierstrassCurve κ} [X.IsElliptic] (f g : ↥(rationalEndSubring κ X)) (hfg : f * g = 2)
    (ht : Nat.card (f : AddMonoid.End (X.baseChange κ).toAffine.Point).ker = 1) : ∃ h, g = 2 * h := by
  have hsub : Subsingleton (f : AddMonoid.End (X.baseChange κ).toAffine.Point).ker := (Nat.card_eq_one_iff_unique.1 ht).1
  have h2 : ∀ P, (f : AddMonoid.End (X.baseChange κ).toAffine.Point) ((g : AddMonoid.End (X.baseChange κ).toAffine.Point) P) = 2 • P := fun P => by
    have := congrArg (fun u : ↥(rationalEndSubring κ X) => (u : AddMonoid.End (X.baseChange κ).toAffine.Point) P) hfg
    exact this.trans (RH.OggShtuka.end_natCast_apply X 2 P)
  let ψ : X.toAffine.Point →+ X.toAffine.Point := 2 • AddMonoidHom.id _
  have hψ : ψ ∈ rationalHomSet κ X X := by
    have h : ((2 : ℕ) : AddMonoid.End (X.baseChange κ).toAffine.Point) ∈ rationalEndSubring κ X := natCast_mem _ 2
    have h' := (mem_rationalEndSubring_iff_mem_rationalHomSet κ X _).1 h
    have e : (((2 : ℕ) : AddMonoid.End (X.baseChange κ).toAffine.Point) : (X.baseChange κ).toAffine.Point →+ (X.baseChange κ).toAffine.Point) = ψ :=
      AddMonoidHom.ext fun P => AddMonoid.End.natCast_apply 2 P
    exact e ▸ h'
  have h4 : ψ.comp ψ = 4 • AddMonoidHom.id _ := AddMonoidHom.ext fun P => smul_smul 2 2 P
  have hg : ((g : AddMonoid.End (X.baseChange κ).toAffine.Point) : X.toAffine.Point →+ X.toAffine.Point) ∈ rationalHomSet κ X X :=
    (mem_rationalEndSubring_iff_mem_rationalHomSet κ X _).1 g.2
  obtain ⟨ρ, hρ, hρe⟩ := HeckeMatch.exists_comp_eq_of_dualPair_vendored 167 ψ hψ ψ hψ 4 (by norm_num) h4 h4 _ hg (fun P hP => by
    have hP2 : 2 • P = 0 := hP
    have hk : (f : AddMonoid.End (X.baseChange κ).toAffine.Point) ((g : AddMonoid.End (X.baseChange κ).toAffine.Point) P) = 0 := (h2 P).trans hP2
    exact congrArg Subtype.val (hsub.elim ⟨_, hk⟩ ⟨0, map_zero _⟩))
  refine ⟨⟨ρ, (mem_rationalEndSubring_iff_mem_rationalHomSet κ X ρ).2 hρ⟩, RH.OggShtuka.end_ext X fun P => ?_⟩
  have e := DFunLike.congr_fun hρe P
  refine e.trans ?_
  refine (map_nsmul ρ 2 P).trans ?_
  exact (RH.OggShtuka.end_natCast_apply X 2 (ρ P)).symm

/-- **Each of the two loops kills exactly one point of order 2.** -/
theorem loop_cards {X : WeierstrassCurve κ} [X.IsElliptic] {θ : ↥(rationalEndSubring κ X) →+* ℍ[ℚ, -7, -167]} (hr : Set.range θ = (O12 : Set ℍ[ℚ, -7, -167]))
    {f g : ↥(rationalEndSubring κ X)} (hf : nrd (θ f) = 2) (hfg : f * g = 2) (hgf : g * f = 2) (hs : f + g = -1) :
    Nat.card (f : AddMonoid.End (X.baseChange κ).toAffine.Point).ker = 2 ∧ Nat.card (g : AddMonoid.End (X.baseChange κ).toAffine.Point).ker = 2 := by
  have n2 : nrd (2 : ℍ[ℚ, -7, -167]) = 4 := by
    simp [nrd, QuaternionAlgebra.re_ofNat]
    norm_num
  have hg : nrd (θ g) = 2 := by
    have h := congrArg (fun u => nrd (θ u)) hfg
    simp only [map_mul, map_ofNat, RH.CdBalance.nrd_mul, n2, hf] at h
    linarith
  have ap : ∀ {u v : ↥(rationalEndSubring κ X)}, u * v = 2 → ∀ P, (u : AddMonoid.End (X.baseChange κ).toAffine.Point) ((v : AddMonoid.End (X.baseChange κ).toAffine.Point) P) = 2 • P :=
    fun {u v} h P => (congrArg (fun w : ↥(rationalEndSubring κ X) => (w : AddMonoid.End (X.baseChange κ).toAffine.Point) P) h).trans (RH.OggShtuka.end_natCast_apply X 2 P)
  have hc := card_kernels (f : AddMonoid.End (X.baseChange κ).toAffine.Point) (g : AddMonoid.End (X.baseChange κ).toAffine.Point) (ap hgf) (ap hfg)
    (fun P => congrArg (fun w : ↥(rationalEndSubring κ X) => (w : AddMonoid.End (X.baseChange κ).toAffine.Point) P) hs)
  have h4' : Nat.card {P : X.toAffine.Point // 2 • P = 0} = 4 := by
    have h := WeierstrassCurve.card_torsionBy_eq_sq_of_isAlgClosed X (n := 2) (natCast_ne 2 (by norm_num)) (by exact_mod_cast natCast_ne (κ := κ) 2 (by norm_num))
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun P => ?_)).trans h
    show 2 • P = 0 ↔ ((2 : ℕ) : ℤ) • P = 0
    rw [natCast_zsmul]
  have h4 : Nat.card {P : (X.baseChange κ).toAffine.Point // 2 • P = 0} = 4 := h4'
  rw [h4] at hc
  have n1 : Nat.card (f : AddMonoid.End (X.baseChange κ).toAffine.Point).ker ≠ 1 := fun h => by
    obtain ⟨w, hw⟩ := double_of_trivial f g hfg h
    exact not_double hr hg hw
  have n1' : Nat.card (g : AddMonoid.End (X.baseChange κ).toAffine.Point).ker ≠ 1 := fun h => by
    obtain ⟨w, hw⟩ := double_of_trivial g f hgf h
    exact not_double hr hf hw
  generalize Nat.card (f : AddMonoid.End (X.baseChange κ).toAffine.Point).ker = a at *
  generalize Nat.card (g : AddMonoid.End (X.baseChange κ).toAffine.Point).ker = b at *
  have ha : a ∣ 4 := ⟨b, hc.symm⟩
  have := Nat.le_of_dvd (by norm_num) ha
  interval_cases a <;> omega

/-- **Every curve whose endomorphism ring is the lattice of cell 12 has `j = −3375`.** -/
theorem cell_twelve_j {X : WeierstrassCurve κ} [X.IsElliptic] {θ : ↥(rationalEndSubring κ X) →+* ℍ[ℚ, -7, -167]} (hθ : Function.Injective θ)
    (hr : Set.range θ = (O12 : Set ℍ[ℚ, -7, -167])) : X.j = -3375 := by
  -- a loop
  obtain ⟨f, hf, hq⟩ : ∃ f, nrd (θ f) = 2 ∧ f * f + f + 2 = 0 := by
    have hm : emb ![-1, 1, 0, 0] ∈ Set.range θ := by rw [hr]; exact mem_O12.2 ⟨_, rfl⟩
    obtain ⟨f, hf⟩ := hm
    have hn : nrd (θ (-f)) = 2 := by
      rw [map_neg, hf, ← emb_neg, nrd_emb, qf_twelve]
      simp
      norm_num
    refine ⟨-f, hn, hθ ?_⟩
    have hs := emb_square (-![-1, 1, 0, 0])
    have ht : trv 12 ⬝ᵥ (-![-1, 1, 0, 0]) = -1 := by rw [trv_twelve]; simp
    have hqf : qfZ 12 (-![-1, 1, 0, 0]) = 4 := by rw [qf_twelve]; simp
    have cm : (((-1 : ℤ) : ℚ) : ℍ[ℚ, -7, -167]) = -1 := by ext <;> simp
    have e2 : ((((4 : ℤ) : ℚ) / 2 : ℚ) : ℍ[ℚ, -7, -167]) = 2 := by
      rw [show (((4 : ℤ) : ℚ) / 2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num]; rfl
    rw [ht, hqf, cm, e2, neg_one_mul, sub_neg_eq_add] at hs
    rw [map_add, map_add, map_mul, map_neg, map_zero, map_ofNat, hf, ← emb_neg]
    exact hs
  let g : ↥(rationalEndSubring κ X) := -1 - f
  have hfg : f * g = 2 := by
    show f * (-1 - f) = 2
    have : f * (-1 - f) = 2 - (f * f + f + 2) := by noncomm_ring
    rw [this, hq, sub_zero]
  have hgf : g * f = 2 := by
    show (-1 - f) * f = 2
    have : (-1 - f) * f = 2 - (f * f + f + 2) := by noncomm_ring
    rw [this, hq, sub_zero]
  have hs : f + g = -1 := by show f + (-1 - f) = -1; abel
  obtain ⟨c1, c2⟩ := loop_cards hr hf hfg hgf hs
  have ap : ∀ {u v : ↥(rationalEndSubring κ X)}, u * v = 2 → ∀ P, (u : AddMonoid.End (X.baseChange κ).toAffine.Point) ((v : AddMonoid.End (X.baseChange κ).toAffine.Point) P) = 2 • P :=
    fun {u v} h P => (congrArg (fun w : ↥(rationalEndSubring κ X) => (w : AddMonoid.End (X.baseChange κ).toAffine.Point) P) h).trans (RH.OggShtuka.end_natCast_apply X 2 P)
  -- a model `y² = x³ + Ax² + Bx + C`
  have n2 : (2 : κ) ≠ 0 := by exact_mod_cast natCast_ne (κ := κ) 2 (by norm_num)
  let V : VariableChange κ := ⟨1, 0, -X.a₁ / 2, -X.a₃ / 2⟩
  have hV : V • X = nf (V • X).a₂ (V • X).a₄ (V • X).a₆ := by
    ext
    · rw [variableChange_a₁]; simp only [V, nf]; field_simp; ring
    · rfl
    · rw [variableChange_a₃]; simp only [V, nf]; field_simp; ring
    · rfl
    · rfl
  obtain ⟨A, B, C, hE⟩ : ∃ A B C, V • X = nf A B C := ⟨_, _, _, hV⟩
  have hEll : (nf A B C).IsElliptic := hE ▸ (inferInstance : (V • X).IsElliptic)
  have hj : X.j = (nf A B C).j := by
    rw [← variableChange_j X V]
    exact RH.HeckeMatchLevelOne.j_congr hE
  obtain ⟨e, he, he'⟩ := RH.OggShtuka.exists_rational_iso_of_j_eq X (nf A B C) hj
  let F : X.toAffine.Point →+ X.toAffine.Point := (f : AddMonoid.End (X.baseChange κ).toAffine.Point)
  let G : X.toAffine.Point →+ X.toAffine.Point := (g : AddMonoid.End (X.baseChange κ).toAffine.Point)
  have hF : F ∈ rationalHomSet κ X X := (mem_rationalEndSubring_iff_mem_rationalHomSet κ X _).1 f.2
  have hG : G ∈ rationalHomSet κ X X := (mem_rationalEndSubring_iff_mem_rationalHomSet κ X _).1 g.2
  let move : (X.toAffine.Point →+ X.toAffine.Point) → ((nf A B C).toAffine.Point →+ (nf A B C).toAffine.Point) := fun u => e.toAddMonoidHom.comp (u.comp e.symm.toAddMonoidHom)
  have mv : ∀ u P, move u P = e (u (e.symm P)) := fun _ _ => rfl
  have mr : ∀ u, u ∈ rationalHomSet κ X X → move u ∈ rationalHomSet κ (nf A B C) (nf A B C) := fun u hu =>
    comp_mem_rationalHomSet κ (nf A B C) X (nf A B C) (comp_mem_rationalHomSet κ (nf A B C) X X he' hu) he
  have mk : ∀ u : X.toAffine.Point →+ X.toAffine.Point, Nat.card (move u).ker = Nat.card u.ker := fun u =>
    Nat.card_congr (e.symm.toEquiv.subtypeEquiv fun P => by
      show e (u (e.symm P)) = 0 ↔ u (e.symm P) = 0
      exact ⟨fun h => e.injective (h.trans (map_zero e).symm), fun h => by rw [h, map_zero]⟩)
  rw [hj]
  refine j_of_two_loops 167 n2 (by exact_mod_cast natCast_ne (κ := κ) 3 (by norm_num)) (by exact_mod_cast natCast_ne (κ := κ) 5 (by norm_num))
    (by exact_mod_cast natCast_ne (κ := κ) 7 (by norm_num)) (by exact_mod_cast natCast_ne (κ := κ) 13 (by norm_num)) A B C (move F) (move G) (mr F hF) (mr G hG)
    ?_ ?_ ?_ ((mk F).trans c1) ((mk G).trans c2)
  · ext P
    show e (G (e.symm (e (F (e.symm P))))) = 2 • P
    rw [AddEquiv.symm_apply_apply]
    exact (congrArg e (ap hgf (e.symm P))).trans ((map_nsmul e 2 (e.symm P)).trans (congrArg (fun Q => 2 • Q) (e.apply_symm_apply P)))
  · ext P
    show e (F (e.symm (e (G (e.symm P))))) = 2 • P
    rw [AddEquiv.symm_apply_apply]
    exact (congrArg e (ap hfg (e.symm P))).trans ((map_nsmul e 2 (e.symm P)).trans (congrArg (fun Q => 2 • Q) (e.apply_symm_apply P)))
  · intro P
    show e (F (e.symm P)) + e (G (e.symm P)) = -P
    rw [← map_add]
    have h : F (e.symm P) + G (e.symm P) = -(e.symm P) :=
      congrArg (fun w : ↥(rationalEndSubring κ X) => (w : AddMonoid.End (X.baseChange κ).toAffine.Point) (e.symm P)) hs
    rw [h, map_neg, AddEquiv.apply_symm_apply]

/-- **The network's cell 12 is the `−7` curve**: in characteristic 167 the endomorphism ring of `y² = x³ − 35x − 98` is exactly the lattice of cell 12 of `B₂(167)`. -/
theorem cell_twelve_is_cm7 [Algebra (ZMod 167) κ] [Algebra.IsAlgebraic (ZMod 167) κ] :
    ∃ (_ : (RH.OggShtuka.cm7 κ).IsElliptic) (θ : ↥(rationalEndSubring κ (RH.OggShtuka.cm7 κ)) →+* ℍ[ℚ, -7, -167]),
      (RH.OggShtuka.cm7 κ).j = -3375 ∧ Function.Injective θ ∧ Set.range θ = (O12 : Set ℍ[ℚ, -7, -167]) := by
  obtain ⟨X, hX, -, θ, hθ, hr, -, -⟩ := cell_twelve_ring (κ := κ)
  have hE : (RH.OggShtuka.cm7 κ).IsElliptic := RH.OggShtuka.cm7_isElliptic (p := 167) (by norm_num) (by norm_num)
  have h2 : (2 : κ) ≠ 0 := RH.OggShtuka.two_ne_zero_of_charP (p := 167) (by norm_num)
  have hj7 : (RH.OggShtuka.cm7 κ).j = -3375 := RH.OggShtuka.cm7_j h2 RH.OggShtuka.cm7_seven_ne_zero
  obtain ⟨μ, hμ, hμs⟩ := RH.OggShtuka.exists_rational_iso_of_j_eq X (RH.OggShtuka.cm7 κ) ((cell_twelve_j hθ hr).trans hj7.symm)
  let μb : (X.baseChange κ).toAffine.Point ≃+ ((RH.OggShtuka.cm7 κ).baseChange κ).toAffine.Point := μ
  let Φ : ↥(rationalEndSubring κ (RH.OggShtuka.cm7 κ)) →+* ↥(rationalEndSubring κ X) :=
    { toFun := fun f => ⟨RH.OggShtuka.conjEnd X _ μb f, RH.OggShtuka.conj_mem_rationalEndSubring X _ μb hμ hμs f.2⟩
      map_one' := RH.OggShtuka.end_ext X fun P => μb.symm_apply_apply P
      map_zero' := RH.OggShtuka.end_ext X fun P => map_zero μb.symm
      map_add' := fun f g => RH.OggShtuka.end_ext X fun P => map_add μb.symm _ _
      map_mul' := fun f g => RH.OggShtuka.end_ext X fun P => by
        show μb.symm ((f : AddMonoid.End _) ((g : AddMonoid.End _) (μb P))) = μb.symm ((f : AddMonoid.End _) (μb (μb.symm ((g : AddMonoid.End _) (μb P)))))
        rw [AddEquiv.apply_symm_apply] }
  have hΦi : Function.Injective Φ := fun f g h => RH.OggShtuka.end_ext _ fun Q => by
    have := congrArg (fun w : ↥(rationalEndSubring κ X) => μb ((w : AddMonoid.End (X.baseChange κ).toAffine.Point) (μb.symm Q))) h
    have a : ∀ u : ↥(rationalEndSubring κ (RH.OggShtuka.cm7 κ)), μb ((Φ u : AddMonoid.End (X.baseChange κ).toAffine.Point) (μb.symm Q)) = (u : AddMonoid.End _) Q := fun u => by
      show μb (μb.symm ((u : AddMonoid.End _) (μb (μb.symm Q)))) = _
      rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact (a f).symm.trans (this.trans (a g))
  have hΦs : Function.Surjective Φ := fun w => by
    refine ⟨⟨RH.OggShtuka.conjEnd _ X μb.symm w, RH.OggShtuka.conj_mem_rationalEndSubring _ X μb.symm hμs hμ w.2⟩, RH.OggShtuka.end_ext X fun P => ?_⟩
    show μb.symm (μb ((w : AddMonoid.End _) (μb.symm (μb P)))) = _
    rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
  refine ⟨hE, θ.comp Φ, hj7, hθ.comp hΦi, ?_⟩
  rw [← hr]
  show Set.range (θ ∘ Φ) = Set.range θ
  rw [Set.range_comp, hΦs.range_eq, Set.image_univ]

end curve

end RH.PlaneSeven
