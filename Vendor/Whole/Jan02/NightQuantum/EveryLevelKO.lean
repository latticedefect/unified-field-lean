import Vendor.Whole.Dec31.EdgeModes.EveryLevel
import Vendor.Whole.Dec23.FltInputs.DegeneracyIntegral
import Vendor.Whole.Jan02.NightQuantum.NetworkKO

/-!
# At every prime level light has no partner: no mirror with the sign, no grading of the step, and KO-dimension 0

`NetworkKO.lean` does the level 167. Here is every network with Ramanujan's bound, and so the supersingular curves of every prime `p` with the step at every other prime `ℓ`.

**What the tree had**, used by name: `RH.EdgeModes.eq_zero_of_eigen`, `connected_of_ramanujan`, `weighted_sum_step` (`Dec31/EdgeModes/EveryLevel.lean`); `RH.FltInputs.ramanujan_every_level`, and for the two integrality conditions of the Hecke matrix
`modularCurve_heckeAlphaCIntegral_unconditional`, `modularCurve_heckeBetaCIntegral_unconditional`. So the three theorems at every prime level have no hypothesis on the network.

* **`light_alone`**: over `ℂ` too, a wave with the value `q + 1` is the same everywhere. `no_dark_light`: and no wave has the value `−(q + 1)`.
* **`no_quaternion`**: so no antilinear mirror with the square `−1` keeps the step. **`no_quaternion_every_level`**.
* **`no_grading`**: and no `g` with `g² = 1` turns the step round, `g B = −B g`: it would send light to a wave of value `−(q + 1)`. **`no_grading_every_level`**.
* **`only_ko_zero_family`**: with the chapter's Dirac operator on the curves and the edges between them, three curves or more, and any weights, every mirror with signs has KO-dimension 0. **`only_ko_zero_every_level`**.

**Chapter 11, item 76 of its list.** Tom's sentence: "KO-dimension 6 signs `(+, +, −)`, `W = J`", for the step `D = B₂` itself on the 15 curves (receipt 27, which looked for a diagonal grading and found none). Corrected: there is no grading of any kind for `D = B_ℓ`, at 167 or at any other level, so the third sign does not exist and the
dimension is not 6. What is true of `W` there is `W² = 1` and `W B = B W`.

**What it teaches.** Light is the one wave that closes, and it is single at every prime. A mirror with the sign needs two of everything it keeps. So on the curves the mirror twice is nothing, and it is light that forces it.

**Triviality check.** Each is one line on the eigenvector `1`; the content is that the value `q + 1` is simple and `−(q + 1)` does not occur, which is Ramanujan's bound. Nothing is said of fewer than three curves in `only_ko_zero_family`: with two curves there are as many oriented edges as curves, and the count does not decide.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightQuantum.EveryLevelKO

open Matrix Finset
open scoped ComplexConjugate

/-! ## Families with Ramanujan's bound -/

section Family

variable {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι)

/-- The step of the network, over `ℂ`. -/
def B : Matrix ι ι ℂ := fun i j => (F.count i j : ℂ)

theorem B_one : B F *ᵥ 1 = ((F.q : ℂ) + 1) • (1 : ι → ℂ) := funext fun i => by
  simp only [mulVec, dotProduct, B, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul]
  exact_mod_cast F.ward i

/-- The real and the imaginary part of a wave with a real value have that value. -/
theorem parts {f : ι → ℂ} {s : ℝ} (h : B F *ᵥ f = (s : ℂ) • f) :
    (∀ i, RH.EdgeModes.step F (fun j => (f j).re) i = s * (f i).re) ∧ ∀ i, RH.EdgeModes.step F (fun j => (f j).im) i = s * (f i).im := by
  constructor <;> intro i
  · have := congrArg Complex.re (congrFun h i)
    simpa [mulVec, dotProduct, B, RH.EdgeModes.step] using this
  · have := congrArg Complex.im (congrFun h i)
    simpa [mulVec, dotProduct, B, RH.EdgeModes.step] using this

/-- A real wave with the value `q + 1` is the same everywhere. -/
theorem real_alone (hR : F.Ramanujan) (hq : 2 ≤ F.q) {f : ι → ℝ} (h : ∀ i, RH.EdgeModes.step F f i = ((F.q : ℝ) + 1) * f i) (i j : ι) : f i = f j := by
  have hM : 0 < ∑ i, F.mass i := sum_pos (fun i _ => F.mass_pos i) ⟨i, mem_univ _⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (∑ i, F.mass i * f i) / ∑ i, F.mass i := ⟨_, rfl⟩
  have hu := RH.EdgeModes.eq_zero_of_eigen F hR hq (fun i => f i - c) (by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      rw [hc]; field_simp; ring) ((F.q : ℝ) + 1) rfl (fun i => by
      have h1 : RH.EdgeModes.step F (fun i => f i - c) i = RH.EdgeModes.step F f i - RH.EdgeModes.step F (fun _ => c) i := by
        simp only [RH.EdgeModes.step, mul_sub, sum_sub_distrib]
      rw [h1, h, RH.EdgeModes.step_const]; ring)
  have hi := congrFun hu i
  have hj := congrFun hu j
  simp only [Pi.zero_apply, sub_eq_zero] at hi hj
  rw [hi, hj]

/-- **Light is alone**: a complex wave with the value `q + 1` is the same everywhere. -/
theorem light_alone (hR : F.Ramanujan) (hq : 2 ≤ F.q) {f : ι → ℂ} (h : B F *ᵥ f = ((F.q : ℂ) + 1) • f) (i j : ι) : f i = f j := by
  have e : ((F.q : ℂ) + 1) = (((F.q : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [e] at h
  exact Complex.ext (real_alone F hR hq (parts F h).1 i j) (real_alone F hR hq (parts F h).2 i j)

/-- A real wave with the value `−(q + 1)` is zero. -/
theorem real_no_dark (hR : F.Ramanujan) (hq : 2 ≤ F.q) {f : ι → ℝ} (h : ∀ i, RH.EdgeModes.step F f i = -((F.q : ℝ) + 1) * f i) : f = 0 := by
  refine RH.EdgeModes.eq_zero_of_eigen F hR hq f ?_ (-((F.q : ℝ) + 1)) (by ring) h
  have h1 := RH.EdgeModes.weighted_sum_step F f
  simp only [h] at h1
  have e : ∑ i, F.mass i * (-((F.q : ℝ) + 1) * f i) = -((F.q : ℝ) + 1) * ∑ i, F.mass i * f i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e] at h1
  have hq1 : (0 : ℝ) < (F.q : ℝ) + 1 := by positivity
  nlinarith

/-- **There is no light of the opposite value**: no wave has the value `−(q + 1)`. -/
theorem no_dark_light (hR : F.Ramanujan) (hq : 2 ≤ F.q) {f : ι → ℂ} (h : B F *ᵥ f = (-((F.q : ℂ) + 1)) • f) : f = 0 := by
  have e : -((F.q : ℂ) + 1) = ((-((F.q : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [e] at h
  have h1 := real_no_dark F hR hq (parts F h).1
  have h2 := real_no_dark F hR hq (parts F h).2
  exact funext fun i => Complex.ext (congrFun h1 i) (congrFun h2 i)

/-- **No mirror with the sign keeps the step**: an antilinear `J` that commutes with the step has `J (J 1) = |c|²`, never `−1`. -/
theorem no_quaternion [Nonempty ι] (hR : F.Ramanujan) (hq : 2 ≤ F.q) (J : (ι → ℂ) →ₛₗ[starRingEnd ℂ] (ι → ℂ)) (hB : ∀ v, J (B F *ᵥ v) = B F *ᵥ J v) : ¬∀ v, J (J v) = -v := fun h => by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1 : B F *ᵥ J 1 = ((F.q : ℂ) + 1) • J 1 := by
    rw [← hB, B_one, map_smulₛₗ]; simp
  have h2 : J 1 = J 1 i₀ • (1 : ι → ℂ) := funext fun i => by
    rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; exact light_alone F hR hq h1 i i₀
  exact (Kramers.one_state_has_none J (fun h0 => by simpa using congrFun h0 i₀) h2).2 (h 1)

/-- **The step has no grading at all**: no `g` with `g² = 1` has `g B = −B g`. -/
theorem no_grading [Nonempty ι] [DecidableEq ι] (hR : F.Ramanujan) (hq : 2 ≤ F.q) (g : Matrix ι ι ℂ) (hg : g * g = 1) : g * B F ≠ -(B F * g) := fun h => by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1 : B F *ᵥ (g *ᵥ 1) = (-((F.q : ℂ) + 1)) • (g *ᵥ 1) := by
    have e : B F * g = -(g * B F) := by rw [h, neg_neg]
    rw [mulVec_mulVec, e, neg_mulVec, ← mulVec_mulVec, B_one, mulVec_smul, neg_smul]
  have h2 := no_dark_light F hR hq h1
  have h3 : (1 : ι → ℂ) = 0 := by
    rw [← one_mulVec (1 : ι → ℂ), ← hg, ← mulVec_mulVec, h2, mulVec_zero]
  simpa using congrFun h3 i₀

/-! ## The Dirac operator on the curves and the edges -/

/-- The oriented edges between different places. -/
abbrev Arrow := {e : ι × ι // e.1 ≠ e.2 ∧ F.count e.1 e.2 ≠ 0}

/-- The differential: what a function gains along an edge. -/
def d [DecidableEq ι] : Matrix (Arrow F) ι ℂ := fun e i => (if e.1.2 = i then 1 else 0) - (if e.1.1 = i then 1 else 0)

theorem d_mulVec [DecidableEq ι] (f : ι → ℂ) (e : Arrow F) : (d F *ᵥ f) e = f e.1.2 - f e.1.1 := by
  simp only [mulVec, dotProduct, d, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

theorem count_symm {i j : ι} (h : F.count i j ≠ 0) : F.count j i ≠ 0 := fun h0 => by
  have h1 := F.balance i j
  rw [h0, Nat.cast_zero, mul_zero] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact (F.mass_pos i).ne' h2
  · exact h (by exact_mod_cast h2)

/-- The network as a graph. -/
def net : SimpleGraph ι where
  Adj i j := i ≠ j ∧ F.count i j ≠ 0
  symm := ⟨fun _ _ h => ⟨h.1.symm, count_symm F h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem net_connected [Nonempty ι] (hR : F.Ramanujan) (hq : 2 ≤ F.q) : (net F).Connected := by
  classical
  refine ⟨fun x y => ?_⟩
  have h := RH.EdgeModes.connected_of_ramanujan F hR hq (fun z => if (net F).Reachable x z then 1 else 0) (fun i j hij => by
    by_cases e : i = j
    · rw [e]
    · have a : (net F).Adj i j := ⟨e, hij⟩
      have : (net F).Reachable x i ↔ (net F).Reachable x j := ⟨fun r => r.trans a.reachable, fun r => r.trans a.reachable.symm⟩
      simp only [this]) x y
  by_contra hn
  simp [hn] at h

/-- **Three places or more have more oriented edges than places.** -/
theorem more_arrows [Nonempty ι] [DecidableEq ι] (hR : F.Ramanujan) (hq : 2 ≤ F.q) (h3 : 3 ≤ Fintype.card ι) : Fintype.card ι < Fintype.card (Arrow F) := by
  classical
  have h1 := (net_connected F hR hq).card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card] at h1
  have h2 := (net F).dart_card_eq_twice_card_edges
  have e : Fintype.card (net F).Dart = Fintype.card (Arrow F) := Fintype.card_congr
    { toFun := fun a => ⟨a.toProd, a.adj⟩
      invFun := fun a => ⟨a.1, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  omega

theorem arrows_alone [DecidableEq ι] (hR : F.Ramanujan) (hq : 2 ≤ F.q) (f : ι → ℂ) (hf : d F *ᵥ f = 0) (i j : ι) : f i = f j := by
  classical
  have h := RH.EdgeModes.connected_of_ramanujan F hR hq (fun k => if f k = f j then 1 else 0) (fun a b hab => by
    by_cases e : a = b
    · rw [e]
    · have := congrFun hf ⟨(a, b), e, hab⟩
      rw [d_mulVec, Pi.zero_apply, sub_eq_zero] at this
      simp only at this
      rw [this]) i j
  by_contra hn
  simp [hn] at h

/-- **The network's Dirac operator can have KO-dimension 0 and no other**, for every network with Ramanujan's bound and three places or more, and any weights in `d*`. -/
theorem only_ko_zero_family [DecidableEq ι] (hR : F.Ramanujan) (hq : 2 ≤ F.q) (h3 : 3 ≤ Fintype.card ι) (ds : Matrix ι (Arrow F) ℂ)
    {J : (ι ⊕ Arrow F → ℂ) →ₛₗ[starRingEnd ℂ] (ι ⊕ Arrow F → ℂ)} {ε ε' ε'' : ℝ} (h1 : ε = 1 ∨ ε = -1) (h2 : ε' = 1 ∨ ε' = -1) (h4 : ε'' = 1 ∨ ε'' = -1)
    (h : NetworkKO.Signs J (NetworkKO.dirac ds (d F)) NetworkKO.grade ε ε' ε'') : ε = 1 ∧ ε'' = 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  exact NetworkKO.only_zero (more_arrows F hR hq h3).ne (funext fun e => by rw [d_mulVec]; simp) (arrows_alone F hR hq) h1 h2 h4 h

end Family

/-! ## At every prime level -/

section Level

open ModularCurve

variable (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p) [DecidableEq (IsLocalRing.ResidueField A)]
  [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]

/-- The Hecke step at `ℓ` on the supersingular curves of the prime `p`, over `ℂ`. -/
def hecke : Matrix ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ℂ :=
  fun x y => (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ) y x : ℂ)

include hp hA hℓp

/-- **At every prime level no mirror with the sign keeps the Hecke step.** -/
theorem no_quaternion_every_level [Nonempty ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (J : (↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ) →ₛₗ[starRingEnd ℂ] (↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℂ))
    (hJ : ∀ v, J (hecke p A ℓ *ᵥ v) = hecke p A ℓ *ᵥ J v) : ¬∀ v, J (J v) = -v := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ)
  have e : hecke p A ℓ = B F := by ext x y; simp only [hecke, B, ← hc]; push_cast; rfl
  rw [e] at hJ
  exact no_quaternion F hR (by rw [hq]; exact ℓ.2.two_le) J hJ

/-- **At every prime level the Hecke step has no grading.** -/
theorem no_grading_every_level [Nonempty ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (g : Matrix ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ℂ) (hg : g * g = 1) :
    g * hecke p A ℓ ≠ -(hecke p A ℓ * g) := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ)
  have e : hecke p A ℓ = B F := by ext x y; simp only [hecke, B, ← hc]; push_cast; rfl
  rw [e]
  exact no_grading F hR (by rw [hq]; exact ℓ.2.two_le) g hg

/-- **At every prime level with three curves or more the Dirac operator of the network can have KO-dimension 0 and no other.** The network `F` has the Hecke matrix for its counts. -/
theorem only_ko_zero_every_level (h3 : 3 ≤ Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))) :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), B F = hecke p A ℓ ∧
      ∀ (ds : Matrix ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) (Arrow F) ℂ)
        (J : (↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ⊕ Arrow F → ℂ) →ₛₗ[starRingEnd ℂ] (↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ⊕ Arrow F → ℂ)) (ε ε' ε'' : ℝ),
        (ε = 1 ∨ ε = -1) → (ε' = 1 ∨ ε' = -1) → (ε'' = 1 ∨ ε'' = -1) → NetworkKO.Signs J (NetworkKO.dirac ds (d F)) NetworkKO.grade ε ε' ε'' → ε = 1 ∧ ε'' = 1 := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp (RH.FltInputs.modularCurve_heckeAlphaCIntegral_unconditional _ 1 ℓ)
    (RH.FltInputs.modularCurve_heckeBetaCIntegral_unconditional _ 1 ℓ)
  refine ⟨F, by ext x y; simp only [hecke, B, ← hc]; push_cast; rfl, fun ds J ε ε' ε'' h1 h2 h4 h => ?_⟩
  exact only_ko_zero_family F hR (by rw [hq]; exact ℓ.2.two_le) h3 ds h1 h2 h4 h

end Level

end RH.NightQuantum.EveryLevelKO

#print axioms RH.NightQuantum.EveryLevelKO.light_alone
#print axioms RH.NightQuantum.EveryLevelKO.no_dark_light
#print axioms RH.NightQuantum.EveryLevelKO.no_quaternion
#print axioms RH.NightQuantum.EveryLevelKO.no_grading
#print axioms RH.NightQuantum.EveryLevelKO.only_ko_zero_family
#print axioms RH.NightQuantum.EveryLevelKO.no_quaternion_every_level
#print axioms RH.NightQuantum.EveryLevelKO.no_grading_every_level
#print axioms RH.NightQuantum.EveryLevelKO.only_ko_zero_every_level
