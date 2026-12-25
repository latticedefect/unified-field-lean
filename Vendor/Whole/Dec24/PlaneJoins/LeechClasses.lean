import Mathlib
import Vendor.Whole.Dec24.PlaneJoins.Rank24Steps
import Vendor.Whole.Dec24.PlaneJoins.LeechTheta
import Vendor.Dec12.SSGenus
import Definitions.Def_U64_BrandtGenus

/-!
# The classes of `Λ/2Λ` and the Leech row of the rank-24 table as a count of steps

Tom, 2026-12-24: "yea you have a list deploy an agent for each to serach everything in the tree" (the sequel of
`RH.PlaneJoins.Rank24Steps`).

The Leech lattice is `leechQ ⊂ ℚ²⁴` with `½ x · y`; in the coordinates of its generator matrix `RH.LeechLattice.leechM` it is
`ℤ²⁴` with the Gram matrix `RH.LeechLattice.leechGram` (`lv`, `halfDot_lv`). Then:

* **`two_classes`** (the classes of `Λ/2Λ`). Two vectors of norm at most 8 in one class mod `2Λ` are equal, opposite, or
  orthogonal of norm 8 (`class_le_eight`, from the minimum 4). With the shell counts `196560`, `16773120`, `398034000`
  (`shell_counts`, from `RH.PlaneJoins.leechQ_shell` and `RH.LeechLock.leech_coeff_thermo47`) and the bound of 48 for a set
  of pairwise orthogonal or opposite vectors (`frame_le`, linear independence in `ℚ²⁴`):
  `1 + 196560/2 + 16773120/2 + 398034000/48 = 2²⁴`, so every class mod 2 has a vector of norm at most 8, there are `98280`
  norm-4 classes, `8386560` norm-6 classes and `8292375` norm-8 classes, and each norm-8 class is a frame of exactly 48.
* **`kneserL'_two_eq`**, **`two_class_of_L'_eq`**: for every even unimodular lattice, a Kneser 2-neighbour depends only on
  the class of `v` mod `2L`, and distinct classes give distinct neighbours.
* **`step_class`**: every 2-step from `Λ` is along a norm-4 or a norm-8 class (the zero class and the norm-6 classes have
  no admissible lift).
* **`nu_iso_leech`**: along a norm-4 class the neighbour is `Λ` (`kneser_two_refl`). **`nu_roots`**: along a norm-8 class
  its roots are exactly the halves of the 48 frame vectors, so it has `48` roots (`nu_rL_one`) and is not `Λ`.
* **`leech_row_count`**: the lattices reached from `Λ` by a 2-step are those two kinds and nothing else, `98280` of the
  first (all isometric to `Λ`) and `8292375` of the second (each with 48 roots): the two nonzero entries
  `nbr24Two 23 23`, `nbr24Two 23 22` of `RH.ShtukaThree.nbr24Two`, counted from the lattice.
* **`ssGenus_connected`**, **`ssGenus_counted`**: at every level `N` and every prime `ℓ` away from the characteristic,
  once the supersingular Hecke matrix is the Brandt matrix along a matching (the conclusion of
  `RH.GluedGenus.hecke_eq_heckeAt_brandtGenus_vendored`), connectivity and the counted entries of `brandtGenus` carry to
  `ssGenus`.

Not here: that a lattice with 48 roots reached from `Λ` is `N(A₁²⁴) = latA golayLeech` (it needs the frame coordinates
and the uniqueness of the Golay code); the other 22 rows.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

namespace RH.PlaneJoins

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.GluedGenus RH.CodeLadder RH.LeechLattice
open RH.ShtukaThree (nbr24Two)

-- an imported port makes the classical instances global; `decide` needs the computable ones
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. Kneser 2-neighbours depend only on the class of `v` mod `2L` -/

section Shift

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V}

/-- If `v` and `v + 2u` both have norm in `8ℤ`, then `u` is in Kneser's `M` for `v`. -/
theorem shift_mem_M (hB : ∀ x y, B x y = B y x) {L : AddSubgroup V} (hint : IsIntegral B L) (hev : IsEven B L)
    {v u : V} (hv : v ∈ L) (hu : u ∈ L) {z z' : ℤ} (hvv : B v v = 8 * z)
    (hvv' : B (v + (2 : ℚ) • u) (v + (2 : ℚ) • u) = 8 * z') : u ∈ kneserM B L 2 v := by
  obtain ⟨c, hc⟩ := hint u hu v hv
  obtain ⟨e, he⟩ := hev u hu
  have huv : B v u = c := by rw [hB, hc]
  have hexp : B (v + (2 : ℚ) • u) (v + (2 : ℚ) • u) = 8 * z + 4 * c + 8 * e := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hvv, hc, huv, he]
    ring
  have h1 : ((c : ℤ) : ℚ) = ((2 * (z' - z - e) : ℤ) : ℚ) := by
    push_cast
    linarith
  have h2 : c = 2 * (z' - z - e) := by exact_mod_cast h1
  refine ⟨hu, z' - z - e, ?_⟩
  rw [hc, h2]
  push_cast
  ring

theorem kneserL'_two_le (hB : ∀ x y, B x y = B y x) {L : AddSubgroup V} (hint : IsIntegral B L) (hev : IsEven B L)
    {v u : V} (hv : v ∈ L) (hu : u ∈ L) {z z' : ℤ} (hvv : B v v = 8 * z)
    (hvv' : B (v + (2 : ℚ) • u) (v + (2 : ℚ) • u) = 8 * z') :
    kneserL' B L 2 (v + (2 : ℚ) • u) ≤ kneserL' B L 2 v := by
  have huM := shift_mem_M hB hint hev hv hu hvv hvv'
  unfold kneserL'
  refine sup_le ?_ ?_
  · rintro x ⟨hx, k, hk⟩
    obtain ⟨s, hs⟩ := hint x hx u hu
    refine AddSubgroup.mem_sup_left ⟨hx, k - s, ?_⟩
    have : B x (v + (2 : ℚ) • u) = B x v + 2 * B x u := by rw [map_add, map_smul, smul_eq_mul]
    rw [this, hs] at hk
    push_cast at hk ⊢
    linarith
  · rw [AddSubgroup.zmultiples_le]
    have e1 : ((2 : ℕ) : ℚ)⁻¹ • (v + (2 : ℚ) • u) = ((2 : ℕ) : ℚ)⁻¹ • v + u := by
      rw [smul_add, smul_smul]
      norm_num
    rw [e1]
    exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _))
      (AddSubgroup.mem_sup_left huM)

/-- **A 2-neighbour depends only on the class of `v` mod `2L`.** -/
theorem kneserL'_two_eq (hB : ∀ x y, B x y = B y x) {L : AddSubgroup V} (hint : IsIntegral B L) (hev : IsEven B L)
    {v u : V} (hv : v ∈ L) (hu : u ∈ L) {z z' : ℤ} (hvv : B v v = 8 * z)
    (hvv' : B (v + (2 : ℚ) • u) (v + (2 : ℚ) • u) = 8 * z') :
    kneserL' B L 2 (v + (2 : ℚ) • u) = kneserL' B L 2 v := by
  refine le_antisymm (kneserL'_two_le hB hint hev hv hu hvv hvv') ?_
  have hv' : v + (2 : ℚ) • u ∈ L := by
    refine L.add_mem hv ?_
    rw [show (2 : ℚ) • u = (2 : ℤ) • u by rw [← Int.cast_smul_eq_zsmul ℚ]; norm_num]
    exact L.zsmul_mem hu 2
  have e : v + (2 : ℚ) • u + (2 : ℚ) • (-u) = v := by module
  have h := kneserL'_two_le hB hint hev hv' (L.neg_mem hu) hvv' (z' := z) (by rw [e, hvv])
  rwa [e] at h

/-- The same for two steps of a lattice at `2`. -/
theorem step_L'_eq (K K' : KneserData B) (hL : K'.L = K.L) (hp : K.p = 2) (hp' : K'.p = 2) {u : V} (hu : u ∈ K.L)
    (hv : K'.v = K.v + (2 : ℚ) • u) : K'.L' = K.L' := by
  obtain ⟨z, hz⟩ := K.hvv
  obtain ⟨z', hz'⟩ := K'.hvv
  have h8 : B K.v K.v = 8 * z := by rw [hz, hp]; push_cast; ring
  have h8' : B (K.v + (2 : ℚ) • u) (K.v + (2 : ℚ) • u) = 8 * z' := by rw [← hv, hz', hp']; push_cast; ring
  show kneserL' B K'.L K'.p K'.v = kneserL' B K.L K.p K.v
  rw [hL, hp, hp', hv]
  exact kneserL'_two_eq K.symm K.integral K.even K.hv hu h8 h8'

/-- **For a lattice equal to its dual, distinct classes give distinct 2-neighbours.** -/
theorem two_class_of_L'_eq {K₀ : AddSubgroup V} (hdual : ∀ q : V, (∀ x ∈ K₀, ∃ z : ℤ, B x q = z) → q ∈ K₀) (K K' : KneserData B)
    (hL : K.L = K₀) (hL' : K'.L = K₀) (hp : K.p = 2) (hp' : K'.p = 2) (h : K'.L' = K.L') :
    ∃ u ∈ K₀, K'.v = K.v + (2 : ℚ) • u := by
  have hM : K'.M = K.M := by rw [← K.inf_eq, ← K'.inf_eq, hL, hL', h]
  have hpar : ∀ x ∈ K₀, ((∃ z : ℤ, B x K.v = 2 * z) ↔ (∃ z : ℤ, B x K'.v = 2 * z)) := by
    intro x hx
    have e1 : x ∈ K.M ↔ ∃ z : ℤ, B x K.v = 2 * z := by
      show (x ∈ K.L ∧ ∃ z : ℤ, B x K.v = K.p * z) ↔ _
      rw [hp, hL]
      push_cast
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    have e2 : x ∈ K'.M ↔ ∃ z : ℤ, B x K'.v = 2 * z := by
      show (x ∈ K'.L ∧ ∃ z : ℤ, B x K'.v = K'.p * z) ↔ _
      rw [hp', hL']
      push_cast
      exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    rw [← e1, ← e2, hM]
  refine ⟨(2 : ℚ)⁻¹ • (K'.v - K.v), hdual _ fun x hx => ?_, by module⟩
  obtain ⟨a, ha⟩ := K.integral x (hL ▸ hx) K.v K.hv
  obtain ⟨b, hb⟩ := K'.integral x (hL' ▸ hx) K'.v K'.hv
  have hab := hpar x hx
  rw [ha, hb] at hab
  have hdv : ∃ t : ℤ, b - a = 2 * t := by
    rcases Int.even_or_odd' a with ⟨m, rfl | rfl⟩ <;> rcases Int.even_or_odd' b with ⟨n, rfl | rfl⟩
    · exact ⟨n - m, by ring⟩
    · exfalso
      obtain ⟨z, hz⟩ := hab.1 ⟨m, by push_cast; ring⟩
      have : ((2 * n + 1 : ℤ) : ℚ) = ((2 * z : ℤ) : ℚ) := by push_cast at hz ⊢; linarith
      have := (by exact_mod_cast this : (2 * n + 1 : ℤ) = 2 * z)
      omega
    · exfalso
      obtain ⟨z, hz⟩ := hab.2 ⟨n, by push_cast; ring⟩
      have : ((2 * m + 1 : ℤ) : ℚ) = ((2 * z : ℤ) : ℚ) := by push_cast at hz ⊢; linarith
      have := (by exact_mod_cast this : (2 * m + 1 : ℤ) = 2 * z)
      omega
    · exact ⟨n - m, by ring⟩
  obtain ⟨t, ht⟩ := hdv
  refine ⟨t, ?_⟩
  rw [map_smul, smul_eq_mul, map_sub, ha, hb]
  have : ((b - a : ℤ) : ℚ) = ((2 * t : ℤ) : ℚ) := by rw [ht]
  push_cast at this
  linarith

/-- If `x ∈ L` has norm in `8ℤ` and `x ≡ K.v` mod `2L`, then `x/2` lies in the 2-neighbour. -/
theorem half_mem_L' (K : KneserData B) (hp : K.p = 2) {x u : V} (hu : u ∈ K.L) (hx : x = K.v + (2 : ℚ) • u)
    {z' : ℤ} (hxx : B x x = 8 * z') : (2 : ℚ)⁻¹ • x ∈ K.L' := by
  obtain ⟨z, hz⟩ := K.hvv
  have h8 : B K.v K.v = 8 * z := by rw [hz, hp]; push_cast; ring
  have huM := shift_mem_M K.symm K.integral K.even K.hv hu h8 (hx ▸ hxx)
  have hM : u ∈ K.M := by
    show u ∈ kneserM B K.L K.p K.v
    rw [hp]
    exact huM
  have e : (2 : ℚ)⁻¹ • x = K.w + u := by
    show _ = (K.p : ℚ)⁻¹ • K.v + u
    rw [hx, hp]
    push_cast
    module
  rw [e]
  exact K.L'.add_mem K.w_mem_L' (K.M_le_L' hM)

end Shift

/-! ## 2. The Leech lattice in the coordinates of its generator matrix -/

/-- `c ↦ ½ (c · leechM)`: `ℤ²⁴ → leechQ`. -/
def lv : (Fin 24 → ℤ) →+ (Fin 24 → ℚ) :=
  ((DistribSMul.toAddMonoidHom (Fin 24 → ℚ) ((2 : ℚ)⁻¹)).comp (toQ 24)).comp
    (Matrix.vecMulLinear leechM).toAddMonoidHom

theorem lv_apply (c : Fin 24 → ℤ) : lv c = hq (c ᵥ* leechM) := rfl

theorem lv_mem (c : Fin 24 → ℤ) : lv c ∈ leechQ := hq_mem (mem_leechInt.2 ⟨c, rfl⟩)

theorem lv_surj {q : Fin 24 → ℚ} (h : q ∈ leechQ) : ∃ c, lv c = q := by
  obtain ⟨x, hx, rfl⟩ := mem_leechQ.1 h
  obtain ⟨c, rfl⟩ := mem_leechInt.1 hx
  exact ⟨c, rfl⟩

theorem vecMul_leechM_inj {c d : Fin 24 → ℤ} (h : c ᵥ* leechM = d ᵥ* leechM) : c = d := by
  have h1 := congrArg (fun x => x ᵥ* leechN) h
  simp only [Matrix.vecMul_vecMul, leechM_mul_N, Matrix.vecMul_smul, Matrix.vecMul_one] at h1
  exact smul_right_injective (Fin 24 → ℤ) (by norm_num : (8 : ℤ) ≠ 0) h1

theorem lv_inj : Function.Injective lv := by
  intro c d h
  rw [lv_apply, lv_apply, hq, hq] at h
  exact vecMul_leechM_inj (toQ_injective (smul_right_injective _ (by norm_num : (2 : ℚ)⁻¹ ≠ 0) h))

/-- The Gram form of the Leech lattice in these coordinates. -/
def bG (c d : Fin 24 → ℤ) : ℤ := c ⬝ᵥ (leechGram *ᵥ d)

/-- Its norm. -/
def Q (c : Fin 24 → ℤ) : ℤ := bG c c

theorem leechGram_symm : leechGramᵀ = leechGram := by decide +kernel

theorem bG_symm (c d : Fin 24 → ℤ) : bG c d = bG d c := by
  rw [bG, bG, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, leechGram_symm, dotProduct_comm]

theorem leech_dot (c d : Fin 24 → ℤ) : (c ᵥ* leechM) ⬝ᵥ (d ᵥ* leechM) = 8 * bG c d := by
  rw [← Matrix.mulVec_transpose leechM d, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, leech_gram,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, bG]

/-- **The form of `leechQ` is the Gram form.** -/
theorem halfDot_lv (c d : Fin 24 → ℤ) : halfDot 24 (lv c) (lv d) = (bG c d : ℚ) := by
  rw [lv_apply, lv_apply, hq, hq, halfDot_leechQ, leech_dot]
  push_cast
  ring

theorem bG_add_left (x y z : Fin 24 → ℤ) : bG (x + y) z = bG x z + bG y z := by
  simp [bG, add_dotProduct]

theorem bG_add_right (x y z : Fin 24 → ℤ) : bG x (y + z) = bG x y + bG x z := by
  simp [bG, Matrix.mulVec_add, dotProduct_add]

theorem bG_neg_left (x y : Fin 24 → ℤ) : bG (-x) y = -bG x y := by simp [bG, neg_dotProduct]

theorem bG_neg_right (x y : Fin 24 → ℤ) : bG x (-y) = -bG x y := by simp [bG, Matrix.mulVec_neg, dotProduct_neg]

theorem bG_smul_left (k : ℤ) (x y : Fin 24 → ℤ) : bG (k • x) y = k * bG x y := by
  unfold bG
  rw [smul_dotProduct, smul_eq_mul]

theorem bG_smul_right (k : ℤ) (x y : Fin 24 → ℤ) : bG x (k • y) = k * bG x y := by
  unfold bG
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

theorem Q_add (x y : Fin 24 → ℤ) : Q (x + y) = Q x + 2 * bG x y + Q y := by
  unfold Q
  rw [bG_add_left, bG_add_right, bG_add_right, bG_symm y x]
  ring

theorem Q_neg (x : Fin 24 → ℤ) : Q (-x) = Q x := by
  unfold Q
  rw [bG_neg_left, bG_neg_right, neg_neg]

theorem Q_zero : Q 0 = 0 := by simp [Q, bG]

/-- The minimum: a nonzero vector has norm at least 4. -/
theorem Q_min {c : Fin 24 → ℤ} (h : c ≠ 0) : 4 ≤ Q c := by
  have hne : c ᵥ* leechM ≠ 0 := fun h0 => h (vecMul_leechM_inj (by rw [h0, Matrix.zero_vecMul]))
  have := leechInt_min _ (mem_leechInt.2 ⟨c, rfl⟩) hne
  rw [leech_dot] at this
  unfold Q
  omega

theorem Q_even (c : Fin 24 → ℤ) : ∃ e, Q c = 2 * e := by
  obtain ⟨e, he⟩ := leech_even_unimodular.2.1 c
  exact ⟨e, he⟩

/-! ## 3. Two vectors of norm at most 8 in one class mod 2 -/

/-- **Two vectors of norm at most 8 in one class mod `2Λ` are equal, opposite, or orthogonal of norm 8.** -/
theorem class_le_eight {c d e : Fin 24 → ℤ} (he : c - d = (2 : ℤ) • e) (hc : Q c ≤ 8) (hd : Q d ≤ 8) :
    c = d ∨ c = -d ∨ (Q c = 8 ∧ Q d = 8 ∧ bG c d = 0) := by
  obtain ⟨t, ht⟩ : ∃ t, t = e + d := ⟨_, rfl⟩
  have hc' : c = t + e := by
    funext i
    have := congrFun he i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [ht, Pi.add_apply]
    linarith
  have hd' : d = t + -e := by
    funext i
    simp only [ht, Pi.add_apply, Pi.neg_apply]
    ring
  have hQc : Q c = Q t + 2 * bG t e + Q e := by rw [hc', Q_add]
  have hQd : Q d = Q t - 2 * bG t e + Q e := by rw [hd', Q_add, Q_neg, bG_neg_right]; ring
  have hbcd : bG c d = Q t - Q e := by
    rw [hc', hd']
    simp only [bG_add_left, bG_add_right, bG_neg_right, bG_symm e t]
    unfold Q
    ring
  by_cases he0 : e = 0
  · left
    have : c - d = 0 := by rw [he, he0, smul_zero]
    exact sub_eq_zero.1 this
  by_cases ht0 : t = 0
  · right; left
    rw [hc', hd', ht0]
    simp
  · right; right
    have h1 := Q_min he0
    have h2 := Q_min ht0
    refine ⟨by omega, by omega, by omega⟩

/-- Two vectors of norm at most 8 in one class have the same norm. -/
theorem class_Q_eq {c d e : Fin 24 → ℤ} (he : c - d = (2 : ℤ) • e) (hc : Q c ≤ 8) (hd : Q d ≤ 8) : Q c = Q d := by
  rcases class_le_eight he hc hd with rfl | rfl | ⟨h1, h2, -⟩
  · rfl
  · exact Q_neg d
  · rw [h1, h2]

/-! ## 4. The class map and the shells -/

/-- The class mod 2. -/
def pi2 (c : Fin 24 → ℤ) : Fin 24 → ZMod 2 := fun i => (c i : ZMod 2)

theorem pi2_eq_iff {c d : Fin 24 → ℤ} : pi2 c = pi2 d ↔ ∃ e, c - d = (2 : ℤ) • e := by
  constructor
  · intro h
    have hd : ∀ i, (2 : ℤ) ∣ c i - d i := fun i => by
      have h1 := congrFun h i
      simp only [pi2] at h1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 (by push_cast; rw [h1, sub_self])
    choose e he using hd
    exact ⟨e, funext fun i => by simp [he i]⟩
  · rintro ⟨e, he⟩
    funext i
    have h1 := congrFun he i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : c i = d i + 2 * e i := by linarith
    show (c i : ZMod 2) = d i
    rw [h2]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, add_zero]

theorem pi2_neg (c : Fin 24 → ℤ) : pi2 (-c) = pi2 c := pi2_eq_iff.2 ⟨-c, by funext i; simp; ring⟩

/-- The shell of norm `2k`. -/
def shellC (k : ℕ) : Set (Fin 24 → ℤ) := {c | Q c = 2 * k}

theorem shellL_eq (k : ℕ) : shellL leechQ k = lv '' shellC k := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨c, rfl⟩ := lv_surj hx
    refine ⟨c, ?_, rfl⟩
    rw [halfDot_lv] at h
    show Q c = 2 * k
    exact_mod_cast h
  · rintro ⟨c, hc, rfl⟩
    refine ⟨lv_mem c, ?_⟩
    rw [halfDot_lv]
    have : Q c = 2 * k := hc
    unfold Q at this
    exact_mod_cast this

theorem rL_eq_ncard (k : ℕ) : rL leechQ k = (shellC k).ncard := by
  rw [rL, shellL_eq, Set.ncard_image_of_injective _ lv_inj]

/-- **The shells of norm 4, 6, 8**: `196560`, `16773120`, `398034000`. -/
theorem shell_counts :
    (shellC 2).ncard = 196560 ∧ (shellC 3).ncard = 16773120 ∧ (shellC 4).ncard = 398034000 := by
  obtain ⟨-, -, h3, h4⟩ := RH.LeechLock.leech_coeff_thermo47
  have e3 := leechQ_shell 3
  have e4 := leechQ_shell 4
  rw [h3] at e3
  rw [h4] at e4
  rw [← rL_eq_ncard, ← rL_eq_ncard, ← rL_eq_ncard, leechQ_shell_two]
  exact ⟨rfl, by exact_mod_cast e3, by exact_mod_cast e4⟩

theorem shellC_finite {k : ℕ} (hk : (shellC k).ncard ≠ 0) : (shellC k).Finite := Set.finite_of_ncard_ne_zero hk

theorem shellC_zero : shellC 0 = {0} := by
  ext c
  simp only [shellC, Set.mem_setOf_eq, Set.mem_singleton_iff, Nat.cast_zero, mul_zero]
  constructor
  · intro h
    by_contra h0
    have := Q_min h0
    omega
  · rintro rfl
    exact Q_zero

/-! ## 5. A frame has at most 48 vectors -/

/-- **A set of norm-8 vectors, closed under `−`, pairwise equal, opposite or orthogonal, has at most 48 elements.** -/
theorem frame_le (s : Finset (Fin 24 → ℤ)) (hQ : ∀ c ∈ s, Q c = 8) (hneg : ∀ c ∈ s, -c ∈ s)
    (horth : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → c ≠ -d → bG c d = 0) : s.card ≤ 48 := by
  classical
  let pos : (Fin 24 → ℤ) → Prop := fun x => ∃ i, 0 < x i ∧ ∀ j, j < i → x j = 0
  have hcover : ∀ x : Fin 24 → ℤ, x ≠ 0 → pos x ∨ pos (-x) := by
    intro x hx
    have hT : (Finset.univ.filter fun i => x i ≠ 0).Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    set i := (Finset.univ.filter fun i => x i ≠ 0).min' hT with hi
    have hxi : x i ≠ 0 := (Finset.mem_filter.1 (Finset.min'_mem _ hT)).2
    have hlt : ∀ j, j < i → x j = 0 := by
      intro j hj
      by_contra hj0
      have := Finset.min'_le (Finset.univ.filter fun i => x i ≠ 0) j (by simp [hj0])
      exact absurd hj (not_lt.2 this)
    rcases lt_or_gt_of_ne hxi with h | h
    · right
      exact ⟨i, by simpa using h, fun j hj => by simp [hlt j hj]⟩
    · left
      exact ⟨i, h, hlt⟩
  have hnot : ∀ x, pos x → pos (-x) → False := by
    rintro x ⟨i, hi, hzi⟩ ⟨i', hi', hzi'⟩
    simp only [Pi.neg_apply, Left.neg_pos_iff, neg_eq_zero] at hi' hzi'
    rcases lt_trichotomy i i' with h | rfl | h
    · rw [hzi' i h] at hi
      exact lt_irrefl _ hi
    · exact lt_asymm hi hi'
    · rw [hzi i' h] at hi'
      exact lt_irrefl _ hi'
  let P := s.filter pos
  have hsub : s ⊆ P ∪ P.image Neg.neg := by
    intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      have := hQ 0 hc
      rw [Q_zero] at this
      omega
    rcases hcover c hc0 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hc, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨-c, Finset.mem_filter.2 ⟨hneg c hc, h⟩, neg_neg c⟩)
  have hP : P.card ≤ 24 := by
    let Gq : Matrix (Fin 24) (Fin 24) ℚ := leechGram.map (Int.cast : ℤ → ℚ)
    have hbq : ∀ c d : Fin 24 → ℤ, toQ 24 c ⬝ᵥ (Gq *ᵥ toQ 24 d) = (bG c d : ℚ) := by
      intro c d
      simp [bG, Gq, dotProduct, Matrix.mulVec, toQ_apply]
    let v : P → (Fin 24 → ℚ) := fun x => toQ 24 x.1
    have hli : LinearIndependent ℚ v := by
      rw [linearIndependent_iff']
      intro t g hsum i hi
      let f : (Fin 24 → ℚ) →ₗ[ℚ] ℚ :=
        { toFun := fun x => x ⬝ᵥ (Gq *ᵥ v i)
          map_add' := fun x y => add_dotProduct x y _
          map_smul' := fun a x => by simp [smul_dotProduct] }
      have h0 := congrArg f hsum
      rw [map_sum, map_zero] at h0
      simp only [map_smul, smul_eq_mul] at h0
      rw [Finset.sum_eq_single i] at h0
      · have hvi : f (v i) = 8 := by
          show toQ 24 i.1 ⬝ᵥ (Gq *ᵥ toQ 24 i.1) = 8
          rw [hbq]
          have := hQ i.1 (Finset.mem_filter.1 i.2).1
          unfold Q at this
          rw [this]
          norm_num
        rw [hvi] at h0
        linarith
      · intro j _ hji
        have hj := Finset.mem_filter.1 j.2
        have hi' := Finset.mem_filter.1 i.2
        have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
        have hne' : j.1 ≠ -i.1 := by
          intro h
          apply hnot i.1 hi'.2
          rw [← h]
          exact hj.2
        show g j * (toQ 24 j.1 ⬝ᵥ (Gq *ᵥ toQ 24 i.1)) = 0
        rw [hbq, horth _ hj.1 _ hi'.1 hne hne']
        simp
      · intro h
        exact absurd hi h
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_coe] at this
    exact this
  calc s.card ≤ (P ∪ P.image Neg.neg).card := Finset.card_le_card hsub
    _ ≤ P.card + (P.image Neg.neg).card := Finset.card_union_le _ _
    _ ≤ P.card + P.card := Nat.add_le_add_left Finset.card_image_le _
    _ ≤ 48 := by omega

/-! ## 6. The classes of `Λ/2Λ` -/

section Classes

theorem shell2_finite : (shellC 2).Finite := shellC_finite (by rw [shell_counts.1]; norm_num)
theorem shell3_finite : (shellC 3).Finite := shellC_finite (by rw [shell_counts.2.1]; norm_num)
theorem shell4_finite : (shellC 4).Finite := shellC_finite (by rw [shell_counts.2.2]; norm_num)

noncomputable def F2 : Finset (Fin 24 → ℤ) := shell2_finite.toFinset
noncomputable def F3 : Finset (Fin 24 → ℤ) := shell3_finite.toFinset
noncomputable def F4 : Finset (Fin 24 → ℤ) := shell4_finite.toFinset

theorem mem_F2 {c : Fin 24 → ℤ} : c ∈ F2 ↔ Q c = 4 := by
  rw [F2, Set.Finite.mem_toFinset]; show Q c = 2 * (2 : ℕ) ↔ _; norm_num
theorem mem_F3 {c : Fin 24 → ℤ} : c ∈ F3 ↔ Q c = 6 := by
  rw [F3, Set.Finite.mem_toFinset]; show Q c = 2 * (3 : ℕ) ↔ _; norm_num
theorem mem_F4 {c : Fin 24 → ℤ} : c ∈ F4 ↔ Q c = 8 := by
  rw [F4, Set.Finite.mem_toFinset]; show Q c = 2 * (4 : ℕ) ↔ _; norm_num

theorem card_F2 : F2.card = 196560 := by
  rw [F2, ← Set.ncard_eq_toFinset_card _ shell2_finite, shell_counts.1]
theorem card_F3 : F3.card = 16773120 := by
  rw [F3, ← Set.ncard_eq_toFinset_card _ shell3_finite, shell_counts.2.1]
theorem card_F4 : F4.card = 398034000 := by
  rw [F4, ← Set.ncard_eq_toFinset_card _ shell4_finite, shell_counts.2.2]

/-- A fibre of the class map on the norm-4 or norm-6 shell is `{c, −c}`. -/
theorem fibre_le_two (s : Finset (Fin 24 → ℤ)) (k : ℤ) (hk : k = 4 ∨ k = 6) (hs : ∀ c ∈ s, Q c = k) :
    ∀ t ∈ s.image pi2, (s.filter fun c => pi2 c = t).card ≤ 2 := by
  classical
  intro t ht
  obtain ⟨c0, hc0, rfl⟩ := Finset.mem_image.1 ht
  have hsub : s.filter (fun c => pi2 c = pi2 c0) ⊆ {c0, -c0} := by
    intro d hd
    obtain ⟨hd, hdc⟩ := Finset.mem_filter.1 hd
    obtain ⟨e, he⟩ := pi2_eq_iff.1 hdc
    have h1 := hs d hd
    have h2 := hs c0 hc0
    rcases class_le_eight he (by omega) (by omega) with rfl | rfl | ⟨h3, -, -⟩
    · simp
    · simp
    · omega
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

/-- **The classes of `Λ/2Λ`.** Every class mod 2 has a vector of norm at most 8; there are `98280` norm-4 classes, `8386560`
norm-6 classes and `8292375` norm-8 classes; each norm-8 class is a frame of exactly `48` vectors. -/
theorem two_classes :
    (∀ t : Fin 24 → ZMod 2, t = 0 ∨ t ∈ F2.image pi2 ∨ t ∈ F3.image pi2 ∨ t ∈ F4.image pi2) ∧
    (F2.image pi2).card = 98280 ∧ (F3.image pi2).card = 8386560 ∧ (F4.image pi2).card = 8292375 ∧
    ∀ t ∈ F4.image pi2, (F4.filter fun c => pi2 c = t).card = 48 := by
  classical
  -- disjointness of the images
  have hdis : ∀ (A A' : Finset (Fin 24 → ℤ)) (k k' : ℤ), k ≠ k' → k ≤ 8 → k' ≤ 8 → (∀ c ∈ A, Q c = k) →
      (∀ c ∈ A', Q c = k') → A.image pi2 ∩ A'.image pi2 = ∅ := by
    intro A A' k k' hkk hk hk' hA hA'
    refine Finset.eq_empty_of_forall_notMem fun t ht => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_inter.1 ht
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨d, hd, hcd⟩ := Finset.mem_image.1 h2
    obtain ⟨e, he⟩ := pi2_eq_iff.1 hcd
    have := class_Q_eq he (by rw [hA' d hd]; exact hk') (by rw [hA c hc]; exact hk)
    rw [hA c hc, hA' d hd] at this
    exact hkk this.symm
  have hF2 : ∀ c ∈ F2, Q c = 4 := fun c h => mem_F2.1 h
  have hF3 : ∀ c ∈ F3, Q c = 6 := fun c h => mem_F3.1 h
  have hF4 : ∀ c ∈ F4, Q c = 8 := fun c h => mem_F4.1 h
  let F0 : Finset (Fin 24 → ℤ) := {0}
  have hF0 : ∀ c ∈ F0, Q c = 0 := by intro c hc; rw [Finset.mem_singleton.1 hc, Q_zero]
  set a := (F2.image pi2).card
  set b := (F3.image pi2).card
  set c := (F4.image pi2).card
  have ha : F2.card ≤ 2 * a := Finset.card_le_mul_card_image F2 2 (fibre_le_two F2 4 (Or.inl rfl) hF2)
  have hb : F3.card ≤ 2 * b := Finset.card_le_mul_card_image F3 2 (fibre_le_two F3 6 (Or.inr rfl) hF3)
  have hfr : ∀ t ∈ F4.image pi2, (F4.filter fun x => pi2 x = t).card ≤ 48 := by
    intro t ht
    refine frame_le _ (fun x hx => hF4 x (Finset.mem_filter.1 hx).1) (fun x hx => ?_) ?_
    · obtain ⟨hx, hxt⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨mem_F4.2 (by rw [Q_neg]; exact hF4 x hx), by rw [pi2_neg, hxt]⟩
    · intro x hx y hy hxy hxy'
      obtain ⟨hx, hxt⟩ := Finset.mem_filter.1 hx
      obtain ⟨hy, hyt⟩ := Finset.mem_filter.1 hy
      obtain ⟨e, he⟩ := pi2_eq_iff.1 (hxt.trans hyt.symm)
      rcases class_le_eight he (by rw [hF4 x hx]) (by rw [hF4 y hy]) with h | h | ⟨-, -, h⟩
      · exact absurd h hxy
      · exact absurd h hxy'
      · exact h
  have hc : F4.card ≤ 48 * c := Finset.card_le_mul_card_image F4 48 hfr
  have h0 : (F0.image pi2).card = 1 := by simp [F0]
  -- the union of the images
  set U := F0.image pi2 ∪ F2.image pi2 ∪ F3.image pi2 ∪ F4.image pi2 with hU
  have hUcard : U.card = 1 + a + b + c := by
    have i1 := Finset.card_union_add_card_inter (F0.image pi2) (F2.image pi2)
    have i2 := Finset.card_union_add_card_inter (F0.image pi2 ∪ F2.image pi2) (F3.image pi2)
    have i3 := Finset.card_union_add_card_inter (F0.image pi2 ∪ F2.image pi2 ∪ F3.image pi2) (F4.image pi2)
    have d1 := hdis F0 F2 0 4 (by norm_num) (by norm_num) (by norm_num) hF0 hF2
    have d2 : (F0.image pi2 ∪ F2.image pi2) ∩ F3.image pi2 = ∅ := by
      rw [Finset.union_inter_distrib_right, hdis F0 F3 0 6 (by norm_num) (by norm_num) (by norm_num) hF0 hF3,
        hdis F2 F3 4 6 (by norm_num) (by norm_num) (by norm_num) hF2 hF3, Finset.empty_union]
    have d3 : (F0.image pi2 ∪ F2.image pi2 ∪ F3.image pi2) ∩ F4.image pi2 = ∅ := by
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
        hdis F0 F4 0 8 (by norm_num) (by norm_num) (by norm_num) hF0 hF4,
        hdis F2 F4 4 8 (by norm_num) (by norm_num) (by norm_num) hF2 hF4,
        hdis F3 F4 6 8 (by norm_num) (by norm_num) (by norm_num) hF3 hF4, Finset.empty_union, Finset.empty_union]
    rw [d1, Finset.card_empty] at i1
    rw [d2, Finset.card_empty] at i2
    rw [d3, Finset.card_empty] at i3
    rw [hU]
    omega
  have hUle : U.card ≤ 2 ^ 24 := by
    have := Finset.card_le_univ U
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
    exact this
  rw [card_F2] at ha
  rw [card_F3] at hb
  rw [card_F4] at hc
  have ea : a = 98280 := by omega
  have eb : b = 8386560 := by omega
  have ec : c = 8292375 := by omega
  have huniv : U = Finset.univ := by
    refine Finset.eq_univ_of_card U ?_
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    omega
  refine ⟨fun t => ?_, ea, eb, ec, fun t ht => ?_⟩
  · have : t ∈ U := huniv ▸ Finset.mem_univ t
    rw [hU] at this
    simp only [Finset.mem_union] at this
    rcases this with ((h | h) | h) | h
    · left
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h
      rw [Finset.mem_singleton.1 hx]
      funext i
      simp [pi2]
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · refine le_antisymm (hfr t ht) ?_
    by_contra hlt
    push Not at hlt
    have hsum := Finset.card_eq_sum_card_image pi2 F4
    have hlt' : ∑ b ∈ F4.image pi2, (F4.filter fun x => pi2 x = b).card < ∑ _b ∈ F4.image pi2, 48 :=
      Finset.sum_lt_sum hfr ⟨t, ht, hlt⟩
    rw [Finset.sum_const, smul_eq_mul, ← hsum, card_F4] at hlt'
    change 398034000 < c * 48 at hlt'
    omega

end Classes

/-! ## 7. The 2-steps of `Λ` -/

theorem leechQ_dual' : ∀ q : Fin 24 → ℚ, (∀ x ∈ leechQ, ∃ z : ℤ, halfDot 24 x q = z) → q ∈ leechQ :=
  fun q hq => leechQ_dual q hq

theorem leechQ_min' {x : Fin 24 → ℚ} (hx : x ∈ leechQ) (h0 : x ≠ 0) : 4 ≤ halfDot 24 x x := leechQ_min hx h0

/-- A vector of norm 8 of `Λ` pairs to `1` with a vector of `Λ` (unimodularity and the minimum 4). -/
theorem exists_pair_one_eight {a : Fin 24 → ℚ} (ha : a ∈ leechQ) (haa : halfDot 24 a a = 8) :
    ∃ y ∈ leechQ, halfDot 24 y a = 1 := by
  let H : AddSubgroup ℤ :=
    { carrier := {t | ∃ x ∈ leechQ, halfDot 24 x a = t}
      add_mem' := by
        rintro _ _ ⟨x, hx, hxt⟩ ⟨y, hy, hyt⟩
        exact ⟨x + y, leechQ.add_mem hx hy, by rw [map_add, LinearMap.add_apply, hxt, hyt]; push_cast; ring⟩
      zero_mem' := ⟨0, leechQ.zero_mem, by simp⟩
      neg_mem' := by
        rintro _ ⟨x, hx, hxt⟩
        exact ⟨-x, leechQ.neg_mem hx, by rw [map_neg, LinearMap.neg_apply, hxt]; push_cast; ring⟩ }
  have hmemH : ∀ t, t ∈ H ↔ ∃ x ∈ leechQ, halfDot 24 x a = t := fun _ => Iff.rfl
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic H
  rw [← AddSubgroup.zmultiples_eq_closure] at hd
  have hdH : ∀ t, t ∈ H ↔ ∃ k : ℤ, k * d = t := fun t => by
    rw [hd, AddSubgroup.mem_zmultiples_iff]
    simp only [smul_eq_mul]
  obtain ⟨k8, hk8⟩ := (hdH 8).1 ((hmemH 8).2 ⟨a, ha, by rw [haa]; norm_num⟩)
  have hd0 : d ≠ 0 := by rintro rfl; simp at hk8
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
  have had : (d : ℚ)⁻¹ • a ∈ leechQ := leechQ_dual _ fun x hx => by
    obtain ⟨t, ht⟩ := leechQ_integral x hx a ha
    obtain ⟨k, hk⟩ := (hdH t).1 ((hmemH t).2 ⟨x, hx, ht⟩)
    refine ⟨k, ?_⟩
    rw [map_smul, smul_eq_mul, ht, ← hk]
    push_cast
    field_simp
  have hnorm : halfDot 24 ((d : ℚ)⁻¹ • a) ((d : ℚ)⁻¹ • a) = 8 / (d * d) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, haa]
    field_simp
  obtain ⟨e, he⟩ := leechQ_even24 _ had
  rw [hnorm] at he
  have hed : e * (d * d) = 4 := by
    have h : ((e * (d * d) : ℤ) : ℚ) = 4 := by
      push_cast
      field_simp at he
      linarith
    exact_mod_cast h
  have hle : d * d ≤ 4 := Int.le_of_dvd (by norm_num) ⟨e, by rw [← hed]; ring⟩
  have hd1 : d = 1 ∨ d = -1 := by
    have hr : -2 ≤ d ∧ d ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    have h2 : d ≠ 2 ∧ d ≠ -2 := by
      constructor <;> rintro rfl
      · have hne : ((2 : ℤ) : ℚ)⁻¹ • a ≠ 0 := by
          intro h0
          rw [h0] at hnorm
          norm_num at hnorm
        have := leechQ_min had hne
        rw [hnorm] at this
        norm_num at this
      · have hne : ((-2 : ℤ) : ℚ)⁻¹ • a ≠ 0 := by
          intro h0
          rw [h0] at hnorm
          norm_num at hnorm
        have := leechQ_min had hne
        rw [hnorm] at this
        norm_num at this
    omega
  have hdmem : d ∈ H := (hdH d).2 ⟨1, one_mul d⟩
  rcases hd1 with rfl | rfl
  · obtain ⟨y, hy, hya⟩ := (hmemH 1).1 hdmem
    exact ⟨y, hy, by rw [hya]; norm_num⟩
  · obtain ⟨y, hy, hya⟩ := (hmemH _).1 hdmem
    exact ⟨-y, leechQ.neg_mem hy, by rw [map_neg, LinearMap.neg_apply, hya]; norm_num⟩

/-- **A 2-step along every norm-4 and every norm-8 class.** -/
theorem exists_step (c : Fin 24 → ℤ) (hc : Q c = 4 ∨ Q c = 8) :
    ∃ K : KneserData (halfDot 24), K.L = leechQ ∧ K.p = 2 ∧ ∃ u ∈ leechQ, K.v = lv c + (2 : ℚ) • u := by
  have hn : halfDot 24 (lv c) (lv c) = (Q c : ℚ) := halfDot_lv c c
  rcases hc with h4 | h8
  · obtain ⟨K, hL, hp, ⟨w, hw, hv⟩, -⟩ := step_of_norm4 (halfDot_symm 24) leechQ_integral leechQ_even24 leechQ_dual'
      (lv_mem c) (by rw [hn, h4]; norm_num)
    exact ⟨K, hL, hp, w, hw, hv⟩
  · obtain ⟨y, hy, hya⟩ := exists_pair_one_eight (lv_mem c) (by rw [hn, h8]; norm_num)
    let K : KneserData (halfDot 24) := RH.HurwitzShtuka.kneserOfIsotropic leechQ 2 Nat.prime_two (lv c) y (lv_mem c)
      hy hya 2 (by rw [hn, h8]; norm_num) (halfDot_symm 24) leechQ_integral leechQ_even24
    refine ⟨K, rfl, rfl, (-2 : ℤ) • y, leechQ.zsmul_mem hy _, ?_⟩
    show lv c - (((2 : ℕ) : ℤ) * 2) • y = _
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ]
    push_cast
    module

open Classical in
/-- The 2-neighbour of `Λ` along the class of `c` (a chosen step; `⊥` off the norm-4 and norm-8 shells). -/
noncomputable def nu (c : Fin 24 → ℤ) : AddSubgroup (Fin 24 → ℚ) :=
  if h : Q c = 4 ∨ Q c = 8 then (Classical.choose (exists_step c h)).L' else ⊥

theorem nu_spec (c : Fin 24 → ℤ) (hc : Q c = 4 ∨ Q c = 8) :
    ∃ K : KneserData (halfDot 24), K.L = leechQ ∧ K.p = 2 ∧ (∃ u ∈ leechQ, K.v = lv c + (2 : ℚ) • u) ∧ K.L' = nu c := by
  classical
  obtain ⟨hL, hp, hv⟩ := Classical.choose_spec (exists_step c hc)
  exact ⟨_, hL, hp, hv, by rw [nu, dif_pos hc]⟩

theorem two_smul_mem {u : Fin 24 → ℚ} (hu : u ∈ leechQ) : (2 : ℚ) • u ∈ leechQ := by
  rw [show (2 : ℚ) • u = (2 : ℤ) • u by rw [← Int.cast_smul_eq_zsmul ℚ]; norm_num]
  exact leechQ.zsmul_mem hu 2

/-- **Every 2-step of `Λ` whose `v` is in the class of `c` reaches `nu c`.** -/
theorem step_eq_nu (K : KneserData (halfDot 24)) (hL : K.L = leechQ) (hp : K.p = 2) (c : Fin 24 → ℤ)
    (hc : Q c = 4 ∨ Q c = 8) {u : Fin 24 → ℚ} (hu : u ∈ leechQ) (hv : K.v = lv c + (2 : ℚ) • u) : K.L' = nu c := by
  obtain ⟨K', hL', hp', ⟨u', hu', hv'⟩, hK'⟩ := nu_spec c hc
  rw [← hK']
  refine step_L'_eq K' K (hL.trans hL'.symm) hp' hp (u := u - u') (by rw [hL']; exact leechQ.sub_mem hu hu') ?_
  rw [hv, hv']
  module

/-- **Distinct classes give distinct neighbours, and one class one neighbour.** -/
theorem nu_eq_iff {c d : Fin 24 → ℤ} (hc : Q c = 4 ∨ Q c = 8) (hd : Q d = 4 ∨ Q d = 8) :
    nu c = nu d ↔ pi2 c = pi2 d := by
  obtain ⟨Kc, hLc, hpc, ⟨uc, huc, hvc⟩, hKc⟩ := nu_spec c hc
  obtain ⟨Kd, hLd, hpd, ⟨ud, hud, hvd⟩, hKd⟩ := nu_spec d hd
  constructor
  · intro h
    obtain ⟨u, hu, huv⟩ := two_class_of_L'_eq (K₀ := leechQ) leechQ_dual' Kc Kd hLc hLd hpc hpd
      (by rw [hKc, hKd, h])
    have e1 : lv d - lv c = (2 : ℚ) • (u + uc - ud) := by
      have h3 : lv d + (2 : ℚ) • ud = lv c + (2 : ℚ) • uc + (2 : ℚ) • u := by rw [← hvd, ← hvc, huv]
      have h4 : lv d = lv c + (2 : ℚ) • uc + (2 : ℚ) • u - (2 : ℚ) • ud := by rw [← h3]; module
      rw [h4]
      module
    obtain ⟨f, hf⟩ := lv_surj (leechQ.sub_mem (leechQ.add_mem hu huc) hud)
    have e2 : lv (d - c) = lv ((2 : ℤ) • f) := by
      rw [map_sub, e1, map_zsmul, hf, ← Int.cast_smul_eq_zsmul ℚ]
      norm_num
    exact (pi2_eq_iff.2 ⟨f, lv_inj e2⟩).symm
  · intro h
    obtain ⟨f, hf⟩ := pi2_eq_iff.1 h.symm
    rw [← hKc, ← hKd]
    symm
    refine step_L'_eq Kc Kd (hLd.trans hLc.symm) hpc hpd (u := ud - uc + lv f)
      (by rw [hLc]; exact leechQ.add_mem (leechQ.sub_mem hud huc) (lv_mem f)) ?_
    have e : lv d = lv c + (2 : ℚ) • lv f := by
      have : d = c + (2 : ℤ) • f := by rw [← hf]; abel
      rw [this, map_add, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      norm_num
    rw [hvd, hvc, e]
    module

/-- **Every 2-step of `Λ` is along a norm-4 or a norm-8 class.** -/
theorem step_class (K : KneserData (halfDot 24)) (hL : K.L = leechQ) (hp : K.p = 2) :
    ∃ c, (Q c = 4 ∨ Q c = 8) ∧ K.L' = nu c := by
  obtain ⟨c0, hc0⟩ := lv_surj (hL ▸ K.hv)
  rcases two_classes.1 (pi2 c0) with h | h | h | h
  · exfalso
    obtain ⟨e, he⟩ := pi2_eq_iff.1 (h.trans (show (0 : Fin 24 → ZMod 2) = pi2 0 by funext i; simp [pi2]))
    rw [sub_zero] at he
    have hv : K.v = (2 : ℚ) • lv e := by rw [← hc0, he, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]; norm_num
    obtain ⟨t, ht⟩ := K.integral K.y K.hy (lv e) (hL ▸ lv_mem e)
    have h1 := K.hyv
    rw [hv, map_smul, smul_eq_mul, ht] at h1
    have : ((2 * t : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
    have := (by exact_mod_cast this : (2 * t : ℤ) = 1)
    omega
  · obtain ⟨d, hd, hdc⟩ := Finset.mem_image.1 h
    obtain ⟨e, he⟩ := pi2_eq_iff.1 hdc.symm
    have hv : K.v = lv d + (2 : ℚ) • lv e := by
      rw [← hc0, show c0 = d + (2 : ℤ) • e by rw [← he]; abel, map_add, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      norm_num
    exact ⟨d, Or.inl (mem_F2.1 hd), step_eq_nu K hL hp d (Or.inl (mem_F2.1 hd)) (lv_mem e) hv⟩
  · exfalso
    obtain ⟨d, hd, hdc⟩ := Finset.mem_image.1 h
    obtain ⟨e, he⟩ := pi2_eq_iff.1 hdc.symm
    have hc' : c0 = d + (2 : ℤ) • e := by rw [← he]; abel
    obtain ⟨z, hz⟩ := K.hvv
    rw [← hc0, halfDot_lv, hp] at hz
    have hq : Q c0 = 8 * z := by
      have : ((Q c0 : ℤ) : ℚ) = ((8 * z : ℤ) : ℚ) := by unfold Q; push_cast at hz ⊢; linarith
      exact_mod_cast this
    have hexp : Q c0 = Q d + 4 * bG d e + 4 * Q e := by
      rw [hc', Q_add]
      unfold Q
      simp only [bG_smul_left, bG_smul_right]
      ring
    have := mem_F3.1 hd
    omega
  · obtain ⟨d, hd, hdc⟩ := Finset.mem_image.1 h
    obtain ⟨e, he⟩ := pi2_eq_iff.1 hdc.symm
    have hv : K.v = lv d + (2 : ℚ) • lv e := by
      rw [← hc0, show c0 = d + (2 : ℤ) • e by rw [← he]; abel, map_add, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
      norm_num
    exact ⟨d, Or.inr (mem_F4.1 hd), step_eq_nu K hL hp d (Or.inr (mem_F4.1 hd)) (lv_mem e) hv⟩

/-! ## 8. The neighbours along norm-4 and norm-8 classes -/

/-- **Along a norm-4 class the neighbour is `Λ`.** -/
theorem nu_iso_leech {c : Fin 24 → ℤ} (hc : Q c = 4) : IsIsom leechQ (nu c) := by
  obtain ⟨K, hL, hp, ⟨u, hu, hv⟩, hK⟩ := nu_spec c (Or.inl hc)
  rw [← hK, ← hL]
  have hc' : bG c c = 4 := hc
  exact isIsom_of_two_refl K hp (hL ▸ lv_mem c) (hL ▸ hu) (by rw [halfDot_lv, hc']; norm_num) hv

/-- **Along a norm-8 class the roots of the neighbour are the halves of the frame.** -/
theorem nu_roots {c : Fin 24 → ℤ} (hc : Q c = 8) :
    shellL (nu c) 1 = (fun e => (2 : ℚ)⁻¹ • lv e) '' {e | Q e = 8 ∧ pi2 e = pi2 c} := by
  obtain ⟨K, hL, hp, ⟨u, hu, hv⟩, hK⟩ := nu_spec c (Or.inr hc)
  rw [← hK]
  ext x
  constructor
  · rintro ⟨hx, hxx⟩
    obtain ⟨m, hm, k, rfl⟩ := K.mem_L'_iff.1 hx
    have hmL : m ∈ leechQ := hL ▸ K.M_le_L hm
    have hKw : K.w = (2 : ℚ)⁻¹ • K.v := by show (K.p : ℚ)⁻¹ • K.v = _; rw [hp]; norm_num
    rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
    · exfalso
      have hxL : m + (2 * j : ℤ) • K.w ∈ leechQ := by
        have : (2 * j : ℤ) • K.w = j • K.v := by
          rw [hKw, ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
          congr 1
          push_cast
          ring
        rw [this]
        exact leechQ.add_mem hmL (leechQ.zsmul_mem (hL ▸ K.hv) j)
      have hne : m + (2 * j : ℤ) • K.w ≠ 0 := by
        intro h0
        rw [h0] at hxx
        norm_num at hxx
      have := leechQ_min hxL hne
      rw [hxx] at this
      norm_num at this
    · have hjv : (j : ℚ) • K.v ∈ leechQ := by
        rw [Int.cast_smul_eq_zsmul]
        exact leechQ.zsmul_mem (hL ▸ K.hv) j
      have h2x : (2 : ℚ) • (m + (2 * j + 1 : ℤ) • K.w) = (2 : ℚ) • (m + (j : ℚ) • K.v) + K.v := by
        rw [hKw, ← Int.cast_smul_eq_zsmul ℚ]
        push_cast
        module
      have hmem : (2 : ℚ) • (m + (j : ℚ) • K.v) + K.v ∈ leechQ := by
        exact leechQ.add_mem (two_smul_mem (leechQ.add_mem hmL hjv)) (hL ▸ K.hv)
      obtain ⟨e, he⟩ := lv_surj hmem
      have hQe : bG e e = 8 := by
        have h1 : halfDot 24 (lv e) (lv e) = 8 := by
          rw [he, ← h2x]
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hxx]
          norm_num
        rw [halfDot_lv] at h1
        exact_mod_cast h1
      refine ⟨e, ⟨hQe, ?_⟩, ?_⟩
      · obtain ⟨f, hf⟩ := lv_surj (leechQ.add_mem (leechQ.add_mem hmL hjv) hu)
        have hdiff : lv e - lv c = (2 : ℚ) • (m + (j : ℚ) • K.v + u) := by
          rw [he, hv]
          module
        refine pi2_eq_iff.2 ⟨f, lv_inj ?_⟩
        rw [map_sub, hdiff, map_zsmul, hf]
        simp only [two_smul]
      · show (2 : ℚ)⁻¹ • lv e = _
        rw [he, ← h2x, smul_smul]
        norm_num
  · rintro ⟨e, ⟨hQe, hpe⟩, rfl⟩
    have hQe' : bG e e = 8 := hQe
    obtain ⟨f, hf⟩ := pi2_eq_iff.1 hpe
    have hxv : lv e = K.v + (2 : ℚ) • (lv f - u) := by
      have : e = c + (2 : ℤ) • f := by rw [← hf]; abel
      rw [this, map_add, map_zsmul, hv, ← Int.cast_smul_eq_zsmul ℚ]
      push_cast
      module
    refine ⟨half_mem_L' K hp (hL ▸ leechQ.sub_mem (lv_mem f) hu) hxv (z' := 1) (by rw [halfDot_lv, hQe']; norm_num),
      ?_⟩
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, halfDot_lv, hQe']
    norm_num

/-- **Along a norm-8 class the neighbour has exactly 48 roots.** -/
theorem nu_rL_one {c : Fin 24 → ℤ} (hc : Q c = 8) : rL (nu c) 1 = 48 := by
  classical
  have hinj : Function.Injective fun e : Fin 24 → ℤ => (2 : ℚ)⁻¹ • lv e := fun x y h =>
    lv_inj (smul_right_injective _ (by norm_num : (2 : ℚ)⁻¹ ≠ 0) h)
  have hc4 : c ∈ F4 := mem_F4.2 hc
  have hset : {e | Q e = 8 ∧ pi2 e = pi2 c} = ↑(F4.filter fun x => pi2 x = pi2 c) := by
    ext e
    simp [mem_F4]
  rw [rL, nu_roots hc, Set.ncard_image_of_injective _ hinj, hset, Set.ncard_coe_finset]
  exact two_classes.2.2.2.2 _ (Finset.mem_image_of_mem _ hc4)

theorem nu_not_iso {c : Fin 24 → ℤ} (hc : Q c = 8) : ¬ IsIsom (nu c) leechQ := by
  intro h
  have := rL_eq_of_isIsom h 1
  rw [nu_rL_one hc, leechQ_shell_one] at this
  norm_num at this

/-! ## 9. The Leech row of the table, counted from the lattice -/

/-- The lattices reached from `Λ` by a Kneser 2-step. -/
def leechNbrs : Set (AddSubgroup (Fin 24 → ℚ)) :=
  {A' | ∃ K : KneserData (halfDot 24), K.L = leechQ ∧ K.p = 2 ∧ K.L' = A'}

/-- Two maps with the same fibres on a finset have images of the same size. -/
theorem card_image_eq_of_iff {α β γ : Type} [DecidableEq β] [DecidableEq γ] (s : Finset α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ g a = g b) : (s.image f).card = (s.image g).card := by
  classical
  have e1 : (s.image fun a => (f a, g a)).image Prod.fst = s.image f := by
    rw [Finset.image_image]; rfl
  have e2 : (s.image fun a => (f a, g a)).image Prod.snd = s.image g := by
    rw [Finset.image_image]; rfl
  have i1 : Set.InjOn Prod.fst (↑(s.image fun a => (f a, g a)) : Set (β × γ)) := by
    rintro _ hx _ hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    exact Prod.ext hxy ((h a ha b hb).1 hxy)
  have i2 : Set.InjOn Prod.snd (↑(s.image fun a => (f a, g a)) : Set (β × γ)) := by
    rintro _ hx _ hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    exact Prod.ext ((h a ha b hb).2 hxy) hxy
  rw [← e1, ← e2, Finset.card_image_of_injOn i1, Finset.card_image_of_injOn i2]

/-- **The Leech row of the 2-neighbour table, counted from the lattice.** The lattices reached from `Λ` by a Kneser
2-step are the neighbours along the norm-4 classes, `98280 = nbr24Two 23 23` of them, each isometric to `Λ`, and the
neighbours along the norm-8 classes, `8292375 = nbr24Two 23 22` of them, each with exactly 48 roots; nothing else, and
`nbr24Two 23 j = 0` for every other class `j`. -/
theorem leech_row_count :
    leechNbrs = nu '' ↑F2 ∪ nu '' ↑F4 ∧ Disjoint (nu '' ↑F2) (nu '' ↑F4) ∧
    (nu '' ↑F2).ncard = nbr24Two 23 23 ∧ (nu '' ↑F4).ncard = nbr24Two 23 22 ∧
    (∀ A ∈ nu '' ↑F2, IsIsom leechQ A) ∧ (∀ A ∈ nu '' ↑F4, rL A 1 = 48 ∧ ¬ IsIsom A leechQ) ∧
    (∀ j : Fin 24, j ≠ 22 → j ≠ 23 → nbr24Two 23 j = 0) := by
  classical
  have hcount : ∀ (s : Finset (Fin 24 → ℤ)), (∀ c ∈ s, Q c = 4 ∨ Q c = 8) →
      (nu '' ↑s).ncard = (s.image pi2).card := by
    intro s hs
    rw [← Finset.coe_image, Set.ncard_coe_finset]
    exact card_image_eq_of_iff s nu pi2 fun a ha b hb => nu_eq_iff (hs a ha) (hs b hb)
  have h4 : ∀ c ∈ F2, Q c = 4 ∨ Q c = 8 := fun c h => Or.inl (mem_F2.1 h)
  have h8 : ∀ c ∈ F4, Q c = 4 ∨ Q c = 8 := fun c h => Or.inr (mem_F4.1 h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext A
    constructor
    · rintro ⟨K, hL, hp, rfl⟩
      obtain ⟨c, hc, hK⟩ := step_class K hL hp
      rcases hc with hc | hc
      · exact Or.inl ⟨c, mem_F2.2 hc, hK.symm⟩
      · exact Or.inr ⟨c, mem_F4.2 hc, hK.symm⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      · obtain ⟨K, hL, hp, -, hK⟩ := nu_spec c (h4 c hc)
        exact ⟨K, hL, hp, hK⟩
      · obtain ⟨K, hL, hp, -, hK⟩ := nu_spec c (h8 c hc)
        exact ⟨K, hL, hp, hK⟩
  · rw [Set.disjoint_left]
    rintro A ⟨c, hc, rfl⟩ ⟨d, hd, hcd⟩
    exact nu_not_iso (mem_F4.1 hd) (by rw [hcd]; exact isIsom_symm (nu_iso_leech (mem_F2.1 hc)))
  · rw [hcount F2 h4, two_classes.2.1]
    decide +kernel
  · rw [hcount F4 h8, two_classes.2.2.2.1]
    decide +kernel
  · rintro A ⟨c, hc, rfl⟩
    exact nu_iso_leech (mem_F2.1 hc)
  · rintro A ⟨c, hc, rfl⟩
    exact ⟨nu_rL_one (mem_F4.1 hc), nu_not_iso (mem_F4.1 hc)⟩
  · intro j h22 h23
    rw [RH.ShtukaThree.leech_row j, if_neg h22, if_neg h23]

/-! ## 10. The supersingular genus and the quaternion genus, at every level -/

section SS

open RH.ShtukaFamily (Connected)
open ModularCurve CerednikDrinfeld QuaternionAlgebra AlgebraicCurve RHIntake.FLTInputs
open scoped Quaternion TensorProduct NumberField Pointwise

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [DecidableEq K] {N : ℕ} [NeZero N]
  [Fintype ↥(ssPlaces p N K)] (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
  (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ], (heckeAlphaC K N ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K N ℓ).toRingHom.IsIntegral)
  (hw : ∀ x : ↥(ssPlaces p N K), 0 < placeWidthChar p N x.1)
  {a b : ℚ} (R : Submodule ℤ ℍ[ℚ, a, b]) [Fintype (ClassSet (Submodule.finiteIdeleStabilizer R))]
  (e : ClassSet (Submodule.finiteIdeleStabilizer R) ≃ ↥(ssPlaces p N K))

include data hKr hw in
/-- The supersingular table is the Brandt table transposed, along the matching `e`, once the supersingular Hecke matrix is
the Brandt matrix (the conclusion of `RH.GluedGenus.hecke_eq_heckeAt_brandtGenus_vendored`). Any level `N`. -/
theorem ssGenus_nbr_eq (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hHJ : ((ssHeckeMatrixC p K N ℓ (hlegs ℓ).1 (hlegs ℓ).2).submatrix e e).map (Int.cast : ℤ → ℚ) =
      heckeAt (brandtGenus R) ℓ) (i j : ClassSet (Submodule.finiteIdeleStabilizer R)) :
    (ssGenus p K N data hKr hlegs hw).nbr ℓ (e i) (e j) = (brandtGenus R).nbr ℓ j i := by
  have h1 := heckeAt_ssGenus_of_ne_vendored p K N data hKr hlegs hw ℓ hℓ hℓp (e i) (e j)
  have h2 := congrFun (congrFun hHJ j) i
  simp only [Matrix.map_apply, Matrix.submatrix_apply] at h2
  rw [h2] at h1
  change (((ssGenus p K N data hKr hlegs hw).nbr ℓ (e i) (e j) : ℕ) : ℚ) = ((brandtGenus R).nbr ℓ j i : ℚ) at h1
  exact_mod_cast h1

include data hKr hw in
/-- **Connectivity of the supersingular genus from the quaternion genus**, at every level and every prime `ℓ ≠ p`. -/
theorem ssGenus_connected (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hHJ : ((ssHeckeMatrixC p K N ℓ (hlegs ℓ).1 (hlegs ℓ).2).submatrix e e).map (Int.cast : ℤ → ℚ) =
      heckeAt (brandtGenus R) ℓ)
    (hb : BalancedAt (brandtGenus R) ℓ) (hc : Connected (brandtGenus R) ℓ) :
    Connected (ssGenus p K N data hKr hlegs hw) ℓ :=
  connected_of_transpose e (ssGenus_nbr_eq data hKr hlegs hw R e ℓ hℓ hℓp hHJ) hb hc

include data hKr hw in
/-- **A counted entry of the quaternion genus is a counted entry of the supersingular genus**, at every level. -/
theorem ssGenus_counted (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    (hHJ : ((ssHeckeMatrixC p K N ℓ (hlegs ℓ).1 (hlegs ℓ).2).submatrix e e).map (Int.cast : ℤ → ℚ) =
      heckeAt (brandtGenus R) ℓ)
    (hb : BalancedAt (brandtGenus R) ℓ) {i j : ClassSet (Submodule.finiteIdeleStabilizer R)}
    (hij : 0 < (brandtGenus R).nbr ℓ i j) : 0 < (ssGenus p K N data hKr hlegs hw).nbr ℓ (e i) (e j) :=
  counted_of_transpose (G' := ssGenus p K N data hKr hlegs hw) e (ssGenus_nbr_eq data hKr hlegs hw R e ℓ hℓ hℓp hHJ) hb hij

end SS

end RH.PlaneJoins

#print axioms RH.PlaneJoins.shift_mem_M
#print axioms RH.PlaneJoins.kneserL'_two_eq
#print axioms RH.PlaneJoins.step_L'_eq
#print axioms RH.PlaneJoins.two_class_of_L'_eq
#print axioms RH.PlaneJoins.half_mem_L'
#print axioms RH.PlaneJoins.halfDot_lv
#print axioms RH.PlaneJoins.Q_min
#print axioms RH.PlaneJoins.class_le_eight
#print axioms RH.PlaneJoins.pi2_eq_iff
#print axioms RH.PlaneJoins.shell_counts
#print axioms RH.PlaneJoins.frame_le
#print axioms RH.PlaneJoins.two_classes
#print axioms RH.PlaneJoins.exists_pair_one_eight
#print axioms RH.PlaneJoins.exists_step
#print axioms RH.PlaneJoins.nu_eq_iff
#print axioms RH.PlaneJoins.step_class
#print axioms RH.PlaneJoins.nu_iso_leech
#print axioms RH.PlaneJoins.nu_roots
#print axioms RH.PlaneJoins.nu_rL_one
#print axioms RH.PlaneJoins.nu_not_iso
#print axioms RH.PlaneJoins.leech_row_count
#print axioms RH.PlaneJoins.ssGenus_nbr_eq
#print axioms RH.PlaneJoins.ssGenus_connected
#print axioms RH.PlaneJoins.ssGenus_counted
