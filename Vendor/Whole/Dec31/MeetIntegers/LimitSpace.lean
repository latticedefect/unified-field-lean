import Vendor.Whole.Dec31.MeetIntegers.LevelMaps
import OAI.NumberTheory.RankCircuits.XL.Auto.Hat

/-!
# The limit over all levels: the level spaces glued along `LevelMaps.emb`, with the flow of `ℝ × Ẑ^×`

Tom, 2027-01-01: "Limit over all levels", "glued".

constantterm/gln's flow has one compact part, the kernel of its time (`Flow.ker`, `Challenge.lean` line 10700), and their space of
rational points splits over the irreducible representations of that compact part, each with a height `t` (`Irrep`, line 18904).
For the idèle class group of `ℚ` the compact part is `Ẑ^× = lim (ℤ/N)ˣ`. Here `Ẑ^×` is OpenAI's `UnitHat = ∀ p, ℤ_[p]ˣ`, with its
reductions `UnitHat.res N : Ẑ^× →* (ℤ/N)ˣ`, their compatibility `UnitHat.cast_res` and their surjectivity `UnitHat.res_surjective`
(OpenAI's port, `Ports/OpenaiErh`, `OAI/NumberTheory/RankCircuits/XL/Auto/Hat.lean`).

`LevelSpace.lean` has the space `HN N` at one level, `LevelMaps.lean` the isometries `emb : HN M → HN N` for `M ∣ N`. Here all the
levels are glued into one space.

* **The glued points `PtAll`**: the pairs `(N, (χ, ρ))`, `χ` mod `N` and `ρ` a zero of `L(χ)` in the strip, with `(M, x) ∼ (N, y)`
  when `x` and `y` meet at level `M·N` (`rel`). It is an equivalence (`rel_equivalence`); transitivity rests on `up_trans`
  (`changeLevel_trans`, the lift keeping the zero) and `up_injective`. **`HAll`** is `ℓ²` over the classes.
* **`incl N : HN N → HAll`**, extension by zero along the injective map of points (`cls_injective`); an isometry (`norm_incl`).
* **`incl_emb`**, the gluing: `incl N (emb hMN a) = incl M a`. The limit space is the level spaces glued along `LevelMaps.emb`.
* **`actAll t u`**, the flow of `ℝ × Ẑ^×`: the class of `(N, x)` is turned by `phase t (res N u) x`, well defined by `phase_up`
  and `cast_res`. It is unitary (`norm_actAll`), an action (`actAll_mul`), and at each level it is that level's flow through
  `res N` (`actAll_incl`).
* **`joint_eigen_iff`**: for any character `χ₀` mod `N₀`, there is `v ≠ 0` with `actAll t u v = χ₀(res u) e^{ilt} v` for all
  `t` and `u ∈ Ẑ^×` exactly when `L(χ₀, ½ + il) = 0`. An eigenvector's point `(N, (χ, ρ))` has `χ` and `χ₀` agreeing at level
  `N·N₀` (`res_surjective`), and the strip zeros of a character and of its lift are the same (`zero_changeLevel_iff`). No
  primitive characters are needed: imprimitive ones are glued to their primitive ones.

It rests on grh-compact's `New.grh` (every zero on the line), as `LevelSpace` does.

**Not here.** Multiplicities: one coordinate per zero, not one per order.
-/

set_option autoImplicit false

noncomputable section

namespace RH.MeetIntegers.LimitSpace

open Complex DirichletCharacter RH.MeetIntegers RH.MeetIntegers.DirichletZeros RH.MeetIntegers.LevelSpace
  RH.MeetIntegers.LevelMaps OAI.NumberTheory.RankCircuits.XL.Auto

/-! ## Points at two levels -/

/-- Two points of one level with the same character and the same zero are equal. -/
theorem pt_ext {N : ℕ} [NeZero N] {x y : Pt N} (h1 : x.1 = y.1) (h2 : x.2.val = y.2.val) : x = y := by
  obtain ⟨χ, ρ⟩ := x
  obtain ⟨ψ, σ⟩ := y
  simp only at h1 h2
  subst h1
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext h2))

/-- **Lifting twice is lifting once.** -/
theorem up_trans {M K L : ℕ} [NeZero M] [NeZero K] [NeZero L] (h1 : M ∣ K) (h2 : K ∣ L) (x : Pt M) :
    up h2 (up h1 x) = up (h1.trans h2) x :=
  pt_ext (changeLevel_trans x.1 h1 h2).symm rfl

/-- Two points that meet at one common level meet at every common level. -/
theorem up_congr {M N L L' : ℕ} [NeZero M] [NeZero N] [NeZero L] [NeZero L'] (hM : M ∣ L) (hN : N ∣ L)
    (hM' : M ∣ L') (hN' : N ∣ L') {x : Pt M} {y : Pt N} (h : up hM x = up hN y) : up hM' x = up hN' y := by
  apply up_injective (Nat.dvd_mul_left L' L)
  have := congrArg (up (Nat.dvd_mul_right L L')) h
  rw [up_trans, up_trans] at this
  rw [up_trans, up_trans]
  exact this

/-! ## The glued points -/

/-- The points of all levels. -/
abbrev PtSum : Type := Σ N : ℕ+, Pt N

/-- **Meeting at level `M·N`.** -/
def rel (p q : PtSum) : Prop := up (Nat.dvd_mul_right (p.1 : ℕ) q.1) p.2 = up (Nat.dvd_mul_left (q.1 : ℕ) p.1) q.2

theorem rel_equivalence : Equivalence rel where
  refl _ := rfl
  symm {p q} h := up_congr _ _ _ _ h.symm
  trans {p q r} h1 h2 := by
    have e1 := up_congr _ _ (Nat.dvd_mul_right (p.1 : ℕ) (q.1 * r.1))
      (Dvd.intro_left _ (by ring : (p.1 : ℕ) * r.1 * q.1 = p.1 * (q.1 * r.1))) h1
    have e2 := up_congr _ _ (Dvd.intro_left _ (by ring : (p.1 : ℕ) * r.1 * q.1 = p.1 * (q.1 * r.1)))
      (Dvd.intro_left _ (by ring : (p.1 : ℕ) * q.1 * r.1 = p.1 * (q.1 * r.1))) h2
    exact up_congr _ _ _ _ (e1.trans e2)

/-- The gluing relation. -/
def glue : Setoid PtSum := ⟨rel, rel_equivalence⟩

/-- **The glued points.** -/
abbrev PtAll : Type := Quotient glue

/-- **The limit space.** -/
abbrev HAll : Type := lp (fun _ : PtAll => ℂ) 2

/-- The class of a point of level `N`. -/
def cls (N : ℕ+) (x : Pt N) : PtAll := Quotient.mk glue ⟨N, x⟩

theorem cls_injective (N : ℕ+) : Function.Injective (cls N) := fun _ _ h =>
  up_injective (Nat.dvd_mul_right (N : ℕ) N) (Quotient.exact h)

/-- A point and its lift have the same class. -/
theorem cls_up {M N : ℕ+} (hMN : (M : ℕ) ∣ N) (x : Pt M) : cls N (up hMN x) = cls M x := by
  apply Quotient.sound
  show up _ (up hMN x) = up _ x
  rw [up_trans]

/-! ## The gluing maps -/

/-- The level-`N` coordinates, extended by zero. -/
def extendAll (N : ℕ+) (a : Pt N → ℂ) : PtAll → ℂ := Function.extend (cls N) a 0

theorem extendAll_cls (N : ℕ+) (a : Pt N → ℂ) (x : Pt N) : extendAll N a (cls N x) = a x :=
  (cls_injective N).extend_apply a 0 x

theorem extendAll_off (N : ℕ+) (a : Pt N → ℂ) {q : PtAll} (hq : q ∉ Set.range (cls N)) : extendAll N a q = 0 := by
  unfold extendAll
  rw [Function.extend_apply' _ _ _ (by simpa using hq)]; rfl

/-- **The level-`N` space in the limit space.** -/
def incl (N : ℕ+) (a : HN N) : HAll :=
  ⟨extendAll N a, (memℓp_gen_iff (by rw [two_toReal]; norm_num)).2 (by
    have h := (memℓp_gen_iff (p := 2) (by rw [two_toReal]; norm_num)).1 a.2
    have e : (fun q => ‖extendAll N a q‖ ^ (2 : ENNReal).toReal) ∘ cls N = fun x => ‖a x‖ ^ (2 : ENNReal).toReal := by
      funext x; simp only [Function.comp, extendAll_cls]
    refine ((cls_injective N).summable_iff fun q hq => ?_).1 (e ▸ h)
    rw [extendAll_off N a hq, norm_zero, Real.zero_rpow (by rw [two_toReal]; norm_num)])⟩

theorem incl_apply_cls (N : ℕ+) (a : HN N) (x : Pt N) : incl N a (cls N x) = a x := extendAll_cls N a x

theorem incl_apply_off (N : ℕ+) (a : HN N) {q : PtAll} (hq : q ∉ Set.range (cls N)) : incl N a q = 0 :=
  extendAll_off N a hq

/-- **It is an isometry.** -/
theorem norm_incl (N : ℕ+) (a : HN N) : ‖incl N a‖ = ‖a‖ := by
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) (incl N a)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) a
  have e : ‖incl N a‖ ^ (2 : ENNReal).toReal = ‖a‖ ^ (2 : ENNReal).toReal := by
    rw [h1, h2]
    have hs : Function.support (fun q => ‖incl N a q‖ ^ (2 : ENNReal).toReal) ⊆ Set.range (cls N) := by
      intro q hq
      by_contra hc
      apply hq
      simp only
      rw [incl_apply_off N a hc, norm_zero, Real.zero_rpow (by rw [two_toReal]; norm_num)]
    rw [← (cls_injective N).tsum_eq hs]
    exact tsum_congr fun x => by rw [incl_apply_cls]
  rw [two_toReal] at e
  exact (Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) |>.eq_iff (norm_nonneg _) (norm_nonneg _)).1 e

/-- **The gluing.** A vector of level `M`, carried to level `N` by `LevelMaps.emb`, is the same vector of the limit space. -/
theorem incl_emb {M N : ℕ+} (hMN : (M : ℕ) ∣ N) (a : HN M) : incl N (emb hMN a) = incl M a := by
  ext q
  by_cases hq : q ∈ Set.range (cls M)
  · obtain ⟨x, rfl⟩ := hq
    rw [← cls_up hMN x, incl_apply_cls, emb_apply_up, cls_up, incl_apply_cls]
  · rw [incl_apply_off M a hq]
    by_cases hq' : q ∈ Set.range (cls N)
    · obtain ⟨y, rfl⟩ := hq'
      rw [incl_apply_cls]
      apply emb_apply_off
      rintro ⟨x, rfl⟩
      exact hq ⟨x, (cls_up hMN x).symm⟩
    · exact incl_apply_off N _ hq'

/-! ## The flow of `ℝ × Ẑ^×` -/

theorem unitsMap_eq_map {M N : ℕ} (h : M ∣ N) : ZMod.unitsMap h = Units.map (ZMod.castHom h (ZMod M)) := rfl

/-- The reductions of `Ẑ^×` are compatible (OpenAI's `UnitHat.cast_res`), in Mathlib's `unitsMap`. -/
theorem unitsMap_res {M N : ℕ} [NeZero M] [NeZero N] (h : M ∣ N) (u : UnitHat) :
    ZMod.unitsMap h (UnitHat.res N u) = UnitHat.res M u := by
  rw [unitsMap_eq_map]; exact UnitHat.cast_res h u

/-- The phase of the flow on the glued points. -/
def phaseAll (t : ℝ) (u : UnitHat) : PtAll → ℂ :=
  Quotient.lift (s := glue) (fun p => phase t (UnitHat.res p.1 u) p.2) fun p q h => by
    have h' : up (Nat.dvd_mul_right (p.1 : ℕ) q.1) p.2 = up (Nat.dvd_mul_left (q.1 : ℕ) p.1) q.2 := h
    rw [← unitsMap_res (Nat.dvd_mul_right (p.1 : ℕ) q.1) u, ← phase_up, h', phase_up, unitsMap_res]

theorem phaseAll_cls (t : ℝ) (u : UnitHat) (N : ℕ+) (x : Pt N) : phaseAll t u (cls N x) = phase t (UnitHat.res N u) x :=
  rfl

theorem norm_phaseAll (t : ℝ) (u : UnitHat) (q : PtAll) : ‖phaseAll t u q‖ = 1 := by
  induction q using Quotient.inductionOn with
  | h p => exact norm_phase' _ _ _

theorem phase_mul {N : ℕ} [NeZero N] (s t : ℝ) (a b : (ZMod N)ˣ) (x : Pt N) :
    phase (s + t) (a * b) x = phase s a x * phase t b x := by
  rw [phase, phase, phase, Units.val_mul, map_mul]
  have : Complex.exp ((ordc x.2 * (s + t) : ℝ) * I) = Complex.exp ((ordc x.2 * s : ℝ) * I) * Complex.exp ((ordc x.2 * t : ℝ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this]; ring

theorem phaseAll_mul (s t : ℝ) (u w : UnitHat) (q : PtAll) :
    phaseAll (s + t) (u * w) q = phaseAll s u q * phaseAll t w q := by
  induction q using Quotient.inductionOn with
  | h p =>
    show phase (s + t) (UnitHat.res p.1 (u * w)) p.2 = phase s (UnitHat.res p.1 u) p.2 * phase t (UnitHat.res p.1 w) p.2
    rw [map_mul, phase_mul]

/-- **The flow of `ℝ × Ẑ^×` on the limit space.** -/
def actAll (t : ℝ) (u : UnitHat) (a : HAll) : HAll :=
  ⟨fun q => phaseAll t u q * a q, (memℓp_gen_iff (by rw [two_toReal]; norm_num)).2 (by
    have h := (memℓp_gen_iff (p := 2) (by rw [two_toReal]; norm_num)).1 a.2
    simpa only [norm_mul, norm_phaseAll, one_mul] using h)⟩

theorem actAll_apply (t : ℝ) (u : UnitHat) (a : HAll) (q : PtAll) : actAll t u a q = phaseAll t u q * a q := rfl

/-- **It is unitary.** -/
theorem norm_actAll (t : ℝ) (u : UnitHat) (a : HAll) : ‖actAll t u a‖ = ‖a‖ := by
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) (actAll t u a)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) a
  have e : ‖actAll t u a‖ ^ (2 : ENNReal).toReal = ‖a‖ ^ (2 : ENNReal).toReal := by
    rw [h1, h2]; exact tsum_congr fun q => by rw [actAll_apply, norm_mul, norm_phaseAll, one_mul]
  rw [two_toReal] at e
  exact (Real.rpow_left_injOn (by norm_num : (2 : ℝ) ≠ 0) |>.eq_iff (norm_nonneg _) (norm_nonneg _)).1 e

/-- **It is an action of `ℝ × Ẑ^×`.** -/
theorem actAll_mul (s t : ℝ) (u w : UnitHat) (a : HAll) : actAll (s + t) (u * w) a = actAll s u (actAll t w a) := by
  ext q
  rw [actAll_apply, actAll_apply, actAll_apply, phaseAll_mul]; ring

/-- **Each level's flow is the glued flow, through `res N`.** -/
theorem actAll_incl (t : ℝ) (u : UnitHat) (N : ℕ+) (a : HN N) :
    actAll t u (incl N a) = incl N (act t (UnitHat.res N u) a) := by
  ext q
  rw [actAll_apply]
  by_cases hq : q ∈ Set.range (cls N)
  · obtain ⟨x, rfl⟩ := hq
    rw [incl_apply_cls, incl_apply_cls, act_apply, phaseAll_cls]
  · rw [incl_apply_off N _ hq, incl_apply_off N _ hq, mul_zero]

/-! ## The joint eigenvalues -/

/-- The coordinate of one glued point. -/
def basisAll (q : PtAll) : HAll := lp.single 2 q (1 : ℂ)

theorem actAll_basis (t : ℝ) (u : UnitHat) (q : PtAll) : actAll t u (basisAll q) = phaseAll t u q • basisAll q := by
  ext r
  rw [actAll_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : r = q
  · subst h; rfl
  · simp [basisAll, lp.single_apply, h]

/-- **The joint eigenvalues of the flow of `ℝ × Ẑ^×` are exactly the zeros of every Dirichlet `L(χ₀)`.** -/
theorem joint_eigen_iff {N₀ : ℕ+} (χ₀ : DirichletCharacter ℂ N₀) (l : ℝ) :
    (∃ v : HAll, v ≠ 0 ∧ ∀ (t : ℝ) (u : UnitHat),
        actAll t u v = (χ₀ (UnitHat.res N₀ u) * Complex.exp ((l * t : ℝ) * I)) • v) ↔
      LFunction χ₀ (1 / 2 + (l : ℂ) * I) = 0 := by
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨q, hq⟩ : ∃ q, v q ≠ 0 := by
      by_contra hc; push Not at hc; exact hv (lp.ext (funext hc))
    have hev : ∀ t u, phaseAll t u q = χ₀ (UnitHat.res N₀ u) * Complex.exp ((l * t : ℝ) * I) := fun t u => by
      have h1 := congrArg (fun w : HAll => w q) (h t u)
      simp only [actAll_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
      exact mul_right_cancel₀ hq h1
    obtain ⟨⟨N, ⟨χ, ρ⟩⟩, rfl⟩ := Quotient.exists_rep q
    have hph : ∀ t u, χ (UnitHat.res N u) * Complex.exp ((ordc ρ * t : ℝ) * I) =
        χ₀ (UnitHat.res N₀ u) * Complex.exp ((l * t : ℝ) * I) := hev
    have hγ : ordc ρ = l := phase_eq fun t => by
      have := hph t 1
      simpa using this
    have hχ : ∀ u, χ (UnitHat.res N u) = χ₀ (UnitHat.res N₀ u) := fun u => by
      have := hph 0 u
      simpa using this
    have hlift : changeLevel (Nat.dvd_mul_right (N : ℕ) N₀) χ = changeLevel (Nat.dvd_mul_left (N₀ : ℕ) N) χ₀ :=
      MulChar.ext fun a => by
        obtain ⟨u, rfl⟩ := UnitHat.res_surjective ((N : ℕ) * N₀) a
        rw [changeLevel_unit, changeLevel_unit, unitsMap_res, unitsMap_res, hχ]
    have hz : LFunction χ (1 / 2 + (l : ℂ) * I) = 0 := by
      have e := on_line ρ
      rw [hγ] at e
      rw [← e]; exact ρ.2.2.2
    have hs0 : 0 < (1 / 2 + (l : ℂ) * I).re := by simp
    have hs1 : (1 / 2 + (l : ℂ) * I).re < 1 := by simp; norm_num
    rw [← zero_changeLevel_iff (Nat.dvd_mul_left (N₀ : ℕ) N) χ₀ hs0 hs1, ← hlift,
      zero_changeLevel_iff _ χ hs0 hs1]
    exact hz
  · intro h
    let ρ : Zc χ₀ := ⟨_, by simp, by simp; norm_num, h⟩
    have hγ : ordc ρ = l := by simp [ordc, ρ]
    refine ⟨basisAll (cls N₀ ⟨χ₀, ρ⟩), fun h0 => ?_, fun t u => by
      rw [actAll_basis, phaseAll_cls, phase, hγ]⟩
    have := congrArg (fun w : HAll => w (cls N₀ ⟨χ₀, ρ⟩)) h0
    simp [basisAll, lp.single_apply] at this

end RH.MeetIntegers.LimitSpace
