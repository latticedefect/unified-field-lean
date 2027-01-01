import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Sequences
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Ring.Periodic

/-!
# What comes home smaller and turned: seen on every scale it is a circle or a torus

Tom, 2027-01-01: "Write the Lean". From OpenAI's *Robust blowup in unforced 3D Navier–Stokes V*, Corollary 7.8 (December 28, 2026): a flow that collapses by repeating itself, smaller by `e^{−P}` and turned by the angle `θ`, looks different according to the scale at which it is looked at, and all the limits together are a circle if the turn closes and a two-dimensional torus if it does not. Their statement is about solutions; this is the part that needs no fluid, proved here with no hypothesis, for any path in any space on which the circle acts.

* `Turned θ P Φ`: `Φ (s + P) = θ · Φ s`, continuous in the logarithmic time `s`. For a field `W` and turns about one axis this is the tree's `RH.HiggsTorus.TurnedPeriod`.
* `Limits Φ`: all limits of `s ↦ Φ (sₙ + s)`, `sₙ → ∞`.
* **`limits_eq`**: they are the paths `s ↦ a · Φ (h + s)`, `0 ≤ h ≤ P`, `a` in the closure of the multiples of `θ`.
* `Plain`: no symmetry but the return itself. **`limits_torus`**: then, if `θ/2π` is irrational, the limits are a torus, `circle × ℝ/P`. **`limits_circle`**: if `θ` has order `m` on the circle they are one circle, `ℝ/mP`. **`limits_circle_pure`**: a path that returns unturned has one circle, whatever symmetries it has. That is the case of the profile of Alpöge and Buckmaster (*Finite-time blow-up for the Navier–Stokes equations*, version of 31 December 2026, §1.1): nineteen arms, the period `S ≈ 0.36`, a turn by `π/19` after `S/2` and by `2π/19`, which is a symmetry of it, after `S`.
* `Armed m`, **`limits_torus_arms`**: the same torus for a path with `m` equal arms. `Plain` leaves those out, and the profiles of both papers may have symmetries: a profile that every turn fixes cannot occur (paper V, Lemma 7.4), so what it has is finite.
* **`step_is_nome`**: in the plane across the axis one return is the multiplication by `e^{−P + iθ}`, and that number is `e^{2πiτ}` with `τ = (θ + iP)/2π` in the upper half-plane: the plane without its centre, one return glued, is the torus of `ℤ + ℤτ`. Without a turn it is `RH.HoleComplexTime.turn_is_nome`, light that leaves a spinning hole.
* `example_turned`, `example_plain`, `torus_occurs`: such a path exists for every `θ` and `P > 0`, so nothing here is empty.

**Triviality check.** The closure is Kronecker's theorem for one angle (Mathlib); the work is that the limits are these and no others, and that the map from the torus is one to one. Related in the tree: `RH.HoleQuasicrystal.fills` (a spiral fills the torus of two angles).

**Not here.** That a fluid has such a path: that is their theorem, and no Lean statement of it was found in their release. Uniform convergence on bounded times; here the limits are at each time.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Filter Topology Set Function

/-- The circle of turns. -/
abbrev Turns := AddCircle (2 * Real.pi)

instance : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

variable {F : Type*} [TopologicalSpace F] [AddAction Turns F] [ContinuousVAdd Turns F]

/-- **A path that comes home turned** by `θ` after the time `P`. -/
structure Turned (θ : Turns) (P : ℝ) (Φ : ℝ → F) : Prop where
  cont : Continuous Φ
  ret : ∀ s, Φ (s + P) = θ +ᵥ Φ s

/-- The path turned by `a` and started at `h`. -/
def pose (Φ : ℝ → F) (z : Turns × ℝ) : ℝ → F := fun u => z.1 +ᵥ Φ (z.2 + u)

/-- **All that is seen on smaller and smaller scales.** -/
def Limits (Φ : ℝ → F) : Set (ℝ → F) := {L | ∃ s : ℕ → ℝ, Tendsto s atTop atTop ∧ Tendsto (fun n => pose Φ (0, s n)) atTop (𝓝 L)}

/-- **No symmetry but the return.** -/
def Plain (θ : Turns) (P : ℝ) (Φ : ℝ → F) : Prop := ∀ (a : Turns) (s s' : ℝ), (∀ u, Φ (s + u) = a +ᵥ Φ (s' + u)) → ∃ k : ℤ, s = s' + k * P ∧ a = k • θ

variable {θ : Turns} {P : ℝ} {Φ : ℝ → F}

omit [ContinuousVAdd Turns F] in
theorem Turned.nat (h : Turned θ P Φ) (k : ℕ) (s : ℝ) : Φ (s + k * P) = (k • θ) +ᵥ Φ s := by
  induction k with
  | zero => simp
  | succ k ih => rw [show s + ((k + 1 : ℕ) : ℝ) * P = s + k * P + P by push_cast; ring, h.ret, ih, vadd_vadd, succ_nsmul']

omit [ContinuousVAdd Turns F] in
theorem Turned.int (h : Turned θ P Φ) (k : ℤ) (s : ℝ) : Φ (s + k * P) = (k • θ) +ᵥ Φ s := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using h.nat n s
  · have := h.nat n (s + ((-(n : ℤ) : ℤ) : ℝ) * P)
    rw [show s + ((-(n : ℤ) : ℤ) : ℝ) * P + n * P = s by push_cast; ring] at this
    rw [this, vadd_vadd]; simp

theorem pose_cont (h : Continuous Φ) : Continuous (pose Φ) := continuous_pi fun _ => continuous_fst.vadd (h.comp (continuous_snd.add continuous_const))

omit [ContinuousVAdd Turns F] in
theorem pose_shift (h : Turned θ P Φ) (k : ℤ) (a : Turns) (s : ℝ) : pose Φ (a, s + k * P) = pose Φ (a + k • θ, s) := by
  funext u
  simp only [pose]
  rw [show s + k * P + u = s + u + k * P by ring, h.int, vadd_vadd]

/-- **The limits are the path itself, started anywhere in one period and turned by anything the multiples of `θ` come near.** -/
theorem limits_eq [T2Space F] (h : Turned θ P Φ) (hP : 0 < P) :
    Limits Φ = pose Φ '' (((AddSubgroup.zmultiples θ).topologicalClosure : Set Turns) ×ˢ Icc 0 P) := by
  ext L
  constructor
  · rintro ⟨s, hs, hL⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ → ℤ, k = fun n => ⌊s n / P⌋ := ⟨_, rfl⟩
    have hr : ∀ n, s n - k n * P ∈ Icc 0 P := fun n => by
      have h1 := Int.floor_le (s n / P)
      have h2 := Int.lt_floor_add_one (s n / P)
      rw [le_div_iff₀ hP] at h1
      rw [div_lt_iff₀ hP] at h2
      rw [hk]; constructor <;> dsimp only <;> nlinarith
    have hK : IsCompact (((AddSubgroup.zmultiples θ).topologicalClosure : Set Turns) ×ˢ Icc (0 : ℝ) P) := (AddSubgroup.isClosed_topologicalClosure _).isCompact.prod isCompact_Icc
    have hm : ∀ n, (k n • θ, s n - k n * P) ∈ ((AddSubgroup.zmultiples θ).topologicalClosure : Set Turns) ×ˢ Icc (0 : ℝ) P := fun n =>
      ⟨AddSubgroup.le_topologicalClosure _ (AddSubgroup.zsmul_mem_zmultiples θ _), hr n⟩
    obtain ⟨z, hz, ψ, hψ, hlim⟩ := hK.tendsto_subseq hm
    refine ⟨z, hz, tendsto_nhds_unique (((pose_cont h.cont).tendsto z).comp hlim) ?_⟩
    have e : pose Φ ∘ (fun n => (k n • θ, s n - k n * P)) ∘ ψ = (fun n => pose Φ (0, s n)) ∘ ψ := funext fun n => by
      have := pose_shift h (k (ψ n)) 0 (s (ψ n) - k (ψ n) * P)
      rw [sub_add_cancel, zero_add] at this
      exact this.symm
    rw [e]; exact hL.comp hψ.tendsto_atTop
  · rintro ⟨⟨a, t⟩, ⟨ha, -⟩, rfl⟩
    have hc := mapClusterPt_atTop_nsmul_iff_mem_topologicalClosure_zmultiples.2 ha
    obtain ⟨ψ, hψ, hlim⟩ := hc.tendsto_subseq
    refine ⟨fun n => t + (ψ n : ℕ) * P, tendsto_atTop_add_const_left _ _ ((tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop).atTop_mul_const hP), ?_⟩
    have e : (fun n => pose Φ (0, t + (ψ n : ℕ) * P)) = fun n => pose Φ (ψ n • θ, t) := funext fun n => by
      have := pose_shift h (ψ n) 0 t
      rw [zero_add] at this
      simpa using this
    rw [e]
    exact ((pose_cont h.cont).tendsto (a, t)).comp (hlim.prodMk_nhds tendsto_const_nhds)

/-! ## The torus -/

/-- The path with the turn spread evenly over the period. -/
def spread (x P : ℝ) (Φ : ℝ → F) (a : Turns) (s : ℝ) : ℝ → F := pose Φ (a - ((s / P * x : ℝ) : Turns), s)

omit [ContinuousVAdd Turns F] in
theorem spread_periodic {x : ℝ} (h : Turned (x : Turns) P Φ) (hP : 0 < P) (a : Turns) : Periodic (spread x P Φ a) P := fun s => by
  have h1 := pose_shift h 1 (a - (((s + P) / P * x : ℝ) : Turns)) s
  rw [Int.cast_one, one_mul, one_zsmul] at h1
  rw [spread, spread, h1]
  congr 2
  rw [show (s + P) / P * x = s / P * x + x by field_simp, AddCircle.coe_add]; abel

/-- **From the torus to the limits.** -/
def onTorus {x : ℝ} (h : Turned (x : Turns) P Φ) (hP : 0 < P) (z : Turns × AddCircle P) : ℝ → F := (spread_periodic h hP z.1).lift z.2

omit [ContinuousVAdd Turns F] in
theorem onTorus_coe {x : ℝ} (h : Turned (x : Turns) P Φ) (hP : 0 < P) (a : Turns) (s : ℝ) : onTorus h hP (a, (s : AddCircle P)) = pose Φ (a - ((s / P * x : ℝ) : Turns), s) := rfl

theorem onTorus_cont {x : ℝ} (h : Turned (x : Turns) P Φ) (hP : 0 < P) : Continuous (onTorus h hP) := by
  have hq : IsOpenQuotientMap (Prod.map id ((↑) : ℝ → AddCircle P) : Turns × ℝ → Turns × AddCircle P) := IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  refine hq.isQuotientMap.continuous_iff.2 ?_
  have e : onTorus h hP ∘ Prod.map id ((↑) : ℝ → AddCircle P) = fun z : Turns × ℝ => pose Φ (z.1 - ((z.2 / P * x : ℝ) : Turns), z.2) := rfl
  rw [e]
  exact (pose_cont h.cont).comp ((continuous_fst.sub ((AddCircle.continuous_mk' _).comp (by fun_prop))).prodMk continuous_snd)

omit [ContinuousVAdd Turns F] in
theorem onTorus_inj {x : ℝ} (h : Turned (x : Turns) P Φ) (hP : 0 < P) (hp : Plain (x : Turns) P Φ) : Injective (onTorus h hP) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ e
  induction s using QuotientAddGroup.induction_on with | H s => ?_
  induction t using QuotientAddGroup.induction_on with | H t => ?_
  have e' : pose Φ (a - ((s / P * x : ℝ) : Turns), s) = pose Φ (b - ((t / P * x : ℝ) : Turns), t) := e
  obtain ⟨k, hk, hab⟩ := hp (-(a - ((s / P * x : ℝ) : Turns)) + (b - ((t / P * x : ℝ) : Turns))) s t fun u => by
    rw [← vadd_vadd, eq_neg_vadd_iff]; exact congrFun e' u
  have hs : ((s / P * x : ℝ) : Turns) = ((t / P * x : ℝ) : Turns) + k • (x : Turns) := by
    rw [← AddCircle.coe_zsmul, ← AddCircle.coe_add, hk, zsmul_eq_mul]; congr 1; field_simp
  have h1 : a = b := by
    rw [hs] at hab
    have h2 : b - a = 0 := by
      have h3 := sub_eq_zero.2 hab
      rw [← h3]; abel
    exact (sub_eq_zero.1 h2).symm
  refine Prod.ext h1 ?_
  show (s : AddCircle P) = (t : AddCircle P)
  rw [hk, AddCircle.coe_add, add_eq_left, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]

/-- **The turn does not close: the limits are a two-dimensional torus.** -/
theorem limits_torus [T2Space F] {x : ℝ} (h : Turned (x : Turns) P Φ) (hP : 0 < P) (hp : Plain (x : Turns) P Φ) (hx : Irrational (x / (2 * Real.pi))) :
    Nonempty (Turns × AddCircle P ≃ₜ Limits Φ) := by
  have : Fact (0 < P) := ⟨hP⟩
  have ht : ∀ a : Turns, a ∈ ((AddSubgroup.zmultiples (x : Turns)).topologicalClosure : Set Turns) := fun a => by
    have := AddCircle.denseRange_zsmul_coe_iff.2 hx a
    rw [AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_zmultiples]
    exact this
  have hr : range (onTorus h hP) = Limits Φ := by
    rw [limits_eq h hP]
    ext L
    constructor
    · rintro ⟨⟨a, s⟩, rfl⟩
      obtain ⟨t, ht', rfl⟩ : s ∈ ((↑) : ℝ → AddCircle P) '' Icc 0 (0 + P) := by rw [AddCircle.coe_image_Icc_eq]; exact mem_univ s
      exact ⟨(a - ((t / P * x : ℝ) : Turns), t), ⟨ht _, by simpa using ht'⟩, rfl⟩
    · rintro ⟨⟨a, s⟩, -, rfl⟩
      exact ⟨(a + ((s / P * x : ℝ) : Turns), (s : AddCircle P)), by rw [onTorus_coe, add_sub_cancel_right]⟩
  exact ⟨((onTorus_cont h hP).isClosedEmbedding (onTorus_inj h hP hp)).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-! ## The torus of a path with symmetries of its own -/

/-- **No symmetry but the return and the turns by `2π/m`**: a path with `m` equal arms. -/
def Armed (m : ℕ) (θ : Turns) (P : ℝ) (Φ : ℝ → F) : Prop :=
  (∀ a : Turns, m • a = 0 → ∀ s, a +ᵥ Φ s = Φ s) ∧ ∀ (a : Turns) (s s' : ℝ), (∀ u, Φ (s + u) = a +ᵥ Φ (s' + u)) → ∃ k : ℤ, s = s' + k * P ∧ m • a = m • (k • θ)

/-- The path turned by the `m`-th part of `b`. -/
def armPose (m : ℕ) (x P : ℝ) (Φ : ℝ → F) (b s : ℝ) : ℝ → F := pose Φ (((b / m - s / P * x : ℝ) : Turns), s)

omit [ContinuousVAdd Turns F] in
theorem pose_arm {m : ℕ} (h : ∀ a : Turns, m • a = 0 → ∀ s, a +ᵥ Φ s = Φ s) {a b : Turns} (hab : m • a = m • b) (s : ℝ) : pose Φ (a, s) = pose Φ (b, s) := by
  funext u
  have h1 : m • (-b + a) = 0 := by rw [smul_add, smul_neg, hab]; abel
  have h2 := h _ h1 (s + u)
  simp only [pose]
  conv_rhs => rw [← h2]
  rw [vadd_vadd]; congr 1; abel

/-- **From the torus to the limits, for `m` arms.** -/
def armTorus {m : ℕ} {x : ℝ} (hm : 0 < m) (h : Turned (x : Turns) P Φ) (hP : 0 < P) (hp : Armed m (x : Turns) P Φ) (z : Turns × AddCircle P) : ℝ → F :=
  Periodic.lift (f := fun b : ℝ => Periodic.lift (f := fun s : ℝ => armPose m x P Φ b s) (c := P) (fun s => by
    have h1 := pose_shift h 1 (((b / m - (s + P) / P * x : ℝ) : Turns)) s
    rw [Int.cast_one, one_mul, one_zsmul] at h1
    show pose Φ _ = pose Φ _
    rw [h1, ← AddCircle.coe_add]; congr 3; field_simp; ring) z.2) (c := 2 * Real.pi) (fun b => by
    obtain ⟨w, t⟩ := z
    induction t using QuotientAddGroup.induction_on with | H t => ?_
    show armPose m x P Φ (b + 2 * Real.pi) t = armPose m x P Φ b t
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    refine pose_arm hp.1 ?_ t
    rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul,
      show (m : ℝ) * ((b + 2 * Real.pi) / m - t / P * x) = m * (b / m - t / P * x) + 2 * Real.pi by field_simp; ring, AddCircle.coe_add_period]) z.1

omit [ContinuousVAdd Turns F] in
theorem armTorus_coe {m : ℕ} {x : ℝ} (hm : 0 < m) (h : Turned (x : Turns) P Φ) (hP : 0 < P) (hp : Armed m (x : Turns) P Φ) (b s : ℝ) :
    armTorus hm h hP hp ((b : Turns), (s : AddCircle P)) = armPose m x P Φ b s := rfl

/-- **The turn does not close: a path with `m` equal arms has a two-dimensional torus of limits too.** This is the form in which OpenAI's Corollary 7.8 has it: the symmetries of the profile only make the lattice finer. -/
theorem limits_torus_arms [T2Space F] {m : ℕ} {x : ℝ} (hm : 0 < m) (h : Turned (x : Turns) P Φ) (hP : 0 < P) (hp : Armed m (x : Turns) P Φ) (hx : Irrational (x / (2 * Real.pi))) :
    Nonempty (Turns × AddCircle P ≃ₜ Limits Φ) := by
  have : Fact (0 < P) := ⟨hP⟩
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hc : Continuous (armTorus hm h hP hp) := by
    have hq : IsOpenQuotientMap (Prod.map ((↑) : ℝ → Turns) ((↑) : ℝ → AddCircle P)) := QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    refine hq.isQuotientMap.continuous_iff.2 ?_
    have e : armTorus hm h hP hp ∘ Prod.map ((↑) : ℝ → Turns) ((↑) : ℝ → AddCircle P) = fun z : ℝ × ℝ => pose Φ (((z.1 / m - z.2 / P * x : ℝ) : Turns), z.2) := rfl
    rw [e]
    exact (pose_cont h.cont).comp (((AddCircle.continuous_mk' _).comp (by fun_prop)).prodMk continuous_snd)
  have hi : Injective (armTorus hm h hP hp) := by
    rintro ⟨a, s⟩ ⟨b, t⟩ e
    induction a using QuotientAddGroup.induction_on with | H a => ?_
    induction b using QuotientAddGroup.induction_on with | H b => ?_
    induction s using QuotientAddGroup.induction_on with | H s => ?_
    induction t using QuotientAddGroup.induction_on with | H t => ?_
    have e' : pose Φ (((a / m - s / P * x : ℝ) : Turns), s) = pose Φ (((b / m - t / P * x : ℝ) : Turns), t) := e
    obtain ⟨k, hk, hab⟩ := hp.2 (-((a / m - s / P * x : ℝ) : Turns) + ((b / m - t / P * x : ℝ) : Turns)) s t fun u => by
      rw [← vadd_vadd, eq_neg_vadd_iff]; exact congrFun e' u
    have h1 : (a : Turns) = (b : Turns) := by
      rw [← AddCircle.coe_neg, ← AddCircle.coe_add, ← AddCircle.coe_zsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul, zsmul_eq_mul,
        show (m : ℝ) * (-(a / m - s / P * x) + (b / m - t / P * x)) = (b - a) + m * (k * x) by rw [hk]; field_simp; ring, AddCircle.coe_add, add_eq_right, AddCircle.coe_sub] at hab
      exact (sub_eq_zero.1 hab).symm
    refine Prod.ext h1 ?_
    show (s : AddCircle P) = (t : AddCircle P)
    rw [hk, AddCircle.coe_add, add_eq_left, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  have ht : ∀ a : Turns, a ∈ ((AddSubgroup.zmultiples (x : Turns)).topologicalClosure : Set Turns) := fun a => by
    have := AddCircle.denseRange_zsmul_coe_iff.2 hx a
    rw [AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_zmultiples]
    exact this
  have hr : range (armTorus hm h hP hp) = Limits Φ := by
    rw [limits_eq h hP]
    ext L
    constructor
    · rintro ⟨⟨a, s⟩, rfl⟩
      induction a using QuotientAddGroup.induction_on with | H a => ?_
      obtain ⟨t, ht', rfl⟩ : s ∈ ((↑) : ℝ → AddCircle P) '' Icc 0 (0 + P) := by rw [AddCircle.coe_image_Icc_eq]; exact mem_univ s
      exact ⟨(((a / m - t / P * x : ℝ) : Turns), t), ⟨ht _, by simpa using ht'⟩, rfl⟩
    · rintro ⟨⟨a, s⟩, -, rfl⟩
      induction a using QuotientAddGroup.induction_on with | H a => ?_
      refine ⟨(((m * (a + s / P * x) : ℝ) : Turns), (s : AddCircle P)), ?_⟩
      rw [armTorus_coe, armPose, mul_div_cancel_left₀ _ hm', add_sub_cancel_right]
  exact ⟨(hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-! ## The circle -/

/-- **The turn closes after `m` returns: the limits are one circle, `m` periods long.** It is enough that the path does not repeat itself, unturned, earlier; it may have symmetries of its own. -/
theorem limits_circle_of_least [T2Space F] (h : Turned θ P Φ) (hP : 0 < P) (hp : ∀ s s' : ℝ, (∀ u, Φ (s + u) = Φ (s' + u)) → ∃ k : ℤ, s = s' + k * P ∧ k • θ = 0) (hθ : IsOfFinAddOrder θ) :
    Nonempty (AddCircle (addOrderOf θ * P) ≃ₜ Limits Φ) := by
  have hm : 0 < addOrderOf θ := hθ.addOrderOf_pos
  have hmP : 0 < addOrderOf θ * P := mul_pos (by exact_mod_cast hm) hP
  have : Fact (0 < addOrderOf θ * P) := ⟨hmP⟩
  have per : Periodic (fun s => pose Φ (0, s)) (addOrderOf θ * P) := fun s => by
    have := pose_shift h (addOrderOf θ : ℤ) 0 s
    simpa [addOrderOf_nsmul_eq_zero] using this
  have hc : Continuous per.lift := by
    refine QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 ?_
    show Continuous fun s => pose Φ (0, s)
    exact (pose_cont h.cont).comp (continuous_const.prodMk continuous_id)
  have hi : Injective per.lift := by
    intro s t e
    induction s using QuotientAddGroup.induction_on with | H s => ?_
    induction t using QuotientAddGroup.induction_on with | H t => ?_
    have e' : pose Φ (0, s) = pose Φ (0, t) := e
    obtain ⟨k, hk, h0⟩ := hp s t fun u => by simpa [pose] using congrFun e' u
    obtain ⟨j, hj⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.2 h0
    show (s : AddCircle (addOrderOf θ * P)) = (t : AddCircle (addOrderOf θ * P))
    have e2 : (k : ℝ) * P = j • (addOrderOf θ * P) := by rw [hj, zsmul_eq_mul]; push_cast; ring
    rw [hk, e2, AddCircle.coe_add, add_eq_left, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  have hcl : ((AddSubgroup.zmultiples θ).topologicalClosure : Set Turns) = AddSubgroup.zmultiples θ := by
    rw [AddSubgroup.topologicalClosure_coe]; exact (finite_zmultiples.2 hθ).isClosed.closure_eq
  have hr : range per.lift = Limits Φ := by
    rw [limits_eq h hP, hcl]
    ext L
    constructor
    · rintro ⟨s, rfl⟩
      induction s using QuotientAddGroup.induction_on with | H s => ?_
      refine ⟨(⌊s / P⌋ • θ, s - ⌊s / P⌋ * P), ⟨AddSubgroup.zsmul_mem_zmultiples θ _, ?_⟩, ?_⟩
      · have h1 := Int.floor_le (s / P)
        have h2 := Int.lt_floor_add_one (s / P)
        rw [le_div_iff₀ hP] at h1
        rw [div_lt_iff₀ hP] at h2
        constructor <;> dsimp only <;> nlinarith
      · have := pose_shift h ⌊s / P⌋ 0 (s - ⌊s / P⌋ * P)
        rw [sub_add_cancel, zero_add] at this
        exact this.symm
    · rintro ⟨⟨a, s⟩, ⟨ha, -⟩, rfl⟩
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 ha
      refine ⟨((s + k * P : ℝ) : AddCircle (addOrderOf θ * P)), ?_⟩
      show pose Φ (0, s + k * P) = _
      rw [pose_shift h, zero_add]
  exact ⟨(hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

theorem limits_circle [T2Space F] (h : Turned θ P Φ) (hP : 0 < P) (hp : Plain θ P Φ) (hθ : IsOfFinAddOrder θ) :
    Nonempty (AddCircle (addOrderOf θ * P) ≃ₜ Limits Φ) :=
  limits_circle_of_least h hP (fun s s' e => by
    obtain ⟨k, hk, h0⟩ := hp 0 s s' fun u => by rw [zero_vadd]; exact e u
    exact ⟨k, hk, h0.symm⟩) hθ

/-- **A return without a turn**: a path with the least period `S` has one circle of limits, `ℝ/S`, whatever symmetries it has. This is the case of Alpöge and Buckmaster's profile. -/
theorem limits_circle_pure [T2Space F] {S : ℝ} (hS : 0 < S) (hc : Continuous Φ) (hr : ∀ s, Φ (s + S) = Φ s) (hl : ∀ s s' : ℝ, (∀ u, Φ (s + u) = Φ (s' + u)) → ∃ k : ℤ, s = s' + k * S) :
    Nonempty (AddCircle S ≃ₜ Limits Φ) := by
  have h : Turned (0 : Turns) S Φ := ⟨hc, fun s => by rw [zero_vadd, hr]⟩
  have := limits_circle_of_least h hS (fun s s' e => by obtain ⟨k, hk⟩ := hl s s' e; exact ⟨k, hk, smul_zero k⟩) IsOfFinAddOrder.zero
  rwa [addOrderOf_zero, Nat.cast_one, one_mul] at this

/-! ## The torus as a lattice -/

/-- **One return is the nome of the torus**: smaller by `e^{−P}` and turned by `x` is the multiplication by `e^{2πiτ}`, `τ = (x + iP)/2π`, which lies in the upper half-plane. -/
theorem step_is_nome (x : ℝ) {P : ℝ} (hP : 0 < P) :
    ((Real.exp (-P) : ℝ) : ℂ) * Complex.exp (x * Complex.I) = Complex.exp (2 * Real.pi * Complex.I * ((x + P * Complex.I) / (2 * Real.pi))) ∧ 0 < ((x + P * Complex.I) / (2 * Real.pi) : ℂ).im := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  constructor
  · rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    field_simp
    push_cast
    linear_combination (-(P : ℂ)) * Complex.I_sq
  · have e : ((x + P * Complex.I) / (2 * Real.pi) : ℂ) = ((x / (2 * Real.pi) : ℝ) : ℂ) + ((P / (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]
    have := Real.pi_pos
    positivity

/-! ## It is not empty -/

/-- The plane, with the circle turning it. -/
def Plane := ℂ

instance : TopologicalSpace Plane := inferInstanceAs (TopologicalSpace ℂ)
instance : T2Space Plane := inferInstanceAs (T2Space ℂ)
instance : AddAction Turns Plane where
  vadd a z := ((AddCircle.toCircle a : Circle) : ℂ) * (show ℂ from z)
  zero_vadd z := by
    show ((AddCircle.toCircle (0 : Turns) : Circle) : ℂ) * (show ℂ from z) = z
    rw [AddCircle.toCircle_zero, Circle.coe_one, one_mul]
  add_vadd a b z := by
    show ((AddCircle.toCircle (a + b) : Circle) : ℂ) * (show ℂ from z) = (AddCircle.toCircle a : ℂ) * ((AddCircle.toCircle b : ℂ) * (show ℂ from z))
    rw [AddCircle.toCircle_add, Circle.coe_mul, mul_assoc]

instance : ContinuousVAdd Turns Plane where
  continuous_vadd := by
    show Continuous fun p : Turns × ℂ => ((AddCircle.toCircle p.1 : Circle) : ℂ) * p.2
    exact (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)).mul continuous_snd

/-- The size of the example, `2 + e^{2πis/P}`: it comes back after `P` and not before. -/
def beat (P s : ℝ) : ℂ := 2 + Complex.exp ((2 * Real.pi * (s / P) : ℝ) * Complex.I)

/-- Its place in the plane: it beats with the period `P` and turns by `x` in it. -/
def spot (x P s : ℝ) : ℂ := Complex.exp ((s / P * x : ℝ) * Complex.I) * beat P s

/-- The same as a path in `Plane`. -/
def turning (x P : ℝ) : ℝ → Plane := spot x P

theorem turning_vadd (x P s r : ℝ) (a : Turns) : turning x P s = a +ᵥ turning x P r ↔ spot x P s = (AddCircle.toCircle a : ℂ) * spot x P r := Iff.rfl

theorem toCircle_turn (y : ℝ) : ((AddCircle.toCircle (y : Turns) : Circle) : ℂ) = Complex.exp (y * Complex.I) := by
  rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp]

theorem example_turned (x : ℝ) {P : ℝ} (hP : 0 < P) : Turned (x : Turns) P (turning x P) := by
  refine ⟨?_, fun s => ?_⟩
  · show Continuous fun s : ℝ => (Complex.exp ((s / P * x : ℝ) * Complex.I) * (2 + Complex.exp ((2 * Real.pi * (s / P) : ℝ) * Complex.I)) : ℂ)
    fun_prop
  · rw [turning_vadd, toCircle_turn, spot, spot]
    have hP' : P ≠ 0 := hP.ne'
    have e1 : beat P (s + P) = beat P s := by
      rw [beat, beat, show (2 * Real.pi * ((s + P) / P) : ℝ) = 2 * Real.pi * (s / P) + 2 * Real.pi by field_simp]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    rw [e1, show ((s + P) / P * x : ℝ) = x + s / P * x by field_simp; ring, Complex.ofReal_add, add_mul, Complex.exp_add]; ring

theorem spot_size (x P r : ℝ) : ‖spot x P r‖ = ‖beat P r‖ := by rw [spot, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem example_plain (x : ℝ) {P : ℝ} (hP : 0 < P) : Plain (x : Turns) P (turning x P) := by
  intro a s s' h
  have hP' : P ≠ 0 := hP.ne'
  have b0 : beat P 0 = 3 := by rw [beat]; simp; norm_num
  have h0 := (turning_vadd x P _ _ a).1 (h 0)
  rw [add_zero, add_zero] at h0
  have h1 : ‖beat P (s - s')‖ = 3 := by
    have h2 := congrArg norm ((turning_vadd x P _ _ a).1 (h (-s')))
    rw [add_neg_cancel, ← sub_eq_add_neg, norm_mul, Circle.norm_coe, one_mul, spot_size, spot_size, b0] at h2
    simpa using h2
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * Real.pi * ((s - s') / P) := ⟨_, rfl⟩
  have h3 : Real.cos c = 1 := by
    have e : ‖beat P (s - s')‖ ^ 2 = (2 + Real.cos c) ^ 2 + Real.sin c ^ 2 := by
      rw [beat, ← hc, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]; ring
    rw [h1] at e
    linarith [Real.sin_sq_add_cos_sq c]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff c).1 h3
  have hs : s = s' + k * P := by
    have : (k : ℝ) = (s - s') / P := by
      rw [hc, mul_comm (k : ℝ)] at hk
      exact mul_left_cancel₀ Real.two_pi_pos.ne' hk
    rw [this]; field_simp; ring
  refine ⟨k, hs, ?_⟩
  have h4 := (turning_vadd x P _ _ _).1 ((example_turned x hP).int k s')
  rw [← hs, h0] at h4
  have hne : spot x P s' ≠ 0 := fun h5 => by
    have h6 := spot_size x P s'
    rw [h5, norm_zero] at h6
    have h7 : beat P s' = 0 := norm_eq_zero.1 h6.symm
    have h8 : ‖(2 : ℂ)‖ = 1 := by
      rw [show (2 : ℂ) = -Complex.exp ((2 * Real.pi * (s' / P) : ℝ) * Complex.I) from eq_neg_of_add_eq_zero_left h7, norm_neg, Complex.norm_exp_ofReal_mul_I]
    norm_num at h8
  exact AddCircle.injective_toCircle Real.two_pi_pos.ne' (Circle.coe_injective (mul_right_cancel₀ hne h4))

/-- **The torus occurs**: for every angle that does not close there is a path whose limits are one. -/
theorem torus_occurs {x P : ℝ} (hP : 0 < P) (hx : Irrational (x / (2 * Real.pi))) : Nonempty (Turns × AddCircle P ≃ₜ Limits (turning x P)) :=
  limits_torus (example_turned x hP) hP (example_plain x hP) hx

end RH.LightVortex

end
