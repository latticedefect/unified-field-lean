import Vendor.Whole.Jan01.LeadJoins.Counts
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Shift

/-!
# The levels of gravity's lattice come in twins, at every coupling

**In plain words.** On a circle of three or more tables a wave can run one way or the other, and the two cost the same. So the quantum lattice of gravity has infinitely many levels of equal energy, whatever the coupling.
Hence it can be constant in time, be found in each level exactly as often as a warm body would be, and still not be warm: two levels of one energy stand in a fixed relation that no count of levels sees. The
primes have no such twins (`primes_counted`): for them the counts say everything.

* `ham_sym`: every permutation of the points that keeps the coupling commutes with the Hamiltonian (`ham_perm` asks that it commute with the rotation; the mirror does not).
* `mirror`: the points of the circle read backwards. `coupling_mirror`.
* `turnA`, `turnB`: the two flips of the circle that send the point `0` to its two neighbours. They agree only if the neighbours are one point.
* **`twins_infinite`**: on three or more points, at every coupling `ε ≥ 0`, infinitely many levels share their energy with another level.
* **`gravity_not_counted`**: at every temperature there is a state of the lattice, constant in time and with the thermal counts `thermW`, which is not in heat balance. `gravity_kms` has exactly one that is.

**What it does not say.** One and two points are left out: there the two directions are one. Which levels are twins, and how many share one energy, is not said. The Hamiltonian is the lattice's before the rate; a rate
multiplies every level by one number and changes nothing here.

Used by name: `RN`, `RQ`, `mp_perm`, `inner_RQ` (`ManyPoints/Shift.lean`), `eigB_eigen`, `prodVec`, `op_formalAdjoint`, `lamN_zero`, `twin` (`Counts.lean`), `thermW`, `levels_lattice`. The proofs of `inner_coup_sym` and
`ham_sym` are those of `inner_coupOp_RQ` and `ham_perm` with the weaker hypothesis.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.LeadJoins

open MeasureTheory Set Filter UpperHalfPlane RH.ThermalFlow RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology InnerProductSpace ComplexConjugate

/-! ## 1. Symmetries of the coupling are symmetries of the Hamiltonian -/

section sym

variable {N : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : ∀ z : Fin N → ℍ, coupling (z ∘ σ) = coupling z)
include hσ

theorem inner_coup_sym (u v : QN N) : ⟪RQ σ u, coupOp N (RQ σ v)⟫_ℂ = ⟪u, coupOp N v⟫_ℂ := by
  rw [inner_coupOp, inner_coupOp, emb_RQ, emb_RQ]
  let G : (Fin N → ℍ) → ℂ := fun z => ((coupling z : ℝ) : ℂ) * (conj (embN N u z) * embN N v z)
  have hG : AEStronglyMeasurable G (muN N) := by
    refine ((Complex.continuous_ofReal.comp ?_).aestronglyMeasurable).mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _))
    exact continuous_finsetSum _ fun i _ => (continuous_gap i).pow 2
  have h1 : ∫ z, G (z ∘ σ) ∂muN N = ∫ z, G z ∂muN N := by
    have h2 := integral_map (mp_perm σ).measurable.aemeasurable (by rw [(mp_perm σ).map_eq]; exact hG)
    rw [(mp_perm σ).map_eq] at h2
    exact h2.symm
  refine Eq.trans (integral_congr_ae ?_) h1
  filter_upwards [RN_ae σ (embN N u), RN_ae σ (embN N v)] with z a b
  rw [a, b]
  simp only [G]
  rw [hσ]

/-- **Every permutation of the points that keeps the coupling commutes with the Hamiltonian.** -/
theorem ham_sym {κ : Type*} (T : WaveSystem κ) {ε : ℝ} (hε : 0 ≤ ε) (x : (ham T N hε).domain) :
    ∃ h : RN σ (x : HN N) ∈ (ham T N hε).domain, ham T N hε ⟨RN σ x, h⟩ = RN σ (ham T N hε x) := by
  obtain ⟨u, hu, h⟩ := (mem_op_iff (formE T N) (one_le_formM N hε) x (ham T N hε x)).1 ⟨x.2, rfl⟩
  have hu' : embN N u = x := hu
  refine (mem_op_iff (formE T N) (one_le_formM N hε) _ _).2 ⟨RQ σ u, ?_, fun v => ?_⟩
  · show embN N (RQ σ u) = _
    rw [emb_RQ, hu']
  · obtain ⟨w, rfl⟩ : ∃ w, RQ σ w = v := ⟨_, RQ_inv σ v⟩
    have h1 := h w
    have h2 : ∀ w, (formE T N).emb w = embN N w := fun _ => rfl
    rw [h2, h2, inner_pert] at h1 ⊢
    rw [inner_RQ, inner_coup_sym hσ, emb_RQ, emb_RQ, LinearIsometry.inner_map_map, LinearIsometry.inner_map_map]
    exact h1

variable {κ : Type*} (T : WaveSystem κ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε)

/-- A symmetry does not mix levels of different energy. -/
theorem sym_off {j k : ℕ} (h : lamN T N j ε ≠ lamN T N k ε) : ⟪eigB T N hε j, RN σ (eigB T N hε k)⟫_ℂ = 0 := by
  obtain ⟨hj, ej⟩ := eigB_eigen T N hε j
  obtain ⟨hk, ek⟩ := eigB_eigen T N hε k
  obtain ⟨hs, es⟩ := ham_sym hσ T hε ⟨_, hk⟩
  have h1 : ⟪ham T N hε ⟨_, hj⟩, RN σ (eigB T N hε k)⟫_ℂ = ⟪eigB T N hε j, ham T N hε ⟨_, hs⟩⟫_ℂ :=
    op_formalAdjoint (formE T N) (one_le_formM N hε) ⟨_, hj⟩ ⟨_, hs⟩
  rw [es, ej, ek, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
  have h2 : ((lamN T N j ε : ℂ) - lamN T N k ε) ≠ 0 := by rw [← Complex.ofReal_sub]; exact_mod_cast sub_ne_zero.2 h
  refine (mul_eq_zero.1 ?_).resolve_left h2
  rw [sub_mul, h1, sub_self]

/-- On a level with an energy of its own a symmetry is a number. -/
theorem sym_single {k : ℕ} (h : ∀ j, j ≠ k → lamN T N j ε ≠ lamN T N k ε) : ∃ c : ℂ, RN σ (eigB T N hε k) = c • eigB T N hε k := by
  refine ⟨⟪eigB T N hε k, RN σ (eigB T N hε k)⟫_ℂ, ?_⟩
  refine ((eigB T N hε).hasSum_repr (RN σ (eigB T N hε k))).unique ?_
  simp only [HilbertBasis.repr_apply_apply]
  exact hasSum_single k fun j hj => by rw [sym_off hσ T hε (h j hj), zero_smul]

end sym

/-! ## 2. Moving the points -/

section move
variable {N : ℕ}

theorem RN_mul (σ τ : Equiv.Perm (Fin N)) (f : HN N) : RN σ (RN τ f) = RN (σ * τ) f := by
  refine Lp.ext ?_
  have h2 := (mp_perm σ).quasiMeasurePreserving.ae (RN_ae τ f)
  filter_upwards [RN_ae σ (RN τ f), h2, RN_ae (σ * τ) f] with z a b c
  rw [a, b, c]
  rfl

theorem RN_one (f : HN N) : RN (1 : Equiv.Perm (Fin N)) f = f := by
  refine Lp.ext ?_
  filter_upwards [RN_ae (1 : Equiv.Perm (Fin N)) f] with z a
  rw [a]; rfl

theorem RN_inner (σ : Equiv.Perm (Fin N)) (f g : HN N) : ⟪f, RN σ g⟫_ℂ = ⟪RN σ⁻¹ f, g⟫_ℂ := by
  rw [← (RN σ⁻¹).inner_map_map f, RN_mul, inv_mul_cancel, RN_one]

theorem RN_prodVec (σ : Equiv.Perm (Fin N)) (f : Fin N → H) : RN σ (prodVec f) = prodVec (f ∘ σ.symm) := by
  refine Lp.ext ?_
  have h2 := (mp_perm σ).quasiMeasurePreserving.ae (prodVec_ae f)
  filter_upwards [RN_ae σ (prodVec f), h2, prodVec_ae (f ∘ σ.symm)] with z a b c
  rw [a, b, c]
  refine Eq.trans ?_ (Equiv.prod_comp σ fun i => ((f ∘ σ.symm) i : ℍ → ℂ) (z i))
  exact Finset.prod_congr rfl fun i _ => by simp

end move

/-! ## 3. The circle and its mirror image -/

variable {n : ℕ}

/-- The circle read backwards. -/
def mirror (n : ℕ) : Equiv.Perm (Fin (n + 1)) := Equiv.neg _

theorem coupling_mirror (z : Fin (n + 1) → ℍ) : coupling (z ∘ mirror n) = coupling z := by
  rw [coupling, coupling]
  refine Eq.trans ?_ (Equiv.sum_comp ((Equiv.addRight (1 : Fin (n + 1))).trans (Equiv.neg _)) fun i => gap i z ^ 2)
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : -(i + 1) + 1 = -i := by abel
  simp only [gap, mirror, Function.comp_apply, Equiv.neg_apply, Equiv.trans_apply, Equiv.coe_addRight, finRotate_apply, e1]
  rw [dist_comm]

theorem coupling_rot (z : Fin (n + 1) → ℍ) : coupling (z ∘ finRotate (n + 1)) = coupling z := coupling_perm (fun _ => rfl) z

/-- The flip of the circle that takes `0` to `1`. -/
def turnA (n : ℕ) : Equiv.Perm (Fin (n + 1)) := finRotate (n + 1) * mirror n

/-- The flip of the circle that takes `0` to `−1`. -/
def turnB (n : ℕ) : Equiv.Perm (Fin (n + 1)) := mirror n * finRotate (n + 1)

theorem turnA_apply (i : Fin (n + 1)) : turnA n i = -i + 1 := by rw [turnA, Equiv.Perm.mul_apply, finRotate_apply]; rfl

theorem turnB_apply (i : Fin (n + 1)) : turnB n i = -(i + 1) := by rw [turnB, Equiv.Perm.mul_apply, finRotate_apply]; rfl

theorem turnA_inv : (turnA n)⁻¹ = turnA n :=
  inv_eq_of_mul_eq_one_left (Equiv.ext fun i => by rw [Equiv.Perm.mul_apply, turnA_apply, turnA_apply, Equiv.Perm.one_apply]; abel)

theorem turnB_inv : (turnB n)⁻¹ = turnB n :=
  inv_eq_of_mul_eq_one_left (Equiv.ext fun i => by rw [Equiv.Perm.mul_apply, turnB_apply, turnB_apply, Equiv.Perm.one_apply]; abel)

/-- From three points on the two neighbours of a point are two. -/
theorem neighbours (hn : 2 ≤ n) : (1 : Fin (n + 1)) ≠ -1 := fun h => by
  have h1 : (1 : Fin (n + 1)) + 1 = 0 := by nth_rw 1 [h]; exact neg_add_cancel 1
  have h2 := congrArg Fin.val h1
  have h3 : ((1 : Fin (n + 1)) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h3, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at h2
  omega

/-! ## 4. The twins -/

variable {κ : Type*} (T : WaveSystem κ) {ε : ℝ}

include T in
/-- There are infinitely many waves at a point. -/
theorem waves_infinite : Infinite κ := by
  obtain ⟨g, -⟩ := lamN_zero T 1
  by_contra h
  rw [not_infinite_iff_finite] at h
  exact not_finite_iff_infinite.2 (Infinite.of_injective g g.injective) inferInstance

/-- On a level with an energy of its own the two flips agree. -/
theorem turns_agree (hε : 0 ≤ ε) {k : ℕ} (h : ∀ j, j ≠ k → lamN T (n + 1) j ε ≠ lamN T (n + 1) k ε) :
    RN (turnA n) (eigB T (n + 1) hε k) = RN (turnB n) (eigB T (n + 1) hε k) := by
  obtain ⟨c, hc⟩ := sym_single coupling_rot T hε h
  obtain ⟨d, hd⟩ := sym_single coupling_mirror T hε h
  rw [turnA, turnB, ← RN_mul, ← RN_mul, hc, hd, map_smul, map_smul, hc, hd, smul_comm]

/-- **From three points on, infinitely many levels of the lattice of gravity have a twin of the same energy, at every coupling.** -/
theorem twins_infinite (hn : 2 ≤ n) (hε : 0 ≤ ε) : {k : ℕ | ∃ j, j ≠ k ∧ levN T n ε j = levN T n ε k}.Infinite := by
  classical
  intro hfin
  have hκ := waves_infinite T
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, ∀ k, k ∉ S → ∀ j, j ≠ k → lamN T (n + 1) j ε ≠ lamN T (n + 1) k ε :=
    ⟨hfin.toFinset, fun k hk j hj h => hk (hfin.mem_toFinset.2 ⟨j, hj, by rw [levN, levN, h]⟩)⟩
  -- the difference of the two flips lives on the finitely many levels of `S`
  have hD : ∀ x : HN (n + 1), RN (turnA n) x - RN (turnB n) x ∈ Submodule.span ℂ (Set.range fun k : S => eigB T (n + 1) hε k) := fun x => by
    have h1 := (eigB T (n + 1) hε).hasSum_repr (RN (turnA n) x - RN (turnB n) x)
    have h2 : ∀ k, k ∉ S → (eigB T (n + 1) hε).repr (RN (turnA n) x - RN (turnB n) x) k • eigB T (n + 1) hε k = 0 := fun k hk => by
      rw [HilbertBasis.repr_apply_apply, inner_sub_right, RN_inner, RN_inner, turnA_inv, turnB_inv, turns_agree T hε (hS k hk), sub_self, zero_smul]
    rw [← (hasSum_sum_of_ne_finset_zero h2).unique h1]
    exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
  -- one wave at `0`, moved to the two neighbours
  obtain ⟨m0⟩ : Nonempty κ := inferInstance
  let P : Fin (n + 1) → κ → HN (n + 1) := fun p m => prodVec (Function.update (fun _ => T.b m0) p (T.b m))
  have hP : ∀ (σ : Equiv.Perm (Fin (n + 1))) p m, RN σ (P p m) = P (σ p) m := fun σ p m => by
    show RN σ (prodVec _) = prodVec _
    rw [RN_prodVec]
    congr 1
    funext i
    rw [Function.comp_apply]
    by_cases h : i = σ p
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne fun h' => h (by rw [← h']; simp)]
  have hI : ∀ p q m l, m ≠ m0 → l ≠ m0 → ⟪P p m, P q l⟫_ℂ = if p = q ∧ m = l then 1 else 0 := fun p q m l hm hl => by
    have on := orthonormal_iff_ite.1 T.b.orthonormal
    show ⟪prodVec _, prodVec _⟫_ℂ = _
    rw [inner_prodVec]
    by_cases h : p = q
    · subst h
      by_cases h2 : m = l
      · subst h2
        rw [if_pos ⟨rfl, rfl⟩]
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases hi : i = p
        · subst hi; rw [Function.update_self, on, if_pos rfl]
        · rw [Function.update_of_ne hi, on, if_pos rfl]
      · rw [if_neg fun h => h2 h.2]
        exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [Function.update_self, Function.update_self, on, if_neg h2])
    · rw [if_neg fun h' => h h'.1]
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by rw [Function.update_self, Function.update_of_ne h, on, if_neg hm])
  let D : {m : κ // m ≠ m0} → HN (n + 1) := fun m => RN (turnA n) (P 0 m) - RN (turnB n) (P 0 m)
  have hDe : ∀ m, D m = P 1 m - P (-1) m := fun m => by
    show RN _ _ - RN _ _ = _
    rw [hP, hP, turnA_apply, turnB_apply, neg_zero, zero_add]
  have hli : LinearIndependent ℂ D := by
    refine linearIndependent_iff'.2 fun s g hg m hm => ?_
    have h1 := congrArg (fun v => ⟪P 1 m, v⟫_ℂ) hg
    simp only [inner_sum, inner_smul_right, inner_zero_right] at h1
    rw [Finset.sum_eq_single m ?_ fun h => absurd hm h] at h1
    · rwa [hDe, inner_sub_right, hI _ _ _ _ m.2 m.2, hI _ _ _ _ m.2 m.2, if_pos ⟨rfl, rfl⟩, if_neg fun h => neighbours hn h.1, sub_zero, mul_one] at h1
    · intro l _ hl
      rw [hDe, inner_sub_right, hI _ _ _ _ m.2 l.2, hI _ _ _ _ m.2 l.2, if_neg fun h => hl (Subtype.ext h.2).symm, if_neg fun h => hl (Subtype.ext h.2).symm, sub_zero, mul_zero]
  have hf := hli.finite_of_le_span_finite _ (Set.range fun k : S => eigB T (n + 1) hε k) (by rintro _ ⟨m, rfl⟩; exact hD _)
  have hi : Infinite {m : κ // m ≠ m0} := (Set.finite_singleton m0).infinite_compl.to_subtype
  exact not_finite_iff_infinite.2 hi hf

/-- **Gravity is not known from its counts.** From three points on, at every coupling and every temperature, a state of the lattice is constant in time, is found in every level exactly as often as the thermal state,
and is not in heat balance. -/
theorem gravity_not_counted (hn : 2 ≤ n) (hε : 0 ≤ ε) {U : ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hU : Clock (eigB T (n + 1) hε) (levN T n ε) U) {β : ℝ} (hβ : 0 < β) :
    ∃ φ, NState (eigB T (n + 1) hε) φ ∧ Steady U φ ∧ (∀ k, φ (jump (eigB T (n + 1) hε) k k) = (thermW T n ε β k : ℂ)) ∧ ¬Kms U β φ := by
  have hZ : Summable (wt (levN T n ε) β) := (levels_lattice T n hε).summable β hβ
  obtain ⟨k, j, hj, h⟩ := (twins_infinite T hn hε).nonempty
  have hs := twin_state (e := eigB T (n + 1) hε) (hZ := hZ) hj h
  refine ⟨_, hs, twin_steady hU h, fun i => twin_counts hj i, fun hk => ?_⟩
  obtain ⟨_, h1⟩ := (kms_iff hU hβ hs).1 hk
  exact twin_ne hj h1

end RH.LeadJoins

#print axioms RH.LeadJoins.ham_sym
#print axioms RH.LeadJoins.twins_infinite
#print axioms RH.LeadJoins.gravity_not_counted
