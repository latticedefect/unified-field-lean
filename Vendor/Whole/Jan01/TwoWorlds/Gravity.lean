import Vendor.Whole.Jan01.FrontPage.Two
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Vendor.Whole.Jan01.TwoWorlds.Apart
import Vendor.Whole.Jan01.TwoWorlds.FourPoints

/-!
# The tables of gravity are never independent in the warmth, unless the coupling is zero

**In plain words.** The quantum lattice of gravity is a ring of tables, each tied to the next by the squared distance of their points, with the strength `ε`. Keep it warm, at any temperature. If `ε = 0` what one table shows says nothing of the others. If `ε > 0`, however small, and however hot
the ring, something seen on one table does say something of the others.

* `flat`: if the clock of the whole is a clock for each table, then between two products that are perpendicular on two different tables the energy has no entry.
* `ham_speed`: the clock of gravity's lattice moves at the speed given by the Hamiltonian `ham`.
* `free_clock`: at `ε = 0` it is a clock for each table.
* **`gravity_apart_iff`**: for `n + 1 ≥ 2` tables, `ε ≥ 0` and every `β > 0`: the warm state of the world `gravity T n` is `Apart` iff `ε = 0`.
* **`gravity_sees`**: at `ε = 0` the ring seen from one table is that table alone, in its own warm state.

Used by name: `gravity`, `gravity_warm` (`FrontPage/Two.lean`), `ham_core`, `ham_zero_waveBasis`, `op_formalAdjoint`, `eigB_eigen`, `levN` (`Dec24/GravityLaw/ManyPoints`, `Dec25/RootIILimit`). Known there: the levels and the evolution tend to the uncoupled ones as `ε → 0` (`lamN_decoupling`, `flow_decouples_form`).

**What it is not.** It gives no size: how much the tables know of each other at a given `ε` and temperature is not bounded below here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwoWorlds

open Complex Set Filter RH.ThermalFlow RH.LeadJoins RH.CascadeScout RH.FrontPage RH.GravityLaw.ManyPoints RH.GravityLaw.RootIILimit RH.BilliardBound

open scoped Topology InnerProductSpace ComplexOrder

variable {N : ℕ}

/-! ## 1. What a clock for each table cannot do -/

/-- **No entry of the energy between products that differ on two tables.** -/
theorem flat {κ : Type*} {b : Fin N → HilbertBasis κ ℂ H} {F : Fin N → κ → ℝ} {V : Fin N → ℝ → H ≃ₗᵢ[ℂ] H} (hV : ∀ i, Clock (b i) (F i) (V i))
    {x y : Fin N → H} (hx : ∀ i, x i ≠ 0) {g : HN N} (hg : ∀ z : HN N, HasDerivAt (fun t : ℝ => ⟪z, tensorU (fun i => V i t) (prodVec x)⟫_ℂ) (I * ⟪z, g⟫_ℂ) 0)
    {a c : Fin N} (hac : a ≠ c) (ha : ⟪y a, x a⟫_ℂ = 0) (hc : ⟪y c, x c⟫_ℂ = 0) : ⟪prodVec y, g⟫_ℂ = 0 := by
  have z0 : ∀ (i : Fin N), V i 0 (x i) = x i := fun i => by
    have h := (hV i).add 0 0 (x i); rw [add_zero] at h; exact ((V i 0).injective h).symm
  have val : ∀ (z : Fin N → H) (t : ℝ), ⟪prodVec z, tensorU (fun i => V i t) (prodVec x)⟫_ℂ = ∏ i, ⟪z i, V i t (x i)⟫_ℂ := fun z t => by rw [tensorU_prodVec, inner_prodVec]
  have cont : ∀ (i : Fin N) (w : H), Continuous fun t : ℝ => ⟪w, V i t (x i)⟫_ℂ := fun i w => clock_continuous (hV i) w (x i)
  -- the other tables
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℂ, R = fun t => ∏ i ∈ Finset.univ.erase a, ⟪x i, V i t (x i)⟫_ℂ := ⟨_, rfl⟩
  have Rc : Continuous R := by rw [hR]; exact continuous_finsetProd _ fun i _ => cont i _
  have R0 : R 0 ≠ 0 := by
    rw [hR]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [z0]; exact inner_self_ne_zero.2 (hx i)
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℂ, p = fun t => ⟪y a, V a t (x a)⟫_ℂ := ⟨_, rfl⟩
  have p0 : p 0 = 0 := by rw [hp]; show ⟪y a, V a 0 (x a)⟫_ℂ = 0; rw [z0, ha]
  -- the table `a` alone has a speed
  have h1 : Tendsto (fun t : ℝ => t⁻¹ • p t) (𝓝[≠] 0) (𝓝 (I * ⟪prodVec (Function.update x a (y a)), g⟫_ℂ / R 0)) := by
    have k := (hg (prodVec (Function.update x a (y a)))).tendsto_slope_zero
    have e : ∀ t, ⟪prodVec (Function.update x a (y a)), tensorU (fun i => V i t) (prodVec x)⟫_ℂ = p t * R t := fun t => by
      rw [val, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), Function.update_self, hp, hR]
      congr 1
      exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    simp only [e, zero_add, p0, zero_mul, sub_zero] at k
    have hR' : Tendsto R (𝓝[≠] 0) (𝓝 (R 0)) := (Rc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine (k.div hR' R0).congr' ?_
    filter_upwards [hR'.eventually_ne R0] with t ht
    rw [Pi.div_apply, smul_mul_assoc', mul_div_assoc, div_self ht, mul_one]
  -- so two tables together have none
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℂ, S = fun t => ∏ i ∈ Finset.univ.erase a, ⟪y i, V i t (x i)⟫_ℂ := ⟨_, rfl⟩
  have Sc : Continuous S := by rw [hS]; exact continuous_finsetProd _ fun i _ => cont i _
  have S0 : S 0 = 0 := by
    rw [hS]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hac.symm, Finset.mem_univ c⟩) (by rw [z0, hc])
  have k := (hg (prodVec y)).tendsto_slope_zero
  have e : ∀ t, ⟪prodVec y, tensorU (fun i => V i t) (prodVec x)⟫_ℂ = p t * S t := fun t => by
    rw [val, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a), hp, hS]
  simp only [e, zero_add, p0, zero_mul, sub_zero] at k
  have h2 := h1.mul ((Sc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
  rw [S0, mul_zero] at h2
  have h3 := tendsto_nhds_unique (k.congr fun t => (smul_mul_assoc' t _ _)) h2
  exact (mul_eq_zero.1 h3).resolve_left I_ne_zero
where
  smul_mul_assoc' (t : ℝ) (u v : ℂ) : t⁻¹ • (u * v) = t⁻¹ • u * v := (smul_mul_assoc _ _ _).symm

/-! ## 2. The clock of gravity and the Hamiltonian -/

section ham

variable {κ : Type*} (T : WaveSystem κ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε)

/-- The entries of the energy on a vector of one energy. -/
theorem ham_coef {v : HN N} {c : ℝ} (hv : ∃ h : v ∈ (ham T N hε).domain, ham T N hε ⟨v, h⟩ = (c : ℂ) • v) (x : (ham T N hε).domain) :
    ⟪v, ham T N hε x⟫_ℂ = c * ⟪v, (x : HN N)⟫_ℂ := by
  obtain ⟨h, e⟩ := hv
  have k : ⟪ham T N hε ⟨v, h⟩, (x : HN N)⟫_ℂ = ⟪v, ham T N hε x⟫_ℂ := op_formalAdjoint (formE T N) (one_le_formM N hε) ⟨v, h⟩ x
  rw [← k, e, inner_smul_left, Complex.conj_ofReal]

/-- **The clock moves at the speed of the Hamiltonian**, with the zero of energy at `m`. -/
theorem ham_speed {ι : Type*} {e : HilbertBasis ι ℂ (HN N)} {lam : ι → ℝ} {m : ℝ} {U : ℝ → HN N ≃ₗᵢ[ℂ] HN N} (hU : Clock e (fun k => lam k - m) U)
    (he : ∀ k, ∃ h : e k ∈ (ham T N hε).domain, ham T N hε ⟨e k, h⟩ = (lam k : ℂ) • e k) (x : (ham T N hε).domain) (y : HN N) :
    HasDerivAt (fun t : ℝ => ⟪y, U t x⟫_ℂ) (I * ⟪y, ham T N hε x - (m : ℂ) • (x : HN N)⟫_ℂ) 0 :=
  clock_deriv hU (fun k => by rw [inner_sub_right, inner_smul_right, ham_coef T hε (he k)]; push_cast; ring) y

end ham

section gravity

variable {κ : Type*} (T : WaveSystem κ) (n : ℕ)

/-- **At zero coupling the clock is a clock for each table.** -/
theorem free_clock {U : ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hU : Clock (eigB T (n + 1) le_rfl) (levN T n 0) U) :
    Clock (prodBasis fun _ : Fin (n + 1) => T.b) (fun J => ∑ i, (T.ev (J i) - lamN T (n + 1) 0 0 / (n + 1))) U := fun t J => by
  have hs : ∑ i, (T.ev (J i) - lamN T (n + 1) 0 0 / (n + 1)) = T.evN J - lamN T (n + 1) 0 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, WaveSystem.evN]
    push_cast
    rw [mul_div_cancel₀ _ (by positivity)]
  show U t _ = exp (I * t * ((∑ i, (T.ev (J i) - lamN T (n + 1) 0 0 / (n + 1)) : ℝ) : ℂ)) • _
  rw [hs]
  refine turn_of_eigen hU (fun k hk => ?_) t
  obtain ⟨h, e⟩ := ham_zero_waveBasis T (n + 1) J
  have k1 := ham_coef T le_rfl (eigB_eigen T (n + 1) le_rfl k) ⟨T.waveBasis (n + 1) J, h⟩
  rw [e, ← T.evN_eq, inner_smul_right] at k1
  have k2 : T.evN J = lamN T (n + 1) k 0 := by exact_mod_cast mul_right_cancel₀ (show ⟪eigB T (n + 1) le_rfl k, T.waveBasis (n + 1) J⟫_ℂ ≠ 0 from hk) k1
  rw [levN, k2]

/-- **Gravity's tables are not independent**: with the coupling on, the clock is not one for each table. -/
theorem not_apart_clock (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) {U : ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hU : Clock (eigB T (n + 1) hε.le) (levN T n ε) U)
    {b : Fin (n + 1) → HilbertBasis ℕ ℂ H} {F : Fin (n + 1) → ℕ → ℝ} {V : Fin (n + 1) → ℝ → H ≃ₗᵢ[ℂ] H} (hV : ∀ i, Clock (b i) (F i) (V i))
    (h : ∀ t, U t = tensorU fun i => V i t) : False := by
  -- two places in the table, and a probe that sees both
  obtain ⟨P, Q, hP, hQ, hPQ⟩ : ∃ P Q : UpperHalfPlane, P ∈ tile ∧ Q ∈ tile ∧ P ≠ Q := by
    refine ⟨ptH (1 / 4) (show (0 : ℝ) < 2 by norm_num), ptH (1 / 4) (show (0 : ℝ) < 3 by norm_num), ?_, ?_, fun h0 => ?_⟩
    · refine ⟨by rw [ptH_re]; norm_num, by rw [ptH_re]; norm_num, ?_⟩
      show 1 < Complex.normSq (((1 / 4 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * I); rw [Complex.normSq_add_mul_I]; norm_num
    · refine ⟨by rw [ptH_re]; norm_num, by rw [ptH_re]; norm_num, ?_⟩
      show 1 < Complex.normSq (((1 / 4 : ℝ) : ℂ) + ((3 : ℝ) : ℂ) * I); rw [Complex.normSq_add_mul_I]; norm_num
    · have := congrArg UpperHalfPlane.im h0
      rw [ptH_im, ptH_im] at this; norm_num at this
  obtain ⟨f, hf, fP, fQ⟩ := exists_probe hP hQ
  obtain ⟨a, c, hc⟩ : ∃ a c : Fin (n + 1), c = finRotate (n + 1) a := ⟨0, _, rfl⟩
  have hac : a ≠ c := by rw [hc]; exact (rot_ne (by omega) a).symm
  have hx0 : hf.vec ≠ 0 := fun h0 => by
    obtain ⟨_, g, _, _, k⟩ := exists_look hf (A := {z | 0 < f z}) (isOpen_lt continuous_const (hf.smooth.continuous.comp UpperHalfPlane.continuous_coe)) fP hP fun z hz => hz
    rw [h0, inner_zero_right] at k; exact zero_ne_one k
  -- the coupling has no entry between products that differ on two tables
  have key : ∀ y : Fin (n + 1) → H, ⟪y a, hf.vec⟫_ℂ = 0 → ⟪y c, hf.vec⟫_ℂ = 0 → ⟪prodVec y, hf.coup (n + 1)⟫_ℂ = 0 := fun y h1 h2 => by
    let X : Core (n + 1) := ⟨probeF f (n + 1), hf.core (n + 1)⟩
    have hX : cv none X = prodVec fun _ => hf.vec := hf.cv_eq (n + 1)
    have hin : ⟪prodVec y, prodVec fun _ : Fin (n + 1) => hf.vec⟫_ℂ = 0 := by rw [inner_prodVec]; exact Finset.prod_eq_zero (Finset.mem_univ a) h1
    have hcv : ⟪prodVec y, cv none X⟫_ℂ = 0 := by rw [hX]; exact hin
    obtain ⟨d1, e1⟩ := ham_core T (n + 1) hε.le X
    obtain ⟨d0, e0⟩ := ham_core T (n + 1) le_rfl X
    have s1 : ⟪prodVec y, ham T (n + 1) hε.le ⟨cv none X, d1⟩⟫_ℂ = 0 := by
      have k := flat hV (x := fun _ => hf.vec) (y := y) (fun _ => hx0) (g := ham T (n + 1) hε.le ⟨cv none X, d1⟩ - (lamN T (n + 1) 0 ε : ℂ) • cv none X) (fun z => by
        have := ham_speed T hε.le hU (eigB_eigen T (n + 1) hε.le) ⟨cv none X, d1⟩ z
        simp only [h, hX] at this ⊢
        exact this) hac h1 h2
      rwa [inner_sub_right, inner_smul_right, hcv, mul_zero, sub_zero] at k
    have s0 : ⟪prodVec y, ham T (n + 1) le_rfl ⟨cv none X, d0⟩⟫_ℂ = 0 := by
      obtain ⟨V0, hV0⟩ := exists_clock T.b T.ev
      have hU0 : Clock (T.waveBasis (n + 1)) (fun J => T.evN J - 0) fun t => tensorU fun _ => V0 t := by
        have := clock_beside (N := n + 1) (b := fun _ => T.b) (F := fun _ => T.ev) (V := fun _ => V0) fun _ => hV0
        have e : (fun J => T.evN J - 0) = fun J : Fin (n + 1) → κ => ∑ i, T.ev (J i) := by funext J; rw [sub_zero]; rfl
        rw [e]; exact this
      have k := flat (fun _ => hV0) (x := fun _ => hf.vec) (y := y) (fun _ => hx0) (g := ham T (n + 1) le_rfl ⟨cv none X, d0⟩ - ((0 : ℝ) : ℂ) • cv none X) (fun z => by
        have := ham_speed T le_rfl hU0 (fun J => by obtain ⟨q, r⟩ := ham_zero_waveBasis T (n + 1) J; exact ⟨q, by rw [r, T.evN_eq]⟩) ⟨cv none X, d0⟩ z
        rw [← hX]
        exact this) hac h1 h2
      rwa [ofReal_zero, zero_smul, sub_zero] at k
    have e2 : ham T (n + 1) hε.le ⟨cv none X, d1⟩ - ham T (n + 1) le_rfl ⟨cv none X, d0⟩ = (ε : ℂ) • hf.coup (n + 1) := by
      refine MeasureTheory.Lp.ext ?_
      filter_upwards [e1, e0, MeasureTheory.Lp.coeFn_sub (ham T (n + 1) hε.le ⟨cv none X, d1⟩) (ham T (n + 1) le_rfl ⟨cv none X, d0⟩),
        MeasureTheory.Lp.coeFn_smul (ε : ℂ) (hf.coup (n + 1)), (memLp_coupling_core (n + 1) (hf.core (n + 1))).coeFn_toLp] with z q1 q2 q3 q4 q5
      have q5' : (hf.coup (n + 1) : (Fin (n + 1) → UpperHalfPlane) → ℂ) z = ((coupling z : ℝ) : ℂ) * probeF f (n + 1) (cz z) := q5
      rw [q3, Pi.sub_apply, q1, q2, q4, Pi.smul_apply, q5', smul_eq_mul]
      show _ + _ * (_ * probeF f (n + 1) (cz z)) - (_ + _ * (_ * probeF f (n + 1) (cz z))) = _
      push_cast; ring
    have e3 := congrArg (fun v => ⟪prodVec y, v⟫_ℂ) e2
    simp only [inner_sub_right, s1, s0, sub_zero, inner_smul_right] at e3
    exact (mul_eq_zero.1 e3.symm).resolve_left (by exact_mod_cast hε.ne')
  -- look near the four configurations
  have four := four_points (N := n + 1) (by omega) a hPQ
  rw [← hc] at four
  obtain ⟨D, hD⟩ : ∃ D : UpperHalfPlane → UpperHalfPlane → ℝ, D = fun p q => coupling (put a c P p q) := ⟨_, rfl⟩
  have four' : D P P - D P Q - D Q P + D Q Q < 0 := by rw [hD]; exact four
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = -(D P P - D P Q - D Q P + D Q Q) / 8 := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; linarith
  have hcont : Continuous (coupling : (Fin (n + 1) → UpperHalfPlane) → ℝ) := continuous_finsetSum _ fun i _ => (continuous_gap i).pow 2
  have near : ∀ p q, ∃ r > 0, ∀ z : Fin (n + 1) → UpperHalfPlane, (∀ i, dist (z i) (put a c P p q i) < r) → |coupling z - D p q| ≤ δ := fun p q => by
    obtain ⟨r, r0, hr⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := put a c P p q)) δ δ0
    refine ⟨r, r0, fun z hz => ?_⟩
    have := hr ((dist_pi_lt_iff r0).2 hz)
    rw [Real.dist_eq] at this
    rw [hD]; exact this.le
  obtain ⟨r1, p1, k1⟩ := near P P
  obtain ⟨r2, p2, k2⟩ := near P Q
  obtain ⟨r3, p3, k3⟩ := near Q P
  obtain ⟨r4, p4, k4⟩ := near Q Q
  obtain ⟨r, hr⟩ : ∃ r, r = min (min r1 r2) (min r3 r4) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact lt_min (lt_min p1 p2) (lt_min p3 p4)
  let A : UpperHalfPlane → Set UpperHalfPlane := fun p => Metric.ball p r ∩ {z | 0 < f z}
  have hA : ∀ p, IsOpen (A p) := fun p => Metric.isOpen_ball.inter (isOpen_lt continuous_const (hf.smooth.continuous.comp UpperHalfPlane.continuous_coe))
  obtain ⟨cP, gP, c0P, aP, iP⟩ := exists_look hf (hA P) ⟨Metric.mem_ball_self r0, fP⟩ hP fun z hz => hz.2
  obtain ⟨cQ, gQ, c0Q, aQ, iQ⟩ := exists_look hf (hA Q) ⟨Metric.mem_ball_self r0, fQ⟩ hQ fun z hz => hz.2
  let g : Bool → H := fun s => if s then gQ else gP
  let cc : Bool → ℝ := fun s => if s then cQ else cP
  let pt : Bool → UpperHalfPlane := fun s => if s then Q else P
  have gs : ∀ s, 0 ≤ cc s ∧ (g s : UpperHalfPlane → ℂ) =ᵐ[muT] (A (pt s)).indicator (fun _ => (cc s : ℂ)) ∧ ⟪g s, hf.vec⟫_ℂ = 1 := fun s => by
    cases s
    · exact ⟨c0P, aP, iP⟩
    · exact ⟨c0Q, aQ, iQ⟩
  let J : Bool → Bool → Fin (n + 1) → Bool := fun s t i => if i = a then s else if i = c then t else false
  have hJ : ∀ s t i, pt (J s t i) = put a c P (pt s) (pt t) i := fun s t i => by simp only [J, put]; split_ifs <;> rfl
  have look : ∀ s t r', r ≤ r' → (∀ z : Fin (n + 1) → UpperHalfPlane, (∀ i, dist (z i) (put a c P (pt s) (pt t) i) < r') → |coupling z - D (pt s) (pt t)| ≤ δ) →
      ‖⟪prodVec fun i => g (J s t i), hf.coup (n + 1)⟫_ℂ - D (pt s) (pt t)‖ ≤ δ := fun s t r' hr' k =>
    reads_coupling hf (A := fun i => A (pt (J s t i))) (fun i => (gs _).1) (fun i => (gs _).2.1) (fun i => (gs _).2.2) fun z hz => k z fun i => by
      rw [← hJ]; exact (Metric.mem_ball.1 (hz i).1).trans_le hr'
  have l1 := look false false r1 (by rw [hr]; exact (min_le_left _ _).trans (min_le_left _ _)) k1
  have l2 := look false true r2 (by rw [hr]; exact (min_le_left _ _).trans (min_le_right _ _)) k2
  have l3 := look true false r3 (by rw [hr]; exact (min_le_right _ _).trans (min_le_left _ _)) k3
  have l4 := look true true r4 (by rw [hr]; exact (min_le_right _ _).trans (min_le_right _ _)) k4
  -- and put them together
  let y : Fin (n + 1) → H := fun i => if i = a then gP - gQ else if i = c then gP - gQ else gP
  have hy : prodVec y = prodVec (fun i => g (J false false i)) - prodVec (fun i => g (J false true i)) - prodVec (fun i => g (J true false i)) + prodVec (fun i => g (J true true i)) := by
    have u1 : ∀ (w : Fin (n + 1) → H) (v v' : H), prodVec (Function.update w a (v - v')) = prodVec (Function.update w a v) - prodVec (Function.update w a v') := fun w v v' => map_sub (slot w a) v v'
    have u2 : ∀ (w : Fin (n + 1) → H) (v v' : H), prodVec (Function.update w c (v - v')) = prodVec (Function.update w c v) - prodVec (Function.update w c v') := fun w v v' => map_sub (slot w c) v v'
    have v1 : ∀ s t, (fun i => g (J s t i)) = Function.update (Function.update (fun _ => gP) c (g t)) a (g s) := fun s t => funext fun i => by
      by_cases h1 : i = a
      · subst h1; simp [J]
      · by_cases h2 : i = c
        · subst h2; simp [J, h1]
        · simp [J, h1, h2, g]
    have v2 : y = Function.update (Function.update (fun _ => gP) c (gP - gQ)) a (gP - gQ) := funext fun i => by
      by_cases h1 : i = a
      · subst h1; simp [y]
      · by_cases h2 : i = c
        · subst h2; simp [y, h1]
        · simp [y, h1, h2]
    have v3 : ∀ v w : H, Function.update (Function.update (fun _ : Fin (n + 1) => gP) c v) a w = Function.update (Function.update (fun _ => gP) a w) c v := fun v w => Function.update_comm hac.symm _ _ _
    simp only [v1, v2, u1]
    rw [v3 (gP - gQ) gP, v3 (gP - gQ) gQ, u2, u2, ← v3, ← v3, ← v3, ← v3]
    simp only [g, if_true, Bool.false_eq_true, if_false]
    abel
  have z := key y (by simp only [y, if_true]; rw [inner_sub_left, iP, iQ, sub_self]) (by simp only [y, if_true, if_neg hac.symm]; rw [inner_sub_left, iP, iQ, sub_self])
  rw [hy, inner_add_left, inner_sub_left, inner_sub_left] at z
  have q : ((D P P - D P Q - D Q P + D Q Q : ℝ) : ℂ) = -((⟪prodVec fun i => g (J false false i), hf.coup (n + 1)⟫_ℂ - D P P) - (⟪prodVec fun i => g (J false true i), hf.coup (n + 1)⟫_ℂ - D P Q) -
      (⟪prodVec fun i => g (J true false i), hf.coup (n + 1)⟫_ℂ - D Q P) + (⟪prodVec fun i => g (J true true i), hf.coup (n + 1)⟫_ℂ - D Q Q)) := by
    push_cast
    linear_combination z
  have q2 := congrArg norm q
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_neg four'] at q2
  have q3 := norm_add_le ((⟪prodVec fun i => g (J false false i), hf.coup (n + 1)⟫_ℂ - D P P) - (⟪prodVec fun i => g (J false true i), hf.coup (n + 1)⟫_ℂ - D P Q) -
      (⟪prodVec fun i => g (J true false i), hf.coup (n + 1)⟫_ℂ - D Q P)) (⟪prodVec fun i => g (J true true i), hf.coup (n + 1)⟫_ℂ - D Q Q)
  have q4 := norm_sub_le ((⟪prodVec fun i => g (J false false i), hf.coup (n + 1)⟫_ℂ - D P P) - (⟪prodVec fun i => g (J false true i), hf.coup (n + 1)⟫_ℂ - D P Q))
      (⟪prodVec fun i => g (J true false i), hf.coup (n + 1)⟫_ℂ - D Q P)
  have q5 := norm_sub_le (⟪prodVec fun i => g (J false false i), hf.coup (n + 1)⟫_ℂ - D P P) (⟪prodVec fun i => g (J false true i), hf.coup (n + 1)⟫_ℂ - D P Q)
  have l1' : ‖⟪prodVec fun i => g (J false false i), hf.coup (n + 1)⟫_ℂ - D P P‖ ≤ δ := l1
  have l2' : ‖⟪prodVec fun i => g (J false true i), hf.coup (n + 1)⟫_ℂ - D P Q‖ ≤ δ := l2
  have l3' : ‖⟪prodVec fun i => g (J true false i), hf.coup (n + 1)⟫_ℂ - D Q P‖ ≤ δ := l3
  have l4' : ‖⟪prodVec fun i => g (J true true i), hf.coup (n + 1)⟫_ℂ - D Q Q‖ ≤ δ := l4
  linarith

theorem apart_iff_zero (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) {β : ℝ} (hβ : 0 < β) {U : ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hU : Clock (eigB T (n + 1) hε) (levN T n ε) U)
    (hZ : Summable (wt (levN T n ε) β)) : Apart (therm (eigB T (n + 1) hε) (levN T n ε) β hZ) ↔ ε = 0 := by
  constructor
  · intro h
    by_contra h0
    obtain ⟨b, F, V, hV, h1⟩ := (apart_iff hU hβ hZ).1 h
    exact not_apart_clock T n hn (lt_of_le_of_ne hε (Ne.symm h0)) hU hV h1
  · intro h0
    subst h0
    have : Nonempty κ := T.infinite_index.nonempty
    exact apart_of_clock (b := fun _ => T.b) (F := fun _ k => T.ev k - lamN T (n + 1) 0 0 / (n + 1)) hU hβ hZ (free_clock T n hU)

/-- **In the warmth, the tables of gravity are independent exactly when the coupling is zero.** -/
theorem gravity_apart_iff (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) {β : ℝ} (hβ : 0 < β) :
    Apart (N := n + 1) ((gravity T n hε).warm β (gravity_warm T n hε hβ)).mean ↔ ε = 0 := by
  obtain ⟨U, hU⟩ := exists_clock (eigB T (n + 1) hε) (levN T n ε)
  exact apart_iff_zero T n hn hε hβ hU (gravity_warm T n hε hβ)

theorem sees_one {β : ℝ} (hβ : 0 < β) (hZ : Summable (wt (levN T n 0) β)) (h0 : Summable (wt T.ev β)) (i : Fin (n + 1)) :
    see i (therm (eigB T (n + 1) le_rfl) (levN T n 0) β hZ) = therm T.b T.ev β h0 := by
  have : Nonempty κ := T.infinite_index.nonempty
  obtain ⟨U, hU⟩ := exists_clock (eigB T (n + 1) le_rfl) (levN T n 0)
  have hU' := free_clock T n hU
  generalize lamN T (n + 1) 0 0 / (n + 1) = m at hU'
  obtain ⟨hi, k⟩ := sees_of_clock (b := fun _ => T.b) (F := fun _ k => T.ev k - m) hU hβ hZ hU' i
  rw [k]
  exact therm_shift hβ m h0 hi

/-- **At zero coupling the ring seen from one table is that table alone**, in its own warm state. -/
theorem gravity_sees {β : ℝ} (hβ : 0 < β) (i : Fin (n + 1)) (a : H →L[ℂ] H) :
    see (N := n + 1) i ((gravity T n le_rfl).warm β (gravity_warm T n le_rfl hβ)).mean a = therm T.b T.ev β (RH.GravityLaw.CircleBox.summable_ev T hβ) a :=
  congrArg (fun φ : (H →L[ℂ] H) →ₗ[ℂ] ℂ => φ a) (sees_one T n hβ (gravity_warm T n le_rfl hβ) (RH.GravityLaw.CircleBox.summable_ev T hβ) i)

end gravity

end RH.TwoWorlds
