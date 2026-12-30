import Vendor.Whole.Dec28.SerreLaw.JointLaw

/-!
# Thesis chapter 9: two primes on the same supersingular classes, decoupled, and the joint floor

Tom, 2026-12-30: "so prove it all in lean".

`thesis_final` ch. 9 §9.3.7 calls the four forces "woven" by `Tr(T₂T₇) = Tr(T₃T₅) = 22` and `Tr(T₂T₅) = Tr(T₃T₇) = 16` at
level 167, and puts letters of several degrees on one critical surface `Σ z_q(q + 1) = 1`, whose cusp modes "see
`1 − Σ z_q a_f(q)`". At level 167 the traces are kernel facts; along the tower:

* `pair_decouple`: for primes `q ≠ r`, `Tr(T_q T_r)/h → 0` on the supersingular classes as the level grows (`RH.SerreLaw.pairTrace`
  at `a = b = 1`). The normalised pair traces of any two different primes vanish in the limit; the chapter's equalities
  `22 = 22`, `16 = 16` are facts about one level, not a law tying the pairs.
* `eig_mem`: any eigenvector of the symmetrized step whose eigenvalue is not the vacuum's is orthogonal to the vacuum and gives a
  network value (the general form of `RH.PastExtremal.netEig_mem`).
* `joint_ge`: on two Ramanujan networks over the same classes, any pair of cusp values has
  `1 − z_q λ − z_r μ ≥ z_q(√q − 1)² + z_r(√r − 1)²` on the surface.
* `joint_floor_sharp`: **the joint floor is approached along the tower**: for every `ε > 0` some level carries a joint
  eigenvector of `T_q` and `T_r`, orthogonal to the vacuum, with `1 − z_q λ − z_r μ` within `ε` of the floor. The joint law
  (`RH.SerreLaw.jointLaw`, the prime angles independent in the limit) puts weight near the corner where both steps are at their
  Ramanujan edges; a product of two tents around the edges has positive mass `planch q g · planch r h`.

**What it teaches.** The critical surface of §9.3.7 has an exact floor: the convex combination of the single-prime floors, never
crossed at any level (`SurfaceGap`) and reached in the limit, because the primes decouple: the eigenvalues at `q` and at `r`
become independent, so somewhere both sit at their edges together. Nothing ties the forces at the level of the tower except
that they live on the same classes.

**Triviality check.** `pair_decouple` is `pairTrace` at one index; `joint_floor_sharp` uses the joint equidistribution of the
actual two-prime spectra and the positivity of the Plancherel density near the edge (`planch_tent_pos`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisCh9

open Real Filter Topology Matrix RH.PastExtremal RH.PastExtremal.SupersingularSerre RH.SerreLaw YangMills

/-- **Different primes decouple**: `Tr(T_q T_r)/h → 0` on the supersingular classes at the levels for `q r`. -/
theorem pair_decouple (q r : Nat.Primes) (hqr : (q : ℕ) ≠ r) :
    haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
    haveI : NeZero (r : ℕ) := ⟨r.2.ne_zero⟩
    Tendsto (fun j => (Fintype.card (vert ((q : ℕ) * r) j) : ℝ)⁻¹ *
        (ssStep ((q : ℕ) * r) q j * ssStep ((q : ℕ) * r) r j).trace) atTop (𝓝 0) := by
  have h := pairTrace q r hqr 1 1
  simpa [cycMat] using h

/-- **An eigenvector of the symmetrized step off the vacuum's value** is orthogonal to the vacuum `(√mᵢ)` and gives a network
value. -/
theorem eig_mem {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) {v : ι → ℝ} {l : ℝ} (hv0 : v ≠ 0)
    (hmv : symStep F *ᵥ v = l • v) (hl : l ≠ (F.q : ℝ) + 1) :
    ∑ i, √(F.mass i) * v i = 0 ∧ l ∈ (brandtStep F).vals := by
  have hrow : ∀ i, ∑ j, symStep F i j * v j = l * v i := fun i => by
    have := congrFun hmv i
    simpa [Matrix.mulVec, dotProduct] using this
  have horth : ∑ i, √(F.mass i) * v i = 0 := by
    have h1 : ∑ i, √(F.mass i) * (∑ j, symStep F i j * v j) = l * ∑ i, √(F.mass i) * v i := by
      simp_rw [hrow]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∑ i, √(F.mass i) * (∑ j, symStep F i j * v j) = ((F.q : ℝ) + 1) * ∑ i, √(F.mass i) * v i := by
      calc ∑ i, √(F.mass i) * (∑ j, symStep F i j * v j)
          = ∑ j, v j * ∑ i, symStep F j i * √(F.mass i) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [symStep_symm]; ring
        _ = ∑ j, v j * (((F.q : ℝ) + 1) * √(F.mass j)) := by simp_rw [symStep_vacuum]
        _ = ((F.q : ℝ) + 1) * ∑ i, √(F.mass i) * v i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h3 : (l - ((F.q : ℝ) + 1)) * ∑ i, √(F.mass i) * v i = 0 := by rw [sub_mul]; linarith
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hl)
  refine ⟨horth, fun i => v i / √(F.mass i), ?_, ?_, ?_⟩
  · intro h
    apply hv0
    funext i
    have := congrFun h i
    simp only [Pi.zero_apply, div_eq_zero_iff] at this
    rcases this with h' | h'
    · exact h'
    · exact absurd h' (sqrt_mass_pos F i).ne'
  · rw [← horth]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs := sqrt_mass_pos F i
    have := Real.sq_sqrt (F.mass_pos i).le
    field_simp
    rw [this]
    ring
  · intro i
    have hi := sqrt_mass_pos F i
    have hsum : ∑ j, (F.count i j : ℝ) * (v j / √(F.mass j)) = (∑ j, symStep F i j * v j) / √(F.mass i) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold symStep
      field_simp [(sqrt_mass_pos F j).ne']
    rw [hsum, hrow]
    field_simp

/-- A network value of a Ramanujan family is at most `2√q`. -/
theorem val_le {ι : Type*} [Fintype ι] (F : HalfStepFamily ι) (hR : F.Ramanujan) {l : ℝ} (hl : l ∈ (brandtStep F).vals) :
    l ≤ 2 * √(F.q : ℝ) := by
  have h := brandt_root F hR l hl
  rw [brandtStep_hole] at h
  exact (le_abs_self l).trans ((RH.WaveDoors.band_iff_abs (by positivity)).1 h)

/-- **The joint floor holds**: on the surface, any pair of cusp values of two Ramanujan families has
`1 − z_q λ − z_r μ ≥ z_q(√q − 1)² + z_r(√r − 1)²`. -/
theorem joint_ge {ι : Type*} [Fintype ι] (Fq Fr : HalfStepFamily ι) (hRq : Fq.Ramanujan) (hRr : Fr.Ramanujan)
    {zq zr : ℝ} (hzq : 0 ≤ zq) (hzr : 0 ≤ zr) (hsurf : zq * ((Fq.q : ℝ) + 1) + zr * ((Fr.q : ℝ) + 1) = 1)
    {lq lr : ℝ} (hq : lq ∈ (brandtStep Fq).vals) (hr : lr ∈ (brandtStep Fr).vals) :
    zq * (√(Fq.q : ℝ) - 1) ^ 2 + zr * (√(Fr.q : ℝ) - 1) ^ 2 ≤ 1 - zq * lq - zr * lr := by
  have h1 := mul_le_mul_of_nonneg_left (val_le Fq hRq hq) hzq
  have h2 := mul_le_mul_of_nonneg_left (val_le Fr hRr hr) hzr
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ (Fq.q : ℝ) by positivity)
  have sr := Real.sq_sqrt (show (0 : ℝ) ≤ (Fr.q : ℝ) by positivity)
  nlinarith

/-- `jointPlanch` of a product is the product of the two laws' integrals. -/
theorem jointPlanch_prod (q r : ℝ) (g h : ℝ → ℝ) :
    jointPlanch q r (fun p => g p.1 * h p.2) = planch r h * planch q g := by
  unfold jointPlanch innerPl planch
  have e1 : ∀ θ, ∫ φ in (0 : ℝ)..π, g (cos θ) * h (cos φ) * RH.HeckeAngleLaw.plancherel r φ =
      g (cos θ) * ∫ φ in (0 : ℝ)..π, h (cos φ) * RH.HeckeAngleLaw.plancherel r φ := fun θ => by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun φ _ => by ring
  simp_rw [e1]
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun θ _ => by ring

/-- **The joint floor is approached along the tower.** On the supersingular classes at the levels for `q r`, with the two
Ramanujan networks of the FLT body: for nonnegative couplings on the surface and every `ε > 0`, some level carries a joint
eigenvector of the two symmetrized steps, orthogonal to the vacuum, whose two values are network values with
`1 − z_q λ − z_r μ < z_q(√q − 1)² + z_r(√r − 1)² + ε`. -/
theorem joint_floor_sharp (q r : Nat.Primes) (hqr : (q : ℕ) ≠ r) :
    haveI : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
    haveI : NeZero (r : ℕ) := ⟨r.2.ne_zero⟩
    ∃ Fq Fr : ∀ j, HalfStepFamily (vert ((q : ℕ) * r) j),
      (∀ j, (Fq j).q = q ∧ (Fr j).q = r ∧ (Fq j).Ramanujan ∧ (Fr j).Ramanujan ∧
        cntMat (Fq j) = ssStep ((q : ℕ) * r) q j ∧ cntMat (Fr j) = ssStep ((q : ℕ) * r) r j) ∧
      ∀ zq zr : ℝ, 0 ≤ zq → 0 ≤ zr → zq * (((q : ℕ) : ℝ) + 1) + zr * (((r : ℕ) : ℝ) + 1) = 1 →
        ∀ ε : ℝ, 0 < ε → ∃ j, ∃ (v : vert ((q : ℕ) * r) j → ℝ) (lq lr : ℝ),
          v ≠ 0 ∧ symStep (Fq j) *ᵥ v = lq • v ∧ symStep (Fr j) *ᵥ v = lr • v ∧
          ∑ i, √((Fq j).mass i) * v i = 0 ∧ lq ∈ (brandtStep (Fq j)).vals ∧ lr ∈ (brandtStep (Fr j)).vals ∧
          1 - zq * lq - zr * lr < zq * (√((q : ℕ) : ℝ) - 1) ^ 2 + zr * (√((r : ℕ) : ℝ) - 1) ^ 2 + ε := by
  have : NeZero (q : ℕ) := ⟨q.2.ne_zero⟩
  have : NeZero (r : ℕ) := ⟨r.2.ne_zero⟩
  obtain ⟨Fq, Fr, u, x, y, hF, heig, hlim⟩ := jointLaw q r hqr
  refine ⟨Fq, Fr, hF, fun zq zr hzq hzr hsurf ε hε => ?_⟩
  set Q : ℝ := ((q : ℕ) : ℝ) with hQ
  set R : ℝ := ((r : ℕ) : ℝ) with hR
  have hQ1 : 1 < Q := by have := q.2.two_le; rw [hQ]; exact_mod_cast (show 1 < (q : ℕ) by omega)
  have hR1 : 1 < R := by have := r.2.two_le; rw [hR]; exact_mod_cast (show 1 < (r : ℕ) by omega)
  have sQ : 0 < √Q := Real.sqrt_pos.2 (by linarith)
  have sR : 0 < √R := Real.sqrt_pos.2 (by linarith)
  have qq : √Q ^ 2 = Q := Real.sq_sqrt (by linarith)
  have rr : √R ^ 2 = R := Real.sq_sqrt (by linarith)
  -- the margins between the edge and the vacuum, in the variable `x = λ/2√q`
  set dQ : ℝ := (Q + 1) / (2 * √Q) - 1 with hdQ
  set dR : ℝ := (R + 1) / (2 * √R) - 1 with hdR
  have hdQ0 : 0 < dQ := by
    rw [hdQ, sub_pos, one_lt_div (by positivity)]
    have : (√Q - 1) ^ 2 > 0 := by
      have : √Q ≠ 1 := fun h => by rw [h, one_pow] at qq; linarith
      positivity
    nlinarith
  have hdR0 : 0 < dR := by
    rw [hdR, sub_pos, one_lt_div (by positivity)]
    have : (√R - 1) ^ 2 > 0 := by
      have : √R ≠ 1 := fun h => by rw [h, one_pow] at rr; linarith
      positivity
    nlinarith
  set K : ℝ := 2 * (zq * √Q + zr * √R) + 1 with hK
  have hK0 : 0 < K := by
    have h : 0 ≤ zq * √Q + zr * √R := by positivity
    linarith
  set η : ℝ := min (min (dQ / 2) (dR / 2)) (ε / K) with hη
  have hη0 : 0 < η := lt_min (lt_min (by linarith) (by linarith)) (div_pos hε hK0)
  have hηQ : η ≤ dQ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hηR : η ≤ dR / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hηε : η ≤ ε / K := min_le_right _ _
  -- a product of tents at the two edges
  set g : ℝ → ℝ := fun t => max 0 (η - |t - 1|) with hg
  have hgc : Continuous g := continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).abs))
  set f : ℝ × ℝ → ℝ := fun p => g p.1 * g p.2 with hf
  have hfc : Continuous f := (hgc.comp continuous_fst).mul (hgc.comp continuous_snd)
  have hpos : 0 < jointPlanch Q R f := by
    rw [hf, jointPlanch_prod]
    have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    exact mul_pos (planch_tent_pos hR1 h1 hη0) (planch_tent_pos hQ1 h1 hη0)
  obtain ⟨j, hj⟩ := ((hlim f hfc).eventually (lt_mem_nhds hpos)).exists
  have hsum : 0 < ∑ a, f (x j a, y j a) := by
    by_contra hle
    push Not at hle
    have : (Fintype.card (vert ((q : ℕ) * r) j) : ℝ)⁻¹ * ∑ a, f (x j a, y j a) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  obtain ⟨a, -, ha⟩ := Finset.exists_lt_of_sum_lt (show ∑ a, (0 : ℝ) < ∑ a, f (x j a, y j a) by simpa using hsum)
  have hg0 : ∀ t, 0 ≤ g t := fun t => le_max_left _ _
  have hgx : 0 < g (x j a) := by
    rcases (hg0 (x j a)).lt_or_eq with h | h
    · exact h
    · exfalso; simp only [hf, ← h, zero_mul] at ha; exact lt_irrefl _ ha
  have hgy : 0 < g (y j a) := by
    rcases (hg0 (y j a)).lt_or_eq with h | h
    · exact h
    · exfalso; simp only [hf, ← h, mul_zero] at ha; exact lt_irrefl _ ha
  have hx : |x j a - 1| < η := by
    have := (lt_max_iff.1 hgx).resolve_left (lt_irrefl 0); linarith
  have hy : |y j a - 1| < η := by
    have := (lt_max_iff.1 hgy).resolve_left (lt_irrefl 0); linarith
  -- the joint eigenvector
  set v : vert ((q : ℕ) * r) j → ℝ := ⇑(u j a) with hv
  have hv0 : v ≠ 0 := by
    intro h
    have h1 : ‖u j a‖ = 1 := (u j).orthonormal.1 a
    have h2 : u j a = 0 := by ext i; have := congrFun h i; simpa [hv] using this
    rw [h2, norm_zero] at h1; exact zero_ne_one h1
  obtain ⟨heq, her⟩ := heig j a
  have hFq := (hF j).1
  have hFr := (hF j).2.1
  have hxlt : x j a < (Q + 1) / (2 * √Q) := by
    have := (abs_lt.1 hx).2; rw [hdQ] at hηQ; linarith
  have hylt : y j a < (R + 1) / (2 * √R) := by
    have := (abs_lt.1 hy).2; rw [hdR] at hηR; linarith
  have hneq : 2 * √Q * x j a ≠ ((Fq j).q : ℝ) + 1 := by
    rw [hFq]
    have : 2 * √Q * x j a < Q + 1 := by
      rw [lt_div_iff₀ (by positivity)] at hxlt; linarith
    exact this.ne
  have hner : 2 * √R * y j a ≠ ((Fr j).q : ℝ) + 1 := by
    rw [hFr]
    have : 2 * √R * y j a < R + 1 := by
      rw [lt_div_iff₀ (by positivity)] at hylt; linarith
    exact this.ne
  obtain ⟨horth, hmq⟩ := eig_mem (Fq j) hv0 heq hneq
  obtain ⟨-, hmr⟩ := eig_mem (Fr j) hv0 her hner
  refine ⟨j, v, 2 * √Q * x j a, 2 * √R * y j a, hv0, heq, her, horth, hmq, hmr, ?_⟩
  have e : 1 - zq * (2 * √Q * x j a) - zr * (2 * √R * y j a) =
      zq * (√Q - 1) ^ 2 + zr * (√R - 1) ^ 2 + 2 * zq * √Q * (1 - x j a) + 2 * zr * √R * (1 - y j a) := by
    linear_combination (-1 : ℝ) * hsurf - zq * qq - zr * rr
  rw [e]
  have h1 : 2 * zq * √Q * (1 - x j a) ≤ 2 * zq * √Q * η :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_lt.1 hx).1]) (by positivity)
  have h2 : 2 * zr * √R * (1 - y j a) ≤ 2 * zr * √R * η :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_lt.1 hy).1]) (by positivity)
  have h3 : K * η ≤ ε := by rw [le_div_iff₀ hK0] at hηε; linarith
  have h4 : 2 * zq * √Q * η + 2 * zr * √R * η = K * η - η := by rw [hK]; ring
  linarith

end RH.ThesisCh9
