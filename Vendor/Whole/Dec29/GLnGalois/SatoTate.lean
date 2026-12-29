import Vendor.Whole.Dec29.GLnGalois.Bound
import Vendor.Whole.Dec29.GLnWaves.Eigenform
import Vendor.Whole.Dec24.PrimeLayer.SatoTate

/-!
# The Sato–Tate law of the billiard's waves from constantterm/gln

Tom, 2026-12-29: "okay lets mine it then".

For an odd Hecke wave `ψ` with `λ_p = 2√p cos θ_p`, the tree has the moments `0`, `1`, `2` of the angles `θ_p` and leaves
`SatoTateMoments`, `k ≥ 3`, open (`Dec24/PrimeLayer/SatoTate.lean`). Here every moment, and so the law, follows from constantterm/gln's
`EigenformRepresentation` and `RepresentationRamanujan` (`Statement.lean`), hypotheses here:

* `ramanujanPetersson_of_representation`: every angle is real.
* `symmetric_prod` (proved): the `m`-th symmetric power of `{e^{iθ}, e^{−iθ}}` in their notation is `{e^{i(m−2j)θ} : 0 ≤ j ≤ m}`.
* `bounded_of_completed` (proved): if an Euler product with unit roots `Z_j(p)` is, on `Re u > 2`, an entire function over Gamma factors that
  does not vanish at `u = 1`, then `Σ_p Re(Σ_j Z_j(p)) p^{−u}` stays bounded as `u → 1⁺`. It is `exp` of its first layer and its deep
  layers (the tree's `waveDeep`), continued to `Re u > 1` by the identity theorem.
* `satoTate_of_gln`: at level one every symmetric power of the wave has such a `Λ`, with every zero on `Re u = ½`, so none at `1`; the mean
  of `χ_m(θ_p)` is `0` for every `m ≥ 1`; and the angles follow `(2/π) sin²θ dθ`, Haar measure on the classes of `SU(2)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GLnGalois

open RH.BilliardBound RH.PrimeLayer Complex Filter Topology
open RamanujanSelberg GeneralLinearForms.MainStatements₂
open RH.BoostRotation (su2Char)
open RH.GLnWaves (Kind isEigenform unit)
open RH.GravityLaw.WaveRamanujan (RamanujanPetersson)
open scoped Real

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **Ramanujan's bound for every wave**, on constantterm/gln's theorems on representations. -/
theorem ramanujanPetersson_of_representation (hR : EigenformRepresentation) (hT : RepresentationRamanujan) : RamanujanPetersson := by
  intro ψ s lam h p hp
  have h2 := eigenvalue_le_two hR hT (isEigenform h) hp fun hd => hp.one_lt.ne' (Nat.dvd_one.1 hd)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [unit, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.2 hp0)] at h2
  calc (lam p).re ^ 2 = |(lam p).re| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * √(p : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans h2) 2
    _ = 4 * p := by rw [mul_pow, Real.sq_sqrt hp0.le]; norm_num

/-! ## 1. Symmetric powers of a pair -/

open Classical in
theorem prod_sym_two {σ : Type} [Fintype σ] [DecidableEq σ] {x y : σ} (hxy : x ≠ y) (h : ∀ z, z = x ∨ z = y) (f : σ → ℂ)
    (G : ℂ → ℂ) (m : ℕ) :
    (((Finset.univ : Finset (Sym σ m)).val.map fun s => (s.1.map f).prod).map G).prod =
      ∏ j ∈ Finset.range (m + 1), G (f x ^ (m - j) * f y ^ j) := by
  have hs : ∀ s : Multiset σ, s = Multiset.replicate (s.count x) x + Multiset.replicate (s.count y) y := fun s => by
    ext z
    rcases h z with rfl | rfl
    · simp [Multiset.count_replicate, hxy.symm]
    · simp [Multiset.count_replicate, hxy]
  have hc : ∀ s : Sym σ m, s.1.count x + s.1.count y = m := fun s => by
    have := congrArg Multiset.card (hs s.1)
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate, s.2] at this
    exact this.symm
  rw [Multiset.map_map]
  show ∏ s : Sym σ m, G ((s.1.map f).prod) = _
  have hinv : ∀ j : ℕ, (Multiset.replicate (m - j) x + Multiset.replicate (m - (m - j)) y).card = m := fun j => by
    rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate]; omega
  refine Finset.prod_nbij' (fun s => s.1.count y) (fun j => Sym.mk _ (hinv j)) ?_ ?_ ?_ ?_ ?_
  · intro s _
    have := hc s
    exact Finset.mem_range.2 (by omega)
  · intro j _
    exact Finset.mem_univ _
  · intro s _
    have h1 := hc s
    apply Subtype.ext
    show Multiset.replicate (m - s.1.count y) x + Multiset.replicate (m - (m - s.1.count y)) y = s.1
    rw [show m - s.1.count y = s.1.count x by omega, show m - s.1.count x = s.1.count y by omega]
    exact (hs s.1).symm
  · intro j hj
    have hj' : j ≤ m := by have := Finset.mem_range.1 hj; omega
    show (Multiset.replicate (m - j) x + Multiset.replicate (m - (m - j)) y).count y = j
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate, if_neg hxy, if_pos rfl]
    omega
  · intro s _
    have h1 := hc s
    congr 1
    conv_lhs => rw [hs s.1]
    rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate, Multiset.map_replicate, Multiset.prod_replicate,
      Multiset.prod_replicate, show m - s.1.count y = s.1.count x by omega]

/-- **The `m`-th symmetric power of `{α, β}` in their notation** is `{α^{m−j} β^j : 0 ≤ j ≤ m}`, read on products. -/
theorem symmetric_prod (α β : ℂ) (m : ℕ) (G : ℂ → ℂ) :
    ((symmetric m {α, β}).map G).prod = ∏ j ∈ Finset.range (m + 1), G (α ^ (m - j) * β ^ j) := by
  classical
  have hU := Multiset.map_univ_coe ({α, β} : Multiset ℂ)
  rw [Multiset.insert_eq_cons] at hU
  obtain ⟨x, hx, hxα, hr⟩ := (Multiset.map_eq_cons _ _ _ _).2 hU
  obtain ⟨y, hy, hyβ⟩ := Multiset.map_eq_singleton.1 hr
  have hcons := Multiset.cons_erase hx
  rw [hy] at hcons
  have hnd : (x ::ₘ {y}).Nodup := hcons ▸ Finset.univ.nodup
  have hxy : x ≠ y := fun he => (Multiset.nodup_cons.1 hnd).1 (by simp [he])
  have hall : ∀ z : ({α, β} : Multiset ℂ), z = x ∨ z = y := fun z => by
    have hz : z ∈ (x ::ₘ {y} : Multiset _) := hcons ▸ Finset.mem_univ_val z
    simpa using hz
  have := prod_sym_two hxy hall (fun z => (z : ℂ)) G m
  rw [hxα, hyβ] at this
  exact this

/-- The Hecke polynomial with roots `α, β`. -/
theorem two_eq (α β : ℂ) : RH.GLnWaves.two (α + β) (α * β) = {α, β} := by
  have hf : (Polynomial.X ^ 2 - Polynomial.C (α + β) * Polynomial.X + Polynomial.C (α * β) : Polynomial ℂ) =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) := by
    simp only [Polynomial.C_mul, Polynomial.C_add]
    ring
  rw [RH.GLnWaves.two, hf, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-! ## 2. Euler products with unit roots at the edge -/

section edge

variable {z : Nat.Primes → ℂ} (hz : ∀ p, ‖z p‖ = 1)
include hz

theorem first_summable {u : ℂ} (hu : 1 < u.re) : Summable fun p : Nat.Primes => z p * ((p : ℕ) : ℂ) ^ (-u) := by
  refine Summable.of_norm_bounded ((first_layer_iff u.re).2 hu) fun p => ?_
  rw [norm_mul, norm_cpow_prime, hz p, one_mul]

theorem first_differentiable :
    DifferentiableOn ℂ (fun u : ℂ => ∑' p : Nat.Primes, z p * ((p : ℕ) : ℂ) ^ (-u)) {u : ℂ | 1 < u.re} := by
  intro u₀ hu₀
  have hu₀' : 1 < u₀.re := hu₀
  have h1 : 1 < (1 + u₀.re) / 2 := by linarith
  have hU : IsOpen {u : ℂ | (1 + u₀.re) / 2 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : u₀ ∈ {u : ℂ | (1 + u₀.re) / 2 < u.re} := by show (1 + u₀.re) / 2 < u₀.re; linarith
  have hd := Complex.differentiableOn_tsum_of_summable_norm (F := fun (p : Nat.Primes) (u : ℂ) => z p * ((p : ℕ) : ℂ) ^ (-u))
    ((first_layer_iff _).2 h1)
    (fun p u _ => ((differentiableAt_const _).mul ((differentiableAt_id.neg).const_cpow
      (Or.inl (by exact_mod_cast p.2.ne_zero)))).differentiableWithinAt) hU
    (fun p u hu => by
      rw [norm_mul, norm_cpow_prime, hz p, one_mul]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.2.one_lt.le) (neg_le_neg (le_of_lt hu)))
  exact (hd.differentiableAt (hU.mem_nhds hmem)).differentiableWithinAt

/-- The Euler product with one unit root at each prime is its first layer times its deep layers. -/
theorem hasProd_single {u : ℂ} (hu : 1 < u.re) :
    HasProd (fun p : Nat.Primes => (1 - z p * ((p : ℕ) : ℂ) ^ (-u))⁻¹)
      (exp ((∑' p : Nat.Primes, z p * ((p : ℕ) : ℂ) ^ (-u)) + waveDeep z z u / 2)) := by
  have h1 := first_summable hz hu
  have h2 := wave_deep_summable hz hz (s := u) (by linarith)
  have hsum := (h1.hasSum.add (h2.hasSum.div_const 2)).cexp
  refine hsum.congr_fun fun p => ?_
  have hx : ‖((p : ℕ) : ℂ) ^ (-u)‖ < 1 := by
    rw [norm_cpow_prime]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
  have ha : ‖z p * ((p : ℕ) : ℂ) ^ (-u)‖ < 1 := by rw [norm_mul, hz p, one_mul]; exact hx
  simp only [Function.comp_apply]
  rw [show z p * ((p : ℕ) : ℂ) ^ (-u) + (rootLag (z p) (z p) (((p : ℕ) : ℂ) ^ (-u)) - (z p + z p) * ((p : ℕ) : ℂ) ^ (-u)) / 2 =
    -log (1 - z p * ((p : ℕ) : ℂ) ^ (-u)) by rw [rootLag]; ring, exp_neg, exp_log (one_sub_ne ha)]

end edge

/-- **An Euler product with unit roots whose completion does not vanish at the edge has a bounded first layer there.** -/
theorem bounded_of_completed {d : ℕ} {Z : ℕ → Nat.Primes → ℂ} (hZ : ∀ j p, ‖Z j p‖ = 1) {Λ γ : ℂ → ℂ}
    (hΛ : Differentiable ℂ Λ) (hγ : Differentiable ℂ γ) (hΛ1 : Λ 1 ≠ 0) (hγ1 : γ 1 ≠ 0)
    (hprod : ∀ u : ℂ, 2 < u.re →
      HasProd (fun p : Nat.Primes => ∏ j ∈ Finset.range d, (1 - Z j p * ((p : ℕ) : ℂ) ^ (-u))⁻¹) (Λ u * γ u)) :
    ∃ C : ℝ, ∀ᶠ u : ℝ in 𝓝[>] (1 : ℝ),
      |∑' p : Nat.Primes, (∑ j ∈ Finset.range d, (Z j p).re) * ((p : ℕ) : ℝ) ^ (-u)| ≤ C := by
  set A : ℂ → ℂ := fun u => ∑ j ∈ Finset.range d, ∑' p : Nat.Primes, Z j p * ((p : ℕ) : ℂ) ^ (-u) with hA
  set D : ℂ → ℂ := fun u => ∑ j ∈ Finset.range d, waveDeep (Z j) (Z j) u / 2 with hD
  have hU1 : IsOpen {u : ℂ | 1 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hU2 : IsOpen {u : ℂ | 1 / 2 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  have hDd : DifferentiableOn ℂ D {u : ℂ | 1 / 2 < u.re} :=
    DifferentiableOn.fun_sum fun j _ => (waveDeep_differentiable (hZ j) (hZ j)).div_const 2
  have hAd : DifferentiableOn ℂ A {u : ℂ | 1 < u.re} := DifferentiableOn.fun_sum fun j _ => first_differentiable (hZ j)
  have hexp : ∀ u : ℂ, 1 < u.re →
      HasProd (fun p : Nat.Primes => ∏ j ∈ Finset.range d, (1 - Z j p * ((p : ℕ) : ℂ) ^ (-u))⁻¹) (exp (A u + D u)) := fun u hu => by
    have := hasProd_prod (s := Finset.range d) fun j _ => hasProd_single (hZ j) hu
    rwa [← Complex.exp_sum, Finset.sum_add_distrib] at this
  -- the identity theorem on `Re u > 1`
  have hEq : Set.EqOn (fun u => Λ u * γ u) (fun u => exp (A u + D u)) {u : ℂ | 1 < u.re} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := 3)
      (fun x _ => (hΛ.mul hγ).analyticAt x)
      ((hAd.add (hDd.mono fun u hu => by have : 1 < u.re := hu; show 1 / 2 < u.re; linarith)).cexp.analyticOnNhd hU1)
      ((convex_halfSpace_re_gt 1).isPreconnected) (by show (1 : ℝ) < (3 : ℂ).re; norm_num) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with u hu
    exact (hprod u hu).unique (hexp u (by have : (2 : ℝ) < u.re := hu; linarith))
  -- the limit at the edge
  have hlim : Tendsto (fun u : ℝ => ‖Λ u * γ u‖) (𝓝[>] 1) (𝓝 ‖Λ 1 * γ 1‖) :=
    ((hΛ.mul hγ).continuous.continuousAt.tendsto.comp tendsto_ofReal_one).norm
  have hpos : 0 < ‖Λ 1 * γ 1‖ := norm_pos_iff.2 (mul_ne_zero hΛ1 hγ1)
  have hlog := (Real.continuousAt_log hpos.ne').tendsto.comp hlim
  have hDlim : Tendsto (fun u : ℝ => (D u).re) (𝓝[>] 1) (𝓝 (D 1).re) := by
    have hd1 : DifferentiableAt ℂ D 1 := hDd.differentiableAt (hU2.mem_nhds (by show (1 : ℝ) / 2 < (1 : ℂ).re; norm_num))
    exact (Complex.continuous_re.tendsto _).comp (hd1.continuousAt.tendsto.comp tendsto_ofReal_one)
  have hL := hlog.sub hDlim
  set l := Real.log ‖Λ 1 * γ 1‖ - (D 1).re with hl
  refine ⟨|l| + 1, ?_⟩
  filter_upwards [hL.eventually (Metric.ball_mem_nhds l one_pos), self_mem_nhdsWithin] with u hu hu1
  have hu1' : (1 : ℝ) < u := hu1
  have hre : (A u).re = ∑' p : Nat.Primes, (∑ j ∈ Finset.range d, (Z j p).re) * ((p : ℕ) : ℝ) ^ (-u) := by
    have hsm : ∀ j ∈ Finset.range d, Summable fun p : Nat.Primes => Z j p * ((p : ℕ) : ℂ) ^ (-(u : ℂ)) := fun j _ =>
      first_summable (hZ j) (by simpa using hu1')
    show (∑ j ∈ Finset.range d, ∑' p : Nat.Primes, Z j p * ((p : ℕ) : ℂ) ^ (-(u : ℂ))).re = _
    rw [← Summable.tsum_finsetSum hsm, Complex.re_tsum (summable_sum hsm)]
    refine tsum_congr fun p => ?_
    rw [Complex.re_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cpow_prime_real, Complex.re_mul_ofReal]
  have hval : (A u).re = Real.log ‖Λ u * γ u‖ - (D u).re := by
    have := hEq (show (1 : ℝ) < ((u : ℂ)).re by simpa using hu1')
    simp only at this
    rw [this, Complex.norm_exp, Real.log_exp, Complex.add_re]
    ring
  rw [← hre, hval]
  rw [Real.dist_eq] at hu
  have hd := abs_lt.1 hu
  simp only [Function.comp_apply] at hd
  exact abs_le.2 ⟨by linarith [neg_abs_le l, hd.1], by linarith [le_abs_self l, hd.2]⟩

/-! ## 3. The law -/

/-- **Every moment of a wave's angles has its Sato–Tate value**, on constantterm/gln's theorems. -/
theorem satoTateMoments_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h : HeckeWave ψ s lam) :
    SatoTateMoments lam := by
  intro m hm
  have hcone := ramanujanPetersson_of_representation hR hT ψ s lam h
  obtain ⟨M, χ, g, b, e, η, hS⟩ := hR _ _ _ _ _ (isEigenform h)
  obtain ⟨hM, -⟩ := hS.character
  obtain rfl : M = 1 := Nat.dvd_one.1 hM
  obtain ⟨Λ, hzero, hΛd, -, hΛprod⟩ := hS.symmetricPowers squarefree_one (Subsingleton.elim _ _) m hm
  -- the roots at `p` are `e^{± iθ_p}`
  set θ := satakeAngle lam with hθ
  have hroots : ∀ p : Nat.Primes, RH.GLnWaves.roots χ b p = {exp (θ p * I), exp (-(θ p * I))} := fun p => by
    have hbp : b p = exp (θ p * I) + exp (-(θ p * I)) := by
      rw [← hS.eigenvalues p p.2 fun hd => p.2.one_lt.ne' (Nat.dvd_one.1 hd), unit]
      have hlr : lam (p : ℕ) = ((lam (p : ℕ)).re : ℂ) := Complex.ext rfl (by simp [h.lam_real p.2])
      have hc := coneCoeff_eq_two_cos hcone p
      rw [coneCoeff] at hc
      rw [hlr, ← Complex.ofReal_div, hc, ← neg_mul, ← Complex.two_cos]
      push_cast
      rfl
    have hone : exp (θ p * I) * exp (-(θ p * I)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [RH.GLnWaves.roots, Subsingleton.elim (((p : ℕ) : ℕ) : ZMod 1) 1, map_one, hbp, ← hone, two_eq,
      Multiset.filter_eq_self.2 (by simp [Complex.exp_ne_zero])]
  let Z : ℕ → Nat.Primes → ℂ := fun j p => exp (θ p * I) ^ (m - j) * exp (-(θ p * I)) ^ j
  have hZ : ∀ j p, ‖Z j p‖ = 1 := fun j p => by
    simp only [Z, norm_mul, norm_pow]
    rw [Complex.norm_exp_ofReal_mul_I, show -((θ p : ℂ) * I) = ((-θ p : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    simp
  have hZre : ∀ p, ∑ j ∈ Finset.range (m + 1), (Z j p).re = su2Char m (θ p) := fun p => by
    rw [su2Char]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ m := by have := Finset.mem_range.1 hj; omega
    have hZe : Z j p = exp ((((m : ℝ) - 2 * j) * θ p : ℝ) * I) := by
      simp only [Z]
      rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, Nat.cast_sub hj']
      congr 1
      push_cast
      ring
    rw [hZe, Complex.exp_ofReal_mul_I_re]
  let γ : ℂ → ℂ := fun u => (((Kind.maass s.im).shifts e m).map fun x => (Gammaℝ (u + x))⁻¹).prod
  have hshift : ∀ x ∈ (Kind.maass s.im).shifts e m, 0 ≤ x.re := fun x hx => by
    simp only [Kind.shifts, Multiset.mem_map] at hx
    obtain ⟨j, -, rfl⟩ := hx
    simp
  have hγd : Differentiable ℂ γ := by
    have key : ∀ S : Multiset ℂ, Differentiable ℂ fun u : ℂ => (S.map fun x => (Gammaℝ (u + x))⁻¹).prod := fun S => by
      induction S using Multiset.induction_on with
      | empty => simp
      | cons x S ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        exact (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const x)).mul ih
    exact key _
  have hγ1 : γ 1 ≠ 0 := by
    refine Multiset.prod_ne_zero fun h0 => ?_
    obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 h0
    exact Gammaℝ_ne_zero_of_re_pos (by have := hshift x hx; simp; linarith) (inv_eq_zero.1 hx0)
  have hΛ1 : Λ 1 ≠ 0 := fun h0 => by have := hzero 1 h0; norm_num at this
  obtain ⟨C, hC⟩ := bounded_of_completed (d := m + 1) hZ hΛd hγd hΛ1 hγ1 fun u hu => by
    have h1 := hΛprod u hu
    have hfac : ∀ p : Nat.Primes, ((symmetric m (RH.GLnWaves.roots χ b p)).map fun z => 1 - z * ((p : ℕ) : ℂ) ^ (-u)).prod⁻¹ =
        ∏ j ∈ Finset.range (m + 1), (1 - Z j p * ((p : ℕ) : ℂ) ^ (-u))⁻¹ := fun p => by
      rw [hroots p, symmetric_prod _ _ m fun z => 1 - z * ((p : ℕ) : ℂ) ^ (-u), Finset.prod_inv_distrib]
    simp only [hfac] at h1
    have hval : Λ u / (((1 ^ m : ℕ) : ℂ) ^ (u / 2) * (((Kind.maass s.im).shifts e m).map fun x => Gammaℝ (u + x)).prod) = Λ u * γ u := by
      have hinv : (((Kind.maass s.im).shifts e m).map fun x => Gammaℝ (u + x)).prod⁻¹ = γ u := by
        rw [← Multiset.prod_map_inv, ]
      rw [one_pow, Nat.cast_one, Complex.one_cpow, one_mul, div_eq_mul_inv, hinv]
    rwa [hval] at h1
  simp only [hZre] at hC
  -- the mean
  have h0 : Tendsto (fun σ : ℝ => C / ∑' p : Nat.Primes, ((p : ℕ) : ℝ) ^ (-σ)) (𝓝[>] 1) (𝓝 0) :=
    tendsto_const_nhds.div_atTop primeSum_tendsto_atTop
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hC, self_mem_nhdsWithin] with σ hσC hσ
  have hpos := primeSum_pos (show (1 : ℝ) < σ from hσ)
  rw [Real.norm_eq_abs, angleMean, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right hσC hpos.le

/-- **The Sato–Tate law for every wave of the billiard**, on constantterm/gln's theorems: the angles `θ_p` of `λ_p = 2√p cos θ_p` follow
`(2/π) sin²θ dθ`, Haar measure on the conjugacy classes of `SU(2)`. -/
theorem satoTate_of_gln (hR : EigenformRepresentation) (hT : RepresentationRamanujan) (h : HeckeWave ψ s lam) : SatoTateLaw lam :=
  satoTate_of_moments (satoTateMoments_of_gln hR hT h)

end RH.GLnGalois
