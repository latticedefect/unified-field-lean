import Vendor.Whole.Dec25.TorusJoins.OrbitRoot

/-!
# The hole's factor of the Selberg product

Serves the join C4 of `dag/plans/2026-12-25_big_picture.md` (§5 C), Root II's rotating hole against Root I's trace formula
and Selberg product.

**Used by name.**
* `RH.GravityLaw.ClassicalLimit.selbergZeta`, `factor`, `term`, `len`, `Orb`, `summable_term`, `hasSum_log_factor`,
  `factor_ne_zero` (`Vendor/Whole/Dec24/GravityLaw/ClassicalLimit/SelbergProduct.lean`); `HypClass`, `IsPrimHyp`, `classLen`,
  `classTrace`, `trace_conj`, `orbitClasses` (Gauss's reduction: `Orb ≃ HypClass` with equal lengths,
  `ClassicalLimit/OrbitClasses.lean`); `lenT`, `ellO`, `period`, `pellUnit` (`HypClasses.lean`, `OrbitSum.lean`,
  `HoleBilliard.lean`).
* `RH.TorusJoins.hole_trace_term`, `holeIdx_spec` (`HoleOrbit.lean`); `centralizer_ax`, `axHom`, `eps`, `psiW`, `psi_zpow`,
  `psi_zpow_inj`, `cycle_eq_psi`, `holeK`, `lift_eq`, `hole_root` (`OrbitRoot.lean`).

**New here.**
* `holeSL hp`: the matrix `(s₁, −βu₁; −αu₁, s₁)` of `ψ` in `SL₂(ℤ)`; **`holeSL_prim`**: it is primitive hyperbolic (`IsPrimHyp`),
  and `holeSL_pow`: its `K`-th power is the hole's matrix `cycleMat`. So the hole's class in `SL₂(ℤ)` is the `K`-th power of the
  primitive class `holeClass hp`, and the hole's primitive closed orbit of `gaussSq` is `holeOrb hp : Orb`
  (through `orbitClasses`).
* `len_holeOrb`: `len (holeOrb p) = 2 arcosh s₁ = 2 log (s₁ + u₁ √N)`; **`period_eq_K`**: `ℓ(p) = K · len (holeOrb p)`.
* **The Euler factor**: the factors of `selbergZeta` belonging to the hole are `factor s (holeOrb p, k)`, `k ≥ 0`.
  `factor_hasDerivAt`, `logDeriv_factor`: the logarithmic derivative of the factor at level `k` is
  `Σ_{n ≥ 1} ℓ₀ e^{−n(s+k)ℓ₀}`; `hasSum_levels`: summed over the levels, the coefficient of the `n`-th multiple is
  `ℓ₀ e^{−n s ℓ₀}/(1 − e^{−n ℓ₀})`.
* **`hole_logDeriv_term`**: at the hole's multiple `n = K` this coefficient is `(r + 1)/K` times the hole's summand
  `lenT O/(2 sinh(ℓ(p)/2)) · g(ℓ(p))` of `hole_trace_term`, with `g(ℓ) = e^{−(s − ½)ℓ}` (the test function of the logarithmic
  derivative). **`hole_ratio`**: `(r + 1)/K = 1` when the negative Pell equation of the axis has no solution, `= 2` when it has
  one (the trace formula's primitive orbit is then a glide reflection, half the length of the `SL₂(ℤ)`-primitive geodesic).
* **`holeOrb_injective`**: distinct primes have distinct primitive orbits (`s₁² − 1 = p (w u₁)²`, parity of the `p`-adic
  valuation). **`hole_subproduct`**: for `Re s > 1` the factors of the holes of all primes form a convergent sub-product of the
  tree's `selbergZeta`, with nonzero value.

**Triviality check.** `hole_logDeriv_term` is an algebraic identity once `period_eq_K` and `ellO = (r + 1) lenT` are in hand;
its content is that the orbit `holeOrb p` of the Selberg product is the hole's (`holeSL_pow`, `holeSL_prim`) and that the
ratio is `1` or `2` according to the sign of the root (`hole_ratio`, from `hole_root`). `hole_subproduct` would hold for any
injective family of orbits; what is special is that the family is the primes' holes (`holeOrb_injective`).
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.TorusJoins

open Real Filter Set RH.BilliardBound RH.GravityLaw RH.GravityLaw.HoleBilliard RH.GravityLaw.HoleTable
  RH.GravityLaw.ClassicalLimit
open scoped MatrixGroups

variable {p : ℕ}

/-! ## 1. The primitive element in `SL₂(ℤ)` -/

/-- An element of sign `+1` commuting with the cycle is a power of `ψ`. -/
theorem axis_pos_power (hp : p.Prime) {H : G2} (hH : H.val.det = 1) (hc : wr H * cycle hp = cycle hp * wr H) :
    ∃ i : ℤ, wr H = psiW hp ^ i := by
  obtain ⟨G, hG, a, b, hab⟩ := centralizer_ax hp hc
  have hd : a ^ 2 - axN p * b ^ 2 = 1 := by rw [← axMat_det, ← hab, det_wr_eq hG, hH]
  let s : Pell.Solution₁ (axN p) := Pell.Solution₁.mk a b hd
  have hGs : G = axHom p s := Units.ext (by rw [hab, axHom_val]; rfl)
  obtain ⟨i, hi | hi⟩ := (eps_fund hp).eq_zpow_or_neg_zpow s
  · exact ⟨-i, by rw [← hG, psi_zpow, neg_neg, hGs, hi]⟩
  · exact ⟨-i, by rw [← hG, psi_zpow, neg_neg, hGs, hi, axHom_neg, wr_neg]⟩

/-- **The hole's primitive matrix in `SL₂(ℤ)`**: `(s₁, −βu₁; −αu₁, s₁)`, the matrix of `ψ`. -/
def holeSL (hp : p.Prime) : SL(2, ℤ) :=
  ⟨(axHom p (eps hp)⁻¹).val, by rw [axHom_val, Matrix.det_fin_two_of]; exact ax_det _⟩

theorem toGL_holeSL (hp : p.Prime) : Matrix.SpecialLinearGroup.toGL (holeSL hp) = axHom p (eps hp)⁻¹ := Units.ext rfl

theorem toGL_neg (A : SL(2, ℤ)) : Matrix.SpecialLinearGroup.toGL (-A) = -Matrix.SpecialLinearGroup.toGL A :=
  Units.ext (by
    show ((-A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = -(A : Matrix (Fin 2) (Fin 2) ℤ)
    exact Matrix.SpecialLinearGroup.coe_neg A)

theorem holeSL_trace (hp : p.Prime) : ((holeSL hp : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 * (eps hp).x := by
  show (axHom p (eps hp)⁻¹).val.trace = _
  rw [axHom_val, Matrix.trace_fin_two_of, Pell.Solution₁.x_inv]; ring

/-- **`holeSL` is primitive hyperbolic.** -/
theorem holeSL_prim (hp : p.Prime) : IsPrimHyp (holeSL hp) := by
  have hx : 1 < (eps hp).x := (eps_fund hp).1
  refine ⟨by rw [holeSL_trace]; linarith, fun δ k hk => ?_⟩
  have h1 : psiW hp = wr (Matrix.SpecialLinearGroup.toGL δ) ^ k := by
    rw [psiW, ← toGL_holeSL, ← map_zpow]
    rcases hk with h | h
    · rw [h, map_zpow]
    · rw [h, toGL_neg, wr_neg, map_zpow]
  have hc : wr (Matrix.SpecialLinearGroup.toGL δ) * cycle hp = cycle hp * wr (Matrix.SpecialLinearGroup.toGL δ) := by
    rw [cycle_eq_psi, h1, ← zpow_natCast, ← zpow_mul]
    exact ((Commute.refl _).zpow_right _).eq
  have hdet : (Matrix.SpecialLinearGroup.toGL δ).val.det = 1 := δ.2
  obtain ⟨i, hi⟩ := axis_pos_power hp hdet hc
  have h2 : psiW hp ^ (1 : ℤ) = psiW hp ^ (i * k) := by rw [zpow_one, zpow_mul, ← hi, ← h1]
  have h3 := psi_zpow_inj hp h2
  have h4 := congrArg Int.natAbs h3
  rw [Int.natAbs_mul] at h4
  exact (Nat.mul_eq_one.1 h4.symm).2

/-- **The `K`-th power of the primitive matrix is the hole's matrix.** -/
theorem holeSL_pow (hp : p.Prime) :
    ((holeSL hp ^ holeK hp : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = (cycleMat hp).val := by
  rw [cycleMat_ax, etaAx_eq, ← inv_pow, map_pow, ← toGL_holeSL, ← map_pow]
  rfl

/-- The hole's primitive class of `SL₂(ℤ)`. -/
def holeClass (hp : p.Prime) : HypClass := ⟨ConjClasses.mk (holeSL hp), holeSL hp, rfl, holeSL_prim hp⟩

/-- Gauss's reduction, chosen. -/
def orbE : Orb ≃ HypClass := orbitClasses.choose

theorem orbE_len (O : Orb) : classLen (orbE O) = len O := orbitClasses.choose_spec O

/-- **The hole's primitive closed orbit of the Selberg product.** -/
def holeOrb (hp : p.Prime) : Orb := orbE.symm (holeClass hp)

theorem classTrace_hole (hp : p.Prime) : classTrace (holeClass hp) = 2 * (eps hp).x := by
  have e : (holeClass hp).1 = ConjClasses.mk (holeSL hp) := rfl
  have h1 := ConjClasses.mk_eq_mk_iff_isConj.1 ((holeClass hp).2.choose_spec.1.trans e)
  rw [classTrace, trace_conj h1, holeSL_trace]; push_cast; ring

theorem len_holeOrb (hp : p.Prime) : len (holeOrb hp) = 2 * arcosh (eps hp).x := by
  rw [← orbE_len, holeOrb, Equiv.apply_symm_apply, classLen, classTrace_hole, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]

/-! ## 2. The length: `ℓ(p) = K · len (holeOrb p)` -/

/-- `μ = s₁ + u₁ √N`. -/
def holeMu (hp : p.Prime) : ℝ := (eps hp).x + (eps hp).y * √(axN p)

theorem sqN (hp : p.Prime) : √(axN p : ℝ) ^ 2 = axN p := Real.sq_sqrt (by exact_mod_cast (axN_pos hp).le)

theorem eps_pow_real (hp : p.Prime) (n : ℕ) :
    ((eps hp ^ n).x : ℝ) + (eps hp ^ n).y * √(axN p) = holeMu hp ^ n := by
  have hsq := sqN hp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (eps hp) n, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, pow_succ (holeMu hp) n, ← ih, holeMu]
    push_cast
    linear_combination (-(((eps hp ^ n).y : ℝ) * (eps hp).y)) * hsq

theorem arcosh_eps (hp : p.Prime) : arcosh (eps hp).x = Real.log (holeMu hp) := by
  have hsq := sqN hp
  have hy : (0 : ℝ) < (eps hp).y := by exact_mod_cast (eps_fund hp).2.1
  have e : ((eps hp).x : ℝ) ^ 2 - 1 = ((eps hp).y * √(axN p)) ^ 2 := by
    have h : (((eps hp).x : ℤ) : ℝ) ^ 2 - ((axN p : ℤ) : ℝ) * (((eps hp).y : ℤ) : ℝ) ^ 2 = 1 := by
      exact_mod_cast (eps hp).prop
    rw [mul_pow, hsq]; linear_combination h
  rw [Real.arcosh, e, Real.sqrt_sq (by positivity), holeMu]

theorem one_lt_holeMu (hp : p.Prime) : 1 < holeMu hp := by
  have hx : (1 : ℝ) < (eps hp).x := by exact_mod_cast (eps_fund hp).1
  have hy : (0 : ℝ) < (eps hp).y := by exact_mod_cast (eps_fund hp).2.1
  have : 0 ≤ ((eps hp).y : ℝ) * √(axN p) := by positivity
  unfold holeMu; linarith

theorem sqrt_rel (hp : p.Prime) : (axE p : ℝ) * √(axN p) = 2 * (p + 1) * √p := by
  have hE := (ax_facts hp).2.2.2.1
  have hE' : (0 : ℝ) < axE p := by exact_mod_cast hE
  have h := axN_E hp
  have h' : ((axN p * axE p ^ 2 : ℤ) : ℝ) = ((4 * (p * (p + 1) ^ 2) : ℤ) : ℝ) := by rw [h]
  push_cast at h'
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, sqN hp, Real.sq_sqrt (Nat.cast_nonneg p)]
  linear_combination h'

theorem pellUnit_eq (hp : p.Prime) : pellUnit hp = holeMu hp ^ holeK hp := by
  rw [← eps_pow_real, ← lift_eq, liftAx_x, liftAx_y, pellUnit]
  push_cast
  linear_combination (-((pellSol hp).y : ℝ)) * sqrt_rel hp

/-- **`ℓ(p) = K · len (holeOrb p)`.** -/
theorem period_eq_K (hp : p.Prime) : period hp = holeK hp * len (holeOrb hp) := by
  rw [period, pellUnit_eq, Real.log_pow, len_holeOrb, arcosh_eps]; ring

/-! ## 3. The Euler factor and its logarithmic derivative -/

/-- The factor at level `k` of the Selberg product has derivative `ℓ e^{−(s+k)ℓ}`. -/
theorem factor_hasDerivAt (O : Orb) (k : ℕ) (s : ℂ) :
    HasDerivAt (fun z => factor z (O, k)) ((len O : ℂ) * Complex.exp (-((s + k) * (len O : ℝ)))) s := by
  have h1 : HasDerivAt (fun z : ℂ => -((z + k) * (len O : ℝ))) (-(len O : ℂ)) s := by
    simpa using (((hasDerivAt_id s).add_const (k : ℂ)).mul_const ((len O : ℝ) : ℂ)).neg
  have h3 := h1.cexp.const_sub 1
  have e : -(Complex.exp (-((s + k) * (len O : ℝ))) * -(len O : ℂ)) =
      (len O : ℂ) * Complex.exp (-((s + k) * (len O : ℝ))) := by ring
  rw [e] at h3
  exact h3

theorem norm_exp_lt_one (O : Orb) {w : ℂ} (hw : 0 < w.re) : ‖Complex.exp (-(w * (len O : ℝ)))‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  have : 0 < w.re * len O := mul_pos hw (len_pos O)
  simpa [Complex.mul_re] using this

/-- **The logarithmic derivative of the factor at level `k`**: `factor'/factor = Σ_{n ≥ 1} ℓ e^{−n(s+k)ℓ}`. -/
theorem logDeriv_factor (O : Orb) (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun n : ℕ => (len O : ℂ) * Complex.exp (-((n + 1) * ((s + k) * (len O : ℝ)))))
      ((len O : ℂ) * Complex.exp (-((s + k) * (len O : ℝ))) / factor s (O, k)) := by
  set w := Complex.exp (-((s + k) * (len O : ℝ)))
  have hw : ‖w‖ < 1 := norm_exp_lt_one O (by simp; positivity)
  have h1 := (hasSum_geometric_of_norm_lt_one hw).mul_left ((len O : ℂ) * w)
  have hf : factor s (O, k) = 1 - w := rfl
  rw [hf, div_eq_mul_inv]
  refine h1.congr_fun fun n => ?_
  have e : Complex.exp (-((n + 1) * ((s + k) * (len O : ℝ)))) = w * w ^ n := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [e]; ring

/-- **The coefficient of the `n`-th multiple**, summed over the levels: `Σ_k ℓ e^{−n(s+k)ℓ} = ℓ e^{−nsℓ}/(1 − e^{−nℓ})`. -/
theorem hasSum_levels (O : Orb) {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 0 < n) :
    HasSum (fun k : ℕ => (len O : ℂ) * Complex.exp (-(n * ((s + k) * (len O : ℝ)))))
      ((len O : ℂ) * Complex.exp (-(n * s * (len O : ℝ))) / (1 - Complex.exp (-(n * (len O : ℝ))))) := by
  set z := Complex.exp (-((n : ℂ) * (len O : ℝ)))
  have hz : ‖z‖ < 1 := by
    have := norm_exp_lt_one O (w := (n : ℂ)) (by simp; exact_mod_cast hn)
    simpa [z] using this
  have h1 := (hasSum_geometric_of_norm_lt_one hz).mul_left ((len O : ℂ) * Complex.exp (-(n * s * (len O : ℝ))))
  rw [div_eq_mul_inv]
  refine h1.congr_fun fun k => ?_
  have e : Complex.exp (-(n * ((s + k) * (len O : ℝ)))) = Complex.exp (-(n * s * (len O : ℝ))) * z ^ k := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring
  rw [e]; ring

theorem two_sinh_eq (L : ℝ) : 2 * Real.sinh (L / 2) = Real.exp (L / 2) * (1 - Real.exp (-L)) := by
  rw [Real.sinh_eq, mul_sub, mul_one, ← Real.exp_add]
  ring_nf

/-- **The hole's term of the logarithmic derivative is the hole's trace summand**, up to the ratio `(r + 1)/K`: the coefficient
of the multiple `K` of the hole's primitive orbit in the logarithmic derivative of its Euler factor equals `(r + 1)/K` times the
summand `lenT O/(2 sinh(ℓ(p)/2)) · g(ℓ(p))` of `hole_trace_term`, at `g(ℓ) = e^{−(s − ½)ℓ}`. -/
theorem hole_logDeriv_term (hp : p.Prime) (s : ℂ) :
    (len (holeOrb hp) : ℂ) * Complex.exp (-(holeK hp * s * (len (holeOrb hp) : ℝ))) /
        (1 - Complex.exp (-(holeK hp * (len (holeOrb hp) : ℝ)))) =
      (((holeIdx hp).2 + 1 : ℕ) : ℂ) / holeK hp *
        (((lenT (holeIdx hp).1 / (2 * Real.sinh (period hp / 2)) : ℝ) : ℂ) * Complex.exp (-(s - 1 / 2) * (period hp : ℝ))) := by
  set L := period hp with hLdef
  set R := (holeIdx hp).2 + 1 with hRdef
  have hL : 0 < L := period_pos hp
  have hK0 : (holeK hp : ℝ) ≠ 0 := by exact_mod_cast holeK_ne_zero hp
  have hR0 : (R : ℝ) ≠ 0 := by positivity
  have hKl : (holeK hp : ℝ) * len (holeOrb hp) = L := (period_eq_K hp).symm
  have hRl : (R : ℝ) * lenT (holeIdx hp).1 = L := by
    have := (holeIdx_spec hp).2.1; rw [ellO] at this; rw [hRdef]; push_cast; exact this
  have hl0 : len (holeOrb hp) = L / holeK hp := by field_simp; linarith
  have hlT : lenT (holeIdx hp).1 = L / R := by field_simp; linarith
  have hz : 1 - Real.exp (-L) ≠ 0 := by
    have : Real.exp (-L) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hc : lenT (holeIdx hp).1 / (2 * Real.sinh (L / 2)) = L / R * Real.exp (-(L / 2)) / (1 - Real.exp (-L)) := by
    rw [two_sinh_eq, hlT]
    have h1 : Real.exp (L / 2) * Real.exp (-(L / 2)) = 1 := by rw [← Real.exp_add]; simp
    field_simp
    linear_combination (L * (1 - Real.exp (-L))) * h1
  rw [hc]
  have hKc : ((holeK hp : ℂ)) * (len (holeOrb hp) : ℂ) = (L : ℂ) := by exact_mod_cast hKl
  have e1 : -((holeK hp : ℂ) * s * (len (holeOrb hp) : ℂ)) = -(s * L) := by rw [← hKc]; ring
  have e2 : -((holeK hp : ℂ) * (len (holeOrb hp) : ℂ)) = -(L : ℂ) := by rw [hKc]
  rw [e1, e2, hl0]
  push_cast
  have hzc : (1 : ℂ) - Complex.exp (-(L : ℂ)) ≠ 0 := by
    have : ((1 - Real.exp (-L) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hz
    simpa using this
  have hK0c : (holeK hp : ℂ) ≠ 0 := by exact_mod_cast hK0
  have hR0c : (R : ℂ) ≠ 0 := by exact_mod_cast hR0
  have ee : Complex.exp (-(L / 2 : ℂ)) * Complex.exp (-(s - 1 / 2) * L) = Complex.exp (-(s * L)) := by
    rw [← Complex.exp_add]; congr 1; ring
  field_simp
  rw [← ee]
  ring

/-- **The ratio is `1` or `2`, by the sign of the root.** -/
theorem hole_ratio (hp : p.Prime) :
    (¬NegPell p → (((holeIdx hp).2 + 1 : ℕ) : ℂ) / holeK hp = 1) ∧
    (NegPell p → (((holeIdx hp).2 + 1 : ℕ) : ℂ) / holeK hp = 2) := by
  have hK0 : (holeK hp : ℂ) ≠ 0 := by exact_mod_cast holeK_ne_zero hp
  constructor
  · intro hn
    rcases hole_root hp with ⟨-, -, e, -⟩ | ⟨h, -⟩
    · rw [e]; exact div_self hK0
    · exact absurd h hn
  · intro hn
    rcases hole_root hp with ⟨h, -⟩ | ⟨-, -, e, -⟩
    · exact absurd hn h
    · rw [e]; push_cast; field_simp

/-! ## 4. The sub-product over the primes -/

theorem eq_of_len (hp : p.Prime) {q : ℕ} (hq : q.Prime) (h : len (holeOrb hp) = len (holeOrb hq)) :
    ((eps hp).x : ℝ) = (eps hq).x := by
  rw [len_holeOrb, len_holeOrb] at h
  have h1 : arcosh ((eps hp).x : ℝ) = arcosh (eps hq).x := by linarith
  have a1 : (1 : ℝ) ≤ (eps hp).x := by exact_mod_cast (eps_fund hp).1.le
  have a2 : (1 : ℝ) ≤ (eps hq).x := by exact_mod_cast (eps_fund hq).1.le
  exact Real.arcosh_injOn a1 a2 h1

/-- **Distinct primes, distinct primitive orbits.** -/
theorem holeOrb_injective : Function.Injective fun P : Nat.Primes => holeOrb P.2 := by
  intro P Q h
  have hx := eq_of_len P.2 Q.2 (congrArg len h)
  have hx' : (eps P.2).x = (eps Q.2).x := by exact_mod_cast hx
  have hP := (eps P.2).prop
  have hQ := (eps Q.2).prop
  rw [hx'] at hP
  have hz : (P : ℤ) * (axW P * (eps P.2).y) ^ 2 = (Q : ℤ) * (axW Q * (eps Q.2).y) ^ 2 := by
    have h1 : axN P * (eps P.2).y ^ 2 = axN Q * (eps Q.2).y ^ 2 := by linear_combination hQ - hP
    rw [axN_eq P.2, axN_eq Q.2] at h1
    linear_combination h1
  have e : ∀ (r : ℕ) (y : ℤ), ((r * (y.natAbs) ^ 2 : ℕ) : ℤ) = (r : ℤ) * y ^ 2 := by
    intro r y; push_cast; rw [sq_abs]
  have hN : (P : ℕ) * (axW P * (eps P.2).y).natAbs ^ 2 = (Q : ℕ) * (axW Q * (eps Q.2).y).natAbs ^ 2 := by
    have := (e P _).trans (hz.trans (e Q _).symm)
    exact_mod_cast this
  have hwP := (ax_facts P.2).2.2.2.2.2
  have hwQ := (ax_facts Q.2).2.2.2.2.2
  refine Subtype.ext (prime_sq_class P.2 Q.2 ?_ ?_ hN)
  · exact Int.natAbs_ne_zero.2 (mul_ne_zero hwP.ne' (eps_fund P.2).2.1.ne')
  · exact Int.natAbs_ne_zero.2 (mul_ne_zero hwQ.ne' (eps_fund Q.2).2.1.ne')

/-- **The holes of the primes are a convergent sub-product of the Selberg product.** For `Re s > 1` the factors
`factor s (holeOrb p, k)` over all primes `p` and levels `k` are distinct factors of `selbergZeta s` (the map to `Orb × ℕ` is
injective) and their product converges to a nonzero number. -/
theorem hole_subproduct {s : ℂ} (hs : 1 < s.re) :
    Function.Injective (fun x : Nat.Primes × ℕ => (holeOrb x.1.2, x.2)) ∧
    ∃ Z : ℂ, Z ≠ 0 ∧ HasProd (fun x : Nat.Primes × ℕ => factor s (holeOrb x.1.2, x.2)) Z := by
  have hinj : Function.Injective (fun x : Nat.Primes × ℕ => (holeOrb x.1.2, x.2)) := by
    rintro ⟨P, k⟩ ⟨Q, l⟩ h
    simp only [Prod.mk.injEq] at h
    rw [holeOrb_injective h.1, h.2]
  refine ⟨hinj, ?_⟩
  let ι : (Nat.Primes × ℕ) × ℕ → (Orb × ℕ) × ℕ := fun x => ((holeOrb x.1.1.2, x.2), x.1.2)
  have hι : Function.Injective ι := by
    rintro ⟨⟨P, k⟩, r⟩ ⟨⟨Q, l⟩, t⟩ h
    simp only [ι, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [holeOrb_injective h1, h2, h3]
  have hsum : Summable fun x => term s (ι x) := ((summable_term hs).comp_injective hι).of_norm
  have h1 := hsum.hasSum.prod_fiberwise fun b => hasSum_log_factor hs (holeOrb b.1.2) b.2
  refine ⟨_, Complex.exp_ne_zero _, ?_⟩
  refine h1.neg.cexp.congr_fun fun x => ?_
  simp only [Function.comp, neg_neg]
  exact (Complex.exp_log (factor_ne_zero hs _)).symm

end RH.TorusJoins

#print axioms RH.TorusJoins.axis_pos_power
#print axioms RH.TorusJoins.holeSL_prim
#print axioms RH.TorusJoins.holeSL_pow
#print axioms RH.TorusJoins.len_holeOrb
#print axioms RH.TorusJoins.period_eq_K
#print axioms RH.TorusJoins.factor_hasDerivAt
#print axioms RH.TorusJoins.logDeriv_factor
#print axioms RH.TorusJoins.hasSum_levels
#print axioms RH.TorusJoins.hole_logDeriv_term
#print axioms RH.TorusJoins.hole_ratio
#print axioms RH.TorusJoins.holeOrb_injective
#print axioms RH.TorusJoins.hole_subproduct
