import Vendor.Whole.Dec18.TurokCmHartnollMp.RamanujanBlock

/-!
# `η²⁴` expanded: the record's `τ` is Mathlib's `Δ` at every `n ≥ 1`

The record's `τ` (`RH.Rank16Holonomy.tau`, the one in `DeligneDelta`) is computed by list arithmetic from
`q ∏ (1 − qᵏ)²⁴`. Mathlib's `Δ` is `η²⁴`, with `q`-coefficients `RH.LeechLock.tau`. They agree at every `n ≥ 1`
(`tauLink`):
* the record's list code is the truncated polynomial product (`mulTrunc_trunc`, `oneSubXPow_eq`, `etaPow24_eq`), so
  `τ(n)` is the coefficient of `Xⁿ` in `X ∏_{k<n} (1 − X^{k+1})²⁴` (`tau_eq_coeff`);
* that coefficient is the same in every longer partial product (`coeff_stable`);
* the partial products converge locally uniformly on the unit disc to `Δ`'s cusp function
  (`tendsto_Pc`, from Mathlib's `multipliableLocallyUniformlyOn_one_sub_pow`), so their Taylor coefficients converge
  (`tendsto_iteratedDeriv`, Weierstrass), and Mathlib's `q`-coefficient is the stable one (`qExpansion_delta_coeff`).

So Ramanujan's congruence holds for the record's `τ` at every prime (`hram`), the residual representation `ρ̄_Δ` is
woven to it modulo 691 (`residual_delta_record`), and the record's route to `ρ_Δ`
(`RH.MassCongruence.deligneDelta_of_single_character`) runs without its cited congruence
(`deligneDelta_of_single_character'`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EtaExpansion

open Polynomial Finset

/-! ## 1. The record's list product is the truncated polynomial product -/

/-- The coefficients of `p` up to degree `N`, as a list. -/
def trunc (N : ℕ) (p : ℤ[X]) : List ℤ := (List.range (N + 1)).map p.coeff

theorem trunc_getD {N i : ℕ} (p : ℤ[X]) (hi : i ≤ N) : (trunc N p).getD i 0 = p.coeff i := by
  simp [trunc, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hi)]

theorem list_sum_range (m : ℕ) (f : ℕ → ℤ) : ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem mulTrunc_trunc (N : ℕ) (p q : ℤ[X]) :
    RH.Rank16Holonomy.mulTrunc N (trunc N p) (trunc N q) = trunc N (p * q) := by
  unfold RH.Rank16Holonomy.mulTrunc trunc
  refine List.map_congr_left fun n hn => ?_
  have hnN : n ≤ N := Nat.lt_succ_iff.1 (List.mem_range.1 hn)
  rw [list_sum_range, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
  rw [show ((List.range (N + 1)).map p.coeff).getD i 0 = p.coeff i from trunc_getD p (hin.trans hnN),
    show ((List.range (N + 1)).map q.coeff).getD (n - i) 0 = q.coeff (n - i) from
      trunc_getD q ((Nat.sub_le n i).trans hnN)]

theorem oneSubXPow_eq (N k : ℕ) (hk : 0 < k) :
    RH.Rank16Holonomy.oneSubXPow N k = trunc N (1 - X ^ k) := by
  unfold RH.Rank16Holonomy.oneSubXPow trunc
  refine List.map_congr_left fun i _ => ?_
  rw [coeff_sub, coeff_one, coeff_X_pow]
  split_ifs <;> omega

theorem foldl_mulTrunc (N : ℕ) (L : List ℤ[X]) (p : ℤ[X]) :
    (L.map (trunc N)).foldl (RH.Rank16Holonomy.mulTrunc N) (trunc N p) = trunc N (p * L.prod) := by
  induction L generalizing p with
  | nil => simp
  | cons a L ih => rw [List.map_cons, List.foldl_cons, mulTrunc_trunc, ih, List.prod_cons, mul_assoc]

/-- The polynomial `∏_{k < N} (1 − X^{k+1})²⁴`. -/
def etaProd (N : ℕ) : ℤ[X] := ∏ k ∈ range N, (1 - X ^ (k + 1)) ^ 24

theorem etaPow24_eq (N : ℕ) : RH.Rank16Holonomy.etaPow24 N = trunc N (etaProd N) := by
  have key : ∀ (l : List ℕ) (p : ℤ[X]), l.foldl (fun acc k => (List.replicate 24
      (RH.Rank16Holonomy.oneSubXPow N (k + 1))).foldl (RH.Rank16Holonomy.mulTrunc N) acc) (trunc N p) =
      trunc N (p * (l.map fun k => (1 - X ^ (k + 1)) ^ 24).prod) := by
    intro l
    induction l with
    | nil => intro p; simp
    | cons k l ih =>
      intro p
      rw [List.foldl_cons, oneSubXPow_eq N (k + 1) (Nat.succ_pos k),
        show List.replicate 24 (trunc N (1 - X ^ (k + 1))) =
          (List.replicate 24 (1 - X ^ (k + 1))).map (trunc N) by rw [List.map_replicate],
        foldl_mulTrunc, ih, List.prod_replicate, List.map_cons, List.prod_cons, mul_assoc]
  have hinit : (List.range (N + 1)).map (fun i => if i = 0 then (1 : ℤ) else 0) = trunc N 1 := by
    unfold trunc
    refine List.map_congr_left fun i _ => ?_
    rw [coeff_one]
  unfold RH.Rank16Holonomy.etaPow24
  rw [hinit, key, one_mul, etaProd, prod_eq_multiset_prod]
  simp [range, Multiset.range]

/-- **The record's `τ(n)`** is the coefficient of `Xⁿ` in `X ∏_{k<n} (1 − X^{k+1})²⁴`, for `n ≥ 1`. -/
theorem tau_eq_coeff {n : ℕ} (hn : 0 < n) : RH.Rank16Holonomy.tau n = (X * etaProd n).coeff n := by
  unfold RH.Rank16Holonomy.tau
  rw [etaPow24_eq, trunc_getD _ (Nat.sub_le n 1)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [coeff_X_mul]
  rfl


/-! ## 2. The coefficients stabilise -/

theorem etaProd_succ (N : ℕ) : etaProd (N + 1) = etaProd N * (1 - X ^ (N + 1)) ^ 24 := by
  rw [etaProd, prod_range_succ, ← etaProd]

theorem coeff_succ {m N : ℕ} (h : m ≤ N) : (X * etaProd (N + 1)).coeff m = (X * etaProd N).coeff m := by
  obtain ⟨R, hR⟩ : (X : ℤ[X]) ^ (N + 1) ∣ (1 - X ^ (N + 1)) ^ 24 - 1 := by
    have h1 := sub_dvd_pow_sub_pow (1 - (X : ℤ[X]) ^ (N + 1)) 1 24
    rw [one_pow, show (1 - (X : ℤ[X]) ^ (N + 1)) - 1 = -X ^ (N + 1) by ring, neg_dvd] at h1
    exact h1
  have he : X * etaProd (N + 1) = X * etaProd N + X ^ (N + 1) * (X * etaProd N * R) := by
    rw [etaProd_succ, show (1 - (X : ℤ[X]) ^ (N + 1)) ^ 24 = 1 + X ^ (N + 1) * R by rw [← hR]; ring]
    ring
  rw [he, coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero]

/-- **Stable coefficients**: the coefficient of `Xᵐ` in `X ∏_{k<N} (1 − X^{k+1})²⁴` is the same for every `N ≥ m`. -/
theorem coeff_stable {m N : ℕ} (h : m ≤ N) : (X * etaProd N).coeff m = (X * etaProd m).coeff m := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hmN ih => rw [coeff_succ hmN, ih]

/-! ## 3. The partial products converge to `Δ`, and so do their Taylor coefficients -/

/-- The partial product over `ℂ`. -/
def Pc (N : ℕ) : ℂ[X] := (X * etaProd N).map (Int.castRingHom ℂ)

theorem Pc_eval (N : ℕ) (q : ℂ) : (Pc N).eval q = q * (∏ k ∈ range N, (1 - q ^ (k + 1))) ^ 24 := by
  simp [Pc, etaProd, eval_map, eval₂_finsetProd, Finset.prod_pow]

theorem Pc_coeff (N m : ℕ) : (Pc N).coeff m = ((X * etaProd N).coeff m : ℂ) := by
  rw [Pc, coeff_map]
  rfl

theorem iteratedDeriv_eval (m : ℕ) : ∀ p : ℂ[X],
    iteratedDeriv m (fun q => p.eval q) = fun q => (derivative^[m] p).eval q := by
  induction m with
  | zero => intro p; simp
  | succ m ih =>
    intro p
    rw [iteratedDeriv_succ', show deriv (fun q => p.eval q) = fun q => p.derivative.eval q from
      funext fun q => Polynomial.deriv p, ih, Function.iterate_succ_apply]

theorem iteratedDeriv_eval_zero (p : ℂ[X]) (m : ℕ) :
    iteratedDeriv m (fun q => p.eval q) 0 = (m.factorial : ℂ) * p.coeff m := by
  rw [iteratedDeriv_eval]
  show (derivative^[m] p).eval 0 = _
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]

theorem tlu_const (f : ℂ → ℂ) (s : Set ℂ) : TendstoLocallyUniformlyOn (fun (_ : ℕ) => f) f Filter.atTop s :=
  fun _ hu _ _ => ⟨s, self_mem_nhdsWithin, Filter.Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu⟩

theorem tlu_pow {U : Set ℂ} {G : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hG : TendstoLocallyUniformlyOn G g Filter.atTop U)
    (hg : ContinuousOn g U) : ∀ k : ℕ,
    TendstoLocallyUniformlyOn (fun N q => G N q ^ k) (fun q => g q ^ k) Filter.atTop U := by
  intro k
  induction k with
  | zero => simpa using tlu_const (fun _ => (1 : ℂ)) U
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul₀ hG (hg.pow k) hg

/-- The limit, in Mathlib's form: `q ∏' (1 − q^{i+1})²⁴` (`ModularForm.discriminant_cuspFunction_eqOn`). -/
def deltaQ (q : ℂ) : ℂ := q * ∏' i, (1 - q ^ (i + 1)) ^ 24

theorem tendsto_Pc : TendstoLocallyUniformlyOn (fun N q => (Pc N).eval q) deltaQ Filter.atTop
    (Metric.ball (0 : ℂ) 1) := by
  have hG := ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
    |>.tendstoLocallyUniformlyOn_finsetRange
  have hg : ContinuousOn (fun q : ℂ => ∏' n, (1 - q ^ (n + 1))) (Metric.ball (0 : ℂ) 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have h24 := tlu_pow hG hg 24
  have hq := (tlu_const (fun q : ℂ => q) (Metric.ball (0 : ℂ) 1)).mul₀ h24 continuousOn_id (hg.pow 24)
  refine (hq.congr fun N q _ => ?_).congr_right fun q hq' => ?_
  · simp [Pc_eval]
  · have hq1 : ‖q‖ < 1 := by simpa using hq'
    simp only [deltaQ, Pi.mul_apply]
    rw [(ModularForm.multipliable_one_sub_pow hq1).tprod_pow 24]

theorem tendsto_iteratedDeriv (m : ℕ) :
    TendstoLocallyUniformlyOn (fun N => iteratedDeriv m (fun q => (Pc N).eval q)) (iteratedDeriv m deltaQ)
      Filter.atTop (Metric.ball (0 : ℂ) 1) := by
  induction m with
  | zero => simpa using tendsto_Pc
  | succ m ih =>
    have hd : ∀ᶠ N in Filter.atTop,
        DifferentiableOn ℂ (iteratedDeriv m (fun q => (Pc N).eval q)) (Metric.ball (0 : ℂ) 1) :=
      Filter.Eventually.of_forall fun N => by
        rw [iteratedDeriv_eval]
        exact (Polynomial.differentiable _).differentiableOn
    have := ih.deriv hd Metric.isOpen_ball
    simpa [iteratedDeriv_succ, Function.comp_def] using this

/-- **Mathlib's `Δ` has the coefficients of the partial products**: `(qExpansion 1 Δ).coeff m` is the coefficient of
`Xᵐ` in `X ∏_{k<m} (1 − X^{k+1})²⁴`. -/
theorem qExpansion_delta_coeff (m : ℕ) :
    (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff m = ((X * etaProd m).coeff m : ℂ) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hlim := (tendsto_iteratedDeriv m).tendsto_at h0
  have hev : ∀ᶠ N in Filter.atTop, iteratedDeriv m (fun q => (Pc N).eval q) 0 =
      (m.factorial : ℂ) * ((X * etaProd m).coeff m : ℂ) :=
    Filter.eventually_atTop.2 ⟨m, fun N hN => by rw [iteratedDeriv_eval_zero, Pc_coeff, coeff_stable hN]⟩
  have hval : iteratedDeriv m deltaQ 0 = (m.factorial : ℂ) * ((X * etaProd m).coeff m : ℂ) :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hev))
  have heq : UpperHalfPlane.cuspFunction 1 ModularForm.discriminant =ᶠ[nhds 0] deltaQ :=
    Set.EqOn.eventuallyEq_of_mem ModularForm.discriminant_cuspFunction_eqOn (Metric.isOpen_ball.mem_nhds h0)
  rw [UpperHalfPlane.qExpansion_coeff, heq.iteratedDeriv_eq, hval, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast (Nat.factorial_pos m).ne'), one_mul]

/-! ## 4. The link, and the record's `ρ_Δ` route without the cited congruence -/

/-- **`TauLink`**: the record's `τ` is Mathlib's `Δ` coefficient at every `n ≥ 1`. -/
theorem tauLink : RH.RamanujanBlock.TauLink := by
  intro n hn
  rw [tau_eq_coeff hn]
  show _ = (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n
  rw [qExpansion_delta_coeff]

/-- **Ramanujan's congruence for the record's `τ`, at every prime.** -/
theorem hram (p : ℕ) (hp : p.Prime) : (691 : ℤ) ∣ 1 + (p : ℤ) ^ 11 - RH.Rank16Holonomy.tau p :=
  RH.RamanujanBlock.hram_of_link tauLink hp

/-- **The residual representation is woven to the record's `τ`** modulo 691 at every prime `p ≠ 691`. -/
theorem residual_delta_record : RH.RamanujanBlock.ResidualRep691 (fun p => RH.Rank16Holonomy.tau p) := by
  obtain ⟨ρ, hc, ht⟩ := RH.RamanujanBlock.residual_delta
  refine ⟨ρ, hc, fun p hp hp691 γ hγ => ?_⟩
  rw [ht p hp hp691 γ hγ]
  have h : RH.Rank16Holonomy.tau p = RH.RamanujanBlock.tauZ p := by
    have := (tauLink p hp.pos).trans (RH.RamanujanBlock.tau_eq_tauZ p)
    exact_mod_cast this
  show _ = ((RH.Rank16Holonomy.tau p : ℤ) : ZMod 691)
  rw [h]

/-- **The record's route to `ρ_Δ`, without the cited congruence**: `RH.MassCongruence.deligneDelta_of_single_character`
with `hram` proved. -/
theorem deligneDelta_of_single_character' {ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ)
    (hc : Continuous (fun γ => (ρ γ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))))
    (χ : DirichletCharacter (PadicAlgCl ℓ) 5040) (t : ℕ → ℤ) (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ)
    (hW : RH.GluedGenus.WardBalanced16 nbrOdd)
    (hshape : ∀ p, p.Prime → p ∉ S → (RH.GluedGenus.d16Neighbours p : ℤ) -
        ((RH.GluedGenus.rank16 nbrOdd).nbr p 0 1 + (RH.GluedGenus.rank16 nbrOdd).nbr p 1 0 : ℕ) =
      RH.Rank24Ladder.rank16Matter (t p) (p : ℤ))
    (hwov : ∀ p, p.Prime → p ∉ S → RH.RhoDelta.WovenAt ρ (fun q => (t q : ℚ)) p)
    (htwist : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 →
      (t p : PadicAlgCl ℓ) = χ p * (RH.Rank16Holonomy.tau p : PadicAlgCl ℓ)) :
    RH.Rank16Holonomy.DeligneDelta ℓ :=
  RH.RamanujanBlock.deligneDelta_of_single_character_link tauLink ρ S hc χ t nbrOdd hW hshape hwov htwist

end RH.EtaExpansion
