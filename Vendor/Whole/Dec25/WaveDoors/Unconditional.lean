import Vendor.Whole.Dec25.WaveDoors.Band
import Vendor.Whole.Dec13.AlpogeStatements.ArtinHolomorphy

/-!
# WaveDoors, J4: where the two open inputs hold with nothing assumed

The open inputs of Root I are `RamanujanPetersson` (the band `(Re λ_p)² ≤ 4p` for every odd Hecke wave of level 1) and
`WaveZerosOnLine` (the zeros of every such wave's `Λ` in `½ < Re w < 3/2` on `Re w = 1`). Neither is proved here for the
level-1 waves. What is proved, with nothing assumed, is each input for the objects of the same shape that the tree *can* reach:

* **(a) Degree-two Euler products whose `Λ` divides a Dedekind zeta function** (the covers' dihedral part).
  `DedekindDivides Λ` is the tree's `DedekindFactor` for any function `Λ` (`dedekindFactor_iff`), and
  **`zeros_on_line_of_divides`**: every zero of such a `Λ` with `Re w > ½` is on `Re w = 1`, by the tree's ERH
  (`RH.AlpogePortErh.erh`). The Ramanujan half: **`band_of_unit_pair`**: a Satake pair on the unit circle, as for
  `λ_p = √p (χ(𝔭) + χ(𝔭'))` with `χ` a unitary Hecke character, or `λ_p = 0` at an inert prime, is in the band.
  This is *not* the level-1 waves: `RH.BilliardBound.HeckeWave.no_hecke_character` (`HeckeDirichlet.lean`) and
  `no_twisted_eisenstein` (`WaveNoTwist.lean`) show a level-1 wave is not dihedral; the dihedral Maass forms live on
  `Γ₀(N)`. The tree has no Hecke `L`-function of a class-group character and no Maass form on `Γ₀(N)` as a `HeckeWave`-type
  structure, so these theorems are stated for the abstract Euler product and its Satake pair.
* **(a′) Artin representations (map item D3).** **`artin_euler_roots`**: for every Galois-type Euler factor
  `P(z) = det(1 − z·ρ(Frob))` of a finite-dimensional complex representation of `Gal(L/K)` (Alpöge's `IsEulerFactor`), every
  root `z` of `P` has `‖z‖ = 1`: the eigenvalues of Frobenius are roots of unity (the phase is a rational multiple of `2π`).
  So the local Riemann hypothesis of every Artin `L`-function holds at every prime, in every dimension, unconditionally
  (`artin_local_rh`: every zero of `P(N𝔭^{−s})` is on `Re s = 0`, the centre line of weight 0 in this normalisation).
* **(b) Eisenstein series** (the even, continuous sector the tree leaves unstated). `eisVal t p = 2√p cos(t log p)
  = p^{½+it} + p^{½−it}` (`eisVal_eq_line`, from `RH.WalkAngle.tree_on_line`). **`eisenstein_band`**: it is in the band at
  every `p` and real `t`; **`eisenstein_edge_iff`**: on the edge exactly when `cos²(t log p) = 1`; **`band_iff_eisenstein`**:
  the band at `p > 1` is *exactly* the set of Eisenstein values (so `RamanujanPetersson` says every wave's `λ_p` is an
  Eisenstein value at a `t` depending on `p`, which is `HoleLattice.rp_iff_line`). **`eisenstein_zeros_on_line`**: the
  zeros of `ζ(w − ½ + it) ζ(w − ½ − it)` in `½ < Re w < 3/2` are on `Re w = 1`, from the tree's RH
  (`RH.AlpogePortErh.riemann_hypothesis`). That product is the `L`-function of `E(·, ½ + it)` in the wave's normalisation (a
  classical identity, not proved here; at `s = 1` the tree has it as `RH.GravityLaw.HoleLattice.vacuum_cover_sum`).
* **(c)** The level-2 forms at `p = 3`, spins 3, 4, 7: `RH.WaveDoors.walk_pairs_proved` (`BandWalk.lean`).

**Used by name.** `RH.GravityLaw.WaveRamanujan.DedekindFactor`, `entire_eq_of_eq_on`, `zeros_on_line_of_dedekindFactor`
(`Vendor/Whole/Dec24/GravityLaw/WaveRamanujan/Zeros.lean`, `Erh.lean`); `RH.AlpogePortErh.erh`,
`RH.AlpogePortErh.riemann_hypothesis` (`Vendor/Whole/Dec24/AlpogePortErh/PortErh.lean`);
`Alpoge.ArtinHolomorphy.ArtinLSeries.IsEulerFactor`, `inertiaInvariants`
(`Vendor/Whole/Dec13/AlpogeStatements/ArtinHolomorphy.lean`); `RH.WalkAngle.tree_on_line`; `Band`, `band_iff_angle`,
`band_iff_line` (this folder).

Triviality check: `artin_euler_roots` is not vacuous (`P` may have roots: for a nontrivial character `P(z) = 1 − χ(σ) z`
has the root `χ(σ)⁻¹`); `zeros_on_line_of_divides` carries the ERH; `eisenstein_band` is an identity plus `|cos| ≤ 1` (it is
easy, and it is the point: the continuous spectrum is tempered by construction, the cusp spectrum is the open input).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveDoors

open Real Complex RH.BilliardBound RH.GravityLaw.WaveRamanujan

/-! ## (a) Degree-two Euler products dividing a Dedekind zeta function -/

/-- **`Λ` divides a Dedekind zeta function**: for some number field `F`, an entire continuation `Z` of `(u − 1) ζ_F(u)` is
`G(u) Λ(u + ½)` with `G` entire. The tree's `DedekindFactor ψ` is this for `Λ = mellin (gx ψ)`. -/
def DedekindDivides (Λ : ℂ → ℂ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : NumberField F) (G Z : ℂ → ℂ), Differentiable ℂ G ∧ Differentiable ℂ Z ∧
    (∀ u : ℂ, 1 < u.re → Z u = (u - 1) * NumberField.dedekindZeta F u) ∧ ∀ u : ℂ, Z u = G u * Λ (u + 1 / 2)

theorem dedekindFactor_iff (ψ : ℂ → ℂ) : DedekindFactor ψ ↔ DedekindDivides (mellin (gx ψ)) := Iff.rfl

/-- **The zeros of any `Λ` dividing a Dedekind zeta function are on the centre line**, by the tree's ERH. -/
theorem zeros_on_line_of_divides {Λ : ℂ → ℂ} (hF : DedekindDivides Λ) :
    ∀ w : ℂ, 1 / 2 < w.re → Λ w = 0 → w.re = 1 := by
  obtain ⟨F, _, _, G, Z, -, hZ, hZζ, hZG⟩ := hF
  obtain ⟨Z', hZ', hZ'ζ, hZ'0⟩ := RH.AlpogePortErh.erh F
  have hEq : Z = Z' := entire_eq_of_eq_on hZ hZ' fun u hu => by rw [hZζ u hu, hZ'ζ u hu]
  intro w hw h0
  have hz : Z' (w - 1 / 2) = 0 := by
    rw [← hEq, hZG, show w - 1 / 2 + 1 / 2 = w by ring, h0, mul_zero]
  have := hZ'0 (w - 1 / 2) (by simp; linarith) hz
  simp at this
  linarith

/-- The wave's version is the instance `Λ = mellin (gx ψ)`; it agrees with the tree's `zeros_on_line_of_dedekindFactor`. -/
theorem wave_instance {ψ : ℂ → ℂ} (hF : DedekindFactor ψ) :
    (∀ w : ℂ, 1 / 2 < w.re → mellin (gx ψ) w = 0 → w.re = 1) :=
  zeros_on_line_of_divides ((dedekindFactor_iff ψ).1 hF)

/-- **Every number field gives one, with nothing assumed**: `Λ_F(w) = Z_F(w − ½)`, `Z_F` the tree's continuation of
`(u − 1) ζ_F(u)`, divides `ζ_F` (with `G = 1`), so its zeros right of `Re w = ½` are on `Re w = 1`. For `F` quadratic this
is the Euler product of degree two with `a_p = 1 + χ_F(p)` (the Euler factorisation is not proved here). -/
theorem dedekind_self (F : Type) [Field F] [NumberField F] :
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ (∀ u : ℂ, 1 < u.re → Z u = (u - 1) * NumberField.dedekindZeta F u) ∧
      DedekindDivides (fun w => Z (w - 1 / 2)) ∧ ∀ w : ℂ, 1 / 2 < w.re → Z (w - 1 / 2) = 0 → w.re = 1 := by
  obtain ⟨Z, hZ, hZζ, -⟩ := RH.AlpogePortErh.erh F
  have hD : DedekindDivides (fun w => Z (w - 1 / 2)) :=
    ⟨F, inferInstance, inferInstance, fun _ => 1, Z, differentiable_const _, hZ, hZζ, fun u => by simp⟩
  exact ⟨Z, hZ, hZζ, hD, zeros_on_line_of_divides hD⟩

/-- **A Satake pair on the unit circle is in the band**: `λ = √p · Re(α + β)` with `‖α‖ = ‖β‖ = 1` has `λ² ≤ 4p`. The
dihedral case `α = χ(𝔭)`, `β = χ(𝔭')` of a unitary Hecke character, and the inert case `λ = 0`. -/
theorem band_of_unit_pair {α β : ℂ} (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) {p : ℝ} (hp : 0 ≤ p) :
    Band (√p * (α + β).re) p := by
  have h1 : |(α + β).re| ≤ 2 := (abs_re_le_norm _).trans ((norm_add_le α β).trans (by rw [hα, hβ]; norm_num))
  have h2 : (α + β).re ^ 2 ≤ 4 := by
    have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    linarith
  unfold Band
  rw [mul_pow, Real.sq_sqrt hp]
  nlinarith

/-! ## (a′) Artin representations: the Frobenius eigenvalues are on the unit circle -/

open Alpoge.ArtinHolomorphy.ArtinLSeries NumberField IsDedekindDomain in
/-- **Every root of an Artin Euler factor has modulus one** (map item D3, unconditional): for a finite-dimensional complex
representation `ρ` of `Gal(L/K)` and an Euler factor `P(z) = det(1 − z ρ(σ)|_{V^{I}})` at a prime `v`, every root of `P` has
`‖z‖ = 1`: `σ` has finite order, so the eigenvalues of `ρ(σ)` are roots of unity. -/
theorem artin_euler_roots {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K)) (P : ℂ → ℂ) (hP : IsEulerFactor ρ v P)
    {z : ℂ} (hz : P z = 0) : ‖z‖ = 1 := by
  obtain ⟨Q, -, -, σ, -, A, hA, hPdet⟩ := hP
  rw [hPdet] at hz
  obtain ⟨x, hxk, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.bot_lt_ker_of_det_eq_zero hz).ne'
  have hxz : x = z • A x := by
    have := LinearMap.mem_ker.1 hxk
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero] at this
    exact this
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hxz
    exact hx0 hxz
  have hAx : A x = z⁻¹ • x := by
    conv_rhs => rw [hxz]
    rw [smul_smul, inv_mul_cancel₀ hz0, one_smul]
  have hpow : ∀ k : ℕ, ((A ^ k) x : V) = ρ (σ ^ k) x ∧ (A ^ k) x = z⁻¹ ^ k • x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · rw [pow_succ', Module.End.mul_apply, hA, ih.1, pow_succ', map_mul, Module.End.mul_apply]
      · rw [pow_succ', Module.End.mul_apply, ih.2, map_smul, hAx, smul_smul, pow_succ]
  obtain ⟨n, hn, hσn⟩ := (isOfFinOrder_of_finite σ).exists_pow_eq_one
  have h1 := hpow n
  rw [hσn, map_one, Module.End.one_apply] at h1
  have h2 : z⁻¹ ^ n • x = x := by
    apply Subtype.ext
    rw [← h1.2, h1.1]
  have h3 : z⁻¹ ^ n = 1 := by
    by_contra hc
    have : (z⁻¹ ^ n - 1) • x = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    exact hx0 ((smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc))
  have h4 : ‖z⁻¹‖ = 1 := norm_eq_one_of_pow_eq_one h3 hn.ne'
  rwa [norm_inv, inv_eq_one] at h4

open Alpoge.ArtinHolomorphy.ArtinLSeries NumberField IsDedekindDomain in
/-- **The local Riemann hypothesis of every Artin `L`-function**, at every prime and in every dimension: every zero `s` of
`P(N𝔭^{−s})` has `Re s = 0`. -/
theorem artin_local_rh {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (L ≃ₐ[K] L) V) (v : HeightOneSpectrum (𝓞 K)) (P : ℂ → ℂ) (hP : IsEulerFactor ρ v P)
    {N : ℝ} (hN : 1 < N) {s : ℂ} (hs : P ((N : ℂ) ^ (-s)) = 0) : s.re = 0 := by
  have h := artin_euler_roots ρ v P hP hs
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re] at h
  have hl := congrArg Real.log h
  rw [Real.log_rpow (by linarith), Real.log_one] at hl
  have hL : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  have := (mul_eq_zero.1 hl).resolve_right hL
  linarith

/-! ## (b) Eisenstein series -/

/-- The Hecke value at `p` of the Eisenstein series `E(·, ½ + it)` in the wave's normalisation: `2√p cos(t log p)`. -/
def eisVal (t p : ℝ) : ℝ := 2 * √p * Real.cos (t * Real.log p)

/-- `eisVal t p = p^{½+it} + p^{½−it}` (`RH.WalkAngle.tree_on_line`). -/
theorem eisVal_eq_line (t : ℝ) {p : ℝ} (hp : 0 < p) :
    ((eisVal t p : ℝ) : ℂ) = (p : ℂ) ^ ((1 / 2 : ℂ) + t * I) + (p : ℂ) ^ (1 - ((1 / 2 : ℂ) + t * I)) :=
  (RH.WalkAngle.tree_on_line p hp t).symm

/-- **The Eisenstein values are in the band**, at every `p > 0` and real `t`. -/
theorem eisenstein_band (t : ℝ) {p : ℝ} (hp : 0 < p) : Band (eisVal t p) p :=
  (band_iff_angle hp).2 ⟨t * Real.log p, rfl⟩

/-- **On the edge exactly when `cos²(t log p) = 1`.** -/
theorem eisenstein_edge_iff (t : ℝ) {p : ℝ} (hp : 0 < p) :
    eisVal t p ^ 2 = 4 * p ↔ Real.cos (t * Real.log p) ^ 2 = 1 := by
  unfold eisVal
  rw [mul_pow, mul_pow, Real.sq_sqrt hp.le]
  constructor
  · intro h; nlinarith
  · intro h; rw [h]; ring

/-- **The band at `p > 1` is exactly the Eisenstein values.** -/
theorem band_iff_eisenstein {l p : ℝ} (hp : 1 < p) : Band l p ↔ ∃ t : ℝ, l = eisVal t p := by
  have hp0 : 0 < p := by linarith
  have hL : 0 < Real.log p := Real.log_pos hp
  rw [band_iff_angle hp0]
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨θ / Real.log p, by unfold eisVal; rw [div_mul_cancel₀ _ hL.ne']⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t * Real.log p, rfl⟩

/-- **The Eisenstein `L`-function's zeros are on the centre line, by the tree's RH**: in the wave's variable `w` (centre line
`Re w = 1`), every zero of `ζ(w − ½ + it) ζ(w − ½ − it)` in the strip `½ < Re w < 3/2` has `Re w = 1`. -/
theorem eisenstein_zeros_on_line (t : ℝ) :
    ∀ w : ℂ, 1 / 2 < w.re → w.re < 3 / 2 →
      riemannZeta (w - 1 / 2 + t * I) * riemannZeta (w - 1 / 2 - t * I) = 0 → w.re = 1 := by
  intro w h1 h2 h0
  have key : ∀ u : ℂ, u.re = w.re - 1 / 2 → riemannZeta u = 0 → w.re = 1 := by
    intro u hu hz
    have hnt : ¬∃ n : ℕ, u = -2 * (n + 1) := by
      rintro ⟨n, rfl⟩
      have : (-2 * ((n : ℂ) + 1)).re < 0 := by simp; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      linarith
    have hne : u ≠ 1 := by rintro rfl; simp at hu; linarith
    have := RH.AlpogePortErh.riemann_hypothesis u hz hnt hne
    linarith
  rcases mul_eq_zero.1 h0 with h | h
  · exact key _ (by simp) h
  · exact key _ (by simp) h

end RH.WaveDoors

#print axioms RH.WaveDoors.zeros_on_line_of_divides
#print axioms RH.WaveDoors.wave_instance
#print axioms RH.WaveDoors.dedekind_self
#print axioms RH.WaveDoors.band_of_unit_pair
#print axioms RH.WaveDoors.artin_euler_roots
#print axioms RH.WaveDoors.artin_local_rh
#print axioms RH.WaveDoors.eisVal_eq_line
#print axioms RH.WaveDoors.eisenstein_band
#print axioms RH.WaveDoors.eisenstein_edge_iff
#print axioms RH.WaveDoors.band_iff_eisenstein
#print axioms RH.WaveDoors.eisenstein_zeros_on_line
