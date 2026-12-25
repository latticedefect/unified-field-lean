import Vendor.Whole.Dec25.NumberFieldAbc.Certificates
import OAI.NumberTheory.ABC.Effective.Criterion
import OAI.NumberTheory.ABC.Effective.Bounds

/-!
# One-target data over a number field

OpenAI's one-target criterion (`Effective.Criterion`, proved as `Effective.one_target`) rules out an `Example P K` over
any number field `K`: probes over `𝓞 K` at a target label and its cheap replacements, with a saving at the target,
congruences at the replacements, and polynomial certificates at every label for arbitrarily large characteristic.

`NFData P ε F` is that example minus the certificates, with the probes taken from a form over `𝓞 F` (`FormR`) at integer
labels, each row scaled by a nonzero constant (`rs`). Row scalings are free for certificates (`HasCert.diagonal`) and
give room at the several archimedean places of `F`.

* `WittLiftPrimes`: for every number field `F`, `s`, and finite set of nonzero integers of `F`, there are infinitely
  many primes `p` with a ring hom `𝓞 F →+* ZMod (p ^ s)` under which the set consists of units.
* `exampleOfData`: `NFData` and `WittLiftPrimes` give `Example P F` (certificates by `certificatesR`).
-/

set_option autoImplicit false

noncomputable section

open MvPolynomial Filter NumberField Real
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Rational OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Effective
open OAI.NumberTheory.Transcendence.PolyAction OAI.NumberTheory.Transcendence.Arith

namespace RH.NumberFieldAbc

/-- Degree-one primes of `F` whose completion is `ℤ_p`, avoiding a finite set: for every `s` there are infinitely many
primes `p` with a ring hom `𝓞 F →+* ZMod (p ^ s)` under which every element of `S` is a unit. -/
def WittLiftPrimes : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (S : Finset (𝓞 F)), (0 : 𝓞 F) ∉ S →
    ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (κ : 𝓞 F →+* ZMod (p ^ s)), ∀ x ∈ S, IsUnit (κ x)

/-- The Taylor order of the probe columns at the parameters `P` (OpenAI's `Param.J` at `ρ = 1/s³`). -/
def Jof (P : Params) : ℕ := ⌊1 / (P.s : ℝ) ^ 3 * P.T⌋₊

/-- One-target data over `F` from a form over `𝓞 F`, apart from certificates. -/
structure NFData (P : Params) (ε : ℝ) (F : Type) [Field F] [NumberField F] where
  /-- Integer coordinates (digits). -/
  σ : Type
  [σFin : Fintype σ]
  [σDec : DecidableEq σ]
  [σNe : Nonempty σ]
  /-- Exponent cutoff of the form. -/
  E : ℕ
  /-- The form over `𝓞 F`. -/
  G : FormR (𝓞 F) σ E
  /-- Row scalings. -/
  rs : G.Row ε P.T (Jof P) → 𝓞 F
  rs_ne : ∀ r, rs r ≠ 0
  /-- Integer labels: `none` the target, `some ℓ` its replacement at the auxiliary prime `ℓ`. -/
  z : P.Label → σ → ℤ
  label : ∀ i, G.IsLabel (z i)
  axis_bound : Fintype.card σ ≤ P.Q
  z_none (x : σ) : |(z none x : ℝ)| ≤ exp (2 * P.H / P.k)
  z_some (ℓ : P.primes) (x : σ) : |(z (some ℓ) x : ℝ)| ≤ exp (P.X ^ 5)
  z_congr (ℓ : P.primes) (x : σ) : (ℓ.val : ℤ) ^ P.s ∣ z none x - z (some ℓ) x
  row : log (Fintype.card (G.Row ε P.T (Jof P))) ≤ P.X ^ 5
  col : log (Fintype.card (Mon σ (Jof P))) ≤ P.X ^ 5
  aspect : log (Fintype.card (G.Row ε P.T (Jof P))) ≤
    P.σ.n + log (Fintype.card (Mon σ (Jof P)))
  /-- Size of every probe entry at every place. -/
  upper : ∀ (i : P.Label) (l : Fin 3) (v : Place F) (r : G.Row ε P.T (Jof P)) (c : Mon σ (Jof P)),
    v.abv (((Matrix.diagonal rs * G.S ε P.T (Jof P) (z i) l) r c : 𝓞 F) : F) ≤
      exp (Gauge.arch v (3 * P.height i))
  /-- The saving at the target: OpenAI's `LooseProbeData.Saves` at `none`. -/
  saving : ∃ f : Place F → ℝ, Gauge.Light f ∧ Gauge.mean f ≤ -P.σ.zeta * P.height none ∧
    ∀ v : Place F, ∃ l : Fin 3, ∀ r c,
      v.abv (((Matrix.diagonal rs * G.S ε P.T (Jof P) (z none) l) r c : 𝓞 F) : F) ≤ exp (f v)

attribute [instance] NFData.σFin NFData.σDec NFData.σNe

/-! ## Parameter facts -/

variable (P : Params)

theorem k_cube_le_T : (P.k : ℝ) ^ 3 ≤ P.T := by
  have h3 : (P.k : ℝ) ^ 3 ≤ P.X :=
    (pow_le_pow_right₀ P.one_le_k (by norm_num : 3 ≤ 10000)).trans P.k_pow_le
  exact ((h3.trans P.X_le_H).trans (le_self_pow₀ P.one_le_H (by norm_num : 3 ≠ 0))).trans
    (P.q_lo.trans P.T_lo)

theorem Q_le_T : P.Q ≤ P.T := by
  have := k_cube_le_T P
  unfold Params.Q
  exact_mod_cast this

theorem length_le_T : P.s ^ 6 + 2 ≤ P.T := by
  have hs6 : (P.s : ℝ) ^ 6 ≤ P.k :=
    (pow_le_pow_right₀ P.one_le_s (by norm_num : 6 ≤ 300)).trans P.s_pow
  have hk2 : (2 : ℝ) ≤ P.k := ((by norm_num : (2 : ℝ) ≤ 10 ^ 10).trans P.s_lo).trans P.s_le_k
  have hkk : (P.k : ℝ) + P.k ≤ P.k ^ 3 := by
    calc (P.k : ℝ) + P.k = 2 * P.k := by ring
      _ ≤ P.k * P.k := mul_le_mul_of_nonneg_right hk2 (by linarith)
      _ = P.k ^ 2 := by ring
      _ ≤ P.k ^ 3 := pow_le_pow_right₀ P.one_le_k (by norm_num)
  have : ((P.s ^ 6 + 2 : ℕ) : ℝ) ≤ P.T := by
    push_cast
    linarith [k_cube_le_T P]
  exact_mod_cast this

theorem three_le_s : 3 ≤ P.s := by
  have : (3 : ℝ) ≤ P.s := (by norm_num : (3 : ℝ) ≤ 10 ^ 10).trans P.s_lo
  exact_mod_cast this


/-! ## From data to an example -/

theorem diagonal_S_apply {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type} [CommRing R] {E : ℕ}
    (G : FormR R σ E) (ε : ℝ) (T J : ℕ) (rs : G.Row ε T J → R) (z : σ → ℤ) (l : Fin 3)
    (r : G.Row ε T J) (c : Mon σ J) :
    (Matrix.diagonal rs * G.S ε T J z l) r c = rs r * G.S ε T J z l r c :=
  Matrix.diagonal_mul _ _ _ _

/-- `NFData` and `WittLiftPrimes` give OpenAI's one-target example over `F`. -/
theorem exampleOfData (line : Line.Nonvanishing) (hW : WittLiftPrimes) {P : Params} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 100) (hεs : 40 ≤ ε * Real.log P.s)
    {F : Type} [Field F] [NumberField F] (D : NFData P ε F) : Nonempty (Example P F) := by
  classical
  let J := Jof P
  let M : P.Label → Fin 3 → Matrix (D.G.Row ε P.T J) (Mon D.σ J) (𝓞 F) :=
    fun i l => Matrix.diagonal D.rs * D.G.S ε P.T J (D.z i) l
  let d : LooseProbeData F P.σ P.Label :=
    { Row := D.G.Row ε P.T J
      Col := Mon D.σ J
      Alt := Fin 3
      rowDec := inferInstance
      first := 0
      another := ⟨1, by decide⟩
      halt := le_trans (by norm_num) P.σ.hS
      h := P.height
      h_pos := P.height_pos
      probe := M
      upper := D.upper
      disjoint := by
        intro i l hl r c h c'
        change (Matrix.diagonal D.rs * D.G.S ε P.T J (D.z i) l) r c' = 0
        change (Matrix.diagonal D.rs * D.G.S ε P.T J (D.z i) 0) r c ≠ 0 at h
        rw [diagonal_S_apply] at h ⊢
        have hr : r.1 = 0 := by
          by_contra hr
          exact h (by rw [D.G.S_eq_zero ε P.T J (D.z i) hr, mul_zero])
        rw [D.G.S_eq_zero ε P.T J (D.z i) (fun h' => hl (h'.symm.trans hr)), mul_zero]
      aspect := D.aspect }
  have ctl : Controlled P d := by
    refine ⟨rfl, D.row, D.col, D.saving, fun ℓ l r c => ?_⟩
    change (ℓ.val : 𝓞 F) ∣ (Matrix.diagonal D.rs * D.G.S ε P.T J (D.z none) l) r c -
      (Matrix.diagonal D.rs * D.G.S ε P.T J (D.z (some ℓ)) l) r c
    rw [diagonal_S_apply, diagonal_S_apply, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    have hs : P.s ≠ 0 := NeZero.ne P.s
    have h := D.G.S_sub_dvd ε P.T J (m := (ℓ.val : ℤ))
      (fun j => (dvd_pow_self _ hs).trans (D.z_congr ℓ j)) l r c
    rwa [Int.cast_natCast] at h
  -- The finite set of elements that must stay units.
  let S0 : Finset (𝓞 F) :=
    (Finset.univ.image fun q : P.Label × Fin 3 => D.G.val (D.z q.1) q.2) ∪
      Finset.univ.image D.rs
  have h0 : (0 : 𝓞 F) ∉ S0 := by
    simp only [S0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    exact ⟨fun q hq => (D.label q.1).2 q.2 hq, fun r hr => D.rs_ne r hr⟩
  have hprimes := hW F P.s S0 h0
  have hcert := certificatesR line (three_le_s P) hε0 hε1 hεs D.G D.z (fun i => (D.label i).1) P.T
    (length_le_T P) (D.axis_bound.trans (Q_le_T P))
  refine ⟨Example.mk d ctl D.σ D.axis_bound D.z D.z_none D.z_some D.z_congr ?_⟩
  refine (hprimes.and_eventually hcert).mono ?_
  rintro p ⟨⟨hp, κ, hκ⟩, hc⟩
  let ψ : 𝓞 F →+* W p P.s (ZMod p) := (zmodEquivW p P.s).toRingHom.comp κ
  let red : 𝓞 F →+* ZMod p := W.base.comp ψ
  have hunit : ∀ x ∈ S0, red x ≠ 0 := by
    intro x hx
    exact ((hκ x hx).map ((W.base.comp (zmodEquivW p P.s).toRingHom))).ne_zero
  have hne : ∀ i ℓ, W.base (ψ (D.G.val (D.z i) ℓ)) ≠ 0 := fun i ℓ =>
    hunit _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, ℓ), Finset.mem_univ _, rfl⟩))
  refine ⟨hp, red, fun target => ?_⟩
  have hct := HasCert.diagonal (fun r => red (D.rs r))
    (fun r => hunit _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩)))
    (hc ψ hne target)
  have hmap : ∀ i l, (d.probe i l).map red =
      Matrix.diagonal (fun r => red (D.rs r)) * (D.G.S ε P.T J (D.z i) l).map red := by
    intro i l
    change (Matrix.diagonal D.rs * D.G.S ε P.T J (D.z i) l).map red = _
    rw [Matrix.map_mul, Matrix.diagonal_map (map_zero _)]
  have hdeg : P.σ.Cstar * P.T * (p : ℝ) ^ (P.s - 1) =
      (P.s : ℝ) ^ 2 * (P.T * (p : ℝ) ^ (P.s - 1)) := by
    change P.σ.S ^ 2 * P.T * (p : ℝ) ^ (P.s - 1) = _
    change (P.s : ℝ) ^ 2 * P.T * (p : ℝ) ^ (P.s - 1) = _
    ring
  have hrad : P.σ.rho * P.T * (p : ℝ) ^ (P.s - 1) =
      1 / (P.s : ℝ) ^ 3 * (P.T * (p : ℝ) ^ (P.s - 1)) := by
    change 1 / P.σ.S ^ 3 * P.T * (p : ℝ) ^ (P.s - 1) = _
    change 1 / (P.s : ℝ) ^ 3 * P.T * (p : ℝ) ^ (P.s - 1) = _
    ring
  rw [hdeg, hrad]
  simp only [hmap]
  exact hct

end RH.NumberFieldAbc
