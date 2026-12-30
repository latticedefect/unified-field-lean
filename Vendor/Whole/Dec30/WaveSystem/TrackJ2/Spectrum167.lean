import Vendor.Whole.Dec30.WaveSystem.TrackJ2.Cert167
import Vendor.Whole.Dec30.OpenEnd.Resonances167

/-!
# Wave system, Track J2, module 7: the Lax–Phillips theorem for the 167 network with Serre's ray attached

Tom, 2026-12-30: "shouldnl't we chase lax philips more", "Deploy the cusp forms and the graph with a cusp".

## Hits used

* `OpenEnd/At167.lean`: **`B`** (`B₂(167)` over `ℂ`), **`photon`** (`D(1/√2) = 0` at `E = 3`: the vacuum stays bound),
  **`golden_dark`** (the golden wave never leaks at a flip-fixed class), **`fixed_loops`** (the flip fixes `0, 12, 14`),
  `sqrt2_sq`, `sqrt2_ne`.
* `OpenEnd/Echo.lean`: **`ihara_form`** (`uⁿ D(tu) = D_op(u)`), **`inv_eq_conj`**, `Dop`.
* `OpenEnd/Resonances167.lean`: **`resonance_secular`**, **`QC_mul_PC`**, **`B_diag`**, `lamC`, `PC`, `QC`, **`Pc_eq`**,
  **`cusp_ramanujan`** (every non-photon mode has `|λ| ≤ 2√2`); `weight_eq` (the weights `PC 12 i · QC i 12 = U_{12,i}²`).
* `Vendor/Nov01/Ramanujan167.lean`: **`ihara_root_on_circle_vendored`** (`λ² ≤ 8`, `2u² − λu + 1 = 0` ⇒ `|u|² = ½`).
* Modules 5–6: **`netSpectrum`**, `netModel_isEigenZ_zero`, `netModel_K_ne_bot`, **`resonance_of_isEigenZ`**,
  **`isEigenZ_of_resonance`**, `eval_Pz`, `eval_Ps`, `Pz_ne_zero`, `Ps_ne_zero`, **`Dop_one_ne_zero`**; module 4:
  **`constraint_of_pole`**, **`not_isEigenZ_of_pole`**, `rootMultiplicity_neg_eq`; module 2: `geo`, `geo_neg`, `pair`.

## The cell

The opened cell is **`c = 12`**, the class with two loops (`At167.loops`); one loop is opened into the ray, one stays. The general
statements (`modularSpectrum_167`, `isEigenZ_zero_167`, the resonance forms, `photon_root_167`) hold at every cell; the photon's
pole (which needs `D_op(1) ≠ 0`, the certificate of module 6), the golden points (which need a flip-fixed cell) and the secular
link are stated at `12`.

## The surface and the graph, side by side

| | modular surface (`WaveSystem/ModularSpectrum.lean`, Tracks H1, H2) | 167 network with a cusp (here) |
|---|---|---|
| system | `surface : LaxPhillips En`, continuous time | `model167 12 : LaxPhillipsZ Mom`, discrete time (`Mom = ℓ²(ℤ)`, the ray's profiles) |
| test | `TrackH1.isEigen_iff_orth`: `IsEigen μ ↔ Re μ < 0 ∧ resL(½ − μ̄) ⊥ scat(L²(−∞,0] ∩ expLᗮ)` | `isEigenZ_iff_pair`: `IsEigenZ λ ↔ |λ| < 1 ∧ e_λ ⊥ D₋` |
| `K` condition | `TrackH2.orth_iff_phiT_eq_zero`: `φ(s₀) = 0`, `Re s₀ > ½` | `geo_mem_K_iff`: `S(λ̄) = 0` (order `> 0`), `|λ̄| < 1` |
| theorem | `surface_isEigen_iff_zeta`: `IsEigen μ ↔ ∃ ρ, ζ(ρ) = 0 ∧ 0 < Re ρ < 1 ∧ μ = ρ/2 − ½` | **`modularSpectrum_167`**: `IsEigenZ λ ↔ |λ| < 1 ∧ ord_{λ̄} Pz < ord_{λ̄} Ps` (a zero of the echo `S = −Ps/Pz` in the disc); **`modularSpectrum_167_resonances`**: for `λ ≠ 0` with no bound state at `λ̄`, `IsEigenZ λ ↔ ∃ u, D_op(u) = 0 ∧ 1/√2 < |u| ∧ λ = conj(1/(√2 u))` |
| scattering | `φ(s) = Λ(2s − 1)/Λ(2s)`, `|φ| = 1` on `Re s = ½` | the echo `S(z) = −D(z⁻¹)/D(z)` (`echo_model`), `|S| = 1` on `|z| = 1` (`At167.unit`) |
| the pole | `s = 1`, the constant (residue `3/π`); `inner_expL_scat_gT`: never an eigenvalue | `z = 1/√2`, the photon at `E = 3` (`photon_pole_167`); **`photon_not_eigen_167`** |
| one constraint | `∫ g(u) e^{u/2} du = 0` (`inData_mem_Dm_iff`) | **`photon_constraint_167`**: `⟪e_{1/√2}, g⟫ = Σ_j 2^{−j/2} g(−1−j) = 0`, the photon's profile `t^{−k}` on the ray |
| cusp forms | not in `En` | the golden pair: common zeros of `Pz` and `Ps` on `|z| = 1` (**`golden_points_167`**), never an eigenvalue |
| resonances | `ρ/2 − ½`, decaying like `e^{−τ/4}` | `λ = 1/conj(z_r)`, `z_r = √2 u_r`, each solving the secular equation (**`secular_of_isEigenZ_167`**); `λ = 0` from the matched junction (`isEigenZ_zero_167`) |

## Counts (Sage, not Lean)

At `c = 12`: `D_op` has degree `29` (leading coefficient `−2¹⁴`) and factors over `ℚ` as `(u − ½)·(4u⁴ + 2u³ + 3u² + u + 1)·R₂₄(u)`:
the photon, the golden quartic (four roots on `|z| = 1`), and `24` resonances, all with `|z_r| > 1`. The photon is the only bound
state. So **`dim K = 25`** (the `24` resonances and the one at infinity) `= 2·15 − 1 − 4`; the same `25` at the cells `0` and `14`
(degrees `24`, `25`; `6` and `5` resonances at infinity). The largest `|λ|` at `12` is `0.99986`. These counts are computed, not
proved: they need root location for a degree-`29` polynomial.

## The physical space: what is missing

The target "ℓ²(cells) ⊕ ℓ²(ray) with a unitary wave evolution" is not built, and cannot be as stated. On
`ℓ²(cells, mass) ⊕ ℓ²(ray)` the discrete wave evolution `W(a, b) = (Ĥa − b, a)` keeps the energy form
`‖a‖² + ‖b‖² − Re⟪Ĥa, b⟫`, which is positive only where `|E| < 2t`. The photon sits at `E = 3 > 2√2`, so `W` has the growing mode
`√2^τ` and is not unitary in any Hilbert norm, just as the constant mode grows like `e^{t/2}` on the surface. That is why Track G2
built `surface` on `En`, the spectral space of the continuous spectrum. The model here (the ray's translation representation) is
its counterpart. Three pieces are missing for a physical realisation: (1) the energy-positive complement of the photon's
two-plane, (2) the fact that the photon is the only bound state (Sage only), (3) completeness of the scattering states (the
translation representation as a unitary onto `ℓ²(ℤ)`, a Kato–Birman step not in the tree).

What is not here: the count `dim K = 25` as a theorem; the physical cells ⊕ ray system.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackJ2

open Polynomial Matrix
open scoped InnerProductSpace ComplexConjugate
open RH.GravityLaw.ManyPoints (Mom)
open RH.OpenEnd.Resonances (PC QC lamC)

local notation "t₂" => ((√2 : ℝ) : ℂ)

/-- **The 167 network opened at the cell `c` into Serre's ray**, as a discrete-time Lax–Phillips system. -/
def model167 (c : Fin 15) : LaxPhillipsZ Mom := netModel RH.OpenEnd.At167.B c t₂

theorem t2_ne : t₂ ≠ 0 := RH.OpenEnd.At167.sqrt2_ne

theorem t2_sq : t₂ ^ 2 = 2 := RH.OpenEnd.At167.sqrt2_sq

theorem norm_t2 : ‖t₂‖ = √2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]

theorem conj_t2 : conj t₂ = t₂ := Complex.conj_ofReal _

theorem one_lt_sqrt_two : (1 : ℝ) < √2 := by
  rw [show (1 : ℝ) = √1 by simp]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem norm_t2_inv_lt : ‖t₂⁻¹‖ < 1 := by
  rw [norm_inv, norm_t2]
  exact inv_lt_one_of_one_lt₀ one_lt_sqrt_two

/-! ## The theorem -/

/-- **The Lax–Phillips theorem for the 167 network with a cusp**: `λ` is an eigenvalue of the compressed wave operator exactly
when `|λ| < 1` and the echo `S = −Ps/Pz` of the network opened at `c` has a zero at `λ̄`. -/
theorem modularSpectrum_167 (c : Fin 15) (lam : ℂ) : (model167 c).IsEigenZ lam ↔
    ‖lam‖ < 1 ∧ rootMultiplicity (conj lam) (Pz RH.OpenEnd.At167.B c t₂) <
      rootMultiplicity (conj lam) (Ps RH.OpenEnd.At167.B c t₂) :=
  netSpectrum _ _ _ lam

/-- `λ = 0` is an eigenvalue: the matched junction puts one resonance at infinity. -/
theorem isEigenZ_zero_167 (c : Fin 15) : (model167 c).IsEigenZ 0 := netModel_isEigenZ_zero _ _ _

/-- **`K ≠ 0`** at every cell. -/
theorem K_ne_bot_167 (c : Fin 15) : (model167 c).K ≠ ⊥ := netModel_K_ne_bot _ _ _

/-- **A nonzero eigenvalue is a resonance**: `u = 1/(√2 λ̄)` is a root of `D_op`, outside the Ramanujan circle `|u| = 1/√2`. -/
theorem resonance_of_isEigenZ_167 {c : Fin 15} {lam : ℂ} (h : (model167 c).IsEigenZ lam) (h0 : lam ≠ 0) :
    RH.OpenEnd.Dop RH.OpenEnd.At167.B c 2 (t₂⁻¹ * (conj lam)⁻¹) = 0 ∧ 1 / √2 < ‖t₂⁻¹ * (conj lam)⁻¹‖ := by
  have := resonance_of_isEigenZ RH.OpenEnd.At167.B c t₂ t2_ne h h0
  rwa [t2_sq, norm_t2] at this

/-- **A resonance is an eigenvalue**, when no bound state sits at its mirror point `1/(2u)`. -/
theorem isEigenZ_of_resonance_167 {c : Fin 15} {u : ℂ} (hu : RH.OpenEnd.Dop RH.OpenEnd.At167.B c 2 u = 0)
    (hout : 1 / √2 < ‖u‖) (hmirror : RH.OpenEnd.Dop RH.OpenEnd.At167.B c 2 (1 / (2 * u)) ≠ 0) :
    (model167 c).IsEigenZ (conj (1 / (t₂ * u))) :=
  isEigenZ_of_resonance RH.OpenEnd.At167.B c t₂ t2_ne (by rwa [t2_sq]) (by rwa [norm_t2]) (by rwa [t2_sq])

/-- **The resonance form** (the shape of `surface_isEigen_iff_zeta`): for `λ ≠ 0` with no bound state at `z = λ̄`, `λ` is an
eigenvalue exactly when `λ = conj(1/(√2 u))` for a root `u` of the opened determinant outside the circle `|u| = 1/√2`. -/
theorem modularSpectrum_167_resonances (c : Fin 15) {lam : ℂ} (h0 : lam ≠ 0)
    (hbound : RH.OpenEnd.Dop RH.OpenEnd.At167.B c 2 (t₂⁻¹ * conj lam) ≠ 0) :
    (model167 c).IsEigenZ lam ↔
      ∃ u : ℂ, RH.OpenEnd.Dop RH.OpenEnd.At167.B c 2 u = 0 ∧ 1 / √2 < ‖u‖ ∧ lam = conj (1 / (t₂ * u)) := by
  have hw : conj lam ≠ 0 := by rwa [Ne, map_eq_zero]
  constructor
  · intro h
    obtain ⟨hD, hout⟩ := resonance_of_isEigenZ_167 h h0
    refine ⟨_, hD, hout, ?_⟩
    have e : 1 / (t₂ * (t₂⁻¹ * (conj lam)⁻¹)) = conj lam := by field_simp
    rw [e, Complex.conj_conj]
  · rintro ⟨u, hu, hout, rfl⟩
    have hu0 : u ≠ 0 := by rintro rfl; rw [norm_zero] at hout; exact absurd hout (not_lt.2 (by positivity))
    refine isEigenZ_of_resonance_167 hu hout ?_
    have e : t₂⁻¹ * conj (conj (1 / (t₂ * u))) = 1 / (2 * u) := by
      rw [Complex.conj_conj, ← t2_sq]
      field_simp
    rwa [e] at hbound

/-! ## The photon: the one pole, removed by one constraint -/

/-- **The vacuum's bound state is a root of the opened determinant**: `D_op(½) = 0` at every cell (`At167.photon` through
`ihara_form`). -/
theorem photon_root_167 (c : Fin 15) : RH.OpenEnd.Dop RH.OpenEnd.At167.B c (t₂ ^ 2) (1 / 2) = 0 := by
  have h := RH.OpenEnd.ihara_form RH.OpenEnd.At167.B c t2_ne (by norm_num : (1 / 2 : ℂ) ≠ 0)
  have e1 : t₂ * (1 / 2) = t₂⁻¹ := by
    field_simp
    linear_combination t2_sq
  have e2 : t₂ * (t₂⁻¹ + t₂⁻¹⁻¹) = 2 + 1 := by
    rw [inv_inv, mul_add, mul_inv_cancel₀ t2_ne, ← sq, t2_sq]
    ring
  rw [e1, e2, (RH.OpenEnd.At167.photon c).2, mul_zero] at h
  exact h.symm

/-- In the echo's variable: `Pz(1/√2) = 0`. -/
theorem photon_Pz_167 (c : Fin 15) : eval t₂⁻¹ (Pz RH.OpenEnd.At167.B c t₂) = 0 := by
  have e : t₂⁻¹ * t₂⁻¹ = 1 / 2 := by rw [← mul_inv, ← sq, t2_sq, one_div]
  rw [eval_Pz, e]
  exact photon_root_167 c

/-- `Ps(1/√2) ≠ 0` at the cell `12`: the photon's pole is not cancelled (`D_op(1) ≠ 0`, module 6). -/
theorem photon_Ps_ne_12 : eval t₂⁻¹ (Ps RH.OpenEnd.At167.B 12 t₂) ≠ 0 := by
  rw [eval_Ps _ _ _ (inv_ne_zero t2_ne), inv_inv, eval_Pz, inv_mul_cancel₀ t2_ne]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero t2_ne)) Dop_one_ne_zero

theorem conj_t2_inv : conj t₂⁻¹ = t₂⁻¹ := by rw [map_inv₀, conj_t2]

/-- **The photon is a pole of the echo** at `z = 1/√2`, in the disc. -/
theorem photon_pole_167 : rootMultiplicity (conj t₂⁻¹) (-Ps RH.OpenEnd.At167.B 12 t₂) <
    rootMultiplicity (conj t₂⁻¹) (Pz RH.OpenEnd.At167.B 12 t₂) := by
  rw [conj_t2_inv, rootMultiplicity_neg_eq, rootMultiplicity_eq_zero (fun h => photon_Ps_ne_12 h)]
  exact (rootMultiplicity_pos (Pz_ne_zero _ _ _)).2 (photon_Pz_167 12)

/-- **The bound state is never an eigenvalue** (the residue survives, as `inner_expL_scat_gT` at `s = 1` on the surface). -/
theorem photon_not_eigen_167 : ¬ (model167 12).IsEigenZ t₂⁻¹ :=
  not_isEigenZ_of_pole (neg_ne_zero.2 (Ps_ne_zero _ _ _)) (Pz_ne_zero _ _ _) photon_pole_167

/-- **The one constraint**: every incoming profile `g` whose echo `f` is incoming satisfies `⟪e_{1/√2}, g⟫ = 0`, where
`e_{1/√2}(−1−j) = (1/√2)ʲ` is the photon's profile along the ray (`photon_profile`). -/
theorem photon_constraint_167 {f g : Mom} (hf : f ∈ Hin) (hg : g ∈ Hin)
    (hfg : opP (Pz RH.OpenEnd.At167.B 12 t₂) f = opP (-Ps RH.OpenEnd.At167.B 12 t₂) g) :
    pair norm_t2_inv_lt g = 0 :=
  constraint_of_pole (neg_ne_zero.2 (Ps_ne_zero _ _ _)) norm_t2_inv_lt photon_pole_167 hf hg hfg

/-- The constraint's profile is the photon on the ray: `(1/√2)ʲ` at the site `−1 − j`. -/
theorem photon_profile (j : ℕ) : geo t₂⁻¹ norm_t2_inv_lt (-1 - j) = t₂⁻¹ ^ j := geo_neg _ j

/-! ## The golden pair: the cusp forms of the graph -/

/-- **The golden energies are roots of the opened determinant at the cell `12`**: for `x² = x + 1` and `2u² + xu + 1 = 0`,
`D_op(u) = 0` (`At167.golden_dark` through `ihara_form`). -/
theorem golden_root_167 {x : ℝ} (hx : x ^ 2 = x + 1) {u : ℂ} (hu : 2 * u ^ 2 + x * u + 1 = 0) :
    RH.OpenEnd.Dop RH.OpenEnd.At167.B 12 (t₂ ^ 2) u = 0 := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hfix := RH.OpenEnd.At167.fixed_loops.2.1
  have hxC : (x : ℂ) ^ 2 = x + 1 := by exact_mod_cast hx
  have h := RH.OpenEnd.ihara_form RH.OpenEnd.At167.B 12 t2_ne hu0
  have hE : t₂ * (t₂ * u + (t₂ * u)⁻¹) = -(x : ℂ) := by
    rw [mul_add, ← mul_assoc, ← sq, t2_sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ t2_ne, one_mul]
    field_simp
    linear_combination hu
  rw [hE, (RH.OpenEnd.At167.golden_dark hxC hfix t₂ 0 (t₂ * u)).2, mul_zero] at h
  exact h.symm

theorem golden_norm {x : ℝ} (hx : x ^ 2 = x + 1) {u : ℂ} (hu : 2 * u ^ 2 + x * u + 1 = 0) : ‖t₂ * u‖ = 1 := by
  have h8 : (-x) ^ 2 ≤ 8 := by nlinarith
  have hn := RH.Thesis.Ramanujan167.ihara_root_on_circle_vendored (-x) h8 u (by push_cast; linear_combination hu)
  have h1 : ‖t₂ * u‖ ^ 2 = 1 := by
    rw [norm_mul, mul_pow, norm_t2, Real.sq_sqrt (by norm_num), ← Complex.normSq_eq_norm_sq, hn]
    norm_num
  nlinarith [norm_nonneg (t₂ * u)]

/-- **The golden pair lives on the unit circle and cancels in the echo**: at `z = √2 u` both `Pz` and `Ps` vanish and `|z| = 1`.
These are the graph's cusp forms: closed modes the opened cell never sees, embedded in the band, absent from the scattering. -/
theorem golden_points_167 {x : ℝ} (hx : x ^ 2 = x + 1) {u : ℂ} (hu : 2 * u ^ 2 + x * u + 1 = 0) :
    ‖t₂ * u‖ = 1 ∧ eval (t₂ * u) (Pz RH.OpenEnd.At167.B 12 t₂) = 0 ∧
      eval (t₂ * u) (Ps RH.OpenEnd.At167.B 12 t₂) = 0 := by
  have hn := golden_norm hx hu
  have hz0 : t₂ * u ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact zero_ne_one hn
  have hu' : 2 * conj u ^ 2 + x * conj u + 1 = 0 := by
    have := congrArg (starRingEnd ℂ) hu
    simpa [map_add, map_mul, map_pow, map_ofNat, Complex.conj_ofReal] using this
  refine ⟨hn, ?_, ?_⟩
  · rw [eval_Pz, ← mul_assoc, inv_mul_cancel₀ t2_ne, one_mul]
    exact golden_root_167 hx hu
  · rw [eval_Ps _ _ _ hz0, eval_Pz, RH.OpenEnd.inv_eq_conj hn, map_mul, conj_t2, ← mul_assoc, inv_mul_cancel₀ t2_ne,
      one_mul, golden_root_167 hx hu', mul_zero]

/-- **The golden pair is never an eigenvalue.** -/
theorem golden_not_eigen_167 {x : ℝ} (hx : x ^ 2 = x + 1) {u : ℂ} (hu : 2 * u ^ 2 + x * u + 1 = 0) {lam : ℂ}
    (hl : conj lam = t₂ * u) : ¬ (model167 12).IsEigenZ lam := by
  rw [modularSpectrum_167]
  rintro ⟨h, -⟩
  have h1 : ‖lam‖ = 1 := by rw [← Complex.norm_conj, hl, golden_norm hx hu]
  linarith

/-! ## The resonances solve the secular equation -/

/-- **Every nonzero eigenvalue solves the secular equation** at `u = 1/(√2 λ̄)`:
`1 + (u − 2u²) Σ_i PC_{12,i} QC_{i,12}/(1 + 2u² − uλ_i) = 0`, the weights being `U_{12,i}²` (`weight_eq`): the resonances are the
roots of one Stieltjes function of the spectral measure at the opened cell (`resonance_secular`). -/
theorem secular_of_isEigenZ_167 {lam : ℂ} (h : (model167 12).IsEigenZ lam) (h0 : lam ≠ 0) :
    1 + (t₂⁻¹ * (conj lam)⁻¹ - 2 * (t₂⁻¹ * (conj lam)⁻¹) ^ 2) *
      ∑ i, PC 12 i * QC i 12 / (1 + 2 * (t₂⁻¹ * (conj lam)⁻¹) ^ 2 - (t₂⁻¹ * (conj lam)⁻¹) * lamC i) = 0 := by
  obtain ⟨hD, hout⟩ := resonance_of_isEigenZ_167 h h0
  set u := t₂⁻¹ * (conj lam)⁻¹ with hu
  have hns : 1 / 2 < Complex.normSq u := by
    rw [Complex.normSq_eq_norm_sq]
    have h1 : (1 / √2) ^ 2 = (1 : ℝ) / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← h1]
    exact pow_lt_pow_left₀ hout (by positivity) two_ne_zero
  have hD1 : RH.OpenEnd.Dop RH.OpenEnd.At167.B 12 2 1 ≠ 0 := by
    have := Dop_one_ne_zero
    rwa [t2_sq] at this
  have hd : ∀ i, 1 + 2 * u ^ 2 - u * lamC i ≠ 0 := by
    intro i hi
    simp only [lamC] at hi
    by_cases h3 : RH.GapSurvival.spec167 i = 3
    · rw [h3] at hi
      have hf : (1 - u) * (1 - 2 * u) = 0 := by push_cast at hi; linear_combination hi
      rcases mul_eq_zero.1 hf with h1 | h1
      · have hu1 : u = 1 := by linear_combination -h1
        rw [hu1] at hD
        exact hD1 hD
      · have hu2 : u = 1 / 2 := by linear_combination -h1 / 2
        rw [hu2] at hns
        norm_num [Complex.normSq_apply] at hns
    · have hb := RH.OpenEnd.Resonances.cusp_ramanujan i h3
      have h8 : RH.GapSurvival.spec167 i ^ 2 ≤ 8 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hb 2
        rwa [sq_abs, mul_pow, Real.sq_sqrt (by norm_num), show (2 : ℝ) ^ 2 * 2 = 8 by norm_num] at this
      have := RH.Thesis.Ramanujan167.ihara_root_on_circle_vendored _ h8 u (by linear_combination hi)
      linarith
  have h0' : ((1 + 2 * u ^ 2) • (1 : Matrix (Fin 15) (Fin 15) ℂ) - u • RH.OpenEnd.At167.B +
      (u - 2 * u ^ 2) • RH.OpenEnd.Resonances.Pc 12).det = 0 := by
    rw [RH.OpenEnd.Resonances.Pc_eq]
    exact hD
  exact RH.OpenEnd.Resonances.resonance_secular RH.OpenEnd.Resonances.QC_mul_PC RH.OpenEnd.Resonances.B_diag 12 2 u hd h0'

end RH.WaveSystem.TrackJ2
