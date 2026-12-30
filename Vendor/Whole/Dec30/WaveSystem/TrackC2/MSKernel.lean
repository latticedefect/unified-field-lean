import Vendor.Whole.Dec30.WaveSystem.TrackC2.EisWave
import Definitions.Def_RH_Rung_EisensteinRung

/-!
# The Wronskian of the Eisenstein constant terms is the Maass–Selberg kernel

Track C2 of the wave system, layer L2b. Pure algebra in the powers `T^s`, `T^{t̄}`.

**Tree hits used by name.**

| file | name | statement |
|---|---|---|
| `Definitions/Def_RH_Rung_EisensteinRung.lean` | `RH.EisensteinRung.msKernel` | `(T^{s+t̄−1} − φ(s)φ̄(t)T^{1−s−t̄})/(s+t̄−1) + (φ̄(t)T^{s−t̄} − φ(s)T^{t̄−s})/(s−t̄)` |
| `Definitions/Def_RH_Triangle_TriangleGeometricScattering.lean` | `RH.TriangleGeometric.Scattering.phi` | `Λ(2s−1)/Λ(2s)`, definitionally `RH.Paths.Scattering.phi` |
| `TrackC2/CuspTerms.lean`, `TrackC2/EisWave.lean` | `wr`, `ctE`, `ctE'` | the Wronskian, `y^s + φ y^{1−s}` and its derivative |

**Here.** `conj_cpow_ofReal`: `conj (T^n) = T^{n̄}` for `T > 0`. **`wr_ctE`**: for `T > 0`, `s ≠ t̄`, `s + t̄ ≠ 1`,
`−½ (a′ b̄ − a b̄′)(T) = (s(1 − s) − conj(t(1 − t))) · ½ msKernel T s t` with `a = ctE s`, `b = ctE t`.

**What is not here.** The inner product (`Realisation.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackC2

open Complex
open scoped ComplexConjugate

theorem conj_cpow_ofReal {T : ℝ} (hT : 0 < T) (n : ℂ) : conj ((T : ℂ) ^ n) = (T : ℂ) ^ conj n := by
  have harg : (T : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hT.le]; exact Real.pi_ne_zero.symm
  rw [Complex.cpow_conj _ _ harg, Complex.conj_ofReal]

theorem phi_eq (s : ℂ) : RH.TriangleGeometric.Scattering.phi s = RH.Paths.Scattering.phi s := rfl

/-- **The Wronskian of the constant terms is the Maass–Selberg kernel.** -/
theorem wr_ctE {s t : ℂ} {T : ℝ} (hT : 0 < T) (h1 : s - conj t ≠ 0) (h2 : s + conj t - 1 ≠ 0) :
    -(1 / 2) * wr (ctE s) (ctE' s) (ctE t) (ctE' t) T =
      (s * (1 - s) - conj (t * (1 - t))) * ((1 / 2) * RH.EisensteinRung.msKernel T s t) := by
  have hτ0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  obtain ⟨u, hu⟩ : ∃ u : ℂ, (T : ℂ) ^ s = u := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℂ, (T : ℂ) ^ conj t = v := ⟨_, rfl⟩
  have hu0 : u ≠ 0 := by rw [← hu, Ne, Complex.cpow_eq_zero_iff]; exact fun h => hτ0 h.1
  have hv0 : v ≠ 0 := by rw [← hv, Ne, Complex.cpow_eq_zero_iff]; exact fun h => hτ0 h.1
  have hs1 : (T : ℂ) ^ (s - 1) = u / T := by rw [Complex.cpow_sub _ _ hτ0, Complex.cpow_one, hu]
  have hs2 : (T : ℂ) ^ (1 - s) = T / u := by rw [Complex.cpow_sub _ _ hτ0, Complex.cpow_one, hu]
  have hs3 : (T : ℂ) ^ (-s) = u⁻¹ := by rw [Complex.cpow_neg, hu]
  have ht1 : (T : ℂ) ^ (conj t - 1) = v / T := by rw [Complex.cpow_sub _ _ hτ0, Complex.cpow_one, hv]
  have ht2 : (T : ℂ) ^ (1 - conj t) = T / v := by rw [Complex.cpow_sub _ _ hτ0, Complex.cpow_one, hv]
  have ht3 : (T : ℂ) ^ (-conj t) = v⁻¹ := by rw [Complex.cpow_neg, hv]
  have k1 : (T : ℂ) ^ (s + conj t - 1) = u * v / T := by
    rw [Complex.cpow_sub _ _ hτ0, Complex.cpow_add _ _ hτ0, Complex.cpow_one, hu, hv]
  have k2 : (T : ℂ) ^ (1 - s - conj t) = T / (u * v) := by
    rw [Complex.cpow_sub _ _ hτ0, Complex.cpow_sub _ _ hτ0, Complex.cpow_one, hu, hv]; field_simp
  have k3 : (T : ℂ) ^ (s - conj t) = u / v := by rw [Complex.cpow_sub _ _ hτ0, hu, hv]
  have k4 : (T : ℂ) ^ (conj t - s) = v / u := by rw [Complex.cpow_sub _ _ hτ0, hu, hv]
  have cb : conj (ctE t T) = v + conj (RH.Paths.Scattering.phi t) * (T / v) := by
    simp only [ctE, map_add, map_mul, map_sub, map_one, conj_cpow_ofReal hT]
    rw [hv, ht2]
  have cb' : conj (ctE' t T) = conj t * (v / T) + conj (RH.Paths.Scattering.phi t) * ((1 - conj t) * v⁻¹) := by
    simp only [ctE', map_add, map_mul, map_sub, map_one, map_neg, conj_cpow_ofReal hT]
    rw [ht1, ht3]
  have ca : ctE s T = u + RH.Paths.Scattering.phi s * (T / u) := by rw [ctE, hu, hs2]
  have ca' : ctE' s T = s * (u / T) + RH.Paths.Scattering.phi s * ((1 - s) * u⁻¹) := by rw [ctE', hs1, hs3]
  have hmk : RH.EisensteinRung.msKernel T s t =
      (u * v / T - RH.Paths.Scattering.phi s * conj (RH.Paths.Scattering.phi t) * (T / (u * v))) / (s + conj t - 1) +
        (conj (RH.Paths.Scattering.phi t) * (u / v) - RH.Paths.Scattering.phi s * (v / u)) / (s - conj t) := by
    rw [RH.EisensteinRung.msKernel, phi_eq, phi_eq, k1, k2, k3, k4]
  rw [wr, ca, ca', cb, cb', hmk]
  simp only [map_mul, map_sub, map_one]
  field_simp
  ring

end RH.WaveSystem.TrackC2
