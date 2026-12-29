import Mathlib

/-!
# `℘(wz)` as a sum of translates

Tom, 2026-12-29: "close Deuring's count".

For a period lattice `Λ` and `w, w'` with `wΛ ⊆ Λ`, `w'Λ ⊆ Λ`, `w w' = N > 0`, the points
`g_{ij} = (i ω₁ + j ω₂)/N`, `0 ≤ i, j < N`, with `w g_{ij} ∈ Λ` represent `w⁻¹Λ/Λ` once each, and

  `℘(w z) = w⁻² · ∑_{ij} ℘(z + g_{ij}) + K`   for every `z ∈ ℂ`.

The difference `F` of the two sides is `Λ`-periodic. At a point `z₀` with `w z₀ ∈ Λ` exactly one `g_{ij}` has
`z₀ + g_{ij} ∈ Λ`, and the two double poles cancel: `F` equals, as a function, an expression in `℘[Λ - l]`
(Mathlib's `weierstrassPExcept_add`), analytic at `z₀`. So `F` is entire, periodic, hence bounded, hence constant
(Liouville). This is Vélu's formula on the complex torus: `z ↦ w z` on `ℂ/Λ` has the scalar `w⁻²` on `℘`.

* **`weierstrassP_mul_eq_sum`**: the identity;
* `exists_kerIdx_add_mem`, `eq_of_kerIdx_sub_mem`: the `g_{ij}` represent `w⁻¹Λ/Λ` once each.
-/

set_option autoImplicit false

noncomputable section

open scoped PeriodPair
open Bornology Filter Topology

namespace RH.DeuringCount.OrientWP

variable (L : PeriodPair)

/-- `g_{ij} = (i ω₁ + j ω₂)/N`. -/
def gpt (N : ℕ) (ij : ℕ × ℕ) : ℂ := ((ij.1 : ℂ) * L.ω₁ + (ij.2 : ℂ) * L.ω₂) / N

open Classical in
/-- The indices `0 ≤ i, j < N` with `w g_{ij} ∈ Λ`. -/
def kerIdx (w : ℂ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter (fun ij => w * gpt L N ij ∈ L.lattice)

theorem mem_kerIdx {w : ℂ} {N : ℕ} {ij : ℕ × ℕ} :
    ij ∈ kerIdx L w N ↔ (ij.1 < N ∧ ij.2 < N) ∧ w * gpt L N ij ∈ L.lattice := by
  classical
  simp [kerIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]

theorem coord_unique {a b c d : ℝ} (h : (a : ℂ) * L.ω₁ + b * L.ω₂ = c * L.ω₁ + d * L.ω₂) :
    a = c ∧ b = d := by
  have := LinearIndependent.pair_iff.1 L.indep (a - c) (b - d) (by
    simp only [Complex.real_smul, Complex.ofReal_sub]
    linear_combination h)
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

variable {L}

/-- Two indices in range with `g_{ij} − g_{i'j'} ∈ Λ` are equal. -/
theorem eq_of_gpt_sub_mem {N : ℕ} (hN : 0 < N) {ij ij' : ℕ × ℕ} (h1 : ij.1 < N ∧ ij.2 < N)
    (h2 : ij'.1 < N ∧ ij'.2 < N) (h : gpt L N ij - gpt L N ij' ∈ L.lattice) : ij = ij' := by
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 h
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have e' : (((ij.1 : ℝ) - ij'.1) / N : ℝ) * L.ω₁ + (((ij.2 : ℝ) - ij'.2) / N : ℝ) * L.ω₂ =
      (m : ℝ) * L.ω₁ + (n : ℝ) * L.ω₂ := by
    push_cast; rw [e]; simp only [gpt]; field_simp; ring
  obtain ⟨h₁, h₂⟩ := coord_unique L e'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∀ (a b : ℕ) (k : ℤ), a < N → b < N → ((a : ℝ) - b) / N = k → a = b := by
    intro a b k ha hb hk
    have hk' : (a : ℝ) - b = k * N := by field_simp at hk; linarith
    have hk'' : (a : ℤ) - b = k * N := by exact_mod_cast hk'
    have ha' : (a : ℤ) < N := by exact_mod_cast ha
    have hb' : (b : ℤ) < N := by exact_mod_cast hb
    have ha0 : (0 : ℤ) ≤ a := by positivity
    have hb0 : (0 : ℤ) ≤ b := by positivity
    have hNz : (0 : ℤ) < N := by exact_mod_cast hN
    have : k = 0 := by
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · have : k * (N : ℤ) ≤ -N := by nlinarith
        linarith
      · exact hk0
      · have : (N : ℤ) ≤ k * N := by nlinarith
        linarith
    subst this
    omega
  exact Prod.ext (key _ _ _ h1.1 h2.1 h₁) (key _ _ _ h1.2 h2.2 h₂)

/-- Every `z₀` with `w z₀ ∈ Λ` is `−g_{ij}` modulo `Λ` for an index of the kernel. -/
theorem exists_kerIdx_add_mem {w w' : ℂ} {N : ℕ} (hN : 0 < N) (hww : w * w' = N)
    (hw : ∀ l ∈ L.lattice, w * l ∈ L.lattice) (hw' : ∀ l ∈ L.lattice, w' * l ∈ L.lattice)
    {z₀ : ℂ} (hz₀ : w * z₀ ∈ L.lattice) : ∃ ij ∈ kerIdx L w N, z₀ + gpt L N ij ∈ L.lattice := by
  have hNz : (N : ℂ) * z₀ ∈ L.lattice := by
    have := hw' _ hz₀
    rwa [← mul_assoc, mul_comm w' w, hww] at this
  obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 hNz
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNi : (0 : ℤ) < N := by exact_mod_cast hN
  set i : ℤ := (-m) % N
  set j : ℤ := (-n) % N
  have hi0 : 0 ≤ i := Int.emod_nonneg _ hNi.ne'
  have hj0 : 0 ≤ j := Int.emod_nonneg _ hNi.ne'
  have hiN : i < N := Int.emod_lt_of_pos _ hNi
  have hjN : j < N := Int.emod_lt_of_pos _ hNi
  obtain ⟨qi, hqi⟩ : (N : ℤ) ∣ m + i := ⟨-((-m) / N), by simp only [i]; rw [Int.emod_def]; ring⟩
  obtain ⟨qj, hqj⟩ : (N : ℤ) ∣ n + j := ⟨-((-n) / N), by simp only [j]; rw [Int.emod_def]; ring⟩
  have hsum : z₀ + gpt L N (i.toNat, j.toNat) ∈ L.lattice := by
    have hz : z₀ + gpt L N (i.toNat, j.toNat) = (qi : ℂ) * L.ω₁ + (qj : ℂ) * L.ω₂ := by
      have hi' : ((i.toNat : ℕ) : ℂ) = (i : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hi0
      have hj' : ((j.toNat : ℕ) : ℂ) = (j : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hj0
      have hqi' : (m : ℂ) + i = N * qi := by exact_mod_cast hqi
      have hqj' : (n : ℂ) + j = N * qj := by exact_mod_cast hqj
      have hz0 : z₀ = ((m : ℂ) * L.ω₁ + n * L.ω₂) / N := by rw [e]; field_simp
      simp only [gpt, hi', hj', hz0]
      field_simp
      linear_combination L.ω₁ * hqi' + L.ω₂ * hqj'
    rw [hz]
    exact PeriodPair.mem_lattice.2 ⟨qi, qj, rfl⟩
  refine ⟨(i.toNat, j.toNat), ?_, hsum⟩
  rw [mem_kerIdx]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have : w * gpt L N (i.toNat, j.toNat) = w * (z₀ + gpt L N (i.toNat, j.toNat)) - w * z₀ := by ring
  rw [this]
  exact sub_mem (hw _ hsum) hz₀

theorem eq_of_kerIdx_add_mem {w : ℂ} {N : ℕ} (hN : 0 < N) {z₀ : ℂ} {ij ij' : ℕ × ℕ}
    (h : ij ∈ kerIdx L w N) (h' : ij' ∈ kerIdx L w N) (hz : z₀ + gpt L N ij ∈ L.lattice)
    (hz' : z₀ + gpt L N ij' ∈ L.lattice) : ij = ij' := by
  rw [mem_kerIdx] at h h'
  refine eq_of_gpt_sub_mem (L := L) hN h.1 h'.1 ?_
  have : gpt L N ij - gpt L N ij' = (z₀ + gpt L N ij) - (z₀ + gpt L N ij') := by ring
  rw [this]; exact sub_mem hz hz'

/-! ## The identity -/

/-- `F(z) = ℘(wz) − w⁻² ∑ ℘(z + g_{ij})`. -/
def velF (w : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  ℘[L] (w * z) - w⁻¹ ^ 2 * ∑ ij ∈ kerIdx L w N, ℘[L] (z + gpt L N ij)

theorem velF_add {w : ℂ} {N : ℕ} (hw : ∀ l ∈ L.lattice, w * l ∈ L.lattice) (z : ℂ) {l : ℂ}
    (hl : l ∈ L.lattice) : velF (L := L) w N (z + l) = velF (L := L) w N z := by
  simp only [velF]
  have h1 : ℘[L] (w * (z + l)) = ℘[L] (w * z) := by
    rw [mul_add]; exact L.weierstrassP_add_coe _ ⟨_, hw l hl⟩
  have h2 : ∀ ij, ℘[L] (z + l + gpt L N ij) = ℘[L] (z + gpt L N ij) := fun ij => by
    rw [add_right_comm]; exact L.weierstrassP_add_coe _ ⟨l, hl⟩
  rw [h1, Finset.sum_congr rfl (fun ij _ => h2 ij)]

theorem differentiableAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) : DifferentiableAt ℂ ℘[L] z :=
  (L.analyticOnNhd_weierstrassP z hz).differentiableAt

theorem differentiable_velF {w w' : ℂ} {N : ℕ} (hN : 0 < N) (hww : w * w' = N)
    (hw : ∀ l ∈ L.lattice, w * l ∈ L.lattice) (hw' : ∀ l ∈ L.lattice, w' * l ∈ L.lattice) :
    Differentiable ℂ (velF (L := L) w N) := by
  intro z₀
  by_cases hz₀ : w * z₀ ∈ L.lattice
  · obtain ⟨ij₀, hij₀, hmem⟩ := exists_kerIdx_add_mem hN hww hw hw' hz₀
    set l₁ : L.lattice := ⟨w * z₀, hz₀⟩
    set l₂ : L.lattice := ⟨z₀ + gpt L N ij₀, hmem⟩
    set g₀ := gpt L N ij₀
    have hw0 : w ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hww
      exact hN.ne' (by exact_mod_cast hww.symm)
    -- `F` equals an expression analytic at `z₀`
    set h : ℂ → ℂ := fun z => (℘[L - l₁.1] (w * z) - 1 / l₁.1 ^ 2) - w⁻¹ ^ 2 *
      ((℘[L - l₂.1] (z + g₀) - 1 / l₂.1 ^ 2) +
        ∑ ij ∈ (kerIdx L w N).erase ij₀, ℘[L] (z + gpt L N ij))
    have hFh : velF (L := L) w N = h := by
      funext z
      simp only [velF, h]
      rw [← Finset.add_sum_erase _ _ hij₀]
      have e1 := L.weierstrassPExcept_add l₁ (w * z)
      have e2 := L.weierstrassPExcept_add l₂ (z + g₀)
      have e3 : w * z - l₁.1 = w * (z - z₀) := by simp only [l₁]; ring
      have e4 : z + g₀ - l₂.1 = z - z₀ := by simp only [l₂, g₀]; ring
      rw [e3] at e1
      rw [e4] at e2
      rw [← e1, ← e2]
      have e5 : 1 / (w * (z - z₀)) ^ 2 = w⁻¹ ^ 2 * (1 / (z - z₀) ^ 2) := by
        rw [mul_pow, one_div, one_div, mul_inv, inv_pow]
      rw [e5]
      ring
    rw [hFh]
    have hA1 : DifferentiableAt ℂ (fun z => ℘[L - l₁.1] (w * z)) z₀ := by
      have : AnalyticAt ℂ ℘[L - l₁.1] (w * z₀) := L.analyticAt_weierstrassPExcept _
      exact this.differentiableAt.comp z₀ (differentiableAt_id.const_mul w)
    have hA2 : DifferentiableAt ℂ (fun z => ℘[L - l₂.1] (z + g₀)) z₀ := by
      have : AnalyticAt ℂ ℘[L - l₂.1] (z₀ + g₀) := L.analyticAt_weierstrassPExcept _
      exact this.differentiableAt.comp z₀ (differentiableAt_id.add_const g₀)
    have hA3 : ∀ ij ∈ (kerIdx L w N).erase ij₀,
        DifferentiableAt ℂ (fun z => ℘[L] (z + gpt L N ij)) z₀ := by
      intro ij hij
      have hne : z₀ + gpt L N ij ∉ L.lattice := by
        intro hm
        exact (Finset.mem_erase.1 hij).1 (eq_of_kerIdx_add_mem hN (Finset.mem_erase.1 hij).2 hij₀ hm hmem)
      exact (differentiableAt_weierstrassP hne).comp z₀ (differentiableAt_id.add_const _)
    have hA4 : DifferentiableAt ℂ (fun z => ∑ ij ∈ (kerIdx L w N).erase ij₀, ℘[L] (z + gpt L N ij)) z₀ :=
      DifferentiableAt.fun_sum (fun ij hij => hA3 ij hij)
    exact ((hA1.sub_const _).sub (((hA2.sub_const _).add hA4).const_mul _))
  · have hne : ∀ ij ∈ kerIdx L w N, z₀ + gpt L N ij ∉ L.lattice := by
      intro ij hij hm
      apply hz₀
      have : w * z₀ = w * (z₀ + gpt L N ij) - w * gpt L N ij := by ring
      rw [this]
      exact sub_mem (hw _ hm) ((mem_kerIdx L).1 hij).2
    have hA1 : DifferentiableAt ℂ (fun z => ℘[L] (w * z)) z₀ :=
      (differentiableAt_weierstrassP hz₀).comp z₀ (differentiableAt_id.const_mul w)
    have hA4 : DifferentiableAt ℂ (fun z => ∑ ij ∈ kerIdx L w N, ℘[L] (z + gpt L N ij)) z₀ :=
      DifferentiableAt.fun_sum (fun ij hij =>
        (differentiableAt_weierstrassP (hne ij hij)).comp z₀ (differentiableAt_id.add_const _))
    exact hA1.sub (hA4.const_mul _)

/-- A continuous `Λ`-periodic function is bounded. -/
theorem isBounded_range_of_periodic {f : ℂ → ℂ} (hf : Continuous f)
    (hper : ∀ z, ∀ l ∈ L.lattice, f (z + l) = f z) : IsBounded (Set.range f) := by
  set P : ℝ × ℝ → ℂ := fun st => (st.1 : ℂ) * L.ω₁ + (st.2 : ℂ) * L.ω₂
  have hP : Continuous P := by fun_prop
  have hK : IsCompact (P '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image hP
  refine (hK.image hf).isBounded.subset ?_
  rintro _ ⟨z, rfl⟩
  set b := L.basis
  have hz : z = (b.repr z 0 : ℂ) * L.ω₁ + (b.repr z 1 : ℂ) * L.ω₂ := by
    conv_lhs => rw [← b.sum_repr z]
    simp only [Fin.sum_univ_two, b, PeriodPair.basis_zero, PeriodPair.basis_one, Complex.real_smul]
  set c₀ := b.repr z 0
  set c₁ := b.repr z 1
  set l : ℂ := (⌊c₀⌋ : ℂ) * L.ω₁ + (⌊c₁⌋ : ℂ) * L.ω₂
  have hl : l ∈ L.lattice := PeriodPair.mem_lattice.2 ⟨⌊c₀⌋, ⌊c₁⌋, rfl⟩
  refine ⟨z - l, ⟨(c₀ - ⌊c₀⌋, c₁ - ⌊c₁⌋), ⟨⟨by linarith [Int.floor_le c₀], by linarith [Int.lt_floor_add_one c₀]⟩,
    ⟨by linarith [Int.floor_le c₁], by linarith [Int.lt_floor_add_one c₁]⟩⟩, ?_⟩, ?_⟩
  · simp only [P, l]
    rw [hz]
    push_cast
    ring
  · have := hper (z - l) l hl
    rw [sub_add_cancel] at this
    exact this.symm

/-- **`℘(wz) = w⁻² ∑ ℘(z + g_{ij}) + K`** for every `z`. -/
theorem weierstrassP_mul_eq_sum {w w' : ℂ} {N : ℕ} (hN : 0 < N) (hww : w * w' = N)
    (hw : ∀ l ∈ L.lattice, w * l ∈ L.lattice) (hw' : ∀ l ∈ L.lattice, w' * l ∈ L.lattice) :
    ∃ K : ℂ, ∀ z, ℘[L] (w * z) = w⁻¹ ^ 2 * ∑ ij ∈ kerIdx L w N, ℘[L] (z + gpt L N ij) + K := by
  have hd := differentiable_velF (L := L) hN hww hw hw'
  have hb := isBounded_range_of_periodic hd.continuous (fun z l hl => velF_add hw z hl)
  obtain ⟨K, hK⟩ := hd.exists_const_forall_eq_of_bounded hb
  refine ⟨K, fun z => ?_⟩
  have := hK z
  simp only [velF] at this
  linear_combination this

end RH.DeuringCount.OrientWP
