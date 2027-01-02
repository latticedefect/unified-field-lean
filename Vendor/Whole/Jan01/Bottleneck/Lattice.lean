import Vendor.Whole.Dec23.TransferOperator.LatticeGap
import Vendor.Whole.Jan01.Bottleneck.Kernel

/-!
# The lattice mass gap is that the vacuum has no bottleneck, in any large volume

Tom, 2027-01-01: "port Lerch and Cheeger, then join them".

`RH.TransferOperator.UniformGap N β` is link 5's conclusion: one spectral ratio below `1` for the transfer operator of the 4D Wilson
lattice at every large side. It is open at weak coupling.

* **`uniformGap_iff_noBottleneck`**: for `β ≥ 0` it holds exactly when there is one `h > 0` such that on every large side, every set
  of slices to which the vacuum gives at most half its weight sends out at least `h` times its weight in one step of time.

No hypothesis. It is an equivalence, not a proof of the gap: what is open at weak coupling is the same, without a spectrum in it.
The two constants are not the same: a ratio `e^{−δ}` gives `h = (1 − e^{−δ})/2`, and `h` gives the ratio `e^{−h²/2}`.
-/

set_option autoImplicit false

namespace RH.Bottleneck

open RH.TransferOperator

/-- The vacuum of the lattice of side `L` has no bottleneck below `h`. -/
def LatticeNoBottleneck (N L : ℕ) [NeZero L] (β h : ℝ) : Prop :=
  KernelNoBottleneck (sliceHaar N L) (transferKernel N L β) h

/-- The transfer kernel is bounded below. -/
theorem kernel_floor (N L : ℕ) [NeZero L] (β : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ p, c ≤ transferKernel N L β p := by
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := SliceConfig N L × SliceConfig N L))
    (transferKernel N L β).continuous.continuousOn
  exact ⟨_, transferKernel_pos β p.1 p.2, fun q ↦ hp (Set.mem_univ q)⟩

/-- At each side: no bottleneck below `h` gives the ratio `1 − h²/2`. -/
theorem lattice_hasRatio {N L : ℕ} [NeZero L] {β : ℝ} (hβ : 0 ≤ β) {h : ℝ} (hh : 0 < h)
    (hb : LatticeNoBottleneck N L β h) : HasRatio (transfer N L β) (1 - h ^ 2 / 2) :=
  hasRatio_of_noBottleneck (transferKernel_symm β) (fun p ↦ (transferKernel_pos β p.1 p.2).le)
    (transfer_nonneg N L hβ) hh hb

/-- At each side: a ratio `r ≤ 1` leaves no bottleneck below `(1 − r)/2`. -/
theorem lattice_noBottleneck {N L : ℕ} [NeZero L] {β : ℝ} {r : ℝ} (hr : r ≤ 1)
    (h : HasRatio (transfer N L β) r) : LatticeNoBottleneck N L β ((1 - r) / 2) := by
  obtain ⟨c, hc, hKc⟩ := kernel_floor N L β
  exact noBottleneck_of_hasRatio hc hKc (transferKernel_symm β) hr h

/-- **The lattice mass gap is that the vacuum has no bottleneck**, with one constant for every large side. -/
theorem uniformGap_iff_noBottleneck {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) :
    UniformGap N β ↔ ∃ h : ℝ, 0 < h ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → LatticeNoBottleneck N L β h := by
  constructor
  · rintro ⟨δ, hδ, L₀, h⟩
    have h1 : Real.exp (-δ) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    exact ⟨(1 - Real.exp (-δ)) / 2, by linarith, L₀, fun L _ hL ↦ lattice_noBottleneck h1.le (h L hL)⟩
  · rintro ⟨h, hh, L₀, hb⟩
    refine ⟨h ^ 2 / 2, by positivity, L₀, fun L _ hL ↦ (lattice_hasRatio hβ hh (hb L hL)).mono ?_⟩
    have := Real.add_one_le_exp (-(h ^ 2 / 2))
    linarith

end RH.Bottleneck
