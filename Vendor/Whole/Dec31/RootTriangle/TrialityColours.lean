import Vendor.Whole.Dec31.RootTriangle.ChainTwins
import Vendor.Whole.Dec23.CubeGlue.Tetracode
import Vendor.Whole.Dec27.ColourTime.ColourTime

/-!
# Triality on the colours: it keeps every colour charge, fixes two colour planes and turns two

Tom, 2026-12-31: "Build it" (the map from triality's four planes to the tree's colour planes).

The tree has two readings of E₈ through colour. `RH.ColourTime` reads Lisi's triality (`RH.LisiTriality.tri`) as fixing four time directions and turning
the colour charge by `120°` (`charge_turn`). `RH.ColourGlue` builds E₈ from four copies of `A₂` (`colourRoot`) glued by the tetracode, with a root's colour
charge its four slots (`slot`, `RH.PackingJoins.kissingNumber_eight_eq_colour_states`: `240 = 4·6 + 8·27`). `TrialityPlanes.lean` found that triality is
`(1, 1, ω, ω)` on its own `A₂⁴`.

* **`fixed_planes_are_time`**: triality's two fixed hexagonal planes are `ColourTime`'s time space: each is spanned by the node and `(time + white)/2` of
  one sign. **`turned_planes_are_charge`**: on each turned plane the triality average is `0`: the turned planes are the colour charge.
* **`frame_map`**: an isometry `W` of E₈ (`mapW`, half an integer matrix) carries triality's eight plane roots onto the eight simple roots `colourRoot`, in
  order; it sends E₈ into E₈ and keeps norms (`mapW_inE8`, `mapW_norm`).
* **`triC`**, the triality carried across (`triC_conj`: `W (t y) = triC (W y)` on the basis), keeps E₈ and norms (`triC_inE8`, `triC_norm`), fixes colour
  planes `0`, `1` and turns planes `2`, `3` by `ω` (`triC_colours`).
* **`triC_keeps_charge`**: `triC` keeps all four colour charges of every vector of E₈: it acts inside each of the nine tetracode classes.
  **`charged_moves`**: a nonzero tetracode word is nonzero in slot `2` or `3`, so no charged root is fixed: triality turns the state of every charged root in a
  turned slot.

**What it teaches.** The two colour readings of the tree are one picture. The colour charge that `ColourTime` sees turned by `120°` is two of the four hexagonal
planes of `ColourGlue`, turned by `ω`; the time is the other two, fixed. `ω` acts trivially on a plane's charge (`A₂*/A₂ = ℤ/3`), which is why triality,
moved onto the colours, moves no charge: it turns states inside a colour class.

**Not here.** Which two of the four colour planes are "time" is a choice of `W` (another isometry of E₈ picks others). Whether `triC` is in `W(E₈)` (it is an
isometry of E₈ over `ℤ`; `W(E₈)` is all of them up to `±1`, not used). That these are the colours and time of physics.
-/

set_option autoImplicit false

namespace RH.RootTriangle

open Matrix RH.LisiTriality RH.GluedGenus RH.ColourGlue RH.ColourTime

/-! ## 1. Triality's planes in `ColourTime`'s frame -/

/-- **The fixed planes are time**: each fixed hexagonal plane is spanned by a node and `(time + white)/2` of one sign. -/
theorem fixed_planes_are_time :
    planeRoots 0 = node 0 ∧ 2 • planeRoots 1 = time 0 + white 0 ∧ planeRoots 2 = node 1 ∧ 2 • planeRoots 3 = time 1 + white 1 := by
  decide

/-- **The turned planes are the charge**: on each turned plane the three images under triality add to `0`. -/
theorem turned_planes_are_charge :
    planeRoots 4 + tri (planeRoots 4) + tri (tri (planeRoots 4)) = 0 ∧
      planeRoots 5 + tri (planeRoots 5) + tri (tri (planeRoots 5)) = 0 ∧
      planeRoots 6 + tri (planeRoots 6) + tri (tri (planeRoots 6)) = 0 ∧
      planeRoots 7 + tri (planeRoots 7) + tri (tri (planeRoots 7)) = 0 := by
  decide

/-! ## 2. The map onto the colour planes -/

/-- `2W y`. -/
def mapNum (y : Fin 8 → ℤ) : Fin 8 → ℤ := ![(-y 0 + y 1 - y 2 - y 3), (y 0 + y 1 + y 2 - y 3), (y 0 + y 1 - y 2 + y 3), (y 4 - y 5 + y 6 + y 7), (y 4 + y 5 + y 6 - y 7), (y 4 + y 5 - y 6 + y 7), (-y 0 + y 1 + y 2 + y 3), (y 4 - y 5 - y 6 - y 7)]

/-- The isometry `W`. -/
def mapW (y : Fin 8 → ℤ) : Fin 8 → ℤ := fun i => mapNum y i / 2

/-- `2 triC y`: triality in the colour frame. -/
def triCNum (y : Fin 8 → ℤ) : Fin 8 → ℤ := ![(y 0 - y 1 - y 2 - y 6), (-y 0 + y 1 - y 2 - y 6), (-y 0 - y 1 + y 2 - y 6), (y 3 - y 4 - y 5 - y 7), (-y 3 + y 4 - y 5 - y 7), (-y 3 - y 4 + y 5 - y 7), (y 0 + y 1 + y 2 - y 6), (y 3 + y 4 + y 5 - y 7)]

/-- Triality carried onto the colour planes. -/
def triC (y : Fin 8 → ℤ) : Fin 8 → ℤ := fun i => triCNum y i / 2

/-- The eight simple roots of the colour planes, in order. -/
def colourFrame (k : Fin 8) : Fin 8 → ℤ := colourRoot ⟨k.val / 2, by omega⟩ ⟨k.val % 2, by omega⟩

/-- **`W` carries triality's planes onto the colour planes.** -/
theorem frame_map : ∀ k, mapW (planeRoots k) = colourFrame k := by decide

/-- **Triality and `triC` agree through `W`**, on the basis. -/
theorem triC_conj : ∀ k, mapW (tri (planeRoots k)) = triC (mapW (planeRoots k)) := by decide

/-- **`triC` fixes colour planes `0`, `1` and turns `2`, `3` by `ω`.** -/
theorem triC_colours :
    (∀ a, triC (colourRoot 0 a) = colourRoot 0 a) ∧ (∀ a, triC (colourRoot 1 a) = colourRoot 1 a) ∧
      triC (colourRoot 2 0) = colourRoot 2 1 ∧ triC (colourRoot 2 1) = -colourRoot 2 0 - colourRoot 2 1 ∧
      triC (colourRoot 3 0) = colourRoot 3 1 ∧ triC (colourRoot 3 1) = -colourRoot 3 0 - colourRoot 3 1 := by
  decide

/-! ## 3. Both maps keep E₈ and norms -/

theorem two_mul_mapW {y : Fin 8 → ℤ} (hy : InE8Dbl y) (i : Fin 8) : 2 * mapW y i = mapNum y i := by
  obtain ⟨hp, hs⟩ := hy
  have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3; have hp4 := hp 4; have hp5 := hp 5; have hp6 := hp 6; have hp7 := hp 7
  simp only [Fin.sum_univ_eight] at hs
  fin_cases i <;> simp [mapW, mapNum] <;> omega

theorem even_gap {a b : ℤ} (h : a % 2 = b % 2) : ∃ k, a = b + 2 * k := ⟨(a - b) / 2, by omega⟩

set_option maxHeartbeats 1600000 in
theorem mapW_aux (y0 y1 y2 y3 y4 y5 y6 y7 c0 c1 c2 c3 c4 c5 c6 c7 : ℤ) (p1 : y1 % 2 = y0 % 2) (p2 : y2 % 2 = y0 % 2)
    (p3 : y3 % 2 = y0 % 2) (p4 : y4 % 2 = y0 % 2) (p5 : y5 % 2 = y0 % 2) (p6 : y6 % 2 = y0 % 2) (p7 : y7 % 2 = y0 % 2)
    (hs : (y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7) % 4 = 0) (e0 : 2 * c0 = -y0 + y1 - y2 - y3) (e1 : 2 * c1 = y0 + y1 + y2 - y3) (e2 : 2 * c2 = y0 + y1 - y2 + y3) (e3 : 2 * c3 = y4 - y5 + y6 + y7) (e4 : 2 * c4 = y4 + y5 + y6 - y7) (e5 : 2 * c5 = y4 + y5 - y6 + y7) (e6 : 2 * c6 = -y0 + y1 + y2 + y3) (e7 : 2 * c7 = y4 - y5 - y6 - y7) :
    c1 % 2 = c0 % 2 ∧ c2 % 2 = c0 % 2 ∧ c3 % 2 = c0 % 2 ∧ c4 % 2 = c0 % 2 ∧ c5 % 2 = c0 % 2 ∧ c6 % 2 = c0 % 2 ∧ c7 % 2 = c0 % 2 ∧ (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) % 4 = 0 := by
  obtain ⟨a1, rfl⟩ := even_gap p1
  obtain ⟨a2, rfl⟩ := even_gap p2
  obtain ⟨a3, rfl⟩ := even_gap p3
  obtain ⟨a4, rfl⟩ := even_gap p4
  obtain ⟨a5, rfl⟩ := even_gap p5
  obtain ⟨a6, rfl⟩ := even_gap p6
  obtain ⟨a7, rfl⟩ := even_gap p7
  clear p1 p2 p3 p4 p5 p6 p7
  have hs' : (a1 + a2 + a3 + a4 + a5 + a6 + a7) % 2 = 0 := by clear e0 e1 e2 e3 e4 e5 e6 e7; omega
  clear hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem mapW_inE8 {y : Fin 8 → ℤ} (hy : InE8Dbl y) : InE8Dbl (mapW y) := by
  have e := two_mul_mapW hy
  obtain ⟨hp, hs⟩ := hy
  simp only [Fin.sum_univ_eight] at hs
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, qs⟩ := mapW_aux (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7) (mapW y 0) (mapW y 1)
    (mapW y 2) (mapW y 3) (mapW y 4) (mapW y 5) (mapW y 6) (mapW y 7) (hp 1) (hp 2) (hp 3) (hp 4) (hp 5) (hp 6) (hp 7) hs
    (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7)
  refine ⟨fun i => ?_, by simp only [Fin.sum_univ_eight]; exact qs⟩
  fin_cases i
  · rfl
  · exact q1
  · exact q2
  · exact q3
  · exact q4
  · exact q5
  · exact q6
  · exact q7

theorem mapW_norm {y : Fin 8 → ℤ} (hy : InE8Dbl y) : ∑ i, mapW y i ^ 2 = ∑ i, y i ^ 2 := by
  have e := two_mul_mapW hy
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
  simp only [mapNum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [Fin.sum_univ_eight]
  have h4 : 4 * (mapW y 0 ^ 2 + mapW y 1 ^ 2 + mapW y 2 ^ 2 + mapW y 3 ^ 2 + mapW y 4 ^ 2 + mapW y 5 ^ 2 + mapW y 6 ^ 2 + mapW y 7 ^ 2) =
      4 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 + y 7 ^ 2) := by
    linear_combination (2 * mapW y 0 + (-y 0 + y 1 - y 2 - y 3)) * e0 + (2 * mapW y 1 + (y 0 + y 1 + y 2 - y 3)) * e1 + (2 * mapW y 2 + (y 0 + y 1 - y 2 + y 3)) * e2 + (2 * mapW y 3 + (y 4 - y 5 + y 6 + y 7)) * e3 + (2 * mapW y 4 + (y 4 + y 5 + y 6 - y 7)) * e4 + (2 * mapW y 5 + (y 4 + y 5 - y 6 + y 7)) * e5 + (2 * mapW y 6 + (-y 0 + y 1 + y 2 + y 3)) * e6 + (2 * mapW y 7 + (y 4 - y 5 - y 6 - y 7)) * e7
  linarith

theorem two_mul_triC {y : Fin 8 → ℤ} (hy : InE8Dbl y) (i : Fin 8) : 2 * triC y i = triCNum y i := by
  obtain ⟨hp, hs⟩ := hy
  have hp1 := hp 1; have hp2 := hp 2; have hp3 := hp 3; have hp4 := hp 4; have hp5 := hp 5; have hp6 := hp 6; have hp7 := hp 7
  simp only [Fin.sum_univ_eight] at hs
  fin_cases i <;> simp [triC, triCNum] <;> omega

set_option maxHeartbeats 1600000 in
theorem triC_aux (y0 y1 y2 y3 y4 y5 y6 y7 c0 c1 c2 c3 c4 c5 c6 c7 : ℤ) (p1 : y1 % 2 = y0 % 2) (p2 : y2 % 2 = y0 % 2)
    (p3 : y3 % 2 = y0 % 2) (p4 : y4 % 2 = y0 % 2) (p5 : y5 % 2 = y0 % 2) (p6 : y6 % 2 = y0 % 2) (p7 : y7 % 2 = y0 % 2)
    (hs : (y0 + y1 + y2 + y3 + y4 + y5 + y6 + y7) % 4 = 0) (e0 : 2 * c0 = y0 - y1 - y2 - y6) (e1 : 2 * c1 = -y0 + y1 - y2 - y6) (e2 : 2 * c2 = -y0 - y1 + y2 - y6) (e3 : 2 * c3 = y3 - y4 - y5 - y7) (e4 : 2 * c4 = -y3 + y4 - y5 - y7) (e5 : 2 * c5 = -y3 - y4 + y5 - y7) (e6 : 2 * c6 = y0 + y1 + y2 - y6) (e7 : 2 * c7 = y3 + y4 + y5 - y7) :
    c1 % 2 = c0 % 2 ∧ c2 % 2 = c0 % 2 ∧ c3 % 2 = c0 % 2 ∧ c4 % 2 = c0 % 2 ∧ c5 % 2 = c0 % 2 ∧ c6 % 2 = c0 % 2 ∧ c7 % 2 = c0 % 2 ∧ (c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7) % 4 = 0 := by
  obtain ⟨a1, rfl⟩ := even_gap p1
  obtain ⟨a2, rfl⟩ := even_gap p2
  obtain ⟨a3, rfl⟩ := even_gap p3
  obtain ⟨a4, rfl⟩ := even_gap p4
  obtain ⟨a5, rfl⟩ := even_gap p5
  obtain ⟨a6, rfl⟩ := even_gap p6
  obtain ⟨a7, rfl⟩ := even_gap p7
  clear p1 p2 p3 p4 p5 p6 p7
  have hs' : (a1 + a2 + a3 + a4 + a5 + a6 + a7) % 2 = 0 := by clear e0 e1 e2 e3 e4 e5 e6 e7; omega
  clear hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem triC_inE8 {y : Fin 8 → ℤ} (hy : InE8Dbl y) : InE8Dbl (triC y) := by
  have e := two_mul_triC hy
  obtain ⟨hp, hs⟩ := hy
  simp only [Fin.sum_univ_eight] at hs
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, qs⟩ := triC_aux (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 7) (triC y 0) (triC y 1)
    (triC y 2) (triC y 3) (triC y 4) (triC y 5) (triC y 6) (triC y 7) (hp 1) (hp 2) (hp 3) (hp 4) (hp 5) (hp 6) (hp 7) hs
    (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7)
  refine ⟨fun i => ?_, by simp only [Fin.sum_univ_eight]; exact qs⟩
  fin_cases i
  · rfl
  · exact q1
  · exact q2
  · exact q3
  · exact q4
  · exact q5
  · exact q6
  · exact q7

theorem triC_norm {y : Fin 8 → ℤ} (hy : InE8Dbl y) : ∑ i, triC y i ^ 2 = ∑ i, y i ^ 2 := by
  have e := two_mul_triC hy
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5; have e6 := e 6; have e7 := e 7
  simp only [triCNum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3 e4 e5 e6 e7
  simp only [Fin.sum_univ_eight]
  have h4 : 4 * (triC y 0 ^ 2 + triC y 1 ^ 2 + triC y 2 ^ 2 + triC y 3 ^ 2 + triC y 4 ^ 2 + triC y 5 ^ 2 + triC y 6 ^ 2 + triC y 7 ^ 2) =
      4 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 + y 6 ^ 2 + y 7 ^ 2) := by
    linear_combination (2 * triC y 0 + (y 0 - y 1 - y 2 - y 6)) * e0 + (2 * triC y 1 + (-y 0 + y 1 - y 2 - y 6)) * e1 + (2 * triC y 2 + (-y 0 - y 1 + y 2 - y 6)) * e2 + (2 * triC y 3 + (y 3 - y 4 - y 5 - y 7)) * e3 + (2 * triC y 4 + (-y 3 + y 4 - y 5 - y 7)) * e4 + (2 * triC y 5 + (-y 3 - y 4 + y 5 - y 7)) * e5 + (2 * triC y 6 + (y 0 + y 1 + y 2 - y 6)) * e6 + (2 * triC y 7 + (y 3 + y 4 + y 5 - y 7)) * e7
  linarith

/-! ## 4. The charges -/

/-- **Triality on the colours keeps every colour charge.** -/
theorem triC_keeps_charge {y : Fin 8 → ℤ} (hy : InE8Dbl y) (i : Fin 4) : slot i (triC y) = slot i y := by
  have e := two_mul_triC hy
  have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3; have e4 := e 4; have e5 := e 5
  simp only [triCNum, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2 e3 e4 e5
  have A : (3 : ℤ) ∣ (triC y 0 + triC y 1 + triC y 2) - (y 0 + y 1 + y 2) := by omega
  have B : (3 : ℤ) ∣ (triC y 3 + triC y 4 + triC y 5) - (y 3 + y 4 + y 5) := by omega
  obtain ⟨s0, s1, s2, s3⟩ := slot_eq (triC y)
  obtain ⟨t0, t1, t2, t3⟩ := slot_eq y
  have cA : ((triC y 0 + triC y 1 + triC y 2 : ℤ) : ZMod 3) = ((y 0 + y 1 + y 2 : ℤ) : ZMod 3) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).2 (by push_cast; rw [dvd_sub_comm]; exact A)
  have cB : ((triC y 3 + triC y 4 + triC y 5 : ℤ) : ZMod 3) = ((y 3 + y 4 + y 5 : ℤ) : ZMod 3) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).2 (by push_cast; rw [dvd_sub_comm]; exact B)
  push_cast at cA cB
  fin_cases i
  · simp only [Fin.zero_eta]; rw [s0, t0, cA]
  · simp only [Fin.mk_one]; rw [s1, t1, cB]
  · show slot 2 _ = slot 2 _; rw [s2, t2]; linear_combination 2 * cA + 2 * cB
  · show slot 3 _ = slot 3 _; rw [s3, t3]; linear_combination 2 * cA + cB

/-- **Every charged root moves**: a nonzero tetracode word is nonzero in a turned slot. -/
theorem charged_moves {w : Fin 4 → ZMod 3} (hw : w ∈ tetracode) (h0 : w ≠ 0) : w 2 ≠ 0 ∨ w 3 ≠ 0 := by
  obtain ⟨h2, h3⟩ := hw
  by_contra hc
  push Not at hc
  apply h0
  have e1 : w 1 = 0 := by linear_combination h2 - h3 + hc.2 - hc.1
  have e0 : w 0 = 0 := by linear_combination hc.1 - h2 - e1
  ext i; fin_cases i
  · exact e0
  · exact e1
  · exact hc.1
  · exact hc.2

end RH.RootTriangle
