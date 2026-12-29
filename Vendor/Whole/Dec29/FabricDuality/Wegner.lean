import Vendor.Whole.Dec29.ThroatLattice.CodeDuality
import Vendor.Whole.Dec23.CubeGlue.LatticeCode

/-!
# The duality on the fabric: link flips at `β` are closed surfaces at `tanh β`, and the closed surfaces are the dual lattice's flips with six twists

Tom, 2026-12-29: "Duality on the fabric. General MacWilliams on the throat, then the 4D face code: Wegner's self-duality".

**The fabric's code.** On the periodic lattice `(ℤ/L)⁴` a face word closes up at every link (`RH.CubeGlue.faceCode`). That is the rule the cell
defect uses on the faces (`RH.CellDefect.shared_in_four_dims`). Over ℤ₂ a configuration of link flips gives each face the flux `Σ` of its four
edges (`flux_apply`), and a face word is in the fabric's code exactly when it is orthogonal to every link's row of the incidence
(`mem_faceCode_iff_incid`). So the code of closed faces is the dual code of the gauge fluxes.

* `gaugeSum X Y`: **the ℤ₂ gauge theory of the fabric**, a flip on each link, each face weighing `X` at flux zero and `Y` at flux one (Wilson's
  action at `X, Y = e^{±β}`). `surfaceSum x y`: the closed surfaces, each face of a word weighing `y`.
* **`gauge_surfaces`**: `gaugeSum (x + y) (x − y) = 2^{links} surfaceSum x y`, the general MacWilliams identity (`RH.ThroatLattice.macwilliams`) on the
  fabric's code. **`gauge_tanh`**: at `e^{±β}`, the gauge theory is `2^{links} cosh(β)^{faces} Σ_{closed surfaces} tanh(β)^{area}`. This is the
  strong-coupling expansion, as an identity.
* **`surfaces_twists`**: every closed surface is, once, a word of cubes plus a combination of the six planes that wrap the torus
  (`RH.CubeGlue.faceCode_eq`, `codeword_decomp`, `planes_free`, `wrap_planes`). A cube is a link of the dual lattice and its six faces are the
  dual faces round it, so the words of cubes are the flux patterns of the ℤ₂ gauge theory on the dual lattice, and the six planes are
  't Hooft's twists.
* **`wegner`**: so the gauge theory at `β` is `2^{links} cosh(β)^{faces}` times the sum over the six twists of the dual lattice's flux sums with each
  face weighing `tanh β`. That is the dual theory at `β*`, with `e^{−2β*} = tanh β`: Wegner's duality on the torus, the topology included.
* **`dual_coupling`**: `tanh β = (1 − r)/(1 + r)` with `r = e^{−2β}`, the map of `RH.ThroatLattice.kramers_wannier`.
  **`self_dual_coupling`**: the coupling equals its dual exactly at `β = ½ log(1 + √2)`.
* **`throat_fabric`**: with the throat's halves as face weights, the gauge fabric at the dual width `1/s` is `(s/2)^{faces/2} 2^{links}` times the
  closed surfaces at width `s`.

**What it says.** The fabric's flips and its closed surfaces are one theory seen from the two sides of the modular involution. Flips of the
links at coupling `β` are closed surfaces weighted `tanh β`. Closed surfaces are the flips of the dual lattice, up to the six ways of wrapping
the torus. Strong and weak coupling are exchanged at the self-dual point `½ log(1 + √2) ≈ 0.4407`, the same `√2 − 1` as the throat's
self-dual width. That is where 4D ℤ₂ lattice gauge theory has its transition (Creutz, Jacobs and Rebbi, 1979, first order; known, not proved
here). The gap is the lowest defect read across this duality. On the strong side the closed surfaces cost `tanh β` per face, and the
smallest, a cube's six faces, set the decay.

**What it does not say.** The duality is abelian. SU(2) has no such duality, and the strip question for the real gap lives exactly in
what this argument cannot reach. The dual side is stated as sums over cube words, the dual theory's flux patterns. Writing it as a sum over
dual link configurations adds the cube map's kernel as a constant, which is not proved here, nor is the relabelling of cubes as dual links
written out. That the transition is first order is the literature's.

**Triviality check.** `gauge_surfaces` is MacWilliams on one particular code; the content is that the fabric's rule is the dual of the gauge
fluxes. `surfaces_twists` is the tree's decomposition of the code made into a bijection, and `wegner` composes the two. `self_dual_coupling`
pins the fixed point.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FabricDuality

open Real Matrix Finset StatementsV3 RH.ColourGlue RH.CubeGlue RH.ThroatLattice
open scoped Classical

variable {L : ℕ} [NeZero L]

/-! ## 1. The fabric's ℤ₂ gauge theory and its closed surfaces -/

/-- Links and faces mod 2: a face runs along its four edges. -/
def incid (L : ℕ) [NeZero L] : Matrix (Link L) (Face L) (ZMod 2) := fun l p => ((turn p l : ℤ) : ZMod 2)

/-- The flux of a configuration of link flips through a face: the sum of the flips on its edges. -/
theorem flux_apply (v : Link L → ZMod 2) (p : Face L) : (v ᵥ* incid L) p = ∑ l, v l * ((turn p l : ℤ) : ZMod 2) := rfl

/-- **The fabric's code is the dual of the gauge fluxes**: a face word closes up at every link exactly when it is orthogonal to every link's
row of the incidence. -/
theorem mem_faceCode_iff_incid (u : Face L → ZMod 2) : u ∈ faceCode (ZMod 2) L ↔ incid L *ᵥ u = 0 := by
  rw [mem_faceCode]
  constructor
  · intro h
    funext l
    exact h l
  · intro h l
    exact congrFun h l

/-- **The ℤ₂ gauge theory of the fabric**: a flip on each link; each face weighs `X` when its flux is zero and `Y` when it is one. -/
def gaugeSum (L : ℕ) [NeZero L] (X Y : ℝ) : ℝ := codeSum (incid L) X Y

/-- **The closed surfaces**: the words of the fabric's code, each face weighing `x` when empty and `y` when occupied. -/
def surfaceSum (L : ℕ) [NeZero L] (x y : ℝ) : ℝ :=
  ∑ u : Face L → ZMod 2, if u ∈ faceCode (ZMod 2) L then ∏ p, (if u p = 0 then x else y) else 0

/-- **Link flips are closed surfaces** (MacWilliams on the fabric's code): `gaugeSum (x + y) (x − y) = 2^{links} · surfaceSum x y`. -/
theorem gauge_surfaces (x y : ℝ) : gaugeSum L (x + y) (x - y) = 2 ^ Fintype.card (Link L) * surfaceSum L x y := by
  classical
  unfold gaugeSum surfaceSum
  rw [macwilliams]
  congr 1
  unfold dualSum
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : u ∈ faceCode (ZMod 2) L
  · rw [if_pos ((mem_faceCode_iff_incid u).1 h), if_pos h]
  · rw [if_neg (fun h' => h ((mem_faceCode_iff_incid u).2 h')), if_neg h]

/-- The area of a face word: its occupied faces. -/
def area (u : Face L → ZMod 2) : ℕ := (Finset.univ.filter fun p => u p ≠ 0).card

theorem prod_cosh_sinh (β : ℝ) (u : Face L → ZMod 2) :
    (∏ p, if u p = 0 then cosh β else sinh β) = cosh β ^ Fintype.card (Face L) * tanh β ^ area u := by
  classical
  have hc : cosh β ≠ 0 := (cosh_pos β).ne'
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Face L))) (fun p => u p = 0)
  rw [Finset.card_univ] at hsplit
  have ha : area u = (Finset.univ.filter fun p => ¬ u p = 0).card := rfl
  rw [← ha] at hsplit
  rw [show (Finset.univ.filter fun p => ¬ u p = 0).card = area u from rfl]
  rw [tanh_eq_sinh_div_cosh, div_pow, ← hsplit, pow_add]
  field_simp

/-- **The strong-coupling expansion is exact**: the fabric's ℤ₂ gauge theory with face weights `e^{±β}` is `2^{links} cosh(β)^{faces}` times the
sum over closed surfaces of `tanh(β)^{area}`. -/
theorem gauge_tanh (β : ℝ) :
    gaugeSum L (exp β) (exp (-β)) = 2 ^ Fintype.card (Link L) * cosh β ^ Fintype.card (Face L) *
      ∑ u : Face L → ZMod 2, if u ∈ faceCode (ZMod 2) L then tanh β ^ area u else 0 := by
  have h1 : exp β = cosh β + sinh β := by rw [cosh_eq, sinh_eq]; ring
  have h2 : exp (-β) = cosh β - sinh β := by rw [cosh_eq, sinh_eq]; ring
  rw [h1, h2, gauge_surfaces, mul_assoc, Finset.mul_sum]
  congr 1
  unfold surfaceSum
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs
  · rw [prod_cosh_sinh]
  · rw [mul_zero]

/-! ## 2. The closed surfaces are the dual lattice's flips, with the six wrapped planes as twists -/

/-- The six wrapped planes through the origin, combined by `a`. -/
def planes (a : Pair → ZMod 2) : Face L → ZMod 2 := ∑ q, a q • planeWord (ZMod 2) q (0 : LatticeSite L)

theorem planes_mem (a : Pair → ZMod 2) : planes (L := L) a ∈ faceCode (ZMod 2) L :=
  Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (planeWord_mem q 0)

theorem wrap_planes (a : Pair → ZMod 2) (r : Pair) : wrap r (planes (L := L) a) = a r := by
  unfold planes
  rw [map_sum, Finset.sum_eq_single r]
  · rw [map_smul, wrap_plane, if_pos rfl, smul_eq_mul, mul_one]
  · intro q _ hq
    rw [map_smul, wrap_plane, if_neg (Ne.symm hq), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ r) h

/-- **Every closed surface is, once, a word of cubes plus a combination of the six planes**: the sum over the fabric's code is the sum over
the six twists of sums over the words of cubes. The cubes are the dual lattice's links (a cube is a dual link and its six faces the dual
faces round it), so each inner sum is a flux sum of the ℤ₂ gauge theory on the dual lattice with 't Hooft's twist `a`. -/
theorem surfaces_twists (F : (Face L → ZMod 2) → ℝ) :
    (∑ u : Face L → ZMod 2, if u ∈ faceCode (ZMod 2) L then F u else 0) =
      ∑ a : Pair → ZMod 2, ∑ w : Face L → ZMod 2, if w ∈ cubes (ZMod 2) L then F (w + planes a) else 0 := by
  rw [← Finset.sum_filter]
  have hR : (∑ a : Pair → ZMod 2, ∑ w : Face L → ZMod 2, if w ∈ cubes (ZMod 2) L then F (w + planes a) else 0) =
      ∑ p ∈ (Finset.univ : Finset (Pair → ZMod 2)) ×ˢ (Finset.univ.filter fun w : Face L → ZMod 2 => w ∈ cubes (ZMod 2) L),
        F (p.2 + planes p.1) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_filter]
  rw [hR]
  have hw : ∀ (a : Pair → ZMod 2) (w : Face L → ZMod 2), w ∈ cubes (ZMod 2) L → (fun q => wrap q (w + planes a)) = a := fun a w hw =>
    funext fun q => by rw [map_add, wrap_cubes q hw, wrap_planes, zero_add]
  refine Finset.sum_bij' (fun u _ => ((fun q => wrap q u), u - planes (fun q => wrap q u))) (fun p _ => p.2 + planes p.1)
    (fun u hu => ?_) (fun p hp => ?_) (fun u hu => ?_) (fun p hp => ?_) (fun u hu => ?_)
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact codeword_decomp hu
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact Submodule.add_mem _ (cubes_le hp) (planes_mem _)
  · simp only
    exact sub_add_cancel u _
  · simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hw p.1 p.2 hp]
    simp
  · simp only [sub_add_cancel]

/-- **Wegner's duality on the fabric's torus.** The ℤ₂ gauge theory with face weights `e^{±β}` is `2^{links} cosh(β)^{faces}` times the sum over
the six twists `a` of the dual lattice's flux sums, each face of a cube word weighing `tanh β`: the dual theory at the coupling `β*` with
`e^{−2β*} = tanh β`. -/
theorem wegner (β : ℝ) :
    gaugeSum L (exp β) (exp (-β)) = 2 ^ Fintype.card (Link L) * cosh β ^ Fintype.card (Face L) *
      ∑ a : Pair → ZMod 2, ∑ w : Face L → ZMod 2, if w ∈ cubes (ZMod 2) L then tanh β ^ area (w + planes a) else 0 := by
  rw [gauge_tanh, surfaces_twists (fun u => tanh β ^ area u)]

/-- **Kramers–Wannier's map is the dual coupling**: the odds of a flipped face at `β*`, `e^{−2β*}`, equal `tanh β` exactly when the odds at `β`,
`r = e^{−2β}`, go to `(1 − r)/(1 + r)`, the map of `RH.ThroatLattice.kramers_wannier`. -/
theorem dual_coupling (β : ℝ) : tanh β = (1 - exp (-2 * β)) / (1 + exp (-2 * β)) := by
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  have h1 : exp (-2 * β) = exp (-β) * exp (-β) := by rw [← exp_add]; ring_nf
  have hp : 0 < exp β := exp_pos β
  have hm : 0 < exp (-β) := exp_pos (-β)
  have hinv : exp β * exp (-β) = 1 := by rw [← exp_add]; simp
  rw [h1]
  field_simp
  nlinarith [hinv]

/-- **The self-dual coupling**: `tanh β = e^{−2β}`, the coupling equal to its dual, exactly at `β = ½ log(1 + √2)`. -/
theorem self_dual_coupling (β : ℝ) : tanh β = exp (-2 * β) ↔ β = log (1 + √2) / 2 := by
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr : 0 < exp (-2 * β) := exp_pos _
  rw [dual_coupling]
  set r := exp (-2 * β) with hrdef
  have key : (1 - r) / (1 + r) = r ↔ r = √2 - 1 := by
    have h1r : (1 + r) ≠ 0 := by linarith
    rw [div_eq_iff h1r]
    constructor
    · intro h
      have hq : (r + 1) ^ 2 = 2 := by nlinarith
      have : r + 1 = √2 := by
        have := Real.sqrt_sq (show (0 : ℝ) ≤ r + 1 by linarith)
        rw [hq] at this
        linarith
      linarith
    · intro h
      rw [h]
      nlinarith
  rw [key]
  have hlog : log (√2 - 1) = -log (1 + √2) := by
    have hprod : (√2 - 1) * (1 + √2) = 1 := by nlinarith
    have h1 : 0 < √2 - 1 := by nlinarith [Real.sqrt_lt_sqrt (show (0:ℝ) ≤ 1 by norm_num) (show (1:ℝ) < 2 by norm_num), Real.sqrt_one]
    rw [eq_neg_iff_add_eq_zero, ← Real.log_mul h1.ne' (by positivity), hprod, Real.log_one]
  constructor
  · intro h
    have := congrArg log h
    rw [hrdef, Real.log_exp, hlog] at this
    linarith
  · intro h
    have h1 : 0 < √2 - 1 := by nlinarith [Real.sqrt_lt_sqrt (show (0:ℝ) ≤ 1 by norm_num) (show (1:ℝ) < 2 by norm_num), Real.sqrt_one]
    rw [hrdef, h, ← Real.exp_log h1, hlog]
    congr 1
    ring

/-! ## 3. On the throat: the gauge fabric at width `1/s` is the closed surfaces at width `s` -/

/-- **The fabric under the throat.** With the throat's halves as face weights, the gauge theory at the dual width `1/s` is `(s/2)^{faces/2}
2^{links}` times the closed surfaces at width `s`. -/
theorem throat_fabric {s : ℝ} (hs : 0 < s) :
    gaugeSum L (cellE (1 / s)) (cellO (1 / s)) =
      √(s / 2) ^ Fintype.card (Face L) * 2 ^ Fintype.card (Link L) * surfaceSum L (cellE s) (cellO s) := by
  classical
  unfold gaugeSum
  rw [throat_code_duality (incid L) hs]
  congr 1
  unfold dualSum surfaceSum
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : u ∈ faceCode (ZMod 2) L
  · rw [if_pos ((mem_faceCode_iff_incid u).1 h), if_pos h]
  · rw [if_neg (fun h' => h ((mem_faceCode_iff_incid u).2 h')), if_neg h]

end RH.FabricDuality

end
