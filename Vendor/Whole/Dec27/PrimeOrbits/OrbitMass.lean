import Vendor.Whole.Dec27.PrimeOrbits.SliceOrbits

/-!
# The mass of an orbit is its length

`χ` a class function on `G`, `w` the weight of one step. `Letter ν w χ u`: a step on one link multiplies `χ(a g b)` by `u`.

* `hol z p`: the ordered product of the links along a word `p` of signed links; `loop χ p`: the function `z ↦ χ(hol z p)`.
* **`steps_loop`**: if no link is used twice, one time step multiplies `loop χ p` by `u ^ (length p)`. The energy is the length times `-log u`, exactly, in every volume, whatever the shape.
* `plaqPath`, `plaq_loop`: the plaquette is such an orbit, it is gauge invariant, and it has four links, so `orbit_floor` is attained.
  For the plaquette alone, and any compact gauge group, this is ym_gap's `PlaquetteLetter.kinetic_plaquette`.
* `linePath`, `line_loop`: the straight line around the torus is gauge invariant, has `L` links, and the flip multiplies it by the sign of `χ` at `ζ`, so `twist_floor` is attained.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PrimeOrbits

open MeasureTheory Function RH.PatchGap RH.TransferOperator

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]

/-! ### Words of links -/

section words

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A link or its inverse. -/
def sgn (s : Bool) (g : G) : G := if s then g else g⁻¹

/-- The ordered product along a word. -/
def hol (z : I → G) : List (I × Bool) → G
  | [] => 1
  | q :: p => sgn q.2 (z q.1) * hol z p

omit [Fintype I] [DecidableEq I] in
theorem hol_append (z : I → G) (p q : List (I × Bool)) : hol z (p ++ q) = hol z p * hol z q := by
  induction p with
  | nil => simp [hol]
  | cons a p ih => simp only [List.cons_append, hol, ih, mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem hol_congr {z z' : I → G} : ∀ {p : List (I × Bool)}, (∀ q ∈ p, z q.1 = z' q.1) → hol z p = hol z' p
  | [], _ => rfl
  | q :: p, h => by simp only [hol]; rw [h q (by simp), hol_congr fun r hr => h r (by simp [hr])]

omit [Fintype I] in
theorem hol_update {z : I → G} {i : I} {g : G} {p : List (I × Bool)} (h : i ∉ p.map Prod.fst) : hol (update z i g) p = hol z p :=
  hol_congr fun q hq => update_of_ne (fun e => h (List.mem_map.2 ⟨q, hq, e⟩)) _ _

theorem continuous_hol : ∀ p : List (I × Bool), Continuous fun z : I → G => hol z p
  | [] => continuous_const
  | q :: p => by
    refine Continuous.mul ?_ (continuous_hol p)
    unfold sgn
    split_ifs
    · exact continuous_apply _
    · exact (continuous_apply _).inv

/-- The class function of the word. -/
def loop (χ : C(G, ℝ)) (p : List (I × Bool)) : C(I → G, ℝ) := ⟨fun z => χ (hol z p), χ.continuous.comp (continuous_hol p)⟩

theorem loop_apply (χ : C(G, ℝ)) (p : List (I × Bool)) (z : I → G) : loop χ p z = χ (hol z p) := rfl

variable (ν) in
/-- A step on one link multiplies the letter by `u`. -/
structure Letter (w χ : C(G, ℝ)) (u : ℝ) : Prop where
  step : ∀ a b, ∫ g, w g * χ (a * g * b) ∂ν = u * χ (a * b)
  step_inv : ∀ a b, ∫ g, w g * χ (a * g⁻¹ * b) ∂ν = u * χ (a * b)

theorem st_smul (w : C(G, ℝ)) (i : I) (c : ℝ) (f : C(I → G, ℝ)) : st ν w i (c • f) = c • st ν w i f := by
  ext z
  show ∫ g, w g * (c * f (update z i (g * z i))) ∂ν = c * ∫ g, w g * f (update z i (g * z i)) ∂ν
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun g => by ring)

theorem st_loop_not {w : C(G, ℝ)} (hw : ∫ g, w g ∂ν = 1) (χ : C(G, ℝ)) {p : List (I × Bool)} {i : I} (h : i ∉ p.map Prod.fst) : st ν w i (loop χ p) = loop χ p := by
  ext z
  rw [st_apply]
  simp only [loop_apply, hol_update h]
  rw [integral_mul_const, hw, one_mul]

theorem st_loop_mem {w χ : C(G, ℝ)} {u : ℝ} (hχ : Letter ν w χ u) {p : List (I × Bool)} (hp : (p.map Prod.fst).Nodup) {i : I} (h : i ∈ p.map Prod.fst) : st ν w i (loop χ p) = u • loop χ p := by
  obtain ⟨⟨j, s⟩, hq, rfl⟩ := List.mem_map.1 h
  obtain ⟨p1, p2, rfl⟩ := List.append_of_mem hq
  rw [List.map_append, List.map_cons, List.nodup_append] at hp
  have h1 : j ∉ p1.map Prod.fst := fun e => hp.2.2 j e j (by simp) rfl
  have h2 : j ∉ p2.map Prod.fst := (List.nodup_cons.1 hp.2.1).1
  ext z
  show ∫ g, w g * χ (hol (update z j (g * z j)) (p1 ++ (j, s) :: p2)) ∂ν = u * χ (hol z (p1 ++ (j, s) :: p2))
  simp only [hol_append, hol, hol_update h1, hol_update h2, update_self]
  cases s
  · have e : ∀ g, hol z p1 * (sgn false (g * z j) * hol z p2) = hol z p1 * (z j)⁻¹ * g⁻¹ * hol z p2 := fun g => by simp [sgn, mul_assoc]
    simp only [e]
    rw [hχ.step_inv]; simp [sgn, mul_assoc]
  · have e : ∀ g, hol z p1 * (sgn true (g * z j) * hol z p2) = hol z p1 * g * (z j * hol z p2) := fun g => by simp [sgn, mul_assoc]
    simp only [e]
    rw [hχ.step]; simp [sgn]

/-- **The mass of an orbit is its length.** -/
theorem steps_loop {w χ : C(G, ℝ)} {u : ℝ} (hw : ∫ g, w g ∂ν = 1) (hχ : Letter ν w χ u) {p : List (I × Bool)} (hp : (p.map Prod.fst).Nodup) : steps ν w Finset.univ.toList (loop χ p) = u ^ p.length • loop χ p := by
  have key : ∀ l : List I, steps ν w l (loop χ p) = (l.map fun i => if i ∈ (p.map Prod.fst).toFinset then u else 1).prod • loop χ p := by
    intro l
    induction l with
    | nil => simp [steps]
    | cons i l ih =>
      simp only [steps, ih, List.map_cons, List.prod_cons]
      rw [st_smul, mul_comm, mul_smul]
      by_cases h : i ∈ p.map Prod.fst
      · rw [st_loop_mem hχ hp h, if_pos (List.mem_toFinset.2 h)]
      · rw [st_loop_not hw χ h, if_neg (fun e => h (List.mem_toFinset.1 e)), one_smul]
  rw [key, Finset.prod_map_toList, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, List.toFinset_card_of_nodup hp, List.length_map]

theorem nrm_smul (c : ℝ) (f : C(I → G, ℝ)) : nrm ν (c • f) = c ^ 2 * nrm ν f := by
  unfold nrm
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by show (c * f z) ^ 2 = c ^ 2 * f z ^ 2; ring)

/-- An orbit is a state: its square has positive mean. -/
theorem nrm_loop_pos [ν.IsOpenPosMeasure] {χ : C(G, ℝ)} (h1 : χ 1 ≠ 0) (p : List (I × Bool)) : 0 < nrm ν (loop χ p) := by
  have hz : hol (1 : I → G) p = 1 := by
    induction p with
    | nil => rfl
    | cons q p ih => simp only [hol, ih, mul_one, Pi.one_apply]; unfold sgn; split_ifs <;> simp
  refine ((loop χ p).continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero (HasCompactSupport.of_compactSpace _) (fun z => sq_nonneg _) (x := 1) ?_
  show χ (hol 1 p) ^ 2 ≠ 0
  rw [hz]; exact pow_ne_zero 2 h1

/-- An orbit with at least one link has mean zero. -/
theorem integral_loop [ν.IsInvInvariant] {w χ : C(G, ℝ)} {u : ℝ} (hw : ∫ g, w g ∂ν = 1) (hχ : Letter ν w χ u) (hu : u ≠ 1) {p : List (I × Bool)} (hp : (p.map Prod.fst).Nodup) (hne : p ≠ []) : ∫ z, loop χ p z ∂pr ν I = 0 := by
  have h0 : ∫ x, χ x ∂ν = 0 := by
    have hc : Continuous fun q : G × G => w q.2 * χ (q.2 * q.1) := (w.continuous.comp continuous_snd).mul (χ.continuous.comp (continuous_snd.mul continuous_fst))
    have h1 : ∫ x, ∫ g, w g * χ (g * x) ∂ν ∂ν = u * ∫ x, χ x ∂ν := by
      have e : ∀ x, ∫ g, w g * χ (g * x) ∂ν = u * χ x := fun x => by simpa using hχ.step 1 x
      simp only [e, integral_const_mul]
    rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at h1
    simp only [integral_const_mul, integral_mul_left_eq_self (μ := ν) (fun x => χ x)] at h1
    rw [integral_mul_const, hw] at h1
    have : (1 - u) * ∫ x, χ x ∂ν = 0 := by linear_combination h1
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hu))
  obtain ⟨⟨j, s⟩, p2, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h2 : j ∉ p2.map Prod.fst := (List.nodup_cons.1 hp).1
  rw [← integral_av ν j]
  have e : ∀ z, av ν j (loop χ ((j, s) :: p2)) z = 0 := fun z => by
    rw [av_apply]
    simp only [loop_apply, hol, hol_update h2, update_self]
    rw [integral_mul_right_eq_self (μ := ν) (fun g => χ (sgn s g * hol z p2)) 1 |>.symm]
    cases s
    · have := integral_inv_eq_self (fun g => χ (g * hol z p2)) ν
      simp only [sgn, mul_one] at this ⊢
      simpa [integral_mul_right_eq_self (μ := ν) (fun g => χ g), h0] using this
    · simpa [sgn, h0] using integral_mul_right_eq_self (μ := ν) (fun g => χ g) (hol z p2)
  simp only [e, integral_zero]

end words

/-! ### Closed orbits on the slice -/

variable {L : ℕ}

/-- The boundary of the plaquette at `x` in the directions `i`, `j`. -/
def plaqPath (x : SliceSite L) (i j : Fin 3) : List (Lk L × Bool) := [((x, i), true), ((sliceShift x i, j), true), ((sliceShift x j, i), false), ((x, j), false)]

theorem plaqPath_nodup (hL : 1 < L) (x : SliceSite L) {i j : Fin 3} (hij : i ≠ j) : ((plaqPath x i j).map Prod.fst).Nodup := by
  have h1 := shift_ne hL x j
  have h2 := shift_ne hL x i
  simp [plaqPath, hij, Ne.symm hij, h1.symm, h2]

theorem hol_plaq_rot (g : SliceSite L → G) (z : Lk L → G) (x : SliceSite L) (i j : Fin 3) : hol (rot g z) (plaqPath x i j) = g x * hol z (plaqPath x i j) * (g x)⁻¹ := by
  have h : sliceShift (sliceShift x j) i = sliceShift (sliceShift x i) j := by simp only [sliceShift]; exact add_right_comm _ _ _
  simp only [plaqPath, hol, sgn, rot_apply, h, if_true, Bool.false_eq_true, if_false]
  group

theorem gaugeInv_plaq [NeZero L] {χ : C(G, ℝ)} (hc : ∀ g h, χ (g * h * g⁻¹) = χ h) (x : SliceSite L) (i j : Fin 3) : GaugeInv (loop χ (plaqPath x i j)) := fun g z => by
  rw [loop_apply, loop_apply, hol_plaq_rot, hc]

/-- **The plaquette is the lightest orbit**: a gauge invariant state of mean zero that pays exactly `u⁴`. -/
theorem plaq_loop [NeZero L] [ν.IsOpenPosMeasure] [ν.IsInvInvariant] (hL : 1 < L) {w χ : C(G, ℝ)} {u : ℝ} (hw : ∫ g, w g ∂ν = 1) (hχ : Letter ν w χ u) (hu : u ≠ 1) (hc : ∀ g h, χ (g * h * g⁻¹) = χ h) (h1 : χ 1 ≠ 0) (x : SliceSite L) {i j : Fin 3} (hij : i ≠ j) :
    GaugeInv (loop χ (plaqPath x i j)) ∧ ∫ z, loop χ (plaqPath x i j) z ∂pr ν (Lk L) = 0 ∧ 0 < nrm ν (loop χ (plaqPath x i j)) ∧ steps ν w Finset.univ.toList (loop χ (plaqPath x i j)) = u ^ 4 • loop χ (plaqPath x i j) :=
  ⟨gaugeInv_plaq hc x i j, integral_loop hw hχ hu (plaqPath_nodup hL x hij) (by simp [plaqPath]), nrm_loop_pos h1 _, steps_loop hw hχ (plaqPath_nodup hL x hij)⟩

/-- The site `n` steps along the direction `0`. -/
def at0 (L n : ℕ) : SliceSite L := Pi.single 0 (n : ZMod L)

theorem at0_shift (n : ℕ) : sliceShift (at0 L n) 0 = at0 L (n + 1) := by
  unfold sliceShift at0; rw [← Pi.single_add]; push_cast; rfl

/-- `n` links in a row in the direction `0`. -/
def linePath (L : ℕ) : ℕ → List (Lk L × Bool)
  | 0 => []
  | n + 1 => linePath L n ++ [((at0 L n, 0), true)]

theorem linePath_length (n : ℕ) : (linePath L n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [linePath, ih]

theorem mem_linePath {n : ℕ} {l : Lk L} (h : l ∈ (linePath L n).map Prod.fst) : ∃ k < n, l = (at0 L k, 0) := by
  induction n with
  | zero => simp [linePath] at h
  | succ n ih =>
    simp only [linePath, List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at h
    rcases h with h | h
    · obtain ⟨k, hk, e⟩ := ih h; exact ⟨k, by omega, e⟩
    · exact ⟨n, by omega, h⟩

theorem at0_ne {k n : ℕ} (hk : k < n) (hn : n < L) : at0 L n ≠ at0 L k := fun e => by
  have h := congrFun e 0
  simp only [at0, Pi.single_eq_same] at h
  have := cast_ne (L := L) (n := n - k) (by omega) (by omega)
  exact this (by rw [Nat.cast_sub hk.le, h, sub_self])

theorem linePath_nodup : ∀ {n : ℕ}, n ≤ L → ((linePath L n).map Prod.fst).Nodup
  | 0, _ => by simp [linePath]
  | n + 1, h => by
    simp only [linePath, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨linePath_nodup (by omega), by simp, fun a ha b hb e => ?_⟩
    obtain ⟨k, hk, rfl⟩ := mem_linePath ha
    rw [List.mem_singleton] at hb
    exact at0_ne hk (by omega) (congrArg Prod.fst (hb.symm.trans e.symm))

theorem hol_line_rot (g : SliceSite L → G) (z : Lk L → G) (n : ℕ) : hol (rot g z) (linePath L n) = g (at0 L 0) * hol z (linePath L n) * (g (at0 L n))⁻¹ := by
  induction n with
  | zero => simp [linePath, hol]
  | succ n ih =>
    simp only [linePath, hol_append, ih, hol, sgn, if_true, rot_apply, at0_shift, mul_one]
    group

theorem gaugeInv_line [NeZero L] {χ : C(G, ℝ)} (hc : ∀ g h, χ (g * h * g⁻¹) = χ h) : GaugeInv (loop χ (linePath L L)) := fun g z => by
  have e : at0 L L = at0 L 0 := by simp [at0]
  rw [loop_apply, loop_apply, hol_line_rot, e, hc]

theorem hol_line_flip (ζ : G) (z : Lk L → G) : ∀ n, n + 1 ≤ L → hol (flip ζ z) (linePath L (n + 1)) = ζ * hol z (linePath L (n + 1))
  | 0, _ => by simp [linePath, hol, sgn, flip, two, at0]
  | n + 1, h => by
    have h0 : (at0 L (n + 1)) 0 ≠ 0 := by simp only [at0, Pi.single_eq_same]; exact cast_ne (by omega) (by omega)
    have e : flip ζ z (at0 L (n + 1), 0) = z (at0 L (n + 1), 0) := by simp [flip, two, h0]
    rw [show linePath L (n + 1 + 1) = linePath L (n + 1) ++ [((at0 L (n + 1), 0), true)] from rfl, hol_append, hol_append, hol_line_flip ζ z n (by omega)]
    simp only [hol, sgn, if_true, e, mul_assoc]

/-- **The straight line around the torus is the lightest twisted orbit**: the flip multiplies it by `s`, and it pays exactly `u^L`. -/
theorem line_loop [NeZero L] [ν.IsOpenPosMeasure] {w χ : C(G, ℝ)} {u s : ℝ} (hw : ∫ g, w g ∂ν = 1) (hχ : Letter ν w χ u) (hc : ∀ g h, χ (g * h * g⁻¹) = χ h) (h1 : χ 1 ≠ 0) {ζ : G} (hs : ∀ g, χ (ζ * g) = s * χ g) :
    GaugeInv (loop χ (linePath L L)) ∧ (∀ z, loop χ (linePath L L) (flip ζ z) = s * loop χ (linePath L L) z) ∧ 0 < nrm ν (loop χ (linePath L L)) ∧ steps ν w Finset.univ.toList (loop χ (linePath L L)) = u ^ L • loop χ (linePath L L) := by
  refine ⟨gaugeInv_line hc, fun z => ?_, nrm_loop_pos h1 _, ?_⟩
  · obtain ⟨n, hn⟩ : ∃ n, L = n + 1 := ⟨L - 1, by have := NeZero.pos L; omega⟩
    have := hol_line_flip ζ z n (by omega)
    rw [← hn] at this
    rw [loop_apply, loop_apply, this, hs]
  · have := steps_loop hw hχ (linePath_nodup (L := L) le_rfl)
    rwa [linePath_length] at this

end RH.PrimeOrbits

end
