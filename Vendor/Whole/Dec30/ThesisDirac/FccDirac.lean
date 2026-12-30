import Vendor.Whole.Dec29.SpinSlip.SeaMixing
import Definitions.Def_RH_Lattice_ThermoPacking

/-!
# The hop between cells is Dirac's operator

Tom, 2026-12-30: "should be a focus here from the thesis mechanism to the mateh we have here on dirac". Fourth file of the folder.

**The thesis**, §10.3.1 and §10.3.2: Dirac's operator is not inside a cell, it is the hop between cells, on the face-centred cubic lattice with its 12 neighbours; Wilson's term removes the doubles.

**What the tree had**, used by name: Dirac's energy `RH.SpinSlip.ham`, its square and `energy`; the 12 neighbours `Thermo47.cuboct`. Wilson's operator for a quark with links is
`RH.QuarkPair.dirac`, on the hypercubic lattice. On this one the thesis has this Hamiltonian as a formula at each wave vector.

* `hopOp`: a sum over the 12 neighbours and a term at rest, on any field. **`hop_is_dirac`**: on a plane wave it is the tree's `ham` at the momentum `K = (1/8a) Σ_v v sin(a k·v)` and the mass `m + W`,
  `W = (r/8a) Σ_v (1 − cos(a k·v))`. **`fcc_sq`**: so its square is `|K|² + (m + W)²`.
* **`hop_parity`**: the field is written on `ℤ³`; the hops keep `x + y + z` even or odd, so `ℤ³` is two face-centred lattices that do not see each other. The lattice of the thesis is the even one.
* `tight`: `Σ_v vᵢvⱼ = 8δᵢⱼ`; from it **`light_cone`**: as the lattice gets fine the energy goes to `√(m² + k²)`, alike in every direction.
* **`massless_iff`**: for `r > 0` and `m = 0` the energy is zero exactly at `a k = π n` with the three whole numbers all even or all odd. **`one_massless_wave`**: on the face-centred lattice all these are one wave, the constant one. So there is one
  massless electron, of four components.
* **`zeros_of_hop`**: wherever else the hop's momentum is zero, Wilson's term is `3r/2a` or `2r/a`. So for `r ≠ 0` those copies get heavy as the lattice gets fine. Both occur: `extra_point`, at `k = (π/2a)(1, 1, 1)`, and `extra_line`, on a whole
  line through `(π/a, 0, 0)`.

**Triviality check.** `fcc_sq` is the tree's `ham_sq` at another momentum. The content is `hop_is_dirac`, `one_massless_wave` and `zeros_of_hop`. The time is continuous here and the matrices are put in; Wilson's `r` is any positive number,
so the thesis's `r = 3` is allowed and not selected.

Links on this lattice, light and colour, are in `FccLinks.lean` and `FccField.lean`.
What is not here: the 15 cells of level 167, which are another graph.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThesisDirac

open Real Filter Topology RH.SpinSlip RH.DiracTwistor Thermo47 Matrix

/-- `k · v` for a neighbour `v` of the face-centred cubic lattice. -/
def pair (k : Fin 3 → ℝ) (v : ℤ × ℤ × ℤ) : ℝ := k 0 * v.1 + k 1 * v.2.1 + k 2 * v.2.2

/-- The `i`-th coordinate of a neighbour. -/
def co (v : ℤ × ℤ × ℤ) : Fin 3 → ℤ := ![v.1, v.2.1, v.2.2]

/-- **The hop as a momentum**: `K_i = (1/8a) Σ_v v_i sin(a k·v)` over the 12 neighbours. -/
def hopMom (a : ℝ) (k : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => (∑ v ∈ cuboct, (co v i : ℝ) * sin (a * pair k v)) / (8 * a)

/-- **Wilson's term**: `W = (r/8a) Σ_v (1 − cos(a k·v))`. -/
def wil (a r : ℝ) (k : Fin 3 → ℝ) : ℝ := r / (8 * a) * ∑ v ∈ cuboct, (1 - cos (a * pair k v))

/-- **The electron that hops on the face-centred cubic lattice**, at the wave vector `k`: the tree's Dirac energy, at the hop's momentum
and with the mass raised by Wilson's term. -/
def fccHam (a r m : ℝ) (k : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ := ham (m + wil a r k) (hopMom a k)

/-- **Its square**: `|K|² + (m + W)²`. -/
theorem fcc_sq (a r m : ℝ) (k : Fin 3 → ℝ) :
    fccHam a r m k * fccHam a r m k = (((m + wil a r k) ^ 2 + dot (hopMom a k) (hopMom a k) : ℝ) : ℂ) • 1 := by
  rw [fccHam, ham_sq, energy_sq]

/-- The 12 neighbours see every direction alike: `Σ_v v_i v_j = 8 δ_ij`. -/
theorem tight (i j : Fin 3) : ∑ v ∈ cuboct, co v i * co v j = if i = j then 8 else 0 := by
  revert i j; decide +kernel

theorem pair_eq (k : Fin 3 → ℝ) (v : ℤ × ℤ × ℤ) : pair k v = ∑ j, k j * (co v j : ℝ) := by
  simp [pair, co, Fin.sum_univ_three]

/-- **The light cone, momentum**: as the lattice gets fine the hop's momentum is the wave vector. -/
theorem hopMom_tendsto (k : Fin 3 → ℝ) (i : Fin 3) : Tendsto (fun a => hopMom a k i) (𝓝[≠] 0) (𝓝 (k i)) := by
  have hd : HasDerivAt (fun a : ℝ => ∑ v ∈ cuboct, (co v i : ℝ) * sin (a * pair k v)) (∑ v ∈ cuboct, (co v i : ℝ) * pair k v) 0 := by
    refine HasDerivAt.fun_sum fun v _ => ?_
    have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (pair k v)).sin).const_mul (co v i : ℝ)
    simpa using h
  have hs : ∑ v ∈ cuboct, (co v i : ℝ) * pair k v = 8 * k i := by
    have t : ∀ j, ∑ v ∈ cuboct, (co v i : ℝ) * (co v j : ℝ) = if i = j then 8 else 0 := by
      intro j; have := tight i j; exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
    calc _ = ∑ v ∈ cuboct, ∑ j, k j * ((co v i : ℝ) * (co v j : ℝ)) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [pair_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, k j * ∑ v ∈ cuboct, (co v i : ℝ) * (co v j : ℝ) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
      _ = 8 * k i := by simp only [t]; simp [mul_comm]
  have h := (hasDerivAt_iff_tendsto_slope.1 hd).div_const 8
  rw [hs, mul_div_cancel_left₀ _ (by norm_num : (8 : ℝ) ≠ 0)] at h
  refine h.congr fun a => ?_
  simp only [slope_def_field, hopMom]
  simp; ring

/-- **The light cone, Wilson's term**: it goes to zero. -/
theorem wil_tendsto (r : ℝ) (k : Fin 3 → ℝ) : Tendsto (fun a => wil a r k) (𝓝[≠] 0) (𝓝 0) := by
  have hd : HasDerivAt (fun a : ℝ => ∑ v ∈ cuboct, (1 - cos (a * pair k v))) (∑ _v ∈ cuboct, (0 : ℝ)) 0 := by
    refine HasDerivAt.fun_sum fun v _ => ?_
    have h := (((hasDerivAt_id' (0 : ℝ)).mul_const (pair k v)).cos).const_sub 1
    simpa using h
  rw [Finset.sum_const_zero] at hd
  have h := (hasDerivAt_iff_tendsto_slope.1 hd).const_mul (r / 8)
  rw [mul_zero] at h
  refine h.congr fun a => ?_
  simp only [slope_def_field, wil]
  simp; ring

/-- **The energy of the hopping electron goes to `√(m² + k²)`.** -/
theorem light_cone (r m : ℝ) (k : Fin 3 → ℝ) :
    Tendsto (fun a => energy (m + wil a r k) (hopMom a k)) (𝓝[≠] 0) (𝓝 (energy m k)) := by
  have hK := hopMom_tendsto k
  have hW := (wil_tendsto r k).const_add m
  rw [add_zero] at hW
  unfold energy dot
  exact ((hW.pow 2).add ((((hK 0).mul (hK 0)).add ((hK 1).mul (hK 1))).add ((hK 2).mul (hK 2)))).sqrt

/-- Wilson's term is zero exactly when every hop is in phase. -/
theorem wil_eq_zero_iff {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : Fin 3 → ℝ) :
    wil a r k = 0 ↔ ∀ v ∈ cuboct, cos (a * pair k v) = 1 := by
  have hc : r / (8 * a) ≠ 0 := by positivity
  rw [wil, mul_eq_zero, or_iff_right hc, Finset.sum_eq_zero_iff_of_nonneg fun v _ => sub_nonneg.2 (cos_le_one _)]
  exact forall₂_congr fun v _ => by rw [sub_eq_zero, eq_comm]

/-- **One massless point.** With Wilson's term the electron without mass has energy zero exactly where every hop is in phase. -/
theorem massless_iff_phase {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : Fin 3 → ℝ) :
    energy (0 + wil a r k) (hopMom a k) = 0 ↔ ∀ v ∈ cuboct, cos (a * pair k v) = 1 := by
  rw [← wil_eq_zero_iff ha hr, zero_add]
  have hd := dot_self_nonneg (hopMom a k)
  constructor
  · intro h
    have h2 : wil a r k ^ 2 + dot (hopMom a k) (hopMom a k) = 0 := by rw [← energy_sq, h]; norm_num
    exact pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg (wil a r k)])
  · intro h
    have hp := (wil_eq_zero_iff ha hr k).1 h
    have hK : hopMom a k = 0 := by
      funext i
      have : ∀ v ∈ cuboct, (co v i : ℝ) * sin (a * pair k v) = 0 := fun v hv => by
        rw [sin_eq_zero_iff_cos_eq.2 (Or.inl (hp v hv)), mul_zero]
      simp [hopMom, Finset.sum_eq_zero this]
    rw [energy, h, hK]; simp [dot]

/-- **And that is the origin, up to the reciprocal lattice**, which is body-centred: `a k = π n` with the three whole numbers `n_i` all
even or all odd. -/
theorem massless_iff {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : Fin 3 → ℝ) :
    energy (0 + wil a r k) (hopMom a k) = 0 ↔
      ∃ n : Fin 3 → ℤ, (∀ i, a * k i = π * n i) ∧ n 0 % 2 = n 1 % 2 ∧ n 1 % 2 = n 2 % 2 := by
  rw [massless_iff_phase ha hr]
  have hπ := pi_pos.ne'
  constructor
  · intro h
    have c : ∀ v ∈ cuboct, ∃ z : ℤ, (z : ℝ) * (2 * π) = a * pair k v := fun v hv => (cos_eq_one_iff _).1 (h v hv)
    obtain ⟨p, hp⟩ := c (1, 1, 0) (by decide +kernel)
    obtain ⟨q, hq⟩ := c (1, -1, 0) (by decide +kernel)
    obtain ⟨s, hs⟩ := c (0, 1, 1) (by decide +kernel)
    simp only [pair, Int.cast_one, Int.cast_zero, Int.cast_neg] at hp hq hs
    refine ⟨![p + q, p - q, 2 * s - (p - q)], ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp; omega
    · simp; omega
  · rintro ⟨n, hn, h01, h12⟩ v hv
    have key : a * pair k v = π * ((n 0 * v.1 + n 1 * v.2.1 + n 2 * v.2.2 : ℤ) : ℝ) := by
      have h0 := hn 0; have h1 := hn 1; have h2 := hn 2
      push_cast; rw [pair]
      linear_combination (v.1 : ℝ) * h0 + (v.2.1 : ℝ) * h1 + (v.2.2 : ℝ) * h2
    have hv2 : (v.1 + v.2.1 + v.2.2) % 2 = 0 := by
      have : ∀ v ∈ cuboct, (v.1 + v.2.1 + v.2.2) % 2 = 0 := by decide +kernel
      exact this v hv
    obtain ⟨z, hz⟩ : ∃ z, n 0 * v.1 + n 1 * v.2.1 + n 2 * v.2.2 = 2 * z := by
      obtain ⟨u, hu⟩ : ∃ u, n 1 = n 0 + 2 * u := ⟨(n 1 - n 0) / 2, by omega⟩
      obtain ⟨w, hw⟩ : ∃ w, n 2 = n 0 + 2 * w := ⟨(n 2 - n 0) / 2, by omega⟩
      obtain ⟨t, ht⟩ : ∃ t, v.1 + v.2.1 + v.2.2 = 2 * t := ⟨(v.1 + v.2.1 + v.2.2) / 2, by omega⟩
      exact ⟨n 0 * t + u * v.2.1 + w * v.2.2, by rw [hu, hw]; linear_combination (n 0) * ht⟩
    rw [cos_eq_one_iff]
    exact ⟨z, by rw [key, hz]; push_cast; ring⟩

/-- **On the face-centred lattice all these are one wave**: at every site with `x + y + z` even the phase is 1. -/
theorem one_massless_phase {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {k : Fin 3 → ℝ} (h : energy (0 + wil a r k) (hopMom a k) = 0)
    {x : ℤ × ℤ × ℤ} (hx : (x.1 + x.2.1 + x.2.2) % 2 = 0) : ∃ z : ℤ, a * pair k x = z * (2 * π) := by
  obtain ⟨n, hn, h01, h12⟩ := (massless_iff ha hr k).1 h
  obtain ⟨u, hu⟩ : ∃ u, n 1 = n 0 + 2 * u := ⟨(n 1 - n 0) / 2, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, n 2 = n 0 + 2 * w := ⟨(n 2 - n 0) / 2, by omega⟩
  obtain ⟨t, ht⟩ : ∃ t, x.1 + x.2.1 + x.2.2 = 2 * t := ⟨(x.1 + x.2.1 + x.2.2) / 2, by omega⟩
  have hz : n 0 * x.1 + n 1 * x.2.1 + n 2 * x.2.2 = 2 * (n 0 * t + u * x.2.1 + w * x.2.2) := by rw [hu, hw]; linear_combination (n 0) * ht
  refine ⟨n 0 * t + u * x.2.1 + w * x.2.2, ?_⟩
  have h0 := hn 0; have h1 := hn 1; have h2 := hn 2
  have hz' : (n 0 : ℝ) * x.1 + n 1 * x.2.1 + n 2 * x.2.2 = 2 * ((n 0 * t + u * x.2.1 + w * x.2.2 : ℤ) : ℝ) := by exact_mod_cast hz
  rw [pair]
  linear_combination (x.1 : ℝ) * h0 + (x.2.1 : ℝ) * h1 + (x.2.2 : ℝ) * h2 + π * hz'

/-! ## Every zero of the hop's momentum -/

theorem sum12 (f : ℤ × ℤ × ℤ → ℝ) : ∑ v ∈ cuboct, f v = f (1, 1, 0) + f (1, -1, 0) + f (-1, 1, 0) + f (-1, -1, 0) + f (1, 0, 1) + f (1, 0, -1) + f (-1, 0, 1) +
    f (-1, 0, -1) + f (0, 1, 1) + f (0, 1, -1) + f (0, -1, 1) + f (0, -1, -1) := by
  have h : cuboct = {(1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0), (1, 0, 1), (1, 0, -1), (-1, 0, 1), (-1, 0, -1), (0, 1, 1), (0, 1, -1), (0, -1, 1), (0, -1, -1)} := by
    decide +kernel
  rw [h]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

/-- Wilson's term in closed form. -/
theorem wil_closed (a r : ℝ) (k : Fin 3 → ℝ) : wil a r k =
    r / (2 * a) * (3 - (cos (a * k 0) * cos (a * k 1) + cos (a * k 1) * cos (a * k 2) + cos (a * k 2) * cos (a * k 0))) := by
  rw [wil, sum12]
  simp only [pair, Int.cast_one, Int.cast_neg, Int.cast_zero, mul_one, mul_zero, mul_neg, add_zero, zero_add, mul_add, cos_add, cos_neg, sin_neg]
  ring

/-- The hop's momentum in closed form: `K₀ = sin x (cos y + cos z)/2a`, and round the circle. -/
theorem hopMom_closed (a : ℝ) (k : Fin 3 → ℝ) :
    hopMom a k 0 = sin (a * k 0) * (cos (a * k 1) + cos (a * k 2)) / (2 * a) ∧ hopMom a k 1 = sin (a * k 1) * (cos (a * k 2) + cos (a * k 0)) / (2 * a) ∧
      hopMom a k 2 = sin (a * k 2) * (cos (a * k 0) + cos (a * k 1)) / (2 * a) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [hopMom, sum12] <;>
    simp only [co, pair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val, Int.cast_one, Int.cast_neg,
      Int.cast_zero, mul_one, one_mul, zero_mul, neg_mul, mul_zero, mul_neg, add_zero, zero_add, mul_add, sin_add, cos_neg, sin_neg] <;> ring

/-- **Every zero of the hop's momentum**: Wilson's term is there `0`, `3r/2a` or `2r/a`. The first is the massless electron (`massless_iff`); the others grow without bound as the lattice gets fine. -/
theorem zeros_of_hop {a : ℝ} (ha : 0 < a) (r : ℝ) {k : Fin 3 → ℝ} (h : hopMom a k = 0) : wil a r k = 0 ∨ wil a r k = 3 * r / (2 * a) ∨ wil a r k = 2 * r / a := by
  obtain ⟨h0, h1, h2⟩ := hopMom_closed a k
  rw [h] at h0 h1 h2
  have hd : (2 * a) ≠ 0 := by positivity
  have z : ∀ {s c : ℝ}, (0 : Fin 3 → ℝ) 0 = s * c / (2 * a) → s = 0 ∨ c = 0 := fun e => by
    rw [Pi.zero_apply, eq_comm, div_eq_zero_iff] at e; exact mul_eq_zero.1 (e.resolve_right hd)
  have p0 := sin_sq_add_cos_sq (a * k 0); have p1 := sin_sq_add_cos_sq (a * k 1); have p2 := sin_sq_add_cos_sq (a * k 2)
  have hW := wil_closed a r k
  have q0 := z h0; have q1 := z h1; have q2 := z h2
  set x := cos (a * k 0); set y := cos (a * k 1); set w := cos (a * k 2)
  -- it is enough to know `S = xy + yw + wx`
  have fin : x * y + y * w + w * x = 3 ∨ x * y + y * w + w * x = 0 ∨ x * y + y * w + w * x = -1 → wil a r k = 0 ∨ wil a r k = 3 * r / (2 * a) ∨ wil a r k = 2 * r / a := by
    rintro (e | e | e) <;> rw [hW, e]
    · left; ring
    · right; left; ring
    · right; right; field_simp; ring
  have unit : ∀ s c : ℝ, s ^ 2 + c ^ 2 = 1 → s = 0 → c = 1 ∨ c = -1 := by
    intro s c e e0
    have e1 : (c - 1) * (c + 1) = 0 := by rw [e0] at e; linear_combination e
    rcases mul_eq_zero.1 e1 with e2 | e2
    · left; linarith
    · right; linarith
  apply fin
  rcases q0 with s0 | c0 <;> rcases q1 with s1 | c1 <;> rcases q2 with s2 | c2
  · rcases unit _ _ p0 s0 with e0 | e0 <;> rcases unit _ _ p1 s1 with e1 | e1 <;> rcases unit _ _ p2 s2 with e2 | e2 <;> rw [e0, e1, e2] <;> norm_num
  · right; right; rcases unit _ _ p0 s0 with e0 | e0 <;> rw [e0] at c2 ⊢ <;> have : y = _ := eq_neg_of_add_eq_zero_right c2 <;> rw [this] <;> ring
  · right; right; rcases unit _ _ p0 s0 with e0 | e0 <;> rw [e0] at c1 ⊢ <;> have : w = _ := eq_neg_of_add_eq_zero_left c1 <;> rw [this] <;> ring
  · right; right; rcases unit _ _ p0 s0 with e0 | e0 <;> rw [e0] at c1 c2 ⊢ <;> have : w = _ := eq_neg_of_add_eq_zero_left c1 <;> have h3 : y = _ := eq_neg_of_add_eq_zero_right c2 <;> rw [this, h3] <;> ring
  · right; right; rcases unit _ _ p1 s1 with e1 | e1 <;> rw [e1] at c0 ⊢ <;> have : w = _ := eq_neg_of_add_eq_zero_right c0 <;> rw [this] <;> ring
  · right; right; rcases unit _ _ p1 s1 with e1 | e1 <;> rw [e1] at c0 c2 ⊢ <;> have : w = _ := eq_neg_of_add_eq_zero_right c0 <;> have h3 : x = _ := eq_neg_of_add_eq_zero_left c2 <;> rw [this, h3] <;> ring
  · right; right; rcases unit _ _ p2 s2 with e2 | e2 <;> rw [e2] at c0 c1 ⊢ <;> have : y = _ := eq_neg_of_add_eq_zero_left c0 <;> have h3 : x = _ := eq_neg_of_add_eq_zero_right c1 <;> rw [this, h3] <;> ring
  · right; left
    have hx : x = 0 := by linarith
    have hy : y = 0 := by linarith
    have hw : w = 0 := by linarith
    rw [hx, hy, hw]; ring

/-- The value `3r/2a` occurs. -/
theorem extra_point {a : ℝ} (ha : 0 < a) (r : ℝ) : hopMom a (fun _ => π / 2 / a) = 0 ∧ wil a r (fun _ => π / 2 / a) = 3 * r / (2 * a) := by
  have e : a * (π / 2 / a) = π / 2 := by field_simp
  obtain ⟨h0, h1, h2⟩ := hopMom_closed a (fun _ => π / 2 / a)
  constructor
  · funext i; fin_cases i <;> simp [h0, h1, h2, e]
  · rw [wil_closed]; simp only [e, cos_pi_div_two]; ring

/-- The value `2r/a` occurs, on a whole line. -/
theorem extra_line {a : ℝ} (ha : 0 < a) (r t : ℝ) : hopMom a ![π / a, t / a, 0] = 0 ∧ wil a r ![π / a, t / a, 0] = 2 * r / a := by
  have e0 : a * (![π / a, t / a, 0] : Fin 3 → ℝ) 0 = π := by simp; field_simp
  have e1 : a * (![π / a, t / a, 0] : Fin 3 → ℝ) 1 = t := by simp; field_simp
  have e2 : a * (![π / a, t / a, 0] : Fin 3 → ℝ) 2 = 0 := by simp
  obtain ⟨h0, h1, h2⟩ := hopMom_closed a ![π / a, t / a, 0]
  rw [e0, e1, e2] at h0 h1 h2
  constructor
  · funext i; fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  · rw [wil_closed, e0, e1, e2, cos_pi, cos_zero]; field_simp; ring

/-! ## The hop in space -/

/-- What one hop to the neighbour `v` does to the four components. -/
def step (a r : ℝ) (v : ℤ × ℤ × ℤ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (-Complex.I / (8 * a) : ℂ) • (gam 0 * ((v.1 : ℂ) • gam 1 + (v.2.1 : ℂ) • gam 2 + (v.2.2 : ℂ) • gam 3)) - (r / (8 * a) : ℂ) • gam 0

/-- **Dirac's operator as the hop between cells**: on fields over the lattice, a sum over the 12 neighbours and a term at rest. No derivative. -/
def hopOp (a r m : ℝ) (ψ : ℤ × ℤ × ℤ → Fin 4 → ℂ) (x : ℤ × ℤ × ℤ) : Fin 4 → ℂ :=
  ∑ v ∈ cuboct, step a r v *ᵥ ψ (x + v) + ((m + 12 * (r / (8 * a)) : ℝ) : ℂ) • (gam 0 *ᵥ ψ x)

/-- **The hops keep the parity of `x + y + z`**: a field that is zero on the even sites stays so. So `ℤ³` is two face-centred lattices side by side. -/
theorem hop_parity (a r m : ℝ) {ψ : ℤ × ℤ × ℤ → Fin 4 → ℂ} {e : ℤ} (h : ∀ x : ℤ × ℤ × ℤ, (x.1 + x.2.1 + x.2.2) % 2 = e % 2 → ψ x = 0)
    {x : ℤ × ℤ × ℤ} (hx : (x.1 + x.2.1 + x.2.2) % 2 = e % 2) : hopOp a r m ψ x = 0 := by
  have hv : ∀ v ∈ cuboct, (v.1 + v.2.1 + v.2.2) % 2 = 0 := by decide +kernel
  have h1 : ∀ v ∈ cuboct, step a r v *ᵥ ψ (x + v) = 0 := fun v hv' => by
    have := hv v hv'
    rw [h (x + v) (by simp only [Prod.fst_add, Prod.snd_add]; omega), Matrix.mulVec_zero]
  rw [hopOp, Finset.sum_eq_zero h1, h x hx, Matrix.mulVec_zero, smul_zero, add_zero]

/-- The plane wave with the wave vector `k`. -/
def planeWave (a : ℝ) (k : Fin 3 → ℝ) (u : Fin 4 → ℂ) (x : ℤ × ℤ × ℤ) : Fin 4 → ℂ := Complex.exp ((a * pair k x : ℝ) * Complex.I) • u

/-- **One massless electron**: on the face-centred lattice every wave of energy zero is the constant one. -/
theorem one_massless_wave {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {k : Fin 3 → ℝ} (h : energy (0 + wil a r k) (hopMom a k) = 0) (u : Fin 4 → ℂ)
    {x : ℤ × ℤ × ℤ} (hx : (x.1 + x.2.1 + x.2.2) % 2 = 0) : planeWave a k u x = u := by
  obtain ⟨z, hz⟩ := one_massless_phase ha hr h hx
  rw [planeWave, hz]
  have : ((z * (2 * π) : ℝ) : ℂ) * Complex.I = z * (2 * π * Complex.I) := by push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I, one_smul]

/-- The 12 neighbours come in opposite pairs: an odd sum over them is zero. -/
theorem odd_sum (f : ℤ × ℤ × ℤ → ℂ) (hf : ∀ v, f (-v) = -f v) : ∑ v ∈ cuboct, f v = 0 := by
  have hneg : ∀ v ∈ cuboct, -v ∈ cuboct := by decide +kernel
  have h : ∑ v ∈ cuboct, f v = ∑ v ∈ cuboct, f (-v) :=
    Finset.sum_nbij' (fun v => -v) (fun v => -v) hneg hneg (by simp) (by simp) (by simp)
  simp only [hf, Finset.sum_neg_distrib] at h
  have h2 : (2 : ℂ) * ∑ v ∈ cuboct, f v = 0 := by linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

theorem pair_neg (k : Fin 3 → ℝ) (v : ℤ × ℤ × ℤ) : pair k (-v) = -pair k v := by simp [pair]; ring

theorem pair_add (k : Fin 3 → ℝ) (x v : ℤ × ℤ × ℤ) : pair k (x + v) = pair k x + pair k v := by simp [pair]; ring

theorem phase_sum (a : ℝ) (k : Fin 3 → ℝ) :
    ∑ v ∈ cuboct, Complex.exp ((a * pair k v : ℝ) * Complex.I) = ((∑ v ∈ cuboct, cos (a * pair k v) : ℝ) : ℂ) := by
  have h : ∑ v ∈ cuboct, ((sin (a * pair k v) : ℝ) : ℂ) = 0 := odd_sum _ fun v => by rw [pair_neg, mul_neg, sin_neg, Complex.ofReal_neg]
  simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Finset.sum_add_distrib, ← Finset.sum_mul, h, zero_mul, add_zero]
  push_cast; rfl

theorem phase_sum_co (a : ℝ) (k : Fin 3 → ℝ) (i : Fin 3) :
    ∑ v ∈ cuboct, Complex.exp ((a * pair k v : ℝ) * Complex.I) * (co v i : ℂ) =
      ((∑ v ∈ cuboct, (co v i : ℝ) * sin (a * pair k v) : ℝ) : ℂ) * Complex.I := by
  have h : ∑ v ∈ cuboct, ((cos (a * pair k v) : ℝ) : ℂ) * (co v i : ℂ) = 0 := odd_sum _ fun v => by
    have : co (-v) i = -co v i := by fin_cases i <;> simp [co]
    rw [pair_neg, mul_neg, cos_neg, this]; push_cast; ring
  have e : ∀ v, Complex.exp ((a * pair k v : ℝ) * Complex.I) * (co v i : ℂ) =
      ((cos (a * pair k v) : ℝ) : ℂ) * (co v i : ℂ) + (((co v i : ℝ) * sin (a * pair k v) : ℝ) : ℂ) * Complex.I := fun v => by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
  simp only [e, Finset.sum_add_distrib, h, zero_add, ← Finset.sum_mul]
  push_cast; rfl

/-- All the hops together, each with its phase. -/
theorem hop_symbol {a : ℝ} (ha : a ≠ 0) (r m : ℝ) (k : Fin 3 → ℝ) :
    ∑ v ∈ cuboct, Complex.exp ((a * pair k v : ℝ) * Complex.I) • step a r v + ((m + 12 * (r / (8 * a)) : ℝ) : ℂ) • gam 0 = fccHam a r m k := by
  have h12 : (cuboct.card : ℝ) = 12 := by
    have : cuboct.card = 12 := by decide +kernel
    exact_mod_cast this
  have hW : wil a r k = r / (8 * a) * (12 - ∑ v ∈ cuboct, cos (a * pair k v)) := by
    rw [wil, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, h12, mul_one]
  have hK : ∀ i, ((hopMom a k i : ℝ) : ℂ) = -Complex.I / (8 * a) * ∑ v ∈ cuboct, Complex.exp ((a * pair k v : ℝ) * Complex.I) * (co v i : ℂ) := fun i => by
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    rw [phase_sum_co, hopMom]; push_cast; field_simp
    rw [Complex.I_sq]; ring
  have hstep : ∀ v, Complex.exp ((a * pair k v : ℝ) * Complex.I) • step a r v =
      (-Complex.I / (8 * a) * (Complex.exp ((a * pair k v : ℝ) * Complex.I) * (co v 0 : ℂ))) • (gam 0 * gam 1) +
      (-Complex.I / (8 * a) * (Complex.exp ((a * pair k v : ℝ) * Complex.I) * (co v 1 : ℂ))) • (gam 0 * gam 2) +
      (-Complex.I / (8 * a) * (Complex.exp ((a * pair k v : ℝ) * Complex.I) * (co v 2 : ℂ))) • (gam 0 * gam 3) -
      ((r / (8 * a) : ℂ) * Complex.exp ((a * pair k v : ℝ) * Complex.I)) • gam 0 := fun v => by
    simp only [step, co, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_add, mul_smul_comm]
    module
  simp only [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum, ← hK, phase_sum]
  rw [fccHam, ham, hW]
  simp only [mul_add, mul_smul_comm, mul_one]
  push_cast
  module

/-- **The hop between cells is Dirac's operator**: on a plane wave the nearest-neighbour operator is the tree's Dirac energy at the hop's
momentum, with Wilson's mass. -/
theorem hop_is_dirac {a : ℝ} (ha : a ≠ 0) (r m : ℝ) (k : Fin 3 → ℝ) (u : Fin 4 → ℂ) (x : ℤ × ℤ × ℤ) :
    hopOp a r m (planeWave a k u) x = fccHam a r m k *ᵥ planeWave a k u x := by
  have e : ∀ v, planeWave a k u (x + v) = Complex.exp ((a * pair k v : ℝ) * Complex.I) • planeWave a k u x := fun v => by
    rw [planeWave, planeWave, smul_smul, ← Complex.exp_add, pair_add]
    congr 2; push_cast; ring
  rw [← hop_symbol ha, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, hopOp]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by rw [e, Matrix.mulVec_smul, Matrix.smul_mulVec]

end RH.ThesisDirac
