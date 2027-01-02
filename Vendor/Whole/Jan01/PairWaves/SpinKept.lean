import Vendor.Whole.Jan01.PairWaves.SpinRead

/-!
# A body that falls keeps its spin, because Einstein's equations hold outside it

Tom, 2027-01-02: "Derive the spin".

* `spinField S z`: the field of a spin `S` on the path `z`, the drag `−2 S × x/r³` between time and space. It is the third potential `V = ½ S × x/r³` of `slowMetric`. `spin_mom`: its density of momentum is the slope of the drag.
* `SpinningBody g h z S`: a small body with a spin, in coordinates of one who falls freely where it is. `g` is the metric of all the others, `h` the field of the body to the first order: off the path `h` on top of `g` changes the Ricci tensor by nothing; it is at most of the size of one over the square of the distance; and its drag is that of the spin `S` up to what is of the size of one over the distance. So the body can have any mass.
* **`spin_balance`**: in a shell of the size `σ τ`, for the time `τ`, the spin changes by less than a number times `(σ + τ + τ/σ) τ`. `pinch`: what does so has no rate at the start.
* **`spin_kept`**: for one who falls freely where the body is, its spin does not change.

`SpinAtRest.lean` has such a body, with any mass and any spin. `SpinCarried.lean` takes the theorem to all coordinates.

**What it teaches.** A body that spins is a gyroscope for no reason of its own: the field equations outside it hold its axis, whatever it is made of. The bending of space by the others could only turn it through the part of the field that is left out at the event, and the two limits pinch that to nothing.

**Put in.** The field of the body to the first order, with the metric of the others exact. No shape: a body longer one way than another is turned by the tide of the others, and its field falls off faster than is allowed here.
**What it is not.** The path. A spin in the tide of the others is pushed aside (Mathisson and Papapetrou), so `SpinningBody` asks only that the body is at rest at the event and does not say how it moves on; that push is not computed.
**Triviality check.** The law is Papapetrou's of 1951, and for a body that shrinks Gralla and Wald's of 2008. New in the tree is the theorem. The bounds are those of `body_balance`, with one power of the distance more in the field and one in the lever.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology MeasureTheory Set RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.Linearised
open scoped ContDiff

/-! ## 1. A body with a spin -/

/-- The drag of the spin `S` on the path `z`, as the third potential of `slowMetric`: `½ S × x/r³`. -/
def spinV (S z : ℝ → Coord 3) : Fin 4 → Coord 4 → ℝ := Fin.cases (fun _ => 0) fun i q => -(1 / 4) * whirl (S (q 0)) (farK z) i q

/-- **The field of a spin `S` on the path `z`**: the drag `−2 S × x/r³` between time and space, and nothing else. -/
def spinField (S z : ℝ → Coord 3) (a b : Fin 4) (q : Coord 4) : ℝ := partB (spinV S z) a b q

section field
variable {S z : ℝ → Coord 3} {q : Coord 4}

theorem spinField_eq (S z : ℝ → Coord 3) (i j : Fin 3) (q : Coord 4) : spinField S z i.succ 0 q = whirl (S (q 0)) (farK z) i q ∧ spinField S z 0 i.succ q = whirl (S (q 0)) (farK z) i q ∧ spinField S z i.succ j.succ q = 0 ∧ spinField S z 0 0 q = 0 := by
  have h := Fin.succ_ne_zero i; have h' := Fin.succ_ne_zero j
  have v : spinV S z i.succ q = -(1 / 4) * whirl (S (q 0)) (farK z) i q := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [spinField, partB, h, h', if_true, if_false, v] <;> ring

/-- How a drag changes in space: the spin stands, the slope of `1/r` changes. -/
theorem whirl_d {s : ℝ → Coord 3} (hs : ∀ i, ContDiff ℝ ∞ fun t => s t i) {k : Coord 4 → ℝ} (hk : ContDiffAt ℝ 2 k q) (i : Fin 3) {a : Fin 4} (ha : a ≠ 0) :
    coordPartial a (fun q => whirl (s (q 0)) k i q) q = 2 * (s (q 0) (i + 1) * coordPartial a (coordPartial (i + 2).succ k) q - s (q 0) (i + 2) * coordPartial a (coordPartial (i + 1).succ k) q) := by
  have d := fun b => differentiableAt_coordPartial hk b
  have c : ∀ i, DifferentiableAt ℝ (fun q : Coord 4 => s (q 0) i) q := fun i => (clocked_smooth (hs i)).contDiffAt.differentiableAt (by simp)
  unfold whirl
  rw [coordPartial_const_mul, coordPartial_sub ((c _).fun_mul (d _)) ((c _).fun_mul (d _)), clocked_mul (hs _) (d _) ha, clocked_mul (hs _) (d _) ha]

/-- **The density of momentum of a spin's field** is the slope of its drag. -/
theorem spin_mom (hz : ContDiff ℝ ∞ z) (hS : ContDiff ℝ ∞ S) (h : far2 z q ≠ 0) (i j : Fin 3) :
    mom0 i.succ j.succ (fun x a b => coordPartial x (spinField S z a b) q) = -coordPartial j.succ (fun q => whirl (S (q 0)) (farK z) i q) q := by
  have K := (farK_smooth hz h).of_le two_inf
  have hs := comp_smooth hS
  have e1 : ∀ i, spinField S z (Fin.succ i) 0 = fun q => whirl (S (q 0)) (farK z) i q := fun i => funext fun q => (spinField_eq S z i 0 q).1
  have e2 : ∀ i, spinField S z 0 (Fin.succ i) = fun q => whirl (S (q 0)) (farK z) i q := fun i => funext fun q => (spinField_eq S z i 0 q).2.1
  have e3 : ∀ i j : Fin 3, spinField S z i.succ j.succ = fun _ => 0 := fun i j => funext fun q => (spinField_eq S z i j q).2.2.1
  have e4 : spinField S z 0 0 = fun _ => 0 := funext fun q => (spinField_eq S z 0 0 q).2.2.2
  have c : ∀ a b, coordPartial a (coordPartial b (farK z)) q = coordPartial b (coordPartial a (farK z)) q := fun a b => Covariance.coordPartial_comm K a b
  have div : coordPartial 1 (spinField S z 0 1) q + coordPartial 2 (spinField S z 0 2) q + coordPartial 3 (spinField S z 0 3) q = 0 := by
    have d1 := whirl_d (q := q) hs K 0 (a := 1) (by decide); have d2 := whirl_d (q := q) hs K 1 (a := 2) (by decide); have d3 := whirl_d (q := q) hs K 2 (a := 3) (by decide)
    have f1 : spinField S z 0 1 = _ := e2 0; have f2 : spinField S z 0 2 = _ := e2 1; have f3 : spinField S z 0 3 = _ := e2 2
    rw [f1, f2, f3, d1, d2, d3]
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl,
      show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl]
    rw [c 2 1, c 3 1, c 3 2]; ring
  have n0 : ∀ i j : Fin 3, coordPartial 0 (spinField S z i.succ j.succ) q = 0 := fun i j => by rw [e3]; exact coordPartial_const _ _ _
  have n1 : coordPartial 0 (spinField S z 1 1) q = 0 := n0 0 0
  have n2 : coordPartial 0 (spinField S z 2 2) q = 0 := n0 1 1
  have n3 : coordPartial 0 (spinField S z 3 3) q = 0 := n0 2 2
  have n4 : coordPartial 0 (spinField S z 0 0) q = 0 := by rw [e4]; exact coordPartial_const _ _ _
  simp only [mom0, barS, spur, n0, n1, n2, n3, n4, div, e1]
  split_ifs <;> ring
end field

/-- The density of momentum does not see all the changes: only those in time, and those of the entries between time and space. -/
theorem mom0_sees (i j : Fin 3) (P : Jet1) : mom0 i.succ j.succ P = mom0 i.succ j.succ fun x a b => if x = 0 ∨ (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0) then P x a b else 0 := by
  fin_cases i <;> fin_cases j <;> simp [mom0, barS, spur]

/-- **A small body with a spin, in the coordinates of one who falls freely where it is.** `g` is the metric of all the others. `h` is the field of the body, to the first order: outside the body the vacuum equations go on to hold with it. It is at most of the size of one over the square of the distance, as the field of a spin is, and its changes of that over the distance once and twice more.
Near the body its drag is that of the spin `S`, up to what is of the size of one over the distance. So the body can have any mass too, and it need not fall freely: a spin in the tide of the others is pushed. Nothing is said of the body itself. -/
structure SpinningBody (g h : MetricField 4) (z S : ℝ → Coord 3) : Prop where
  normal : NormalAt g
  path : ContDiff ℝ ∞ z
  here : z 0 = 0
  rest : ∀ i, deriv (fun t => z t i) 0 = 0
  spin : ContDiff ℝ ∞ S
  symm : ∀ q, (h q).IsSymm
  near : ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ q : Coord 4, ‖q‖ < r₀ → far2 z q ≠ 0 → (∀ a b, ContDiffAt ℝ ∞ (fun p => h p a b) q) ∧
    (∀ k j, HasDerivAt (fun s : ℝ => ricci (fun p => g p + s • h p) k j q) 0 0) ∧
    (∀ a b, |h q a b| ≤ C * farK z q ^ 2) ∧ (∀ c a b, |coordPartial c (fun p => h p a b) q| ≤ C * farK z q ^ 3) ∧ (∀ c d a b, |coordPartial c (coordPartial d fun p => h p a b) q| ≤ C * farK z q ^ 4) ∧
    (∀ i : Fin 3, |h q i.succ 0 - spinField S z i.succ 0 q| ≤ C * (1 + q 0 ^ 2 * farK z q) * farK z q) ∧
    ∀ c a b, (c = 0 ∨ (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0)) → |coordPartial c (fun p => h p a b - spinField S z a b p) q| ≤ C * (1 + q 0 ^ 2 * farK z q) * farK z q ^ 2

/-! ## 2. The balance of its spin -/

section balance
variable {g h : MetricField 4} {z S : ℝ → Coord 3}

/-- **What the spin of a small body can do in a short time**, read in a shell of the size `σ τ`, for the time `τ`. -/
theorem spin_balance (b : SpinningBody g h z S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ n : Fin 3, 16 * Real.pi * |S τ n - S 0 n| ≤ C * (σ + τ + τ / σ) * τ := by
  obtain ⟨Cn, rn, Cn1, rn0, rn1, N⟩ := normal_sized b.normal
  obtain ⟨Ch, rh, rh0, M⟩ := b.near
  obtain ⟨K, δ, K0, δ0, Z⟩ := path_small b.path b.here b.rest
  obtain ⟨B, B0, hB⟩ := lid_d_le
  choose L L0 hL using fun i j => (mom0_linear i j).bound
  obtain ⟨G, hG⟩ : ∃ G, G = ∑ i, ∑ j, L i j := ⟨_, rfl⟩
  have LS : ∀ i j, L i j ≤ G := fun i j => by
    rw [hG]; exact (Finset.single_le_sum (f := fun j => L i j) (fun j _ => L0 i j) (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, L i j) (fun i _ => Finset.sum_nonneg fun j _ => L0 i j) (Finset.mem_univ i))
  have S0 : 0 ≤ G := (L0 0 0).trans (LS 0 0)
  obtain ⟨A, hA⟩ : ∃ A, A = |Ch| := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact abs_nonneg _
  obtain ⟨P, hP⟩ : ∃ P, P = 70000 * Cn ^ 5 * A := ⟨_, rfl⟩
  have P0 : 0 ≤ P := by rw [hP]; positivity
  refine ⟨387072 * (B * P) + 4 * (3072 * (B * G * A) + 256 * (B * A)), by positivity, fun σ σ0 σ1 => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r, r = min rn rh := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact lt_min rn0 rh0
  refine ⟨min (min (δ / 4) (r / 7)) (σ / (90 * (K + 1))), by positivity, fun τ τ0 hτ n => ?_⟩
  have h1 : 4 * τ ≤ δ := by have := hτ.trans ((min_le_left _ _).trans (min_le_left _ _)); linarith
  have h2 : 7 * τ ≤ r := by have := hτ.trans ((min_le_left _ _).trans (min_le_right _ _)); linarith
  have h3 : 90 * (K + 1) * τ ≤ σ := by have := hτ.trans (min_le_right _ _); rw [le_div_iff₀ (by positivity)] at this; linarith
  have rle : r ≤ 1 := by rw [hr]; exact (min_le_left _ _).trans rn1
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = σ * τ := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by rw [hρ]; positivity
  have ρτ : ρ ≤ τ := by rw [hρ]; nlinarith
  have path : ∀ s, |s| ≤ 3 * τ → ‖z s‖ ≤ 1 / 10 * ρ := fun s hs => by
    refine (Z s (by linarith)).trans ?_
    have s2 : s ^ 2 ≤ (3 * τ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
    have := mul_le_mul_of_nonneg_left s2 K0
    have k : K * (3 * τ) ^ 2 ≤ (K + 1) * τ * 9 * τ := by nlinarith
    have k2 : (K + 1) * τ * 9 * τ ≤ 1 / 10 * σ * τ := by nlinarith
    rw [hρ]; linarith
  have nq : ∀ q : Coord 4, |q 0| ≤ 3 * τ → ‖space q‖ ≤ 6 * ρ → ‖q‖ < r := fun q a c => by
    have : ‖q‖ ≤ 6 * τ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
      refine Fin.cases ?_ (fun j => ?_) k
      · rw [Real.norm_eq_abs]; linarith
      · have := norm_le_pi_norm (space q) j; rw [space_apply] at this; linarith
    linarith
  have off' : ∀ q : Coord 4, |q 0| ≤ 3 * τ → 9 / 20 * ρ ≤ ‖space q‖ → space q ≠ z (q 0) := fun q a c => (farK_le (by positivity) c ((path _ a).trans (by linarith))).1
  have info := fun q a c d => M q ((nq q a d).trans_le (by rw [hr]; exact min_le_right _ _)) (far_ne (off' q a c))
  have hz := b.path
  have held : Held (ringField h ρ τ) := ⟨fun a c => annul_src ρ0 τ0 fun q e f k => (info q e f k).1 a c, fun q a c => by show annul ρ τ q * h q a c = annul ρ τ q * h q c a; rw [(b.symm q).apply c a]⟩
  have rs : Src fun q => annul ρ τ q * farK z q := annul_src ρ0 τ0 fun q e f _ => farK_smooth hz (far_ne (off' q e f))
  have Bρ : 0 ≤ B / ρ := by positivity
  have shell : ∀ t, |t| ≤ τ → ∀ y : Coord 3, ρ ≤ ‖y‖ → ‖y‖ ≤ 2 * ρ → annul ρ τ =ᶠ[𝓝 (ev t y)] fun _ => 1 := fun t ht y a c =>
    annul_one ρ0 τ0 (by rw [ev_zero]; linarith) (by rw [space_ev]; linarith) (by rw [space_ev]; linarith)
  have same : ∀ t, |t| ≤ τ → ∀ y : Coord 3, ρ ≤ ‖y‖ → ‖y‖ ≤ 2 * ρ → ∀ a c, (fun q => ringField h ρ τ q a c) =ᶠ[𝓝 (ev t y)] fun q => h q a c := fun t ht y e f a c => by
    filter_upwards [shell t ht y e f] with q hq; show annul ρ τ q * h q a c = _; rw [hq, one_mul]
  have Kb : ∀ t, |t| ≤ τ → ∀ y : Coord 3, ρ ≤ ‖y‖ → 0 < farK z (ev t y) ∧ farK z (ev t y) ≤ 2 / ρ := fun t ht y a =>
    (farK_le ρ0 (q := ev t y) (by rw [space_ev]; exact a) (by rw [ev_zero]; exact (path t (by linarith)).trans (by linarith))).2
  have inf' : ∀ t, |t| ≤ τ → ∀ y : Coord 3, ρ ≤ ‖y‖ → ‖y‖ ≤ 2 * ρ → _ := fun t ht y a c => info (ev t y) (by rw [ev_zero]; linarith) (by rw [space_ev]; linarith) (by rw [space_ev]; linarith)
  have out : ∀ t (y : Coord 3), ¬(ρ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ρ) → ∀ a, coordPartial a (lid ρ) (ev t y) = 0 := fun t y n a => lid_d_zero ρ0 (by
    rw [space_ev]; by_contra c; push Not at c; exact n c) a
  have arm : ∀ t (y : Coord 3), ‖y‖ ≤ 2 * ρ → ∀ l : Fin 3, |ev t y l.succ| ≤ 2 * ρ := fun t y a l => by rw [ev_succ]; exact (norm_le_pi_norm y l).trans a
  -- the push that turns
  have push : ∀ t, |t| ≤ τ → |slice (twist (lid ρ) (ringField h ρ τ) n) t| ≤ 387072 * (B * P) * (τ / σ) := fun t ht => by
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = P * (64 * τ ^ 2 / ρ ^ 4 + 16 * τ / ρ ^ 3 + 4 / ρ ^ 2) := ⟨_, rfl⟩
    have Q0 : 0 ≤ Q := by rw [hQ]; positivity
    have R : ∀ y : Coord 3, ρ ≤ ‖y‖ → ‖y‖ ≤ 2 * ρ → ∀ k j, |linRicci (eta 4) (ringField h ρ τ) k j (ev t y)| ≤ Q := fun y a c k j => by
      obtain ⟨s, v, z0, z1, z2, -⟩ := inf' t ht y a c
      have e : linRicci (eta 4) (ringField h ρ τ) k j (ev t y) = linRicci (eta 4) h k j (ev t y) := by
        have dd : ∀ x w a' c', coordPartial x (coordPartial w fun q => ringField h ρ τ q a' c') (ev t y) = coordPartial x (coordPartial w fun q => h q a' c') (ev t y) := fun x w a' c' =>
          Covariance.coordPartial_congr x (coordPartial_eventuallyEq (same t ht y a c a' c') w)
        simp only [linRicci, dd]
      have qn : ‖ev t y‖ ≤ 2 * τ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by
        refine Fin.cases ?_ (fun j => ?_) k
        · rw [ev_zero, Real.norm_eq_abs]; linarith
        · rw [ev_succ]; exact (norm_le_pi_norm y j).trans (by linarith)
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := N (ev t y) (by have := min_le_left rn rh; rw [← hr] at this; linarith)
      obtain ⟨k0, k1⟩ := Kb t ht y a
      have up : ∀ n : ℕ, Ch * farK z (ev t y) ^ n ≤ A * (2 / ρ) ^ n := fun n => mul_le_mul (by rw [hA]; exact le_abs_self _) (pow_le_pow_left₀ k0.le k1 n) (by positivity) A0
      have sz : Sized g h (ev t y) Cn (2 * τ) (A * (2 / ρ) ^ 2) (A * (2 / ρ) ^ 3) (A * (2 / ρ) ^ 4) :=
        ⟨Cn1, by positivity, by linarith, by positivity, by positivity, by positivity, n3, fun a c => (n4 a c).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) qn 2) (by linarith)), fun c a d => (n5 c a d).trans (mul_le_mul_of_nonneg_left qn (by linarith)), n6,
          fun a c => (z0 a c).trans (up 2), fun c a d => (z1 c a d).trans (up 3), fun c d a e => (z2 c d a e).trans (up 4)⟩
      have l := lin_small sz n1 n2 (fun a c => (s a c).of_le two_top) b.symm k j (v k j)
      rw [e]; refine l.trans (le_of_eq ?_)
      rw [hQ, hP]; field_simp; ring
    have pb : ∀ y : Coord 3, ρ ≤ ‖y‖ → ‖y‖ ≤ 2 * ρ → ∀ i : Fin 3, |pushed (lid ρ) (ringField h ρ τ) i.succ (ev t y)| ≤ 18 * (B / ρ * Q) := fun y h1 h2 i => by
      have E : ∀ j, |2 * einS (fun k j => linRicci (eta 4) (ringField h ρ τ) k j (ev t y)) i.succ j| ≤ 6 * Q := fun j => by
        have r' := fun k j => abs_le.1 (R y h1 h2 k j)
        unfold einS spur
        split_ifs <;> rw [abs_le] <;> constructor <;> linarith [(r' i.succ j).1, (r' i.succ j).2, (r' 0 0).1, (r' 0 0).2, (r' 1 1).1, (r' 1 1).2, (r' 2 2).1, (r' 2 2).2, (r' 3 3).1, (r' 3 3).2]
      have T := fun j => bmul (hB ρ ρ0 j (ev t y)) (E j)
      unfold pushed
      exact (badd (badd (T 1) (T 2)) (T 3)).trans (le_of_eq (by ring))
    have bd : ∀ y : Coord 3, |twist (lid ρ) (ringField h ρ τ) n (ev t y)| ≤ 72 * (B * Q) := fun y => by
      by_cases hy : ρ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ρ
      · unfold twist
        exact (bsub (bmul (arm t y hy.2 (n + 1)) (pb y hy.1 hy.2 (n + 2))) (bmul (arm t y hy.2 (n + 2)) (pb y hy.1 hy.2 (n + 1)))).trans (le_of_eq (by field_simp; ring))
      · have e : twist (lid ρ) (ringField h ρ τ) n (ev t y) = 0 := by simp only [twist, pushed, out t y hy]; ring
        rw [e, abs_zero]; positivity
    have sl := slice_le (by positivity) (by positivity : 0 ≤ 2 * ρ) bd fun y hy => by
      have n' : ¬(ρ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ρ) := fun c => absurd hy (not_lt.2 c.2)
      simp only [twist, pushed, out t y n']; ring
    refine sl.trans ?_
    have e1 : 72 * (B * Q) * (2 * (2 * ρ)) ^ 3 = 4608 * (B * P) * (64 * (τ / σ) + 16 * τ + 4 * ρ) := by rw [hQ, hρ]; field_simp; ring
    have e2 : τ ≤ τ / σ := by rw [le_div_iff₀ σ0]; nlinarith
    rw [e1]
    have := mul_le_mul_of_nonneg_left (by linarith : 64 * (τ / σ) + 16 * τ + 4 * ρ ≤ 84 * (τ / σ)) (by positivity : 0 ≤ 4608 * (B * P))
    linarith
  -- the reading
  have read : ∀ t, |t| ≤ τ → |slice (turn (lid ρ) (ringField h ρ τ) n) t - 16 * Real.pi * S t n| ≤ (3072 * (B * G * A) + 256 * (B * A)) * (ρ + 2 * τ ^ 2) := fun t ht => by
    have fl := spin_flux hz ρ0 (t := t) (τ := τ) (by linarith) τ0 (fun s hs => (path s hs).trans (by linarith)) ((path t (by linarith)).trans (by linarith)) (S t) n
    have wsrc := fun i => whirl_src rs (S t) i
    have osrc : Src (turnOf (lid ρ) (whirl (S t) fun q => annul ρ τ q * farK z q) n) := src_sub (half_src (lid_smooth ρ) (wsrc (n + 2)) (n + 1)) (half_src (lid_smooth ρ) (wsrc (n + 1)) (n + 2))
    rw [← fl, ← slice_sub (turn_src held (lid_smooth ρ) n) osrc]
    obtain ⟨X₁, hX₁⟩ : ∃ X, X = A * (1 + τ ^ 2 * (2 / ρ)) * (2 / ρ) ^ 2 := ⟨_, rfl⟩
    obtain ⟨X₀, hX₀⟩ : ∃ X, X = A * (1 + τ ^ 2 * (2 / ρ)) * (2 / ρ) := ⟨_, rfl⟩
    have X10 : 0 ≤ X₁ := by rw [hX₁]; positivity
    have X00 : 0 ≤ X₀ := by rw [hX₀]; positivity
    have bd : ∀ y : Coord 3, |turn (lid ρ) (ringField h ρ τ) n (ev t y) - turnOf (lid ρ) (whirl (S t) fun q => annul ρ τ q * farK z q) n (ev t y)| ≤ 12 * (B * (G * X₁)) + 2 * (B / ρ * X₀) := fun y => by
      by_cases hy : ρ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ρ
      · obtain ⟨s, -, -, -, -, w0, w1⟩ := inf' t ht y hy.1 hy.2
        have fn := far_ne (off' (ev t y) (by rw [ev_zero]; linarith) (by rw [space_ev]; linarith [hy.1]))
        obtain ⟨k0, k1⟩ := Kb t ht y hy.1
        have KK := (farK_smooth hz fn).of_le two_inf
        have hs := comp_smooth b.spin
        have re : (fun q => annul ρ τ q * farK z q) =ᶠ[𝓝 (ev t y)] farK z := by filter_upwards [shell t ht y hy.1 hy.2] with q hq; rw [hq, one_mul]
        have jo : jetOf (ringField h ρ τ) (ev t y) = fun x a c => coordPartial x (fun q => h q a c) (ev t y) := funext fun x => funext fun a => funext fun c => Covariance.coordPartial_congr x (same t ht y hy.1 hy.2 a c)
        have t2 : t ^ 2 ≤ τ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
        have p : 1 + t ^ 2 * farK z (ev t y) ≤ 1 + τ ^ 2 * (2 / ρ) := by have := mul_le_mul t2 k1 k0.le (sq_nonneg _); linarith
        have cA : Ch * (1 + t ^ 2 * farK z (ev t y)) ≤ A * (1 + τ ^ 2 * (2 / ρ)) := mul_le_mul (by rw [hA]; exact le_abs_self _) p (by positivity) A0
        -- the drag itself
        have wv : ∀ i : Fin 3, whirl (S t) (fun q => annul ρ τ q * farK z q) i (ev t y) = spinField S z i.succ 0 (ev t y) := fun i => by
          rw [(spinField_eq S z i 0 _).1, whirl, whirl, Covariance.coordPartial_congr _ re, Covariance.coordPartial_congr _ re, ev_zero]
        have hv : ∀ i : Fin 3, ringField h ρ τ (ev t y) i.succ 0 = h (ev t y) i.succ 0 := fun i => (same t ht y hy.1 hy.2 i.succ 0).self_of_nhds
        have D0 : ∀ i : Fin 3, |h (ev t y) i.succ 0 - spinField S z i.succ 0 (ev t y)| ≤ X₀ := fun i => by
          refine (w0 i).trans ?_
          rw [ev_zero, hX₀]; exact mul_le_mul cA k1 k0.le (by positivity)
        -- its slopes
        have ws : ∀ i j : Fin 3, coordPartial j.succ (whirl (S t) (fun q => annul ρ τ q * farK z q) i) (ev t y) = coordPartial j.succ (fun q => whirl (S (q 0)) (farK z) i q) (ev t y) := fun i j => by
          have k2 : ContDiffAt ℝ 2 (fun q => annul ρ τ q * farK z q) (ev t y) := KK.congr_of_eventuallyEq re
          have l := whirl_d (s := fun _ => S t) (fun _ => contDiff_const) k2 i (Fin.succ_ne_zero j)
          have l' := whirl_d hs KK i (Fin.succ_ne_zero j)
          have c : ∀ a, coordPartial j.succ (coordPartial a fun q => annul ρ τ q * farK z q) (ev t y) = coordPartial j.succ (coordPartial a (farK z)) (ev t y) := fun a => Covariance.coordPartial_congr _ (coordPartial_eventuallyEq re a)
          rw [ev_zero] at l'
          rw [l', ← c, ← c]; exact l
        obtain ⟨Rj, hRj⟩ : ∃ Rj : Jet1, Rj = fun x a c => if x = 0 ∨ (a = 0 ∧ c ≠ 0) ∨ (a ≠ 0 ∧ c = 0) then coordPartial x (fun q => h q a c - spinField S z a c q) (ev t y) else 0 := ⟨_, rfl⟩
        have Rb : ∀ x a c, |Rj x a c| ≤ X₁ := fun x a c => by
          rw [hRj]; show |if _ then _ else _| ≤ _
          split_ifs with hc
          · refine (w1 x a c hc).trans ?_
            rw [ev_zero, hX₁]; exact mul_le_mul cA (pow_le_pow_left₀ k0.le k1 2) (by positivity) (by positivity)
          · rw [abs_zero]; exact X10
        have sd : ∀ a c, DifferentiableAt ℝ (spinField S z a c) (ev t y) := fun a c => by
          have wd : ∀ i, DifferentiableAt ℝ (fun q => whirl (S (q 0)) (farK z) i q) (ev t y) := fun i => by
            have d := fun b => differentiableAt_coordPartial KK b
            have c : ∀ i, DifferentiableAt ℝ (fun q : Coord 4 => S (q 0) i) (ev t y) := fun i => (clocked_smooth (hs i)).contDiffAt.differentiableAt (by simp)
            exact (((c _).fun_mul (d _)).fun_sub ((c _).fun_mul (d _))).const_mul 2
          refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) c
          · rw [show spinField S z 0 0 = fun _ => 0 from funext fun q => (spinField_eq S z 0 0 q).2.2.2]; exact differentiableAt_const _
          · rw [show spinField S z 0 j.succ = _ from funext fun q => (spinField_eq S z j 0 q).2.1]; exact wd j
          · rw [show spinField S z i.succ 0 = _ from funext fun q => (spinField_eq S z i 0 q).1]; exact wd i
          · rw [show spinField S z i.succ j.succ = fun _ => 0 from funext fun q => (spinField_eq S z i j q).2.2.1]; exact differentiableAt_const _
        have mm : ∀ i j : Fin 3, mom0 i.succ j.succ (jetOf (ringField h ρ τ) (ev t y)) + coordPartial j.succ (whirl (S t) (fun q => annul ρ τ q * farK z q) i) (ev t y) = mom0 i.succ j.succ Rj := fun i j => by
          have je : (fun x a c => coordPartial x (fun q => h q a c) (ev t y) : Jet1) - (fun x a c => coordPartial x (spinField S z a c) (ev t y)) = fun x a c => coordPartial x (fun q => h q a c - spinField S z a c q) (ev t y) := by
            funext x a c'; simp only [Pi.sub_apply]; rw [coordPartial_sub ((s a c').differentiableAt (by simp)) (sd a c')]
          rw [hRj, ← mom0_sees i j fun x a c => coordPartial x (fun q => h q a c - spinField S z a c q) (ev t y), ← je, (mom0_linear i.succ j.succ).sub, jo, spin_mom hz b.spin fn, ws]; ring
        have ins : ∀ i : Fin 3, inside (lid ρ) (ringField h ρ τ) i.succ (ev t y) = ∑ j : Fin 3, coordPartial j.succ (lid ρ) (ev t y) * mom0 i.succ j.succ (jetOf (ringField h ρ τ) (ev t y)) := fun i => by rw [Fin.sum_univ_three]; rfl
        have half : ∀ l i : Fin 3, ev t y l.succ * inside (lid ρ) (ringField h ρ τ) i.succ (ev t y) - ∑ j : Fin 3, coordPartial j.succ (lid ρ) (ev t y) * -(ev t y l.succ * coordPartial j.succ (whirl (S t) (fun q => annul ρ τ q * farK z q) i) (ev t y)) =
            ev t y l.succ * (coordPartial 1 (lid ρ) (ev t y) * mom0 i.succ 1 Rj + coordPartial 2 (lid ρ) (ev t y) * mom0 i.succ 2 Rj + coordPartial 3 (lid ρ) (ev t y) * mom0 i.succ 3 Rj) := fun l i => by
          have m0 : _ = mom0 i.succ 1 Rj := mm i 0; have m1 : _ = mom0 i.succ 2 Rj := mm i 1; have m2 : _ = mom0 i.succ 3 Rj := mm i 2
          rw [ins, ← m0, ← m1, ← m2, Fin.sum_univ_three, Fin.sum_univ_three]
          simp only [show (0 : Fin 3).succ = 1 from rfl, show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl]; ring
        have hb : ∀ l i : Fin 3, |ev t y l.succ * (coordPartial 1 (lid ρ) (ev t y) * mom0 i.succ 1 Rj + coordPartial 2 (lid ρ) (ev t y) * mom0 i.succ 2 Rj + coordPartial 3 (lid ρ) (ev t y) * mom0 i.succ 3 Rj)| ≤ 2 * ρ * (3 * (B / ρ * (G * X₁))) := fun l i => by
          have T := fun j => bmul (hB ρ ρ0 j (ev t y)) ((hL i.succ j Rj X₁ X10 Rb).trans (mul_le_mul_of_nonneg_right (LS i.succ j) X10))
          exact bmul (arm t y hy.2 l) ((badd (badd (T 1) (T 2)) (T 3)).trans (le_of_eq (by ring)))
        have e : turn (lid ρ) (ringField h ρ τ) n (ev t y) - turnOf (lid ρ) (whirl (S t) fun q => annul ρ τ q * farK z q) n (ev t y) =
            (ev t y (n + 1).succ * (coordPartial 1 (lid ρ) (ev t y) * mom0 (n + 2).succ 1 Rj + coordPartial 2 (lid ρ) (ev t y) * mom0 (n + 2).succ 2 Rj + coordPartial 3 (lid ρ) (ev t y) * mom0 (n + 2).succ 3 Rj) -
              ev t y (n + 2).succ * (coordPartial 1 (lid ρ) (ev t y) * mom0 (n + 1).succ 1 Rj + coordPartial 2 (lid ρ) (ev t y) * mom0 (n + 1).succ 2 Rj + coordPartial 3 (lid ρ) (ev t y) * mom0 (n + 1).succ 3 Rj)) +
            (coordPartial (n + 1).succ (lid ρ) (ev t y) * (h (ev t y) (n + 2).succ 0 - spinField S z (n + 2).succ 0 (ev t y)) - coordPartial (n + 2).succ (lid ρ) (ev t y) * (h (ev t y) (n + 1).succ 0 - spinField S z (n + 1).succ 0 (ev t y))) := by
          rw [← half, ← half, turn, turnOf, hv, hv, wv, wv]; ring
        rw [e]
        refine (badd (bsub (hb _ _) (hb _ _)) (bsub (bmul (hB ρ ρ0 _ _) (D0 _)) (bmul (hB ρ ρ0 _ _) (D0 _)))).trans (le_of_eq ?_)
        field_simp; ring
      · have e : turn (lid ρ) (ringField h ρ τ) n (ev t y) - turnOf (lid ρ) (whirl (S t) fun q => annul ρ τ q * farK z q) n (ev t y) = 0 := by
          simp only [turn, turnOf, inside, out t y hy, zero_mul, Finset.sum_const_zero]; ring
        rw [e, abs_zero]; positivity
    have sl := slice_le (f := fun q => turn (lid ρ) (ringField h ρ τ) n q - turnOf (lid ρ) (whirl (S t) fun q => annul ρ τ q * farK z q) n q) (by positivity) (by positivity : 0 ≤ 2 * ρ) bd fun y hy => by
      have n' : ¬(ρ ≤ ‖y‖ ∧ ‖y‖ ≤ 2 * ρ) := fun c => absurd hy (not_lt.2 c.2)
      simp only [turn, turnOf, inside, out t y n', zero_mul, Finset.sum_const_zero]; ring
    refine sl.trans (le_of_eq ?_)
    rw [hX₁, hX₀]; field_simp; ring
  -- together
  have mv := norm_image_sub_le_of_norm_deriv_le_segment' (f := slice (turn (lid ρ) (ringField h ρ τ) n)) (a := 0) (b := τ) (C := 387072 * (B * P) * (τ / σ))
    (fun x _ => (turn_change held (lid_smooth ρ) (lid_still ρ) n x).hasDerivWithinAt) (fun x hx => by rw [Real.norm_eq_abs]; exact push x (by rw [abs_of_nonneg hx.1]; exact hx.2.le)) τ (right_mem_Icc.2 τ0.le)
  rw [Real.norm_eq_abs, sub_zero] at mv
  have m1 := abs_le.1 (read τ (by rw [abs_of_pos τ0]))
  have m0 := abs_le.1 (read 0 (by rw [abs_zero]; exact τ0.le))
  have mv' := abs_le.1 mv
  have key : 16 * Real.pi * |S τ n - S 0 n| = |16 * Real.pi * (S τ n - S 0 n)| := by rw [abs_mul (16 * Real.pi), abs_of_pos (by positivity : 0 < 16 * Real.pi)]
  rw [key, abs_le]
  have fin : 387072 * (B * P) * (τ / σ) * τ + 2 * ((3072 * (B * G * A) + 256 * (B * A)) * (ρ + 2 * τ ^ 2)) ≤ (387072 * (B * P) + 4 * (3072 * (B * G * A) + 256 * (B * A))) * (σ + τ + τ / σ) * τ := by
    have e : (387072 * (B * P) + 4 * (3072 * (B * G * A) + 256 * (B * A))) * (σ + τ + τ / σ) * τ - (387072 * (B * P) * (τ / σ) * τ + 2 * ((3072 * (B * G * A) + 256 * (B * A)) * (ρ + 2 * τ ^ 2))) =
        387072 * (B * P) * ((σ + τ) * τ) + (3072 * (B * G * A) + 256 * (B * A)) * (2 * σ * τ + 4 * (τ / σ) * τ) := by rw [hρ]; ring
    have : 0 ≤ 387072 * (B * P) * ((σ + τ) * τ) + (3072 * (B * G * A) + 256 * (B * A)) * (2 * σ * τ + 4 * (τ / σ) * τ) := by positivity
    linarith
  constructor <;> linarith [m1.1, m1.2, m0.1, m0.2, mv'.1, mv'.2]

/-- **The pinch of two limits**: what moves by less than `C (σ + τ + τ/σ) τ` for every `σ` and all short times `τ` has no rate at the start. -/
theorem pinch {f : ℝ → ℝ} {a c C : ℝ} (d : HasDerivAt f a 0) (hc : 0 < c) (C0 : 0 ≤ C) (H : ∀ σ : ℝ, 0 < σ → σ ≤ 1 → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → c * |f τ - f 0| ≤ C * (σ + τ + τ / σ) * τ) : a = 0 := by
  have sl : Tendsto (fun τ : ℝ => τ⁻¹ * (f τ - f 0)) (𝓝[>] 0) (𝓝 a) := by
    have sub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun x hx => ne_of_gt hx
    have := (hasDerivAt_iff_tendsto_slope_zero.1 d).mono_left (nhdsWithin_mono _ sub)
    simpa using this
  have each : ∀ σ : ℝ, 0 < σ → σ ≤ 1 → c * |a| ≤ C * σ := fun σ σ0 σ1 => by
    obtain ⟨τ₀, h0, hτ⟩ := H σ σ0 σ1
    have l1 : Tendsto (fun τ : ℝ => c * |τ⁻¹ * (f τ - f 0)|) (𝓝[>] 0) (𝓝 (c * |a|)) := sl.abs.const_mul _
    have c2 : ContinuousAt (fun τ : ℝ => C * (σ + τ + τ / σ)) 0 := by fun_prop
    have l2 : Tendsto (fun τ : ℝ => C * (σ + τ + τ / σ)) (𝓝[>] 0) (𝓝 (C * σ)) := by have := c2.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)); simpa using this
    refine le_of_tendsto_of_tendsto l1 l2 ?_
    filter_upwards [Ioc_mem_nhdsGT h0] with τ hh
    have := hτ τ hh.1 hh.2
    have t0 : 0 < τ := hh.1
    have e : c * |τ⁻¹ * (f τ - f 0)| = c * |f τ - f 0| / τ := by rw [abs_mul, abs_inv, abs_of_pos t0]; field_simp
    rw [e, div_le_iff₀ t0]; exact this
  have : c * |a| ≤ 0 := by
    refine le_of_forall_pos_le_add fun e he => ?_
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = min 1 (e / (C + 1)) := ⟨_, rfl⟩
    have σ0 : 0 < σ := by rw [hσ]; positivity
    have h1 := each σ σ0 (by rw [hσ]; exact min_le_left _ _)
    have h2 : σ ≤ e / (C + 1) := by rw [hσ]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h2
    nlinarith
  have : |a| ≤ 0 := by by_contra x; push Not at x; have := mul_pos hc x; linarith
  exact abs_nonpos_iff.1 this

/-- **A small body keeps its spin.** Outside it Einstein's vacuum equations hold, to the first order in its field; then for one who falls freely where it is, its spin does not change. -/
theorem spin_kept (b : SpinningBody g h z S) (n : Fin 3) : deriv (fun t => S t n) 0 = 0 := by
  obtain ⟨C, C0, H⟩ := spin_balance b
  have d : HasDerivAt (fun t => S t n) (deriv (fun t => S t n) 0) 0 := ((comp_smooth b.spin n).differentiable (by simp) 0).hasDerivAt
  exact pinch d (by positivity : 0 < 16 * Real.pi) C0 fun σ σ0 σ1 => by
    obtain ⟨τ₀, h0, hτ⟩ := H σ σ0 σ1
    exact ⟨τ₀, h0, fun τ t0 t1 => hτ τ t0 t1 n⟩
end balance

end RH.PairWaves

end

#print axioms RH.PairWaves.spin_mom
#print axioms RH.PairWaves.spin_balance
#print axioms RH.PairWaves.pinch
#print axioms RH.PairWaves.spin_kept
