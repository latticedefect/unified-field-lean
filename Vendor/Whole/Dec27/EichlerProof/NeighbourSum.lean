import Vendor.Whole.Dec21.EichlerRelation.NeighbourVectors

/-!
# Eichler's commutation relation in degree one, summed over the isotropic lines

A lattice is `ℤⁿ` with an integral Gram matrix `G`: symmetric, even, unimodular, positive (`Gram`). For an odd prime `p`
every nonzero isotropic vector `u` of `ℤⁿ/p` has a lift `v` with `(Gv)ᵢ = 1` for some `i` and `vᵀGv ∈ 2p²ℤ`
(`exists_lift`), so the tree's `RH.AbsoluteShtuka.KneserData` applies with `y = eᵢ` (`kneserOf`), and the vectors of norm
`2m` of the neighbour are the old ones, `x` of norm `2m` with `x ⊥ u` mod `p`, and `1/p` times the new ones, `z` of norm
`2mp²` with `z ≢ 0` on the line of `u` (`nbr_shell`, from `RH.EichlerRelation.mem_L'_even_iff`).

Summed over the isotropic vectors: each `x` of norm `2m` with `p ∤ m` is anisotropic mod `p` and is orthogonal to
`p^{n−2} − 1` of them (`RH.EichlerProof.card_isotropic_perp`, the count of points on the quadric `x^⊥`); each `z ∉ pℤⁿ` of norm
`2mp²` lies on one line, with `p − 1` vectors. So `Σ_u r_{L_u}(m) = (p − 1)(([n − 2]_p − 1) r(m) + r(mp²))` (`neighbour_sum`),
and a genus whose classes are such lattices and whose neighbour counts are Kneser's satisfies `EichlerOne`
(`eichlerOne_of_lattices`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerProof

open Matrix Finset RH.AbsoluteShtuka

attribute [local instance 10000] instDecidableEqFin ZMod.decidableEq Fintype.decidablePiFintype

variable {n : ℕ}

/-! ## 1. Lattices as Gram matrices -/

/-- The form `x ↦ xᵀ G x` on `ℤⁿ`. -/
def qf (G : Matrix (Fin n) (Fin n) ℤ) (x : Fin n → ℤ) : ℤ := x ⬝ᵥ (G *ᵥ x)

/-- An even unimodular positive lattice, as its Gram matrix. -/
structure Gram (G : Matrix (Fin n) (Fin n) ℤ) : Prop where
  symm : Gᵀ = G
  even : ∀ x, Even (qf G x)
  unit : IsUnit G.det
  pos : ∀ x : Fin n → ℤ, x ≠ 0 → 0 < qf G x

variable {G : Matrix (Fin n) (Fin n) ℤ}

theorem dot_symm (hG : Gram G) (x y : Fin n → ℤ) : x ⬝ᵥ (G *ᵥ y) = y ⬝ᵥ (G *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hG.symm, dotProduct_comm]

theorem qf_nonneg (hG : Gram G) (x : Fin n → ℤ) : 0 ≤ qf G x := by
  by_cases h : x = 0
  · simp [qf, h]
  · exact (hG.pos x h).le

theorem qf_smul_sub (hG : Gram G) (a b : ℤ) (w x : Fin n → ℤ) :
    qf G (a • w - b • x) = a ^ 2 * qf G w - 2 * a * b * (w ⬝ᵥ (G *ᵥ x)) + b ^ 2 * qf G x := by
  simp only [qf, mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  rw [dot_symm hG x w]
  ring

/-- **Cauchy–Schwarz** for the form. -/
theorem cauchy (hG : Gram G) (w x : Fin n → ℤ) : (w ⬝ᵥ (G *ᵥ x)) ^ 2 ≤ qf G w * qf G x := by
  by_cases hw : w = 0
  · simp [qf, hw]
  have hb := hG.pos w hw
  have h := qf_nonneg hG ((w ⬝ᵥ (G *ᵥ x)) • w - qf G w • x)
  rw [qf_smul_sub hG] at h
  nlinarith

/-- The dual basis `G⁻¹ eᵢ`, integral since `det G = ±1`. -/
def dual (G : Matrix (Fin n) (Fin n) ℤ) (i : Fin n) : Fin n → ℤ := G⁻¹ *ᵥ Pi.single i 1

theorem mulVec_dual (hG : Gram G) (i : Fin n) : G *ᵥ dual G i = Pi.single i 1 := by
  rw [dual, mulVec_mulVec, mul_nonsing_inv G hG.unit, one_mulVec]

theorem dual_dot (hG : Gram G) (i : Fin n) (x : Fin n → ℤ) : dual G i ⬝ᵥ (G *ᵥ x) = x i := by
  rw [dot_symm hG, mulVec_dual hG, dotProduct_single, mul_one]

/-- **The shells are finite**: `x ⬝ G x = c` bounds every coordinate, `xᵢ² ≤ (G⁻¹eᵢ)ᵀG(G⁻¹eᵢ) · c`. -/
theorem shell_finite (hG : Gram G) (c : ℤ) : {x : Fin n → ℤ | qf G x = c}.Finite := by
  set N : ℤ := ∑ i, qf G (dual G i) * |c| with hN
  have hbound : ∀ x : Fin n → ℤ, qf G x = c → ∀ i, x i ∈ Set.Icc (-N) N := by
    intro x hx i
    have h := cauchy hG (dual G i) x
    rw [dual_dot hG, hx] at h
    have hle : qf G (dual G i) * c ≤ N := by
      have h1 : qf G (dual G i) * c ≤ qf G (dual G i) * |c| :=
        mul_le_mul_of_nonneg_left (le_abs_self c) (qf_nonneg hG _)
      have h2 : qf G (dual G i) * |c| ≤ N :=
        Finset.single_le_sum (f := fun j => qf G (dual G j) * |c|)
          (fun j _ => mul_nonneg (qf_nonneg hG _) (abs_nonneg c)) (Finset.mem_univ i)
      linarith
    have hsq : x i ^ 2 ≤ N := le_trans h hle
    constructor <;> nlinarith [sq_nonneg (x i - 1), sq_nonneg (x i + 1)]
  refine Set.Finite.subset (Set.Finite.pi (t := fun _ : Fin n => Set.Icc (-N) N) fun _ => Set.finite_Icc _ _) ?_
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  exact hbound x hx

/-- The vectors of norm `c`. -/
def shell (hG : Gram G) (c : ℤ) : Finset (Fin n → ℤ) := (shell_finite hG c).toFinset

theorem mem_shell (hG : Gram G) {c : ℤ} {x : Fin n → ℤ} : x ∈ shell hG c ↔ qf G x = c := by
  simp [shell]

/-! ## 2. Reduction mod `p` -/

variable {p : ℕ} [Fact p.Prime]

/-- Reduction mod `p`. -/
def red (p : ℕ) (x : Fin n → ℤ) : Fin n → ZMod p := fun i => (x i : ZMod p)

/-- `G` mod `p`. -/
def Gbar (G : Matrix (Fin n) (Fin n) ℤ) (p : ℕ) : Matrix (Fin n) (Fin n) (ZMod p) := G.map (Int.cast : ℤ → ZMod p)

theorem red_apply (x : Fin n → ℤ) (i : Fin n) : red p x i = (x i : ZMod p) := rfl

omit [Fact p.Prime] in
theorem red_mulVec (x : Fin n → ℤ) : red p (G *ᵥ x) = Gbar G p *ᵥ red p x := by
  funext i
  simp [red, Gbar, mulVec, dotProduct]

theorem red_dot (x y : Fin n → ℤ) : ((x ⬝ᵥ (G *ᵥ y) : ℤ) : ZMod p) = red p x ⬝ᵥ (Gbar G p *ᵥ red p y) := by
  rw [← red_mulVec]
  simp only [dotProduct, red, Int.cast_sum, Int.cast_mul]

theorem red_eq_zero_iff (x : Fin n → ℤ) : red p x = 0 ↔ ∀ i, (p : ℤ) ∣ x i := by
  simp only [funext_iff, red, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem red_add (x y : Fin n → ℤ) : red p (x + y) = red p x + red p y := by
  funext i
  simp [red]

theorem red_sub (x y : Fin n → ℤ) : red p (x - y) = red p x - red p y := by
  funext i
  simp [red]

theorem red_smul (a : ℤ) (x : Fin n → ℤ) : red p (a • x) = (a : ZMod p) • red p x := by
  funext i
  simp [red]

theorem red_p_smul (x : Fin n → ℤ) : red p ((p : ℤ) • x) = 0 := by
  rw [red_smul]
  simp

/-- The lift of a vector mod `p` with coordinates in `[0, p)`. -/
def lift (u : Fin n → ZMod p) : Fin n → ℤ := fun i => ((u i).val : ℤ)

theorem red_lift (u : Fin n → ZMod p) : red p (lift u) = u := by
  funext i
  simp [red, lift]

theorem det_Gbar_unit (hG : Gram G) : IsUnit (Gbar G p).det := by
  have h := RingHom.map_det (Int.castRingHom (ZMod p)) G
  rw [RingHom.mapMatrix_apply] at h
  have hG' : Gbar G p = G.map (Int.castRingHom (ZMod p)) := rfl
  rw [hG', ← h]
  exact hG.unit.map _

/-- A vector divisible by `p` coordinatewise is `p` times a vector. -/
theorem exists_eq_p_smul {x : Fin n → ℤ} (h : red p x = 0) : ∃ y : Fin n → ℤ, x = (p : ℤ) • y := by
  rw [red_eq_zero_iff] at h
  choose y hy using h
  exact ⟨y, funext fun i => by simp [hy i]⟩

theorem cast_qf (x : Fin n → ℤ) : ((qf G x : ℤ) : ZMod p) = red p x ⬝ᵥ (Gbar G p *ᵥ red p x) := red_dot x x

/-! ## 3. `ℤⁿ` inside `ℚⁿ` -/

/-- The form `B(x, y) = xᵀ G y` on `ℚⁿ`. -/
def form (G : Matrix (Fin n) (Fin n) ℤ) : LinearMap.BilinForm ℚ (Fin n → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x ⬝ᵥ (G.map (Int.cast : ℤ → ℚ) *ᵥ y))
    (fun x x' y => by rw [add_dotProduct])
    (fun c x y => by rw [smul_dotProduct, smul_eq_mul])
    (fun x y y' => by rw [mulVec_add, dotProduct_add])
    (fun c x y => by rw [mulVec_smul, dotProduct_smul, smul_eq_mul])

theorem form_apply (x y : Fin n → ℚ) : form G x y = x ⬝ᵥ (G.map (Int.cast : ℤ → ℚ) *ᵥ y) := rfl

theorem form_cast (x y : Fin n → ℤ) : form G (castVec n x) (castVec n y) = ((x ⬝ᵥ (G *ᵥ y) : ℤ) : ℚ) := by
  simp [form_apply, castVec, dotProduct, mulVec]

theorem form_cast_qf (x : Fin n → ℤ) : form G (castVec n x) (castVec n x) = (qf G x : ℚ) := form_cast x x

theorem form_symm (hG : Gram G) (x y : Fin n → ℚ) : form G x y = form G y x := by
  rw [form_apply, form_apply, dotProduct_mulVec, ← mulVec_transpose, ← transpose_map, hG.symm, dotProduct_comm]

/-- `ℤⁿ ⊂ ℚⁿ`. -/
def lat (n : ℕ) : AddSubgroup (Fin n → ℚ) := (castVec n).range

theorem mem_lat {w : Fin n → ℚ} : w ∈ lat n ↔ ∃ x, castVec n x = w := AddMonoidHom.mem_range

theorem castVec_injective : Function.Injective (castVec n) := fun a b h =>
  funext fun i => by simpa [castVec] using congrFun h i

theorem lat_integral : RH.AbsoluteShtuka.IsIntegral (form G) (lat n) := by
  intro x hx y hy
  obtain ⟨a, rfl⟩ := mem_lat.mp hx
  obtain ⟨b, rfl⟩ := mem_lat.mp hy
  exact ⟨_, form_cast a b⟩

theorem lat_even (hG : Gram G) : RH.AbsoluteShtuka.IsEven (form G) (lat n) := by
  intro x hx
  obtain ⟨a, rfl⟩ := mem_lat.mp hx
  obtain ⟨r, hr⟩ := hG.even a
  refine ⟨r, ?_⟩
  rw [form_cast_qf, hr]
  push_cast
  ring

/-! ## 4. The lift of an isotropic vector -/

/-- The nonzero isotropic vectors of `ℤⁿ/p`. -/
def isoVec (G : Matrix (Fin n) (Fin n) ℤ) (p : ℕ) [Fact p.Prime] : Finset (Fin n → ZMod p) :=
  univ.filter fun u => u ≠ 0 ∧ u ⬝ᵥ (Gbar G p *ᵥ u) = 0

theorem mem_isoVec {u : Fin n → ZMod p} : u ∈ isoVec G p ↔ u ≠ 0 ∧ u ⬝ᵥ (Gbar G p *ᵥ u) = 0 := by
  simp [isoVec]

theorem qf_add_smul (hG : Gram G) (w x : Fin n → ℤ) (b : ℤ) :
    qf G (w + b • x) = qf G w + 2 * b * (x ⬝ᵥ (G *ᵥ w)) + b ^ 2 * qf G x := by
  simp only [qf, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  rw [dot_symm hG w x]
  ring

/-- An even integer divisible by the odd prime `p` lies in `2pℤ`. -/
theorem two_p_dvd (hp : p ≠ 2) {a : ℤ} (he : Even a) (hd : (p : ℤ) ∣ a) : ∃ c, a = 2 * p * c := by
  obtain ⟨b, rfl⟩ := he
  rw [← two_mul] at hd
  rcases Int.Prime.dvd_mul' (Fact.out : p.Prime) hd with h | ⟨c, rfl⟩
  · exfalso
    have h1 : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h
    have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  · exact ⟨c, by ring⟩

/-- **The lift.** A nonzero isotropic `u` mod `p` (`p` odd) has a lift `v` of a nonzero multiple `μu`, and an index `i`,
with `(Gv)ᵢ = 1` and `vᵀGv ∈ 2p²ℤ`. First `(Gv)ᵢ ≡ 1` is made exact by subtracting a multiple of `p G⁻¹eᵢ`; then
`vᵀGv ∈ 2pℤ` is pushed into `2p²ℤ` by adding `p t G⁻¹eⱼ` for a `j ≠ i` with `uⱼ ≠ 0`, which leaves `(Gv)ᵢ` alone. -/
theorem exists_lift (hG : Gram G) (hp : p ≠ 2) {u : Fin n → ZMod p} (hu : u ∈ isoVec G p) :
    ∃ q : (Fin n → ℤ) × Fin n, (G *ᵥ q.1) q.2 = 1 ∧ (∃ c : ℤ, qf G q.1 = 2 * p ^ 2 * c) ∧
      ∃ μ : ZMod p, μ ≠ 0 ∧ red p q.1 = μ • u := by
  obtain ⟨hu0, huq⟩ := mem_isoVec.mp hu
  have hdet := det_Gbar_unit (p := p) hG
  obtain ⟨i, hi⟩ : ∃ i, (Gbar G p *ᵥ u) i ≠ 0 := by
    by_contra h
    push Not at h
    apply hu0
    have h0 : Gbar G p *ᵥ u = 0 := funext h
    have := congrArg (fun w => (Gbar G p)⁻¹ *ᵥ w) h0
    simpa [mulVec_mulVec, nonsing_inv_mul _ hdet] using this
  set μ : ZMod p := ((Gbar G p *ᵥ u) i)⁻¹ with hμ
  have hμ0 : μ ≠ 0 := inv_ne_zero hi
  set u' : Fin n → ZMod p := μ • u with hu'
  have hu'i : (Gbar G p *ᵥ u') i = 1 := by
    rw [hu', mulVec_smul, Pi.smul_apply, smul_eq_mul, hμ, inv_mul_cancel₀ hi]
  have hu'q : u' ⬝ᵥ (Gbar G p *ᵥ u') = 0 := by
    rw [hu', mulVec_smul, dotProduct_smul, smul_dotProduct, huq, smul_zero, smul_zero]
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ u' j ≠ 0 := by
    by_contra h
    push Not at h
    have h1 : u' ⬝ᵥ (Gbar G p *ᵥ u') = u' i * (Gbar G p *ᵥ u') i :=
      Finset.sum_eq_single i (fun k _ hk => by rw [h k hk, zero_mul]) (by simp)
    rw [h1, hu'i, mul_one] at hu'q
    have h0 : u' = 0 := funext fun k => by
      by_cases hk : k = i
      · rw [hk, hu'q, Pi.zero_apply]
      · rw [h k hk, Pi.zero_apply]
    rw [h0, mulVec_zero, Pi.zero_apply] at hu'i
    exact zero_ne_one hu'i
  -- first: `(G v₁)ᵢ = 1`
  set v₀ := lift u' with hv₀
  have hv₀r : red p v₀ = u' := red_lift u'
  have h1 : (((G *ᵥ v₀) i - 1 : ℤ) : ZMod p) = 0 := by
    have := congrFun (red_mulVec (p := p) (G := G) v₀) i
    rw [red_apply, hv₀r, hu'i] at this
    push_cast
    rw [this, sub_self]
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h1
  set v₁ := v₀ - ((p : ℤ) * a) • dual G i with hv₁
  have hv₁i : (G *ᵥ v₁) i = 1 := by
    rw [hv₁, mulVec_sub, mulVec_smul, mulVec_dual hG, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one]
    linarith
  have hv₁r : red p v₁ = u' := by
    rw [hv₁, red_sub, red_smul, hv₀r]
    simp
  obtain ⟨c₁, hc₁⟩ : ∃ c, qf G v₁ = 2 * p * c := by
    refine two_p_dvd hp (hG.even v₁) ?_
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, cast_qf, hv₁r, hu'q]
  -- then: `vᵀGv ∈ 2p²ℤ`
  set t : ℤ := -c₁ * (((u' j)⁻¹).val : ℤ) with ht
  set v := v₁ + ((p : ℤ) * t) • dual G j with hv
  have hvi : (G *ᵥ v) i = 1 := by
    rw [hv, mulVec_add, mulVec_smul, mulVec_dual hG, Pi.add_apply, Pi.smul_apply, hv₁i, Pi.single_apply,
      if_neg (Ne.symm hji), smul_zero, add_zero]
  have hvr : red p v = u' := by
    rw [hv, red_add, red_smul, hv₁r]
    simp
  have hv₁j : (v₁ j : ZMod p) = u' j := by rw [← red_apply, hv₁r]
  have hkey : ((c₁ + t * v₁ j : ℤ) : ZMod p) = 0 := by
    rw [ht]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hv₁j, mul_assoc, inv_mul_cancel₀ hj]
    ring
  obtain ⟨e, he⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hkey
  obtain ⟨d, hd⟩ := hG.even (dual G j)
  refine ⟨(v, i), hvi, ⟨e + t ^ 2 * d, ?_⟩, μ, hμ0, hvr⟩
  have hq := qf_add_smul hG v₁ (dual G j) ((p : ℤ) * t)
  rw [dual_dot hG] at hq
  show qf G v = _
  rw [hv, hq, hc₁, hd]
  linear_combination (2 * (p : ℤ)) * he

/-- The chosen lift of `u`: the vector `v` and the index `i`. -/
def liftOf (hG : Gram G) (hp : p ≠ 2) {u : Fin n → ZMod p} (hu : u ∈ isoVec G p) : (Fin n → ℤ) × Fin n :=
  (exists_lift hG hp hu).choose

theorem liftOf_spec (hG : Gram G) (hp : p ≠ 2) {u : Fin n → ZMod p} (hu : u ∈ isoVec G p) :
    (G *ᵥ (liftOf hG hp hu).1) (liftOf hG hp hu).2 = 1 ∧ (∃ c : ℤ, qf G (liftOf hG hp hu).1 = 2 * p ^ 2 * c) ∧
      ∃ μ : ZMod p, μ ≠ 0 ∧ red p (liftOf hG hp hu).1 = μ • u :=
  (exists_lift hG hp hu).choose_spec

/-- **The Kneser step along `u`**: the tree's `RH.AbsoluteShtuka.KneserData` for `ℤⁿ ⊂ ℚⁿ` with the form `xᵀGy`, `v` the
lift of `u` and `y = eᵢ`. -/
def kneserOf (hG : Gram G) (hp : p ≠ 2) {u : Fin n → ZMod p} (hu : u ∈ isoVec G p) : KneserData (form G) where
  L := lat n
  p := p
  hp := Fact.out
  v := castVec n (liftOf hG hp hu).1
  y := castVec n (Pi.single (liftOf hG hp hu).2 1)
  hv := mem_lat.mpr ⟨_, rfl⟩
  hy := mem_lat.mpr ⟨_, rfl⟩
  hyv := by
    rw [form_cast, single_dotProduct, one_mul, (liftOf_spec hG hp hu).1, Int.cast_one]
  hvv := by
    obtain ⟨c, hc⟩ := (liftOf_spec hG hp hu).2.1
    refine ⟨c, ?_⟩
    rw [form_cast_qf, hc]
    push_cast
    ring
  symm := form_symm hG
  integral := lat_integral
  even := lat_even hG

/-! ## 5. The vectors of the neighbour -/

/-- The old vectors along `u`: `x` of norm `2m` with `x ⊥ u` mod `p`. -/
def oldSet (hG : Gram G) (u : Fin n → ZMod p) (m : ℕ) : Finset (Fin n → ℤ) :=
  (shell hG (2 * m)).filter fun x => red p x ⬝ᵥ (Gbar G p *ᵥ u) = 0

/-- The new vectors along `u`: `z` of norm `2mp²`, nonzero mod `p`, on the line of `u` mod `p`. -/
def newSet (hG : Gram G) (u : Fin n → ZMod p) (m : ℕ) : Finset (Fin n → ℤ) :=
  (shell hG (2 * m * p ^ 2)).filter fun z => red p z ≠ 0 ∧ ∃ μ : ZMod p, red p z = μ • u

/-- The vectors of norm `2m` of the neighbour along `u`. -/
def nbrShell (hG : Gram G) (hp : p ≠ 2) {u : Fin n → ZMod p} (hu : u ∈ isoVec G p) (m : ℕ) : Set (Fin n → ℚ) :=
  {w | w ∈ (kneserOf hG hp hu).L' ∧ form G w w = 2 * m}

theorem dvd_dot_iff (hG : Gram G) (hp : p ≠ 2) {u : Fin n → ZMod p} (hu : u ∈ isoVec G p) (x : Fin n → ℤ) :
    (p : ℤ) ∣ x ⬝ᵥ (G *ᵥ (liftOf hG hp hu).1) ↔ red p x ⬝ᵥ (Gbar G p *ᵥ u) = 0 := by
  obtain ⟨μ, hμ0, hred⟩ := (liftOf_spec hG hp hu).2.2
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, red_dot, hred, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_eq_zero,
    or_iff_right hμ0]

/-- **The vectors of a neighbour are the old ones and `1/p` times the new ones** (from the tree's
`RH.EichlerRelation.mem_L'_even_iff`). -/
theorem nbrShell_eq (hG : Gram G) (hp : p ≠ 2) {u : Fin n → ZMod p} (hu : u ∈ isoVec G p) (m : ℕ) :
    nbrShell hG hp hu m = ↑((oldSet hG u m).image (castVec n) ∪
      (newSet hG u m).image fun z => (p : ℚ)⁻¹ • castVec n z) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hKp : (kneserOf hG hp hu).p = p := rfl
  have hKv : (kneserOf hG hp hu).v = castVec n (liftOf hG hp hu).1 := rfl
  have hKL : ∀ w, w ∈ (kneserOf hG hp hu).L ↔ ∃ x, castVec n x = w := fun w => mem_lat
  obtain ⟨μ, hμ0, hred⟩ := (liftOf_spec hG hp hu).2.2
  ext w
  simp only [nbrShell, Set.mem_ofPred_eq, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image,
    Finset.mem_coe, oldSet, newSet, Finset.mem_filter, mem_shell]
  constructor
  · rintro ⟨hw, hB⟩
    have hB' : form G w w = 2 * ((m : ℤ) : ℚ) := by rw [Int.cast_natCast]; exact hB
    rcases (RH.EichlerRelation.mem_L'_even_iff (kneserOf hG hp hu) hB').mp hw with ⟨hL, z, hz⟩ |
      ⟨hL, y, hy, k, hk⟩
    · obtain ⟨x, rfl⟩ := (hKL w).mp hL
      left
      refine ⟨x, ⟨?_, ?_⟩, rfl⟩
      · rw [form_cast_qf] at hB
        exact_mod_cast hB
      · rw [← dvd_dot_iff hG hp hu]
        rw [hKv, form_cast, hKp] at hz
        exact ⟨z, by exact_mod_cast hz⟩
    · obtain ⟨y₀, rfl⟩ := (hKL y).mp hy
      right
      rw [hKp, hKv] at hk
      set z := (p : ℤ) • y₀ + k • (liftOf hG hp hu).1 with hz
      have hcz : castVec n z = (p : ℤ) • w := by
        rw [hz, map_add, map_zsmul, map_zsmul]
        exact hk.symm
      have hwz : (p : ℚ)⁻¹ • castVec n z = w := by
        rw [hcz, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, inv_mul_cancel₀ hp0, one_smul]
      refine ⟨z, ⟨?_, ?_, ?_⟩, hwz⟩
      · have h2 : form G (castVec n z) (castVec n z) = 2 * m * p ^ 2 := by
          rw [hcz, ← Int.cast_smul_eq_zsmul ℚ]
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hB]
          push_cast
          ring
        rw [form_cast_qf] at h2
        exact_mod_cast h2
      · intro h0
        obtain ⟨z', hz'⟩ := exists_eq_p_smul h0
        apply hL
        refine (hKL w).mpr ⟨z', RH.EichlerRelation.zsmul_cancel (kneserOf hG hp hu) ?_⟩
        rw [hKp, ← map_zsmul, ← hz', hcz]
      · refine ⟨(k : ZMod p) * μ, ?_⟩
        rw [hz, red_add, red_p_smul, zero_add, red_smul, hred, smul_smul]
  · rintro (⟨x, ⟨hx, hxu⟩, rfl⟩ | ⟨z, ⟨hz, hz0, ν, hν⟩, rfl⟩)
    · have hB : form G (castVec n x) (castVec n x) = 2 * ((m : ℤ) : ℚ) := by
        rw [form_cast_qf, hx]
        push_cast
        ring
      refine ⟨(RH.EichlerRelation.mem_L'_even_iff (kneserOf hG hp hu) hB).mpr
        (Or.inl ⟨(hKL _).mpr ⟨x, rfl⟩, ?_⟩), ?_⟩
      · obtain ⟨z, hz⟩ := (dvd_dot_iff hG hp hu x).mpr hxu
        refine ⟨z, ?_⟩
        rw [hKv, form_cast, hKp, hz]
        push_cast
        ring
      · rw [Int.cast_natCast] at hB
        exact hB
    · have hcz : castVec n z = (p : ℤ) • ((p : ℚ)⁻¹ • castVec n z) := by
        rw [← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, mul_inv_cancel₀ hp0, one_smul]
      have hB : form G ((p : ℚ)⁻¹ • castVec n z) ((p : ℚ)⁻¹ • castVec n z) = 2 * ((m : ℤ) : ℚ) := by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, form_cast_qf, hz]
        push_cast
        field_simp
      refine ⟨(RH.EichlerRelation.mem_L'_even_iff (kneserOf hG hp hu) hB).mpr (Or.inr ⟨?_, ?_⟩), ?_⟩
      · intro hL
        obtain ⟨x, hx⟩ := (hKL _).mp hL
        apply hz0
        have : z = (p : ℤ) • x := castVec_injective (by rw [map_zsmul, hx, ← hcz])
        rw [this, red_p_smul]
      · set k : ℤ := ((ν * μ⁻¹).val : ℤ) with hk
        have hr : red p (z - k • (liftOf hG hp hu).1) = 0 := by
          rw [red_sub, red_smul, hred, hν, hk, smul_smul, Int.cast_natCast, ZMod.natCast_zmod_val, mul_assoc,
            inv_mul_cancel₀ hμ0, mul_one, sub_self]
        obtain ⟨y₀, hy₀⟩ := exists_eq_p_smul hr
        refine ⟨castVec n y₀, (hKL _).mpr ⟨y₀, rfl⟩, k, ?_⟩
        rw [hKp, hKv, ← hcz, ← map_zsmul, ← map_zsmul, ← map_add, ← hy₀, sub_add_cancel]
      · rw [Int.cast_natCast] at hB
        exact hB

/-- **The count**: the neighbour along `u` has `#old + #new` vectors of norm `2m`. -/
theorem ncard_nbrShell (hG : Gram G) (hp : p ≠ 2) {u : Fin n → ZMod p} (hu : u ∈ isoVec G p) (m : ℕ) :
    (nbrShell hG hp hu m).ncard = (oldSet hG u m).card + (newSet hG u m).card := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hinj : Function.Injective fun z : Fin n → ℤ => (p : ℚ)⁻¹ • castVec n z := fun a b h =>
    castVec_injective (smul_right_injective (Fin n → ℚ) (inv_ne_zero hp0) h)
  rw [nbrShell_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ castVec_injective, Finset.card_image_of_injective _ hinj]
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hw1
  obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hw2
  have hzx' : (p : ℚ)⁻¹ • castVec n z = castVec n x := hzx
  have hz0 := (Finset.mem_filter.mp hz).2.1
  apply hz0
  have : z = (p : ℤ) • x := castVec_injective (by
    rw [map_zsmul, ← hzx', ← Int.cast_smul_eq_zsmul ℚ, smul_smul, Int.cast_natCast, mul_inv_cancel₀ hp0, one_smul])
  rw [this, red_p_smul]

end RH.EichlerProof
