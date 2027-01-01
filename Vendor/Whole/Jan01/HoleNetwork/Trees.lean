import Vendor.Whole.Jan01.HoleNetwork.Network
import Vendor.Whole.Dec25.PictureJoins.WalkRatio

/-!
# The trees of the shtuka's network are pinned by the photon's hole

Tom, 2027-01-01: "wire it up and join it and see where it take us". `Network.lean` put the network's walk, its modes and its
springs on the photon's hole. Here the springs are multiplied: the number of spanning trees of the network, which is the cusp
value of the mass laws (`RH.NetworkTrees.sum_treeCount_eq_cuspDet`, Kirchhoff's theorem), lies between the stiffness bounds
raised to the number of springs' modes.

* **`trace_adjugate_conj`**: `tr adj(P A Q) = tr adj A` when `P Q = Q P = 1`.
* `symLap`, **`symLap_conj`**, **`symLap_isHermitian`**: the Laplacian `(q + 1) − B` in the frame of the square roots of the
  masses is symmetric (Eichler's balance), and conjugate to `(q + 1) − B`.
* **`zero_mode`**: with Ramanujan's bound and `q ≥ 2`, a mode `B u = (q + 1) u` off the constants is `0`.
* **`eig_bounds`**, **`zero_unique`**, `exists_zero`: of the eigenvalues of the symmetric Laplacian exactly one is `0`, and the
  others lie between `4(M − a) = (√q − 1)²` and `4(M + a) = (√q + 1)²`, `M`, `a` the photon hole's mass and spin.
* **`trees_bounds`**: `(4(M − a))^{h − 1} ≤ ∑ⱼ trees toward j ≤ (4(M + a))^{h − 1}`, `h` the number of classes.
* **`no_gap_iff_opening`**: the walk has no gap, `r = 1`, exactly when the photon's hole is on the opening `a² = r₊²` of
  `RH.HoleSheet` and `RH.HoleStretch` (in four dimensions the extremal spin, `kerr_opens_cold`).
* **`trees_every_level`**: at every prime level `p` and every prime `ℓ ≠ p`, for the `ℓ`-isogeny network of the supersingular
  classes, `(√ℓ − 1)^{2(h − 1)} ≤ ∑ⱼ trees ≤ (√ℓ + 1)^{2(h − 1)}`, no hypothesis.

**What it teaches.** The cusp value that the mass laws divide (`mass_dvd_trees`) is a product of `h − 1` stiffnesses, each
between `4(M − a)` and `4(M + a)` of one hole: the number of trees per class is `16(M² − a²)`'s square root up to the spread
`(M + a)/(M − a)` per mode. At `q = 1` the photon's hole would be extremal and the lower bound `0`.

**Triviality check.** The two bounds are Ramanujan's bound at every level (`ramanujan_every_level`) with the spectral theorem;
new is the count of zero modes (one, by the bound itself at `q ≥ 2`) and the passage from the symmetric frame to the trees.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HoleNetwork

open Finset Matrix YangMills

/-! ## 1. The trace of the adjugate is a class function -/

section conj

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **`tr adj(P A Q) = tr adj A` for `P Q = Q P = 1`.** -/
theorem trace_adjugate_conj {A P Q : Matrix n n ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    (P * A * Q).adjugate.trace = A.adjugate.trace := by
  have hP : P.adjugate = P.det • Q := by
    calc P.adjugate = (Q * P) * P.adjugate := by rw [hQP, Matrix.one_mul]
      _ = Q * (P * P.adjugate) := by rw [Matrix.mul_assoc]
      _ = P.det • Q := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have hQ : Q.adjugate = Q.det • P := by
    calc Q.adjugate = (P * Q) * Q.adjugate := by rw [hPQ, Matrix.one_mul]
      _ = P * (Q * Q.adjugate) := by rw [Matrix.mul_assoc]
      _ = Q.det • P := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  have hd : Q.det * P.det = 1 := by rw [← Matrix.det_mul, hQP, Matrix.det_one]
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hP, hQ]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm P, Matrix.mul_assoc, hQP, Matrix.mul_one, ← mul_assoc, mul_comm P.det Q.det, hd, one_mul]

end conj

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (F : HalfStepFamily ι)

/-! ## 2. The Laplacian in the frame of the masses -/

/-- The Laplacian of the network, `(q + 1) − B`. -/
def lap : Matrix ι ι ℝ := Matrix.of fun i j => ((F.q : ℝ) + 1) * (1 : Matrix ι ι ℝ) i j - (F.count i j : ℝ)

/-- The Laplacian in the frame of the square roots of the masses. -/
def symLap : Matrix ι ι ℝ :=
  Matrix.of fun i j => ((F.q : ℝ) + 1) * (1 : Matrix ι ι ℝ) i j - √(F.mass i) * (F.count i j : ℝ) / √(F.mass j)

theorem sqrt_mass_pos (i : ι) : 0 < √(F.mass i) := Real.sqrt_pos.2 (F.mass_pos i)

/-- **It is conjugate to the Laplacian.** -/
theorem symLap_conj : symLap F = diagonal (fun i => √(F.mass i)) * lap F * diagonal (fun i => 1 / √(F.mass i)) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [symLap, lap, Matrix.of_apply, Matrix.one_apply]
  have hi := (sqrt_mass_pos F i).ne'
  have hj := (sqrt_mass_pos F j).ne'
  by_cases h : i = j
  · subst h; simp only [if_true]; field_simp; try ring
  · simp only [h, if_false]; field_simp; try ring

/-- **It is symmetric**: Eichler's balance. -/
theorem symLap_isHermitian : (symLap F).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  simp only [star_trivial, symLap, Matrix.of_apply, Matrix.one_apply]
  have hi := (sqrt_mass_pos F i).ne'
  have hj := (sqrt_mass_pos F j).ne'
  have key : √(F.mass j) * (F.count j i : ℝ) / √(F.mass i) = √(F.mass i) * (F.count i j : ℝ) / √(F.mass j) := by
    rw [div_eq_div_iff hi hj]
    have h1 := Real.sq_sqrt (F.mass_pos i).le
    have h2 := Real.sq_sqrt (F.mass_pos j).le
    have hb := F.balance i j
    linear_combination (F.count j i : ℝ) * h2 - (F.count i j : ℝ) * h1 - hb
  rw [key]
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · simp [hij, Ne.symm hij]

/-- The symmetric Laplacian on `y`, in terms of the network on `y/√mass`. -/
theorem symLap_sum (y : ι → ℝ) (i : ι) :
    ∑ j, symLap F i j * y j = ((F.q : ℝ) + 1) * y i - √(F.mass i) * ∑ j, (F.count i j : ℝ) * (y j / √(F.mass j)) := by
  simp only [symLap, Matrix.of_apply, sub_mul, sum_sub_distrib, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, sum_ite_eq, mem_univ, if_true, mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by ring

/-- **A mode of the symmetric Laplacian is a mode of the network**: `S y = μ y` gives `B u = (q + 1 − μ) u` for `u = y/√mass`. -/
theorem symLap_mode {y : ι → ℝ} {μ : ℝ} (hy : ∀ i, ∑ j, symLap F i j * y j = μ * y i) (i : ι) :
    ∑ j, (F.count i j : ℝ) * (y j / √(F.mass j)) = ((F.q : ℝ) + 1 - μ) * (y i / √(F.mass i)) := by
  have h := hy i
  rw [symLap_sum] at h
  have hi := (sqrt_mass_pos F i).ne'
  have e : ∑ j, (F.count i j : ℝ) * (y j / √(F.mass j)) = ((F.q : ℝ) + 1 - μ) * y i / √(F.mass i) := by
    rw [eq_div_iff hi]; linear_combination -h
  rw [e]; ring

/-! ## 3. One zero mode, and the others between `4(M − a)` and `4(M + a)` -/

/-- **With the bound and `q ≥ 2` a photon mode off the constants is zero.** -/
theorem zero_mode (h : F.Ramanujan) (hq : 2 ≤ F.q) {u : ι → ℝ} (he : ∀ i, ∑ j, (F.count i j : ℝ) * u j = ((F.q : ℝ) + 1) * u i)
    (hs : ∑ i, F.mass i * u i = 0) : u = 0 := by
  have hb := h u hs
  simp only [he] at hb
  have e : ∑ i, F.mass i * (((F.q : ℝ) + 1) * u i) ^ 2 = ((F.q : ℝ) + 1) ^ 2 * ∑ i, F.mass i * u i ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e] at hb
  have hq2 : (2 : ℝ) ≤ F.q := by exact_mod_cast hq
  have hS0 : 0 ≤ ∑ i, F.mass i * u i ^ 2 := sum_nonneg fun i _ => mul_nonneg (F.mass_pos i).le (sq_nonneg _)
  have h3 : ((F.q : ℝ) - 1) ^ 2 * ∑ i, F.mass i * u i ^ 2 ≤ 0 := by
    have e2 : ((F.q : ℝ) - 1) ^ 2 * ∑ i, F.mass i * u i ^ 2 =
        ((F.q : ℝ) + 1) ^ 2 * ∑ i, F.mass i * u i ^ 2 - 4 * F.q * ∑ i, F.mass i * u i ^ 2 := by ring
    rw [e2]; linarith
  have h4 : (1 : ℝ) ≤ ((F.q : ℝ) - 1) ^ 2 := by nlinarith
  have hS : ∑ i, F.mass i * u i ^ 2 = 0 := le_antisymm (by nlinarith [mul_nonneg (sub_nonneg.2 h4) hS0]) hS0
  funext i
  have hi := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (F.mass_pos i).le (sq_nonneg (u i))).1 hS i (mem_univ i)
  have := (mul_eq_zero.1 hi).resolve_left (F.mass_pos i).ne'
  simpa using this

section eigen

variable {F}
variable (hS : (symLap F).IsHermitian)

/-- The eigenvectors as functions. -/
def vec (k : ι) : ι → ℝ := ⇑(hS.eigenvectorBasis k)

theorem vec_eigen (k i : ι) : ∑ j, symLap F i j * vec hS k j = hS.eigenvalues k * vec hS k i := by
  have := congrFun (hS.mulVec_eigenvectorBasis k) i
  simpa [Matrix.mulVec, dotProduct, vec] using this

theorem vec_ne_zero (k : ι) : vec hS k ≠ 0 := by
  intro h0
  apply hS.eigenvectorBasis.orthonormal.ne_zero k
  have : WithLp.ofLp (hS.eigenvectorBasis k) = WithLp.ofLp (0 : EuclideanSpace ℝ ι) := by
    rw [WithLp.ofLp_zero]; exact h0
  exact WithLp.ofLp_injective 2 this

theorem vec_dot (a b : ι) : ∑ i, vec hS a i * vec hS b i = if a = b then 1 else 0 := by
  have h := hS.eigenvectorBasis.orthonormal
  rw [orthonormal_iff_ite] at h
  have := h b a
  rw [EuclideanSpace.inner_eq_star_dotProduct] at this
  simpa [dotProduct, vec, eq_comm, star_trivial] using this

/-- The mode of the network of the eigenvector `k`. -/
def mode (k : ι) : ι → ℝ := fun i => vec hS k i / √(F.mass i)

theorem mode_eigen (k i : ι) :
    ∑ j, (F.count i j : ℝ) * mode hS k j = ((F.q : ℝ) + 1 - hS.eigenvalues k) * mode hS k i :=
  symLap_mode F (vec_eigen hS k) i

theorem mode_ne_zero (k : ι) : mode hS k ≠ 0 := by
  intro h0
  apply vec_ne_zero hS k
  funext i
  have := congrFun h0 i
  simp only [mode, Pi.zero_apply, div_eq_zero_iff] at this
  rcases this with h | h
  · simpa using h
  · exact absurd h (sqrt_mass_pos F i).ne'

/-- **An eigenvalue that is not zero lies between `4(M − a)` and `4(M + a)`.** -/
theorem eig_bounds (h : F.Ramanujan) {k : ι} (hk : hS.eigenvalues k ≠ 0) :
    4 * (photonM F.q - photonA F.q) ≤ hS.eigenvalues k ∧ hS.eigenvalues k ≤ 4 * (photonM F.q + photonA F.q) := by
  have hne : (F.q : ℝ) + 1 - hS.eigenvalues k ≠ (F.q : ℝ) + 1 := by intro h'; apply hk; linarith
  have h1 := mode_sq_le F h (mode_ne_zero hS k) (mode_eigen hS k) hne
  have hq0 : (0 : ℝ) ≤ F.q := Nat.cast_nonneg _
  have hs := Real.sq_sqrt hq0
  have hs0 := Real.sqrt_nonneg (F.q : ℝ)
  rw [four_gap hq0, four_sum hq0]
  have h2 : |(F.q : ℝ) + 1 - hS.eigenvalues k| ≤ 2 * √(F.q : ℝ) := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    calc √(((F.q : ℝ) + 1 - hS.eigenvalues k) ^ 2) ≤ √(4 * (F.q : ℝ)) := Real.sqrt_le_sqrt h1
      _ = 2 * √(F.q : ℝ) := by rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have := abs_le.1 h2
  constructor <;> nlinarith [this.1, this.2]

/-- **There is only one zero eigenvalue**: two would give a photon mode off the constants. -/
theorem zero_unique (h : F.Ramanujan) (hq : 2 ≤ F.q) {a b : ι} (ha : hS.eigenvalues a = 0) (hb : hS.eigenvalues b = 0) : a = b := by
  by_contra hab
  have ea : ∀ i, ∑ j, (F.count i j : ℝ) * mode hS a j = ((F.q : ℝ) + 1) * mode hS a i := fun i => by
    rw [mode_eigen, ha, sub_zero]
  have eb : ∀ i, ∑ j, (F.count i j : ℝ) * mode hS b j = ((F.q : ℝ) + 1) * mode hS b i := fun i => by
    rw [mode_eigen, hb, sub_zero]
  set sa := ∑ i, F.mass i * mode hS a i
  set sb := ∑ i, F.mass i * mode hS b i
  have hsb : sb ≠ 0 := fun h0 => mode_ne_zero hS b (zero_mode F h hq eb h0)
  set w : ι → ℝ := fun i => sb * mode hS a i - sa * mode hS b i with hw
  have ew : ∀ i, ∑ j, (F.count i j : ℝ) * w j = ((F.q : ℝ) + 1) * w i := fun i => by
    simp only [hw, mul_sub, sum_sub_distrib]
    have e1 : ∑ j, (F.count i j : ℝ) * (sb * mode hS a j) = sb * ∑ j, (F.count i j : ℝ) * mode hS a j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, (F.count i j : ℝ) * (sa * mode hS b j) = sa * ∑ j, (F.count i j : ℝ) * mode hS b j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [e1, e2, ea, eb]; ring
  have sw : ∑ i, F.mass i * w i = 0 := by
    simp only [hw, mul_sub, sum_sub_distrib]
    have e1 : ∑ i, F.mass i * (sb * mode hS a i) = sb * sa := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, F.mass i * (sa * mode hS b i) = sa * sb := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [e1, e2]; ring
  have w0 := zero_mode F h hq ew sw
  have hv : ∀ i, sb * vec hS a i = sa * vec hS b i := fun i => by
    have := congrFun w0 i
    simp only [hw, mode, Pi.zero_apply] at this
    have hi := (sqrt_mass_pos F i).ne'
    field_simp at this
    linarith
  have d1 := vec_dot hS a a
  have d2 := vec_dot hS a b
  simp only [if_true, hab, if_false] at d1 d2
  have : sb = sa * ∑ i, vec hS a i * vec hS b i := by
    calc sb = sb * ∑ i, vec hS a i * vec hS a i := by rw [d1, mul_one]
      _ = ∑ i, vec hS a i * (sb * vec hS a i) := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      _ = ∑ i, vec hS a i * (sa * vec hS b i) := sum_congr rfl fun i _ => by rw [hv i]
      _ = sa * ∑ i, vec hS a i * vec hS b i := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [d2, mul_zero] at this
  exact hsb this

/-- **There is a zero eigenvalue**: the symmetric Laplacian kills `√mass`. -/
theorem exists_zero [Nonempty ι] : ∃ k, hS.eigenvalues k = 0 := by
  have hz : (symLap F) *ᵥ (fun i => √(F.mass i)) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [symLap_sum]
    have hi := (sqrt_mass_pos F i).ne'
    have e : ∑ j, (F.count i j : ℝ) * (√(F.mass j) / √(F.mass j)) = (F.q : ℝ) + 1 := by
      have hw : ∑ j, (F.count i j : ℝ) = (F.q : ℝ) + 1 := by exact_mod_cast F.ward i
      rw [← hw]; exact sum_congr rfl fun j _ => by rw [div_self (sqrt_mass_pos F j).ne', mul_one]
    rw [e]; ring
  have hne : (fun i => √(F.mass i)) ≠ 0 := by
    intro h0
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (sqrt_mass_pos F i).ne' (congrFun h0 i)
  have hdet : (symLap F).det = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hne, hz⟩
  rw [hS.det_eq_prod_eigenvalues] at hdet
  simp only [RCLike.ofReal_real_eq_id, id] at hdet
  obtain ⟨k, -, hk⟩ := prod_eq_zero_iff.1 hdet
  exact ⟨k, hk⟩

end eigen

/-! ## 4. The trees -/

/-- **The trees are the product of the nonzero stiffnesses**, and lie between `(4(M − a))^{h−1}` and `(4(M + a))^{h−1}`. -/
theorem trees_bounds [Nonempty ι] (h : F.Ramanujan) (hq : 2 ≤ F.q) :
    (4 * (photonM F.q - photonA F.q)) ^ (Fintype.card ι - 1) ≤ (lap F).adjugate.trace ∧
      (lap F).adjugate.trace ≤ (4 * (photonM F.q + photonA F.q)) ^ (Fintype.card ι - 1) := by
  set hS := symLap_isHermitian F
  set μ := hS.eigenvalues with hμ
  have e1 : (lap F).adjugate.trace = (symLap F).adjugate.trace := by
    rw [symLap_conj]
    refine (trace_adjugate_conj ?_ ?_).symm <;> rw [Matrix.diagonal_mul_diagonal] <;>
      (convert Matrix.diagonal_one using 2; funext i; have := (sqrt_mass_pos F i).ne'; field_simp)
  have e2 : (symLap F).adjugate.trace = (diagonal μ).adjugate.trace := by
    have hsp := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hsp
    have hd : (diagonal (RCLike.ofReal ∘ hS.eigenvalues) : Matrix ι ι ℝ) = diagonal μ := by
      congr 1
    rw [hsp, hd]
    exact trace_adjugate_conj (Unitary.coe_mul_star_self _) (Unitary.coe_star_mul_self _)
  have e3 : (diagonal μ).adjugate.trace = ∑ k, ∏ j ∈ univ.erase k, μ j := by
    rw [Matrix.adjugate_diagonal, Matrix.trace_diagonal]
  obtain ⟨k₀, hk₀⟩ := exists_zero hS
  have e4 : ∑ k, ∏ j ∈ univ.erase k, μ j = ∏ j ∈ univ.erase k₀, μ j := by
    refine sum_eq_single k₀ (fun k _ hk => prod_eq_zero (mem_erase.2 ⟨Ne.symm hk, mem_univ _⟩) hk₀) (by simp)
  have hb : ∀ j ∈ univ.erase k₀, 4 * (photonM F.q - photonA F.q) ≤ μ j ∧ μ j ≤ 4 * (photonM F.q + photonA F.q) :=
    fun j hj => eig_bounds hS h fun h0 => (mem_erase.1 hj).1 (zero_unique hS h hq h0 hk₀)
  have hc0 : 0 ≤ 4 * (photonM F.q - photonA F.q) := by rw [four_gap (Nat.cast_nonneg _)]; positivity
  have hcard : (univ.erase k₀).card = Fintype.card ι - 1 := by rw [card_erase_of_mem (mem_univ _), card_univ]
  rw [e1, e2, e3, e4]
  constructor
  · calc (4 * (photonM F.q - photonA F.q)) ^ (Fintype.card ι - 1) = ∏ _j ∈ univ.erase k₀, 4 * (photonM F.q - photonA F.q) := by
          rw [prod_const, hcard]
      _ ≤ ∏ j ∈ univ.erase k₀, μ j := prod_le_prod (fun _ _ => hc0) fun j hj => (hb j hj).1
  · calc ∏ j ∈ univ.erase k₀, μ j ≤ ∏ _j ∈ univ.erase k₀, 4 * (photonM F.q + photonA F.q) :=
          prod_le_prod (fun j hj => le_trans hc0 (hb j hj).1) fun j hj => (hb j hj).2
      _ = (4 * (photonM F.q + photonA F.q)) ^ (Fintype.card ι - 1) := by rw [prod_const, hcard]

/-- The network's integer Laplacian, cast, is `lap`; so the cusp value of the mass laws is `tr adj(lap)`. -/
theorem cuspDet_cast :
    ((RH.ShtukaMassLaw.cuspDet ((F.q : ℤ) + 1) (Matrix.of fun i j => (F.count i j : ℤ)) : ℤ) : ℝ) = (lap F).adjugate.trace := by
  have hmap : (Int.castRingHom ℝ).mapMatrix (RH.ShtukaMassLaw.cuspOp ((F.q : ℤ) + 1) (Matrix.of fun i j => (F.count i j : ℤ))) =
      lap F := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, RH.ShtukaMassLaw.cuspOp, lap, Matrix.of_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  unfold RH.ShtukaMassLaw.cuspDet
  rw [← hmap, ← RingHom.map_adjugate]
  simp [Matrix.trace, RingHom.mapMatrix_apply]

/-- **The trees of a family with Ramanujan's bound**: `(√q − 1)^{2(h−1)} ≤ ∑ⱼ trees toward j ≤ (√q + 1)^{2(h−1)}`. -/
theorem trees_family [Nonempty ι] (h : F.Ramanujan) (hq : 2 ≤ F.q) :
    (4 * (photonM F.q - photonA F.q)) ^ (Fintype.card ι - 1) ≤ ∑ j, ((RH.NetworkTrees.treeCount (Matrix.of fun i j => (F.count i j : ℤ)) j : ℤ) : ℝ) ∧
      ∑ j, ((RH.NetworkTrees.treeCount (Matrix.of fun i j => (F.count i j : ℤ)) j : ℤ) : ℝ) ≤ (4 * (photonM F.q + photonA F.q)) ^ (Fintype.card ι - 1) := by
  have hrow : ∀ i, ∑ k, (Matrix.of fun i j => (F.count i j : ℤ)) i k = (F.q : ℤ) + 1 := fun i => by
    simp only [Matrix.of_apply]; exact_mod_cast F.ward i
  have e : ∑ j, ((RH.NetworkTrees.treeCount (Matrix.of fun i j => (F.count i j : ℤ)) j : ℤ) : ℝ) = (lap F).adjugate.trace := by
    rw [← cuspDet_cast, ← RH.NetworkTrees.sum_treeCount_eq_cuspDet _ _ hrow]; push_cast; rfl
  rw [e]
  exact trees_bounds F h hq

/-- **The walk has no gap exactly when the photon's hole is on the opening** `a² = r₊²` (`RH.HoleDirections.kerr_opens_cold`,
`RH.HoleSheet.kerr_round`), which is `q = 1`. -/
theorem no_gap_iff_opening (hq : 1 ≤ F.q) : F.r = 1 ↔ photonA F.q ^ 2 = ((F.q : ℝ) / 2) ^ 2 := by
  have hq' : (1 : ℝ) ≤ F.q := by exact_mod_cast hq
  have hM : photonM F.q ≠ 0 := by unfold photonM; positivity
  rw [r_eq_spin_over_mass, div_eq_one_iff_eq hM, (photon_round hq').2.2, (photon_round hq').2.1]

open ModularCurve in
/-- **At every prime level the trees of the shtuka's network are pinned by the photon's hole.** For every prime `p` and every prime
`ℓ ≠ p`, the `ℓ`-isogeny network of the `h` supersingular classes has between `(4(M − a))^{h−1} = (√ℓ − 1)^{2(h−1)}` and
`(4(M + a))^{h−1} = (√ℓ + 1)^{2(h−1)}` spanning trees, summed over their roots. No hypothesis. -/
theorem trees_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      (√(ℓ : ℝ) - 1) ^ (2 * (Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) - 1)) ≤
          ∑ j, ((RH.NetworkTrees.treeCount (Matrix.of fun i j => (F.count i j : ℤ)) j : ℤ) : ℝ) ∧
      ∑ j, ((RH.NetworkTrees.treeCount (Matrix.of fun i j => (F.count i j : ℤ)) j : ℤ) : ℝ) ≤
          (√(ℓ : ℝ) + 1) ^ (2 * (Fintype.card ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) - 1)) := by
  obtain ⟨F, hq, hc, -, hR⟩ := RH.FltInputs.ramanujan_every_level p hp A hA ℓ hℓp hαc hβc
  haveI := RH.PictureJoins.nonempty_ssPlaces p hp A hA
  have hq2 : 2 ≤ F.q := by rw [hq]; exact ℓ.2.two_le
  have hqr : (F.q : ℝ) = (ℓ : ℝ) := by exact_mod_cast hq
  obtain ⟨h1, h2⟩ := trees_family F hR hq2
  rw [four_gap (Nat.cast_nonneg _), hqr, ← pow_mul] at h1
  rw [four_sum (Nat.cast_nonneg _), hqr, ← pow_mul] at h2
  exact ⟨F, hq, hc, h1, h2⟩

end RH.HoleNetwork

end
