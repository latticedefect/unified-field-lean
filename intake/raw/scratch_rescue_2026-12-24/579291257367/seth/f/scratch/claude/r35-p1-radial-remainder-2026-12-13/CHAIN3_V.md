# Third-link V block: the radial entry changes sign, and K₃N = 0 for an admissible exterior

Status: PAPER (not Lean-checked, no numerics). β > 0. Notation and R1–R5 of CHAIN3_K3.md ("K3"). Answer: the V
block has NO lower bound uniform over admissible exteriors, neither for |K̂N| nor for ⟨N,K̂N⟩, N ∈ V. For large β
there is an admissible exterior with K₃e₀ = 0, e₀ ∈ V. This settles (b) of the K₃ question for one direction;
K3 said "(b) not decided". The trace and (AN) are untouched. No symbolic check was needed (one-line derivatives).
Dup gate (/usr/bin/grep: far cap, far pole, anti-aligned, radial entry, φ_odd, V block): INCR.md:90 (anti-aligned
frames, z ≤ 0, left open there; other object) and antigravity o3-posrg EXP5_REPORT.md:41 (anti-aligned block-spin
boundary, numerical, other kernel). The other hits (frame tilts, crossovers) are unrelated. Nothing reused.

## Setting

m = 1: V = ℝe₀, α_i := ⟨A_i,e₀⟩, x := ⟨S,e₀⟩ ∈ [−1,1]. By K3 P2, K̂e₀ = D e₀ with
D = ⟨e₀,K̂e₀⟩ = Cov_ν(φ_{α₃}, φ_{α₁}),
    φ_α(x) := ⟨H(αe₀ + S), e₀⟩ = u(βr)(α + x)/r,    r = r_α(x) := √(α² + 1 + 2αx),
where ν, the law of x, is ∝ e^{W(x)}(1 − x²)^{1/2} dx with W concave (K3 P3; Haar on S³ pushes to (1 − x²)^{1/2}).
v(κ) := u'(κ) (INCR), ε(κ) := κv(κ)/u(κ) ∈ (0,1] (CHAIN3), g := u(βr)/r. Facts: v ≤ u/κ (INCR V1), and the
Hankel expansion of I_ν (DLMF 10.40.1) gives u = 1 − 3/(2κ) + O(κ⁻²), v = 3/(2κ²) + O(κ⁻³), so ε(κ) → 0.

## Result

(V0) [PROV] Radial profile. φ_α'(x) = g[1 − (1 − ε(βr)) α(α + x)/r²], and r² − α(α + x) = 1 + αx. So φ_α' ≥ gε > 0
     on {1 + αx ≥ 0}, hence on all of [−1,1] if |α| ≤ 1. For α = a > 1, at the far pole x = −1:
         φ_a'(−1) = g (aε − 1)/(a − 1),  ε at κ = β(a − 1):  negative iff ε(β(a − 1)) < 1/a  (all large β).
     The data point (Y₂ = 0, A₃ = −A₁ = −ae₀, N = e₀): the identity ⟨N,K̂N⟩ = Var φ_o − Var φ_e and the
     pointwise step are correct. The step needs (φ(x) − φ(0))(φ(0) − φ(−x)) ≥ 0 on [0,1], which holds when φ_a
     is monotone, so for every β when a ≤ 1. "φ increasing" is false for a > 1 at large β, so that case is not
     covered. (LOCAL, not a bound: there ν concentrates at x = 0, where φ_a'(0) = g(1 + εa²)/(1 + a²) > 0.)
(V1) [PROV] Negative radial entry. Exterior E(a, y₀): Y₁ = ae₀, Y₂ = −y₀e₀, Y₃ = 0, R₂ arbitrary, with
     1 < a ≤ 5 and a/(a − 1) < y₀ ≤ 4 (admissible: |Y₂| ≤ 4, since ℓ₂ has two of its six plaquettes in the
     chain; erratum by lead, the draft had y₀ ≤ 5). Then V = ℝe₀, K̂e₀ = D e₀ and
         lim_{β→∞} β² D  =  −3 / (2 (a − 1)² λ₀²),      λ₀ := y₀ − a/(a − 1) > 0.
     So ⟨e₀,K̂e₀⟩ < 0 for β ≥ β₀(a, y₀) (β₀ not explicit), of size β⁻². The V⊥ block (K3 R2) is of order β⁻¹ here.
(V2) [PROV] Exact zero. Fix y₀ ∈ (5/4, 4] and β ≥ β₀(5, y₀). There is a* ∈ (0, 5) such that the admissible
     exterior Y₁ = a*e₀, Y₂ = −y₀e₀, Y₃ = 0 has K₃e₀ = 0. So for such β, no bound |K₃N| ≥ c > 0 or ⟨N,K̂N⟩ ≥ c > 0
     holds uniformly over admissible exteriors and unit N ∈ V. What survives uniformly is K3 R2:
     |K₃N| ≥ κ_β|P_⊥N|.
(V3) [PROV] D < 0 is an open condition: every exterior near E(a, y₀), including ones with m = 2 or 3, has
     ⟨N,K̂N⟩ < 0 for N near e₀, at the same β (K̂ depends continuously on (Y₁, Y₂, Y₃, R₂)).
(V4) Trace and (AN) are untouched. In E(a, y₀), Y₃ = 0 gives F₃ = u(β)S and ρ₃ = 0, so tr K̂ > 0 (K3 R4): the V⊥
     part (order β⁻¹) dominates the negative V entry (order β⁻²). (AN) is neither proved nor refuted.

Where the V block fails, exactly. The middle link sits in the far cap of U₁'s exterior field: S₂ ≈ −Ŷ₁, so the
plaquette ⟨U₁,S₂⟩ ≈ −1 is frustrated. There U₁'s radial component u(β|Y₁+S₂|)·cos(tilt) DEcreases as S₂ leaves the
pole. The geometric loss −ξ/(a−1)² (ξ = 1 + x) beats the modulus gain, which is O(βv) = O(1/β), while S₃, whose
only field is S₂, follows S₂. K3's local picture L does not see this: at S₀ = −e₀, T ∩ V = 0. The effect is second
order: x = −1 + |P_⊥S|²/2 + …. The β⁻² size matches K3's warning (O(ε₁) × variance), but the sign comes from a
non-monotone φ_a, not from a small perturbation of a monotone map.

## Proof

P0 (V0). d/dr[u(βr)/r] = (βrv − u)/r² = −u(1 − ε)/r² and dr/dx = α/r, so φ_α' = g − g(1 − ε)α(α + x)/r².
If 1 + αx ≥ 0 then α(α + x) ≤ r², so φ_α' ≥ gε. At x = −1, α = a: r = a − 1 and a(a − 1)/r² = a/(a − 1).
Symmetric case: x ↦ −x preserves ν, ⟨F₃,e₀⟩(x) = −φ(−x), and with even/odd parts φ_e, φ_o:
Cov(φ_o − φ_e, φ_e + φ_o) = Var φ_o − Var φ_e (E φ_o = 0, E[φ_oφ_e] = 0). With p := φ(x) − φ(0),
q := φ(0) − φ(−x): φ_o = (p + q)/2 and φ_e − φ(0) = (p − q)/2; |p − q| ≤ |p + q| iff pq ≥ 0. Then
Var φ_e ≤ E(φ_e − φ(0))² ≤ E φ_o² = Var φ_o.

P1 (V1). (i) Y₃ = 0: A₃ = 0, 𝒵(A₃ + S) = Z₀(β) is constant and F₃ = H(S) = u(β)S, so D = u(β)Cov_ν(x, φ_a(x)).
(ii) W(x) = −βy₀x + log Z₀(βr(x)) + const, r ∈ [a − 1, a + 1]. W'(x) = β(−y₀ + a u(βr)/r), so W'(−1) = −βλ_β with
λ_β := y₀ − a u(β(a−1))/(a−1) ∈ [λ₀, y₀] and λ_β → λ₀ (u ↑ 1). W'' = β²v(βr)a²/r² − βu(βr)a²/r³, and
βv(βr) ≤ u/r gives |W''| ≤ 2βa²/(a − 1)³.
(iii) ζ := β(1 + x) ∈ [0, 2β] has density ∝ q_β(ζ) := exp(W(−1 + ζ/β) − W(−1)) ζ^{1/2}(1 − ζ/(2β))^{1/2}.
Concavity gives W(−1 + ξ) − W(−1) ≤ W'(−1)ξ ≤ −βλ₀ξ, so q_β(ζ) ≤ ζ^{1/2}e^{−λ₀ζ}. By Taylor the exponent is
−λ_βζ + R with |R| ≤ a²ζ²/((a − 1)³β) → 0. By dominated convergence, expectations under q_β of functions bounded
by C(1 + ζ²) that converge pointwise tend to their Gamma(3/2, λ₀) values; Var_Γ ζ = 3/(2λ₀²).
(iv) With c(x) := (a + x)/r:  f_β(ζ) := β(φ_a(−1 + ζ/β) − φ_a(−1))
     = u(β(a − 1))·β(c(−1 + ζ/β) − 1) + c·β(u(βr) − u(β(a − 1))).
c'(x) = (1 + ax)/r³, c'(−1) = −1/(a − 1)², |c'| ≤ (1 + a)/(a − 1)³: the first term → −ζ/(a − 1)² and is ≤ Cζ.
r − (a − 1) = 2a(1 + x)/(r + a − 1) ≤ aξ/(a − 1) and 0 < c ≤ 1, so 0 ≤ second ≤ (a/(a − 1)) ζ · β sup_{κ≥β(a−1)} v(κ).
This is ≤ aζ/(a − 1)² by v ≤ 1/κ, and → 0 because κ²v(κ) is bounded.
(v) β²Cov_ν(x, φ_a) = Cov_q(ζ, f_β) → Cov_Γ(ζ, −ζ/(a − 1)²) = −3/(2λ₀²(a − 1)²) by (iii)–(iv), and u(β) → 1.

P2 (V2). a ↦ D(a, β) is continuous on [0, 5] (continuous integrand on compact S³, positive density). At a = 0,
F₁ = u(β)S and D(0, β) = u(β)²Var_ν(x) > 0. V1 with a = 5 (5/(5 − 1) = 5/4 < y₀) gives D(5, β) < 0. The
intermediate value theorem gives a*, and K₃e₀ = R₂ᵀK̂e₀ = 0. Admissibility: any vector of norm ≤ 5 is a sum of five
unit staples, and Y₃ = 0 is the empty (or a cancelling) sum. Along the path V = ℝe₀ (Y₂ ≠ 0), so K̂e₀ ∥ e₀.

P3 (V3). Continuity of the exterior ↦ K̂ map (dominated integrands) and K3 R2 for the block form when m = 1.

## Controls

U(1) (S¹, u = I₁/I₀): P0 holds verbatim, with ε = κu'/u and the same φ_α'. The K3 R2 block argument works for m = 1
(V⊥ = ℝ). ν ∝ e^{W}(1 − x²)^{−1/2}, so ζ → Gamma(1/2, λ₀) and V1 holds with limit −1/(2(a − 1)²λ₀²). This uses
v ≤ u/κ (Amos) and κ²v bounded (Hankel). V2 and V3 hold verbatim. So the sign change is NOT SU(2)-specific.
5D SU(2) (|Y₁| ≤ 7, |Y₂| ≤ 6): V0–V3 hold with a ≤ 7, y₀ ≤ 6 (and 5/4 by 7/6 in V2).

## Not done

- β₀ is not explicit (that needs quantitative Laplace bounds and explicit Bessel-ratio bounds).
- No exterior with tr K₃ ≤ 0 is found or excluded; (AN) is open.
- In the data-point family (A₃ = −A₁, Y₂ = 0) with a > 1 and large β, the sign of ⟨e₀,K̂e₀⟩ is not decided
  (only the local remark in V0).
- No non-uniform positive bound for the V block (e.g. excluding far-cap exteriors, or averaged over the exterior
  Gibbs law). Consequence for CHAIN3 M3: with a probe in V the linear test can vanish at the third link for some
  admissible exteriors; only P_⊥N carries a uniform bound.
- One chain, fixed exterior: a local estimate, not mass-gap progress. No Lean. CHAIN3_K3.md, SHA256SUMS untouched.
