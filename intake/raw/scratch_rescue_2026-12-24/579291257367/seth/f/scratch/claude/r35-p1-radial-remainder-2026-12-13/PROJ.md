# Projecting a source-row loop onto the adjacent collar: what survives

Status: PAPER (not Lean-checked, no numerics). β > 0. ⟨X, Y⟩ = ½ Re tr(X Y†) on quaternions, t(X) = ⟨X, 1⟩.
Question: does a homogeneous shared-link component survive the projection with a quantitative coefficient?
Answer: pointwise yes, with an explicit coefficient; as a member of the homogeneous class no.

## P1. Exact projection of a loop through one hidden link

Let ℓ be a source-row link, F = Re tr(U_ℓ N) = 2⟨U_ℓ, N†⟩ a loop through ℓ once (N exterior), S_p the six
staples (U_p = U_ℓ S_p†), Σ = Σ_p S_p = r V. With 𝒵(Y) = ∫ exp(β⟨U, Y⟩) dU = 2 I₁(β|Y|)/(β|Y|):

    cm_ℓ F = (2/β) ⟨∇ log 𝒵(Σ), N†⟩ = 2 u(βr) ⟨V, N†⟩ = φ(r) Σ_p Re tr(S_p N),     φ(r) = u(βr)/r.

Re tr(S_p N) is the loop pushed across plaquette p; it is homogeneous linear in each of the three links of S_p.
φ is decreasing in r, and u(6β)/6 ≤ φ(r) ≤ β/4 for 0 ≤ r ≤ 6 (φ(0) = β/4 by continuity), φ(6) → 1/6 as β → ∞.

## P2. Dependence on one collar link

A collar link ℓ' ≠ ℓ lies in at most one staple (L ≥ 3), say S₀. Put Σ' = Σ − S₀ = ρ'V' (exterior to ℓ'). Then

    cm_ℓ F = φ(r) · ( c₀ + Re tr(S₀ N) ),     c₀ = Σ_{p≠0} Re tr(S_p N),     r² = ρ'² + 1 + 2ρ' ⟨S₀, V'⟩.

- Re tr(S₀ N) is homogeneous linear in U_ℓ' with exterior coefficients, and it survives with the pointwise
  coefficient φ(r) ≥ u(6β)/6.
- φ(r) is not an exterior coefficient: it depends on ℓ' through ⟨S₀, V'⟩, itself homogeneous linear in U_ℓ'. So
  cm_ℓ F is (function of a linear form) × (affine form). It has components of every degree in U_ℓ' and is not in the
  class "homogeneous linear with exterior coefficients". It leaves that class after one projection.
- The term c₀ φ(r) is not exterior-only either. In an aligned environment (all S_p ≈ V) it carries about five
  sixths of the value, the surviving component about one sixth.
- Iterating along k links multiplies k factors φ ≈ 1/6: the coefficient of any single pushed loop decays like
  6^{−k} (CONJECTURAL size, aligned regime). The object that persists is the sum over pushed loops, not one of them.

## P3. Exact response to the collar (the quantitative statement)

Since cm_ℓ F = (2/β)⟨∇ log 𝒵(Σ), N†⟩ and Hess log 𝒵 = β² Cov_ℓ, for a variation ξ of the staple S₀:

    d(cm_ℓ F)[ξ] = 2β Cov_ℓ(ξ, N†),      Cov_ℓ = (u/κ)(1 − V Vᵀ) + (1 − 3u/κ − u²) V Vᵀ,   κ = βr,

the conditional covariance of the hidden link. Transverse to V the coefficient is 2u/r (order one); along V it is
2β(1 − 3u/κ − u²) ≈ 3/(β r²). Exactly, for two values S, S̃ of the staple and Y_s = Σ' + S̃ + s(S − S̃):

    cm_ℓ F(S) − cm_ℓ F(S̃) = 2β ∫₀¹ Cov_{Y_s}(S − S̃, N†) ds,
    Var(cm_ℓ F | outside ℓ') = 2β² E⊗E[ ( ∫₀¹ Cov_{Y_s}(S − S̃, N†) ds )² ]      (two conditional copies of ℓ').

So the next increment is a quadratic form in the hidden link's own conditional covariance. The collar sees the
projected loop only through (a) the transverse part of N† relative to the staple frame, with coefficient 2u/r, and
(b) the radial channel with coefficient of order 1/β. In an aligned environment N†'s transverse part is small, so
both channels are small in absolute terms; this identity gives no relative bound.

## P4. Consequence for the homogeneous-link contraction

The one-link relative bound for homogeneous linear G applies to the source loop at its first hidden link. It does
not apply to cm_ℓ F at a collar link: by P2 the multiplier φ(r) and the term c₀φ(r) both depend on that link. A
version that survives projection needs the class {Θ(Σ' + S)} with Θ = 2⟨∇ log 𝒵 / β, N†⟩, i.e. a bound for the
two-copy form in P3, not for homogeneous linear functions. I have no such bound.

## Not done

General blocks: the same identity holds with Cov_ℓ replaced by the block conditional covariance of the probe with
the boundary force (stated, not derived here). No estimate of the form in P3. The 6^{−k} size is heuristic.
