# A single (SC) term: is there a 4D SU(2)-specific bound?

Status: PAPER (not Lean-checked, no numerics). Result of the test: for one-link and noncofacial blocks, NO. The
term is exact and group-blind. Notation as in RADIAL.md. I_ν = modified Bessel function.

## S1. The one-link term, exactly

Given the other links, U_ℓ has density ∝ exp(κ t) on SU(2) ≅ S³, κ = β r_ℓ, t = ½ Re tr(U_ℓ V_ℓ†). Then

    E[t] = u(κ) := I₂(κ)/I₁(κ),     E[t²] = 1 − 3u/κ,     E[w_i w_j] = δ_ij · u/κ,     E[t w_i] = 0,

where U_ℓ V_ℓ† = t + i w·σ. (From ∫₀^π e^{κ cos θ} sin²θ dθ = π I₁(κ)/κ, two κ-derivatives, I₀ − I₂ = 2I₁/κ.)
For a probe of degree one in the link, F = f₀ + Re tr(U_ℓ V_ℓ† M) with M = m₀ + i m·σ depending on the other links,

    Var(F | U_{≠ℓ}) = 4 m₀² · (1 − 3u/κ − u²)   +   4 |m|² · u/κ          (radial + angular).

Large κ: u = 1 − 3/(2κ) + 3/(8κ²) + …, so angular ≈ 4|m|²/κ and radial ≈ 6 m₀²/κ². Higher degree: Peter–Weyl in
the staple frame, with E[D^j_{mn}] = δ_{mn} I_{2j+1}(κ)/I₁(κ) and Clebsch–Gordan for products.

The first (SC) term with D_0 = {ℓ} is the expectation of this. For a noncofacial block (no two links of D_0 on a
common plaquette) the links are conditionally independent with these laws, so the term is the same formula per link
plus exact product moments.

## S2. The same formula holds for U(1)

For U(1) the conditional law is ∝ exp(κ cos θ) on S¹ with κ = β r_ℓ (r_ℓ = modulus of the sum of six unit
complex staples), and with v = I₁(κ)/I₀(κ), F = f₀ + Re(e^{iθ} M), M = m₀ + i m₁:

    Var(F | θ_{≠ℓ}) = m₀² · (1 − v/κ − v²)   +   m₁² · v/κ.

Both are the von Mises–Fisher law on S^n: E[t] = I_{(n+1)/2}/I_{(n−1)/2}, transverse variance E[t]/κ per direction,
E[t²] = 1 − n E[t]/κ, with n = 3 for SU(2) and n = 1 for U(1). The group enters a one-link term only through n;
the dimension only through the number of staples in r_ℓ (six in 4D, eight in 5D) and the law of r_ℓ. At leading
order in 1/κ the SU(2) term equals the U(1)³ term. So:

- No bound on a one-link or noncofacial (SC) term distinguishes SU(2) from U(1) or 4D from 5D in form. By K1 any
  uniform relative lower bound derived from such terms alone is false for U(1), hence its proof cannot be valid.
- Non-commutativity can first enter a term whose block contains two links on a common plaquette. At Gaussian order
  that term is again the U(1)³ term; the difference is a relative O(1/β) correction (not computed here).

## S3. Consequence for the conjugation route

For probes with m ≈ 0 at the link (energy-type: the remaining path is aligned with the staple frame, e.g. the
plaquette itself in a cold environment, where F = 2 t_ℓ) the term is purely radial and conjugation at ℓ gains
nothing; the full one-link gain is 4 m₀²(1 − 3u/κ − u²) ≈ 6 m₀²/κ². For probes with m₀ ≈ 0 conjugation captures the
whole one-link gain. The split is decided by the probe's alignment with the staple frame, not by the group.

## S4. What a term would have to deliver (CONJECTURAL scaling, not proved)

If the centred open-time row operator has top eigenvalue e^{−ma} per lattice step, a one-sided slab of lattice
thickness b pays the relative amount 1 − e^{−2mab} ≈ 2mab on that eigenvector, and ma is expected to be
exponentially small in β. A
bound on a single term of bounded lattice size therefore has to resolve a relative conditional variance smaller than
every power of 1/β, while SU(2) differs from U(1)³ in such a term only at relative order 1/β. I conclude that the
SU(2) and 4D input cannot be a bound on one (SC) term of bounded size. It has to be a relation between terms at
different block scales, or a bound on a term of physical size. I have no candidate for either.

## Not done

The two-cofacial-link term (first place where SU(2) ≠ U(1)³ exactly) is not computed. No estimate of the law of
r_ℓ. S4 is an expectation, conditional on the stated spectral picture.
