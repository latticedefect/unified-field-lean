# Two cofacial links: exact orientation variance and the scale-link test

Status: PAPER (not Lean-checked, no numerics). Result: exact formula; SU(2)-specific but not 4D-specific; NO scale
link found. Stopped here as agreed.

## Setting

A, B ∈ SU(2) carry one private link each (independent Haar), shared plaquette oriented as t(AB), t = ½ tr.
Frozen exterior: the other staples of the two links are ρ₁G₁ and ρ₂G₂ (ρ_i ≥ 0, G_i ∈ SU(2); ρ_i ≤ 5 in 4D). Weight

    w(A,B) ∝ exp( β [ t(AB) + ρ₁ t(AG₁) + ρ₂ t(BG₂) ] ).

Write A = a₀ + i a·σ, B = b₀ + i b·σ, G₁ = g₀ + i g·σ, G₂ = h₀ + i h·σ, n = a/|a|, m = b/|b|. Then

    t(AB) = a₀b₀ − a·b,      Z := [t(AB) − t(AB⁻¹)]/2 = −a·b = −|a||b| n·m,      t(AB) = t(A)t(B) + Z.

Let 𝒢 = σ(exterior, t(A), t(B)). Given 𝒢, n and m are uniform on S² under Haar and the weight is

    exp( −J n·m + λ₁ n·ĝ + λ₂ m·ĥ ),   J = |β||a||b|,  λ₁ = |β|ρ₁|a||g|,  λ₂ = |β|ρ₂|b||h|,

two classical unit spins with one bond and two fields. Conventions: for β ≥ 0, ĝ = −g/|g| and ĥ = −h/|h|. For
β < 0 replace m by −m (and ĝ, ĥ by their negatives): Z changes sign, its variance does not.
The orientation field of a link vanishes iff ρ_i = 0, or G_i = ±1 (a central staple only couples to the trace).
Degenerate cases, all by continuous extension: β = 0 gives Var(Z | 𝒢) = |a|²|b|²/3; at R = 0 use L(R)/R = L'(R) = 1/3
and sinh R / R = 1 (q is then irrelevant); a central link (|a| = 0 or |b| = 0, a Haar-null event) has Z = 0.

## E1. Exact conditional variance

L(R) = coth R − 1/R,  L'(R) = 1/R² − 1/sinh² R (decreasing, L'(0) = 1/3, L' ≤ L/R). Zero fields:

    Var(Z | 𝒢) = |a|²|b|² L'(J) = [ 1 − (J / sinh J)² ] / β².

General fields: with x = n·ĥ, R = (J² + λ₂² − 2Jλ₂x)^{1/2}, q = (λ₂x − J)/R, integrating m first,

    E[n·m | n] = L(R) q,     Var(n·m | n) = (L(R)/R)(1 − q²) + L'(R) q²,
    n has density ∝ exp(λ₁ n·ĝ) · sinh R / R on S²,
    Var(Z | 𝒢) = |a|²|b|² ( E_n[ Var(n·m | n) ] + Var_n( L(R) q ) ).

After the azimuth around ĥ this is a one-dimensional integral in x with weight
exp(λ₁ x cos ψ) I₀(λ₁ (1−x²)^{1/2} sin ψ) sinh R / R, ψ the angle between ĝ and ĥ. Uniformly in the exterior:

    |a|²|b|²  ≥  Var(Z | 𝒢)  ≥  |a|²|b|² L'(J + min(λ₁,λ₂))  ≥  |a|²|b|² / (3 + (J + min(λ₁,λ₂))²),

using sinh² R ≥ R² + R⁴/3. This agrees in form with your tilted-axis bound.

## E2. What is group-specific here

U(1): Z = −sin α sin γ, and given both traces only two signs s₁, s₂ remain, with weight exp(−J s₁s₂ + fields). Zero
fields give Var(Z | 𝒢) = (J / cosh J)² / β², exponentially small in J, against 1/β² for SU(2). The difference is
in the fibre of the real trace: for SU(2) it is a conjugacy class, a connected 2-sphere; for U(1) conjugacy classes
are single points and the fibre of cos θ is the two-point set {θ, −θ}. This is the first exact place where
SU(2) differs from U(1) (compare SC_TERM.md S2). It does not depend on the dimension (5D only changes ρ_i ≤ 7), and
it uses only connected trace fibres, which SO(3)-valued links share, so it does not use the central extension.

## E3. No scale comparison

(a) Plaquette probe, block D = {ℓ₁, ℓ₂}: E Var(t(AB) | outside D) ≥ E Var(Z | 𝒢). A polynomial, exterior-uniform
    lower bound for this one probe at this one block. It is absolute, not relative to an arbitrary probe.
(b) Nested chain {ℓ₁} ⊂ D for the same probe. With Q = B + ρ₁G₁, q = |Q|, q² = 1 + ρ₁² + 2ρ₁ t(BG₁⁻¹):

        cm_{ℓ₁} t(AB) = u(βq) (q² + 1 − ρ₁²) / (2q),     u = I₂/I₁     (value 0 at q = 0, which needs ρ₁ = 1).

    After one link mean the probe depends on B through one trace only. The orientation Z is paid inside the
    one-link term (it is part of the angular variance of A in its own staple frame), not in the increment to D.
    σ(B, exterior) and 𝒢 are not nested, and I found no inequality between that increment and E Var(Z | 𝒢).
(c) Coarser block D' ⊋ D, X collar-supported: E Var(X | outside D') ≥ E[ Cov(X, Z | 𝒢')² / Var(Z | 𝒢') ] needs a
    lower bound on |Cov(X, Z | 𝒢')|. E1 gives only the denominator. I found no identity or bound tying that
    covariance to the previous increment or to E X². For X not reading the two links it is zero.

So the orientation variance bounds increments only for probes that contain Z with a known coefficient. It gives no
relation between increments at neighbouring block scales. A relative polynomial bound for every collar probe would
also contradict the expected exponentially small ma (SC_TERM.md S4, conjectural).

## Not done

The one-dimensional integral in E1 is not reduced further. No estimate of Cov(X, Z | 𝒢') for any collar probe.
