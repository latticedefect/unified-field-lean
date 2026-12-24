# Third link in a chain of parallel bonds: what differential structure survives

Status: PAPER (not Lean-checked, no numerics). β > 0, L ≥ 3. One mechanism, one failure. Private graph search
(three queries on these statements): no stored item.

## Setting

Parallel links ℓ₁, ℓ₂, ℓ₃, … stacked along one transverse direction; ℓ_k and ℓ_{k+1} share one plaquette, no other
pair does. After absorbing exterior frames, U₁, S₂, S₃, … are unit quaternions with weight

    exp β[ ⟨U₁, Y₁ + S₂⟩ + ⟨S₂, Y₂ + R₂S₃⟩ + ⟨S₃, Y₃ + R₃S₄⟩ + … ],

Y_k = the other staples (exterior), R_k ∈ SO(4) exterior. Probe F = 2⟨U₁, N†⟩. With ℓ₁..ℓ_k hidden the collar link
S_{k+1} enters only through the field Y = Y_k + R_kS_{k+1} on S_k:  X_k(Y) = 𝒩_k(Y)/𝒵_k(Y), and
(conditional density of the collar link) × X_k = (plain tilt) × 𝒩_k / normalisation: 𝒵_k cancels.

## M. What survives every link (exact, signed, normalised)

(M0) Increment_{k+1} = E Var(X_k | all but ℓ₁..ℓ_{k+1}) ≥ E Var(X_k | all but ℓ_{k+1}); the right side is under
     the plain tilt exp(κ·S) of the collar link, |κ| ≤ 6β. No density ratio enters.
(M1) 𝒩_k, 𝒵_k have the form ∫_{S³} e^{β⟨S,Y⟩} h(S) dS, so (Δ_Y − β²)𝒩_k = (Δ_Y − β²)𝒵_k = 0, div(𝒵_k² ∇X_k) = 0,
     and on the collar sphere T_S 𝒩_k = β² · 𝒩_k[ trace-free part of P_S S_k ⊗ P_S S_k ]  (insertion of the
     quadrupole of the adjacent hidden link; T = trace-free Hessian, P_S = tangent projection).
(M2) Response: ∇_Y X_k = 2β Cov_chain(⟨U₁, N†⟩, S_k), the covariance inside the hidden chain.
(M3) Linear test, in the true conditional law:  Increment_{k+1} ≥ E|∇X_{k+1}|² / β² = 4 E|Cov(⟨U₁,N†⟩, S_{k+1})|².
(M4) Rigidity. If X_k has zero conditional variance in S_{k+1}, G = 𝒩_k − P𝒵_k vanishes on a sphere, hence in
     the ball (G² is subharmonic), hence everywhere; injectivity of h ↦ ∫ e^{β⟨S,Y⟩} h dS then gives zero
     conditional variance of X_{k−1} in S_k. Strict positivity propagates along the chain; no rate.

The second-order test of HESS_CHECK.md used one scalar multiplier ψ with ψX₁ affine. For k = 2, 𝒩₂ and 𝒵₂ depend
on |Y|, ⟨Y, Y₁⟩ and ⟨Y, N†⟩; I found no multiplier, and (M1) has no fixed sign (the inserted density changes
sign). So what is left at every link is the first-order structure (M2)-(M3): the object to bound is the response
vector K_{k+1}N†, K_{k+1} = Cov(S_{k+1}, U₁ | exterior).

## F. Single next failure: positivity of the response at the third link

Link 2 (vector probe): tr K₂ = tr Cov(H(Y₁+S₂), S₂) = ½ E⊗E[ΔᵀM₁Δ] ≥ c · tr Cov(S₂) > 0, Δ = S₂ − S̃₂, because H
is the gradient of a convex potential (c of INCR.md V1). Link 3: given S₂, U₁ and S₃ are independent, and
E[S₃ | S₂] = H(Y + R₂ᵀS₂), so in the frame R₂S₃ ↔ S₂

    tr K₃ = ½ E⊗E[ Δᵀ M₁ M̃₃ Δ ],     M₁, M̃₃ = R₂M₃R₂ᵀ chord-averaged Hessians of the two convex potentials.

Two monotone maps do not compose to a positive form. Pointwise Hessians are a(I − (1−ε) n nᵀ), a = u(βr)/r,
ε = κu'(κ)/u(κ) at κ = βr (ε → 1 as κ → 0, ε ≈ 3/(2κ) for large κ), n the radial axis. With θ the angle between
the two radial axes n₁ ∝ Y₁ + S₂ and n₃ ∝ R₂Y + S₂, exactly

    det( M₁M̃₃ + M̃₃M₁ ) on span(n₁,n₃) = a₁²a₃² [ 4ε₁ε₃ − (1−ε₁)²(1−ε₃)² sin²θ cos²θ ],

so the form is indefinite iff sin² 2θ > 16 ε₁ε₃ / ((1−ε₁)(1−ε₃))². For ε → 0 its eigenvalues are a₁a₃ (twice) and
a₁a₃(cos²θ ± |cos θ|)/2; the negative one is ≥ −a₁a₃/8 (θ = 60°).

What the failure is NOT: a negative response. Local computation (leading order in ε, S₂ Gaussian on its tangent
space with covariance eigenvalues σ_min² ≤ σ_max²; NOT a bound):

    tr K₃ ≈ tr( Cov(S₂) · sym(M̃₃M₁) ) ≥ (a₁a₃/8)(9σ_min² − σ_max²),

positive whenever the anisotropy of Cov(S₂ | exterior) is below 9. In the same approximation
K₃ = M̃₃ Cov(S₂) M₁ is a product of injective factors: |K₃N†| ≥ ε₃a₃ σ_min² |P_T M₁N†|, no cancellation for one
direction. The precision of S₂ is β(|Ȳ| P_T − P_T(DH₁ + DH̃₃)P_T), Ȳ the mean field on S₂, so the anisotropy is at
most |Ȳ|/(|Ȳ| − a₁ − a₃): about 1.06 in an aligned environment, unbounded when |Ȳ| ≤ a₁ + a₃ (frustrated
exterior, r₁ or r₃ of order 1/β), where the Gaussian picture itself fails.

So the next missing estimate is one statement: a bound, uniform in the exterior, on the anisotropy of the law of
the middle link (or a replacement for it when that law is not unimodal).

## Size (CONJECTURAL, aligned regime)

Each bond multiplies the response by about a = u/r ≈ 1/6 (one staple of six): tr K₃ ≈ tr K₂ / 6, so the
third-link increment is about 1/36 of the second. A single chain does not accumulate.

## Not done

No bound at the third link, for the trace or for one direction. The Gaussian statements are local computations.
Whether some exterior makes tr K₃ negative is not decided.
