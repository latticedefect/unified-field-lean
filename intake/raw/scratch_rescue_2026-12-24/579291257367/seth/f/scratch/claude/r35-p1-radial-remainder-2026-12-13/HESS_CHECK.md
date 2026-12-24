# Independent check: trace-free Hessian bound for one direction, and the curvature constant

Status: PAPER review of Codex's argument (not Lean-checked, no numerics). Verdict: every step below checks.
It supersedes the slope dichotomy (I)/(II) in INCR.md V3, which covered z ≥ 0 only.

Setting (INCR.md): collar link law ∝ exp(k·S) on S³, |k| = κ' ≤ 6β, z = V·S, s = ρ² + 1 + 2ρz, |B| = 1,
F = φ(s) B·(ρV + S) − P with P the conditional mean (|P| ≤ 1), f = ψF = B·(ρV + S) − Pψ(s), ψ = 1/φ.
E, ‖·‖₂ refer to the tilted law. Var(cm_ℓ F_loop / 2 | all but ℓ') = ‖F‖₂².

## C1. Curvature constant

2(W+3)W' = 1 − 2xW'' ≥ 1 (from 2xW'' = 1 − (2W+6)W' and W'' < 0), so W' ≥ 1/(2(W+3)). From the integrating
factor, −W''(x) = x⁻⁴ ∫₀ˣ t³ exp(−∫ₜˣ W/v dv) W'(t)² dt. W increasing gives exp(−∫ₜˣ W/v) ≥ (t/x)^{W(x)} and
W'(t) ≥ 1/(2(W(x)+3)), hence −W''(x) ≥ 1/(4(W+3)²(W+4)), with equality 1/144 at x = 0. With W ≤ κ ≤ 6β:
inf(−ψ'') ≥ c₂ := β³/(4(3+6β)²(4+6β)) and sup ψ' = βW'(0) = β/6. CONFIRMED.

## C2. Trace-free Hessian test

T h := Hess h − (Δh/3) g on the unit S³. Linear functions have Hess = −h g, so T kills constants and linear
functions. Hess(z²/2) = dz⊗dz − z² g, so Q := T(z²/2) = dz⊗dz − (|∇z|²/3) g, |∇z|² = 1 − z², |Q|² = (2/3)(1 − z²)².
T(ψ(s)) = 4ρ² ψ''(s) Q, hence T f = −4Pρ² ψ''(s) Q and ⟨T f, Q⟩ = −(8/3) P ρ² ψ''(s)(1 − z²)², of the sign of P.
Two integrations by parts against w = exp(k·S), using ⟨Hess f, Q⟩ = ⟨T f, Q⟩ and ⟨Q, Hess log w⟩ = 0:

    E⟨T f, Q⟩ = E[ f · ( div div Q + 2⟨div Q, k_tan⟩ + Q(k_tan, k_tan) ) ],
    div Q = −(10/3) z dz,   div div Q = −(10/3)(1 − 4z²),   |Q(k_tan,k_tan)| ≤ (2/3)(1 − z²)κ'².

So the weight factor is bounded by K₂ := 10 + 10κ'/3 + 2κ'²/3. CONFIRMED (all three terms). Result:

    (A)   K₂ ψ_max ‖F‖₂ ≥ (8/3) |P| ρ² c₂ E[(1 − z²)²],        ψ_max = 6/u(6β) (ψ increasing, r ≤ 6).

## C3. Gradient test

⟨∇f, ∇(B·S)⟩ ≥ 1 − (B·S)² − 2ρ|P| sup ψ', and one integration by parts gives a weight factor ≤ K₁ := 3 + κ'.
E[1 − (B·S)²] ≥ 3Λ with Λ = u(κ')/κ' (perpendicular variance; the minimum over B is at B parallel to the mean
direction because Λ ≤ 1/4). Result:

    (B)   K₁ ψ_max ‖F‖₂ ≥ 3Λ − ρ|P| β/3.     CONFIRMED.

## C4. Combined explicit bound (my assembly)

E[(1 − z²)²] ≥ (E[1 − z²])² ≥ 9Λ². If ρ|P| ≤ 9Λ/(2β), (B) gives ‖F‖₂ ≥ 3Λ/(2K₁ψ_max). Otherwise ρ > 9Λ/(2β)
(as |P| ≤ 1), so |P|ρ² > (9Λ/(2β))² and (A) gives ‖F‖₂ ≥ 486 Λ⁴ c₂ / (β² K₂ ψ_max). Therefore, uniformly in the
exterior and for every unit direction,

    Var(cm_ℓ F_loop / 2 | all but ℓ')  ≥  min{ 3Λ/(2K₁ψ_max),  486 Λ⁴ c₂/(β² K₂ ψ_max) }²,

polynomial in 1/β (Λ ≥ u(6β)/(6β)). Since |cm_ℓ F_loop / 2| ≤ 1, this is also a relative bound for this probe:
one collar link removes at least that fraction of its centred variance. No exponential loss; z ≤ 0 is covered.

## Scope

One projection, one hidden link, one collar link, unit closure N exterior to the collar, L ≥ 3. After the next
projection the function is no longer of the form φ(s)·affine, so nothing here iterates. The constants are far from
sharp (orders β⁻⁴ and β⁻¹⁶ for the two branches at large β).
