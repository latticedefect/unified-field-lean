# Next increment after one projection: vector test, transverse part, radial part

Status: PAPER (not Lean-checked, no numerics). β > 0, L ≥ 3, N exterior to the collar. Notation of PROJ.md:
H(Y) = u(β|Y|) Y/|Y| = β⁻¹ ∇ log 𝒵(Y), so cm_ℓ U_ℓ = H(Σ) and cm_ℓ Re tr(U_ℓ N) = 2⟨H(Σ), N†⟩.
v(κ) := 1 − 3u/κ − u² (radial variance), u = I₂/I₁.

## V1. Vector test (all four quaternion components): quantitative, two-sided

DH(Y) = β Cov_Y has eigenvalue u/|Y| three times (transverse) and β v(β|Y|) once (radial). The radial one is the
smaller: u/κ − v = (I₂² − I₁I₃)/I₁² ≥ 0 (Turán). Hence u/κ is decreasing, u/|Y| ≤ β/4, and on a ball |Y| ≤ R

    c |Y − Ỹ| ≤ |H(Y) − H(Ỹ)| ≤ C |Y − Ỹ|,     c = β · min_{κ ≤ βR} v(κ),     C = β/4,

because H(Y) − H(Ỹ) = [∫₀¹ DH(Y_s) ds](Y − Ỹ) and the segment stays in the ball. With the one-link bound
v(κ) ≥ 3/((4+κ)(3+2κ)) of c566c8a3: c ≥ 3β/((4+βR)(3+2βR)); R = 6 always works (c ≈ 1/(24β) for large β).
If also |Y_s| ≥ r₀ > 0 on the segments used, C may be replaced by 1/r₀.
Two independent copies under any conditional law then give, for every σ-algebra 𝒜,

    c² · tr Cov(Σ | 𝒜)  ≤  tr Cov( cm_ℓ U_ℓ | 𝒜 )  ≤  C² · tr Cov(Σ | 𝒜).

For 𝒜 = outside one collar link ℓ' (staple S₀ ∋ ℓ', R = ρ' + 1): tr Cov(Σ | 𝒜) = tr Cov(U_ℓ' | 𝒜) = 1 − u(βr')², so

    next increment of the projected vector  ≥  c² (1 − u(βr')²)  =  c² × (first increment of the collar link).

Here "outside ℓ'" fixes every other link, ℓ included (r' is the full six-staple modulus of ℓ'). Since this
conditioning is finer, the bound also holds for the nested increment E tr Cov(cm_ℓ U_ℓ | outside {ℓ, ℓ'}).

Σ is a sum of six staples, each homogeneous linear in each of its three links. So in the vector test the
projected probe is bi-Lipschitz equivalent to a homogeneous object, with polynomial constants. Relative losses of
cm_ℓ U_ℓ between two conditionings are those of Σ up to the factor (c/C)².

## V2. One direction N: transverse part with z frozen

Write S₀ = z V' + (1 − z²)^{1/2} e, z = ⟨S₀, V'⟩, e a unit vector in V'^⊥. Given z and the exterior, φ(r) is fixed and

    cm_ℓ F = 2φ(r) [ ν₀(ρ' + z) + (1 − z²)^{1/2} ⟨e, N_⊥⟩ ],    ν₀ = ⟨V', N†⟩,  N_⊥ = part of N† orthogonal to V'.

Under the actual tilted law of the collar link (mean direction M', concentration κ' = βr', α = angle(M', V')),
e is von Mises–Fisher on S² with strength η = κ'(1 − z²)^{1/2} sin α, so Cov(e) ≥ L'(η) ≥ 1/(3 + η²) and

    E Var(cm_ℓ F | outside ℓ')  ≥  E Var(cm_ℓ F | z, exterior)  ≥  4 E[ φ(r)² (1 − z²) |N_⊥|² / (3 + η²) ],

with φ(r) ≥ u(6β)/6. This is quantitative but carries the two misalignments (1 − z²) and |N_⊥|², which are small
in an aligned environment. It is an absolute bound for one probe, not a relative one.

## V3. Radial part: strict concavity (verified) and the signed interference

Radial part: 2ν₀⟨H(Σ), V'⟩ = 2ν₀ φ(r)(ρ' + z), r² = ρ'² + 1 + 2ρ'z. Exactly,

    D(z) := d/dz [ φ(r)(ρ' + z) ] = [ φ(r)(1 + ρ'z) + β v(βr) ρ'(ρ' + z) ] / r².                    (R)

With s = r², ψ(s) = 1/φ = √s / u(β√s) = (4 + W(β²s))/β, W(x) = κ I₃(κ)/I₂(κ), x = κ², the radial part is
(ν₀/ρ')(s − s₀)/ψ(s), s₀ = 1 − ρ'².

Concavity (Codex's Riccati argument, checked independently). 2xW' = x − W(W+4). One derivative gives
2xW'' = 1 − (2W+6)W', a second gives xG' + (W+4)G = −(W')² for G = W''. With μ = x⁴ exp(∫₀ˣ W(t)/t dt),
(μG)' = −x³ exp(∫₀ˣ W/t) (W')². W is analytic at 0 with W(0) = 0, W'(0) = 1/6, so μG vanishes at 0 and is
strictly decreasing: G < 0 on (0, ∞). I agree with the proof; W = x/6 − x²/288 + … is consistent with it.

Consequences. Put T(s) = ψ(s) − (s − s₀)ψ'(s), so that d/ds[(s − s₀)/ψ] = T/ψ² and T' = −(s − s₀)ψ''.
- ρ' ≤ 1: s₀ lies in the range of s and T ≥ T(s₀) = ψ(s₀) ≥ 4/β. The radial part is strictly monotone in z on
  the whole interval [−1, 1].
- ρ' > 1: s₀ < 0, T is strictly increasing on the range, so D has at most one zero z*. By (R), z* < −1/ρ'. The
  radial part is strictly monotone on z ≥ −1/ρ' and has at most one turning point below. (At z = −1 and large β
  the slope is negative, so the turning point exists there.)

Signed interference, one direction N. With t = (1 − z²)^{1/2}, γ = κ' sin α, B(z) = t L(γt), and M'_⊥ the part of
M' orthogonal to V':

    ½ E[cm_ℓ F | z, exterior] = ν₀ φ(r)(ρ' + z) + a φ(r) B(z),      a γ = κ' ⟨M'_⊥, N_⊥⟩.

For z > 0 the second term has slope of sign −a (φ and B both decrease). So the interference is destructive exactly
when ν₀⟨M'_⊥, N_⊥⟩ > 0: frame M' and closure N† lean to the same side of V'. No structural sign. Size: from
B ≤ γt²/3, |B'| ≤ 2γ|z|/3, |φ'| ≤ φ/r,

    | d/dz (a φ B) | ≤ κ' |⟨M'_⊥, N_⊥⟩| φ(r) [ ρ'(1 − z²) + 2|z| r² ] / (3r²),     ν₀-slope ≥ |ν₀| φ(r)(1 + ρ'z)/r².

Dichotomy on 0 ≤ z ≤ 1:
(I)  if κ' |⟨M'_⊥, N_⊥⟩| ≤ 3|ν₀| / (2ρ' + 4(ρ'+1)²), the interference is at most half the radial slope and
     | d/dz E[cm_ℓ F | z, exterior] | ≥ |ν₀| φ(r)(1 + ρ'z)/r² ≥ |ν₀| u(6β) / (6(ρ'+1)²);
(II) otherwise |N_⊥| ≥ 3|ν₀| / (κ' sin α (2ρ' + 4(ρ'+1)²)), and V2 applies. V2 is E Var(· | z), which no
     interference can reduce.
An exact cancellation on an interval is impossible when a γ ≠ 0: B has poles at z = ±(1 + π²k²/γ²)^{1/2}, while
(s − s₀)/ψ and ψ are analytic for z > 1.

## Not done

No relative bound for a single direction. V1 is relative only through tr Cov(Σ | ·), which is not estimated.
(I) is a slope bound on z ≥ 0 only; turning it into a variance bound uniform in the exterior needs the law of z
near z ≤ 0 and near the turning point (frames M' anti-aligned with V'), which I have not done.
