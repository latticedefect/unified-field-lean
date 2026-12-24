# Radial remainder of staple-frame conjugations vs block conditional means

Status: PAPER (not Lean-checked). Finite periodic 4D SU(2) Wilson law μ at real β. No uniform bound is proved.
Notation: `cm_D` = `R35.P1.condMean β D`, `P_g` = `R35.Cube.P β g` (g³ = 1), D_t = all links except the spatial
links of time-slice t (so `Silent t g` iff g is supported in D_t). Norms and inner products are in L²(μ).
Search: no stored match for R1–R5 in scratch (`microcanonical`, `Halperin`, `alternating projection` checked).

## R1. What a staple-frame conjugation is

For a link ℓ write the six-staple sum as Σ_ℓ = r_ℓ V_ℓ with r_ℓ ≥ 0, V_ℓ ∈ SU(2) (both depend only on the other
links), and W = U_ℓ V_ℓ†, t_ℓ = ½ Re tr W. The Wilson weight depends on U_ℓ only through exp(β r_ℓ t_ℓ).
For h ∈ SU(2) let φ_h replace W by h W h⁻¹ (defined where r_ℓ > 0, a set of full measure). Then φ is an action of
SU(2) on Ω that preserves Haar and the action, so

    C_ℓ F := ∫ F∘φ_h dh = E_μ[ F | U_{≠ℓ}, t_ℓ ]        (unweighted, an orthogonal projection).

The invariant functions are those of (U_{≠ℓ}, t_ℓ), because conjugacy classes of SU(2) are the level sets of the
half trace. Since range(cm_{ℓ}) ⊆ range(C_ℓ), the one-link conditional variance splits with no cross term:

    E(F − cm_ℓ F)² = E(F − C_ℓ F)²  +  E(C_ℓ F − cm_ℓ F)²          (angular + radial).

The radial coordinate is the local energy: r_ℓ t_ℓ = Σ_{p∋ℓ} ½ Re tr U_p. φ_h is not a fixed left translation, and
C_ℓ F need not be continuous on {r_ℓ = 0}.

## R2. Block conditional means remove the radial remainder exactly

For ℓ ∈ D: cm_D C_ℓ = C_ℓ cm_D = cm_D (functions of the links outside D are conjugation invariant). Hence for any
product Π of conjugations C_ℓ, weighted orbit means P_g and block means cm_{D'}, all supported in D:

    cm_D Π F = cm_D F,     E(ΠF)² = E(cm_D F)² + E(ΠF − cm_D F)².

So one block mean over D removes everything a conjugation sweep on D leaves, and the result does not depend on the
conjugations. In the presence of cm_D they change nothing. This is `pass_floor` for arbitrary sweeps.

## R3. The sweep test has exactly the content of the centred row norm

Floor. For a `Silent t` sweep F_n = P_{g_n}⋯P_{g_1} F and every continuous J on the target row, E[F_n J] = E[F J]
(each P_g is self-adjoint and fixes J). With J = cm_{D_t}F (continuous, supported on the target row, T1) and T2:

    E F_n² = E(cm_{D_t}F)² + E(F_n − cm_{D_t}F)²  ≥  E(cm_{D_t}F)².

Attainment. Take two order-three elements a, b of SU(2) generating a dense subgroup, placed on each single link of
D_t: 2|D_t| rotations g_1..g_m, all `Silent t`. Functions invariant under all of them are invariant under the closure
of the group they generate, which is SU(2)^{D_t}; these are the functions of the target row, the range of cm_{D_t}.
With A = P_{g_m}⋯P_{g_1}, the palindromic sweep B = A*A is a positive contraction whose fixed space is that range, so
‖B^k F‖² decreases to E(cm_{D_t}F)² (spectral theorem). B^k is a finite order-three sweep. Therefore, for each
centred source probe F,

    inf over finite Silent-t order-three sweeps of E F_n²  =  E(cm_{D_t}F)²,

and at every finite (β, L, s, t):

    ‖rowTransfer 0 β s t‖ < c   ⟹   SweepTest β s t c   ⟹   ‖rowTransfer 0 β s t‖ ≤ c.

The second arrow is the existing `sweep_current` + `current_row`; the first is new. Consequences: (i) the constant
in SweepTest does not depend on the sweep family (weights, order, conjugations, exchanges, block means); these
change only how fast a given F approaches its floor. (ii) SweepTest at physical stride with a uniform c < 1 is
equivalent to the `physical_stride` row hypothesis. No sufficient comparison weaker than that exists inside
target-silent sweeps. In block increments, with nested D_0 ⊂ … ⊂ D_m = D_t and X_j = cm_{D_j}F (T5):

    E F² − E(cm_{D_t}F)² = E(F − X_0)² + Σ_j E(X_{j−1} − X_j)²,   needed ≥ (1 − c²) E F².        (SC)

Each term is a conditional variance of a collar-supported function (T7). A sweep supported in D' ⊆ D_t can pay at
most E(F − cm_{D'}F)², so a uniform fraction at physical stride needs D' of physical thickness.

## R4. What conjugation-only sweeps cannot remove

Let E_D = Σ_{p meets D} ½ Re tr U_p. Every C_ℓ with ℓ ∈ D fixes every function of (links outside D, E_D), since
E_D = r_ℓ t_ℓ + (terms without U_ℓ). So for any conjugation-only sweep on D:

    E F_n² − E(cm_D F)²  ≥  E Var( E[F | outside D, E_D] | outside D )
                         ≥  E[ (∂_β cm_D^β F)² / Var_β(E_D | outside D) ],

using ∂_β cm_D^β F = Cov_β(F, E_D | outside D). Conjugations conserve the bulk energy, so they keep at least the
energy regression of F; the weighted translations are what moves it. Whether the conjugation-only limit equals
E[F | outside D, E_D] (ergodicity on the energy shell) is open and not assumed.

## R5. Controls

R2–R4 and the Ward/Cube/P1 identities hold verbatim for U(1) (reflection W ↦ W⁻¹ in place of conjugation; order
three rotations exist) and for SU(2) in five dimensions (eight staples). For 4D U(1) at large β the control K1 says
the centred row norm has no uniform bound below one. So no identity of this type can pay (SC). The SU(2) facts
used here (Σ_ℓ = r_ℓ V_ℓ, classes = half-trace level sets) are single-link facts and hold in five dimensions too.

## Not done

No estimate of any term in (SC). No Lean. R1 needs the quaternion form of the staple sum and the disintegration of
Haar over the half trace; R3 uses the spectral theorem for B. The lower bound in R4 is not claimed to be sharp.
