# 1. The step

## Where it sits

At the centre. Every other note is about what this step acts on, what its gap is, or what its two roots do.

## What it does for the picture

Before this theorem the tree had one treatment of a neighbour step for each lattice: `E8` by hand, `E8 ⊕ E8` and
`D16⁺` by certificates, Leech by Golay's construction. This is one statement for all of them, with no property of the
prime and no unimodularity used. It is what lets the picture say "the same step at every rung": at rank 10 it joins
`E8` to its neighbour, at 18 it joins `E8 ⊕ E8` to `D16⁺`, at 26 Leech to the Golay lattice, at 34 each rootless
lattice of rank 32 to its code lattice, and over every quaternion order it gives the Brandt step.

## The statement

Take a lattice `L`, integral and even for a symmetric form `B`, and a prime `p` (any `p ≠ 0`). Kneser's neighbour of
`L` along a vector `v` is `L'`. Add one hyperbolic plane `U` to both. Then one explicit map carries `L' ⊕ U` onto
`L ⊕ U`, and that map is a shear, then a boost, then a shear:

`nbrIso = shearE (v/p) ∘ boostU p ∘ shearF y`.

```lean
theorem RH.D16Rung.map_nbrIso (hB : ∀ x y, B x y = B y x) {L : AddSubgroup V}
    (hint : IsIntegral B L) (hev : IsEven B L) {p : ℕ} (hp : p ≠ 0) {v y : V}
    (hv : v ∈ L) (hy : y ∈ L) {t z : ℤ} (hyv : B y v = 1 + p * t) (hvv : B v v = 2 * p ^ 2 * z) :
    (plusU (kneserL' B L p v)).map (nbrIso B p v y).toAddMonoidHom = plusU L
```

The middle factor is a Lorentz boost: on the coordinates `s = a + b`, `τ = a − b` of the plane it is the matrix with
`cosh = (p + 1/p)/2` and `sinh = (p − 1/p)/2`, so its rapidity is `log p` (`boostU_lorentz`).

File: `Vendor/Whole/Dec24/D16Rung/Rank18.lean`.

## How the four hubs appear in it

- The boost has trace `p + 1/p`; times `p` that is `p² + 1`, the trivial root pair of the quadratic at `q = p²`.
- Its rapidity is `log p = ½ log p²`: hub 2 at the photon's rung `q = p²`.
- On the half space over `L` the shear is a translation and the boost a dilation; at rank 1 these are the cosets of
  Hecke's operator on the table (`boost_ptU`, `shear_ptU`).
- The reverse step is the inverse boost, rapidity `−log p`: the inversion.

## What is ours and what is known

That two lattices of one genus become isometric after a hyperbolic plane is added is classical (Kneser, Eichler). What
is ours is the explicit factorisation as shear, boost, shear for every even lattice at once, the Lean proof, and the
use of that one map across the tree: `e8_plane`, `e8e8_d16_one_lattice`, `leech_one_lattice`, `glue_plane`,
`order_plane`, `eichler_plane`, `spKneserPair`.

## Where it is not closed

"The boost of rapidity `log p`" is an identity about the middle factor. That this boost is a physical Lorentz boost,
of a space-time, is a reading. The two places the reading is used as mathematics are the gauge side (note 3) and the
height of a rational point (`canon_velu_odd`: an isogeny of degree `p` scales the height pairing by `p`, half a step).

## Axioms

`RH.D16Rung.map_nbrIso`: `[propext, Classical.choice, Quot.sound]`, printed 2026-12-25 at commit `ac703b521` by
`docs/notes/check/StepAndStates.lean` against the existing build (see the [index](README.md) for what that does and
does not show).
