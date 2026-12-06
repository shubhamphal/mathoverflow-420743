# mathoverflow-420743

Lean 4 formalization resolving MathOverflow question 420743, *Can every non-hemi uniform polytope
tile hyperbolic space?*, asked by Daniel Sebald (<https://mathoverflow.net/questions/420743>), in
the negative and establishing a sharp dimension dichotomy across all dimensions `n >= 2`.

## Main Results

Working in the Beltrami-Klein projective model of real hyperbolic `n`-space with the full
orthochronous Lorentz isometry group `O^+(1, n)` (including reflections) and allowing compact,
paracompact (ideal), and noncompact (hyperideal) radial scales as well as arbitrary non-group
locally finite facet-to-facet congruences (`Mathoverflow420743.lean`, importing only
`Mathlib.Analysis.InnerProductSpace.PiL2`):

- `lorentz_cartan_fixed_point` and `projective_duoprism_hyperbolic_rigidity`: every nonempty finite
  composition-closed subset of `O^+(1, n)` fixes a point of `H^n` and conjugates in `O^+(1, n)`
  into `O(n)`, and every intrinsically uniform projective-hyperbolic `(p, q)`-duoprism
  (`p, q >= 3`) is carried by an element of `O^+(1, 4)` onto `s * duoprism p q` for some `s > 0`.
- `uniform_polygon_tiles_hyperbolic_plane` and `uniform_polyhedron_tiles_hyperbolic_three_space`:
  every non-hemi convex uniform `2`-polytope tiles `H^2`, and every non-hemi convex uniform
  `3`-polytope tiles `H^3` via a locally finite noncompact Schottky-Coxeter reflection tiling
  (proving Ian Agol's conjecture in classification-free generality).
- `duoprism_uniform_nonhemi_and_no_hyperbolic_tiling` and
  `duoprism_hyperprism_no_hyperbolic_tiling`: every uniform `(p, q)`-duoprism with `p >= 7`,
  `q >= 3`, and `cot(pi / p)^2 <= (2 * cos(2 * pi / p) - 1) * cot(pi / q)^2` (infinitely many `q`
  for every `p >= 7`, starting at the `98`-vertex `duoprism 7 14`) is a non-hemi convex uniform
  `4`-polytope admitting no monohedral facet-to-facet tiling of `H^4`, and for every `n >= 4` the
  iterated hyperprism `duoprismHyperprism n 7 14` is a non-hemi convex uniform `n`-polytope
  admitting no monohedral facet-to-facet tiling of `H^n`.
- `equal_duoprism_proper_ridge_classification` and `grand_antiprism_golden_resonance`: among equal
  uniform duoprisms `duoprism p p` (`p >= 3`), proper-ridge dihedral integrality holds if and only
  if `p in {4, 6, 8}` (at `s = phi^(-3/2)`, `s = 1 / sqrt 6`, and Wendy Krieger's compact octagonal
  scale `s = sqrt(5 * sqrt 2 - 7)` with angles `2 * pi / 3` and `pi / 4`); for the dihedral
  parameters of the Conway-Guy grand antiprism, `s_* = sqrt(4 / phi^3)` is the unique
  pentagonal-ridge integrality scale, locking four dihedral angles to `(2 * pi / 3, 3 * pi / 5,
  4 * pi / 5, pi / 2)` with unique tetrahedral-ridge multiplicity solution `(0, 2, 0, 0)`.
- `hyperbolic_tiling_dimension_dichotomy` and
  `not_every_nonhemi_uniform_polytope_tiles_hyperbolic_space`: for every `n >= 2`, every non-hemi
  convex uniform `n`-polytope tiles `H^n` if and only if `n = 2` or `n = 3`, answering MathOverflow
  question 420743 in the negative.

## Repository Layout

- `Mathoverflow420743.lean`: complete self-contained formalization and public theorems.
- `Challenge.lean` and `Solution.lean`: standalone statement specification and solution entry point
  verified by `comparator` via `comparator.json`.
- `paper/mathoverflow_420743.tex` and `paper/mathoverflow_420743.pdf`: mathematical exposition.
- `formalization.yaml`: metadata formatted for the Palomar registry
  (<https://submit.palomar-registry.org/>).

## Building and Verification

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
./scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

All exported theorems depend only on the standard Lean axioms `propext`, `Classical.choice`, and
`Quot.sound`.

## License

Apache License 2.0 (see `LICENSE`).
