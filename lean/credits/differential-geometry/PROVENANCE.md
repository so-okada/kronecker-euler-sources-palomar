# DifferentialGeometry sources

The [DifferentialGeometry directory](../../DifferentialGeometry) contains a selection from [deancureton/differential-geometry](https://github.com/deancureton/differential-geometry/tree/67e3631e3b8f532a31ac2375b2d50a4369044eec)
at commit `67e3631e3b8f532a31ac2375b2d50a4369044eec`. See the [license](LICENSE) and [notice](NOTICE).

The 32 Lean modules supply the homology results used in the open-cover
argument. The Palomar export adds a module introduction and a modification
notice to each of the 31 files that lacked an introduction. The existing
introduction in `ModuleHomologyClasses.lean` is unchanged. These additions
leave every declaration and proof intact.

The following comparison concerns the published input files recorded in
[the source inventory](../../origins.json), before these documentation
additions. Of the 32 inputs, 17 match the upstream Git blobs at the same paths.
Five modules under `DifferentialGeometry/Topology/Homology` use explicit
`End.asHom` conversions and, where needed, `End.mul_asHom` and
`End.one_asHom` for the local mathlib version.

- `Algebra/EventualImage.lean`
- `Algebra/LocallyNilpotent.lean`
- `Subdivision/EventualSmallness.lean`
- `Subdivision/MeshChains.lean`
- `Subdivision/SimplexSmallness.lean`

Ten further modules use the Mathlib 4.37 API. In
`Homology/Algebra/CokernelHomotopy` and `SimplicialSet/UnionChains`, the
commuting square supplied to `cokernel.map` has the reversed equality.
In `Simplex/Coordinates` the proof of `coordinateEquiv_map` uses symmetry of
equality in the two sums. This module and the following seven modules
under `DifferentialGeometry/Topology/Homology` use `continuous_subtypeVal`.
In `SmallChains/Union`, extensionality projects to the ambient simplicial
set directly. The four compatibility equations then hold by reflexivity.

- `MayerVietorisExactness`
- `SmallChains`
- `SmallChains/Subspace`
- `SmallChains/Union`
- `Subdivision/AffineSimplex`
- `Subdivision/Universal`
- `Subdivision/UniversalGeometry`

The local `lakefile.lean` configures this selection. The local toolchain
is Lean 4.37.0. The upstream revision specifies 4.35.0-rc3.
The upstream notice and
[modification history](DifferentialGeometry/External/CanonicalTopology/MODIFICATIONS.md)
also describe other subtrees and migration tools outside this selection.

See the [source inventory](../../origins.json) for input paths and hashes.
