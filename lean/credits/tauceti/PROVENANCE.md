# Tau Ceti sources

The [Tau Ceti v4.37.0 tag](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8)
selects commit `8da081f38942c3b2b4930ac863f772106d6ef9d8` and Mathlib
`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. The [TauCeti directory](../../TauCeti) contains exactly
the Tau Ceti modules reached by the project imports. The [license](LICENSE)
and [toolchain](../../lean-toolchain) match the tag. The Lake configuration
and SHA-256 inventories are local.

| Use | Tau Ceti modules |
| --- | ---: |
| King–Dimca, semialgebraic geometry and Rolle's theorem | 204 |
| King–Walter, fundamental groupoid and local homology | 494 |
| Common to both | 77 |
| Union | 621 |

Of the 621 modules, 615 match upstream byte for byte. The six files below
carry modification notices. The two standard simplex instances keep their
types, attributes and proofs. We renamed them to avoid collisions with
DifferentialGeometry. In four files we reworded or rewrapped a comment
to avoid false positives in the source scan.

| Module under `TauCeti` | Local change |
| --- | --- |
| `Geometry.Convex.ConvexSpace.ContractibleSpaceStdSimplex` | `contractibleSpace` → `kwTauCetiContractibleSpace` |
| `Geometry.Convex.ConvexSpace.LocallyPathConnectedSpaceStdSimplex` | `locallyPathConnectedSpace` → `kwTauCetiLocallyPathConnectedSpace` |
| `AlgebraicTopology.Singular.Additivity` | Line break in the description of additivity |
| `CategoryTheory.Limits.Shapes.Products` | Wording about coproducts |
| `SetTheory.Cardinal.Finite` | Wording about equivalences |
| `Topology.MetricSpace.Lebesgue` | Wording about a common radius |

See the [source inventory](../../origins.json) for input paths and hashes.
