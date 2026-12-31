# AxiomMath/Weil complex points

The published Kronecker development adapts three files from
[AxiomMath/Weil at `27cdb204`](https://github.com/AxiomMath/Weil/tree/27cdb2049be62ee2911429b47f54774078450e32).
The [Apache 2.0 license](LICENSE) matches the [upstream license](https://github.com/AxiomMath/Weil/blob/27cdb2049be62ee2911429b47f54774078450e32/LICENSE).

| Local module | Upstream sources and local changes |
| --- | --- |
| [AnalyticTopology](../../KroneckerReinekeWeilTopology.lean) | The complex-point section of [Definitions](https://github.com/AxiomMath/Weil/blob/27cdb2049be62ee2911429b47f54774078450e32/Weil/Definitions.lean) is included directly in [AnalyticTopology](https://github.com/AxiomMath/Weil/blob/27cdb2049be62ee2911429b47f54774078450e32/Weil/Defs/AlgebraicGeometry/ComplexPoints/AnalyticTopology.lean). The module defines the points, evaluation and topology. |
| [Functoriality](../../KroneckerReinekeWeilMaps.lean) | [Functoriality](https://github.com/AxiomMath/Weil/blob/27cdb2049be62ee2911429b47f54774078450e32/Weil/AlgebraicGeometry/ComplexPoints/Functoriality.lean) uses the local topology module. The selection ends at `homeomorphZeroLocus` for an arbitrary affine open. |

The adaptations remove project-specific attributes and imports, and use the
Mathlib revision of the continuity project. The 4.37 port uses
`continuous_subtypeVal`, `Continuous.subtypeVal` and `IsOpen.isOpenMap_subtypeVal`.

This package includes the two adapted modules as regular files. The export
updates their license links and adds attribution to the module documentation.
Their Lean declarations and proofs are unchanged.

[The affine charts](../../KroneckerReinekeWeilProjChart.lean) use the
complex points of Proj over ℂ. [The topology comparison](../../KroneckerReinekeWeilProjTopology.lean)
identifies these points with the analytic model by a homeomorphism.
[The stable locus](../../KroneckerReinekeWeilStableBundle.lean) inherits
this homeomorphism. [The Solution](../../Solution.lean) specializes the
comparison to positive coprime Kronecker dimensions in
`PalomarKronecker.weil_comparison`.

See the [source inventory](../../origins.json) for input paths and hashes.
