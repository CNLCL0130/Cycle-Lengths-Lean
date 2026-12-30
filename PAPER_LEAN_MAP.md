# Manuscript and Lean proof map

The references follow the numbering of the 20-page manuscript *A sharp bound on the number of cycle lengths in Hamiltonian graphs*. Each Lean name below is relative to the `CycleLengths` namespace. The [detailed index](verification/coverage.txt) gives manuscript and Lean source line numbers, declaration names and axiom dependencies. The [source index](verification/sources.txt) covers all explicitly named declarations.

## Main results and examples

| Paper | Page | Source and role |
| --- | ---: | --- |
| Average degree example | 1–2 | [AverageGraph](CycleLengths/AverageGraph.lean) proves the order, edge count, cycle length windows and square root bounds for the subdivided complete bipartite graph. |
| Theorem 1 | 2 | [Linear](CycleLengths/Linear.lean) proves `theorem1`. [Conclusions](CycleLengths/Conclusions.lean) gives a positive real constant. |
| Prescribed edge and spacing | 2 | [Prescribed](CycleLengths/Prescribed.lean) defines `through` and proves the reduction. [Spacing](CycleLengths/Spacing.lean) proves both square root bounds. |
| Theorem 2 | 2 | [Sharp](CycleLengths/Sharp.lean) defines `Theorem2` and derives it from stability. [ExactBound](CycleLengths/ExactBound.lean) proves stability and supplies it to the reduction. |
| Sharpness | 2 | [CellStarts](CycleLengths/CellStarts.lean) encodes contractions, [CellSpectrum](CycleLengths/CellSpectrum.lean) identifies the spectrum and [SharpFamily](CycleLengths/SharpFamily.lean) handles arbitrary choices of at most five contracted links. [Conclusions](CycleLengths/Conclusions.lean) combines the two bounds in `exact_minimum`. |

## Lemmas

| Paper | Page | Source and role |
| --- | ---: | --- |
| Lemma 2.1 | 3 | [Linear](CycleLengths/Linear.lean) uses [Ascending](CycleLengths/Ascending.lean) and [Descending](CycleLengths/Descending.lean) in a strong induction on the number of link endpoints. |
| Lemma 2.2 | 4 | [FromLinks](CycleLengths/FromLinks.lean) converts the link bound to the saving estimate. [Linear](CycleLengths/Linear.lean) supplies Lemma 2.1. |
| Lemma 3.1 | 5 | [GraphCover](CycleLengths/GraphCover.lean) treats both paths and cycles, including the consequences for lengths four and six. |
| Lemma 3.2 | 5 | [PathCount](CycleLengths/PathCount.lean) combines single and paired intervals, both orientations of marked stars and both counting bounds. |
| Lemma 3.3 | 6 | [Change](CycleLengths/Change.lean) proves the shortening and loss estimates. [FullPartition](CycleLengths/FullPartition.lean) adds the complete partition and retained chord set. |
| Lemma 3.4 | 6 | [OneInterval](CycleLengths/OneInterval.lean) separates the cases for the gcd of the savings. |
| Lemma 3.5 | 7 | [PairBound](CycleLengths/PairBound.lean) combines the counting and residue class bounds for two intervals. |
| Lemma 3.6 | 7 | [Olson](CycleLengths/Olson.lean) proves the required growth estimate in finite abelian groups. |
| Lemma 3.7 | 9 | [Subdivision](CycleLengths/Subdivision.lean) proves the finite mesh result. [RealMesh](CycleLengths/RealMesh.lean) provides real parameters. |
| Lemma 3.8 | 10 | [StarSum](CycleLengths/StarSum.lean), [IntegerCell](CycleLengths/IntegerCell.lean) and [StarEstimate](CycleLengths/StarEstimate.lean) give the translated sumset estimate and the application to marked stars. |
| Lemma 3.9 | 13 | [Regularize](CycleLengths/Regularize.lean) converts symbol data to ordered intervals. [WholeRegular](CycleLengths/WholeRegular.lean) fills gaps and controls the number of intervals. |
| Lemma 3.10 | 13 | [StallPacking](CycleLengths/StallPacking.lean) derives the packing data when there is no admissible shortening of sufficiently small cost. |
| Lemma 3.11 | 15 | [SmoothStock](CycleLengths/SmoothStock.lean) gives the packing alternative or the family of independent choices with the translation estimate. |
| Lemma 4.1 | 18 | [MarkedEstimates](CycleLengths/MarkedEstimates.lean) and [PlainEstimates](CycleLengths/PlainEstimates.lean) supply both inputs to [Transfer](CycleLengths/Transfer.lean). [ExactBound](CycleLengths/ExactBound.lean) concludes `lemma4_1`. |

## Formal conventions and proof order

[Walks](CycleLengths/Walks.lean) defines the spectrum. [Segments](CycleLengths/Segments.lean) represents paths of length $n$ by $n+1$ distinct positions. Savings are measured in edges. The estimates with asymptotic errors are expressed by choosing an error tolerance before selecting a finite order threshold. In [Sharp](CycleLengths/Sharp.lean) the constant 100000 belongs to a conditional packing argument. The final theorem asserts the existence of a sufficiently large threshold.

Lemma 3.8 uses reciprocal integer tolerances and includes a translation result for every integer offset. Lemmas 3.9–3.11 share the data type `Packed` for the symbol order. The conversion to vertex intervals occurs at the application of Lemma 3.9. The project proves the combined implication needed for shortening and makes no separate claim of equivalence between every informal packing and this data type. [FullPartition](CycleLengths/FullPartition.lean) verifies coverage of every position and containment of the retained unmarked chords in the original supplied set.

The final argument uses [Chord](CycleLengths/Chord.lean), [Weights](CycleLengths/Weights.lean) and [Mix](CycleLengths/Mix.lean) to convert the supply of disjoint short arcs to an exact spectrum bound. It applies to every graph satisfying the hypotheses of Theorem 2.
