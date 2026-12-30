# Lean formalization of “A sharp bound on the number of cycle lengths in Hamiltonian graphs”

This project formalizes the results of the manuscript by **Chengli Li, Gexin Yu and Bo Zhou** in Lean 4 with mathlib.

For a finite simple graph $G$, let $\mathcal L(G)$ be the set of lengths of its cycles. For every sufficiently large $n$, the minimum of $|\mathcal L(G)|$ over all Hamiltonian graphs of order $n$ and minimum degree at least three is

$$
\left\lceil \frac{n}{6} \right\rceil + 3.
$$

The proof of the lower bound and a family attaining it are combined in [`CycleLengths.exact_minimum`](CycleLengths/Conclusions.lean). A separate argument proves a linear lower bound for the number of distinct cycle lengths through **any prescribed edge**, for every order.

The repository contains **349 proof modules and one root library entry point**. See the [verification report](VERIFICATION_REPORT.md), [manuscript correspondence](PAPER_LEAN_MAP.md), [Chinese proof guide](proof-map.txt) and [integrity manifest](SHA256SUMS).

## Entry points

- [CycleLengths.lean](CycleLengths.lean) imports the entire proof library.
- [Linear.lean](CycleLengths/Linear.lean) proves the linear bound and its prescribed-edge version.
- [ExactBound.lean](CycleLengths/ExactBound.lean) assembles the stability argument and the sharp lower bound.
- [SharpFamily.lean](CycleLengths/SharpFamily.lean) constructs graphs with the exact spectrum.
- [Conclusions.lean](CycleLengths/Conclusions.lean) gives the attained minimum and a common positive real constant for both linear bounds.
- [Verify.lean](scripts/Verify.lean) checks the principal statements using mathlib walks, cycle lengths and edge membership.

## Current verified layer

The proofs use mathlib's `SimpleGraph`. A cycle is a closed walk satisfying `Walk.IsCycle`, and a path satisfies `Walk.IsPath`. The formalization counts distinct lengths in a finite set. For an edge $xy$, the restricted spectrum requires the edge $xy$ to occur in the cycle's edge list.

## Main theorem and manuscript map

| Manuscript | Lean declaration | Conclusion |
| --- | --- | --- |
| Theorem 1 | `CycleLengths.theorem1` | A uniform linear lower bound for every order. |
| Prescribed edge | `CycleLengths.prescribed` | A uniform linear lower bound through any given edge. |
| Two consequences of Theorem 1 | `CycleLengths.spacing_prescribed` | Many lengths in a short interval and many pairwise separated lengths. |
| Lemma 4.1 | `CycleLengths.lemma4_1` | Every Hamilton cycle of a near-extremal graph has many edge-disjoint three-edge arcs with adjacent ends. |
| Theorem 2 | `CycleLengths.theorem2` | At least $\lceil n/6\rceil+3$ cycle lengths for all sufficiently large orders. |
| Sharpness | `CycleLengths.exact_minimum` | The lower bound is attained for all sufficiently large orders. |

## Build

Install Lean through elan and use Python 3.10 or later. The project pins Lean 4.19.0 and mathlib v4.19.0. Run the following commands from the repository root.

```sh
sha256sum -c SHA256SUMS
python3 scripts/verify.py --source-only
lake exe cache get
python3 scripts/verify.py
```

The full check compiles the library from source in a temporary directory, audits the declarations and replays the proof constants. It writes a fresh log and status under `.verification/`. Set `LYZ_JOBS=1` to reduce parallelism. For a library build alone, run `lake build`. The [workflow](.github/workflows/lean.yml) runs on pushes and pull requests to main and on manual dispatch.

## Scope and trust

The source check compares each proof module with its digest in the verified archive and checks reachability from the library root. The axiom audit permits only `propext`, `Classical.choice` and `Quot.sound`. The [replay script](scripts/ReplayCheck.lean) checks the project's logical constants in a fresh Lean environment. The [proof map](PAPER_LEAN_MAP.md) explains the quantitative formulations and changes in proof order. This repository distributes the formalization, documentation and verification records only.
