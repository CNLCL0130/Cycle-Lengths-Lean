# Verification report

## Scope

This repository accompanies *A sharp bound on the number of cycle lengths in Hamiltonian graphs* by Chengli Li, Gexin Yu and Bo Zhou. The [proof map](PAPER_LEAN_MAP.md) identifies the formal statements and proof components for the two main theorems, fourteen lemmas, the prescribed-edge result, its two consequences and the examples.

## Archived results

| Check | Result | Record |
| --- | --- | --- |
| Clean compilation with warnings treated as errors | 349 proof modules and the root entry point passed | [Build](verification/build.txt) |
| Source declarations | 2,851 names matched the axiom audit, including 1,692 lemmas and 281 theorems | [Source index](verification/sources.txt) |
| Axiom dependencies | Only `propext`, `Classical.choice` and `Quot.sound` occur | [Audit](verification/axioms.txt) |
| Expanded theorem types | Both main theorems and the prescribed-edge bound passed | [Type checks](verification/acceptance.txt) |
| Statement inspection | Definitions, explicit quantifiers and key intermediate types | [Statements](verification/statements.txt) |
| Lean kernel replay | 8,059 distinct logical constants, including 5,973 theorem constants, passed | [Replay](verification/replay.txt) |

## Source provenance

The 349 proof modules, root, toolchain, Lake configuration and verification inputs preserve their original bytes. [Original digests](verification/original.sha256) cover these files and the archived verification outputs. The [wrapper](scripts/verify.py) maps the relocated verification files back to their original names in a fresh temporary directory. The English documentation, Chinese guide, dependency lock, repository workflow and wrapper are publication materials. The [integrity manifest](SHA256SUMS) covers every tracked file except itself.

The archived results describe the source verification with Lean 4.19.0 and mathlib v4.19.0. Each GitHub Actions run records its own outcome. The [workflow](.github/workflows/lean.yml) runs the hash, reachability, compilation, statement, axiom and replay checks. Its logs are available in the `lean-verification` artifact for that run.

## Trust boundary

The [type checks](scripts/Verify.lean) restate the cycle predicate and prescribed edge using mathlib walks. The [audit](scripts/Audit.lean) asks Lean for the transitive axiom dependencies of each explicit declaration. The [replay check](scripts/ReplayCheck.lean) reads the compiled project as data and submits logical constants to the kernel in an environment containing only dependencies. It excludes compiler-generated unsafe and partial constants in accordance with Lean's replay API and verifies that no replayed constant depends on the excluded entries.

The statements use finite quantitative estimates for asymptotic assertions. The [map](PAPER_LEAN_MAP.md) describes the changes in proof organization. The checks apply to the formal statements. Historical references in the introduction are outside their scope.

## Reproduction

Follow the [build instructions](README.md#build). The source-only check uses Python and the supplied digests. The full check also requires the pinned Lean and mathlib dependencies. Fresh logs and machine-readable status are written to `.verification/` so that the original verification records remain unchanged.
