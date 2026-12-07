# SPLAT

SPLAT is a Lean 4 formalization of Evans and Angeris's [Succinct Proofs and Linear Algebra](https://eprint.iacr.org/2023/1478). It proves the paper's generalized subspace checks and the soundness of its recursive FRI protocol over basis-aligned subspaces. The source paper is included as `2023-succinct-la.pdf`.

The protocol accepts prover columns before each round's fresh challenges. Later columns may depend on every earlier code-row challenge and coordinate sample. The verifier checks sampled reconstruction equalities, folds to the next subspace, and checks membership directly at the last level.

## Selected results

[Challenge.lean](Challenge.lean) states five results using self-contained definitions over Mathlib. [Solution.lean](Solution.lean) proves the same statements. Neither module imports the other. [comparator.json](comparator.json) selects these results and permits only `propext`, `Quot.sound`, and `Classical.choice`.

| Declaration in `SPLAT` | Paper correspondence |
| --- | --- |
| `subspace_distance_check_two_col` | Section 3.2.3, arbitrary challenge codes and two columns, with `4q < d′` |
| `subspace_distance_check_near_code` | Appendix C.1, arbitrary column count in the strict near-code regime |
| `basis_aligned_distance_reduction` | Section 4.1.2 and Appendix D, one-step proximity reduction |
| `generalized_fri_soundness` | Section 4.2, adaptive recursive soundness with summed and exponential bounds |
| `fri_rs_correctness` | Section 4.2, recursive Reed-Solomon completeness and soundness with challenge error `1 / |F|` |

These statements address the paper's extension from particular proximity tests to arbitrary linear challenge codes of sufficient distance and recursively basis-aligned subspaces. The two subspace checks also identify the proved cases of the paper's distance-preserving encoding conjecture. The general far-from-code case remains open. Cryptographic commitments are outside the oracle protocol model, following the abstraction in Section 2.1.2.

The earlier coding bounds, zero checks, and fixed-witness fold checks remain available in `Succinct/` as library results.

## Bounds and conventions

A probabilistic implication bounds the measure of accepting while its conclusion is false. If `G` has `m` rows and distance at least `d`, write `δ = 1 - d/m`. The subspace check has error at most `(q + 1)δ`. Independent coordinate samples contribute `(1 - (q + 1)/n)^t`, where `n` is the length of the vector being sampled. Sampling uses a uniform tuple with replacement.

Basis alignment transfers joint row sparsity of the prover columns to proximity of the reconstructed vector. The halving blocks `[I; I]` and `[D; -D]` are `(q, 2q)`-aligned. Combining both checks gives the reduction from folded tolerance `q` to parent tolerance `3q`. Recursive soundness adds these errors over all rounds, including when prover responses depend on the earlier transcript.

The exponential bound uses zero-based round indices. Current-vector lengths are `N / 2^i`, folded tolerances round down from `Q / 3^i`, and sample counts are at least `η(3/2)^i`. For `k` rounds the error is at most

```text
((3/2) Q + k) δ + k exp(-η Q / N).
```

Here `Q` sets the first folded tolerance before rounding. With exact thresholds the initial tolerance is `3Q`. The sampled vector has twice the length of the folded vector; this distinction matters when converting to an initial-tolerance convention.

The Reed-Solomon instance pairs evaluation points as `(a, -a)` and passes to `a²` at the next level. Polynomial even/odd decomposition proves recursive completeness. The honest folding identity agrees with `friFold` when paired points are nonzero and `2 ≠ 0`. The distance lower bound at distinct points is proved from polynomial root counting. The challenge code contains all rows `(1, α)` and has distance at least `|F| - 1`.

## Library map

| Module | Contents |
| --- | --- |
| `Succinct.LinearAlgebra` | Matrix ranges and kernels, with basis matrices for subspaces |
| `Succinct.Codes.Hamming` | Hamming weights and their bounds using Mathlib's Hamming distance |
| `Succinct.Codes.Lagrange` | Coefficient-vector polynomials and Lagrange interpolation |
| `Succinct.Checks.MatrixSparsity` | Matrix sparsity check and finite counting bounds |
| `Succinct.Fri.SubspaceCheck` | Two-column and near-code subspace checks |
| `Succinct.Checks.Sampling` | Independent multi-sample sparsity check |
| `Succinct.Fri.BasisAlignment` | Basis alignment and the halving instantiation |
| `Succinct.Fri.DistanceReduction` | One-step proximity reduction |
| `Succinct.Prob.Product` | Independent checks and adaptive continuation bounds |
| `Succinct.Fri.Recursive` | Adaptive protocol and recursive correctness |
| `Succinct.Fri.ErrorBound` | Geometric schedules and the closed-form soundness bound |
| `Succinct.Fri.ReedSolomonProtocol` | Concrete repeated-squaring Reed-Solomon protocol |
| `Succinct.Fri.Examples` | Two-round instance over `ZMod 17` with total error below one |

`Succinct.lean` re-exports the library. The existing `Codes/` modules contain the coding-theory preliminaries, including interpolation.

Mathlib supplies the Hamming-distance triangle inequality and polynomial evaluation bounds. The matrix proofs also use its basis and kernel results. SPLAT keeps its coefficient-vector encoders and message-based code distance. An encoder with a nonzero kernel has distance zero. The zero subspace has distance infinity.

## Build and verification

Install `elan` and use the version pinned in [lean-toolchain](lean-toolchain). Run:

```sh
lake exe cache get
lake build
```

Never run `lake clean`. The optional `devenv shell` configures Lean and the Python tools. Run `uv sync` to install the dependencies in `pyproject.toml`.

On Linux with bubblewrap, run `lake env lake comparator --config comparator.json`. A macOS run needs `--inadvisably-no-sandbox` and provides local kernel evidence. The [Palomar preflight workflow](.github/workflows/palomar-preflight.yml) runs the pinned hosted verification pipeline against an immutable source revision. That workflow is advisory and does not register a submission.

[formalization.yaml](formalization.yaml) records the selected statements and their scope. Before proposing changes, run `lake build` and keep the source references beside the corresponding proofs.
