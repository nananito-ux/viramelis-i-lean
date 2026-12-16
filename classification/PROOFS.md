# VIRAMELIS I: full Lean formalization

**Three Roles and One Bit: All Optimal Tables and Equality Graphs**  
Viktor Diakin ([ORCID](https://orcid.org/0009-0005-9821-6604)) · [Hexagon preprint, version 1](https://hexagonmath.org/2611.00604v1) · CC BY 4.0

## What the proof checks

All listed statements use finite simple, undirected graphs on a named vertex set, with edges represented once in either orientation, and independent roles. The probability of detecting a difference is the probability that the XOR of all edge bits is one. For logs, detection is the XOR of fingerprints of two double-occurrence words, and only pairs with a nonempty difference graph constrain the minimax guarantee.

| Claim | Main declarations (namespace `ViramelisI.Quadratic`) |
| --- | --- |
| Theorem 1: the sharp value 8/27; optimal weights are uniform; 22 optimal tables at four vertices and 21 at every larger size | `weighted_graph_upper_witness`, `weighted_graph_lower_witness`, `weighted_graph_full_classification`, `winningMasks_count`, `predicted_gaugeMask` |
| Theorem 2: all equality graphs in the gauge family, plus the identity table on four vertices | `graph_equality_iff`, `identity_equality_observed` |
| Theorem 3: next minimum for the original table; 80/243 exactly for K₂,₄ with isolates, and 1/3 at sizes 4 and 5 | `original_second_lower`, `original_second_equality_iff`, `original_small_second_lower`, `k24_attains`, `one_edge_attains_oneThird` |
| Transfer to double-occurrence words, with padded witness logs | `log_mismatch_eq_graph`, `weighted_log_upper_witness`, `weighted_log_lower_witness`, `weighted_log_full_classification`, `log_admissible_equality_iff`, `log_original_second_iff`, `log_k24_attains`, `log_one_edge_attains` |

`IsTwoCenter` specifies the adjacency of K₂,ℓ with isolates: no edge between the two centers, no edges outside them, and identical outside neighborhoods. The number of leaves `ℓ` is the degree of a center. `IsC4OrGaugedP3` means ℓ = 2 or ℓ = 1 with nonzero gauge. For the zero-sum original table, only C₄ is an equality graph at the minimum. The exception at four vertices is the equality-of-roles table; its three labelled C₄ graphs are also enumerated by `Classification.identity_equality_masks`.

The degree-four exclusion in the proof of the second minimum uses explicit nonzero label assignments on two and three perturbed vertices; this replaces the pair-identification argument in Section 6 with an equivalent local contradiction. The weighted bridge reuses the already-formalized four-cycle stability and uniformity results. Neither a human review nor acceptance by Palomar of this extended package is claimed.

## Reproduce

Lean **4.28.0** and the bundled standard library only: run `bash check.sh` from this directory. The script can use an explicit Lean binary via `LEAN=/path/to/lean`. The finite table certificates may take a few minutes. The final commands print the kernel axioms of the main declarations; only Lean's standard `propext`, `Quot.sound` and `Classical.choice` are relied on.

`PublishedSolution.lean` is copied from `Solution.lean` at commit `6f869a3225fbc674107cb7725a8095462b7b046a` with only its top-level `#print axioms` commands removed. Lean 4.28.0 does not allow those commands inside a module; they do not supply definitions or proofs. The original source and its Palomar submission are unchanged.

## Credit

Viktor Diakin directed the research. The original analysis and earlier Lean development are credited in the [preprint](https://hexagonmath.org/2611.00604v1) and the original `Solution.lean`. The extended classification, second minimum, log bridge and verification scripts were prepared with Nova (ChatGPT personal agent).
