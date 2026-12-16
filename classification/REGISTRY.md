# Palomar statement package

This package covers the classification and sharp examples in Viktor Diakin's
[Three Roles and One Bit](https://hexagonmath.org/2611.00604v1), not the four
weighted saddle and stability assertions at repository root.

- `exact_table_count` proves that one duplicate-free list exhausts both the
  graph-optimal and the log-optimal symmetric tables. Its length is 22 at four
  vertices and 21 at every greater size. A table is optimal if each allowed
  nonzero graph difference has detection count at least `(8/27) * 3^n`.
- `graph_equality_iff` and `log_admissible_equality_iff` classify equality
  for the gauge family. A `C4` is a bipartite graph with two centers and two
  shared neighbors; `P3` has the same two centers and one shared neighbor.
  The latter is allowed only with a nonzero gauge. Isolated vertices are free.
  `original_equality_iff` specializes the graph claim to the original table.
- `original_second_lower` and `original_second_equality_iff` state the second
  threshold and characterize equality for the original table: exactly
  `K2,4` up to isolated vertices. `original_small_second_lower` replaces
  that threshold by `1/3` at four and five vertices.
- `log_original_second_lower`, `log_original_second_iff`,
  `log_original_small_second_lower`, `log_k24_attains` and
  `log_one_edge_attains` carry those results over to log pairs and prove the
  requisite attainability at each allowed size. In a log, an edge joins two
  labels whose two occurrences alternate when the other labels are erased.

All probabilities use the uniform distribution on the three roles independently
at each vertex. The Lean statements compare unnormalized integer counts
after clearing denominators. Graphs are undirected, simple and may include
isolates; disjoint or identical graphs are distinguished only when their
difference graph is nonempty. The finite masks use entries in order
`00,01,02,11,12,22`.

`Challenge.lean` supplies only independent definitions and theorem statements.
`Solution.lean` independently elaborates the same specification, connecting it
to the established analytic development by explicit Lean equality proofs.
The intentional holes in the Challenge are not imported by the Solution. The
substantive proofs are documented in [PROOFS.md](PROOFS.md).

To compile this subproject, run `lake build +Challenge Solution`, from
`classification/`, using its pinned toolchain. The one-off axiom audits
`CheckAxioms.in` and `CheckRegistry.in` are run by `bash check.sh`.
