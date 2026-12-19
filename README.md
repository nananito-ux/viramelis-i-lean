# Three Roles and One Bit

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000020.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000020)

**Viktor Diakin** · [ORCID 0009-0005-9821-6604](https://orcid.org/0009-0005-9821-6604) · [Hexagon 2611.00604v1](https://hexagonmath.org/2611.00604v1) · [CC BY 4.0](LICENSE)

[Read the complete proofs in Solution.lean](Solution.lean) · [Inspect the four statements](Challenge.lean) · [Provenance](formalization.yaml)

## What is proved

Assign each vertex an independent role in {0,1,2} with distribution (a,b,c).
A symmetric Boolean table F supplies a bit for each edge. Detection means the
XOR over all edges is one. On n ≥ 4 vertices, a strategy chooses F and the
distribution. Its guarantee is the minimum detection probability over nonempty
simple graphs on those vertices.

| Lean declaration | Mathematical content |
| --- | --- |
| Saddle.minimax | The uniform rule F(x,y) = 1 exactly when x+y is zero modulo 3 guarantees at least 8/27. Every strategy scores at most 8/27 against the four-cycle with n−4 isolated vertices. The canonical strategy attains equality there. |
| Saddle.stability | For the four-cycle probability P, the inequality 27P + 4D ≤ 8 holds for every symmetric table and all probability vectors, including zero weights. Here D = (a−b)⁴ + (a−c)⁴ + (b−c)⁴. |
| Saddle.rigidity | Scoring at least 8/27 on that witness forces a = b = c = 1/3. |
| Saddle.bestConstant | The coefficient 4 is the largest possible for this specific D. At (1,0,0) all four bits coincide, so P = 0 and D = 2. |

These inequalities give the minimax value and uniformity in Theorem 1.
The quartic stability estimate and the proof by shifting all roles were
developed in the revision. The v1 paper uses a different analytic argument.

## Reproduce the checks

Use Lean **4.36.0** with Lake. The repository pins the release in
`lean-toolchain`. Only the Lean standard library is needed. From the
repository root, with the Lean toolchain installed, run

```sh
lean --version
lake build Solution
lake env leanchecker -v Solution
```

The solution can also be checked directly with `lean Solution.lean`.
The four main proofs use only `propext`, `Quot.sound` and `Classical.choice`.
There are no proof holes in Solution.lean.

For a separate comparison on a Linux host with bubblewrap and user namespaces
available, run

```sh
lake build Challenge
lake comparator --config comparator.json
```

Challenge.lean deliberately leaves four statements open for Comparator. Its
four `sorry` warnings are expected. Solution.lean is built separately and
does not import Challenge.lean. Comparator checks the statements and proof
dependencies across the two modules. The initial local development used
Lean 4.28.0. Use the pinned 4.36.0 release for this repository.

## Correspondence with the paper

Choose an edge xy of a nonempty simple graph and number the remaining n−2
vertices. In Eight.Graph, list the other neighbors of x and y separately.
List all other edges once in either orientation. The chosen edge contributes
one bit in Saddle.signal. Conversely, the four-cycle witness has the edges
xy, x0, y1 and 10. The extra vertices have no incident edges. The parameter
m in Saddle.minimax is n−4. The argument applies to any linearly ordered
commutative ring with the specified type classes and a scalar q with 3q = 1.
The file includes a rational instance.

The graph encoding is a mathematical identification made here. The lower
bound in Lean even allows repeated entries in the lists. The proof uses
512 triples of parity masks and a simultaneous translation of all colors.
The upper bound evaluates the 81 assignments on the cycle, reduces the
table to three rectangle parities and uses nonnegative coefficients after
sorting the weights. Swaps in Lean remove the sorting hypothesis.

The classification of optimal tables, the full list of equality graphs,
the second minimum and the event-log interpretation remain outside this
formalization.

## Authorship and tools

Viktor Diakin initiated the research, coordinated the checks and directed
this formalization. The OpenAI models used as research tools are recorded
separately, following the author's session records.

| Tool | Contribution |
| --- | --- |
| OpenAI GPT-6.2 Astra Max | Original construction and minimax investigation |
| OpenAI GPT-6 (Mira) | Earlier classification work and finite checks |
| OpenAI GPT-6.3 Astra (Light) | Initial Lean proofs of the two bounds |
| OpenAI GPT-6.3 Astra (Extra High) | Comparison with v1, unified probability model, stability and sharpness, packaging and local verification |
| OpenAI GPT-6.1 Sol | Final repository preparation and publication assistance |

The v1 source credits additional historical checks by Claude Sonnet 5.5,
Gemini Hydrogen (High) and DeepSeek Chat. The formal proof uses Lean and
its standard library. The repository makes no claim of external peer review.
