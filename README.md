# Erdős problem 1034

For a triangle $T$, count the vertices adjacent to at least two of its corners. Erdős and Faudree asked whether a graph on $n$ vertices with more than $n^2/4$ edges must have a triangle for which this count is at least $(1/2-o(1))n$. This Lean 4 project proves the negative answer and all three variants in the Formal Conjectures statement.

| Theorem in `Erdos1034` | Conclusion |
| --- | --- |
| `erdos_1034` | The proposed one-half lower bound fails. |
| `erdos_1034.variants.lower_bound` | Some triangle has at least $(1/6-\varepsilon)n$ qualifying vertices. |
| `erdos_1034.variants.upper_bound` | Examples bound every triangle by $(2-\sqrt{5/2}+\varepsilon)n$. |
| `erdos_1034.variants.k4_free` | Examples without a four-clique bound every triangle by $(2\sqrt{3}-3+\varepsilon)n$. |

## Proofs

**Lower bound.** The book theorem gives an edge with more than $n/6$ common neighbors. Any one of these neighbors completes a triangle, and all of them see the two endpoints. The proof sums elementary neighborhood inequalities over ordered edges and triangles and applies Cauchy–Schwarz to the degrees. [Book.lean](Erdos1034Triangles/Book.lean)

**General upper bound.** Write $n=60q+r$, with $0\le r<60$. Join an independent set of size $18q+r$ to six disjoint cliques of size $7q$. Every triangle has at least two vertices in one clique. Only that clique and the independent set can contribute qualifying vertices. Their total size is $25q+r$, with limiting ratio $5/12$. The exact edge count exceeds $n^2/4$ for all sufficiently large $n$. [Upper.lean](Erdos1034Triangles/Upper.lean)

**Four-clique-free upper bound.** Join an independent set of size $b=n-2t$ to a $d$-regular bipartite graph with two parts of size $t$. Every triangle uses one vertex from each of the three independent parts, and at most $b+2d$ vertices qualify. The graph has $2bt+td$ edges. Set $a=\sqrt{3}/6$, $t=\lfloor an\rfloor$, and $d=\lfloor (7a-2)n\rfloor+11$. The identity $a(7a-2)=(2a-1/2)^2$ balances the leading terms in the edge count. The additive 11 makes the edge inequality strict and disappears in the limiting neighborhood ratio. [K4Free.lean](Erdos1034Triangles/K4Free.lean)

## Reproducing the checks

Use Lean and Mathlib v4.35.0-rc2. Run `lake build` and `lake env leanchecker Solution`. The independent-kernel configuration used for local verification is recorded in `.lake/verification.txt`. On Linux with Bubblewrap, the supplied `scripts/verify-comparator.sh` runs the sandboxed comparator with NanoDa and con-ron.

The public declarations are in [Defs.lean](Erdos1034Triangles/Defs.lean). [Challenge.lean](Challenge.lean) is the independent comparison target. It contains four intentional proof holes. The solution imports the proof modules through [Solution.lean](Solution.lean).

## Sources and license

The definition and four theorem statements are copyright 2026 The Formal Conjectures Authors and distributed under Apache-2.0. They follow [Formal Conjectures at the pinned revision](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/1034.lean).

The mathematical sources include Erdős (1993), Edwards (1977), Khadžiivanov and Nikiforov (1979), and Ma and Tang (2025). Bibliographic details are in [formalization.yaml](formalization.yaml). The book theorem and the two historical attributions are also documented in [Books in graphs](https://arxiv.org/abs/math/0405080). The repository uses the [Apache-2.0 license](LICENSE).

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`Codex in Orca (gpt-6.2-astra)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
