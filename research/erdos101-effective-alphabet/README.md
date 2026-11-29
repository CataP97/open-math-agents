# Explicit constants for bounded coordinate alphabets

Let $S\subseteq\mathbb R^d$ be finite with at most $B$ values in each
coordinate. The alphabets may differ. For every finite family $T$ of
distinct affine lines containing at least four points of $S$, Lean proves

$$
|T|\le K_B |S|^{\alpha_B}.
$$

The constants below are positive rationals and independent of $d$ and the
actual coordinate values. Let $M=\max(1,B^2)$ and
$J=\operatorname{log}_2(B)+3$ with the integer logarithm at zero set to zero.
Set

$$
u_0=\frac{1}{2M(3M)^5},
\qquad
u_{j+1}=\frac{u_j^2}{4},
\qquad
r_B=2+\frac{u_J}{2M}.
$$

Then $\alpha_B=4/r_B$ and $K_B=(B^4+1)/(\alpha_B-1)$, with
$1<\alpha_B<2$. The explicit recursion is also
$u_J=4(u_0/4)^{2^J}$. For $B\ge1$, $3B<2^J\le8B$.
The resulting positive exponent gap has
$\log(1/(2-\alpha_B))=O(B\log(B+1))$.

The formula makes the previous existence result effective. The general planar problem allows unbounded coordinate
alphabets and remains open.
[Earlier bounded-alphabet proof](https://github.com/CataP97/open-math-agents/tree/3c389b010cb732246636b1cf428b10b7c0c56ce5/research/erdos101-bounded-alphabets-power)
[Erdős Problem 101](https://www.erdosproblems.com/101)

## Entropy and growth

Two entries determine an affine row. If a joint cell has mass $x$ and the
product of its marginals is $y$, then $x\le y/4$ forces a pair entropy
deficit of at least $y/4$. This is a one-cell strengthening of the finite
Gibbs inequality. A deficit below $u_{j+1}$ therefore forces every mixed
pair of symbols from rows of mass at least $u_j$ to have a row of mass at
least $u_{j+1}$.

Among three distinct positions, the output coordinate from any two is a
linear combination with nonzero coefficients. For nonempty real sets
$A,B$, the sumset contains at least $|A|+|B|-1$ values. Completing the three
pairs therefore at least doubles the sum of the three coordinate sizes
minus three. It starts positive with two distinct rows and can never
exceed $3B$. After $J$ rounds a deficit below $u_J$ is impossible.

Away from an atom, the law has two rows above $u_0$ by averaging. Close to
an atom of mass $1-u$, the row entropy is at most
$u(-\log u + 1+\log M)$, while the marginal entropies sum to at least
$3u\log(1/u)$. This proves the same coefficient in the remaining case.
The entropy-to-form, tensor, fiber, and geometric arguments then use the
explicit coefficient exactly as in the earlier proof.

## Reproduction

Run from a pinned Formal Conjectures checkout with its Mathlib cache.

    lake env python3 /path/to/verify.py
    python3 /path/to/replay.py

EffectiveLines.lean contains the final theorem
Erdos101FiniteAlphabet.effective_bounded_alphabet_affine_lines.
The manifest records the module hashes, library revisions, kernel axiom
audits, and independent replay.
