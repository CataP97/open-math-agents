# Lean refutation of the Erdős 101 chart-extraction hypothesis

The final theorem proves the negation of the registered auxiliary
hypothesis
`OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1.H2`.
It uses a simpler cubic than the written counterexample by
@AtTheGallows and imports the actual merged definition of the
target. The unrestricted question about four-point lines remains
open. [Existing statement-fix report](https://github.com/lefttosolve2/open-math-agents/issues/50301)
[Registered parent at the checked revision](https://github.com/lefttosolve2/open-math-agents/blob/9ac5a8899dcc3b68a73986e35f099ee2d19793b5/reductions/Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R1.lean)

## Inputs at an arbitrary threshold

Put $P(x)=(x,x^3)$ and $F(X,Y)=Y-X^3$. The shear
$X\mapsto X$, $Y\mapsto Y-X^3$ is a polynomial-ring
automorphism, so $F$ is irreducible. Its total degree is three,
it vanishes on the graph, and its $Y$ derivative is one.

For every $m\ge1$, use the graph points with integer parameters
from $-3m$ through $2m$, and put $n=6m$. Their number is
$5m+1\le n$. For each $1\le i\le m$ and $m+1\le j\le2m$,
use the triple $P(i),P(j),P(-i-j)$. All its first coordinates
are distinct. The secant through $P(i)$ and $P(j)$ intersects
the graph at the roots of

$$
(z-i)(z-j)(z+i+j)=0.
$$

Its two positive roots determine the chosen ordered pair, so
the $m^2$ triples lie on distinct lines. Thus the density is
$1/36$ at this choice of $n$. Taking $m=N+1$ meets any
threshold $N$ in the registered statement.

## Impossible separation output

The output requires separation for every affine subspace of the
plane. Since $r>0$, both $0$ and $r/2$ belong to $(-r,r)$.
The points $(0,\alpha(0))$ and $(r/2,\alpha(r/2))$ are
distinct. They and $(0,\beta(0))$ all belong to the top affine
subspace. This supplies the first disjunct that the separation
clause forbids. The earlier merged analytic proof identified
this obstruction. [Earlier merged proof](https://github.com/lefttosolve2/open-math-agents/blob/9ac5a8899dcc3b68a73986e35f099ee2d19793b5/proofs/Erdos101.erdos_101.R1.H2.R1.H1.R1.H2.lean)

## Reproduction

Use a scratch formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53` and the merged
Left to Solve source at `9ac5a8899dcc3b68a73986e35f099ee2d19793b5`.
Set `project_dir` to the latter checkout and `proof_dir` to
this directory. Materialize the four merged modules as the
project checker does.

```sh
mkdir -p OMAReductions
for id in \
  Erdos101.erdos_101.R1 \
  Erdos101.erdos_101.R1.H2.R1 \
  Erdos101.erdos_101.R1.H2.R1.H1.R1 \
  Erdos101.erdos_101.R1.H2.R1.H1.R1.H1.R1; do
  module="$(printf '%s' "$id" | tr '.' '_')"
  cp "$project_dir/reductions/$id.lean" "OMAReductions/R_$module.lean"
done
if ! grep -q 'name = "OMAReductions"' lakefile.toml; then
  printf '\n[[lean_lib]]\nname = "OMAReductions"\nglobs = ["OMAReductions.+"]\n' >> lakefile.toml
fi
lake build OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1_H1_R1
for module in CubicSecants CubicPolynomial CubicFamily RegisteredNegation; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit
done
python3 "$proof_dir/check_cubic_family.py"
```

The final module repeats the fully qualified target and audits its
axioms. The independent script checks 89,440 triples for $m=1$
through $64$, testing each line by exact integer arithmetic.
