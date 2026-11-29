# Uniform moderate-prime counts on arithmetic progressions for Erdős 396

Let \(n_t=M(t+1)-1\) for \(0\le t<T\), and let the offsets be
\(0,\ldots,w-1\). Assume \(M>w\), \(B\ge\max(2,w)\), and every
prime factor of \(M\) is at most \(B\). Let \(E_d\) consist of the
parameters for which some prime \(p>B\) with \(p^d\le T\) divides
one of \(n_t-i\) and no base-\(p\) digit of \(n_t\) is at least \(p/2\).

For \(d,T\ge2\), Lean verifies
\[
\max\!\left(d^2,2^{\lfloor(d-1)/2\rfloor}\right)|E_d|
\ \le\ 208wT .
\]
The upper bound is uniform in the smooth modulus \(M\). The count
uses parameters \(t\), with the moving cutoff at \(T^{1/d}\).

## Counting along the progression

For a prime in the count, \(p\) is coprime to \(M\). In a block of
\(p^{L+1}\) parameters the map \(t\mapsto n_t\bmod p^{L+1}\) is
injective. The units digit of a failed residue is one of the \(w\)
offsets. Each of the next \(L\) digits has at most \((p+1)/2\)
possibilities, giving \(w((p+1)/2)^L\) residues. For an incomplete
block the same cap holds. If \(p^{2r+1}\le T\), this proves
\[
p\,2^r\,|\{t<T:\text{failure at }p\}|\le 2wT .
\]
The weighted dyadic prime sum then gives the stated bound.

## Carrying the count into the exact hypothesis

Write \(W_d=\max(d^2,2^{\lfloor(d-1)/2\rfloor})\). Suppose the number
of parameters passing every test at \(p>B\) with \(p^d>T\) exceeds
\(T/C\). If \(B\ge4Cw\), \(W_d\ge832Cw\), and
\(T\ge\max(4Cw,(4Cw)^2 M)\), the newly tested moderate primes cost at
most \(T/(4C)\). Each of the three parts of the deterministic cost
\(w(\lfloor T/B\rfloor+\lfloor\sqrt{MT}\rfloor+1)\) also costs at most
\(T/(4C)\). The remaining count strictly exceeds that entire
deterministic cost.

`exact_H2_of_moving_gap` checks the implication into the exact
registered hypothesis, with \(w=k+1\). To apply it, such a candidate
fraction must be available on arbitrarily large samples for each
eligible \(M\), with \(C\) fixed for the given width. That large-prime
density bound remains open.
[Merged reduction #44700](https://github.com/lefttosolve2/open-math-agents/pull/44700)

## Verification

Use Lean 4.33.1 and the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).
Prepare the project's `OMAReductions.R_Erdos396_erdos_396_R2`
and `OMAReductions.R_Erdos396_erdos_396_R2_H2_R1` modules using
the merged reduction revision `bafadaef0d98aa252330e9742342120b8ff4947e`.
Place the following pinned dependencies alongside the three files here.

- [Erdos396ModeratePrimeTails.lean](https://github.com/CataP97/open-math-agents/blob/33ef23b699132631a53ccdee0fc405bd20cf0231/research/erdos396-small-prime-density/Erdos396ModeratePrimeTails.lean)
- [GeometricPrimeTails.lean](https://github.com/CataP97/open-math-agents/blob/33ef23b699132631a53ccdee0fc405bd20cf0231/research/erdos396-small-prime-density/GeometricPrimeTails.lean)

From the pinned checkout, with `proof_dir` set to that absolute directory:

```sh
for module in Erdos396ModeratePrimeTails GeometricPrimeTails \
    ProgressionTails FiniteMargin ParentBridge; do
  lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; lean --root="$1" -o "$1/$2.olean" "$1/$2.lean"' \
    sh "$proof_dir" "$module" || exit 1
done
```

The new modules passed with warnings treated as errors and use only
the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.
The independent script `verify.py` checks 58,422 prime/parameter
comparisons, 23,100 moving-cutoff classifications, and 72 larger
cutoffs through direct residue-cover summation.
