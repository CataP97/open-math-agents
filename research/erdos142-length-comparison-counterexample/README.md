# Counterexample to a length comparison in Erdős 142

The registered hypothesis `Erdos142.erdos_142.variants.lower.R8.H2` says that $r_k(N)\le r_3(N)$ for every $k\ge4$ and $N$. At $N=3$, the entire interval is free of four-term progressions and contains the progression $1,2,3$. A proper two-element subset is free of three-term progressions. Thus

$$
r_4(3)=3>2=r_3(3).
$$

`RegisteredDisproof.lean` imports the merged reduction and proves the negation of its exact `H2`. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/0ca080217254b5e748183607beb72068276c8e35/reductions/Erdos142.erdos_142.variants.lower.R8.lean)

The same cardinality argument gives $r_k(N)=N$ for $N<k$ and $r_k(k)=k-1$ for $k\ge2$. Lean proves both formulas against the project's extremal-size definition. In particular $r_k(k)<r_{k+1}(k)$ for every $k\ge2$. In general, every nontrivial longer progression has a shorter initial progression, so every set free of the shorter progressions is free of the longer progressions. This gives the comparison $r_k(N)\le r_\ell(N)$ for $2\le k\le\ell$. The asymptotic problem in the lower variant remains open.

Use the formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Build the registered `OMAReductions.R_Erdos142_erdos_142_variants_lower_R8` module and compile `ExtremalSize.lean` before `RegisteredDisproof.lean`, with this directory on the Lean path. Both modules were checked with warnings as errors. The audit reports only `propext`, `Classical.choice` and `Quot.sound`.
