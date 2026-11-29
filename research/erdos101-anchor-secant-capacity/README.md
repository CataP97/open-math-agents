# Anchor secant capacity for Erdős #101

Let (Bsubseteq W) be finite point sets in the real plane with no five collinear points of (W). Let (K) be the distinct lines through pairs from (B). Let (D) consist of the points of (Wsetminus B) lying on at least two lines of (K). Let (A) be a family of distinct lines avoiding (B) and containing at least three points of (D).

Counting the fibers of the map from an unordered pair to its line gives the exact identity (sum_{Lin K}inom{|Lcap B|}{2}=inom{|B|}{2}). A line with (j) anchors has at most (4-j) points in (D). With (N_j) the number of secants with (j) anchors, the resulting inequality is
[
2|D|+5N_3+12N_4le 2inom{|B|}{2}.
]
This refines the two-slot count in the merged R9 reduction. [Merged R9](https://github.com/lefttosolve2/open-math-agents/blob/c1a7abccd888fcc19a35c4e6139f518b4c0ab6bf/reductions/Erdos101.erdos_101.R3.H2.R9.lean)

The pairs of (D) on the anchor secants are disjoint from those on the lines of (A). The checked consequence is (3|A|+2|D|le inom{|D|}{2}+|K|). The simpler bound (3|A|leinom{|D|}{2}) together with (|B|^2le C|W|) and (|A|geho |W|^2) yields (24ho<C^2) for nonempty (B,W). Every such (A) also retains at least half its density on the lines containing exactly three points of (W) or on those containing exactly four. Finding a bounded-degree curve with a positive proportion of (W) remains open in both cases.

## Replay

Run `python3 verify.py --fc /path/to/formal-conjectures` with the pinned checkout, Mathlib cache and Lean installed. The verifier recompiles the three modules, audits their axioms, and runs an independent integer-coordinate check. The sample covers 340 configurations, including 80 with twelve explicit distinct anchors on a chosen rich line and examples of both rich line sizes.
