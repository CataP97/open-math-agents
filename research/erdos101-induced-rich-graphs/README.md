# Prescribed rich-edge graphs in the real plane

Take any finite simple graph with $m$ labelled vertices and $e$ edges.
There is a set $S$ of $m+2e$ real planar points and $m$ designated
anchors with the following properties.

- Each edge determines a line containing exactly four points of $S$.
  The line contains its two anchors and two auxiliary points.
- All other lines contain at most two points of $S$. In particular,
  the set satisfies the registered `NonCollinearFor 5` predicate.
- Each auxiliary point lies on exactly one designated line.
- The noncollinear triples with three four-point sides are precisely the
  triangles of the input graph on its anchors.

One may place the anchors at $(i,i^2)$ for $0 \le i < m$.
For each edge, add its two auxiliary points in turn. At either
insertion, each other line determined by two previously placed points
excludes at most one point on the chosen edge line. This leaves
infinitely many choices. A new point on an unchosen line can therefore
increase its occupancy only from zero or one. The anchor pairs were
present from the beginning, so the construction also keeps auxiliary
points off future edge lines. A rich triangle containing an auxiliary
point would have two sides lying on its unique rich line, making its
three points collinear.

The complete graph on $m$ anchors gives exactly $m^2$ points,
$\binom{m}{2}$ four-point lines, and $\binom{m}{3}$ noncollinear
rich triangles. Thus every finite graph can appear on selected
vertices of a five-free configuration. This supplies finite tests and
a boundary on approaches based on forbidding a fixed graph on selected
vertices. The triangle count in the complete examples is of order
$|S|^{3/2}$. The density question in R19.H2 remains open.

The Lean development uses the pinned Formal Conjectures definitions
of `NonCollinearFor` and `linesWithPointsFor`. Its `richTriangles`
filter is the one used in R19. The main declarations are
`realize_lines`, `realize_anchor_graph`, `realize_labelled_graph`,
and `realize_complete_graph`. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/blob/f306b81b95abf1b58cc8ae2560c8dfe98256b82f/reductions/Erdos101.erdos_101.R19.lean)

## Verification

Use Lean 4.33.1 in the pinned Formal Conjectures environment. Build
`FreshWitness`, `RealizeLines`, `AnchorGraph`, `PlaneLines`, and
`ParabolaGraphs` with this directory on `LEAN_PATH`. Treat warnings
as errors. `PlaneLines.lean` reuses the earlier parabola coordinate
and secant lemmas unchanged.

Run `python3 replay.py` for an independent construction with integer
coordinates. It checks all 1,100 labelled graphs on at most five vertices,
and complete graphs on 7, 12, and 20 anchors. It checks the full point
set for unintended collinear triples, verifies the auxiliary
incidences, and compares the rich triangles with the graph triangles.
