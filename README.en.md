# Covering a regular hexagon with seven equilateral triangles

**English** · [한국어](README.md)

**Jineon Baek and Jeewon Kim gave an earlier proof that seven unit equilateral triangles cannot cover a regular hexagon of side length greater than one.** Each triangle may translate and rotate independently. Overlaps and protrusions beyond the hexagon are allowed. This repository presents our proof of the same theorem and its formalization in Lean. [Baek and Kim’s public paper (arXiv, December 1, 2026)](https://arxiv.org/abs/2612.01010v1) · [Baek’s Lean formalization](https://github.com/jcpaik/hexagon-cover-formalization/tree/545a609e0225e664dc830310641f2ec0170ee181)

## Where do the proofs differ?

Six unit equilateral triangles fit together to cover a regular hexagon of side one. If seven could cover a larger hexagon, one triangle would have to cover the center and each of the other six a different vertex. Both proofs use these roles. The boundary and points below are studied after reduction to the unit hexagon.

Consider the case **when the six outer triangles cover the entire boundary**. In their September 24 manuscript, Baek and Kim first reduce to a single outer triangle whose reaches along its two adjacent edges sum to more than one. They then use the boundary handoffs to locate **nine points that must lie strictly inside the central triangle**. No unit equilateral triangle can contain all nine in its interior. In their December arXiv paper, the last step uses **four points**, $A,B,S,T$. The central triangle would have to contain them all, yet every equilateral triangle enclosing them has side length greater than one. [December proof, §§5–6](https://arxiv.org/html/2612.01010v1#S5)

In our proof, $T_5$ denotes the unique outer triangle whose two reaches sum to more than one. We split the case by its longer reach. For large reaches, three geometric arguments use distances between boundary endpoints and interior points. For the smaller reaches that remain, **we fix a set of points for each of eleven intervals of reach values. Whenever several triangles could cover a point, we try each possible owner**. Every assignment fails an exact check. Either some triangle cannot contain its assigned points, or $T_5$ cannot contain its points while staying the required distance from the origin.

![Left: nine points forced into the interior of the central triangle in Baek and Kim’s September manuscript. Right: in one branch of our tree, two points a unit apart would force a side between them, leaving a required point on either side.](docs/proof-plate-en.png)

*Left panel: Baek and Kim’s September 24 manuscript, §6.5 and Appendix E. Right panel: one branch of our 105-point check with the distance bound on $T_5$.*

**When the outer triangles leave a boundary gap**, Baek and Kim’s September manuscript classifies cases by which triangles cover the midpoints of the six segments from the center to the vertices. We classify nine patterns by which edges have a gap of positive length. Eight force two points more than one unit apart into the central triangle. When only edge $E_4$ has a gap, the contradiction depends on whether outer triangle $T_2$ contains a particular interior point. [Side-by-side comparison with links to both proofs](docs/proof-comparison.en.md)

Vladislav Kuznetsov proved in Lean that ten unit equilateral triangles cannot cover an equilateral triangle of side greater than three. In their December paper, Baek and Kim explain that the hexagon theorem also follows from his result. [Baek and Kim’s remark](https://arxiv.org/html/2612.01010v1#Sx2) · [Kuznetsov’s formalization](https://doi.org/10.5281/zenodo.22736113)

## Read and check the full proof

The [proof guide](docs/proof-guide.en.md) follows the argument from the boundary cases through the last eleven intervals. The [top-level Lean theorem](lean/HexagonCover/SemanticFinal.lean) states the covering problem with unrestricted translations and rotations. On November 17, 2026, we compiled all 1,041 project modules from an empty local build directory and replayed the proof in a fresh Lean kernel environment. For the public release we checked the hashes of 1,015 prerequisite modules and recompiled the two top-level modules in a fresh clone. [Lean build instructions](lean/README.md) · [Verification record](lean/verification.json)

## A 105-point problem from the proof

One of the eleven intervals yields a separate question about 105 fixed points. For 39 points we prescribe which triangle must cover each one. Each of the other 66 may be covered by any of the seven. If the minimum distance from the origin to the closed outer triangle $T_5$ is at least $81\sqrt{3}/200$, no placement covers all 105 points. Removing that bound gives an explicit placement covering the same points. [The 105-point problem, placement diagram and both checks](finite/README.md) · [Related work and scope](docs/sources.en.md)

**tom231826-svg** directed the research and chose which cases to investigate. **Codex, Claude and Antigravity** contributed to proof exploration, certificate construction and cross-checking.
