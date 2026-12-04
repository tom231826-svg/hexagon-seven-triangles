# Covering a regular hexagon with seven equilateral triangles

**English** · [한국어](README.md)

**Jineon Baek and Jeewon Kim gave an earlier proof that seven unit equilateral triangles cannot cover a regular hexagon of side length greater than one.** Each triangle may translate and rotate independently. Overlaps and protrusions beyond the hexagon are allowed. This repository presents our proof of the same theorem and its formalization in Lean. [Baek and Kim’s manuscript](https://github.com/dylan0301/hexagon-cover-database/blob/47a136fcdb3b31d46d0bb1a54da81c2cf73b8222/arrange/paper_draft/main.pdf) · [Baek’s Lean formalization](https://github.com/jcpaik/hexagon-cover-formalization/tree/545a609e0225e664dc830310641f2ec0170ee181)

## Where do the proofs differ?

Six unit equilateral triangles fit together to cover a regular hexagon of side one. If seven could cover a larger hexagon, one triangle would have to cover the center and each of the other six a different vertex. Both proofs use these roles. The boundary and points below are studied after reduction to the unit hexagon.

The difference is clearest **when the six outer triangles cover the entire boundary**. Baek and Kim use the positions where adjacent triangles hand off coverage along the boundary to locate **nine points that must all lie in the central triangle**. No open unit equilateral triangle can contain all nine. This one argument covers the entire gap-free case.

In our proof, exactly one outer triangle would have reaches along its two adjacent edges that add up to more than one. We split the case by the longer of its two reaches. For large reaches, three geometric arguments use distances between boundary endpoints and interior points. For the smaller reaches that remain, **we fix a set of points for each of eleven intervals of reach values. Whenever several triangles could cover a point, we try each possible owner**. Exact arithmetic shows that every assignment leaves at least one triangle unable to contain all its points.

![Left: Baek and Kim force nine points into the central triangle. Right: in one branch of our tree, two points a unit apart would force a side between them, leaving a required point on either side.](docs/proof-plate-en.png)

**When the outer triangles leave a boundary gap**, Baek and Kim classify cases by which triangles cover the midpoints of the six segments from the center to the vertices. We classify nine patterns by which edges have a gap of positive length. Eight force two points more than one unit apart into the central triangle. When only edge $E_4$ has a gap, the contradiction depends on whether outer triangle $T_2$ contains a particular interior point. [Side-by-side comparison with links to both proofs](docs/proof-comparison.en.md)

## Read and check the full proof

The [proof guide](docs/proof-guide.en.md) follows the argument from the boundary cases through the last eleven intervals. The [top-level Lean theorem](lean/HexagonCover/SemanticFinal.lean) states the covering problem with unrestricted translations and rotations. On November 17, 2026, we compiled all 1,041 project modules from an empty local build directory and replayed the proof in a fresh Lean kernel environment. For the public release we checked the hashes of 1,015 prerequisite modules and recompiled the two top-level modules in a fresh clone. [Lean build instructions](lean/README.md) · [Verification record](lean/verification.json)

## A 105-point problem from the proof

One of the eleven intervals yields a separate question about 105 fixed points. Keep the prescribed triangles for 39 points and allow any of the seven triangles to cover each of the other 66. If the distance from the origin to the outer triangle $T_5$ is at least $81\sqrt{3}/200$, no placement covers all 105 points. Removing that bound gives an explicit placement covering the same points. [The 105-point problem, placement diagram and both checks](finite/README.md) · [Related work and scope](docs/sources.en.md)

**tom231826-svg** directed the research and chose which cases to investigate. **Codex, Claude and Antigravity** contributed to proof exploration, certificate construction and cross-checking.
