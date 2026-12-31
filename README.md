# A packing formula for the site-perimeter limit

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

A polyomino here is a finite nonempty set of integer lattice cells. Both the set
and its complement are connected by horizontal and vertical unit steps. Each
outside cell touching the polyomino along a side contributes once to the site
perimeter b, even if it accounts for several exposed sides in the edge
perimeter p. Write B(p) for the least possible b, with no area constraint.

## Limit

Through even perimeters tending to infinity,

    (B(p) − 3p/8) / √p  →  1 / (8√S).

To define S, take a simple polygonal disk with maximum-norm boundary length L.
Pack finitely many closed axis-parallel rectangles of positive area with
disjoint interiors inside the disk. Give each rectangle a longitudinal axis.
Its other dimension is its width. Each rectangle can be paid, or free if a
whole end across its width lies on the polygon boundary. Let W be the combined
paid width. Then S is the supremum of packed area A for cost C = 2L + W/2 ≤ 1.

The library proves the limit in `site_limit` and bounds S between 1/39 and
15/512 inclusive. The limiting correction lies in [√(8/15), √39/8], strictly
below 3/(2√2). This project had conjectured that the limit is 3/(2√2), and
`conjectured_constant_refuted` proves that it is not. The conjecture is the
project's own and is not taken from a published source. The introduction of the
companion paper describes polyominoes whose quotients tend to that value.

For every admissible polyomino, putting D = 8b − 3p
gives p ≤ S D² + 200D. For any fixed packing of positive area, the upper
limit of (8B(p) − 3p)/√p through even p is at most C/√A.

## Bounded problems

For integers m ≥ 4 let Sₘ impose at most m sides and at most m rectangles.
Lean proves algebraicity over the rationals and uniform decidability of both
weak comparisons with nonnegative rational thresholds. It also proves Sₘ → S and gives
a primitive recursive sequence of rational lower estimates converging to S. For n ≥ 1000 the explicit bound in the
[companion paper](https://mathdiscoveries.org/results/packing-formula-for-the-site-perimeter-limit)
is proved in `Rate.lean`. With M(n) = 2^(2^(n^40)), it gives

    0 ≤ S − S_{M(n)} ≤ 1000/n.

Combining the bound with the comparison algorithm gives computability of S.
The size bound makes this a theoretical algorithm.

## Lean files

The toolchain and Mathlib are both v4.35.0. Build from this directory with
`lake build`. To report the axioms of the declarations listed in the verification
module, run `lake build SquareRootLimitPolyominoSitePerimeter.Verify`.

* `Challenge.lean` gives the five comparison statements with placeholder proofs.
  `Solution.lean` imports the library. The library proves all five.
* `Elementary.lean` proves attainment, the supremum assertions and the refutation.
  `Limit.lean` proves the limit and its enclosure. `Main.lean` exports these
  results and proves the converse estimate for positive area packings and the combined theorem.
* `ChargeMain.lean` and `RealMain.lean` give the two lattice constructions.
  `SnapPack.lean` links real packings to lattice packings.
* `EncMain.lean` proves the algebraicity and comparison results.
  `Approximation.lean` gives the rational lower estimates.
  `Regular.lean` selects the scale for grouping boundary contacts.
  `Rate.lean` bounds rectangle counts in one direction at a time, then uses
  the reduction in `Axes.lean` and the side bound in `Sides.lean`.
* `Sanity.lean` supplies witnesses and tests of the definitions.

Library module names above are relative to `SquareRootLimitPolyominoSitePerimeter/`. `Challenge.lean` and `Solution.lean` are at the package root.
The proof library uses no external mathematical assumptions.
In `SquareRootLimitPolyominoSitePerimeter/fidelity.json`, the five compared theorems are recorded as ten claim-level audit entries (eight marked `is_main`). Six of those eight (C1, C2a, C5–C8) are the six parts of the companion paper's main theorem, and two (C2b, C9) are its two corollaries. The other two entries (C3, C4) are its Propositions 1 and 2. The paper's verification table counts the six-part theorem as a single main result (`1 of 1`).

## Prior Work and Antecedents

- **Tyler B. Hughes**, *"Sharp counts for one-round growth of polyominoes at fixed perimeter surplus"* (unpublished, "Sharp counts for one-round growth of polyominoes at fixed perimeter surplus" (not published)) — The companion paper reproduces the elementary outline argument from this unpublished work in Section 2.1 (Boundary resources and diamond neighborhoods). `Charge.euler` and `Charge.no_diag` give a counting proof of the identities needed by `Charge.outline` and `Charge.outline_oppo`.
- **Alfred Tarski** (1951), *"A Decision Method for Elementary Algebra and Geometry"* (`https://doi.org/10.2307/jj.8501420`) — QE.Fm.decidable proves decidability for the real formula language used here by a sign-table algorithm.
- **Jiří Matoušek**, *"Intersection graphs of segments and ∃ℝ"* (`https://arxiv.org/abs/1406.2636`) — QE.Fm.holds_iff_qe uses a version of the sign-table method attributed here to Muchnik. C8 uses the elimination in the two comparison algorithms.
- **Ben Barber and Joshua Erde**, *"Isoperimetry in integer lattices"* (`arXiv:1707.04411`) — Background prior-work reference surfaced in litsearch.
- **Toufik Mansour and Reza Rastegar**, *"Convex polyominoes revisited: Enumeration of outer site perimeter, interior vertices, and boundary vertices of certain degrees"* (`arXiv:2008.06931`) — Background prior-work reference surfaced in litsearch.
- **Gill Barequet and Gil Ben-Shachar**, *"Minimal-Perimeter Lattice Animals and the Constant-Isomer Conjecture"* (`arXiv:2205.07025`) — Background prior-work reference surfaced in litsearch.
- **Kyle Fridberg**, *"Tiling with Boundaries: Dense digital images have large connected components"* (`arXiv:2512.11740`) — Background prior-work reference surfaced in litsearch.
- **Sascha Kurz**, *"Polyominoes with maximum convex hull: a diploma thesis and beyond"* (`arXiv:2612.18485`) — Background prior-work reference surfaced in litsearch.
- **Béla Bollobás and Imre Leader**, *"Edge-isoperimetric inequalities in the grid"* (`doi:10.1007/bf01275667`) — Background prior-work reference surfaced in litsearch.
- **M. P. Delest, D. Gouyou-Beauchamps, and B. Vauquelin**, *"Enumeration of parallelogram polyominoes with given bond and site perimeter"* (`doi:10.1007/bf01788555`) — Background prior-work reference surfaced in litsearch.
- **Maylis Delest**, *"Polyominoes and animals: Some recent results"* (`doi:10.1007/bf01166920`) — Background survey reference surfaced in litsearch.
- **M. Bousquet-Mélou and A. Rechnitzer**, *"The site-perimeter of bargraphs"* (`doi:10.1016/s0196-8858(02)00553-5`) — Background prior-work reference surfaced in litsearch.
- **Gill Barequet and Gil Ben-Shachar**, *"Minimum-Perimeter Lattice Animals and the Constant-Isomer Conjecture"* (`doi:10.37236/10770`) — Background prior-work reference surfaced in litsearch.
- **Gábor Fülep and Nándor Sieben**, *"Polyiamonds and Polyhexes with Minimum Site-Perimeter and Achievement Games"* (`doi:10.37236/337`) — Background prior-work reference surfaced in litsearch.
- **Aubrey Blecher, Charlotte Brennan, and Arnold Knopfmacher**, *"The inner site-perimeter of bargraphs"* (`doi:10.61091/ojac-1602`) — Background prior-work reference surfaced in litsearch.
- **Nándor Sieben**, *"Polyominoes with minimum site-perimeter and full set achievement games"* (`doi:10.1016/j.ejc.2006.12.008`) — Background prior-work reference (fixed-area minimum site perimeter).
- **Radhika Gupta, Ivan Levcovitz, Alexander Margolis, and Emily Stark**, *"Planar Lattice Subsets with Minimal Vertex Boundary"* (`doi:10.37236/10055`) — Background prior-work reference (fixed-cardinality minimal vertex boundary).
- Ben Barber, Joshua Erde, Peter Keevash, Alexander Roberts, "Isoperimetric stability in lattices" ([arXiv:2007.14457](https://arxiv.org/abs/2007.14457)).
- V. Jacquier, W. M. Ruszel, C. Spitoni, "Isoperimetric inequality for nonlocal bi-axial discrete perimeter" ([arXiv:2412.13005](https://arxiv.org/abs/2412.13005)).
- Daniel Vainsencher, Alfred M. Bruckstein, "On isoperimetrically optimal polyforms" ([doi:10.1016/j.tcs.2008.06.043](https://doi.org/10.1016/j.tcs.2008.06.043)).
- Andrew Vince, "An Extremal Graph Problem on a Grid and an Isoperimetric Problem for Polyominoes" ([doi:10.37236/12133](https://doi.org/10.37236/12133)).
- **Aditya Reddy Pullagurla**, *"How many lattice animals have minimum site perimeter? Exact counts, symmetries and subexponential growth on hexagonal and square grids"* (`doi:10.5281/zenodo.25593509`) — Background prior-work reference on fixed-area minimum site perimeter counts and asymptotics.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
