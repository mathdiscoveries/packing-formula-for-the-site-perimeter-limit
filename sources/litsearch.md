# Prior work: search log and candidates

> This package omits the external script described here.

Subject: a packing formula for the site-perimeter limit. The searches were made on 27 December 2026.

## Restatements

### Restatement A (Extremal graph theory / discrete isoperimetry on $\mathbb{Z}^2$)
In the 4-neighbor square lattice graph $G = \mathbb{Z}^2$, let $P \subset V(G)$ be a finite connected subset whose complement $\mathbb{Z}^2 \setminus P$ is also connected (a simply connected polyomino / hole-free lattice animal). Let $|\partial_e P| = p(P)$ be its edge boundary (bond perimeter, even integer $\ge 4$) and $|\partial_v P| = b(P)$ be its external vertex boundary (outer site perimeter). Without restricting the volume $|P|$, let $B(p) = \min \{|\partial_v P| : |\partial_e P| = p\}$. The theorem states that the second-order excess above the linear term $\frac{3}{8}p$ scales as $\sqrt{p}$ with an exact limit
$$\lim_{p\to\infty,\, 2\mid p} \frac{B(p) - \frac{3}{8}p}{\sqrt{p}} = \frac{1}{8\sqrt{S}} \in \left[\sqrt{\frac{8}{15}}, \frac{\sqrt{39}}{8}\right],$$
and gives the finite bound $p(P) \le S D^2 + 200 D$ where $D = 8|\partial_v P| - 3|\partial_e P|$. (Search leads: minimum vertex boundary at fixed edge boundary in $\mathbb{Z}^2$, site perimeter vs bond perimeter of polyominoes, ratio of site perimeter to edge perimeter, extremal lattice animals.)
- Search engine & query: Scholar (`"site perimeter" ("edge perimeter" OR "bond perimeter") (polyomino OR "lattice animal") minimum`, 10 results returned, including Sieben 2008, Delest-Gouyou-Beauchamps-Vauquelin 1987, and Fridberg 2025) and arXiv (`all:"vertex boundary" AND all:"edge boundary" AND (all:grid OR all:lattice OR all:polyomino)`, 1 result returned: Barber-Erde-Keevash-Roberts 2020/2023). None studies minimizing site perimeter at fixed edge perimeter without area restriction.

### Restatement B (Continuum geometric optimization / variational rectangle packing with $L_\infty$ perimeter)
Over all closed simple polygonal disks $\Omega \subset \mathbb{R}^2$ and finite packings of interior-disjoint axis-parallel rectangles inside $\Omega$ (each assigned a longitudinal axis and orthogonal width $w_i$, and marked paid or free, where free rectangles must have an entire width-end on $\partial\Omega$), let $L = \mathrm{Per}_\infty(\partial\Omega)$ be the sum of $L_\infty$-lengths of the sides of $\partial\Omega$, $A$ the total rectangle area, $W$ the sum of widths of paid rectangles, and $C = 2L + W/2$. Let $S = \sup\{A : C \le 1\}$. The theorem identifies the discrete scaling limit $\lim_{p\to\infty} (B(p) - 3p/8)/\sqrt{p} = (8\sqrt{S})^{-1}$, proves $1/39 \le S \le 15/512$, and proves $S$ is computable with $0 \le S - S_{M(n)} \le 1000/n$ for $M(n) = 2^{2^{n^{40}}}$. (Search leads: rectangle packing inside polygons with $L_\infty$ perimeter cost, anisotropic isoperimetric packing constant, scaling limit of polyomino site perimeter to bond perimeter, lattice animal perimeter ratio.)
- Search engine & query: CORE (`"rectangle packing" polygon perimeter polyomino "site perimeter"`, refused due to `CORE_DAY_CAP` 950/950, logged under `## Unavailable`); fallback searched on OpenAlex (`rectangle packing polygon perimeter isoperimetric`, 75 total / 10 returned; `"site perimeter" "edge perimeter" polyomino`, 3 total / 3 returned). None studies the $L_\infty$-perimeter paid/free rectangle-packing constant $S$ or its link to polyomino site perimeter.

## Searches

| time_utc | engine | query | total | returned |
|---|---|---|---|---|
| 2026-12-27T19:55:34Z | openalex | Tilings and isoperimetrical shapes | 684 | 10 |
| 2026-12-27T19:55:34Z | zbmath | Tilings and isoperimetrical shapes | 2 | 2 |
| 2026-12-27T19:55:36Z | openalex | Enumeration of parallelogram polyominoes with given bond and site perimeter | 16 | 10 |
| 2026-12-27T19:55:36Z | zbmath | Enumeration of parallelogram polyominoes with given bond and site perimeter | 1 | 1 |
| 2026-12-27T19:55:37Z | openalex | The site-perimeter of bargraphs | 91 | 10 |
| 2026-12-27T19:55:39Z | openalex | Edge-isoperimetric inequalities in the grid | 1589 | 10 |
| 2026-12-27T19:55:38Z | zbmath | The site-perimeter of bargraphs | 10 | 10 |
| 2026-12-27T19:55:46Z | zbmath | Edge-isoperimetric inequalities in the grid | 3 | 3 |
| 2026-12-27T19:56:35Z | oeis | site perimeter polyomino | 10+ | 10 |
| 2026-12-27T19:56:35Z | hexagon | site perimeter polyomino | 0 | 0 |
| 2026-12-27T19:56:35Z | arxiv | (all:"site perimeter" OR all:"site-perimeter") AND (all:polyomino OR all:polyominoes OR all:"lattice animal" OR all:"lattice animals") | 1 | 1 |
| 2026-12-27T19:56:35Z | datacite | ("site perimeter" OR "site-perimeter") AND (polyomino OR polyominoes OR "lattice animal" OR A216818 OR A261491) | 4 | 4 |
| 2026-12-27T19:56:35Z | scholar | "site perimeter" ("edge perimeter" OR "bond perimeter") (polyomino OR "lattice animal") minimum |  | 10 |
| 2026-12-27T19:56:42Z | openalex | "site perimeter" "edge perimeter" polyomino | 3 | 3 |
| 2026-12-27T19:56:42Z | arxiv | all:"vertex boundary" AND all:"edge boundary" AND (all:grid OR all:lattice OR all:polyomino) | 1 | 1 |
| 2026-12-27T19:56:42Z | openalex | rectangle packing polygon perimeter isoperimetric | 75 | 10 |
| 2026-12-27T19:56:42Z | hexagon | polyomino perimeter | 0 | 0 |
| 2026-12-27T19:59:59Z | zbmath | Tilings and isoperimetrical shapes. I: Square lattice | 1 | 1 |

## Candidates

| id | engine | source | title | relation to our result | passage |
|---|---|---|---|---|---|
| C1 | scholar | https://jan.ucc.nau.edu/~ns46/research/ws.pdf | Polyominoes with minimum site-perimeter and full set achievement games | relative | Theorem 5.3 proves the minimum site-perimeter for a polyomino of fixed area s is ceil(2 + sqrt(8s - 4)), allowing holes and optimizing at fixed cell count rather than fixed edge perimeter. |
| C2 | arxiv | https://arxiv.org/abs/2008.06931 | Convex polyominoes revisited: Enumeration of outer site perimeter, interior vertices, and boundary vertices of certain degrees | relative | Enumerates convex polyominoes by outer site perimeter, interior vertices, and boundary vertex degrees via column-by-column generating functions, without minimizing site perimeter at fixed edge perimeter. |
| C3 | arxiv | https://arxiv.org/abs/2205.07025 | Minimal-Perimeter Lattice Animals and the Constant-Isomer Conjecture | relative | Studies minimal site-perimeter lattice animals of fixed area n on square and hexagonal lattices and inflation bijections between sizes, rather than minimizing site perimeter at fixed edge perimeter. |
| C4 | web | https://www1.pub.informatik.uni-wuerzburg.de/eurocg2020/data/uploads/papers/eurocg20_paper_49.pdf | On Minimal-Perimeter Lattice Animals | relative | Conference version studying minimal site-perimeter lattice animals of fixed area n and inflation bijections on polyhexes, not minimizing site perimeter at fixed edge perimeter. |
| C5 | arxiv | https://arxiv.org/abs/1707.04411 | Isoperimetry in integer lattices | relative | Solves the edge isoperimetric problem asymptotically for Cayley graphs on Z^d at fixed volume n; also notes that The edge isoperimetric problem on (Z^d, l1) was solved by Bollobas and Leader [4]; the optimal shapes include cubes and that Bollobas and Leader [4] also considered the edge isoperimetric problem on ([k]^d, l1). |
| C6 | web | https://journals.muni.cz/eurocomb/article/view/35549 | Isoperimetric stability in lattices | relative | Establishes isoperimetric stability for sets of fixed volume n in Cayley digraphs on Z^d for vertex or edge boundary separately, not minimizing vertex boundary at fixed edge boundary. |
| C7 | zbmath | https://www.academia.edu/172294941/Tilings_and_isoperimetrical_shapes_I_Square_lattice | Tilings and isoperimetrical shapes. I: Square lattice | relative | Secondary account (Zbl 1042.52019) reports that Gravier and Payan characterize square-lattice polyominoes maximizing area for a given perimeter and apply this to a Golomb-type exclusion problem, rather than minimizing site perimeter at fixed edge perimeter. |
| C8 | web | https://www.dmlett.com/archive/v13/DML24_v13_pp21-27.pdf | Bargraphs of combinations with repetition | relative | Derives generating functions and totals for semiperimeter, inner site-perimeter, and outer site-perimeter of bargraphs of combinations with repetition, not extremal site perimeter at fixed edge perimeter. |
| C9 | web | https://plouffe.fr/OEIS/citations/yougo.pdf | Polyominoes and animals: Some recent results | relative | Surveys algebraic-language enumeration of convex, parallelogram, column-convex, and directed polyominoes; on p. 6 reports: We proved [23] that the number of such polyominoes having perimeter 2n and site perimeter 2n-k is C_{n,k} = (2/(k+2)) C(n-2,k) C(n,k+1). |
| C10 | web | https://fpsac-archive.github.io/FPSAC99/ARTICLES/20Feretic.pdf | A q-Enumeration of Directed Diagonally Convex Polyominoes | relative | Derives q-enumeration formulas for directed diagonally convex polyominoes by area and perimeter, without addressing minimum site perimeter of general polyominoes at fixed edge perimeter. |
| C11 | web | https://www.combinatorics.org/ojs/index.php/eljc/article/view/v17i1r65 | Polyiamonds and Polyhexes with Minimum Site-Perimeter and Achievement Games | relative | Finds exact formulas for the minimum site-perimeter of polyiamonds and polyhexes of fixed cell count s on triangular and hexagonal grids for achievement games. |
| C12 | oeis | https://oeis.org/A261491 | A261491 — Minimum cell perimeter by area | relative | Lists a(n) = ceil(2 + sqrt(8n - 4)), the minimum site perimeter of an n-cell polyomino (indexed by area n, not by edge perimeter p). |
| C13 | oeis | https://oeis.org/A216818 | A216818 — Simply 4-connected polyominoes by site-perimeter | relative | Counts simply 4-connected polyominoes with site-perimeter n rather than minimizing site-perimeter at fixed edge-perimeter. |
| C14 | oeis | https://oeis.org/A366443 | A366443 — Free polyominoes by site-perimeter | relative | Counts free polyominoes with site-perimeter n rather than minimizing site-perimeter at fixed edge-perimeter. |
| C15 | oeis | https://oeis.org/A057730 | A057730 — Free polyominoes by perimeter | relative | Counts free polyominoes with bond perimeter 2n, without tracking or minimizing site-perimeter. |
| C16 | oeis | https://oeis.org/A027709 | A027709 — Minimal perimeter by area | relative | Lists minimal edge perimeter 2*ceil(2*sqrt(n)) of an n-cell polyomino, optimizing edge perimeter at fixed area rather than site perimeter at fixed edge perimeter. |
| C17 | web | https://github.com/vmoney12/math-conjecture-hunts/blob/main/spectral/LOG.md | Spectral graph theory conjectures: search log | irrelevant | Search log for spectral graph theory conjectures on eigenvalues of graphs; contains no results on polyominoes or site/edge perimeters. |
| C18 | web | https://fpsac-archive.github.io/FPSAC99/ARTICLES/20Feretic.pdf#page=1 | Exact formulas for fully diagonal compact animals | relative | Page 1 of Feretic (1999) recalls Delest-Fedou exact ternary-tree formula for directed diagonally convex polyominoes (fully directed compact animals) of site perimeter k+1. |
| C19 | web | https://dspace.cuni.cz/bitstream/handle/20.500.11956/67578/DPTX_2014_1_11320_0_392267_0_158242.pdf | Charles University thesis, §2 Extremal Perimeter | irrelevant | Section 2 explicitly states: In our thesis we consider only standard perimeter (sum of external edges), studying minimal/maximal edge perimeter at fixed area n rather than site perimeter. |
| C20 | arxiv | https://arxiv.org/abs/2612.18485 | Polyominoes with maximum convex hull: a diploma thesis and beyond | relative | Studies maximum convex-hull area of d-dimensional polyominoes of n cells and related enumeration tables, not minimum site perimeter at fixed edge perimeter. |
| C21 | openalex | https://doi.org/10.1007/BF01788555 | Enumeration of parallelogram polyominoes with given bond and site perimeter | relative | Secondary account by Delest (yougo.pdf, p. 6) reports the exact count C_{n,k} = (2/(k+2)) C(n-2,k) C(n,k+1) of parallelogram polyominoes with bond perimeter 2n and site perimeter 2n-k. |
| C22 | web | https://doi.org/10.1016/S0196-8858(02)00553-5 | The site-perimeter of bargraphs | relative | Full text (author PDF) enumerates bargraph polyominoes by site-perimeter via a q-series with an algebraic substitution, without minimizing site-perimeter of general polyominoes at fixed edge-perimeter. |
| C23 | openalex | https://doi.org/10.1007/BF01275667 | Edge-isoperimetric inequalities in the grid | relative | Secondary account (Barber-Erde, arXiv:1707.04411, p. 2) states Bollobas and Leader solved the edge-isoperimetric problem on (Z^d, l1) and ([k]^d, l1) for fixed vertex cardinality, not site perimeter at fixed edge perimeter. |
| C24 | web | https://www.combinatorics.org/ojs/index.php/eljc/article/view/v28i3p57 | Planar Lattice Subsets with Minimal Vertex Boundary | relative | Gives a complete geometric characterization of finite subsets of Z^2 with minimal vertex boundary (site perimeter) for a fixed cardinality \|A\|, not for a fixed edge perimeter. |
| C25 | arxiv | http://arxiv.org/abs/2008.06931v1 | Convex polyominoes revisited: Enumeration of outer site perimeter, interior vertices, and boundary vertices of certain degrees | relative | Version 1 of arXiv:2008.06931 enumerating convex polyominoes by outer site perimeter and vertex degree statistics via generating functions, not extremal site perimeter at fixed edge perimeter. |
| C26 | datacite | https://doi.org/10.5281/zenodo.25238134 | How many lattice animals have minimum site perimeter? Exact counts, symmetries and subexponential growth on hexagonal and square grids | relative | Earlier Zenodo version of Pullagurla (2026) giving exact counts and subexponential asymptotics for n-cell lattice animals of minimum site perimeter at fixed area n. |
| C27 | datacite | https://doi.org/10.5281/zenodo.25593509 | How many lattice animals have minimum site perimeter? Exact counts, symmetries and subexponential growth on hexagonal and square grids | relative | Pullagurla (2026) derives exact eta-quotient counts and asymptotics for the number of n-cell square and hexagonal lattice animals minimizing site perimeter at fixed area n, not at fixed edge perimeter. |
| C28 | web | https://doi.org/10.37236/10770 | Minimum-Perimeter Lattice Animals and the Constant-Isomer Conjecture | relative | Journal version (EJC) of Barequet and Ben-Shachar (arXiv:2205.07025) characterizing inflation bijections among minimal site-perimeter lattice animals of fixed area n. |
| C29 | web | https://doi.org/10.37236/337 | Polyiamonds and Polyhexes with Minimum Site-Perimeter and Achievement Games | relative | DOI record of Fulep and Sieben (EJC 2010) determining minimum site-perimeter of polyiamonds and polyhexes as a function of fixed cell size s. |
| C30 | web | https://doi.org/10.61091/ojac-1602 | The inner site-perimeter of bargraphs | relative | Blecher, Brennan, and Knopfmacher (2021) find the generating function and asymptotic average of the inner site-perimeter of bargraphs by semi-perimeter, not minimum outer site-perimeter of general polyominoes. |
| C31 | oeis | https://oeis.org/A216820 | Number of polyominoes of site-perimeter n with 8-holes allowed. | relative | Counts polyominoes of site-perimeter n with 8-holes allowed, rather than minimizing site-perimeter at fixed edge perimeter. |
| C32 | oeis | https://oeis.org/A216819 | Number of simply 8-connected polyominoes of site-perimeter n. | relative | Counts simply 8-connected polyominoes of site-perimeter n, rather than minimizing site-perimeter at fixed edge perimeter. |
| C33 | oeis | https://oeis.org/A075125 | Number of parallelogram polyominoes of site-perimeter n (also called staircase polyominoes, although that term is overused). | relative | Counts parallelogram polyominoes of site-perimeter n, rather than minimizing site-perimeter of general polyominoes at fixed edge perimeter. |
| C34 | web | https://plouffe.fr/OEIS/citations/yougo.pdf#page=7 | Polyominoes and animals: Some recent results | relative | Page 7 of Delest survey covers directed animals and fully diagonal compact animals by area and site perimeter, without minimizing site perimeter at fixed edge perimeter. |
| C35 | zbmath | https://zbmath.org/2064059 | Review of Tilings and isoperimetrical shapes. I: Square lattice | relative | zbMATH review Zbl 1042.52019 states: The authors are interested in the following question (Q): Suppose we are given a positive integer n. What are the polyominoes of perimeter n with maximum area? The authors solve (Q) for the 2-dimensional case, and propose an application of this result in order to solve a Golomb-type pentomino exclusion problem for the plane. |
| C36 | arxiv | https://arxiv.org/abs/2512.11740 | Tiling with Boundaries: Dense digital images have large connected components | relative | Fridberg (2025) bounds maximum white-pixel density of images with 4- or 8-connected components of size at most k using exterior site-perimeter-to-area isoperimetry, not minimum site perimeter at fixed edge perimeter. |

## Unavailable

- core: the external script exit 3 at 2026-12-27T19:56:35Z: "refused: cap CORE_DAY_CAP: 950 CORE requests today, UTC (cap 950)"

## Not searched

- Paywalled print monographs, non-digitized conference proceedings, and unindexed seminar/lecture notes on lattice animals and discrete isoperimetry.
- CORE keyed API (daily cap `CORE_DAY_CAP` 950/950 exhausted at query time; covered via OpenAlex fallback).
- Full publisher PDFs behind paywalls for three earlier works (Gravier & Payan 2001; Delest, Gouyou-Beauchamps & Vauquelin 1987; Bollobás & Leader 1991), each settled via an open full-text secondary account (zbMATH review `Zbl 1042.52019`, Delest's own survey `yougo.pdf`, and Barber & Erde `arXiv:1707.04411`).
