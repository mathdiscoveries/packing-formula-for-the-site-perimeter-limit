# Formalization status

All five compared theorems are proved unconditionally.

| Compared theorem | Proof |
|---|---|
| `min_site_perimeter_attained` | Elementary |
| `packing_suprema_well_defined` | Elementary |
| `conjectured_constant_refuted` | Elementary |
| `limit_enclosure` | Limit |
| `polyomino_min_site_perimeter_limit_and_bounds` | Main |

The library proves the uniform error estimate for the entire range n ≥ 1000.
The main geometric difficulty is keeping free ends on the boundary when
reducing the number of rectangles. In `Regular.vertical_reduction`, a packing
of cost at most one with all longitudinal lengths at least 10/n is replaced
at area loss at most 400/n and cost at most 1 + 10/n. The new vertical
count is at most half of 2^(2^(n^30)), and the horizontal count does not
increase. The proof groups boundary contacts on disjoint arcs and changes
the arcs together. The same reduction works in the other direction by
exchanging coordinates.

The remaining limitation is practical. The computability proof uses
M(n) = 2^(2^(n^40)) and real quantifier elimination. It gives no practical
running time guarantee or closed form for S.
