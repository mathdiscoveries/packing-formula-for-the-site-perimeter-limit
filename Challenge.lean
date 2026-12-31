/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Computability.RE
public import Mathlib.Geometry.Polygon.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# The limiting site perimeter of polyominoes at fixed edge perimeter

`B(p)` is the least number of outside cells that touch a connected polyomino without holes of edge
perimeter `p`. The main theorem gives the limit of `(B(p) - 3p/8)/√p` through even `p` as `1/(8√S)`,
where `S` is the supremum of feasible packed areas. Attainment is not asserted.

This file is the statement of the package. It imports only Mathlib, defines every object and states
each compared theorem. The proofs here are placeholders.
-/

namespace SquareRootLimitPolyominoSitePerimeter

open Filter Topology

/-! ## Polyominoes

A cell is a pair of integers, the centre of a unit square. Two cells are adjacent when they differ by
one horizontal or vertical unit step. -/

/-- The four cells adjacent to the cell `c`: east, west, north and south. -/
def nbrs (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(c.1 + 1, c.2), (c.1 - 1, c.2), (c.1, c.2 + 1), (c.1, c.2 - 1)}

/-- The graph on all cells in which two cells are joined when one is among the four cells adjacent to
the other. That relation is already symmetric and joins no cell to itself, so `SimpleGraph.fromRel`
adds and removes nothing. -/
def cellGraph : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel (fun c d => d ∈ nbrs c)

/-- A finite set `P` of cells is admissible when it is nonempty and connected, and the set of all
other cells is connected too, both by unit horizontal and vertical steps. The second condition says
that `P` has no holes. (`SimpleGraph.Connected` includes that the vertex set is nonempty.) -/
def AdmissibleHoleFree (P : Finset (ℤ × ℤ)) : Prop :=
  (cellGraph.induce (P : Set (ℤ × ℤ))).Connected ∧
    (cellGraph.induce ((P : Set (ℤ × ℤ))ᶜ)).Connected

/-- The edge perimeter `p(P)`: the number of pairs of adjacent cells of which the first is in `P` and
the second is not. -/
def edgePerim (P : Finset (ℤ × ℤ)) : ℕ :=
  ∑ c ∈ P, ((nbrs c).filter (fun d => d ∉ P)).card

/-- The site perimeter `b(P)`: the number of distinct cells outside `P` that are adjacent to a cell
of `P`. -/
def sitePerim (P : Finset (ℤ × ℤ)) : ℕ :=
  (P.biUnion nbrs \ P).card

/-- `B(p)`: the minimum of `b(P)` over the admissible `P` with `p(P) = p`, whatever their number of
cells. The infimum of an empty set of natural numbers is `0`, but for even `p ≥ 4` the set is not
empty (`min_site_perimeter_attained`). -/
noncomputable def minSitePerim (p : ℕ) : ℕ :=
  sInf {b : ℕ | ∃ P : Finset (ℤ × ℤ), AdmissibleHoleFree P ∧ edgePerim P = p ∧ sitePerim P = b}

/-! ## Polygons

A polygon with `n` vertices in the plane `ℝ × ℝ` is Mathlib's `Polygon (ℝ × ℝ) n`. Its side number `i`
is the closed segment `K.edgeSet ℝ i` from the vertex `K i` to the next vertex `K (finRotate n i)`,
cyclically, and `K.boundary ℝ` is the union of its sides. -/

/-- The polygon is simple. It has at least three vertices and no side of length zero, two consecutive
sides meet only in their common vertex, and two sides that are not consecutive are disjoint. Two
consecutive sides may lie on one line, which changes neither the disk nor the length. -/
def IsSimplePolygon {n : ℕ} (K : Polygon (ℝ × ℝ) n) : Prop :=
  3 ≤ n ∧ K.HasNondegenerateEdges ∧
    (∀ i : Fin n, K.edgeSet ℝ i ∩ K.edgeSet ℝ (finRotate n i) = {K (finRotate n i)}) ∧
    ∀ i j : Fin n, j ≠ i → j ≠ finRotate n i → i ≠ finRotate n j →
      Disjoint (K.edgeSet ℝ i) (K.edgeSet ℝ j)

/-- The closed disk bounded by a simple polygon: its boundary, together with every point off the
boundary whose connected component in the complement of the boundary is bounded. -/
def polygonDisk {n : ℕ} (K : Polygon (ℝ × ℝ) n) : Set (ℝ × ℝ) :=
  K.boundary ℝ ∪ {x | x ∉ K.boundary ℝ ∧
    Bornology.IsBounded (connectedComponentIn (K.boundary ℝ)ᶜ x)}

/-- `L`: the sum over the sides of the larger of the two absolute coordinate changes. -/
noncomputable def polygonLength {n : ℕ} (K : Polygon (ℝ × ℝ) n) : ℝ :=
  ∑ i : Fin n, max |(K (finRotate n i)).1 - (K i).1| |(K (finRotate n i)).2 - (K i).2|

/-! ## Marked rectangles and packings -/

/-- A closed axis-parallel rectangle `[x₀, x₁] × [y₀, y₁]` of positive area with two marks. The mark
`vertical` selects its longitudinal axis: the `y`-axis if true and the `x`-axis if false. The mark
`free` says whether the rectangle is free (true) or paid (false). -/
structure MarkedRectangle where
  /-- The left coordinate. -/
  x₀ : ℝ
  /-- The right coordinate. -/
  x₁ : ℝ
  /-- The lower coordinate. -/
  y₀ : ℝ
  /-- The upper coordinate. -/
  y₁ : ℝ
  /-- The horizontal dimension is positive. -/
  hx : x₀ < x₁
  /-- The vertical dimension is positive. -/
  hy : y₀ < y₁
  /-- The longitudinal axis is the `y`-axis. -/
  vertical : Bool
  /-- The rectangle is free, not paid. -/
  free : Bool

/-- The closed rectangle as a set of points. -/
def MarkedRectangle.carrier (R : MarkedRectangle) : Set (ℝ × ℝ) :=
  Set.Icc R.x₀ R.x₁ ×ˢ Set.Icc R.y₀ R.y₁

/-- The open rectangle, which is the interior of the closed one. -/
def MarkedRectangle.inner (R : MarkedRectangle) : Set (ℝ × ℝ) :=
  Set.Ioo R.x₀ R.x₁ ×ˢ Set.Ioo R.y₀ R.y₁

/-- The area of the rectangle. -/
def MarkedRectangle.area (R : MarkedRectangle) : ℝ :=
  (R.x₁ - R.x₀) * (R.y₁ - R.y₀)

/-- The width of the rectangle: its dimension across the longitudinal axis. -/
def MarkedRectangle.width (R : MarkedRectangle) : ℝ :=
  if R.vertical then R.x₁ - R.x₀ else R.y₁ - R.y₀

/-- One of the two ends of the rectangle lies in the set `B` as a whole. The ends are the two sides
across the width: the lower and the upper side if the longitudinal axis is vertical, the left and the
right side if it is horizontal. -/
def MarkedRectangle.HasEndIn (R : MarkedRectangle) (B : Set (ℝ × ℝ)) : Prop :=
  if R.vertical then
    Set.Icc R.x₀ R.x₁ ×ˢ {R.y₀} ⊆ B ∨ Set.Icc R.x₀ R.x₁ ×ˢ {R.y₁} ⊆ B
  else
    {R.x₀} ×ˢ Set.Icc R.y₀ R.y₁ ⊆ B ∨ {R.x₁} ×ˢ Set.Icc R.y₀ R.y₁ ⊆ B

/-- A packing: a simple polygon with `n` sides and `k` marked rectangles in its closed disk whose
interiors are pairwise disjoint, such that every free rectangle has a whole end on the boundary of the
polygon. A paid rectangle has no such condition. The case `k = 0` is allowed. -/
structure Packing (n k : ℕ) where
  /-- The polygon. -/
  polygon : Polygon (ℝ × ℝ) n
  /-- The marked rectangles. -/
  rect : Fin k → MarkedRectangle
  /-- The polygon is simple. -/
  simple : IsSimplePolygon polygon
  /-- Each rectangle lies in the closed polygonal disk. -/
  inside : ∀ i, (rect i).carrier ⊆ polygonDisk polygon
  /-- The interiors of two different rectangles are disjoint. -/
  disjoint : ∀ i j, i ≠ j → Disjoint (rect i).inner (rect j).inner
  /-- A free rectangle has a whole end on the boundary of the polygon. -/
  freeEnd : ∀ i, (rect i).free = true → (rect i).HasEndIn (polygon.boundary ℝ)

/-- `A`: the total area of the rectangles, paid and free. -/
noncomputable def Packing.area {n k : ℕ} (Q : Packing n k) : ℝ :=
  ∑ i, (Q.rect i).area

/-- `W`: the sum of the widths of the paid rectangles. -/
noncomputable def Packing.paidWidth {n k : ℕ} (Q : Packing n k) : ℝ :=
  ∑ i, if (Q.rect i).free then 0 else (Q.rect i).width

/-- `C = 2 L + W / 2`: the cost of the packing. -/
noncomputable def Packing.cost {n k : ℕ} (Q : Packing n k) : ℝ :=
  2 * polygonLength Q.polygon + Q.paidWidth / 2

/-- The total areas `A` of all packings of cost `C ≤ 1`, with any numbers of sides and rectangles. -/
def feasibleAreas : Set ℝ :=
  {A | ∃ (n k : ℕ) (Q : Packing n k), Q.cost ≤ 1 ∧ Q.area = A}

/-- The total areas `A` of the packings of cost `C ≤ 1` with at most `m` polygon sides and at most `m`
rectangles. -/
def feasibleAreasBounded (m : ℕ) : Set ℝ :=
  {A | ∃ (n k : ℕ) (Q : Packing n k), n ≤ m ∧ k ≤ m ∧ Q.cost ≤ 1 ∧ Q.area = A}

/-- `S`: the supremum of the total area over all packings of cost at most one. The set is nonempty and
bounded above (`packing_suprema_well_defined`), so this is a true supremum. -/
noncomputable def continuumPackingSup : ℝ :=
  sSup feasibleAreas

/-- `S_m`: the same supremum with at most `m` polygon sides and at most `m` rectangles. It is used for
`m ≥ 4`, where it is a true supremum (`packing_suprema_well_defined`). -/
noncomputable def continuumPackingSupBounded (m : ℕ) : ℝ :=
  sSup (feasibleAreasBounded m)

/-! ## Computable real numbers -/

/-- The real number `x` is computable: there are two computable functions `f, g : ℕ → ℕ` such that the
rational number `(f k - g k) / (k + 1)` is within `1 / (k + 1)` of `x` for every `k`. Here
`Computable` is Mathlib's notion of a total recursive function. -/
def IsComputableReal (x : ℝ) : Prop :=
  ∃ f g : ℕ → ℕ, Computable f ∧ Computable g ∧
    ∀ k : ℕ, |x - ((f k : ℝ) - (g k : ℝ)) / ((k : ℝ) + 1)| ≤ 1 / ((k : ℝ) + 1)

/-! ## The theorems -/

/-- **The main theorem.** Write `p(P)`, `b(P)` for the edge and site perimeter, `D = 8 b(P) - 3 p(P)`,
`B(p)` for the minimum of `b` at edge perimeter `p`, and `S`, `S_m` for the two suprema of packings.
The parts are, in order:

* `1/39 ≤ S ≤ 15/512`;
* `p(P) ≤ S D² + 200 D` for every admissible `P`;
* `(B(p) - 3p/8)/√p → 1/(8√S)` as `p → ∞` through the even integers;
* for every packing with total area `A > 0` and cost `C`, not only for cost at most one, the upper limit
  of `(8 B(p) - 3 p)/√p` through even `p` is at most `C/√A`. This is stated for `Filter.limsup`, and also
  without it: for every `ε > 0` the quotient is at most `C/√A + ε` for all large even `p`;
* `0 ≤ S - S_{M(n)} ≤ 1000/n` for every integer `n ≥ 1000`, with `M(n) = 2^(2^(n^40))`;
* for every `m ≥ 4` the number `S_m` is algebraic over `ℚ`;
* one algorithm decides, for all natural numbers `m ≥ 4`, `a` and `q`, whether `a ≤ q S_m`, and another
  one whether `q S_m ≤ a`. For `q > 0` the two answers compare `S_m` with the rational number `a/q`;
* `S` is a computable real number. -/
theorem polyomino_min_site_perimeter_limit_and_bounds :
    ((1 / 39 : ℝ) ≤ continuumPackingSup ∧ continuumPackingSup ≤ 15 / 512) ∧
    (∀ P : Finset (ℤ × ℤ), AdmissibleHoleFree P →
      (edgePerim P : ℝ) ≤
        continuumPackingSup * (8 * (sitePerim P : ℝ) - 3 * (edgePerim P : ℝ)) ^ 2 +
          200 * (8 * (sitePerim P : ℝ) - 3 * (edgePerim P : ℝ))) ∧
    Tendsto (fun p : ℕ => ((minSitePerim p : ℝ) - 3 * (p : ℝ) / 8) / √(p : ℝ))
      (atTop ⊓ 𝓟 {p : ℕ | Even p}) (𝓝 (1 / (8 * √continuumPackingSup))) ∧
    (∀ (n k : ℕ) (Q : Packing n k), 0 < Q.area →
      limsup (fun p : ℕ => (8 * (minSitePerim p : ℝ) - 3 * (p : ℝ)) / √(p : ℝ))
          (atTop ⊓ 𝓟 {p : ℕ | Even p}) ≤ Q.cost / √Q.area ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop ⊓ 𝓟 {p : ℕ | Even p},
        (8 * (minSitePerim p : ℝ) - 3 * (p : ℝ)) / √(p : ℝ) ≤ Q.cost / √Q.area + ε) ∧
    (∀ n : ℕ, 1000 ≤ n →
      0 ≤ continuumPackingSup - continuumPackingSupBounded (2 ^ (2 ^ (n ^ 40))) ∧
      continuumPackingSup - continuumPackingSupBounded (2 ^ (2 ^ (n ^ 40))) ≤ 1000 / (n : ℝ)) ∧
    (∀ m : ℕ, 4 ≤ m → IsAlgebraic ℚ (continuumPackingSupBounded m)) ∧
    ComputablePred (fun x : ℕ × ℕ × ℕ =>
      4 ≤ x.1 ∧ (x.2.1 : ℝ) ≤ (x.2.2 : ℝ) * continuumPackingSupBounded x.1) ∧
    ComputablePred (fun x : ℕ × ℕ × ℕ =>
      4 ≤ x.1 ∧ (x.2.2 : ℝ) * continuumPackingSupBounded x.1 ≤ (x.2.1 : ℝ)) ∧
    IsComputableReal continuumPackingSup := by
  sorry

/-- **The limit lies between `√(8/15)` and `√39/8`.** The quotients `(B(p) - 3p/8)/√p` converge as
`p → ∞` through the even integers, and their limit `c` satisfies `√(8/15) ≤ c ≤ √39/8`. -/
theorem limit_enclosure :
    ∃ c : ℝ, Tendsto (fun p : ℕ => ((minSitePerim p : ℝ) - 3 * (p : ℝ) / 8) / √(p : ℝ))
        (atTop ⊓ 𝓟 {p : ℕ | Even p}) (𝓝 c) ∧
      √(8 / 15) ≤ c ∧ c ≤ √39 / 8 := by
  sorry

/-- **The conjectured constant `3/(2√2)` is false, and too large.** The quotients `(B(p) - 3p/8)/√p` do
not converge to `3/(2√2)` as `p → ∞` through the even integers, and `B(p) < 3p/8 + (3/(2√2)) √p` for all
large even `p`. The value was this project's own conjecture, not one taken from a published source. -/
theorem conjectured_constant_refuted :
    ¬ Tendsto (fun p : ℕ => ((minSitePerim p : ℝ) - 3 * (p : ℝ) / 8) / √(p : ℝ))
        (atTop ⊓ 𝓟 {p : ℕ | Even p}) (𝓝 (3 / (2 * √2))) ∧
      ∀ᶠ p : ℕ in atTop ⊓ 𝓟 {p : ℕ | Even p},
        (minSitePerim p : ℝ) < 3 * (p : ℝ) / 8 + 3 / (2 * √2) * √(p : ℝ) := by
  sorry

/-- **`B(p)` is a true minimum.** Every admissible `P` has an even edge perimeter of at least four, and
for every even `p ≥ 4` some admissible `P` with `p(P) = p` has `b(P) = B(p)`, while no such `P` has a
smaller site perimeter. -/
theorem min_site_perimeter_attained :
    (∀ P : Finset (ℤ × ℤ), AdmissibleHoleFree P → Even (edgePerim P) ∧ 4 ≤ edgePerim P) ∧
    ∀ p : ℕ, Even p → 4 ≤ p →
      IsLeast {b : ℕ | ∃ P : Finset (ℤ × ℤ),
        AdmissibleHoleFree P ∧ edgePerim P = p ∧ sitePerim P = b} (minSitePerim p) := by
  sorry

/-- **`S` and `S_m` are true suprema.** The real number `S` is the least upper bound of the total areas
of all packings of cost at most one. For every `m ≥ 4`, `S_m` is the least upper bound of those with at
most `m` polygon sides and at most `m` rectangles. All these sets of areas are nonempty. -/
theorem packing_suprema_well_defined :
    (feasibleAreas.Nonempty ∧ IsLUB feasibleAreas continuumPackingSup) ∧
    ∀ m : ℕ, 4 ≤ m → (feasibleAreasBounded m).Nonempty ∧
      IsLUB (feasibleAreasBounded m) (continuumPackingSupBounded m) := by
  sorry

end SquareRootLimitPolyominoSitePerimeter
