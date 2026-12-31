/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Sigma

/-!
# Lattice packings

The two diagonals cut each unit square of the integer grid into four triangles. A lattice packing is a
finite set of such triangles, connected across common sides and with connected complement, together with
marked rectangles with integer coordinates inside it. Both directions of the limit theorem pass through
these objects: a polyomino gives a lattice packing, and a lattice packing gives polyominoes at every
large scale.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

/-- A side of a unit square: south, east, north, west. -/
inductive Side
  | S | E | N | W
  deriving DecidableEq

instance : Fintype Side := ⟨{.S, .E, .N, .W}, fun s => by cases s <;> decide⟩

/-- The triangle `(i, j, s)` lies in the unit square `[i, i + 1] × [j, j + 1]`. It has the side `s` of
the square as its base and the centre of the square as its apex. -/
abbrev Tri := ℤ × ℤ × Side

/-- The triangle on the other side of the base. -/
def Tri.across : Tri → Tri
  | (i, j, .S) => (i, j - 1, .N)
  | (i, j, .E) => (i + 1, j, .W)
  | (i, j, .N) => (i, j + 1, .S)
  | (i, j, .W) => (i - 1, j, .E)

/-- The next triangle of the same square, counterclockwise. The two share half a diagonal. -/
def Tri.next : Tri → Tri
  | (i, j, .S) => (i, j, .E)
  | (i, j, .E) => (i, j, .N)
  | (i, j, .N) => (i, j, .W)
  | (i, j, .W) => (i, j, .S)

/-- The previous triangle of the same square. -/
def Tri.prev : Tri → Tri
  | (i, j, .S) => (i, j, .W)
  | (i, j, .E) => (i, j, .S)
  | (i, j, .N) => (i, j, .E)
  | (i, j, .W) => (i, j, .N)

/-- Two triangles are joined when they share a side. -/
def triGraph : SimpleGraph Tri :=
  SimpleGraph.fromRel (fun t u => u = t.across ∨ u = t.next ∨ u = t.prev)

/-- The boundary length of a finite set of triangles in the maximum norm: `1` for each exposed base and
`1/2` for each exposed half diagonal. -/
noncomputable def triPerim (R : Finset Tri) : ℝ :=
  ∑ t ∈ R, ((if t.across ∈ R then 0 else 1) + (if t.next ∈ R then 0 else 1 / 2) +
    (if t.prev ∈ R then 0 else 1 / 2))

/-- A marked rectangle with integer coordinates `x₀ < x₁`, `y₀ < y₁`. -/
structure LatRect where
  /-- left -/
  x₀ : ℤ
  /-- right -/
  x₁ : ℤ
  /-- bottom -/
  y₀ : ℤ
  /-- top -/
  y₁ : ℤ
  /-- positive horizontal dimension -/
  hx : x₀ < x₁
  /-- positive vertical dimension -/
  hy : y₀ < y₁
  /-- the longitudinal axis is the `y`-axis -/
  vertical : Bool
  /-- free, not paid -/
  free : Bool

/-- The integer rectangle as a real one. -/
def LatRect.toMarked (r : LatRect) : MarkedRectangle where
  x₀ := r.x₀
  x₁ := r.x₁
  y₀ := r.y₀
  y₁ := r.y₁
  hx := Int.cast_lt.2 r.hx
  hy := Int.cast_lt.2 r.hy
  vertical := r.vertical
  free := r.free

/-- The unit square `[i, i + 1] × [j, j + 1]` belongs to the rectangle. -/
def LatRect.HasSquare (r : LatRect) (i j : ℤ) : Prop :=
  r.x₀ ≤ i ∧ i < r.x₁ ∧ r.y₀ ≤ j ∧ j < r.y₁

/-- One end of the rectangle consists of exposed bases of `R`: no triangle just beyond that end lies
in `R`. -/
def LatRect.HasFreeEnd (r : LatRect) (R : Finset Tri) : Prop :=
  if r.vertical then
    (∀ i, r.x₀ ≤ i → i < r.x₁ → (i, r.y₀ - 1, Side.N) ∉ R) ∨
      (∀ i, r.x₀ ≤ i → i < r.x₁ → (i, r.y₁, Side.S) ∉ R)
  else
    (∀ j, r.y₀ ≤ j → j < r.y₁ → (r.x₀ - 1, j, Side.E) ∉ R) ∨
      (∀ j, r.y₀ ≤ j → j < r.y₁ → (r.x₁, j, Side.W) ∉ R)

/-- A lattice packing. -/
structure LatPacking (k : ℕ) where
  /-- the triangles -/
  R : Finset Tri
  /-- the rectangles -/
  rect : Fin k → LatRect
  /-- the set of triangles is connected across common sides -/
  conn : (triGraph.induce (R : Set Tri)).Connected
  /-- so is its complement -/
  coconn : (triGraph.induce ((R : Set Tri)ᶜ)).Connected
  /-- every rectangle consists of triangles of `R` -/
  inside : ∀ a i j, (rect a).HasSquare i j → ∀ s, (i, j, s) ∈ R
  /-- different rectangles have no common unit square -/
  disjoint : ∀ a b, a ≠ b → ∀ i j, (rect a).HasSquare i j → ¬ (rect b).HasSquare i j
  /-- a free rectangle has an exposed end -/
  freeEnd : ∀ a, (rect a).free = true → (rect a).HasFreeEnd R

/-- The total area of the rectangles. -/
noncomputable def LatPacking.area {k : ℕ} (Q : LatPacking k) : ℝ :=
  ∑ a, (Q.rect a).toMarked.area

/-- The cost `2 L + W / 2`. -/
noncomputable def LatPacking.cost {k : ℕ} (Q : LatPacking k) : ℝ :=
  2 * triPerim Q.R + (∑ a, if (Q.rect a).free then 0 else (Q.rect a).toMarked.width) / 2

end SquareRootLimitPolyominoSitePerimeter
