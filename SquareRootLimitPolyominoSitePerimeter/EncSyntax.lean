/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.QEBuild

/-!
# The formulas for packings

The variables of a packing with at most `m` sides and rectangles are laid out in blocks of ten: the
variables `10 * i` and `10 * i + 1` are the coordinates of the vertex `i`, the next four those of the
rectangle `i`, then its two marks (nonzero for true), a bound for the length of the side `i` and a bound
for the paid width of the rectangle `i`. The variable `10 * m` is the total area. A quantifier over points
adds the variables `1` and `0` for the two coordinates.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter.Enc

open QE

/-- The number of the next vertex. -/
def nx (n i : ℕ) : ℕ := (i + 1) % n
/-- A variable of the layout under a quantifier over points. -/
def up (c : ℕ) : MP := varM (c + 2)
/-- The vertex `i` under a quantifier over points. -/
def vtx (i : ℕ) : MP × MP := (up (10 * i), up (10 * i + 1))
/-- The quantified point. -/
def ptT : MP × MP := (varM 1, varM 0)
/-- The orientation of three points. -/
def crossT (a b p : MP × MP) : MP :=
  subM (mulM (subM b.1 a.1) (subM p.2 a.2)) (mulM (subM b.2 a.2) (subM p.1 a.1))
/-- The scalar product of the vectors from two points to `p`. -/
def dotT (a b p : MP × MP) : MP :=
  mulM (subM p.1 a.1) (subM p.1 b.1) ++ mulM (subM p.2 a.2) (subM p.2 b.2)

/-- The quantifier over all points. -/
def allP (φ : Fm) : Fm := Fm.all (Fm.all φ)
/-- Exactly one of two formulas. -/
def xr (φ ψ : Fm) : Fm := Fm.or (Fm.and φ (Fm.neg ψ)) (Fm.and (Fm.neg φ) ψ)
/-- An odd number of the formulas. -/
def xorL (l : List Fm) : Fm := l.foldr (fun φ ψ => xr φ ψ) (Fm.neg Fm.tt)

/-- The point is on the side `i`. -/
def onF (n i : ℕ) : Fm :=
  Fm.and (Fm.eq (crossT (vtx i) (vtx (nx n i)) ptT) []) (Fm.le (dotT (vtx i) (vtx (nx n i)) ptT) [])
/-- The point is on the boundary. -/
def bdF (n : ℕ) : Fm := Fm.disj ((List.range n).map fun i => onF n i)
/-- The ray from the point to the right crosses the side `i`. -/
def crF (n i : ℕ) : Fm :=
  Fm.or (Fm.and (Fm.le (vtx i).2 ptT.2) (Fm.and (Fm.lt ptT.2 (vtx (nx n i)).2)
      (Fm.lt [] (crossT (vtx i) (vtx (nx n i)) ptT))))
    (Fm.and (Fm.le (vtx (nx n i)).2 ptT.2) (Fm.and (Fm.lt ptT.2 (vtx i).2)
      (Fm.lt (crossT (vtx i) (vtx (nx n i)) ptT) [])))
/-- The point is in the closed disk. -/
def diskF (n : ℕ) : Fm := Fm.or (bdF n) (xorL ((List.range n).map fun i => crF n i))

/-- No side has length zero. -/
def ndF (n : ℕ) : Fm := Fm.conj ((List.range n).map fun i =>
  Fm.neg (Fm.and (Fm.eq (varM (10 * i)) (varM (10 * nx n i)))
    (Fm.eq (varM (10 * i + 1)) (varM (10 * nx n i + 1)))))
/-- Consecutive sides meet only in the common vertex. -/
def csF (n : ℕ) : Fm := Fm.conj ((List.range n).map fun i =>
  allP (Fm.imp (Fm.and (onF n i) (onF n (nx n i)))
    (Fm.and (Fm.eq ptT.1 (vtx (nx n i)).1) (Fm.eq ptT.2 (vtx (nx n i)).2))))
/-- Other sides are disjoint. -/
def dsF (n : ℕ) : Fm := Fm.conj ((List.range n).map fun i => Fm.conj ((List.range n).map fun j =>
  if ¬ j = i ∧ ¬ j = nx n i ∧ ¬ i = nx n j then allP (Fm.neg (Fm.and (onF n i) (onF n j)))
  else Fm.tt))

/-- The rectangles have positive dimensions. -/
def posF (k : ℕ) : Fm := Fm.conj ((List.range k).map fun j =>
  Fm.and (Fm.lt (varM (10 * j + 2)) (varM (10 * j + 3)))
    (Fm.lt (varM (10 * j + 4)) (varM (10 * j + 5))))
/-- The coordinate `c` of the point lies between two variables. -/
def btw (c : MP) (a b : ℕ) : Fm := Fm.and (Fm.le (up a) c) (Fm.le c (up b))
/-- The same with strict inequalities. -/
def sbtw (c : MP) (a b : ℕ) : Fm := Fm.and (Fm.lt (up a) c) (Fm.lt c (up b))
/-- The rectangles lie in the disk. -/
def insF (n k : ℕ) : Fm := Fm.conj ((List.range k).map fun j =>
  allP (Fm.imp (Fm.and (btw ptT.1 (10 * j + 2) (10 * j + 3)) (btw ptT.2 (10 * j + 4) (10 * j + 5)))
    (diskF n)))
/-- The point is inside the rectangle `j`. -/
def innF (j : ℕ) : Fm :=
  Fm.and (sbtw ptT.1 (10 * j + 2) (10 * j + 3)) (sbtw ptT.2 (10 * j + 4) (10 * j + 5))
/-- The interiors are disjoint. -/
def djF (k : ℕ) : Fm := Fm.conj ((List.range k).map fun i => Fm.conj ((List.range k).map fun j =>
  if i = j then Fm.tt else allP (Fm.neg (Fm.and (innF i) (innF j)))))
/-- A lower or upper end lies on the boundary. -/
def endV (n j c : ℕ) : Fm :=
  allP (Fm.imp (Fm.and (btw ptT.1 (10 * j + 2) (10 * j + 3)) (Fm.eq ptT.2 (up c))) (bdF n))
/-- A left or right end lies on the boundary. -/
def endH (n j c : ℕ) : Fm :=
  allP (Fm.imp (Fm.and (Fm.eq ptT.1 (up c)) (btw ptT.2 (10 * j + 4) (10 * j + 5))) (bdF n))
/-- The variable is zero. -/
def zeroF (c : ℕ) : Fm := Fm.eq (varM c) []
/-- Free rectangles have an end on the boundary. -/
def freeF (n k : ℕ) : Fm := Fm.conj ((List.range k).map fun j =>
  Fm.or (zeroF (10 * j + 7)) (Fm.and
    (Fm.or (zeroF (10 * j + 6)) (Fm.or (endV n j (10 * j + 4)) (endV n j (10 * j + 5))))
    (Fm.or (Fm.neg (zeroF (10 * j + 6))) (Fm.or (endH n j (10 * j + 2)) (endH n j (10 * j + 3))))))
/-- The bounds for the lengths of the sides. -/
def lenF (n : ℕ) : Fm := Fm.conj ((List.range n).map fun i => Fm.conj
  [Fm.le (subM (varM (10 * nx n i)) (varM (10 * i))) (varM (10 * i + 8)),
   Fm.le (subM (varM (10 * i)) (varM (10 * nx n i))) (varM (10 * i + 8)),
   Fm.le (subM (varM (10 * nx n i + 1)) (varM (10 * i + 1))) (varM (10 * i + 8)),
   Fm.le (subM (varM (10 * i + 1)) (varM (10 * nx n i + 1))) (varM (10 * i + 8))])
/-- The bounds for the paid widths. -/
def widF (k : ℕ) : Fm := Fm.conj ((List.range k).map fun j => Fm.conj
  [Fm.imp (Fm.neg (zeroF (10 * j + 7))) (Fm.le [] (varM (10 * j + 9))),
   Fm.imp (zeroF (10 * j + 7)) (Fm.imp (Fm.neg (zeroF (10 * j + 6)))
     (Fm.le (subM (varM (10 * j + 3)) (varM (10 * j + 2))) (varM (10 * j + 9)))),
   Fm.imp (zeroF (10 * j + 7)) (Fm.imp (zeroF (10 * j + 6))
     (Fm.le (subM (varM (10 * j + 5)) (varM (10 * j + 4))) (varM (10 * j + 9))))])
/-- The cost is at most one. -/
def costF (n k : ℕ) : Fm :=
  Fm.le (mulM (natM 4) (sumM ((List.range n).map fun i => varM (10 * i + 8))) ++
    sumM ((List.range k).map fun j => varM (10 * j + 9))) (natM 2)
/-- The total area. -/
def areaF (m k : ℕ) : Fm :=
  Fm.eq (sumM ((List.range k).map fun j => mulM (subM (varM (10 * j + 3)) (varM (10 * j + 2)))
    (subM (varM (10 * j + 5)) (varM (10 * j + 4))))) (varM (10 * m))
/-- All conditions on a packing with `n` sides and `k` rectangles. -/
def bodyF (m n k : ℕ) : Fm :=
  if 3 ≤ n then Fm.conj [ndF n, csF n, dsF n, posF k, insF n k, djF k, freeF n k, lenF n, widF k,
    costF n k, areaF m k] else Fm.neg Fm.tt
/-- The variable `0` is a feasible area. -/
def feasF (m : ℕ) : Fm := Fm.exN (10 * m) (Fm.disj ((List.range (m + 1)).flatMap fun n =>
  (List.range (m + 1)).map fun k => bodyF m n k))
/-- The variable `0` is an upper bound of the feasible areas. -/
def ubF (m : ℕ) : Fm := Fm.all (Fm.imp (feasF m) (Fm.le (varM 0) (varM 1)))

end SquareRootLimitPolyominoSitePerimeter.Enc
