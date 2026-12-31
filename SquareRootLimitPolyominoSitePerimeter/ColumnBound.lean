/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Transfer

/-!
# The quantitative estimate for a family of columns

Count each selected fiber, add the retained horizontal area and
charge the change of boundary length. These estimates reduce
vertical compression to producing a suitable column family.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {a b k n : ℕ} {Q : Packing a k} {P : Polygon (ℝ × ℝ) b}

theorem Columns.estimate (C : Columns Q) (hn : 1000 ≤ n)
    (hQ : Q.cost ≤ 1) (hl : ∀ i, 10/(n:ℝ) ≤ (Q.rect i).long)
    (hP : IsSimplePolygon P) (hc : polygonLength P ≤ polygonLength Q.polygon + 5/(n:ℝ))
    {S : Fin k → MarkedRectangle} (hs : Held Q P (1/n) S)
    (h : ∀ i, ∃ R, C.CopyAt P S (4/n) i R)
    (hk : 2*(Fintype.card C.ι*n) ≤ rectLimit n)
    (hw : C.total (fun j => if (Q.rect j).free then 0 else 1) ≤
      ∑ i ∈ vertical Q, paid (Q.rect i))
    (ha : ∑ i ∈ vertical Q, (Q.rect i).area ≤
      C.total (fun j => (Q.rect j).long-4/n) + 396/(n:ℝ)) :
    ∃ (l : ℕ) (R : Packing b l), R.cost ≤ 1 + 10 / (n:ℝ) ∧
      2 * R.countDir true ≤ rectLimit n ∧ R.countDir false ≤ Q.countDir false ∧
      Q.area ≤ R.area + 400 / (n:ℝ) := by
  obtain ⟨l,R,hv,hh,hA,hC⟩ := C.join hP hs h
  refine ⟨l,R,?_,?_,hh.le,?_⟩
  · have he : Q.paidWidth = (∑ i ∈ horizontal Q, paid (Q.rect i)) +
        ∑ i ∈ vertical Q, paid (Q.rect i) := axis_sum Q (fun i => paid (Q.rect i))
    rw [Packing.cost,he] at hQ
    linarith [show 10/(n:ℝ) = 2*(5/n) by ring]
  · rw [hv]
    exact (Nat.mul_le_mul_left 2 (C.count n (by omega) hQ hl)).trans hk
  rw [Packing.area,axis_sum Q]
  linarith [hs.loss (by positivity) hQ,show 400/(n:ℝ) = 396/n + 4*(1/n) by ring]

theorem error_of_columns (hn : 1000 ≤ n)
    (hr : ∀ (a k : ℕ) (Q : Packing a k), Q.cost ≤ 1 →
      (∀ i, 10/(n:ℝ) ≤ (Q.rect i).long) →
      ∃ (b : ℕ) (P : Polygon (ℝ × ℝ) b) (S : Fin k → MarkedRectangle) (C : Columns Q),
        IsSimplePolygon P ∧ polygonLength P ≤ polygonLength Q.polygon + 5/(n:ℝ) ∧
        Held Q P (1/n) S ∧ (∀ i, ∃ R, C.CopyAt P S (4/n) i R) ∧
        2*(Fintype.card C.ι*n) ≤ rectLimit n ∧
        C.total (fun j => if (Q.rect j).free then 0 else 1) ≤
          ∑ i ∈ vertical Q, paid (Q.rect i) ∧
        ∑ i ∈ vertical Q, (Q.rect i).area ≤
          C.total (fun j => (Q.rect j).long-4/n) + 396/(n:ℝ)) :
    continuumPackingSup - continuumPackingSupBounded (complexity n) ≤ 1000/(n:ℝ) := by
  apply error_of_vertical hn
  intro a k Q hQ hl
  obtain ⟨b,P,S,C,hP,hc,hs,h,hk,hw,ha⟩ := hr a k Q hQ hl
  exact ⟨b,C.estimate hn hQ hl hP hc hs h hk hw ha⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
