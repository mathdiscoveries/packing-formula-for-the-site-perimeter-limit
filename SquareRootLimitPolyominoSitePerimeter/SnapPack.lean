/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.SnapBox
public import SquareRootLimitPolyominoSitePerimeter.Scaling

/-!
# From a fixed packing to lattice packings

Sum the estimates for all the unit strips and split the walk into filled
components. At large scale the loss of area is at most linear in the scale
and the added cost is bounded by twice the number of polygon sides.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter
open Round Finset Filter

/-- The coefficient of the area loss on rounding one rectangle. -/
noncomputable def MarkedRectangle.loss (r : MarkedRectangle) : ℝ :=
  6*((r.x₁-r.x₀)+(r.y₁-r.y₀))

theorem Round.slice {n m : ℕ} {K : Polygon (ℝ × ℝ) n} {v : ℕ → ℝ × ℝ} (h : Ports K v m)
    (r : MarkedRectangle)
    (hf : r.free = true → r.HasEndIn (K.boundary ℝ)) :
    ∃ (w : ℕ) (f : Fin w → UnitRect), (w : ℝ) ≤ r.width ∧
      (∀ t i j, (f t).r.HasSquare i j → Safe r i j) ∧
      (∀ t u i j, (f t).r.HasSquare i j → (f u).r.HasSquare i j → t = u) ∧
      (∀ t, r.free = true → ∃ l < m, OnBase (snap (v l)) (snap (v (l+1))) (f t).base) ∧
      r.area - r.loss ≤ ∑ t, (f t).r.toMarked.area := by
  by_cases hd : r.x₀+6 < r.x₁ ∧ r.y₀+6 < r.y₁
  case neg =>
    refine ⟨0,Fin.elim0,by simpa using r.width_pos.le,fun i => i.elim0,fun i => i.elim0,
      fun i => i.elim0,?_⟩
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    unfold MarkedRectangle.loss MarkedRectangle.area
    have e := r.hx
    have g := r.hy
    rcases not_and_or.mp hd with h|h <;> nlinarith
  obtain ⟨hx,hy⟩ := hd
  have hl : 5*((r.x₁-r.x₀)+(r.y₁-r.y₀)) ≤ r.loss := by
    unfold MarkedRectangle.loss;linarith
  cases hv : r.vertical
  · obtain ⟨f,h1,h2,h3,h4⟩ := sliceH h r hx hy hf hv
    exact ⟨_,f,by simpa [MarkedRectangle.width,hv] using (count_bounds hy).2,h1,h2,h3,(sub_le_sub_left hl _).trans h4⟩
  · obtain ⟨f,h1,h2,h3,h4⟩ := sliceV h r hx hy hf hv
    exact ⟨_,f,by simpa [MarkedRectangle.width,hv] using (count_bounds hx).2,h1,h2,h3,(sub_le_sub_left hl _).trans h4⟩

theorem Packing.of_samples {n k m : ℕ} (Q : Packing n k)
    {v : ℕ → ℝ × ℝ} (h : Ports Q.polygon v m) (hloop : v m = v 0)
    (hshort : ∀ j < m, dist (v j) (v (j+1)) ≤ 1)
    (hwnd : ∀ a i j, Safe (Q.rect a) i j → ∀ s,
      Num.winding (walkPoly (fun l => snap (v l)) m) (ctr (i,j,s)) ≠ 0)
    {b : ℝ} (hb : (m:ℝ) ≤ polygonLength Q.polygon + b)
    :
    ∃ (J : ℕ) (l : Fin J → ℕ) (R : ∀ j, LatPacking (l j)),
      Q.area - (∑ i, (Q.rect i).loss) ≤ ∑ j, (R j).area ∧
      ∑ j, (R j).cost ≤ Q.cost + 2 * b := by
  classical
  choose w f hw hs hd hp ha using fun i => Round.slice h (Q.rect i) (Q.freeEnd i)
  let I := Σ i, Fin (w i)
  let U := fun a : I => f a.1 a.2
  let P := fun a : I => (Q.rect a.1).free
  let c := fun j => snap (v j)
  let N := ∑ j ∈ range (m+1), ((c j).1.natAbs + (c j).2.natAbs)
  have hN : ∀ j ≤ m, |(c j).1| ≤ N ∧ |(c j).2| ≤ N := by
    intro j hj
    have : (c j).1.natAbs + (c j).2.natAbs ≤ N :=
      single_le_sum (f := fun i => (c i).1.natAbs + (c i).2.natAbs)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega : j < m+1))
    rw [abs_le,abs_le]; omega
  obtain ⟨J,l,R,h1,h2,-⟩ := pieces_of_walk c m (congrArg snap hloop)
    (fun j hj => snap_short (hshort j hj)) hN U P
    (fun a i j e => hwnd a.1 i j (hs a.1 a.2 i j e)) (by
      rintro ⟨a,t⟩ ⟨b,u⟩ hne i j h₁ h₂
      by_cases hab : a = b
      · subst b
        exact hne (congrArg (Sigma.mk a) (hd a t u i j h₁ h₂))
      exact safe_disjoint (Q.disjoint a b hab) (hs a t i j h₁) (hs b u i j h₂))
    (fun a => hp a.1 a.2)
  refine ⟨J,l,R,?_,h2.trans ?_⟩
  · rw [h1,Fintype.sum_sigma,Packing.area,← sum_sub_distrib]
    exact sum_le_sum fun i _ => ha i
  · have hpaid : (∑ a, if P a then (0:ℝ) else 1) ≤ Q.paidWidth := by
      rw [Fintype.sum_sigma,Packing.paidWidth]
      refine sum_le_sum fun i _ => ?_
      by_cases e : (Q.rect i).free = true
      · simp [P,e]
      · simpa [P,e] using hw i
    unfold Packing.cost
    linarith

theorem Packing.snap_pieces {n k : ℕ} (Q : Packing n k)
    :
    ∃ (J : ℕ) (l : Fin J → ℕ) (R : ∀ j, LatPacking (l j)),
      Q.area - (∑ i, (Q.rect i).loss) ≤ ∑ j, (R j).area ∧
      ∑ j, (R j).cost ≤ Q.cost + 2 * n := by
  obtain ⟨v,m,h⟩ := sample Q.simple
  exact Q.of_samples h.ports h.loop h.short (fun a _ _ hs => sample_wind Q h a hs)
    h.length

theorem Packing.approx {n k : ℕ} (Q : Packing n k) :
    ∀ᶠ t : ℝ in atTop, ∃ (J : ℕ) (l : Fin J → ℕ) (R : ∀ j, LatPacking (l j)),
      t^2 * Q.area - t * (∑ i, (Q.rect i).loss) ≤ ∑ j, (R j).area ∧
      ∑ j, (R j).cost ≤ t * Q.cost + 2 * n := by
  filter_upwards [eventually_gt_atTop 0] with t ht
  obtain ⟨J,l,R,ha,hc⟩ := (Q.scale t ht).snap_pieces
  rw [cost_scale] at hc
  have e : (∑ i, ((Q.scale t ht).rect i).loss) = t * ∑ i, (Q.rect i).loss := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Packing.scale,MarkedRectangle.scale,MarkedRectangle.loss]
    ring
  rw [area_scale,e] at ha
  exact ⟨J,l,R,ha,hc⟩

end SquareRootLimitPolyominoSitePerimeter
