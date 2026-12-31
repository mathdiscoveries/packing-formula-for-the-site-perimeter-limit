/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Join

/-!
# One pass over paid rectangles

Only the number of free vertical rectangles enters the new count.
The cost stays unchanged and the loss is bounded in terms of n.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter
open Finset Regular
variable {a k n : ℕ}

theorem Packing.paid_pass (Q : Packing a k) (hQ : Q.cost ≤ 1) (hn : 0 < n)
    (hl : ∀ i, 10 / (n:ℝ) ≤ (Q.rect i).long) :
    ∃ (m : ℕ) (R : Packing a m), R.cost = Q.cost ∧ Q.area ≤ R.area + 4/(n:ℝ) ∧
      R.tally true false ≤ (3*n+2+2*Q.tally true true)*((n+1)*n) ∧
      (∀ v, R.tally v true = Q.tally v true) ∧ R.tally false false = Q.tally false false := by
  classical
  let d : ℝ := 1/n
  have hp : (0:ℝ) < n := by positivity
  have hd : 0 ≤ d := by unfold d;positivity
  have hlong (i) : 2*d < (Q.rect i).long := by
    apply lt_of_lt_of_le _ (hl i)
    unfold d;field_simp;norm_num
  obtain ⟨D,l,r,b,x,hb,h,hg,hx,hm,hb'⟩ := paid_grid Q hQ hn
  obtain ⟨T,ht,ha,hw⟩ := paid_mesh hQ hn h hd hg hx hm hlong hl
  rw [paidSum_full Q hb] at ha hw
  choose S hs using keep Q hd hlong
  obtain ⟨m,R,e,he⟩ := T.join hs
  let w := fun r : MarkedRectangle => if r.free then (0:ℝ) else r.width
  have paid : R.paidWidth = Q.paidWidth := by
    change ∑ i, w (R.rect i) = ∑ i, w (Q.rect i)
    rw [he w,← sum_sdiff (subset_univ (fixed Q)),add_comm _ (∑ i ∈ fixed Q, w (Q.rect i))]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      simp [w,(hs i).mark,(hs i).width]
    · have e1 : ∑ i, w (T.box i) = T.width := by simp [w,T.paid,Band.width]
      rw [e1,hw]
      refine sum_congr rfl fun i hi => ?_
      have h1 : ¬ stays (Q.rect i) := by simpa [fixed] using (mem_sdiff.mp hi).2
      simp [w,show (Q.rect i).free ≠ true from fun h' => h1 (Or.inr h')]
  have area : Q.area ≤ R.area + 4/(n:ℝ) := by
    have h1 : (∑ i, ((Q.rect i).area - 2*d*(Q.rect i).width)) ≤ R.area := by
      rw [Packing.area,he MarkedRectangle.area,← sum_sdiff (subset_univ (fixed Q)),add_comm]
      apply add_le_add
      · exact sum_le_sum fun i _ => sub_le_iff_le_add.mpr (hs i).area
      · refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) ha
        rw [MarkedRectangle.area_eq]; ring
    rw [sum_sub_distrib,← mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left (Q.width_le.trans (show 2*Q.cost ≤ 2 by linarith))
      (show 0 ≤ 2*d by positivity)
    rw [show 4/(n:ℝ) = 2*d*2 by unfold d;ring]
    unfold Packing.area at h1 ⊢
    linarith
  have tally (v f : Bool) : R.tally v f =
      (if v = true ∧ f = false then T.size else Q.tally v f) := by
    let g := fun r : MarkedRectangle => if r.vertical = v ∧ r.free = f then (1:ℕ) else 0
    rw [tally_sum,tally_sum]
    change ∑ i, g (R.rect i) = if _ then T.size else ∑ i, g (Q.rect i)
    rw [he g]
    have e1 : ∑ i, g (T.box i) = if v = true ∧ f = false then T.size else 0 := by
      cases v <;> cases f <;> simp [g,T.vert,T.paid,Band.size]
    rw [e1,fixed,sum_filter]
    split
    · rename_i hv
      rw [show (∑ i, if stays (Q.rect i) then g (S i) else 0) = 0 from ?_,zero_add]
      refine sum_eq_zero fun i _ => ?_
      simp only [g,hv.1,hv.2,(hs i).mark,(hs i).vert,stays];grind
    · rename_i hv
      rw [add_zero]
      refine sum_congr rfl fun i _ => ?_
      simp only [g,(hs i).mark,(hs i).vert,stays];grind
  exact ⟨m,R,by rw [Packing.cost,Packing.cost,e,paid],area,
    by rw [tally];exact ht.trans (Nat.mul_le_mul_right _ hb'),by simp [tally],by simp [tally]⟩

end SquareRootLimitPolyominoSitePerimeter
