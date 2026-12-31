/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Survey

/-!
# Cost and area of the sampled columns

Charge excluded strips by their full widths. In the remaining
strips the representative choice only increases the shortened
area statistic before contraction.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {a k n g m : ℕ} {Q : Packing a k} {x : ℕ → ℝ}
  {D : Finset ℝ} {l r : ℝ}

namespace Survey
variable (B : Survey Q n g m x)

theorem width (h : Mesh D l r m x)
    (hb : ∀ i, l ≤ (Q.rect i).x₀ ∧ (Q.rect i).x₁ ≤ r) :
    B.columns.total (charge Q) ≤ ∑ i ∈ vertical Q, paid (Q.rect i) := by
  have he (i : Fin m) : B.contribution i (charge Q) ≤
      stripSum Q (x i) (x (i.val+1)) (charge Q) := by
    have hp : 0 ≤ stripSum Q (x i) (x (i.val+1)) (charge Q) := by
      refine sum_nonneg fun j _ => ?_
      split
      · rw [portion_clip (Q.rect j).hx (B.inc _ i.isLt)]
        exact mul_nonneg (le_max_left ..) (by unfold charge;split <;> norm_num)
      exact le_rfl
    unfold contribution
    split
    · rw [(B.data i).width]
      exact mul_le_of_le_one_left hp (sub_le_self _ (by positivity))
    exact hp
  rw [B.sum]
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [stripSum_telescope h,stripSum_full Q hb]
  exact sum_le_sum fun i _ => by cases e : (Q.rect i).free <;> simp [paid,charge,e]

theorem area (h : Mesh D l r m x)
    (hb : ∀ i, l ≤ (Q.rect i).x₀ ∧ (Q.rect i).x₁ ≤ r)
    (hQ : Q.cost ≤ 1) (hl : ∀ i, 10/(n:ℝ) ≤ (Q.rect i).long)
    (hloss : (∑ i : Fin m, if B.good i then 0 else x (i.val+1)-x i) ≤ 387/(n:ℝ)) :
    ∑ i ∈ vertical Q, (Q.rect i).area ≤ B.columns.total (shortened Q n) + 396/(n:ℝ) := by
  let c := 1-1/(n:ℝ)
  have hc : c ≤ 1 := sub_le_self _ (by positivity)
  have he (i : Fin m) : c * stripSum Q (x i) (x (i.val+1)) (shortened Q n) ≤
      B.contribution i (shortened Q n) + (if B.good i then 0 else x (i.val+1)-x i) := by
    unfold contribution
    cases e : B.good i
    · have h1 := stripSum_bounds Q hQ (B.inc _ i.isLt) (shortened Q n)
        (fun j => sub_nonneg.mpr (le_trans (div_le_div_of_nonneg_right
          (by norm_num : (4:ℝ) ≤ 10) (by positivity)) (hl j)))
        (fun j => sub_le_self _ (by positivity))
      simpa using (mul_le_of_le_one_left h1.1 hc).trans h1.2
    simpa [c] using (B.data i).area
  have e := sum_le_sum (s := univ) fun i _ => he i
  rw [← mul_sum,stripSum_telescope h,stripSum_full Q hb,sum_add_distrib,← B.sum] at e
  let A := ∑ i ∈ vertical Q, (Q.rect i).area
  let W := ∑ i ∈ vertical Q, (Q.rect i).width
  have hA : A ≤ 1 := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => (Q.rect i).area_pos.le)).trans (Q.area_le_one hQ)
  have hw : W ≤ 2 := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun i _ _ => (Q.rect i).width_pos.le)).trans (Q.width_le.trans (by linarith))
  have hw' : 0 ≤ W := sum_nonneg fun i _ => (Q.rect i).width_pos.le
  have eq : (∑ i ∈ vertical Q, (Q.rect i).width * shortened Q n i) = A-W*(4/n) := by
    unfold A W;rw [sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [MarkedRectangle.area_eq,shortened];ring
  rw [eq] at e
  have h1 : A-c*(A-W*(4/n)) ≤ 9/(n:ℝ) := by
    have h2 : A-W*(4/n) ≤ 1 := (sub_le_self _ (by positivity)).trans hA
    unfold c
    linarith [mul_le_of_le_one_right (show (0:ℝ) ≤ 1/n by positivity) h2,
      mul_le_mul_of_nonneg_right hw (show (0:ℝ) ≤ 4/n by positivity),
      show (9:ℝ)/n = 1/n + 2*(4/n) by ring]
  change A ≤ _
  linarith [show (396:ℝ)/n = 387/n + 9/n by ring]

end Survey
end SquareRootLimitPolyominoSitePerimeter.Regular
