/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.PortBudget

/-!
# Charging a pattern to the old arc

A marked sample only requires one active rectangle of the
specified group. The count of all active rectangles of the
group bounds its contribution. Exact sampling then reduces
the total to the clipped widths of the original ends.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset Num
variable {a k n m : ℕ} {l r c : ℝ}

theorem demand_budget (Q : Packing a k) (I : Finset (Fin k)) (y : Fin k → ℝ)
    (hlr : l < r) (v : ℕ → ℝ × ℝ)
    (he : ∀ i ∈ I, IsEnd (Q.rect i) (Q.polygon.boundary ℝ) (y i))
    (hv : ∀ i ∈ I, (Q.rect i).vertical = true)
    (hc : ∀ i ∈ I, ∀ x ∈ Set.Ioo l r, x ∈ Set.Ioo (Q.rect i).x₀ (Q.rect i).x₁ → OnChain v n (x,y i))
    (t wt : Fin m → ℝ) (mark : Fin m → Bool)
    (hw : ∀ j, 0 ≤ wt j)
    (hs : ∀ f : Fin k → ℝ, ∑ j, wt j * (∑ i ∈ active Q (t j), f i) = stripSum Q l r f)
    (hm : ∀ j, mark j = true → ∃ i ∈ I, i ∈ active Q (t j))
    (hu : c ≤ 1) :
    c * (∑ j, if mark j then wt j else 0) ≤
      ∑ i ∈ range n, if (v i).2 = (v (i+1)).2 then dist (v i) (v (i+1)) else 0 := by
  let f := fun i => if i ∈ I then (1:ℝ) else 0
  have hp (i) : 0 ≤ f i := by unfold f;split <;> norm_num
  have hsum : stripSum Q l r f = ∑ i ∈ I, portion l r (Q.rect i).x₀ (Q.rect i).x₁ := by
    rw [stripSum,← inter_eq_right.mpr (subset_univ I),← filter_mem_eq_inter,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · simp [f,hi,hv i hi]
    simp [f,hi]
  calc
    _ ≤ ∑ j, if mark j then wt j else 0 := mul_le_of_le_one_left
      (sum_nonneg fun i _ => by split;exact hw i;exact le_rfl) hu
    _ ≤ ∑ j, wt j * ∑ i ∈ active Q (t j), f i := by
      refine sum_le_sum fun j _ => ?_
      split
      · rename_i h
        obtain ⟨i,hi,ha⟩ := hm _ h
        have h1 := single_le_sum (f := f) (fun i _ => hp i) ha
        rw [show f i = 1 from ite_eq_left hi] at h1
        exact le_mul_of_one_le_right (hw j) h1
      exact mul_nonneg (hw j) (sum_nonneg fun i _ => hp i)
    _ = ∑ i ∈ I, portion l r (Q.rect i).x₀ (Q.rect i).x₁ := (hs f).trans hsum
    _ ≤ _ := arc_budget Q I y hlr v he hc

end SquareRootLimitPolyominoSitePerimeter.Regular
