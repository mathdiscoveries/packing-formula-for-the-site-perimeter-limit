/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Param

/-!
# Redistributing a vertical displacement among gaps

Across a list of consecutive subintervals, reserve some intervals for
flat boundary ends. Use a common slope on the remaining intervals.
The length of the resulting path is bounded by the original length
whenever the reserved width fits within the old horizontal steps.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
noncomputable section

/-- Available horizontal increments on a mesh, vanishing on marked intervals. -/
def gapWidth (x : ℕ → ℝ) (p : ℕ → Bool) (i : ℕ) : ℝ :=
  if p i then 0 else x (i+1) - x i

/-- Total reserved width. -/
def reserved (x : ℕ → ℝ) (p : ℕ → Bool) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, if p i then x (i+1) - x i else 0

theorem gapWidth_sum (x : ℕ → ℝ) (p : ℕ → Bool) (n : ℕ) :
    (∑ i ∈ range n, gapWidth x p i) = x n - x 0 - reserved x p n := by
  rw [eq_sub_iff_add_eq, reserved, ← sum_add_distrib, ← sum_range_sub x n]
  exact sum_congr rfl fun i _ => by unfold gapWidth; split <;> ring

/-- The length of a path is at least its horizontal displacement, and at least the total length of its
horizontal steps plus the absolute value of its vertical displacement. -/
theorem old_length (v : ℕ → ℝ × ℝ) (n : ℕ) :
    max ((v n).1 - (v 0).1)
      ((∑ i ∈ range n, if (v i).2 = (v (i+1)).2 then dist (v i) (v (i+1)) else 0) +
        |(v n).2 - (v 0).2|) ≤ time v n := by
  refine max_le ?_ ?_
  · rw [← sum_range_sub (fun i => (v i).1) n]
    refine sum_le_sum fun i _ => ?_
    rw [dist_comm,Prod.dist_eq,Real.dist_eq]
    exact (le_abs_self _).trans (le_max_left _ _)
  · rw [← sum_range_sub (fun i => (v i).2) n]
    refine (add_le_add le_rfl (abs_sum_le_sum_abs ..)).trans ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split
    · rename_i e; rw [e,sub_self,abs_zero,add_zero]
    rw [zero_add,dist_comm,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact le_max_right ..

theorem replacement {n : ℕ} (x : ℕ → ℝ) (p : ℕ → Bool)
    (hx : ∀ i < n, x i ≤ x (i+1))
    (hg : reserved x p n < x n - x 0) (a b : ℝ) :
    ∃ v : ℕ → ℝ × ℝ, v 0 = (x 0,a) ∧ v n = (x n,b) ∧
      (∀ i ≤ n, (v i).1 = x i ∧ (v i).2 ∈ Set.uIcc a b) ∧
      (∀ i < n, p i = true → (v i).2 = (v (i+1)).2) ∧
      time v n = max (x n - x 0) (reserved x p n + |b-a|) := by
  let d := x n - x 0 - reserved x p n
  have hd : 0 < d := sub_pos.mpr hg
  let s := (b-a)/d
  let y := fun j => ∑ i ∈ range j, gapWidth x p i
  have hy : y n = d := gapWidth_sum ..
  have h0 (i) (hi : i < n) : 0 ≤ gapWidth x p i := by
    unfold gapWidth;split
    · exact le_rfl
    exact sub_nonneg.mpr (hx i hi)
  have hi (i) (e : i ≤ n) : 0 ≤ y i ∧ y i ≤ d := by
    refine ⟨sum_nonneg fun j hj => h0 j ((mem_range.mp hj).trans_le e),?_⟩
    rw [← hy]
    exact sum_le_sum_of_subset_of_nonneg (range_mono e) (fun j hj _ => h0 j (mem_range.mp hj))
  let v := fun i => (x i,a + s*y i)
  have e (i) : y (i+1) = y i + gapWidth x p i := sum_range_succ _ _
  refine ⟨v,by simp [v,y],by simp [v,hy,s,hd.ne'],?_,?_,?_⟩
  · intro i h
    refine ⟨rfl,Set.mem_uIcc.mpr ?_⟩
    have h1 : b = a+s*d := by unfold s;field_simp;ring
    change a ≤ a+s*y i ∧ a+s*y i ≤ b ∨ b ≤ a+s*y i ∧ a+s*y i ≤ a
    rcases le_total 0 s with he|he
    · left;constructor <;> linarith [mul_nonneg he (hi i h).1,mul_le_mul_of_nonneg_left (hi i h).2 he]
    right;constructor <;> linarith [mul_nonpos_of_nonpos_of_nonneg he (hi i h).1,
      mul_le_mul_of_nonpos_left (hi i h).2 he]
  · intro i _ hp
    simp [v,e,gapWidth,hp]
  have cost (i) (h : i < n) : dist (v i) (v (i+1)) =
      (if p i then x (i+1) - x i else 0) + max 1 |s| * gapWidth x p i := by
    have h1 := sub_nonneg.mpr (hx i h)
    rw [dist_comm,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    change max |x (i+1) - x i| |a + s * y (i+1) - (a + s*y i)| = _
    rw [abs_of_nonneg h1, show a + s * y (i+1) - (a + s*y i) = s*gapWidth x p i by rw [e];ring,
      abs_mul,abs_of_nonneg (h0 i h)]
    unfold gapWidth
    split
    · simp [h1]
    · rw [max_mul_of_nonneg _ _ h1,one_mul,zero_add]
  calc
    _ = reserved x p n + max 1 |s| * d := by
      rw [← hy,reserved, time]
      unfold y
      rw [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i hi => cost i (mem_range.mp hi)
    _ = _ := by
      rw [max_mul_of_nonneg _ _ hd.le,one_mul,add_max,show |s| * d = |b-a| by
        rw [show s = (b-a)/d from rfl,abs_div,abs_of_pos hd,div_mul_cancel₀ _ hd.ne']]
      unfold d
      congr 1;ring

end
end SquareRootLimitPolyominoSitePerimeter.Regular
