/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Fine

/-!
# Signed horizontal crossings on a boundary segment

The threshold is included on the left and excluded on the right.
Different edges cannot both contain the same right neighbourhood.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Round
open Num Set
variable {n : ℕ} {K : Polygon (ℝ × ℝ) n} {v : ℕ → ℝ × ℝ} {κ : ℕ → ℕ}

noncomputable section

/-- Test for the right side of x. -/
def east (x : ℝ) (a : ℝ × ℝ) : ℤ := if x < a.1 then 1 else 0

/-- Signed contribution from horizontal edges at height y. -/
def mark (x y : ℝ) (a b : ℝ × ℝ) : ℤ :=
  if a.2 = y ∧ b.2 = y then east x b - east x a else 0

theorem of_mark {x y : ℝ} {a b : ℝ × ℝ} (h : mark x y a b ≠ 0) :
    a.2 = y ∧ b.2 = y ∧ ¬ (x < a.1 ↔ x < b.1) := by
  unfold mark east at h
  split_ifs at h <;> grind

theorem mark_segment {x y : ℝ} {a b : ℝ × ℝ} (h : mark x y a b ≠ 0) :
    ∃ z > x, ∀ t ∈ Icc x z, (t,y) ∈ segment ℝ a b := by
  obtain ⟨h1,h2,h3⟩ := of_mark h
  refine ⟨max a.1 b.1,by grind,fun t ht => ?_⟩
  have e : segment ℝ a b = (fun x => (x, y)) '' segment ℝ a.1 b.1 := by
    rw [Prod.image_mk_segment_left]
    congr 1 <;> exact Prod.ext rfl (by assumption)
  rw [e,segment_eq_uIcc]
  exact ⟨t,mem_uIcc.mpr (by simp only [mem_Icc] at ht; grind),rfl⟩

theorem mark_unique (hs : IsSimplePolygon K) {x y : ℝ} {i j : Fin n}
    (h : mark x y (K i) (K (finRotate n i)) ≠ 0)
    (g : mark x y (K j) (K (finRotate n j)) ≠ 0) : j = i := by
  obtain ⟨a,ha,he⟩ := mark_segment h
  obtain ⟨b,hb,hg⟩ := mark_segment g
  by_contra hn
  have aux (t : ℝ) (h1 : x ≤ t) (h2 : t ≤ min a b) :=
    edge_unique hs (i := i) (j := j) (p := (t,y))
      (by rw [edgeSet_eq]; exact he _ ⟨h1,(le_min_iff.mp h2).1⟩)
      (by rw [edgeSet_eq]; exact hg _ ⟨h1,(le_min_iff.mp h2).2⟩) hn
  have hh := lt_min ha hb
  obtain ⟨c,hc,hc'⟩ := exists_between hh
  have := aux x le_rfl hh.le
  have := aux c hc.le hc'.le
  have := aux _ hh.le le_rfl
  grind

theorem mark_total (hs : IsSimplePolygon K) {x y : ℝ}
    (hb : ∀ z : ℝ, |z-x| ≤ 2 → (z,y) ∈ K.boundary ℝ) :
    ∑ i, mark x y (K i) (K (finRotate n i)) ≠ 0 := by
  obtain ⟨i,h1,h2,h3⟩ := rightward (show x < x+1 by linarith) (K := K) (y := y)
    (fun z hz hz' => hb z (by rw [abs_le]; constructor <;> linarith))
  have h : mark x y (K i) (K (finRotate n i)) ≠ 0 := by
    unfold mark east; split_ifs <;> grind
  rw [Finset.sum_eq_single i]
  · exact h
  · exact fun j _ hne => Classical.byContradiction fun hj => hne (mark_unique hs h hj)
  · simp

open Finset in
theorem split_sum {a : ℕ → ℤ} {κ : ℕ → ℕ} (h : Monotone κ) (n : ℕ) :
    ∑ j ∈ Finset.Ico (κ 0) (κ n), a j =
      ∑ i ∈ range n, ∑ j ∈ Finset.Ico (κ i) (κ (i+1)), a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,← ih,sum_Ico_consecutive _ (h (Nat.zero_le _)) (h (Nat.le_succ _))]

theorem Follows.mark_sum (h : Follows K v κ) (x y : ℝ) :
    ∑ j ∈ Finset.Ico 0 (κ n), mark x y (v j) (v (j+1)) =
    ∑ i, mark x y (K i) (K (finRotate n i)) := by
  rw [← h.zero, split_sum h.mono, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp (j) (hj : κ i ≤ j) (hj' : j ≤ κ (i.val+1)) :
      v j ∈ segment ℝ (K i) (K (finRotate n i)) := by
    rw [← edgeSet_eq]; exact h.points i j hj hj'
  by_cases hy : (K i).2 = y ∧ (K (finRotate n i)).2 = y
  · rw [mark,ite_eq_left hy,← h.right i,← h.left i,
      ← Finset.sum_Ico_sub (fun j => east x (v j)) (h.mono i.val.le_succ)]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hj
    have := segment_y (hp j h1 h2.le)
    have := segment_y (hp (j+1) (by omega) h2)
    rw [mark,ite_eq_left (by grind)]
  rw [mark,ite_eq_right hy]
  refine Finset.sum_eq_zero fun j hj => ?_
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hj
  by_contra hm
  obtain ⟨e1,e2,e3⟩ := of_mark hm
  have h4 := hp j h1 h2.le
  have h5 := hp (j+1) (by omega) h2
  have h6 := segment_y h4
  have e : (K i).2 ≠ (K (finRotate n i)).2 := by grind
  have := segment_height (x := (v j).1) (x' := (v (j+1)).1) (y := y) e
    (by rw [← e1]; exact h4) (by rw [← e2]; exact h5)
  grind

end
end SquareRootLimitPolyominoSitePerimeter.Round
