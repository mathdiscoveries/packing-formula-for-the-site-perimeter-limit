/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Splice

/-!
# Simplicity after rejoining

Two simple arcs meeting only at their two common endpoints give
a simple polygon when traversed consecutively.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round
variable {v w : ℕ → ℝ × ℝ} {n m : ℕ}

theorem ordered_loop (hn : 3 ≤ n) (h : v n = v 0) (hne : ∀ i < n, v i ≠ v (i+1))
    (hc : ∀ i j, i < j → j < n → ∀ p, p ∈ segment ℝ (v i) (v (i+1)) →
      p ∈ segment ℝ (v j) (v (j+1)) →
      (j = i+1 ∧ p = v j) ∨ (i = 0 ∧ j+1 = n ∧ p = v 0)) :
    IsSimplePolygon (chainPoly v n) := by
  let K := chainPoly v n
  have edge (i : Fin n) : K.edgeSet ℝ i = segment ℝ (v i) (v (i.val+1)) := by
    rw [edgeSet_eq]
    exact congrArg (segment ℝ (v i)) (chain_next h i)
  have next (i j : Fin n) : j = finRotate n i ↔
      j.val = i.val+1 ∨ (j.val = 0 ∧ i.val+1 = n) := by
    obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    rw [Fin.ext_iff,coe_finRotate]
    simp only [Fin.ext_iff,Fin.val_last]
    split <;> omega
  have cross (i j : Fin n) (hij : i < j) (p)
      (hi : p ∈ K.edgeSet ℝ i) (hj : p ∈ K.edgeSet ℝ j) :
      (j = finRotate n i ∧ p = K j) ∨ (i = finRotate n j ∧ p = K i) := by
    rw [edge] at hi hj
    rcases hc _ _ hij j.isLt p hi hj with ⟨h1,h2⟩|⟨h1,h2,h3⟩
    · exact Or.inl ⟨(next i j).mpr (Or.inl h1),h2⟩
    · right
      refine ⟨(next j i).mpr (Or.inr ⟨h1,h2⟩),?_⟩
      change p = v i
      rwa [h1]
  have meet (i j : Fin n) (hij : j ≠ i) (p)
      (hi : p ∈ K.edgeSet ℝ i) (hj : p ∈ K.edgeSet ℝ j) :
      (j = finRotate n i ∧ p = K j) ∨ (i = finRotate n j ∧ p = K i) := by
    rcases lt_or_gt_of_ne hij with h1|h1
    · exact (cross j i h1 p hj hi).symm
    exact cross i j h1 p hi hj
  refine ⟨hn,?_,?_,?_⟩
  · intro i
    change v i ≠ v (finRotate n i : Fin n)
    rw [chain_next h]
    exact hne _ i.isLt
  · intro i
    have hi : finRotate n i ≠ i := fun e =>
      Trace.finRotate_finRotate_ne hn i (by rw [e,e])
    refine Subset.antisymm ?_ ?_
    · rintro p ⟨h1,h2⟩
      exact ((meet _ _ hi p h1 h2).resolve_right
        (fun e => Trace.finRotate_finRotate_ne hn i e.1.symm)).2
    · rintro _ rfl
      exact ⟨right_mem_edgeSet _ _,left_mem_edgeSet _ _⟩
  · intro i j he h1 h2
    exact Set.disjoint_left.mpr fun p hi hj =>
      (meet i j he p hi hj).elim (fun e => h1 e.1) (fun e => h2 e.1)

theorem splice_simple (hv : Arc v n) (hw : Arc w m) (hn : 3 ≤ n+m)
    (h : v n = w 0) (e : w m = v 0)
    (hs : ∀ p, OnChain v n p → OnChain w m p → p = v 0 ∨ p = v n) :
    IsSimplePolygon (chainPoly (splice v w n) (n+m)) := by
  apply ordered_loop hn (splice_loop h e)
  · intro i hi
    by_cases hi' : i < n
    · rw [splice_left h hi'.le,splice_left h hi']
      exact hv.ne _ hi'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi')
    rw [add_assoc,splice_right,splice_right]
    exact hw.ne _ (by omega)
  intro i j hij hj p hi' hj'
  by_cases hjn : j < n
  · rw [splice_left h (hij.trans hjn).le,splice_left h (hij.trans hjn)] at hi'
    rw [splice_left h hjn.le,splice_left h hjn] at hj'
    rw [splice_left h hjn.le]
    exact Or.inl (hv.meet _ _ hij hjn p hi' hj')
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hjn)
  rw [add_assoc,splice_right,splice_right] at hj'
  rw [splice_right,splice_left h (Nat.zero_le _)]
  by_cases hin : i < n
  · rw [splice_left h hin.le,splice_left h hin] at hi'
    rcases hs p ⟨i,hin,hi'⟩ ⟨j,by omega,hj'⟩ with rfl|rfl
    · right
      have h1 := hv.first hin hi'
      have h2 := hw.last (show j < m by omega) (by rwa [e])
      exact ⟨h1,by omega,rfl⟩
    · left
      have h1 := hv.last hin hi'
      have h2 := hw.first (show j < m by omega) (by rwa [← h])
      exact ⟨by omega,by rw [h2,h]⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hin)
  rw [add_assoc,splice_right,splice_right] at hi'
  obtain ⟨h1,h2⟩ := hw.meet i j (by omega) (by omega) p hi' hj'
  exact Or.inl ⟨by omega,h2⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
