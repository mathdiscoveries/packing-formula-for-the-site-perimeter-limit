/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Batch

/-!
# The full family of columns on the transverse mesh

Use all representatives of a good strip. Leave every slot of
a discarded strip empty, retaining the positions so that an arc
can traverse the strip even when it has no demand there.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {a k n g m : ℕ} {Q : Packing a k} {x : ℕ → ℝ}

noncomputable section

/-- Common set of layouts for every strip of the partition. -/
structure Survey (Q : Packing a k) (n g m : ℕ) (x : ℕ → ℝ) where
  inc : ∀ i < m, x i < x (i+1)
  good : Fin m → Bool
  mark : Fin m → Fin g → ℝ → Bool
  data : ∀ i : Fin m, Batch Q n (mark i) (x i) (x (i.val+1)) (1-1/n)

namespace Survey
variable (B : Survey Q n g m x)

/-- Index of a slot in the common partition. -/
abbrev Index := Σ i, Fin (B.data i).m

theorem bounds (i : B.Index) :
    x i.1 ≤ (B.data i.1).x i.2 ∧ (B.data i.1).x (i.2.val+1) ≤ x (i.1.val+1) := by
  let T := B.data i.1
  have h := fun j hj => (T.inc j hj).le
  have hi := i.2.isLt
  refine ⟨T.first.ge.trans ?_,(ordered_disjoint h (Nat.lt_succ_of_lt hi) le_rfl).trans_eq T.last⟩
  rcases Nat.eq_zero_or_pos i.2.val with he|he
  · rw [he]
  exact (h 0 (by omega)).trans (ordered_disjoint h he (hi.le.trans (Nat.le_succ _)))

theorem sep {i j : B.Index} (hne : i ≠ j) :
    (B.data i.1).x (i.2.val+1) ≤ (B.data j.1).x j.2 ∨
    (B.data j.1).x (j.2.val+1) ≤ (B.data i.1).x i.2 := by
  have h := fun j hj => (B.inc j hj).le
  rcases lt_trichotomy i.1 j.1 with e|e|e
  · exact Or.inl ((B.bounds i).2.trans ((ordered_disjoint h e j.1.isLt.le).trans (B.bounds j).1))
  · obtain ⟨i,u⟩ := i
    obtain ⟨j,v⟩ := j
    change i = j at e
    subst j
    have he : u ≠ v := fun he => hne (congrArg (Sigma.mk i) he)
    have hx := fun j hj => ((B.data i).inc j hj).le
    rcases lt_or_gt_of_ne he with ht|ht
    · exact Or.inl (ordered_disjoint hx ht (v.isLt.le.trans (Nat.le_succ _)))
    exact Or.inr (ordered_disjoint hx ht (u.isLt.le.trans (Nat.le_succ _)))
  exact Or.inr ((B.bounds j).2.trans ((ordered_disjoint h e i.1.isLt.le).trans (B.bounds i).1))

/-- The selected vertical families of this survey. -/
def columns : Columns Q where
  ι := B.Index
  fin := inferInstance
  l i := (B.data i.1).x i.2
  r i := (B.data i.1).x (i.2.val+1)
  z i := (B.data i.1).z i.2
  pick i := if B.good i.1 then active Q ((B.data i.1).z i.2) else ∅
  pos i := (B.data i.1).inc _ (Nat.lt_succ_of_lt i.2.isLt)
  sep i j h := by
    apply Set.disjoint_left.mpr
    intro t ht ht'
    rcases B.sep h with e|e
    · exact ht'.1.not_ge (ht.2.le.trans e)
    exact ht.1.not_ge (ht'.2.le.trans e)
  source i := by split;exact Subset.rfl;exact empty_subset _

theorem card : Fintype.card B.columns.ι ≤ m*((n+1)*2^g) := by
  change Fintype.card B.Index ≤ _
  unfold Index;rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simpa using (sum_le_sum (s := univ) fun i _ => (B.data i).count)

/-- Transverse contribution from one strip. -/
def contribution (i : Fin m) (f : Fin k → ℝ) :=
  if B.good i then
    ∑ j ∈ range (B.data i).m, ((B.data i).x (j+1)-(B.data i).x j) *
      ∑ u ∈ active Q ((B.data i).z j), f u
  else 0

theorem sum (f : Fin k → ℝ) : B.columns.total f = ∑ i, B.contribution i f := by
  rw [Columns.total]
  change (∑ i : Σ j, Fin (B.data j).m, ((B.data i.1).x (i.2.val+1)-(B.data i.1).x i.2) *
    ∑ u ∈ (if B.good i.1 then active Q ((B.data i.1).z i.2) else ∅), f u) = _
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  cases he : B.good i
  · simp [contribution,he]
  simp only [contribution,he,ite_true]
  rw [← Fin.sum_univ_eq_sum_range]

end Survey
end
end SquareRootLimitPolyominoSitePerimeter.Regular
