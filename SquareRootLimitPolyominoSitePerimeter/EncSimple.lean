/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.EncGeom

/-!
# Simplicity and the side lengths

Interpret the three incidence tests on the polygon variables, and the four
coordinate inequalities bounding the length of each side.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Enc
open QE Set
variable {u : ℕ → ℝ} {n : ℕ}

theorem holds_fin {φ : ℕ → Fm} :
    (Fm.conj ((List.range n).map φ)).Holds u ↔ ∀ i : Fin n, (φ i).Holds u := by
  rw [holds_range]
  exact ⟨fun h i => h i i.2, fun h i hi => h ⟨i,hi⟩⟩

theorem on_edge (i : Fin n) (p : ℝ × ℝ) :
    (onF n i).Holds (pt p u) ↔ p ∈ (plg n u).edgeSet ℝ i := by
  rw [holds_onF, edgeSet_plg]

theorem holds_ndF : (ndF n).Holds u ↔ (plg n u).HasNondegenerateEdges := by
  rw [ndF, holds_fin, Polygon.HasNondegenerateEdges]
  apply forall_congr'
  intro i
  rw [plg_rotate,plg_apply,ne_eq,Prod.ext_iff]
  simp [V]

theorem holds_csF : (csF n).Holds u ↔ ∀ i : Fin n,
    (plg n u).edgeSet ℝ i ∩ (plg n u).edgeSet ℝ (finRotate n i) = {plg n u (finRotate n i)} := by
  rw [csF, holds_fin]
  apply forall_congr'
  intro i
  rw [holds_allP, ← val_finRotate i]
  simp only [Fm.holds_imp,Fm.holds_and,Fm.holds_eq,ev_ptT1,ev_ptT2,ev_vtx1,ev_vtx2,
    on_edge,← Prod.ext_iff, ← plg_apply n u (finRotate n i)]
  constructor
  · intro h
    exact Subset.antisymm (fun p hp => h p hp)
      (singleton_subset_iff.mpr ⟨Num.right_mem_edgeSet _ _, Num.left_mem_edgeSet _ _⟩)
  · intro h p hp
    exact show p ∈ ({plg n u (finRotate n i)} : Set _) from h ▸
      (show p ∈ (plg n u).edgeSet ℝ i ∩ (plg n u).edgeSet ℝ (finRotate n i) from hp)

theorem holds_dsF : (dsF n).Holds u ↔ ∀ i j : Fin n, j ≠ i → j ≠ finRotate n i →
    i ≠ finRotate n j → Disjoint ((plg n u).edgeSet ℝ i) ((plg n u).edgeSet ℝ j) := by
  rw [dsF, holds_fin]
  apply forall_congr'
  intro i
  rw [holds_fin]
  apply forall_congr'
  intro j
  rw [← val_finRotate i, ← val_finRotate j]
  simp only [← Fin.ext_iff]
  split
  · rename_i h
    rw [holds_allP]
    simp only [Fm.holds_neg, Fm.holds_and, on_edge, disjoint_left,
      not_and]
    exact ⟨fun k _ _ _ => k, fun k => k h.1 h.2.1 h.2.2⟩
  · rename_i h
    exact iff_of_true (Fm.holds_tt u) fun a b c => (h ⟨a,b,c⟩).elim

/-- The actual length to store at index 8 in a block. -/
noncomputable def len (K : Polygon (ℝ × ℝ) n) (i : Fin n) : ℝ :=
  max |(K (finRotate n i)).1 - (K i).1| |(K (finRotate n i)).2 - (K i).2|

theorem holds_lenF : (lenF n).Holds u ↔ ∀ i : Fin n, len (plg n u) i ≤ u (10 * i + 8) := by
  rw [lenF, holds_fin]
  apply forall_congr'
  intro i
  rw [len, plg_rotate, plg_apply]
  simp [abs_le,V]
  grind

end SquareRootLimitPolyominoSitePerimeter.Enc
