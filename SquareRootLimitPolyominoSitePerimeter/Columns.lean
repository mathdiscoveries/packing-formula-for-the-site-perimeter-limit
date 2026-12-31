/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.EndClear

/-!
# Columns of representative fibers

In one column, copy several vertical rectangles active on one
original line. The new vertical intervals can be shorter. They
are automatically disjoint, and columns with disjoint open
transverse intervals do not interfere with one another.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {a b k : ℕ} {Q : Packing a k} {P : Polygon (ℝ × ℝ) b}

/-- The horizontal rectangles of a packing. -/
def horizontal (Q : Packing a k) := univ.filter fun i => (Q.rect i).vertical = false

/-- The vertical rectangles of a packing. -/
def vertical (Q : Packing a k) := univ.filter fun i => (Q.rect i).vertical = true

/-- Cost contribution before the factor one half. -/
def paid (R : MarkedRectangle) : ℝ := if R.free then 0 else R.width

/-- A finite collection of columns. A positive-width column can have
no selected rectangles. -/
structure Columns (Q : Packing a k) where
  ι : Type
  fin : Fintype ι
  l : ι → ℝ
  r : ι → ℝ
  z : ι → ℝ
  pick : ι → Finset (Fin k)
  pos : ∀ j, l j < r j
  sep : ∀ i j, i ≠ j → Disjoint (Set.Ioo (l i) (r i)) (Set.Ioo (l j) (r j))
  source : ∀ j, pick j ⊆ active Q (z j)

attribute [instance] Columns.fin

namespace Columns
variable (C : Columns Q)

/-- Index of a selected fiber. -/
abbrev Idx := Σ j : C.ι, ↥(C.pick j)

/-- An additive statistic of the fibers in the columns. -/
noncomputable def total (f : Fin k → ℝ) :=
  ∑ j, (C.r j-C.l j) * ∑ i ∈ C.pick j, f i

/-- Conditions on one new rectangle in a column. -/
structure CopyAt (P : Polygon (ℝ × ℝ) b) (S : Fin k → MarkedRectangle)
    (d : ℝ) (i : C.Idx) (R : MarkedRectangle) : Prop where
  vert : R.vertical = true
  mark : R.free = (Q.rect i.2).free
  left : R.x₀ = C.l i.1
  right : R.x₁ = C.r i.1
  low : (Q.rect i.2).y₀ ≤ R.y₀
  high : R.y₁ ≤ (Q.rect i.2).y₁
  long : (Q.rect i.2).long - d ≤ R.long
  inside : R.carrier ⊆ polygonDisk P
  port : R.free = true → R.HasEndIn (P.boundary ℝ)
  away : ∀ j ∈ horizontal Q, Disjoint R.inner (S j).inner

theorem count (n : ℕ) (hn : 0 < n) (hQ : Q.cost ≤ 1)
    (hl : ∀ i, 10/(n:ℝ) ≤ (Q.rect i).long) :
    Fintype.card C.Idx ≤ Fintype.card C.ι * n := by
  unfold Idx;rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : C.ι, n := by
      refine sum_le_sum fun j _ => ?_
      rw [Fintype.card_coe]
      have := active_bound Q (C.z j) hQ hn hl
      exact (card_le_card (C.source j)).trans (by omega)
    _ = _ := by simp

theorem total_eq (f : Fin k → ℝ) :
    C.total f = ∑ i : C.Idx, (C.r i.1-C.l i.1) * f i.2 := by
  rw [total,Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_coe_sort (C.pick i),mul_sum]

variable {S : Fin k → MarkedRectangle} {d : ℝ} {R : C.Idx → MarkedRectangle}

theorem copied_disjoint (h : ∀ i, C.CopyAt P S d i (R i)) :
    ∀ i j, i ≠ j → Disjoint (R i).inner (R j).inner := by
  rintro ⟨i,u⟩ ⟨j,v⟩ hne
  apply Set.disjoint_left.mpr
  rintro ⟨x,y⟩ h1 h2
  by_cases hij : i = j
  · subst j
    have e : u.val ≠ v.val := fun he => hne (congrArg (Sigma.mk i) (Subtype.ext he))
    have hh (w : ↥(C.pick i)) (hw : (x,y) ∈ (R ⟨i,w⟩).inner) :
        (C.z i,y) ∈ (Q.rect w).inner :=
      ⟨(mem_filter.mp (C.source i w.property)).2.2,
        (h ⟨i,w⟩).low.trans_lt hw.2.1,hw.2.2.trans_le (h ⟨i,w⟩).high⟩
    exact Set.disjoint_left.mp (Q.disjoint _ _ e) (hh u h1) (hh v h2)
  have h₁ := h1.1
  have h₂ := h2.1
  rw [(h _).left,(h _).right] at h₁ h₂
  exact Set.disjoint_left.mp (C.sep i j hij) h₁ h₂

theorem copied_area (h : ∀ i, C.CopyAt P S d i (R i)) :
    C.total (fun j => (Q.rect j).long-d) ≤ ∑ i, (R i).area := by
  rw [total_eq]
  refine sum_le_sum fun i _ => ?_
  rw [MarkedRectangle.area_eq,mul_comm (R i).long,MarkedRectangle.width,
    ite_eq_left (h i).vert,(h i).left,(h i).right]
  exact mul_le_mul_of_nonneg_left (h i).long (sub_pos.mpr (C.pos _)).le

theorem copied_width (h : ∀ i, C.CopyAt P S d i (R i)) :
    ∑ i, paid (R i) = C.total (fun j => if (Q.rect j).free then 0 else 1) := by
  rw [total_eq]
  refine sum_congr rfl fun i _ => ?_
  simp [paid,(h i).mark,MarkedRectangle.width,(h i).vert,(h i).left,(h i).right]

end Columns
end SquareRootLimitPolyominoSitePerimeter.Regular
