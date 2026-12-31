/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Axes

/-!
# Choosing representatives for equal demands

A pattern records a set of free-end groups and a paid count. Among
positions with the same pattern take one of greatest total length.
This preserves all width demands and cannot lower the weighted
total length before the common contraction.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {ι β : Type} [Fintype ι] [Fintype β]

omit [Fintype β] in
theorem representatives [Nonempty ι] (p : ι → β) (v : ι → ℝ) :
    ∃ r : β → ι, ∀ i, p (r (p i)) = p i ∧ v i ≤ v (r (p i)) := by
  classical
  have aux : ∀ b, ∃ j, ∀ i, p i = b → p j = b ∧ v i ≤ v j := by
    intro b
    by_cases h : ∃ i, p i = b
    · obtain ⟨i,hi⟩ := h
      obtain ⟨j,hj,hm⟩ := (univ.filter fun l => p l = b).exists_max_image v ⟨i,by simp [hi]⟩
      exact ⟨j,fun l hl => ⟨(mem_filter.mp hj).2,hm l (by simp [hl])⟩⟩
    exact ⟨Classical.arbitrary ι,fun i hi => False.elim (h ⟨i,hi⟩)⟩
  choose r hr using aux
  exact ⟨r,fun i => hr (p i) i rfl⟩

theorem profiles [Nonempty ι] [Nonempty β] (p : ι → β) (w v : ι → ℝ) {a b c : ℝ}
    (hab : a < b) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = b-a)
    (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ (x : ℕ → ℝ) (j : ℕ → ι) (label : ℕ → β),
      Layout p w a b c (Fintype.card β) x label ∧
      (∀ i < Fintype.card β, x i < x (i+1) → p (j i) = label i) ∧
      c * ∑ i, w i * v i ≤
        ∑ i ∈ range (Fintype.card β), (x (i+1) - x i) * v (j i) := by
  classical
  obtain ⟨r,hr⟩ := representatives p v
  obtain ⟨x,label,h⟩ := layout p w hab hw hs hc hc'
  let j := fun i => r (label i)
  have e (i) (hi : i < Fintype.card β) (h' : x i < x (i+1)) : p (j i) = label i := by
    obtain ⟨k,hk⟩ := h.member i hi h'
    unfold j; rw [← hk];exact (hr k).1
  refine ⟨x,j,label,h,e,?_⟩
  apply le_trans _ (h.account (fun x => v (r x))).symm.le
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i).2 (hw i)) hc

/-- Demand for one transverse position. The first entry is the paid
count. The second records the groups whose ports are used. -/
abbrev Demand (n g : ℕ) := Fin (n+1) × Finset (Fin g)

theorem demand_card (n g : ℕ) : Fintype.card (Demand n g) = (n+1)*2^g := by
  simp [Demand]

theorem Layout.paid {n g m : ℕ} {p : ι → Demand n g} {w : ι → ℝ} {a b c : ℝ}
    {x : ℕ → ℝ} {label : ℕ → Demand n g} (h : Layout p w a b c m x label) :
    ∑ i ∈ range m, (x (i+1) - x i) * ((label i).1.val:ℝ) =
      c * ∑ j, w j * ((p j).1.val:ℝ) :=
  h.account (fun b => b.1.val)

theorem Layout.contact {n g m : ℕ} {p : ι → Demand n g} {w : ι → ℝ} {a b c : ℝ}
    {x : ℕ → ℝ} {label : ℕ → Demand n g} (h : Layout p w a b c m x label)
    (k : Fin g) (u v : ℝ) :
    ∃ z : ℕ → ℝ × ℝ, z 0 = (a,u) ∧ z (m+1) = (b,v) ∧
      (∀ i ≤ m+1, (z i).1 = x i ∧ (z i).2 ∈ Set.uIcc u v) ∧
      (∀ i < m, k ∈ (label i).2 → (z i).2 = (z (i+1)).2) ∧
      time z (m+1) = max (b-a) (c * (∑ j, if k ∈ (p j).2 then w j else 0) + |v-u|) := by
  simpa using h.place (fun b => decide (k ∈ b.2)) u v

end SquareRootLimitPolyominoSitePerimeter.Regular
