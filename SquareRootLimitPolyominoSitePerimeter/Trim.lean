/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Sides

/-!
# Preliminary trimming

Bound all transverse widths, then use this bound to discard rectangles
of small longitudinal length. This estimate is independent of the
number of rectangles or sides.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter
open Num Finset

/-- Dimension along the chosen axis. -/
def MarkedRectangle.long (r : MarkedRectangle) : ℝ :=
  if r.vertical then r.y₁-r.y₀ else r.x₁-r.x₀

theorem MarkedRectangle.area_eq (r : MarkedRectangle) : r.area = r.long * r.width := by
  unfold MarkedRectangle.area MarkedRectangle.long MarkedRectangle.width
  split <;> ring

theorem Packing.width_le {a k : ℕ} (Q : Packing a k) :
    ∑ i, (Q.rect i).width ≤ 2*Q.cost := by
  have h1 := sum_free_vertical Q
  have h2 := sum_free_horizontal Q

  have hT : ∑ i, (Q.rect i).width =
      (∑ i, (if (Q.rect i).free = true ∧ (Q.rect i).vertical = true then
        (Q.rect i).x₁ - (Q.rect i).x₀ else 0) +
      ∑ i, (if (Q.rect i).free = true ∧ ¬ (Q.rect i).vertical = true then
        (Q.rect i).y₁ - (Q.rect i).y₀ else 0)) + Q.paidWidth := by
    rw [Packing.paidWidth, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold MarkedRectangle.width
    by_cases hf : (Q.rect i).free = true <;> by_cases hv : (Q.rect i).vertical = true <;> simp [hf, hv]
  have h3 : (∑ e, if (Q.polygon e).2 = (Q.polygon (finRotate a e)).2 then
      |(Q.polygon (finRotate a e)).1 - (Q.polygon e).1| else 0) +
      (∑ e, if (Q.polygon e).1 = (Q.polygon (finRotate a e)).1 then
      |(Q.polygon (finRotate a e)).2 - (Q.polygon e).2| else 0) ≤ polygonLength Q.polygon := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split_ifs with h g g
    · rw [h,g,sub_self,sub_self,abs_zero,add_zero,max_self]
    · rw [add_zero]; exact le_max_left ..
    · rw [zero_add]; exact le_max_right ..
    · rw [add_zero]; exact (abs_nonneg _).trans (le_max_left ..)
  rw [hT,Packing.cost]
  linarith [polygonLength_nonneg Q.polygon]

/-- Number of rectangles whose longitudinal axis is vertical when b is true,
horizontal otherwise. -/
def Packing.countDir {a k : ℕ} (Q : Packing a k) (b : Bool) :=
  (univ.filter fun i => (Q.rect i).vertical = b).card

/-- The number of rectangles with the specified axis and mark. -/
def Packing.tally {a k : ℕ} (Q : Packing a k) (v f : Bool) :=
  (univ.filter fun i => (Q.rect i).vertical = v ∧ (Q.rect i).free = f).card

/-- Retain a subfamily of rectangles without changing the polygon or the marks. -/
theorem Packing.subfamily_dir {a k : ℕ} (Q : Packing a k) (I : Finset (Fin k)) :
    ∃ R : Packing a I.card, R.polygon = Q.polygon ∧ R.cost ≤ Q.cost ∧
      R.area = ∑ i ∈ I, (Q.rect i).area ∧ (∀ i, ∃ j ∈ I, R.rect i = Q.rect j) ∧
      (∀ b, R.countDir b ≤ Q.countDir b) ∧ (∀ b f, R.tally b f ≤ Q.tally b f) := by
  let e := I.equivFin.symm
  let R : Packing a I.card := ⟨Q.polygon,fun i => Q.rect (e i),Q.simple,
    fun i => Q.inside _,fun i j hij => Q.disjoint _ _ (fun h => hij (e.injective (Subtype.ext h))),
    fun i => Q.freeEnd _⟩
  have s (f : Fin k → ℝ) : ∑ i, f (e i) = ∑ i ∈ I, f i := by
    rw [← sum_coe_sort I]
    exact Equiv.sum_comp e (fun j => f j)
  refine ⟨R,rfl,?_,s (fun i => (Q.rect i).area),fun i => ⟨_,(e i).property,rfl⟩,?_,?_⟩
  have hw : R.paidWidth ≤ Q.paidWidth := by
    let w (i : Fin k) := if (Q.rect i).free then (0:ℝ) else (Q.rect i).width
    change ∑ i, w (e i) ≤ ∑ i, w i
    rw [s]
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro i _ _
    unfold w
    split
    · exact le_rfl
    exact (Q.rect i).width_pos.le
  exact add_le_add le_rfl (by linarith)
  · intro b
    unfold countDir
    apply Finset.card_le_card_of_injOn (fun i => (e i).val)
    · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro i _ j _ hij; exact e.injective (Subtype.ext hij)
  · intro b f
    unfold tally
    apply Finset.card_le_card_of_injOn (fun i => (e i).val)
    · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro i _ j _ hij; exact e.injective (Subtype.ext hij)

theorem Packing.trim_dir {a k : ℕ} (Q : Packing a k) (hQ : Q.cost ≤ 1)
    {δ : ℝ} (hd : 0 ≤ δ) :
    ∃ (l : ℕ) (R : Packing a l), R.cost ≤ 1 ∧ Q.area ≤ R.area + 2*δ ∧
      R.countDir false ≤ Q.countDir false ∧ (∀ b f, R.tally b f ≤ Q.tally b f) ∧ ∀ i, δ ≤ (R.rect i).long := by
  classical
  let I := univ.filter fun i => δ ≤ (Q.rect i).long
  obtain ⟨R,_,hc,ha,he,hv,hf⟩ := Q.subfamily_dir I
  refine ⟨I.card,R,hc.trans hQ,?_,hv false,hf,?_⟩
  · have h1 : ∑ i ∈ univ \ I, (Q.rect i).area ≤ 2*δ := by
      calc
        _ ≤ ∑ i ∈ univ \ I, δ * (Q.rect i).width := by
          refine sum_le_sum fun i hi => ?_
          have hu : (Q.rect i).long < δ := by simpa [I] using (mem_sdiff.mp hi).2
          rw [MarkedRectangle.area_eq]
          exact mul_le_mul_of_nonneg_right hu.le (Q.rect i).width_pos.le
        _ ≤ ∑ i, δ * (Q.rect i).width := sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun i _ _ => mul_nonneg hd (Q.rect i).width_pos.le)
        _ ≤ _ := by
          rw [← mul_sum,mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith [Q.width_le]) hd
    rw [ha,Packing.area,← sum_sdiff (subset_univ I),add_comm]
    exact add_le_add le_rfl h1
  · intro i
    obtain ⟨j,hj,h⟩ := he i
    rw [h]; exact (mem_filter.mp hj).2

end SquareRootLimitPolyominoSitePerimeter
