/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.PaidGrid

/-!
# Combining stationary and moved rectangles

Join the two index sets by disjoint union. The summation identity
applies to costs, areas, and counts in each of the four classes.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {a k : ℕ} {Q : Packing a k} {d l r : ℝ}

open scoped Classical in
/-- Old indices that do not require a new transverse position. -/
noncomputable def fixed (Q : Packing a k) := univ.filter fun i => stays (Q.rect i)

theorem Band.join (T : Band Q d l r) {S : Fin k → MarkedRectangle}
    (hs : ∀ i, Kept Q.polygon d (Q.rect i) (S i)) :
    ∃ (m : ℕ) (R : Packing a m), R.polygon = Q.polygon ∧
      ∀ {M : Type} [AddCommMonoid M] (f : MarkedRectangle → M),
      ∑ i, f (R.rect i) = (∑ i ∈ fixed Q, f (S i)) + ∑ j, f (T.box j) := by
  classical
  let I := ↥(fixed Q) ⊕ T.ι
  let g : I → MarkedRectangle := Sum.elim (fun i => S i) T.box
  have inside (i : I) : (g i).carrier ⊆ polygonDisk Q.polygon := by
    cases i with
    | inl i => exact (hs i).sub.trans (Q.inside _)
    | inr i => exact T.inside i
  have sep (i j : I) (h : i ≠ j) : Disjoint (g i).inner (g j).inner := by
    rcases i with i|i <;> rcases j with j|j
    · exact (Q.disjoint i j (fun e => h (congrArg Sum.inl (Subtype.ext e)))).mono
        (hs i).inner (hs j).inner
    · exact (T.avoid j i (mem_filter.mp i.property).2 _ (hs i)).symm
    · exact T.avoid i j (mem_filter.mp j.property).2 _ (hs j)
    · exact T.disj i j (fun e => h (congrArg Sum.inr e))
  have port (i : I) : (g i).free = true → (g i).HasEndIn (Q.polygon.boundary ℝ) := by
    rcases i with i|i
    · exact (hs i).port
    · exact fun he => False.elim (Bool.false_ne_true ((T.paid i).symm.trans he))
  let e := (Fintype.equivFin I).symm
  let R : Packing a (Fintype.card I) :=
    ⟨Q.polygon,g ∘ e,Q.simple,fun i => inside _,fun i j h => sep _ _ (e.injective.ne h),fun i => port _⟩
  refine ⟨_,R,rfl,?_⟩
  intro M _ f
  rw [← sum_coe_sort (fixed Q)]
  exact (Equiv.sum_comp e (fun i => f (g i))).trans (Fintype.sum_sum_type (fun i => f (g i)))

theorem paidSum_full (Q : Packing a k) (h : ∀ i, l ≤ (Q.rect i).x₀ ∧ (Q.rect i).x₁ ≤ r)
    (f : Fin k → ℝ) :
    paidSum Q l r f = ∑ i ∈ univ \ fixed Q, (Q.rect i).width * f i := by
  classical
  rw [show univ \ fixed Q = univ.filter (fun i => ¬stays (Q.rect i)) by
    ext; simp [fixed],sum_filter,paidSum,stripSum]
  refine sum_congr rfl fun i _ => ?_
  have hp : portion l r (Q.rect i).x₀ (Q.rect i).x₁ = (Q.rect i).x₁ - (Q.rect i).x₀ := by
    have := (Q.rect i).hx
    obtain ⟨h1,h2⟩ := h i
    unfold portion
    rw [min_eq_right h2,min_eq_left (h1.trans this.le),max_eq_left h1,max_eq_right this.le]
  cases hv : (Q.rect i).vertical <;> cases hf : (Q.rect i).free <;>
    simp [hp,MarkedRectangle.width,stays,hv,hf]

theorem tally_sum (Q : Packing a k) (v f : Bool) :
    Q.tally v f = ∑ i, if (Q.rect i).vertical = v ∧ (Q.rect i).free = f then (1:ℕ) else 0 := by
  rw [← sum_filter];simp [Packing.tally]

end SquareRootLimitPolyominoSitePerimeter.Regular
