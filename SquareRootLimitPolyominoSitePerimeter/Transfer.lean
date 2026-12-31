/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Columns

/-!
# Forming the new packing

Use the original horizontal indices and the selected vertical
indices. The transverse length of each column weights its fiber
statistics. The estimates keep separate accounts for the two axes.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {a b k : ℕ} {Q : Packing a k} {P : Polygon (ℝ × ℝ) b} {d e : ℝ}
  {S : Fin k → MarkedRectangle}

/-- Hypotheses for the original horizontal family in the modified polygon. -/
structure Held (Q : Packing a k) (P : Polygon (ℝ × ℝ) b) (e : ℝ)
    (S : Fin k → MarkedRectangle) : Prop where
  kept : ∀ i ∈ horizontal Q, Kept Q.polygon e (Q.rect i) (S i)
  inside : ∀ i ∈ horizontal Q, (S i).carrier ⊆ polygonDisk P
  port : ∀ i ∈ horizontal Q, (S i).free = true → (S i).HasEndIn (P.boundary ℝ)

theorem Columns.join (C : Columns Q) (hp : IsSimplePolygon P) (h : Held Q P e S)
    (hc : ∀ i, ∃ R, C.CopyAt P S d i R) :
    ∃ (l : ℕ) (T : Packing b l), T.countDir true = Fintype.card C.Idx ∧
      T.countDir false = Q.countDir false ∧
      (∑ i ∈ horizontal Q, (S i).area) + C.total (fun j => (Q.rect j).long-d) ≤ T.area ∧
      T.cost = 2*polygonLength P + ((∑ i ∈ horizontal Q, paid (Q.rect i)) +
        C.total (fun j => if (Q.rect j).free then 0 else 1)) / 2 := by
  classical
  choose R hr using hc
  let I := ↥(horizontal Q) ⊕ C.Idx
  let f : I → MarkedRectangle := Sum.elim (fun i => S i) R
  have hi (i : I) : (f i).carrier ⊆ polygonDisk P := by
    rcases i with i|i
    · exact h.inside _ i.property
    exact (hr i).inside
  have hd (i j : I) (he : i ≠ j) : Disjoint (f i).inner (f j).inner := by
    rcases i with i|i <;> rcases j with j|j
    · exact (Q.disjoint i j (fun e => he (congrArg Sum.inl (Subtype.ext e)))).mono
        (h.kept _ i.property).inner (h.kept _ j.property).inner
    · exact ((hr j).away _ i.property).symm
    · exact (hr i).away _ j.property
    exact C.copied_disjoint hr i j (fun e => he (congrArg Sum.inr e))
  have hf (i : I) : (f i).free = true → (f i).HasEndIn (P.boundary ℝ) := by
    rcases i with i|i
    · exact h.port _ i.property
    exact (hr i).port
  let E := (Fintype.equivFin I).symm
  let T : Packing b (Fintype.card I) := ⟨P,f ∘ E,hp,fun i => hi _,
    fun i j he => hd _ _ (E.injective.ne he),fun i => hf _⟩
  have sum {M : Type} [AddCommMonoid M] (g : MarkedRectangle → M) :
      ∑ i, g (T.rect i) = (∑ i ∈ horizontal Q, g (S i)) + ∑ j, g (R j) := by
    rw [← sum_coe_sort (horizontal Q)]
    exact (Equiv.sum_comp E (fun i => g (f i))).trans (Fintype.sum_sum_type (fun i => g (f i)))
  have ht : T.countDir true = Fintype.card C.Idx := by
    have h1 : (∑ i ∈ horizontal Q, if (S i).vertical = true then (1:ℕ) else 0) = 0 := by
      exact sum_eq_zero fun i hi => ite_eq_right (by
        rw [(h.kept i hi).vert,(mem_filter.mp hi).2];decide)
    have h2 := sum (fun r => if r.vertical then (1:ℕ) else 0)
    simp only [h1,(fun i => (hr i).vert),ite_true,zero_add,sum_const,card_univ,smul_eq_mul,mul_one] at h2
    simpa [Packing.countDir,← sum_filter] using h2
  refine ⟨_,T,ht,?_,?_,?_⟩
  · have hh : Fintype.card I = Q.countDir false + Fintype.card C.Idx := by
      rw [show Fintype.card I = _ from Fintype.card_sum,Fintype.card_coe];rfl
    have h' := T.dir_total
    omega
  · rw [Packing.area,sum MarkedRectangle.area]
    exact add_le_add le_rfl (C.copied_area hr)
  · have he : (∑ i ∈ horizontal Q, paid (S i)) = ∑ i ∈ horizontal Q, paid (Q.rect i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [paid,paid,(h.kept _ hi).mark,(h.kept _ hi).width]
    change 2*polygonLength P + (∑ i, paid (T.rect i))/2 = _
    rw [sum,he,C.copied_width hr]

theorem axis_sum (Q : Packing a k) (f : Fin k → ℝ) :
    ∑ i, f i = ∑ i ∈ horizontal Q, f i + ∑ i ∈ vertical Q, f i := by
  rw [horizontal,vertical,sum_filter,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases (Q.rect i).vertical <;> simp

theorem Held.loss (h : Held Q P e S) (he : 0 ≤ e) (hQ : Q.cost ≤ 1) :
    ∑ i ∈ horizontal Q, (Q.rect i).area ≤ (∑ i ∈ horizontal Q, (S i).area) + 4*e := by
  have hw : ∑ i ∈ horizontal Q, (Q.rect i).width ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (Q.rect i).width_pos.le)).trans
      (Q.width_le.trans (by linarith))
  refine (sum_le_sum (s := horizontal Q) fun i hi => (h.kept i hi).area).trans ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add le_rfl (by nlinarith)

end SquareRootLimitPolyominoSitePerimeter.Regular
