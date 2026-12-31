/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Mesh

/-!
# Exact sampling on a transverse strip

The mesh formed from all vertical rectangle endpoints gives finitely
many lines with positive weights. The weighted sum of any statistic
additive over active rectangles equals its sum over the clipped
rectangle widths. Further cuts can eliminate exceptional coordinates.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {a k n : ℕ}

/-- Contribution of the vertical rectangles clipped to the given strip. -/
noncomputable def stripSum (Q : Packing a k) (l r : ℝ) (f : Fin k → ℝ) :=
  ∑ i, if (Q.rect i).vertical then
    portion l r (Q.rect i).x₀ (Q.rect i).x₁ * f i else 0

theorem sample_lines (Q : Packing a k) {l r : ℝ} (hlr : l < r) (D : Finset ℝ) :
    ∃ (m : ℕ) (t w : Fin m → ℝ), 0 < m ∧
      (∀ i, t i ∈ Set.Ioo l r ∧ t i ∉ D ∧ 0 < w i) ∧
      (∑ i, w i) = r-l ∧ ∀ f : Fin k → ℝ,
        ∑ j, w j * (∑ i ∈ active Q (t j), f i) = stripSum Q l r f := by
  let F := D ∪ (univ.image fun i => (Q.rect i).x₀) ∪ (univ.image fun i => (Q.rect i).x₁)
  obtain ⟨m,_,x,h⟩ := mesh F hlr
  let t := fun i : ℕ => (x i+x (i+1))/2
  let w := fun i : ℕ => x (i+1)-x i
  have hm : 0 < m := by
    have e := h.last
    by_contra! ht
    rw [show m = 0 by omega,h.first] at e
    exact hlr.ne e
  refine ⟨m,fun i => t i,fun i => w i,hm,?_,?_,?_⟩
  · intro i
    have e := h.inc _ _ i.val.lt_succ_self i.isLt
    have h1 : l ≤ x i := by
      rw [← h.first]
      rcases Nat.eq_zero_or_pos i.val with h0|h0
      · rw [h0]
      exact (h.inc _ _ h0 i.isLt.le).le
    have h2 : x (i.val+1) ≤ r := by
      rw [← h.last]
      rcases (show i.val+1 ≤ m from i.isLt).eq_or_lt with he|he
      · rw [he]
      exact (h.inc _ _ he le_rfl).le
    refine ⟨⟨by unfold t;linarith,by unfold t;linarith⟩,?_,sub_pos.mpr e⟩
    intro hi
    exact h.clear i i.isLt _ (mem_union_left _ (mem_union_left _ hi))
      ⟨by unfold t;linarith,by unfold t;linarith⟩
  · rw [Fin.sum_univ_eq_sum_range w,sum_range_sub x,h.first,h.last]
  intro f
  simp only [active,sum_filter,mul_sum]
  rw [sum_comm,stripSum]
  refine sum_congr rfl fun i _ => ?_
  cases hv : (Q.rect i).vertical
  · simp
  have h1 : (Q.rect i).x₀ ∈ F := mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
  have h2 : (Q.rect i).x₁ ∈ F := mem_union_right _ (mem_image_of_mem _ (mem_univ i))
  have he := h.integrate h1 h2 (Q.rect i).hx
  simp only [ite_true,true_and,← he, sum_mul,ite_mul,mul_ite,zero_mul,mul_zero]
  rw [← Fin.sum_univ_eq_sum_range]

theorem stripSum_add (Q : Packing a k) (l r s : ℝ) (f : Fin k → ℝ) :
    stripSum Q l r f + stripSum Q r s f = stripSum Q l s f := by
  rw [stripSum,stripSum,stripSum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold portion;split <;> ring

theorem profile_lines (Q : Packing a k) {l r : ℝ} (hlr : l < r) (D : Finset ℝ)
    {β : Type} [Fintype β] [Nonempty β] (p : ℝ → β)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ (m : ℕ) (t w : Fin m → ℝ) (x z : ℕ → ℝ) (label : ℕ → β),
      (∀ i, t i ∈ Set.Ioo l r ∧ t i ∉ D ∧ 0 < w i) ∧
      (∀ f : Fin k → ℝ, ∑ j, w j * (∑ i ∈ active Q (t j), f i) = stripSum Q l r f) ∧
      Layout (fun j => p (t j)) w l r c (Fintype.card β) x label ∧
      (∀ i < Fintype.card β, x i < x (i+1) →
        z i ∈ Set.Ioo l r ∧ z i ∉ D ∧ p (z i) = label i) ∧
      c * stripSum Q l r (fun i => (Q.rect i).long) ≤
        ∑ i ∈ range (Fintype.card β), (x (i+1) - x i) * ∑ j ∈ active Q (z i), (Q.rect j).long := by
  obtain ⟨m,t,w,hm,ht,hw,he⟩ := sample_lines Q hlr D
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨x,j,label,h,hp,ha⟩ := profiles (fun i => p (t i)) w
    (fun i => ∑ a ∈ active Q (t i), (Q.rect a).long) hlr (fun i => (ht i).2.2.le) hw hc hc'
  refine ⟨m,t,w,x,fun i => t (j i),label,ht,he,h,
    fun i hi hi' => ⟨(ht _).1,(ht _).2.1,hp i hi hi'⟩,?_⟩
  rw [← he]; exact ha

end SquareRootLimitPolyominoSitePerimeter.Regular
