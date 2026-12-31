/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.NewPort

/-!
# Mesh with no empty slots

Restrict the pattern alphabet to the image of the sampled lines.
Positive weights and positive contraction then give strict
advance at each slot of the common mesh.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {ι β : Type} [Fintype ι] {m : ℕ} {p : ι → β} {w : ι → ℝ}
  {l r c : ℝ} {x : ℕ → ℝ} {label : ℕ → β}

theorem Layout.strict (h : Layout p w l r c m x label) (hs : Function.Surjective p)
    (hw : ∀ i, 0 < w i) (hc : 0 < c) :
    ∀ i < m+1, x i < x (i+1) := by
  classical
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|he
  · rw [h.last]; exact h.gap
  obtain ⟨j,hj⟩ := hs (label i)
  let f := fun b : β => if b = label i then (1:ℝ) else 0
  have ht := h.account f
  rw [sum_eq_single_of_mem i (mem_range.mpr he) (fun u hu hn => by
    simp [f,show label u ≠ label i from fun e => hn (h.unique u (mem_range.mp hu) i he e)]),
    show f (label i) = 1 from ite_eq_left rfl,mul_one] at ht
  apply sub_pos.mp
  rw [ht]
  refine mul_pos hc (sum_pos' (fun u _ => mul_nonneg (hw u).le ?_) ⟨j,mem_univ _,?_⟩)
  · unfold f;split <;> norm_num
  · simpa [f,hj] using hw j

open scoped Classical in
/-- Pattern labels that actually occur. -/
noncomputable def observed (p : ι → β) : ι → Set.range p :=
  fun i => ⟨p i,i,rfl⟩

omit [Fintype ι] in
theorem observed_onto (p : ι → β) : Function.Surjective (observed p) := by
  rintro ⟨_,i,rfl⟩
  exact ⟨i,rfl⟩

open scoped Classical in
theorem strict_profiles [Fintype β] [Nonempty ι] (p : ι → β) (w v : ι → ℝ)
    (hlr : l < r) (hw : ∀ i, 0 < w i) (he : ∑ i, w i = r-l)
    (hc : 0 < c) (hc' : c < 1) :
    ∃ m ≤ Fintype.card β, ∃ (x : ℕ → ℝ) (j : ℕ → ι) (label : ℕ → Set.range p),
      Layout (observed p) w l r c m x label ∧
      (∀ i < m+1, x i < x (i+1)) ∧ (∀ i < m, p (j i) = (label i).val) ∧
      c * ∑ i, w i * v i ≤ ∑ i ∈ range m, (x (i+1)-x i)*v (j i) := by
  classical
  let : Nonempty (Set.range p) := ⟨observed p (Classical.arbitrary ι)⟩
  obtain ⟨x,j,b,h,hp,ha⟩ := profiles (observed p) w v hlr (fun i => (hw i).le) he hc.le hc'
  have hs := h.strict (observed_onto p) hw hc
  exact ⟨_,Fintype.card_le_of_injective _ (Subtype.val_injective (p := fun t => t ∈ Set.range p)),
    x,j,b,h,hs,fun i hi => congrArg Subtype.val (hp i hi (hs i (Nat.lt_succ_of_lt hi))),ha⟩

theorem Layout.flat_graph (h : Layout p w l r c m x label) (hs : Function.Surjective p)
    (hw : ∀ i, 0 < w i) (hc : 0 < c) (f : β → Bool) {u v δ : ℝ}
    {q : ℕ → ℝ × ℝ} {n : ℕ} (hl : q 0 = (l,u)) (hr : q n = (r,v))
    (hbudget : c * (∑ j, if f (p j) then w j else 0) ≤
       ∑ i ∈ range n, if (q i).2 = (q (i+1)).2 then dist (q i) (q (i+1)) else 0) :
    ∃ g : ℕ → ℝ × ℝ, g 0 = (l,u+δ) ∧ g (m+1) = (r,v+δ) ∧
      (∀ i < m+1, (g i).1 < (g (i+1)).1) ∧
      (∀ i ≤ m+1, (g i).1 = x i ∧ (g i).2 ∈ Set.uIcc (u+δ) (v+δ)) ∧
      (∀ i < m, f (label i) = true → (g i).2 = (g (i+1)).2) ∧
      time g (m+1) ≤ time q n := by
  obtain ⟨g,h1,h2,he,hf,ht⟩ := h.place f (u+δ) (v+δ)
  refine ⟨g,h1,h2,?_,he,hf,?_⟩
  · intro i hi
    rw [(he _ hi.le).1,(he _ hi).1]
    exact h.strict hs hw hc i hi
  · have h0 := old_length q n
    rw [hl,hr] at h0
    rw [ht,show v+δ-(u+δ) = v-u by ring]
    exact (max_le_max le_rfl (add_le_add_left hbudget _)).trans h0

end SquareRootLimitPolyominoSitePerimeter.Regular
