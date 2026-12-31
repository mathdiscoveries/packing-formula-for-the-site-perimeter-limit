/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Part

/-!
# Traversing an arc in either direction

Orient the part from the lesser to the greater abscissa even
when the boundary times are in decreasing order.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Finset Num
variable {a m : ℕ} {K : Polygon (ℝ × ℝ) a} {γ : ℝ → ℝ × ℝ}
    {s t : ℝ} {v : ℕ → ℝ × ℝ}

theorem Arc.vertex (h : Arc v m) (i : ℕ) (hi : i ≤ m) : OnChain v m (v i) := by
  rcases hi.eq_or_lt with rfl|hi
  · have := h.pos
    exact ⟨i-1,by omega,by rw [Nat.sub_add_cancel this];exact right_mem_segment ..⟩
  exact ⟨i,hi,left_mem_segment ..⟩

theorem Arc.unique (h : Arc v m) (i : ℕ) (hi : i ≤ m) (j : ℕ) (hj : j < m)
    (hp : v i ∈ segment ℝ (v j) (v (j+1))) : i = j ∨ i = j+1 := by
  by_cases e : i = m
  · subst i
    exact Or.inr (h.last hj hp).symm
  rcases lt_trichotomy i j with e|e|e
  · obtain ⟨e',e''⟩ := h.meet i j e hj _ (left_mem_segment ..) hp
    exact False.elim (h.ne _ (by omega) (e''.trans (congrArg v e')))
  · exact Or.inl e
  exact Or.inr (h.meet _ _ e (by omega) _ hp (left_mem_segment ..)).1

theorem Arc.back (h : Arc v m) :
    ∃ w, Arc w m ∧ w 0 = v m ∧ w m = v 0 ∧
      (∀ p, OnChain w m p ↔ OnChain v m p) ∧ time w m = time v m := by
  let w := fun i => v (m-i)
  have seg (i) (hi : i < m) : segment ℝ (w i) (w (i+1)) =
      segment ℝ (v (m-1-i)) (v (m-1-i+1)) := by
    unfold w
    rw [segment_symm,show m-1-i = m-(i+1) by omega,show m-(i+1)+1 = m-i by omega]
  refine ⟨w,⟨h.pos,?_,?_⟩,rfl,by simp [w],?_,?_⟩
  · intro i hi
    unfold w;rw [← show m-(i+1)+1 = m-i by omega]
    exact (h.ne _ (by omega)).symm
  · intro i j hi hj p hi' hj'
    rw [seg _ (hi.trans hj)] at hi'
    rw [seg _ hj] at hj'
    obtain ⟨e,e'⟩ := h.meet _ _ (by omega : m-1-j < m-1-i) (by omega) p hj' hi'
    exact ⟨by omega,e'.trans (congrArg v (by omega : m-1-i = m-j))⟩
  · intro p
    constructor
    · rintro ⟨i,hi,hp⟩
      exact ⟨m-1-i,by omega,by rwa [← seg i hi]⟩
    rintro ⟨i,hi,hp⟩
    exact ⟨m-1-i,by omega,by rw [seg _ (by omega),show m-1-(m-1-i) = i by omega];exact hp⟩
  rw [time,time,← sum_range_reflect (fun i => dist (v i) (v (i+1)))]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  unfold w
  rw [dist_comm]
  congr 2 <;> omega

/-- A subarc with specified direction. -/
structure Piece (γ : ℝ → ℝ × ℝ) (s t : ℝ) (v : ℕ → ℝ × ℝ) (m : ℕ) : Prop where
  arc : Arc v m
  left : v 0 = γ s
  right : v m = γ t
  image : ∀ p, OnChain v m p ↔ p ∈ γ '' uIcc s t
  length : time v m ≤ |t-s|

theorem Timed.pieceOpen (h : Timed K γ) (hs : s ∈ Ioo 0 (polygonLength K))
    (ht : t ∈ Ioo 0 (polygonLength K)) (he : s ≠ t) : ∃ m v, Piece γ s t v m := by
  rcases lt_or_gt_of_ne he with e|e
  · obtain ⟨m,v,hv⟩ := h.part hs.1.le e ht.2.le (Or.inl hs.1.ne')
    exact ⟨m,v,hv.arc,hv.left,hv.right,by rw [uIcc_of_le e.le];exact hv.image,
      hv.length.trans (le_abs_self _)⟩
  obtain ⟨m,v,hv⟩ := h.part ht.1.le e hs.2.le (Or.inl ht.1.ne')
  obtain ⟨w,hw,h1,h2,h3,h4⟩ := hv.arc.back
  exact ⟨m,w,hw,h1.trans hv.right,h2.trans hv.left,
    fun p => by rw [uIcc_of_ge e.le,h3,hv.image],
    by rw [h4,abs_sub_comm];exact hv.length.trans (le_abs_self _)⟩

theorem Timed.inj (h : Timed K γ) : InjOn γ (Ioo 0 (polygonLength K)) := by
  intro s hs t ht he
  rcases lt_trichotomy s t with e|e|e
  · exact False.elim (hs.1.ne' (h.unique _ _ hs.1.le e ht.2.le he).1)
  · exact e
  exact False.elim (ht.1.ne' (h.unique _ _ ht.1.le e hs.2.le he.symm).1)

end SquareRootLimitPolyominoSitePerimeter.Regular
