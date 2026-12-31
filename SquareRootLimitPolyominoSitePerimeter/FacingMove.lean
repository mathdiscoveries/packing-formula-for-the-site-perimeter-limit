/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Facing

/-!
# Transporting traversal and clearance through reflection
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num
variable {a b k m : ℕ} {K : Polygon (ℝ × ℝ) a} {P : Polygon (ℝ × ℝ) b}
    {Q : Packing a k} {γ : ℝ → ℝ × ℝ} {v : ℕ → ℝ × ℝ}
    {p z : ℝ × ℝ} {d s t : ℝ} {o : Bool}

theorem facing_timed (o : Bool) (h : Timed K γ) : Timed (facing o K) (mirror o ∘ γ) := by
  refine ⟨⟨fun s t => (mirror_dist o _ _).trans_le (h.lip s t),?_,?_,?_⟩,?_,?_⟩
  · rw [facing_length];simp only [Function.comp_apply,h.loop]
  · rw [facing_length,image_comp,h.image]
    ext p
    rw [facing_boundary]
    constructor
    · rintro ⟨p,hp,rfl⟩;rwa [mirror_twice]
    exact fun hp => ⟨_,hp,mirror_twice ..⟩
  · intro t;rw [facing_boundary,Function.comp_apply,mirror_twice];exact h.stays t
  · rw [facing_length]
    intro s t hs he ht eq
    exact h.unique s t hs he ht (by simpa using congrArg (mirror o) eq)
  obtain ⟨D,hd⟩ := h.straight
  refine ⟨D,?_⟩
  rw [facing_length]
  intro s t hs he ht hc
  rw [image_comp,hd _ _ hs he ht hc]
  exact Subset.antisymm (image_subset_iff.mpr fun _ hp => mirror_mem o hp)
    (fun p hp => ⟨_,by simpa using mirror_mem o hp,mirror_twice o p⟩)

theorem facing_move (o : Bool) (h : Move K d p z) :
    Move (facing o K) d (mirror o p) (mirror o z) := by
  cases o
  · exact h
  obtain ⟨hb,hx,hd,h⟩ := h
  refine ⟨(facing_boundary ..).mpr (by rwa [mirror_twice]),hx,?_,?_⟩
  · simp only [mirror,height,ite_true,neg_sub_neg];rwa [abs_sub_comm]
  simp only [mirror,height,ite_true,facing_boundary]
  rcases h with ⟨e,he⟩|⟨e,he⟩
  · exact Or.inr ⟨by linarith,fun t h1 h2 => he (-t) (by linarith) (by linarith)⟩
  exact Or.inl ⟨by linarith,fun t h1 h2 => he (-t) (by linarith) (by linarith)⟩

theorem facing_horizontal (Q : Packing a k) (o : Bool) : horizontal (face o Q) = horizontal Q := by
  cases o <;> simp [horizontal,face,faceRect]

theorem Installed.facing (h : Installed K P d (γ '' uIcc s t) (mirror o ∘ v) m) :
    Installed (Regular.facing o K) (Regular.facing o P) d ((mirror o ∘ γ) '' uIcc s t) v m := by
  refine ⟨fun p hp => (facing_boundary ..).mpr (h.contains _ ((mirror_chain o).mpr hp)),?_⟩
  intro p hp
  rcases h.other _ ((facing_boundary ..).mp hp) with hb|hc|⟨q,hq,he⟩
  · exact Or.inl ((facing_boundary ..).mpr hb)
  · exact Or.inr (Or.inl ((mirror_chain o).mp hc))
  refine Or.inr (Or.inr ⟨mirror o q,?_,by simpa using facing_move o he⟩)
  rintro ⟨x,hx,e⟩
  exact hq ⟨x,hx,by simpa using congrArg (mirror o) e⟩

theorem facing_safe {x y : ℝ} (h : Safe (face o Q) (facing o P) x y) :
    Safe Q P x (height o y) := by
  refine ⟨(facing_disk ..).mp h.1,mt (facing_boundary o P (x,y)).mpr h.2.1,?_⟩
  intro i hi
  exact mt (face_inner o (Q.rect i) (x,y)).mpr (h.2.2 i (by rwa [facing_horizontal]))

theorem facing_dock {u v : ℝ} {i : Fin k} (h : Dock (face o Q) (facing o P) d u v i) :
    Dock Q P d u v i := by
  cases o
  · exact h
  obtain ⟨z,hz,e⟩ := h
  refine ⟨-z,?_,?_⟩
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    change y = -z at hy
    subst y
    simpa [mirror,height] using (facing_boundary ..).mp (hz (show (x,z) ∈ _ from ⟨hx,rfl⟩))
  simp only [face,faceRect,ite_true] at e
  rcases e with ⟨e1,e2,he⟩|⟨e1,e2,he⟩
  · right
    refine ⟨by linarith,by linarith,?_⟩
    intro x hx y h1 h2
    simpa [height] using facing_safe (Q := Q) (o := true)
      (he x hx (-y) (by linarith) (by linarith))
  left
  refine ⟨by linarith,by linarith,?_⟩
  intro x hx y h1 h2
  simpa [height] using facing_safe (Q := Q) (o := true)
    (he x hx (-y) (by linarith) (by linarith))

end SquareRootLimitPolyominoSitePerimeter.Regular
