/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.FacingMove

/-!
# Returning a local change to the original coordinates
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set
variable {a k m : ℕ} {K : Polygon (ℝ × ℝ) a} {Q : Packing a k}
    {γ : ℝ → ℝ × ℝ} {v : ℕ → ℝ × ℝ}
    {p z : ℝ × ℝ} {d e s t : ℝ} {o : Bool}

theorem facing_twice (o : Bool) (K : Polygon (ℝ × ℝ) a) :
    (facing o (facing o K)).boundary ℝ = K.boundary ℝ := by
  ext p;rw [facing_boundary,facing_boundary,mirror_twice]

theorem move_back (h : Move (facing o K) d p z) : Move K d (mirror o p) (mirror o z) := by
  have he := facing_move o h
  unfold Move at he
  rwa [facing_twice] at he

theorem facing_change (h : Change (face o Q) (mirror o ∘ γ) s t d e v m) :
    Change Q γ s t d e (mirror o ∘ v) m := by
  refine ⟨mirror_arc o h.arc,by simp [h.first],by simp [h.last],by rw [mirror_time];exact h.cost,
    ?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,⟨u,hu,rfl⟩,he⟩ := h.moves (mirror o p) ((mirror_chain o).mp (by simpa using hp))
    exact ⟨_,⟨u,hu,rfl⟩,by simpa using move_back (K := Q.polygon) (o := o) he⟩
  · obtain ⟨l,r,u,w,hb,h1,h2⟩ := h.box
    obtain ⟨U,W,he,hh⟩ : ∃ U W : ℝ, W-U = w-u ∧
        ∀ p ∈ Icc l r ×ˢ Icc u w, mirror o p ∈ Icc l r ×ˢ Icc U W := by
      cases o
      · exact ⟨u,w,rfl,fun _ he => he⟩
      exact ⟨-w,-u,by ring,fun p he => ⟨he.1,neg_le_neg he.2.2,neg_le_neg he.2.1⟩⟩
    refine ⟨l,r,U,W,by rwa [he],?_,?_⟩
    · rintro _ ⟨t,ht,rfl⟩
      simpa using hh _ (h1 ⟨t,ht,rfl⟩)
    intro p hp
    simpa using hh _ (h2 (mirror o p) ((mirror_chain o).mp (by simpa using hp)))
  · intro i hi p hp he
    apply h.clear i (by rwa [facing_horizontal]) (mirror o p)
    · exact (face_inner ..).mpr (by rwa [mirror_twice])
    exact (mirror_chain o).mp (by simpa using he)
  intro i hi p hp he
  have e := h.kept i (by rwa [facing_horizontal]) (mirror o p)
    ((face_carrier ..).mpr (by rwa [mirror_twice])) (by rw [image_comp];exact mem_image_of_mem _ he)
  simpa using (mirror_chain o).mpr e

end SquareRootLimitPolyominoSitePerimeter.Regular
