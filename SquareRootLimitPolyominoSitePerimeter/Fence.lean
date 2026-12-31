/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Complement

/-!
# Separating other directions from a short arc

With stems inside two vertical rectangles the complementary
chain rules out horizontal contacts away from the endpoints.
A free upper end at an interior transverse coordinate cannot
occur on the arc either.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round
variable {a k : ℕ} {Q : Packing a k} {γ : ℝ → ℝ × ℝ}
    {s t d X B : ℝ}

/-- Bounds for a group of rising ends. The enclosing band has
height d/4 and the seam is 4d above its upper bound. -/
structure Fence (Q : Packing a k) (γ : ℝ → ℝ × ℝ) (s t d X B : ℝ) : Prop extends
    Rail Q.polygon γ s t B (B+4*d) where
  pos : 0 < d
  long : ∀ i, 10*d ≤ (Q.rect i).long
  band : ∀ u ∈ uIcc s t, (γ u).1 ∈ Icc X (X+d/4) ∧ B-d/4 ≤ (γ u).2
  stemL : Stem Q (γ s) (B+4*d)
  stemR : Stem Q (γ t) (B+4*d)

theorem Fence.other (h : Fence Q γ s t d X B) {p : ℝ × ℝ}
    (hp : p ∈ γ '' uIcc s t) (hl : p ≠ γ s) (hr : p ≠ γ t) :
    (∀ i ∈ horizontal Q, p ∉ (Q.rect i).carrier) ∧
    ∀ i, (Q.rect i).vertical = true → p.1 ∈ Ioo (Q.rect i).x₀ (Q.rect i).x₁ →
      p.1 ≠ (γ s).1 → p.1 ≠ (γ t).1 → p.2 ≠ (Q.rect i).y₁ := by
  obtain ⟨n,v,hv⟩ := h.toRail.part
  have e : s ≠ t := fun e => h.order.ne (by rw [e])
  obtain ⟨m,w,R,hR,hK,h1,h2,hw,hm,hs⟩ := hv.close (Q := Q) h.timed
    (h.times left_mem_uIcc) (h.times right_mem_uIcc) e
  have he : polygonDisk R.polygon = polygonDisk Q.polygon := by unfold polygonDisk;rw [hK]
  let Y := B+4*d
  have hin : (chainPoly (arch w m Y) (m+3)).boundary ℝ ⊆ polygonDisk R.polygon := by
    rw [he]
    intro z hz
    rcases arch_cases hz with hz|hz|hz|hz
    · exact Or.inl (hw _ hz)
    · rw [← h1,hv.left] at hz
      exact h.left.toSegment hz
    · rw [← h1,← h2] at hz
      exact (h.toRail.short hv).1.seam 0 (by omega) n le_rfl hz
    rw [← h2,hv.right,segment_symm] at hz
    exact h.right.toSegment hz
  have hchain := (hv.image _).mpr hp
  obtain ⟨hshort,hb⟩ := h.toRail.short hv
  have hp' := hshort.follows p hchain
  have hpy : p.2 < Y := by
    obtain ⟨u,hu,eu⟩ := hp
    rw [← eu]; exact (h.below u hu).trans h.high
  have aux (u) (hu : Rises Q.polygon (γ u) Y) (hne : p ≠ γ u)
      (hz : p ∈ segment ℝ (γ u) ((γ u).1,Y)) : False := by
    have hx : (γ u).1 = p.1 := by have := segment_x hz;grind
    have hy : (γ u).2 < p.2 := by
      have := segment_y hz
      have hny : p.2 ≠ (γ u).2 := fun he => hne (Prod.ext hx.symm he)
      grind
    exact (hu.2.2 _ hy hpy.le).2 (by rwa [hx])
  have hoff : p ∉ (chainPoly (arch w m Y) (m+3)).boundary ℝ := by
    intro hz
    rcases arch_cases hz with hz|hz|hz|hz
    · rcases hm p hchain hz with he|he
      · exact hl (he.trans hv.left)
      exact hr (he.trans hv.right)
    · rw [← h1,hv.left] at hz;exact aux s h.left hl hz
    · have := segment_y hz;grind
    rw [← h2,hv.right,segment_symm] at hz;exact aux t h.right hr hz
  have box (i) (hi : i ≤ n) : (v i).1 ∈ Icc X (X+d/4) ∧ B-d/4 ≤ (v i).2 := by
    obtain ⟨u,hu,eu⟩ := (hv.image _).mp (hv.arc.vertex i hi)
    rw [← eu];exact h.band u hu
  have hf (z) (hz : OnChain v n z) : z ∈ R.polygon.boundary ℝ := by
    rw [hK];exact hshort.follows z hz
  have hd := h.pos
  constructor
  · intro i hi
    rw [← hR]
    have l : Stem R (v 0) Y := by rw [hv.left];unfold Stem;rw [hR,hK];exact h.stemL
    have r : Stem R (v n) Y := by rw [hv.right];unfold Stem;rw [hR,hK];exact h.stemR
    exact horizontal_contact R (fun i hi => (box i hi).1) (hshort.below 0 (by omega))
      (hshort.below n le_rfl) hf l r h1 h2 hs hin i (by rw [hR];exact (Finset.mem_filter.mp hi).2)
      (by rw [hR];linarith [h.long i]) hchain hpy hoff
  intro i hi hix hix₁ hix₂ hiy
  have e' := vertical_destination R (fun i hi => (box i hi).2) hb h.high
    (by rw [hv.left,hv.right];exact h.order) hf h1 h2 hs hin i
    (by rwa [hR]) (by rw [hR];linarith [h.long i]) (x := p.1) (y := p.2) hchain hoff
    (by rwa [hv.left]) (by rwa [hv.right]) (by rwa [hR]) (by rw [hR,hiy];exact ⟨(Q.rect i).hy.le,le_rfl⟩)
  rw [hR] at e'
  exact (Q.rect i).hy.ne (e'.1.symm.trans hiy)

end SquareRootLimitPolyominoSitePerimeter.Regular
