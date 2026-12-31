/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Change

/-!
# A replacement between rising ends

The shifted graph stays strictly above the old arc, and within
a narrow height band. Together with its connectors it yields
a local change compatible with the original horizontal family.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round
variable {a k n m : ℕ} {Q : Packing a k} {γ : ℝ → ℝ × ℝ}
    {v g : ℕ → ℝ × ℝ} {s t d X B η A f : ℝ} {F : ℝ → ℝ → Prop}

/-- A run along a fenced arc, with room for its two connectors. -/
structure Raised (Q : Packing a k) (γ : ℝ → ℝ × ℝ) (s t d X B η A f : ℝ)
    (v : ℕ → ℝ × ℝ) (n : ℕ) (F : ℝ → ℝ → Prop) (g : ℕ → ℝ × ℝ) (m : ℕ) : Prop where
  fence : Fence Q γ s t d X B
  piece : Piece γ s t v n
  pos : 0 < η
  line : ∀ p, OnChain v n p → |p.2-(A+f*p.1)| ≤ 3*η
  run : Run (A+3*η+6*η) f (B+d/12) ((v 0).1,(v 0).2+30*η)
    ((v n).1,(v n).2+30*η) m |t-s| F g

namespace Raised
variable (h : Raised Q γ s t d X B η A f v n F g m)
include h

theorem start : (v 0).1 = (g 0).1 ∧ (v 0).2 < (g 0).2 := by
  rw [h.run.first];exact ⟨rfl,lt_add_of_pos_right _ (by have := h.pos;positivity)⟩

theorem finish : (v n).1 = (g m).1 ∧ (v n).2 < (g m).2 := by
  rw [h.run.last];exact ⟨rfl,lt_add_of_pos_right _ (by have := h.pos;positivity)⟩

theorem steps_pos : 0 < m := by
  have he := h.fence.order
  rw [← h.piece.left,← h.piece.right,h.start.1,h.finish.1] at he
  by_contra! e
  rw [show m = 0 by omega] at he
  exact lt_irrefl _ he

theorem above (p) (hp : OnChain g m p) (y) (hy : OnChain v n (p.1,y)) : y < p.2 := by
  have e := (abs_le.mp (h.line _ hy)).2
  simp only at e
  linarith [h.pos,h.run.clear _ hp]

theorem band (p) (hp : OnChain v n p) :
    p.1 ∈ Icc X (X+d/4) ∧ B-d/4 ≤ p.2 ∧ p.2 < B := by
  obtain ⟨u,hu,rfl⟩ := (h.piece.image _).mp hp
  exact ⟨(h.fence.band _ hu).1,(h.fence.band _ hu).2,h.fence.below _ hu⟩

theorem left : Rises Q.polygon (v 0) (B+4*d) := h.piece.left.symm ▸ h.fence.left

theorem right : Rises Q.polygon (v n) (B+4*d) := h.piece.right.symm ▸ h.fence.right

theorem moves {e : ℝ} (he : d/3 ≤ e) (he' : e ≤ d)
    (p) (hp : OnChain (legs (v 0) (v n) g m) (m+2) p) :
    ∃ q ∈ γ '' uIcc s t, Move Q.polygon e q p := by
  obtain ⟨hs,hb⟩ := h.fence.toRail.short h.piece
  have hd := h.fence.pos
  have hb' (i) (hi : i ≤ n) (j) (hj : j ≤ m) : (g j).2 ≤ (v i).2 + e := by
    linarith [(h.band _ (h.piece.arc.vertex i hi)).2.1,h.run.below j hj]
  obtain ⟨q,hq,hm⟩ := graph_moves hs hb (by linarith) h.left h.right h.steps_pos h.run.strict
    h.start.1 h.finish.1 h.start.2 h.finish.2 hb' h.above hp
  exact ⟨q,(h.piece.image _).mp hq,hm⟩

theorem hor_clear {p : ℝ × ℝ} (hx : (v 0).1 < p.1) (hx' : p.1 < (v n).1)
    (hy : p.2 < B+4*d) (he : ∀ y, OnChain v n (p.1,y) → y < p.2)
    (i) (hi : i ∈ horizontal Q) : p ∉ (Q.rect i).inner := by
  obtain ⟨hs,hb⟩ := h.fence.toRail.short h.piece
  exact horizontal_clear Q (fun i hi => (h.band _ (h.piece.arc.vertex i hi)).1) hb
    h.fence.high hs.follows (by rw [h.piece.left];exact h.fence.stemL)
    (by rw [h.piece.right];exact h.fence.stemR) hx hx' hy he i (Finset.mem_filter.mp hi).2
    (by linarith [h.fence.pos,h.fence.long i])

theorem change : Change Q γ s t d (60*η) (legs (v 0) (v n) g m) (m+2) := by
  have hd := h.fence.pos
  have left := h.fence.stemL
  have right := h.fence.stemR
  rw [← h.piece.left] at left
  rw [← h.piece.right] at right
  have arc := legs_arc h.steps_pos h.run.strict h.start.1 h.finish.1 h.start.2 h.finish.2
  refine ⟨arc,h.piece.left,(legs_last ..).trans h.piece.right,?_,
    h.moves (by linarith) le_rfl,?_,?_,?_⟩
  · rw [legs_length h.start.1 h.finish.1 h.start.2 h.finish.2,h.run.first,h.run.last]
    simp only;linarith [h.run.cost]
  · refine ⟨X,X+d/4,B-d/4-d/3,B+d/3,max_le (by linarith) (by linarith),?_,?_⟩
    · rintro _ ⟨u,hu,rfl⟩
      obtain ⟨hx,hy⟩ := h.fence.band u hu
      exact ⟨hx,by constructor <;> linarith [h.fence.below _ hu]⟩
    intro p hp
    obtain ⟨q,hq,_,hx,hy,_⟩ := h.moves le_rfl (by linarith) p hp
    obtain ⟨e1,e2,e3⟩ := h.band q ((h.piece.image _).mpr hq)
    rw [abs_le] at hy
    exact ⟨hx ▸ e1,by constructor <;> linarith⟩
  · intro i hi p hp hp'
    have ht := (Finset.mem_filter.mp hi).2
    have aux (q z : ℝ × ℝ) (hq : Stem Q q (B+4*d)) (ex : q.1 = z.1)
        (ey : q.2 < z.2) (ez : z.2 < B+d/12) (he : p ∈ segment ℝ q z) : False := by
      apply hq.avoids ht hp (by linarith)
      refine (convex_segment _ _).segment_subset (left_mem_segment ..) ?_ he
      change (z.1,z.2) ∈ segment ℝ (q.1,q.2) (q.1,B+4*d)
      rw [← ex,segment_vertical]
      exact ⟨rfl,mem_uIcc_of_le ey.le (by linarith)⟩
    have a := aux _ _ left h.start.1 h.start.2 (h.run.below _ (by omega))
    have b := aux _ _ right h.finish.1 h.finish.2 (h.run.below _ le_rfl)
    rcases legs_cases.mp hp' with e|e|e
    · exact a e
    · rcases graph_section h.steps_pos h.run.strict e with e'|e'|⟨h1,h2⟩
      · exact a (e'.symm ▸ right_mem_segment ..)
      · exact b (e'.symm ▸ right_mem_segment ..)
      apply h.hor_clear (h.start.1.trans_lt h1) (h2.trans_eq h.finish.1.symm) _ (h.above p e) i hi hp
      obtain ⟨j,hj,hz⟩ := e
      have := segment_y hz
      rcases this with h'|h' <;> linarith [h.run.below _ hj.le,h.run.below _ hj]
    exact b (by rwa [segment_symm])
  intro i hi p hp he
  by_cases h1 : p = γ s
  · rw [h1,← h.piece.left];exact arc.vertex 0 (by omega)
  by_cases h2 : p = γ t
  · rw [h2,← h.piece.right]
    simpa only [legs_last] using arc.vertex _ le_rfl
  exact False.elim ((h.fence.other he h1 h2).1 i hi hp)

end Raised
end SquareRootLimitPolyominoSitePerimeter.Regular
