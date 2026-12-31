/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Raised

/-!
# The terminal portion at a requested slot

A representative line may differ from the new slot coordinates
by at most the transverse step. The extra margin above the
comparison line pays for the corresponding height difference.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round
variable {a k n m b : ℕ} {Q : Packing a k} {γ : ℝ → ℝ × ℝ}
    {v g : ℕ → ℝ × ℝ} {s t d X B η A f : ℝ} {F : ℝ → ℝ → Prop}

theorem Raised.dock (h : Raised Q γ s t d X B η A f v n F g m)
    {P : Polygon (ℝ × ℝ) b}
    (hp : Installed Q.polygon P d (γ '' uIcc s t) (legs (v 0) (v n) g m) (m+2))
    {i : Fin k} {l r z δ : ℝ} (hf : F l r)
    (hz : OnChain v n (z,(Q.rect i).y₀))
    (hd : |l-z| ≤ δ) (hs : |f| * δ ≤ η) :
    Dock Q P d l r i := by
  obtain ⟨j,hj,rfl,rfl,he⟩ := h.run.flat _ _ hf
  have hd' := h.fence.pos
  have hlow : (Q.rect i).y₀ ≤ (g j).2 := by
    have h1 := abs_le.mp (h.line _ hz)
    simp only at h1
    have h2 := abs_le.mp (line_change (A := A) hd hs)
    have h3 := h.run.clear _ (show OnChain g m (g j) from ⟨j,hj,left_mem_segment ..⟩)
    linarith [h.pos]
  obtain ⟨_,hy,hy'⟩ := h.band _ hz
  simp only at hy hy'
  refine ⟨(g j).2,?_,Or.inl ⟨hlow,by linarith [h.run.below j hj.le],?_⟩⟩
  · rintro ⟨x,y⟩ ⟨hx,ey⟩
    change y = _ at ey
    subst y
    exact hp.contains _ (legs_cases.mpr (Or.inr (Or.inl (flat_on_chain hj he hx))))
  intro x hx y h1 h2
  obtain ⟨ha,hb⟩ := h.fence.toRail.short h.piece
  have hp' : ∀ z ∈ P.boundary ℝ, z ∈ Q.polygon.boundary ℝ ∨
      OnChain (legs (v 0) (v n) g m) (m+2) z ∨
      ∃ p, ¬OnChain v n p ∧ Move Q.polygon d p z := by
    intro p he
    simp only [h.piece.image]
    exact hp.other p he
  obtain ⟨hi,ho⟩ := end_clear ha hb h.fence.high h.left h.right h.run.strict
    h.start.1 h.finish.1 h.above hp' hj he hx h1 (by linarith) (by linarith)
  refine ⟨hi,ho,?_⟩
  have hu : (v 0).1 < x := by
    rw [h.start.1]
    rcases Nat.eq_zero_or_pos j with rfl|e
    · exact hx.1
    exact (graph_strict h.run.strict e hj.le).trans hx.1
  have hw : x < (v n).1 := by
    rw [h.finish.1]
    rcases (show j+1 ≤ m from hj).eq_or_lt with e|e
    · rw [← e];exact hx.2
    exact hx.2.trans (graph_strict h.run.strict e le_rfl)
  exact h.hor_clear (p := (x,y)) hu hw (by simp only;linarith)
    (fun u e => (h.above _ (flat_on_chain hj he (Ioo_subset_Icc_self hx)) u e).trans h1)

end SquareRootLimitPolyominoSitePerimeter.Regular
