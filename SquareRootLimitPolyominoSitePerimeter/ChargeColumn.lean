/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ChargeStrip
public import SquareRootLimitPolyominoSitePerimeter.ChargeLinks

/-!
# The four rectangles of a long chain

Use one rectangle per transverse unit, choosing its length according to the exposure
of its end. The two Boolean indices select the side of the axis and then the distance
from it. All four rectangles are oriented by the chosen frame.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Charge

/-- Transverse coordinate of the unit indexed by the two flags. -/
def offset (q : Bool × Bool) : ℤ :=
  if q.1 then (if q.2 then -2 else -1) else (if q.2 then 1 else 0)

theorem offset_bounds (q : Bool × Bool) : -2 ≤ offset q ∧ offset q ≤ 1 := by
  unfold offset
  split_ifs <;> decide

theorem offset_inj : Function.Injective offset := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem above_eq (w : Frame) (q : Bool × Bool) :
    above w q.1 q.2 = tsq (sqr w (offset q) 2) (low w) := by
  rcases q with ⟨a,b⟩
  cases a <;> cases b <;> simp [above, offset, Frame.inn, Frame.out, tri_low, sqr_flip]
  all_goals rfl

/-- Put a local unit column in global coordinates. -/
theorem column_aux (w : Frame) (a l u : ℤ) (h : l < u) (f : Bool) (R : Finset Tri)
    (hf : f = true → tsq (sqr w a u) (low w) ∉ R) :
    ∃ r : LatRect, r.free = f ∧ r.toMarked.width = 1 ∧
      r.toMarked.area = (u : ℝ) - l ∧
      (f = true → r.HasFreeEnd R) ∧
      ∀ i j, r.HasSquare i j → ∃ b, l ≤ b ∧ b < u ∧ sqr w a b = (i,j) := by
  rcases w with ⟨x,y,s,r,m⟩
  cases s <;> cases r
  · let t := if m then x - a - 1 else x + a
    refine ⟨⟨t,t+1,y+l,y+u,by omega,by omega,true,f⟩, rfl, ?_, ?_, ?_, ?_⟩
    · simp [LatRect.toMarked, MarkedRectangle.width]
    · simp [LatRect.toMarked, MarkedRectangle.area]
    · intro e
      right
      intro i hi hi'
      change t ≤ i at hi
      change i < t + 1 at hi'
      rw [show i = t by omega]
      exact hf e
    · intro i j hij
      refine ⟨j-y, ?_⟩
      change t ≤ i ∧ i < t + 1 ∧ y+l ≤ j ∧ j < y+u at hij
      simp [sqr]; omega
  · let t := if m then x - a - 1 else x + a
    refine ⟨⟨t,t+1,y-u,y-l,by omega,by omega,true,f⟩, rfl, ?_, ?_, ?_, ?_⟩
    · simp [LatRect.toMarked, MarkedRectangle.width]
    · simp [LatRect.toMarked, MarkedRectangle.area]
    · intro e
      left
      intro i hi hi'
      change t ≤ i at hi
      change i < t + 1 at hi'
      rw [show i = t by omega]
      exact hf e
    · intro i j hij
      refine ⟨y-j-1, ?_⟩
      change t ≤ i ∧ i < t + 1 ∧ y-u ≤ j ∧ j < y-l at hij
      simp [sqr]; omega
  · let t := if m then y - a - 1 else y + a
    refine ⟨⟨x+l,x+u,t,t+1,by omega,by omega,false,f⟩, rfl, ?_, ?_, ?_, ?_⟩
    · simp [LatRect.toMarked, MarkedRectangle.width]
    · simp [LatRect.toMarked, MarkedRectangle.area]
    · intro e
      right
      intro j hj hj'
      change t ≤ j at hj
      change j < t + 1 at hj'
      rw [show j = t by omega]
      exact hf e
    · intro i j hij
      refine ⟨i-x, ?_⟩
      change x+l ≤ i ∧ i < x+u ∧ t ≤ j ∧ j < t+1 at hij
      simp [sqr]; omega
  · let t := if m then y - a - 1 else y + a
    refine ⟨⟨x-u,x-l,t,t+1,by omega,by omega,false,f⟩, rfl, ?_, ?_, ?_, ?_⟩
    · simp [LatRect.toMarked, MarkedRectangle.width]
    · simp [LatRect.toMarked, MarkedRectangle.area]
    · intro e
      left
      intro j hj hj'
      change t ≤ j at hj
      change j < t + 1 at hj'
      rw [show j = t by omega]
      exact hf e
    · intro i j hij
      refine ⟨x-i-1, ?_⟩
      change x-u ≤ i ∧ i < x-l ∧ t ≤ j ∧ j < t+1 at hij
      simp [sqr]; omega

variable {P : Finset (ℤ × ℤ)} {R : Finset Tri} {m : ℕ} {w : Frame}

open Classical in
theorem column (R : Finset Tri) (P : Finset (ℤ × ℤ)) (w : Frame) (hm : 20 < m)
    (q : Bool × Bool) :
    ∃ r : LatRect,
      (if r.free then (0 : ℝ) else r.toMarked.width) =
        ((if Fre R P w q.1 q.2 then 0 else 1 : ℕ) : ℝ) ∧
      2 * (m : ℝ) - 40 ≤ r.toMarked.area ∧
      (r.free = true → r.HasFreeEnd R) ∧
      ∀ i j, r.HasSquare i j → ∃ b, Sq R P w m (offset q) b ∧ sqr w (offset q) b = (i,j) := by
  let l := -2 * (m : ℤ) + 20
  by_cases h : Fre R P w q.1 q.2
  · have h1 := h.2
    rw [above_eq] at h1
    obtain ⟨r,he,hw,ha,hf,hs⟩ := column_aux w (offset q) l 2 (by dsimp [l]; omega) true R (fun _ => h1)
    refine ⟨r, by simp [he, h], ?_, fun _ => hf rfl, ?_⟩
    · rw [ha]; dsimp [l]; push_cast; linarith
    · intro i j hij
      obtain ⟨b,hb,hu,e⟩ := hs i j hij
      exact ⟨b, ⟨hb, Or.inr ⟨hu,h.1,h1⟩⟩, e⟩
  · obtain ⟨r,he,hw,ha,_,hs⟩ := column_aux w (offset q) l (-20) (by dsimp [l]; omega) false R
      (by simp)
    refine ⟨r, by simp [he, h, hw], ?_, by simp [he], ?_⟩
    · rw [ha]; dsimp [l]; push_cast; linarith
    · intro i j hij
      obtain ⟨b,hb,hu,e⟩ := hs i j hij
      exact ⟨b, ⟨hb, Or.inl hu⟩, e⟩

theorem on_of_chosen {g : Frame} (h : On (chosen P w m) m g) : On w m g := by
  rcases (chosen_cases P w m).1 with e | e
  · rwa [e] at h
  · obtain ⟨i,hi,he⟩ := h
    rw [e,Frame.pt_opp] at he
    exact ⟨m-i,by omega,by rw [he,show -2 * (m : ℤ) - -2 * i = -2 * ((m-i : ℕ) : ℤ) by omega]⟩

end SquareRootLimitPolyominoSitePerimeter.Charge
