/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.StripCuts

/-!
# Coordinates for the two kinds of free vertical ends

Optionally negate the second coordinate. This preserves distances,
segments and simplicity of chains, and interchanges the two
directions of clearance.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num
variable {a m : ℕ} {K : Polygon (ℝ × ℝ) a} {γ : ℝ → ℝ × ℝ}
  {p q z : ℝ × ℝ} {v : ℕ → ℝ × ℝ}

noncomputable section
/-- Height in a selected orientation. True selects an upper end. -/
def height (o : Bool) (y : ℝ) := if o then -y else y

/-- The coordinate change that puts a selected end at the bottom. -/
def mirror (o : Bool) (p : ℝ × ℝ) := (p.1,height o p.2)

variable (o : Bool)

@[simp] theorem height_twice (y) : height o (height o y) = y := by cases o <;> simp [height]

@[simp] theorem mirror_twice (p) : mirror o (mirror o p) = p := by simp [mirror]

theorem mirror_dist (p q) : dist (mirror o p) (mirror o q) = dist p q := by
  cases o <;> simp [mirror,height,Prod.dist_eq,Real.dist_eq]

theorem mirror_mem (h : z ∈ segment ℝ p q) :
    mirror o z ∈ segment ℝ (mirror o p) (mirror o q) := by
  rw [segment_eq_image'] at h ⊢
  obtain ⟨t,ht,rfl⟩ := h
  refine ⟨t,ht,?_⟩
  ext <;> cases o <;> simp [mirror,height]
  ring

theorem mirror_segment : mirror o z ∈ segment ℝ (mirror o p) (mirror o q) ↔
    z ∈ segment ℝ p q := by
  exact ⟨fun h => by simpa using mirror_mem o h,mirror_mem o⟩

theorem mirror_chain : OnChain (mirror o ∘ v) m (mirror o p) ↔ OnChain v m p := by
  simp only [OnChain,Function.comp_apply,mirror_segment]

theorem mirror_arc (h : Arc v m) : Arc (mirror o ∘ v) m := by
  refine ⟨h.pos,fun i hi he => h.ne _ hi (by simpa using congrArg (mirror o) he),?_⟩
  intro i j hij hj p hp hq
  obtain ⟨e,e'⟩ := h.meet i j hij hj (mirror o p) (by simpa using mirror_mem o hp)
    (by simpa using mirror_mem o hq)
  exact ⟨e,by simpa using congrArg (mirror o) e'⟩

theorem mirror_time (v : ℕ → ℝ × ℝ) (m : ℕ) : time (mirror o ∘ v) m = time v m := by
  simp only [time,Function.comp_apply,mirror_dist]

end
end SquareRootLimitPolyominoSitePerimeter.Regular
