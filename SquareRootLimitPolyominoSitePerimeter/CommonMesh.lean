/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.DemandBudget

/-!
# A common mesh for all groups across a strip

The positions and representative lines are fixed before choosing
a group. Each eligible group has a graph on the same mesh, with
horizontal edges at precisely the slots where they are required
and possibly at other slots too. The trimmed area statistic can
be chosen before sampling.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset Num
variable {a k n : ℕ} {l r c : ℝ} {β : Type}

/-- One part of an old arc and the ends assigned to it in a strip.
The active rectangles at a marked position must include a member
of the assigned family. -/
structure Slice (Q : Packing a k) (D : Finset ℝ) (l r : ℝ) (p : ℝ → β) (f : β → Bool)
    (A s η δ Y : ℝ) (v : ℕ → ℝ × ℝ) (n : ℕ) where
  group : Finset (Fin k)
  endY : Fin k → ℝ
  port : ∀ i ∈ group, IsEnd (Q.rect i) (Q.polygon.boundary ℝ) (endY i)
  vert : ∀ i ∈ group, (Q.rect i).vertical = true
  cover : ∀ i ∈ group, ∀ x ∈ Set.Ioo l r, x ∈ Set.Ioo (Q.rect i).x₀ (Q.rect i).x₁ →
    OnChain v n (x,endY i)
  marked : ∀ t ∈ Set.Ioo l r, t ∉ D → f (p t) = true → ∃ i ∈ group, i ∈ active Q t
  left : (v 0).1 = l
  right : (v n).1 = r
  pos : 0 < η
  width : |l-r| ≤ δ
  slope : |s| * δ ≤ η
  line : ∀ j ≤ n, |(v j).2-(A+s*(v j).1)| ≤ 6*η
  below : ∀ j ≤ n, (v j).2+30*η < Y

theorem common_mesh [Fintype β] (Q : Packing a k) (D : Finset ℝ)
    (hlr : l < r) (p : ℝ → β) (L : Fin k → ℝ) (hc : 0 < c) (hc' : c < 1) :
    ∃ m ≤ Fintype.card β, ∃ (x z : ℕ → ℝ), x 0 = l ∧ x (m+1) = r ∧
      (∀ j < m+1, x j < x (j+1)) ∧ (∀ j < m, z j ∈ Set.Ioo l r ∧ z j ∉ D) ∧
      c * stripSum Q l r L ≤
        (∑ j ∈ range m, (x (j+1)-x j) * ∑ i ∈ active Q (z j), L i) ∧
      (∀ (w : Fin k → ℝ) (b : β → ℝ),
        (∀ t ∈ Set.Ioo l r, t ∉ D → b (p t) = ∑ i ∈ active Q t, w i) →
          ∑ j ∈ range m, (x (j+1)-x j) * b (p (z j)) = c * stripSum Q l r w) ∧
      ∀ (f : β → Bool) (A s η δ Y : ℝ) (v : ℕ → ℝ × ℝ) (n : ℕ),
        Slice Q D l r p f A s η δ Y v n →
        ∃ g, Run (A+6*η) s Y (l,(v 0).2+30*η) (r,(v n).2+30*η)
          (m+1) (time v n) (slots x (p ∘ z) m f) g := by
  classical
  obtain ⟨N,t,w,hN,ht,hw,he⟩ := sample_lines Q hlr D
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  let q := p ∘ t
  obtain ⟨m,hm,x,j,b,h,hx,hb,ha⟩ := strict_profiles q w
    (fun i => ∑ u ∈ active Q (t i), L u) hlr (fun i => (ht i).2.2) hw hc hc'
  let z := fun i => t (j i)
  refine ⟨m,hm,x,z,h.first,h.last,hx,fun i _ => ⟨(ht _).1,(ht _).2.1⟩,?_,?_,?_⟩
  · rw [← he];exact ha
  · intro w' b' h'
    rw [← he]
    have e := h.account (fun i => b' i.val)
    refine Eq.trans (sum_congr rfl fun i hi => ?_) (e.trans (congrArg (c * ·)
      (sum_congr rfl fun i _ => ?_)))
    · exact congrArg ((x (i+1)-x i) * ·) (congrArg b' (hb i (mem_range.mp hi)))
    exact congrArg (w i * ·) (h' _ (ht i).1 (ht i).2.1)
  intro f A s η δ Y v n S
  have hbgt := demand_budget Q S.group S.endY hlr v S.port S.vert S.cover t w
    (fun i => f (p (t i))) (fun i => (ht i).2.2.le) he
    (fun i => S.marked _ (ht i).1 (ht i).2.1) hc'.le
  obtain ⟨g,hg⟩ := h.run (observed_onto q) (fun i => (ht i).2.2) hc
    (fun i => f i.val) (w := v)
    (show v 0 = (l,(v 0).2) by rw [← S.left])
    (show v n = (r,(v n).2) by rw [← S.right]) hbgt S.pos S.width S.slope
    (by rw [← S.left]; exact S.line 0 (by omega))
    (by rw [← S.right]; exact S.line n le_rfl)
    (S.below 0 (by omega)) (S.below n le_rfl)
  refine ⟨g,hg.weaken le_rfl ?_⟩
  rintro _ _ ⟨i,hi,hi',rfl,rfl⟩
  exact ⟨i,hi,by change f (b i).val = true; rw [← hb _ hi];exact hi',rfl,rfl⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
