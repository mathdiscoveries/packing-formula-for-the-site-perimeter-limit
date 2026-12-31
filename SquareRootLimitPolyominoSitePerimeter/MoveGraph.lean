/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.TracePoint

/-!
# Separation of replacement arcs

When the arc and graph occupy a band of height d and the seam is
more than 2d above it, the old point belonging to a point of the
new graph is the highest old point in that vertical section.
At the two connectors, the old points are the two endpoints.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round
variable {a n k : ℕ} {v g : ℕ → ℝ × ℝ} {K : Polygon (ℝ × ℝ) a}
  {d B Y x y : ℝ} {p q z : ℝ × ℝ}

theorem move_above (h : ShortArc K v n Y) (hb : ∀ i ≤ n, (v i).2 < B) (hy : B+2*d < Y)
    (hl : Rises K (v 0) Y) (hr : Rises K (v n) Y)
    (hx : (v 0).1 < x) (hx' : x < (v n).1)
    (hlo : ∀ u, OnChain v n (x,u) → u < y ∧ y ≤ u+d) :
    ∃ p, OnChain v n p ∧ Move K d p (x,y) := by
  have hn : 0 < n := by
    by_contra! e
    rw [show n = 0 by omega] at hx'
    exact hx.not_ge hx'.le
  obtain ⟨u,hu,hmax⟩ := chain_top hn hx.le hx'.le
  have he := hlo u hu
  have huB : u < B := by
    obtain ⟨i,hi,hz⟩ := hu
    have := hb _ hi.le
    have := hb _ hi
    have := segment_y hz
    grind
  refine ⟨_,hu,h.follows _ hu,rfl,?_,Or.inl ⟨he.1.le,?_⟩⟩
  · change |y-u| ≤ d
    rw [abs_le];constructor <;> linarith
  · intro t ht ht'
    change u < t at ht
    change t ≤ u+2*d at ht'
    exact (pocket h.simple hb (by linarith) (fun p hp => Or.inl (h.follows p hp))
      (by rw [segment_symm];exact hl.toSegment) hr.toSegment (h.seam n le_rfl 0 (by omega))
      hx hx' (show t < Y by linarith) (fun w hw => (hmax _ hw).trans_lt ht)).2

theorem move_stem (h : Rises K p Y) (he : p.1 = q.1)
    (hl : p.2 < q.2) (hh : q.2 ≤ p.2+d) (hy : p.2+2*d ≤ Y)
    (hz : z ∈ segment ℝ p q) : Move K d p z := by
  have hx := segment_x hz
  have hu : p.2 ≤ z.2 ∧ z.2 ≤ q.2 := by have := segment_y hz;grind
  exact ⟨h.1,by grind,by rw [abs_le];constructor <;> linarith,
    Or.inl ⟨hu.1,fun y he' ht => (h.2.2 _ he' (ht.trans hy)).2⟩⟩

theorem graph_moves (h : ShortArc K v n Y)
    (hb : ∀ i ≤ n, (v i).2 < B) (hy : B+2*d < Y)
    (hl : Rises K (v 0) Y) (hr : Rises K (v n) Y)
    (hk : 0 < k) (hx : ∀ i < k, (g i).1 < (g (i+1)).1)
    (h0 : (v 0).1 = (g 0).1) (hn : (v n).1 = (g k).1)
    (hp : (v 0).2 < (g 0).2) (hq : (v n).2 < (g k).2)
    (hband : ∀ i ≤ n, ∀ j ≤ k, (g j).2 ≤ (v i).2+d)
    (hc : ∀ z, OnChain g k z → ∀ u, OnChain v n (z.1,u) → u < z.2)
    (hz : OnChain (legs (v 0) (v n) g k) (k+2) z) :
    ∃ p, OnChain v n p ∧ Move K d p z := by
  have hnp : 0 < n := by
    have hlt : (v 0).1 < (v n).1 := by
      rw [h0,hn];exact graph_strict hx hk le_rfl
    by_contra! e
    rw [show n = 0 by omega] at hlt
    exact lt_irrefl _ hlt
  have hleft (z) (he : z ∈ segment ℝ (v 0) (g 0)) : ∃ p, OnChain v n p ∧ Move K d p z :=
    ⟨v 0,⟨0,hnp,left_mem_segment ..⟩,move_stem hl h0 hp (hband _ hnp.le _ hk.le)
      (by linarith [hb _ hnp.le]) he⟩
  have hright (z) (he : z ∈ segment ℝ (v n) (g k)) : ∃ p, OnChain v n p ∧ Move K d p z :=
    ⟨v n,⟨n-1,by omega,by rw [Nat.sub_add_cancel hnp];exact right_mem_segment ..⟩,
      move_stem hr hn hq (hband _ le_rfl _ le_rfl) (by linarith [hb _ le_rfl]) he⟩
  rcases legs_cases.mp hz with he|he|he
  · exact hleft z he
  · rcases graph_section hk hx he with rfl|rfl|⟨h1,h2⟩
    · exact hleft _ (right_mem_segment ..)
    · exact hright _ (right_mem_segment ..)
    refine move_above h hb hy hl hr (h0.trans_lt h1) (h2.trans_eq hn.symm) ?_
    intro u hu
    refine ⟨hc z he u hu,?_⟩
    obtain ⟨i,hi,he⟩ := he
    obtain ⟨j,hj,hu⟩ := hu
    have h3 := segment_y he
    have h4 := segment_y hu
    simp only at h4
    have e1 := hband _ hj.le _ hi.le
    have e2 := hband _ hj _ hi.le
    have e3 := hband _ hj.le _ hi
    have e4 := hband _ hj _ hi
    rcases h3 with h|h <;> rcases h4 with h'|h' <;> linarith
  · exact hright z (by rwa [segment_symm])

end SquareRootLimitPolyominoSitePerimeter.Regular
