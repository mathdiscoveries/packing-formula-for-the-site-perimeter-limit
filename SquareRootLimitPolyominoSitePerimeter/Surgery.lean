/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.GraphArc

/-!
# Local replacement of an upward-facing group

A graph strictly above the old arc in each open vertical section
can be connected back to the endpoints along the outer fibers.
The resulting simple polygon agrees in winding with the old one
above the seam, and the new graph is on its boundary.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round
variable {a k n m : ℕ} {v w g : ℕ → ℝ × ℝ} {K : Polygon (ℝ × ℝ) a}
  {Y B : ℝ}

theorem stem_clear {p z : ℝ × ℝ} (h : Rises K p Y) (hx : p.1 = z.1)
    (hy : p.2 < z.2) (hu : z.2 < Y) :
    ∀ t ∈ segment ℝ p z, t ∈ K.boundary ℝ → t = p := by
  intro t ht hb
  have he : t.1 = p.1 := by have := segment_x ht;grind
  have he' : p.2 ≤ t.2 ∧ t.2 ≤ z.2 := by have := segment_y ht;grind
  rcases he'.1.eq_or_lt with e|e
  · exact Prod.ext he e.symm
  exact False.elim ((h.2.2 t.2 e (he'.2.trans hu.le)).2 (by rwa [← he]))

theorem graph_section (hn : 0 < k) (hx : ∀ i < k, (g i).1 < (g (i+1)).1)
    {p : ℝ × ℝ} (hp : OnChain g k p) :
    p = g 0 ∨ p = g k ∨ (g 0).1 < p.1 ∧ p.1 < (g k).1 := by
  obtain ⟨i,hi,h⟩ := hp
  have h1 := segment_x h
  have h2 := hx i hi
  have he := fun i e => (hx i e).le
  have ha : p = g 0 ∨ (g 0).1 < p.1 := by
    rcases Nat.eq_zero_or_pos i with rfl|h0
    · by_cases h' : p.1 = (g 0).1
      · exact Or.inl (same_abscissa h2.ne h (left_mem_segment ..) h')
      right;grind
    have := ordered_disjoint (x := fun j => (g j).1) he h0 hi.le
    have := hx 0 hn
    right;grind
  rcases ha with h'|h'
  · exact Or.inl h'
  right
  rcases (show i+1 ≤ k from hi).eq_or_lt with rfl|hs
  · by_cases h'' : p.1 = (g (i+1)).1
    · exact Or.inl (same_abscissa h2.ne h (right_mem_segment ..) h'')
    right;grind
  have := ordered_disjoint (x := fun j => (g j).1) he hs le_rfl
  have := hx _ hs
  right;grind

theorem replacement_clear (h : ShortArc K v n Y) (hb : ∀ i ≤ n, (v i).2 < B) (hy : B < Y)
    (hl : Rises K (v 0) Y) (hr : Rises K (v n) Y)
    (hk : 0 < k) (hx : ∀ i < k, (g i).1 < (g (i+1)).1)
    (h0 : (v 0).1 = (g 0).1) (hn : (v n).1 = (g k).1)
    (hp : (v 0).2 < (g 0).2) (hq : (v n).2 < (g k).2)
    (ht : ∀ i ≤ k, (g i).2 < Y)
    (hc : ∀ z, OnChain g k z → ∀ u, OnChain v n (z.1,u) → u < z.2) :
    ∀ z, OnChain (legs (v 0) (v n) g k) (k+2) z → z ∈ K.boundary ℝ →
      z = v 0 ∨ z = v n := by
  have h1 := stem_clear hl h0 hp (ht 0 (by omega))
  have h2 := stem_clear hr hn hq (ht k le_rfl)
  intro z hz hK
  rcases legs_cases.mp hz with he|he|he
  · exact Or.inl (h1 _ he hK)
  · rcases graph_section hk hx he with rfl|rfl|⟨u,t⟩
    · exact Or.inl (h1 _ (right_mem_segment ..) hK)
    · exact Or.inr (h2 _ (right_mem_segment ..) hK)
    have hY : z.2 < Y := by
      obtain ⟨i,hi,hz'⟩ := he
      have := ht _ hi.le
      have := ht _ hi
      have := segment_y hz'
      grind
    exact False.elim ((pocket h.simple hb hy (fun p e => Or.inl (h.follows p e))
      (by rw [segment_symm];exact hl.toSegment) hr.toSegment (h.seam n le_rfl 0 (by omega))
      (h0.trans_lt u) (t.trans_eq hn.symm) hY (hc z he)).2 hK)
  · rw [segment_symm] at he
    exact Or.inr (h2 _ he hK)

theorem chain_above {z : ℝ × ℝ} (ht : ∀ i ≤ k, (g i).2 < z.2) :
    chainWind g 0 k z = 0 := by
  apply chainWind_left
  intro i _ hi u hu
  have := ht _ hi.le
  have := ht _ hi
  have := segment_y hu
  grind

theorem rejoin_graph (h : ShortArc K v n Y) (hb : ∀ i ≤ n, (v i).2 < B) (hy : B < Y)
    (hl : Rises K (v 0) Y) (hr : Rises K (v n) Y)
    (hk : 0 < k) (hx : ∀ i < k, (g i).1 < (g (i+1)).1)
    (h0 : (v 0).1 = (g 0).1) (hn : (v n).1 = (g k).1)
    (hp : (v 0).2 < (g 0).2) (hq : (v n).2 < (g k).2)
    (ht : ∀ i ≤ k, (g i).2 < Y)
    (hc : ∀ z, OnChain g k z → ∀ u, OnChain v n (z.1,u) → u < z.2)
    (hw : Arc w m) (h1 : v n = w 0) (h2 : w m = v 0)
    (hwK : ∀ p, OnChain w m p → p ∈ K.boundary ℝ)
    (hs : ∀ z, winding K z = chainWind v 0 n z + chainWind w 0 m z) :
    ∃ P : Polygon (ℝ × ℝ) (k+2+m), IsSimplePolygon P ∧
      polygonLength P = time g k + ((g 0).2-(v 0).2) + ((g k).2-(v n).2) + time w m ∧
      (∀ z, z ∈ P.boundary ℝ ↔ OnChain (legs (v 0) (v n) g k) (k+2) z ∨ OnChain w m z) ∧
      ∀ z : ℝ × ℝ, Y ≤ z.2 → winding P z = winding K z := by
  let f := legs (v 0) (v n) g k
  have he : f (k+2) = w 0 := (legs_last ..).trans h1
  have he' : w m = f 0 := h2
  have ha : Arc f (k+2) := legs_arc hk hx h0 hn hp hq
  have hi := replacement_clear h hb hy hl hr hk hx h0 hn hp hq ht hc
  refine ⟨chainPoly (splice f w (k+2)) (k+2+m),splice_simple ha hw (by omega) he he' ?_,
    ?_,splice_boundary he he',?_⟩
  · intro p hpf hpw
    rw [show f (k+2) = v n from legs_last ..]
    exact hi p hpf (hwK _ hpw)
  · rw [splice_length he he',show time f (k+2) = _ from legs_length h0 hn hp hq]
  · intro z hz
    have hf : ∀ i ≤ k+2, (f i).2 < z.2 := by
      rintro (_|i) hi'
      · exact (h.below 0 (by omega)).trans_le hz
      rcases (show i ≤ k+1 by omega).eq_or_lt with rfl|h'
      · rw [show f (k+2) = _ from legs_last ..]
        exact (h.below n le_rfl).trans_le hz
      rw [show f (i+1) = _ from legs_mid _ _ _ (Nat.le_of_lt_succ h')]
      exact (ht _ (by omega)).trans_le hz
    rw [splice_wind he he',hs,chain_above hf,chain_above (fun i hi => (h.below i hi).trans_le hz)]

end SquareRootLimitPolyominoSitePerimeter.Regular
