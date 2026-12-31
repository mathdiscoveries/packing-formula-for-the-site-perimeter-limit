/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Retention

/-!
# Clearance between the new port and the middle of a fiber

The highest old point below the seam prevents any other moving
arc from reaching the space above the new graph. A terminal
portion ending at least d below the seam therefore stays clear
of all changes bounded by d.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Round Num
variable {a b n k : ℕ} {K : Polygon (ℝ × ℝ) a} {P : Polygon (ℝ × ℝ) b}
  {v g : ℕ → ℝ × ℝ} {x y Y B t d : ℝ}

theorem Move.origin_at_foot {p : ℝ × ℝ} (he : Move K d p (x,t))
    (hp : (x,y) ∈ K.boundary ℝ) (ht : y < t) (hu : t+d < Y)
    (hr : ∀ w, y < w → w < Y → (x,w) ∉ K.boundary ℝ) : p = (x,y) := by
  obtain ⟨h,hx,ha,hd⟩ := he
  change p.1 = x at hx
  change |t-p.2| ≤ d at ha
  rw [abs_le] at ha
  refine Prod.ext hx ?_
  change p.2 = y
  rcases lt_trichotomy p.2 y with h1|h1|h1
  · rcases hd with ⟨_,h2⟩|⟨h2,_⟩
    · exact False.elim (h2 _ h1 (by linarith) (by rwa [hx]))
    exact False.elim ((h1.trans ht).not_ge h2)
  · exact h1
  exact False.elim (hr _ h1 (by linarith) (by rwa [← hx]))

theorem end_clear (h : ShortArc K v n Y) (hb : ∀ i ≤ n, (v i).2 < B) (hy : B < Y)
    (hl : Rises K (v 0) Y) (hr : Rises K (v n) Y)
    (hx : ∀ i < k, (g i).1 < (g (i+1)).1)
    (h0 : (v 0).1 = (g 0).1) (hn : (v n).1 = (g k).1)
    (hc : ∀ z, OnChain g k z → ∀ u, OnChain v n (z.1,u) → u < z.2)
    (hp : ∀ z ∈ P.boundary ℝ, z ∈ K.boundary ℝ ∨
      OnChain (legs (v 0) (v n) g k) (k+2) z ∨
      ∃ p, ¬OnChain v n p ∧ Move K d p z)
    {i : ℕ} (hi : i < k) (hf : (g i).2 = (g (i+1)).2)
    (hxi : x ∈ Ioo (g i).1 (g (i+1)).1)
    (ht : (g i).2 < t) (ht' : t < Y) (hd : t+d < Y) :
    (x,t) ∈ polygonDisk K ∧ (x,t) ∉ P.boundary ℝ := by
  have h1 : (v 0).1 < x := by
    rw [h0]
    rcases Nat.eq_zero_or_pos i with e|e
    · rw [e] at hxi;exact hxi.1
    exact (graph_strict hx e hi.le).trans hxi.1
  have h2 : x < (v n).1 := by
    rw [hn]
    rcases (show i+1 ≤ k from hi).eq_or_lt with e|e
    · rw [← e];exact hxi.2
    exact hxi.2.trans (graph_strict hx e le_rfl)
  have h3 : 0 < n := by
    by_contra! e
    rw [show n = 0 by omega] at h2
    exact h1.not_ge h2.le
  obtain ⟨u,hu,hm⟩ := chain_top h3 h1.le h2.le
  have hu' : u < t := (hc _ (flat_on_chain hi hf (Ioo_subset_Icc_self hxi)) u hu).trans ht
  have inside (r : ℝ) (hr' : u < r) (hrt : r < Y) :
      (x,r) ∈ polygonDisk K ∧ (x,r) ∉ K.boundary ℝ :=
    pocket h.simple hb hy (fun z hz => Or.inl (h.follows z hz))
      (by rw [segment_symm];exact hl.toSegment) hr.toSegment (h.seam n le_rfl 0 (by omega))
      h1 h2 hrt (fun w hw => (hm w hw).trans_lt hr')
  refine ⟨(inside _ hu' ht').1,?_⟩
  intro he
  rcases hp _ he with e|e|⟨p,e,ep⟩
  · exact (inside _ hu' ht').2 e
  · rcases legs_cases.mp e with e|e|e
    · have := segment_x e;grind
    · exact ht.ne (segment_flat hf (graph_unique hx hi hxi e)).1.symm
    · have := segment_x e;grind
  have eq := ep.origin_at_foot (h.follows _ hu) hu' hd (fun w h1 h2 => (inside w h1 h2).2)
  exact e (eq.symm ▸ hu)

end SquareRootLimitPolyominoSitePerimeter.Regular
