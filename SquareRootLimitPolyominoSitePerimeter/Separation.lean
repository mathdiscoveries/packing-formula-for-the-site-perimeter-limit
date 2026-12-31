/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Approximation

/-!
# Horizontal obstructions at a vertical group

At a height strictly below the seam, an open horizontal segment
missing the arc and the two outer fibers cannot enter the pocket
from beyond the projection of the arc. Apply this to a horizontal
rectangle with the two supporting vertical rectangles as barriers.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round
variable {a k n : ℕ} {v : ℕ → ℝ × ℝ} {Y B l r x y : ℝ}

theorem arch_bounds (hv : ∀ i ≤ n, (v i).1 ∈ Icc l r)
    (h : winding (chainPoly (arch v n Y) (n+3)) (x,y) ≠ 0) :
    x ∈ Icc l r := by
  have hx (i) (hi : i ≤ n+3) : (arch v n Y i).1 ∈ Icc l r := by
    unfold arch
    split
    · exact hv i (by omega)
    split
    · exact hv n le_rfl
    split <;> exact hv 0 (by omega)
  have seg (i) (hi : i < n+3) (w) (hw : (w,y) ∈ segment ℝ (arch v n Y i) (arch v n Y (i+1))) :
      w ∈ Icc l r := by
    have := segment_x hw
    have := hx i hi.le
    have := hx _ hi
    simp only [mem_Icc] at *
    grind
  rw [winding_chainPoly (arch_loop v n Y)] at h
  constructor
  · by_contra! he
    apply h
    rw [chainWind_right (Nat.zero_le _) (fun i _ hi w hw => he.trans_le (seg i hi w hw).1),
      arch_loop,sub_self]
  · by_contra! he
    exact h (chainWind_left fun i _ hi w hw => ((seg i hi w hw).2.trans he.le))

theorem arch_open (hv : ∀ i ≤ n, (v i).2 < B) (hy : B < Y)
    (hx : (v 0).1 < x) (hx' : x < (v n).1) (hu : y < Y)
    (h : ∀ w : ℝ, OnChain v n (x,w) → w < y) :
    winding (chainPoly (arch v n Y) (n+3)) (x,y) = 1 := by
  let P := chainPoly (arch v n Y) (n+3)
  have hoff : segment ℝ (x,y) (x,B) ⊆ (P.boundary ℝ)ᶜ := by
    rintro ⟨z,w⟩ hp he
    have e : z = x := by have := segment_x hp;grind
    subst z
    have hw := segment_y hp
    rcases arch_cases he with hc|hc|hc|hc
    · have h1 := h w hc
      obtain ⟨i,hi,hh⟩ := hc
      have := segment_y hh
      have := hv _ hi.le
      have := hv (i+1) hi
      grind
    · have := segment_x hc;grind
    · have := segment_y hc;grind
    · have := segment_x hc;grind
  exact (winding_const P (convex_segment _ _).isPreconnected hoff
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)).trans
      (arch_wind (fun i hi => (hv i hi).le) hy hx hx')

theorem arch_span {s t : ℝ} (hv : ∀ i ≤ n, (v i).1 ∈ Icc l r)
    (hw : winding (chainPoly (arch v n Y) (n+3)) (x,y) ≠ 0)
    (hx : x ∈ Ioo s t)
    (hoff : ∀ u ∈ Ioo s t, (u,y) ∉ (chainPoly (arch v n Y) (n+3)).boundary ℝ) :
    t-s ≤ r-l := by
  let P := chainPoly (arch v n Y) (n+3)
  let T := (fun u => (u,y)) '' Ioo s t
  have ht : IsPreconnected T := isPreconnected_Ioo.image _ (by fun_prop)
  have hh : T ⊆ (P.boundary ℝ)ᶜ := by rintro _ ⟨u,hu,rfl⟩;exact hoff u hu
  have hsub : Ioo s t ⊆ Icc l r := by
    intro u hu
    apply arch_bounds (Y := Y) (y := y) hv
    rw [winding_const P ht hh (show (u,y) ∈ T from ⟨u,hu,rfl⟩)
      (show (x,y) ∈ T from ⟨x,hx,rfl⟩)]
    exact hw
  have he := hx.1.trans hx.2
  have hcl := closure_minimal hsub isClosed_Icc
  rw [closure_Ioo he.ne] at hcl
  exact sub_le_sub (hcl ⟨he.le,le_rfl⟩).2 (hcl ⟨le_rfl,he.le⟩).1

/-- A stem runs inside a vertical rectangle except for its foot on the arc. -/
def Stem (Q : Packing a k) (p : ℝ × ℝ) (Y : ℝ) : Prop :=
  p ∈ Q.polygon.boundary ℝ ∧ ∃ i, (Q.rect i).vertical = true ∧
    ∀ t, p.2 < t → t ≤ Y → (p.1,t) ∈ (Q.rect i).inner

theorem Stem.avoids {Q : Packing a k} {p : ℝ × ℝ} (hs : Stem Q p Y)
    {j : Fin k} (hj : (Q.rect j).vertical = false)
    {z : ℝ × ℝ} (hz : z ∈ (Q.rect j).inner) (hy : p.2 < Y) :
    z ∉ segment ℝ p (p.1,Y) := by
  intro he
  obtain ⟨hp,i,hi,hs⟩ := hs
  have e : z.1 = p.1 := by have := segment_x he; grind
  have e' : p.2 ≤ z.2 ∧ z.2 ≤ Y := by have := segment_y he; grind
  rcases e'.1.eq_or_lt with h|h
  · exact avoid_inner Q j (show z ∈ Q.polygon.boundary ℝ by rw [Prod.ext e h.symm];exact hp) hz
  have hne : i ≠ j := fun h => Bool.false_ne_true (hj.symm.trans (h ▸ hi))
  exact Set.disjoint_left.mp (Q.disjoint i j hne)
    (show z ∈ (Q.rect i).inner by simpa only [← e,Prod.mk.eta] using hs _ h e'.2) hz

theorem horizontal_clear (Q : Packing a k)
    (hv : ∀ i ≤ n, (v i).1 ∈ Icc l r) (hb : ∀ i ≤ n, (v i).2 < B) (hy : B < Y)
    (hf : ∀ p, OnChain v n p → p ∈ Q.polygon.boundary ℝ)
    (hl : Stem Q (v 0) Y) (hr : Stem Q (v n) Y)
    (hx : (v 0).1 < x) (hx' : x < (v n).1) (hu : y < Y)
    (h : ∀ w : ℝ, OnChain v n (x,w) → w < y)
    (j : Fin k) (hj : (Q.rect j).vertical = false) (hw : r-l < (Q.rect j).long) :
    (x,y) ∉ (Q.rect j).inner := by
  intro hz
  rw [MarkedRectangle.long,ite_eq_right (by simp [hj])] at hw
  refine hw.not_ge (arch_span hv ((arch_open hb hy hx hx' hu h).trans_ne one_ne_zero) hz.1 ?_)
  intro u heu he
  have iz : (u,y) ∈ (Q.rect j).inner := ⟨heu,hz.2⟩
  rcases arch_cases he with e|e|e|e
  · exact avoid_inner Q j (hf _ e) iz
  · exact hr.avoids hj iz ((hb n le_rfl).trans hy) e
  · have := segment_y e;grind
  · rw [segment_symm] at e
    exact hl.avoids hj iz ((hb 0 (by omega)).trans hy) e

end SquareRootLimitPolyominoSitePerimeter.Regular
