/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ChooseEnds

/-!
# Disjointness of the selected time intervals

In the same window opposite groups have different stem
abscissas. Neither can contain a stem point of the other by
the exclusion of contacts in the opposite direction.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num
variable {a k n p : ℕ} {Q : Packing a k} {γ : ℝ → ℝ × ℝ}
  {W : WindowData Q γ n p}
  {G H : PortGroup Q γ (1/n) (allowance n p) (pitch p)}
  {i j : Label p} {u v : ℝ}

theorem face_tip (o o' : Bool) (R : MarkedRectangle) (he : o ≠ o') :
    height o (endOf o' R) = (faceRect o R).y₁ := by
  cases o <;> cases o' <;> first | rfl | exact False.elim (he rfl)

theorem PortGroup.excludes (h : G.o ≠ H.o) (hu : u ∈ ({H.s,H.t} : Set ℝ))
    (hne : ∀ v ∈ ({G.s,G.t} : Set ℝ), (γ u).1 ≠ (γ v).1) :
    u ∉ uIcc G.s G.t := by
  intro ht
  obtain ⟨i,hi,hp,he⟩ := H.ends u hu
  have h1 := hne G.s (by simp)
  have h2 := hne G.t (by simp)
  have h3 := G.fence.other (p := mirror G.o (γ u)) ⟨u,ht,rfl⟩
    (fun e => h1 (by have he := congrArg Prod.fst e;exact he)) (fun e => h2 (by have he := congrArg Prod.fst e;exact he))
  have h4 := (Finset.mem_filter.mp (show i ∈ active (face G.o Q) (γ u).1 by
    rwa [facing_active])).2
  exact h3.2 i h4.1 h4.2 h1 h2 ((congrArg (height G.o) he).trans (face_tip _ _ _ h))

namespace WindowData.Selected

theorem lower_upper (h : W.Selected i G) (h' : W.Selected j H)
    (he : i.1 = j.1) (hi : i.2 = false) (hj : j.2 = true)
    (hu : u ∈ ({G.s,G.t} : Set ℝ)) (hv : v ∈ ({H.s,H.t} : Set ℝ)) :
    (γ u).1 ≠ (γ v).1 := by
  have hh : W.pool i = positions Q γ j.1 false := by
    ext x;simp [pool,hi,he]
  have hl := (h.close hu).2
  rw [hh] at hl
  have hr := (h'.close hv).1.2 hj
  exact fun e => hl (by rwa [e])

theorem disjoint (h : W.Selected i G) (h' : W.Selected j H) (hne : i ≠ j) :
    Disjoint (uIcc G.s G.t) (uIcc H.s H.t) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have he := window_sep (window_part h.left h.right hz) (window_part h'.left h'.right hz')
  have hd : i.2 ≠ j.2 := fun e => hne (Prod.ext he e)
  have ho : G.o ≠ H.o := by rw [h.dir,h'.dir];exact hd
  have diff (u) (hu : u ∈ ({G.s,G.t} : Set ℝ)) (v) (hv : v ∈ ({H.s,H.t} : Set ℝ)) :
      (γ u).1 ≠ (γ v).1 := by
    cases e : i.2
    · exact h.lower_upper h' he e (by grind) hu hv
    exact (h'.lower_upper h he.symm (by grind) e hv hu).symm
  have h1 := PortGroup.excludes ho.symm (u := G.s) (by simp) (diff _ (by simp))
  have h2 := PortGroup.excludes ho.symm (u := G.t) (by simp) (diff _ (by simp))
  have h3 := PortGroup.excludes ho (u := H.s) (by simp)
    (fun t ht => (diff _ ht _ (by simp)).symm)
  have h4 := PortGroup.excludes ho (u := H.t) (by simp)
    (fun t ht => (diff _ ht _ (by simp)).symm)
  simp only [mem_uIcc] at hz hz' h1 h2 h3 h4
  grind

theorem use (h : W.Selected j G) {z : ℝ} {b : Fin k} (hz : z ∈ W.pool j)
    (he : away (margin n p) (W.pool j) z) (hi : b ∈ active Q z)
    (hp : Port Q j.2 b) (hu : u ∈ window j.1) (hy : (γ u).2 = endOf j.2 (Q.rect b)) :
    G.uses b z := by
  refine ⟨?_,h.span hz he,hi⟩
  unfold PortGroup.member
  rw [h.dir,h.top,← hy]
  have hb := W.band j.2 hu
  exact ⟨hp,hb.1,hb.2.le⟩

end WindowData.Selected
end SquareRootLimitPolyominoSitePerimeter.Regular
