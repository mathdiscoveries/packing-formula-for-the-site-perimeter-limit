/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Scheduled

/-!
# Scheduling both orientations of contact groups

Each directed arc is inserted in its original traversal order.
The local contact results apply to the final polygon, so every
surviving vertical sample can use the same polygon.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num
variable {a k m n g : ℕ} {Q : Packing a k} {γ : ℝ → ℝ × ℝ} {δ η d : ℝ}
  {D : Finset ℝ} {l r : ℝ} {x : ℕ → ℝ}

theorem PortGroup.times (G : PortGroup Q γ d η δ) :
    uIcc G.s G.t ⊆ Ioo 0 (polygonLength Q.polygon) := by
  have h := G.fence.times
  change uIcc G.s G.t ⊆ Ioo 0 (polygonLength (facing G.o Q.polygon)) at h
  rwa [facing_length] at h

theorem PortGroup.order (G : PortGroup Q γ d η δ) : (γ G.s).1 < (γ G.t).1 :=
  G.fence.order

theorem grouped (h : Timed Q.polygon γ)
    (G : Fin g → PortGroup Q γ (1/n) η δ) (T : Survey Q n g m x)
    (hm : Mesh D l r m x) (hw : ∀ i < m, x (i+1)-x i ≤ δ) (hl : l < r)
    (hb : ∀ i, l ≤ (Q.rect i).x₀ ∧ (Q.rect i).x₁ ≤ r)
    (hs : ∀ i j, i ≠ j → Disjoint (uIcc (G i).s (G i).t) (uIcc (G j).s (G j).t))
    (he : 0 < η) (hc : (2*(g:ℝ)+1)*(60*η) ≤ 5*(1/n))
    (hd : ∀ j, (γ (G j).s).1 ∈ D ∧ (γ (G j).t).1 ∈ D)
    (hr : ∀ j, (G j).records T j)
    (hu : ∀ i : Fin m, T.good i → ∀ z ∈ Ioo (x i) (x (i.val+1)), ∀ u ∈ active Q z,
        (Q.rect u).free → ∃ j, (G j).uses u z) :
    ∃ (b : ℕ) (P : Polygon (ℝ × ℝ) b), Revision Q P (1/n) ∧ T.contacts P := by
  let s := fun i => min (G i).s (G i).t
  let t := fun i => max (G i).s (G i).t
  have eq (i) : Icc (s i) (t i) = uIcc (G i).s (G i).t := rfl
  have hst (i) : s i < t i := by
    have e : (G i).s ≠ (G i).t := fun e => (G i).order.ne (by rw [e])
    unfold s t;grind
  have sched : Schedule (polygonLength Q.polygon) s t := by
    refine ⟨fun i => ((G i).times (left_mem_Icc.mpr (hst i).le)).1,
      fun i => ((G i).times (right_mem_Icc.mpr (hst i).le)).2,hst,hs⟩
  let goal := fun i (b : ℕ) (P : Polygon (ℝ × ℝ) b) => (G i).serves T P
  have work (j) : ∃ M w, Change Q γ (s j) (t j) (1/n) (60*η) w M ∧
      ∀ b P, Installed Q.polygon P (1/n) (γ '' Icc (s j) (t j)) w M → goal j b P := by
    have mem (z) (hz : z ∈ ({(G j).s,(G j).t} : Set ℝ)) : (γ z).1 ∈ Icc l r := by
      obtain ⟨i,hi,_⟩ := (G j).ends z hz
      have h1 := (Finset.mem_filter.mp hi).2.2
      exact ⟨(hb i).1.trans h1.1.le,h1.2.le.trans (hb i).2⟩
    obtain ⟨M,w,hw',hserv⟩ := (G j).service T j hm hw
      (hm.coordinate (hd j).1 (mem _ (by simp)) hl)
      (hm.coordinate (hd j).2 (mem _ (by simp)) hl) (hr j) (hd j).1 (hd j).2
    rw [eq]
    rcases le_total (G j).s (G j).t with e|e
    · unfold s t
      rw [min_eq_left e,max_eq_right e]
      exact ⟨M,w,hw',hserv⟩
    obtain ⟨v,hv,hv'⟩ := hw'.back
    unfold s t
    rw [min_eq_right e,max_eq_left e]
    exact ⟨M,v,hv,fun b P hp => hserv b P (hp.congr hv')⟩
  obtain ⟨b,P,hP,hg⟩ := scheduled h (by positivity) (by positivity) sched hc goal work
  refine ⟨b,P,hP,?_⟩
  intro i hi z hz u ha hf
  obtain ⟨j,hj⟩ := hu i hi _ ((T.data i).source z hz) u ha hf
  exact hg j i hi z hz u hj

end SquareRootLimitPolyominoSitePerimeter.Regular
