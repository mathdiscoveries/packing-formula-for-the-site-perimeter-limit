/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Draw

/-!
# Closing a subarc by the rest of the traversal

Rejoining the original pieces yields a polygon with the original
boundary. Its closed disk is therefore the same, regardless of
the starting time or the direction of the traversal.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round
variable {a b k m n : ℕ} {K : Polygon (ℝ × ℝ) a} {γ : ℝ → ℝ × ℝ}
    {s t : ℝ} {v : ℕ → ℝ × ℝ}

/-- Complementary chain meeting the directed arc only at its ends. -/
def Outside (K : Polygon (ℝ × ℝ) a) (γ : ℝ → ℝ × ℝ)
    (s t : ℝ) (w : ℕ → ℝ × ℝ) (m : ℕ) :=
  2 ≤ m ∧ Arc w m ∧ w 0 = γ t ∧ w m = γ s ∧
    (∀ p, p ∈ K.boundary ℝ ↔ p ∈ γ '' uIcc s t ∨ OnChain w m p) ∧
    ∀ p ∈ γ '' uIcc s t, OnChain w m p → p = γ s ∨ p = γ t

theorem Timed.outside_lt (h : Timed K γ) (hs : 0 < s) (hst : s < t)
    (ht : t < polygonLength K) : ∃ m w, Outside K γ s t w m := by
  obtain ⟨m,u,hu⟩ := h.part (hs.trans hst).le ht le_rfl (Or.inl (hs.trans hst).ne')
  obtain ⟨n,v,hv⟩ := h.part le_rfl hs (hst.trans ht).le (Or.inr (hst.trans ht).ne)
  have e := hu.right.trans (h.loop.trans hv.left.symm)
  have meet (p) (hp : OnChain u m p) (hp' : OnChain v n p) : p = u m := by
    obtain ⟨x,hx,rfl⟩ := (hu.image _).mp hp
    obtain ⟨y,hy,he⟩ := (hv.image _).mp hp'
    obtain ⟨_,ex⟩ := h.unique _ _ hy.1 (hy.2.trans_lt (hst.trans_le hx.1)) hx.2 he
    rw [ex,hu.right]
  have hm := hu.arc.pos
  have hn := hv.arc.pos
  refine ⟨m+n,splice u v m,by omega,hu.arc.append hv.arc e meet,
    (splice_left e (Nat.zero_le _)).trans hu.left,(splice_right ..).trans hv.right,?_,?_⟩
  · intro p
    rw [← h.image,uIcc_of_lt hst,splice_chain e,hv.image,hu.image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rcases le_total x s with h|h
      · exact Or.inr (Or.inr ⟨_,⟨hx.1,h⟩,rfl⟩)
      rcases le_total x t with e|e
      · exact Or.inl ⟨_,⟨h,e⟩,rfl⟩
      exact Or.inr (Or.inl ⟨_,⟨e,hx.2⟩,rfl⟩)
    rintro (⟨x,⟨h1,h2⟩,rfl⟩|⟨x,⟨h1,h2⟩,rfl⟩|⟨x,⟨h1,h2⟩,rfl⟩) <;>
      exact ⟨x,⟨by linarith,by linarith⟩,rfl⟩
  intro p hp hp'
  rw [uIcc_of_lt hst] at hp
  rw [splice_chain e,hv.image,hu.image] at hp'
  obtain ⟨x,⟨hx,hx'⟩,rfl⟩ := hp
  rcases hp' with ⟨y,⟨hy,hy'⟩,he⟩|⟨y,⟨hy,hy'⟩,he⟩
  · right
    rcases (hx'.trans hy).eq_or_lt with e'|e'
    · exact congrArg γ (by linarith)
    exact False.elim ((hs.trans_le hx).ne' (h.unique _ _ (hs.le.trans hx) e' hy' he.symm).1)
  left
  rcases (hy'.trans hx).eq_or_lt with e'|e'
  · exact congrArg γ (by linarith)
  exact False.elim ((hx'.trans_lt ht).ne (h.unique _ _ hy e' (hx'.trans ht.le) he).2)

theorem Timed.outside (h : Timed K γ) (hs : s ∈ Ioo 0 (polygonLength K))
    (ht : t ∈ Ioo 0 (polygonLength K)) (he : s ≠ t) : ∃ m w, Outside K γ s t w m := by
  rcases lt_or_gt_of_ne he with e|e
  · exact h.outside_lt hs.1 e ht.2
  obtain ⟨m,v,hm,hv,h1,h2,h3,h4⟩ := h.outside_lt ht.1 e hs.2
  obtain ⟨w,hw,he,he',hc,_⟩ := hv.back
  refine ⟨m,w,hm,hw,he.trans h2,he'.trans h1,fun p => ?_,?_⟩
  · rw [hc,uIcc_comm,h3]
  intro p hp hp'
  rw [uIcc_comm] at hp
  exact (h4 p hp ((hc p).mp hp')).symm

/-- Transport a packing to a polygon with the same boundary. -/
def repath (Q : Packing a k) (P : Polygon (ℝ × ℝ) b) (hs : IsSimplePolygon P)
    (he : P.boundary ℝ = Q.polygon.boundary ℝ) : Packing b k where
  polygon := P
  rect := Q.rect
  simple := hs
  inside i := by rw [polygonDisk,he];exact Q.inside i
  disjoint := Q.disjoint
  freeEnd i := by rw [he];exact Q.freeEnd i

theorem Piece.close {Q : Packing a k} (h : Timed Q.polygon γ)
    (hs : s ∈ Ioo 0 (polygonLength Q.polygon)) (ht : t ∈ Ioo 0 (polygonLength Q.polygon))
    (he : s ≠ t) (hv : Piece γ s t v n) :
    ∃ m w, ∃ R : Packing (n+m) k, R.rect = Q.rect ∧
      R.polygon.boundary ℝ = Q.polygon.boundary ℝ ∧ v 0 = w m ∧ v n = w 0 ∧
      (∀ p, OnChain w m p → p ∈ Q.polygon.boundary ℝ) ∧
      (∀ p, OnChain v n p → OnChain w m p → p = v 0 ∨ p = v n) ∧
      ∀ z, winding R.polygon z = chainWind v 0 n z + chainWind w 0 m z := by
  obtain ⟨m,w,hm,hw,h1,h2,h3,h4⟩ := h.outside hs ht he
  have e1 := hv.right.trans h1.symm
  have e2 := h2.trans hv.left.symm
  have hn := hv.arc.pos
  have hc (p) (hp : OnChain v n p) (hp' : OnChain w m p) : p = v 0 ∨ p = v n := by
    rw [hv.left,hv.right]
    exact h4 _ ((hv.image _).mp hp) hp'
  have hP := splice_simple hv.arc hw (by omega) e1 e2 hc
  have e : (chainPoly (splice v w n) (n+m)).boundary ℝ = Q.polygon.boundary ℝ := by
    ext p
    rw [splice_boundary e1 e2,h3,hv.image]
  exact ⟨m,w,repath Q _ hP e,rfl,e,e2.symm,e1,fun p hp => (h3 _).mpr (Or.inr hp),
    hc,splice_wind e1 e2⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
