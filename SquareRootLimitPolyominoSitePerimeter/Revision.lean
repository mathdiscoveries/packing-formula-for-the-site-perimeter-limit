/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Capacity

/-!
# Clearance conditions for the vertical pass

Move the boundary vertically by at most d. The middle of each
selected fiber is then protected by a trim of 2d, allowing d
each for the original transverse controls and the boundary move.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num
variable {a b k : ℕ} {Q : Packing a k} {P : Polygon (ℝ × ℝ) b}
  {d l r x y z : ℝ} {D : Finset ℝ}

/-- The properties of the new polygon used in copying and trimming. -/
structure Revision (Q : Packing a k) (P : Polygon (ℝ × ℝ) b) (d : ℝ) : Prop where
  simple : IsSimplePolygon P
  cost : polygonLength P ≤ polygonLength Q.polygon + 5*d
  moves : ∀ p ∈ P.boundary ℝ, p ∈ Q.polygon.boundary ℝ ∨ ∃ q, Move Q.polygon d q p
  preserve : ∀ R : MarkedRectangle, d < R.long → R.carrier ⊆ polygonDisk Q.polygon →
    (∀ p ∈ R.inner, p ∉ P.boundary ℝ) → R.carrier ⊆ polygonDisk P
  clear : ∀ j ∈ horizontal Q, ∀ p ∈ (Q.rect j).inner, p ∉ P.boundary ℝ
  keeps : ∀ j ∈ horizontal Q, ∀ p ∈ (Q.rect j).carrier, p ∈ Q.polygon.boundary ℝ → p ∈ P.boundary ℝ

theorem Revision.hold (h : Revision Q P d) (hd : 0 ≤ d)
    (hl : ∀ i, 2*d < (Q.rect i).long) : ∃ S, Held Q P d S := by
  choose S hs using keep Q hd hl
  refine ⟨S,fun i _ => hs i,fun i hi => (hs i).sub.trans
    (h.preserve _ (by linarith [hl i]) (Q.inside i) (h.clear _ hi)),?_⟩
  intro i hi hf
  have e := (hs i).port hf
  have hv := (hs i).vert.trans (Finset.mem_filter.mp hi).2
  simp only [MarkedRectangle.HasEndIn,hv,Bool.false_eq_true,ite_false] at e ⊢
  rcases e with e|e
  · left
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x = _ at hx
    subst x
    exact h.keeps _ hi _ ((hs i).sub ⟨⟨le_rfl,(S i).hx.le⟩,hy⟩) (e ⟨rfl,hy⟩)
  right
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change x = _ at hx
  subst x
  exact h.keeps _ hi _ ((hs i).sub ⟨⟨(S i).hx.le,le_rfl⟩,hy⟩) (e ⟨rfl,hy⟩)

theorem core_avoids (h : Controls Q.polygon D d) (hd : 0 ≤ d)
    (hc : Clear D l r) (hm : r-l ≤ d) (hx : x ∈ Ioo l r) (hz : z ∈ Ioo l r)
    {i : Fin k} (hi : i ∈ active Q x) (hy₀ : (Q.rect i).y₀+d < y) (hy₁ : y+d < (Q.rect i).y₁)
    {j : Fin k} (hj : (Q.rect j).vertical = false)
    {S : MarkedRectangle} (hs : Kept Q.polygon d (Q.rect j) S) :
    (z,y) ∉ S.inner := by
  intro he
  obtain ⟨hv,hi'⟩ := (Finset.mem_filter.mp hi).2
  have hne : i ≠ j := fun e => Bool.false_ne_true (hj.symm.trans (e ▸ hv))
  have ho : ∀ w ∈ Ioo l r, (w,y) ∉ Q.polygon.boundary ℝ :=
    fun w hw => (h.vertical Q hd hc hx i hi' hy₀ hy₁ hw).2
  have he' := hs.inner he
  refine Set.disjoint_left.mp (Q.disjoint i j hne)
    (show (x,y) ∈ (Q.rect i).inner from ⟨hi',by constructor <;> linarith⟩) ⟨?_,he'.2⟩
  rw [mem_Ioo] at hx hz
  have h1 : (Q.rect j).x₀ < z := he'.1.1
  have h2 : z < (Q.rect j).x₁ := he'.1.2
  constructor
  · rcases hs.left hj with e|e
    · have : S.x₀ < z := he.1.1
      linarith
    by_contra! ha
    exact ho _ ⟨by linarith,by linarith⟩ (e y he.2)
  rcases hs.right hj with e|e
  · have : z < S.x₁ := he.1.2
    linarith
  by_contra! ha
  exact ho _ ⟨by linarith,by linarith⟩ (e y he.2)

end SquareRootLimitPolyominoSitePerimeter.Regular
