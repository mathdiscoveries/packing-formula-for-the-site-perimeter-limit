/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Revision

/-!
# Joining the free end to the protected middle

The clearance of the terminal portion is only needed up to
the level of the 2d trim. A paid fiber requires no terminal
portion.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num
variable {a b k : ℕ} {Q : Packing a k} {P : Polygon (ℝ × ℝ) b}
  {d l r u v : ℝ} {D : Finset ℝ}

/-- The free portion between the graph and the protected middle. -/
def Safe (Q : Packing a k) (P : Polygon (ℝ × ℝ) b) (x y : ℝ) :=
  (x,y) ∈ polygonDisk Q.polygon ∧ (x,y) ∉ P.boundary ℝ ∧
  ∀ j ∈ horizontal Q, (x,y) ∉ (Q.rect j).inner

/-- A replacement end, on either side of the rectangle. -/
def Dock (Q : Packing a k) (P : Polygon (ℝ × ℝ) b) (d u v : ℝ) (i : Fin k) :=
  ∃ t, Set.Icc u v ×ˢ {t} ⊆ P.boundary ℝ ∧
    (((Q.rect i).y₀ ≤ t ∧ t ≤ (Q.rect i).y₀+2*d ∧
      ∀ x ∈ Ioo u v, ∀ y, t < y → y ≤ (Q.rect i).y₀+2*d → Safe Q P x y) ∨
    ((Q.rect i).y₁-2*d ≤ t ∧ t ≤ (Q.rect i).y₁ ∧
      ∀ x ∈ Ioo u v, ∀ y, (Q.rect i).y₁-2*d ≤ y → y < t → Safe Q P x y))

theorem trim_slot (hd : 0 ≤ d) (i : Fin k) (hf : (Q.rect i).free → Dock Q P d u v i) :
    ∃ s t, (Q.rect i).y₀ ≤ s ∧ s ≤ (Q.rect i).y₀+2*d ∧
      (Q.rect i).y₁-2*d ≤ t ∧ t ≤ (Q.rect i).y₁ ∧
      ((Q.rect i).free → Set.Icc u v ×ˢ {s} ⊆ P.boundary ℝ ∨
        Set.Icc u v ×ˢ {t} ⊆ P.boundary ℝ) ∧
      ∀ x ∈ Ioo u v, ∀ y ∈ Ioo s t,
        ((Q.rect i).y₀+2*d < y ∧ y < (Q.rect i).y₁-2*d) ∨ Safe Q P x y := by
  by_cases h : (Q.rect i).free
  · obtain ⟨z,hz,⟨h1,h2,e⟩|⟨h1,h2,e⟩⟩ := hf h
    · refine ⟨_,_,h1,h2,le_rfl,by linarith,fun _ => Or.inl hz,?_⟩
      intro x hx y hy
      exact (lt_or_ge _ _).imp (fun ht => ⟨ht,hy.2⟩) (e x hx y hy.1)
    refine ⟨(Q.rect i).y₀+2*d,z,by linarith,le_rfl,h1,h2,fun _ => Or.inr hz,?_⟩
    intro x hx y hy
    exact (lt_or_ge _ _).imp (fun ht => ⟨hy.1,ht⟩) (fun ht => e x hx y ht hy.2)
  exact ⟨(Q.rect i).y₀+2*d,(Q.rect i).y₁-2*d,by linarith,le_rfl,le_rfl,by linarith,
    fun e => False.elim (h e),fun _ _ _ hy => Or.inl hy⟩

theorem Revision.copyAt {S : Fin k → MarkedRectangle} (h : Revision Q P d)
    (hs : Held Q P d S) (hd : 0 ≤ d) (hc : Controls Q.polygon D d)
    (hr : Clear D l r) (hm : r-l ≤ d) (C : Columns Q) (i : C.Idx)
    (hx : C.z i.1 ∈ Ioo l r) (hu : l ≤ C.l i.1) (hv : C.r i.1 ≤ r)
    (hl : 5*d < (Q.rect i.2).long)
    (hf : (Q.rect i.2).free → Dock Q P d (C.l i.1) (C.r i.1) i.2) :
    ∃ R, C.CopyAt P S (4*d) i R := by
  have hi := C.source i.1 i.2.property
  obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hi).2
  have e : (Q.rect i.2).long = (Q.rect i.2).y₁ - (Q.rect i.2).y₀ := ite_eq_left h1
  obtain ⟨s,t,h3,h4,h5,h6,hp,ht⟩ := trim_slot hd _ hf
  let R : MarkedRectangle := ⟨_,_,s,t,C.pos i.1,by linarith,true,(Q.rect i.2).free⟩
  have good : ∀ p ∈ R.inner, p ∈ polygonDisk Q.polygon ∧ p ∉ P.boundary ℝ ∧
      ∀ j ∈ horizontal Q, p ∉ (S j).inner := by
    rintro ⟨x,y⟩ ⟨hx',hy⟩
    rcases ht _ hx' _ hy with ⟨h7,h8⟩|⟨e1,e2,e3⟩
    · have hz : x ∈ Ioo l r := ⟨hu.trans_lt hx'.1,hx'.2.trans_le hv⟩
      exact ⟨(hc.vertical Q hd hr hx _ h2 (by linarith) (by linarith) hz).1,
        moved_core Q hc hd hr hx hz _ h2 (by linarith) (by linarith) h.moves hd,
        fun j hj => core_avoids hc hd hr hm hx hz hi (by linarith) (by linarith)
          (Finset.mem_filter.mp hj).2 (hs.kept _ hj)⟩
    exact ⟨e1,e2,fun j hj hy' => e3 _ hj ((hs.kept _ hj).inner hy')⟩
  have len : R.long = t-s := rfl
  refine ⟨R,rfl,rfl,rfl,rfl,h3,h6,by linarith,?_,hp,?_⟩
  · apply h.preserve R (by linarith) _ (fun z hz => (good z hz).2.1)
    exact (carrier_subset_closure_inner _).trans
      (closure_minimal (fun p hp => (good p hp).1) (closed_disk Q.simple))
  exact fun j hj => Set.disjoint_left.mpr fun p hp => (good p hp).2.2 j hj

end SquareRootLimitPolyominoSitePerimeter.Regular
