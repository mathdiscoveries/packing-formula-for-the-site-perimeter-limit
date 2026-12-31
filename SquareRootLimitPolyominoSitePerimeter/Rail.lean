/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Direction

/-!
# Ordered cuts at arbitrary transverse coordinates

Between two rising fibers, use the highest old point on each
vertical line. It too has access to the seam. Trapping between
two such fibers gives the order along the parameter interval.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num
variable {a m : ℕ} {K : Polygon (ℝ × ℝ) a} {γ : ℝ → ℝ × ℝ}
    {s t Y B x : ℝ} {v : ℕ → ℝ × ℝ}

/-- A portion of the traversal with rising extremes, strictly
below a seam accessible throughout its transverse projection. -/
structure Rail (K : Polygon (ℝ × ℝ) a) (γ : ℝ → ℝ × ℝ) (s t B Y : ℝ) : Prop where
  simple : IsSimplePolygon K
  timed : Timed K γ
  times : uIcc s t ⊆ Ioo 0 (polygonLength K)
  below : ∀ i ∈ uIcc s t, (γ i).2 < B
  high : B < Y
  order : (γ s).1 < (γ t).1
  left : Rises K (γ s) Y
  right : Rises K (γ t) Y
  seam : ∀ i ∈ uIcc s t, ∀ j ∈ uIcc s t, ∀ x ∈ uIcc (γ i).1 (γ j).1,
    (x,Y) ∈ polygonDisk K ∧ (x,Y) ∉ K.boundary ℝ

namespace Rail
variable (h : Rail K γ s t B Y)
include h

theorem part : ∃ m v, Piece γ s t v m :=
  h.timed.pieceOpen (h.times left_mem_uIcc) (h.times right_mem_uIcc)
    (fun e => h.order.ne (by rw [e]))

theorem short (hv : Piece γ s t v m) :
    ShortArc K v m Y ∧ ∀ i ≤ m, (v i).2 < B := by
  have mem (i) (hi : i ≤ m) := (hv.image _).mp (hv.arc.vertex i hi)
  have low (i) (hi : i ≤ m) : (v i).2 < B := by
    obtain ⟨u,hu,he⟩ := mem i hi
    rw [← he];exact h.below _ hu
  refine ⟨⟨h.simple,fun i hi => (low i hi).trans h.high,?_,hv.arc.unique,?_⟩,low⟩
  · intro p hp
    obtain ⟨u,_,rfl⟩ := (hv.image _).mp hp
    exact h.timed.stays _
  intro i hi j hj
  obtain ⟨u,hu,e⟩ := mem i hi
  obtain ⟨w,hw,e'⟩ := mem j hj
  rw [← e,← e']
  rintro ⟨x,y⟩ hz
  have : y = Y := by have := Round.segment_y hz;grind
  subst y
  exact (h.seam u hu w hw x (mem_uIcc.mpr (Round.segment_x hz))).1

theorem sub {u w : ℝ} (hu : u ∈ uIcc s t) (hw : w ∈ uIcc s t)
    (h1 : Rises K (γ u) Y) (h2 : Rises K (γ w) Y)
    (he : (γ u).1 < (γ w).1) : Rail K γ u w B Y :=
  have sub := uIcc_subset_uIcc hu hw
  ⟨h.simple,h.timed,sub.trans h.times,fun _ hi => h.below _ (sub hi),h.high,he,h1,h2,
    fun _ hi _ hj => h.seam _ (sub hi) _ (sub hj)⟩

theorem trapped {p : ℝ × ℝ} (hp : Rises K p Y)
    (hx : (γ s).1 < p.1) (hx' : p.1 < (γ t).1) : p ∈ γ '' uIcc s t := by
  obtain ⟨m,v,hv⟩ := h.part
  obtain ⟨hs,hb⟩ := h.short hv
  apply (hv.image p).mp
  exact hp.trapped h.simple hb h.high hs.follows (by rw [hv.left];exact h.left)
    (by rw [hv.right];exact h.right) (hs.seam m le_rfl 0 (by omega))
    (by rwa [hv.left]) (by rwa [hv.right])

theorem cut (hx : x ∈ Icc (γ s).1 (γ t).1) :
    ∃ u ∈ uIcc s t, (γ u).1 = x ∧ Rises K (γ u) Y := by
  rcases hx.1.eq_or_lt with he|hl
  · exact ⟨_,left_mem_uIcc,he,h.left⟩
  rcases hx.2.eq_or_lt with he|hr
  · exact ⟨_,right_mem_uIcc,he.symm,h.right⟩
  obtain ⟨m,v,hv⟩ := h.part
  obtain ⟨hs,hb⟩ := h.short hv
  rw [← hv.left] at hl
  rw [← hv.right] at hr
  obtain ⟨y,hy,hm⟩ := chain_top hv.arc.pos hl.le hr.le
  obtain ⟨u,hu,he⟩ := (hv.image _).mp hy
  have hy' := h.below u hu
  rw [he] at hy'
  refine ⟨u,hu,congrArg Prod.fst he,?_⟩
  rw [he]
  refine ⟨hs.follows _ hy,hy'.trans h.high,?_⟩
  intro z hz hz'
  rcases hz'.eq_or_lt with rfl|hz'
  · rw [hv.left] at hl
    rw [hv.right] at hr
    exact h.seam s left_mem_uIcc t right_mem_uIcc x (mem_uIcc_of_le hl.le hr.le)
  exact pocket h.simple hb h.high (fun p hp => Or.inl (hs.follows p hp))
    (by rw [segment_symm,hv.left];exact h.left.toSegment)
    (by rw [hv.right];exact h.right.toSegment)
    (hs.seam m le_rfl 0 (by omega)) hl hr hz' (fun w hw => (hm w hw).trans_lt hz)

theorem before {u w : ℝ} (hu : u ∈ uIcc s t) (hw : w ∈ uIcc s t)
    (h1 : Rises K (γ u) Y) (h2 : Rises K (γ w) Y)
    (hl : (γ s).1 < (γ u).1) (he : (γ u).1 < (γ w).1) :
    u ∈ uIcc s w := by
  have sub := h.sub left_mem_uIcc hw h.left h2 (hl.trans he)
  obtain ⟨z,hz,hzu⟩ := sub.trapped h1 hl he
  exact h.timed.inj (sub.times hz) (h.times hu) hzu ▸ hz

end Rail
end SquareRootLimitPolyominoSitePerimeter.Regular
