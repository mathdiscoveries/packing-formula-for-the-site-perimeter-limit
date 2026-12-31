/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RaisedPort

/-!
# Reflecting a polygon and its packing across the horizontal axis

Both the inside test and the contact condition are preserved by
this coordinate change.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num
variable {a k : ℕ} {K : Polygon (ℝ × ℝ) a} {γ : ℝ → ℝ × ℝ}

noncomputable section
variable (o : Bool)

/-- Polygon in coordinates selected by the vertical end. -/
def facing (K : Polygon (ℝ × ℝ) a) : Polygon (ℝ × ℝ) a :=
  ⟨fun i => mirror o (K i)⟩

theorem facing_edge (K : Polygon (ℝ × ℝ) a) (i : Fin a) (p : ℝ × ℝ) :
    p ∈ (facing o K).edgeSet ℝ i ↔ mirror o p ∈ K.edgeSet ℝ i := by
  rw [edgeSet_eq,edgeSet_eq]
  simpa [facing] using (mirror_segment o (z := mirror o p) (p := K i) (q := K (finRotate a i)))

theorem facing_boundary (K : Polygon (ℝ × ℝ) a) (p : ℝ × ℝ) :
    p ∈ (facing o K).boundary ℝ ↔ mirror o p ∈ K.boundary ℝ := by
  simp only [Polygon.boundary,mem_iUnion,facing_edge]

theorem facing_length (K : Polygon (ℝ × ℝ) a) : polygonLength (facing o K) = polygonLength K := by
  simp [polygonLength_eq_sum_dist,facing,mirror_dist]

theorem facing_simple (h : IsSimplePolygon K) : IsSimplePolygon (facing o K) := by
  refine ⟨h.1,fun i hi => h.2.1 i (by simpa [facing] using congrArg (mirror o) hi),?_,?_⟩
  · intro i
    ext p
    rw [mem_inter_iff,facing_edge,facing_edge,← mem_inter_iff,h.2.2.1,mem_singleton_iff,
      mem_singleton_iff]
    exact ⟨fun e => by simpa [facing] using congrArg (mirror o) e,
      fun e => by rw [e];simp [facing]⟩
  intro i j e f g
  exact disjoint_left.mpr fun p hi hj => disjoint_left.mp (h.2.2.2 i j e f g)
    ((facing_edge ..).mp hi) ((facing_edge ..).mp hj)

theorem facing_disk (K : Polygon (ℝ × ℝ) a) (p : ℝ × ℝ) :
    p ∈ polygonDisk (facing o K) ↔ mirror o p ∈ polygonDisk K := by
  let f : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    ⟨⟨mirror o,mirror o,mirror_twice o,mirror_twice o⟩,
      (show Isometry (mirror o) from Isometry.of_dist_eq (mirror_dist o)).continuous,
      (show Isometry (mirror o) from Isometry.of_dist_eq (mirror_dist o)).continuous⟩
  have hset : f '' ((facing o K).boundary ℝ)ᶜ = (K.boundary ℝ)ᶜ := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩ hz;exact hw ((facing_boundary ..).mpr hz)
    intro hz
    exact ⟨mirror o z,fun he => hz (by simpa using (facing_boundary ..).mp he),mirror_twice ..⟩
  by_cases h : p ∈ (facing o K).boundary ℝ
  · exact iff_of_true (Or.inl h) (Or.inl ((facing_boundary ..).mp h))
  have he := f.image_connectedComponentIn (s := ((facing o K).boundary ℝ)ᶜ) h
  rw [hset] at he
  have h' := mt (facing_boundary o K p).mpr h
  simp only [polygonDisk,mem_union,mem_ofPred_eq,h,h',not_false_eq_true,true_and,false_or]
  change _ ↔ Bornology.IsBounded (connectedComponentIn (K.boundary ℝ)ᶜ (f p))
  rw [← he]
  have iso : Isometry f := Isometry.of_dist_eq (mirror_dist o)
  rw [Metric.isBounded_image_iff,Metric.isBounded_iff];simp only [iso.dist_eq]

/-- Rectangle in the same coordinates. -/
def faceRect (R : MarkedRectangle) : MarkedRectangle :=
  if o then ⟨R.x₀,R.x₁,-R.y₁,-R.y₀,R.hx,neg_lt_neg R.hy,R.vertical,R.free⟩ else R

theorem face_inner (R : MarkedRectangle) (p : ℝ × ℝ) :
    p ∈ (faceRect o R).inner ↔ mirror o p ∈ R.inner := by
  cases o <;> simp only [mirror,height,faceRect,MarkedRectangle.inner,mem_prod,mem_Ioo] <;> grind

theorem face_carrier (R : MarkedRectangle) (p : ℝ × ℝ) :
    p ∈ (faceRect o R).carrier ↔ mirror o p ∈ R.carrier := by
  cases o <;> simp only [mirror,height,faceRect,MarkedRectangle.carrier,mem_prod,mem_Icc] <;> grind

theorem face_long (R : MarkedRectangle) : (faceRect o R).long = R.long := by
  cases o <;> cases h : R.vertical <;> simp [faceRect,MarkedRectangle.long,h];ring

theorem face_end (R : MarkedRectangle) (h : R.HasEndIn (K.boundary ℝ)) :
    (faceRect o R).HasEndIn ((facing o K).boundary ℝ) := by
  cases o
  · exact h
  simp only [MarkedRectangle.HasEndIn,faceRect,ite_true] at h ⊢
  split at h
  · rename_i e
    rw [ite_eq_left e]
    rcases h with h|h
    · right
      rintro ⟨x,y⟩ ⟨hx,hy⟩
      exact (facing_boundary ..).mpr (h ⟨hx,by simp [mirror,height] at hy ⊢;linarith⟩)
    left
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact (facing_boundary ..).mpr (h ⟨hx,by simp [mirror,height] at hy ⊢;linarith⟩)
  rename_i e
  rw [ite_eq_right e]
  refine h.imp (fun h p hp => (facing_boundary ..).mpr (h ⟨hp.1,?_⟩))
    (fun h p hp => (facing_boundary ..).mpr (h ⟨hp.1,?_⟩))
  all_goals
    have he := hp.2
    simp only [mirror,height,ite_true,mem_Icc] at he ⊢
    constructor <;> linarith

/-- All the data in the chosen orientation. -/
def face (Q : Packing a k) : Packing a k where
  polygon := facing o Q.polygon
  rect i := faceRect o (Q.rect i)
  simple := facing_simple o Q.simple
  inside i := fun p hp => (facing_disk ..).mpr (Q.inside i ((face_carrier ..).mp hp))
  disjoint i j e := disjoint_left.mpr fun p hi hj => disjoint_left.mp (Q.disjoint i j e)
    ((face_inner ..).mp hi) ((face_inner ..).mp hj)
  freeEnd i he := face_end o _ (Q.freeEnd i (by cases o <;> simpa [faceRect] using he))

end
end SquareRootLimitPolyominoSitePerimeter.Regular
