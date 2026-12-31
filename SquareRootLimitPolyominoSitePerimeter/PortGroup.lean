/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.FacingChange

/-!
# Specifying a group by two rising contacts

The data for a group are independent of the sampling mesh.
Every active free end of the selected orientation in its height
band has access to the same seam.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num
variable {a k : ℕ} {Q : Packing a k} {γ : ℝ → ℝ × ℝ}
  {d η δ z : ℝ} {o : Bool}

noncomputable section
/-- Original height of a vertical end, upper for true. -/
def endOf (o : Bool) (R : MarkedRectangle) := if o then R.y₁ else R.y₀

theorem face_base (o : Bool) (R : MarkedRectangle) :
    (faceRect o R).y₀ = height o (endOf o R) := by cases o <;> rfl

theorem face_vert (o : Bool) (R : MarkedRectangle) :
    (faceRect o R).vertical = R.vertical := by cases o <;> rfl

theorem facing_active (Q : Packing a k) (o : Bool) (z : ℝ) :
    active (face o Q) z = active Q z := by cases o <;> simp [active,face,faceRect]

/-- A whole vertical end available to serve as a port. -/
def Port (Q : Packing a k) (o : Bool) (i : Fin k) :=
  (Q.rect i).vertical = true ∧ IsEnd (Q.rect i) (Q.polygon.boundary ℝ) (endOf o (Q.rect i))

theorem Port.base {i : Fin k} (h : Port Q o i) (hi : i ∈ active Q z) :
    (z,((face o Q).rect i).y₀) ∈ (face o Q).polygon.boundary ℝ := by
  apply (facing_boundary ..).mpr
  rw [show (face o Q).rect i = faceRect o (Q.rect i) from rfl,face_base]
  simpa only [mirror,height_twice] using
    (h.2.2 (show (z,endOf o (Q.rect i)) ∈ _ from
      ⟨Ioo_subset_Icc_self (Finset.mem_filter.mp hi).2.2,rfl⟩))

theorem Port.stem {i : Fin k} (h : Port Q o i) (hi : i ∈ active Q z)
    {Y : ℝ} (hy : Y ∈ Ioo ((face o Q).rect i).y₀ ((face o Q).rect i).y₁) :
    Rises (face o Q).polygon (z,((face o Q).rect i).y₀) Y ∧
    Stem (face o Q) (z,((face o Q).rect i).y₀) Y := by
  have hi' : i ∈ active (face o Q) z := by rwa [facing_active]
  exact ⟨rising_fiber _ hi' (h.base hi) hy,h.base hi,i,(Finset.mem_filter.mp hi').2.1,
    fun t ht ht' => ⟨(Finset.mem_filter.mp hi').2.2,ht,ht'.trans_lt hy.2⟩⟩

/-- Group data at a fixed time scale. The stem points are chosen
strictly inside the transverse intervals of their rectangles. -/
structure PortGroup (Q : Packing a k) (γ : ℝ → ℝ × ℝ) (d η δ : ℝ) where
  o : Bool
  s : ℝ
  t : ℝ
  X : ℝ
  B : ℝ
  A : ℝ
  f : ℝ
  fence : Fence (face o Q) (mirror o ∘ γ) s t d X B
  pos : 0 < η
  small : 30*η ≤ d/12
  slope : |f| * δ ≤ η
  line : ∀ u ∈ uIcc s t, |height o (γ u).2-(A+f*(γ u).1)| ≤ 3*η
  ends : ∀ u ∈ ({s,t} : Set ℝ), ∃ i ∈ active Q (γ u).1, Port Q o i ∧
    (γ u).2 = endOf o (Q.rect i)

namespace PortGroup
variable (G : PortGroup Q γ d η δ)

/-- Membership by direction, full contact, and height band. -/
def member (i : Fin k) := Port Q G.o i ∧
  height G.o (endOf G.o (Q.rect i)) ∈ Icc (G.B-d/4) G.B

/-- Incidence on a line through the interior of the span. -/
def uses (i : Fin k) (x : ℝ) :=
  G.member i ∧ x ∈ Ioo (γ G.s).1 (γ G.t).1 ∧ i ∈ active Q x

theorem rises (i) (hi : G.member i) (hx : z ∈ Ioo (Q.rect i).x₀ (Q.rect i).x₁) :
    Rises (face G.o Q).polygon (z,height G.o (endOf G.o (Q.rect i))) (G.B+4*d) := by
  have ha : i ∈ active Q z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi.1.1,hx⟩
  let T := face G.o Q
  have hb : (T.rect i).y₀ = height G.o (endOf G.o (Q.rect i)) := face_base ..
  have hv : (T.rect i).vertical = true := (face_vert ..).trans hi.1.1
  have hl : 10*d ≤ (T.rect i).long := G.fence.long _
  rw [MarkedRectangle.long,ite_eq_left hv,hb] at hl
  rw [← hb]
  exact (hi.1.stem ha (Y := G.B+4*d) (by
    change G.B+4*d ∈ Ioo (T.rect i).y₀ (T.rect i).y₁
    rw [hb];constructor <;> linarith [hi.2.1,hi.2.2,G.fence.pos])).1

end PortGroup
end
end SquareRootLimitPolyominoSitePerimeter.Regular
