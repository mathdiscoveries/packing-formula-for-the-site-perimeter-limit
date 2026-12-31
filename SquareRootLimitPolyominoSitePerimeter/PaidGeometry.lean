/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.SampleLines

/-!
# Moving paid rectangles across a clear strip

Trim a paid vertical fiber at both ends before moving it. An
intervening free horizontal end would be a boundary point in the
swept region. A paid horizontal rectangle can instead be shortened
at both ends by the maximum strip width.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Filter Topology
variable {a k : ℕ} {D : Finset ℝ} {d l r : ℝ}

theorem closed_disk {K : Polygon (ℝ × ℝ) a} (hs : IsSimplePolygon K) :
    IsClosed (polygonDisk K) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have h : p ∉ K.boundary ℝ := fun he => hp (Or.inl he)
  have e : winding K p = 0 := not_ne_iff.mp (fun he => hp ((mem_polygonDisk_iff_winding hs h).mpr he))
  filter_upwards [(isCompact_boundary K).isClosed.isOpen_compl.mem_nhds h,
    winding_locallyConstant K h] with q hq he
  exact fun h' => (mem_polygonDisk_iff_winding hs hq).mp h' (he.trans e)

/-- A paid vertical rectangle selected on the line x. -/
noncomputable def paidAt (Q : Packing a k) (x : ℝ) :=
  (active Q x).filter fun i => (Q.rect i).free = false

theorem paidAt_iff {Q : Packing a k} {x : ℝ} {i : Fin k} :
    i ∈ paidAt Q x ↔ (Q.rect i).vertical = true ∧ x ∈ Ioo (Q.rect i).x₀ (Q.rect i).x₁ ∧
      (Q.rect i).free = false := by
  simp only [paidAt,active,Finset.mem_filter,Finset.mem_univ,true_and,mem_Ioo,and_assoc]

/-- A vertical copy occupying one slot. -/
def copy (R : MarkedRectangle) (d u v : ℝ) (hu : u < v) (hy : R.y₀+d < R.y₁-d) :
    MarkedRectangle := ⟨u,v,R.y₀+d,R.y₁-d,hu,hy,true,false⟩

theorem copy_inside (Q : Packing a k) (h : Controls Q.polygon D d) (hd : 0 ≤ d)
    (hc : Clear D l r) {x : ℝ} (hx : x ∈ Ioo l r)
    {i : Fin k} (hi : i ∈ paidAt Q x) {u v : ℝ} (hu : u < v) (hl : l ≤ u) (hr : v ≤ r)
    (hy : (Q.rect i).y₀+d < (Q.rect i).y₁-d) :
    (copy (Q.rect i) d u v hu hy).carrier ⊆ polygonDisk Q.polygon := by
  apply (carrier_subset_closure_inner _).trans
  apply closure_minimal _ (closed_disk Q.simple)
  rintro ⟨z,y⟩ ⟨hz,hy'⟩
  exact (h.vertical Q hd hc hx i (paidAt_iff.mp hi).2.1 hy'.1
    (lt_sub_iff_add_lt.mp hy'.2) (z := z) ⟨hl.trans_lt hz.1,hz.2.trans_le hr⟩).1

/-- Exclude the strip endpoints of free vertical rectangles from the mesh interiors. -/
def Guards (Q : Packing a k) (D : Finset ℝ) : Prop :=
  ∀ j, (Q.rect j).vertical = true → (Q.rect j).free = true →
    (Q.rect j).x₀ ∈ D ∧ (Q.rect j).x₁ ∈ D

/-- A retained rectangle. Horizontal rectangles are trimmed at any end
not selected for a boundary contact. Vertical free rectangles keep their
width and an end on the boundary. The proof of `keep` takes them unchanged. -/
structure Kept (K : Polygon (ℝ × ℝ) a) (d : ℝ) (R S : MarkedRectangle) : Prop where
  sub : S.carrier ⊆ R.carrier
  inner : S.inner ⊆ R.inner
  port : S.free = true → S.HasEndIn (K.boundary ℝ)
  vert : S.vertical = R.vertical
  mark : S.free = R.free
  width : S.width = R.width
  area : R.area ≤ S.area + 2*d*R.width
  left : R.vertical = false → R.x₀+d ≤ S.x₀ ∨ ∀ y ∈ Ioo S.y₀ S.y₁, (R.x₀,y) ∈ K.boundary ℝ
  right : R.vertical = false → S.x₁ ≤ R.x₁-d ∨ ∀ y ∈ Ioo S.y₀ S.y₁, (R.x₁,y) ∈ K.boundary ℝ

theorem copy_avoids (Q : Packing a k) (h : Controls Q.polygon D d) (hd : 0 ≤ d)
    (hg : Guards Q D) (hc : Clear D l r) (hm : r-l ≤ d)
    {x : ℝ} (hx : x ∈ Ioo l r) {i : Fin k} (hi : i ∈ paidAt Q x)
    {u v : ℝ} (hu : u < v) (hl : l ≤ u) (hr : v ≤ r)
    (hy : (Q.rect i).y₀+d < (Q.rect i).y₁-d)
    {j : Fin k} (hj : (Q.rect j).vertical = false ∨ (Q.rect j).free = true)
    {S : MarkedRectangle} (hs : Kept Q.polygon d (Q.rect j) S) :
    Disjoint (copy (Q.rect i) d u v hu hy).inner S.inner := by
  obtain ⟨hv,hi',hf⟩ := paidAt_iff.mp hi
  have hne : i ≠ j := by intro e;subst j;simp [hv,hf] at hj
  apply Set.disjoint_left.mpr
  rintro ⟨z,y⟩ ⟨hz,hy'⟩ he
  have hz' : z ∈ Ioo l r := ⟨hl.trans_lt hz.1,hz.2.trans_le hr⟩
  have hy₀ : (Q.rect i).y₀+d < y := hy'.1
  have hy₁ : y+d < (Q.rect i).y₁ := lt_sub_iff_add_lt.mp hy'.2
  have ho : ∀ w ∈ Ioo l r, (w,y) ∉ Q.polygon.boundary ℝ :=
    fun w hw => (h.vertical Q hd hc hx i hi' hy₀ hy₁ hw).2
  have he' := hs.inner he
  refine Set.disjoint_left.mp (Q.disjoint i j hne)
    (show (x,y) ∈ (Q.rect i).inner from ⟨hi',by constructor <;> linarith⟩) ⟨?_,he'.2⟩
  have hx₁ := hx.1
  have hx₂ := hx.2
  have hz₁ := hz'.1
  have hz₂ := hz'.2
  have h1 : (Q.rect j).x₀ < z := he'.1.1
  have h2 : z < (Q.rect j).x₁ := he'.1.2
  cases ej : (Q.rect j).vertical
  · constructor
    · rcases hs.left ej with e|e
      · have : S.x₀ < z := he.1.1
        linarith
      by_contra! ha
      exact ho _ ⟨by linarith,by linarith⟩ (e y he.2)
    · rcases hs.right ej with e|e
      · have : z < S.x₁ := he.1.2
        linarith
      by_contra! ha
      exact ho _ ⟨by linarith,by linarith⟩ (e y he.2)
  obtain ⟨e1,e2⟩ := hg j ej (hj.resolve_left (by simp [ej]))
  have g1 := hc _ e1
  have g2 := hc _ e2
  simp only [mem_Ioo] at g1 g2 ⊢
  grind

end SquareRootLimitPolyominoSitePerimeter.Regular
