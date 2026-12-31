/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Weave

/-!
# Identifying the strips between successive group cuts

The endpoints of each group span are included in the mesh.
Two mesh coordinates with no intermediate cut are the endpoints
of exactly one strip. Its slots are the only ones within that range.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {a k n g m : ℕ} {Q : Packing a k} {x : ℕ → ℝ}
  {D : Finset ℝ} {l r u v : ℝ}

noncomputable def coordinates (x : ℕ → ℝ) (m : ℕ) :=
  (range (m+1)).image x

theorem Mesh.coordinate (h : Mesh D l r m x) (hu : u ∈ D) (hb : u ∈ Set.Icc l r) (he : l < r) :
    u ∈ coordinates x m := by
  obtain ⟨i,hi,hx⟩ := mesh_hit h he hb
  rcases hx.1.eq_or_lt with e|e
  · exact mem_image.mpr ⟨i,mem_range.mpr (by omega),e⟩
  exact mem_image.mpr ⟨i+1,mem_range.mpr (by omega),
    (hx.2.eq_or_lt.resolve_right fun e' => h.clear i hi u hu ⟨e,e'⟩).symm⟩

theorem Mesh.single (h : Mesh D l r m x) (hu : u ∈ coordinates x m)
    (hv : v ∈ coordinates x m) (he : u < v) (hc : Clear (coordinates x m) u v) :
    ∃ i : Fin m, x i = u ∧ x (i.val+1) = v := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  rw [mem_range] at hi hj
  have hij : i < j := by
    rcases lt_trichotomy i j with e|e|e
    · exact e
    · exact False.elim (he.ne (congrArg x e))
    exact False.elim (he.not_ge (h.inc _ _ e (by omega)).le)
  have e : i+1 = j := by
    by_contra h'
    exact hc _ (mem_image.mpr ⟨i+1,mem_range.mpr (by omega),rfl⟩)
      ⟨h.inc _ _ (by omega) (by omega),h.inc _ _ (by omega) (by omega)⟩
  exact ⟨⟨i,by omega⟩,rfl,congrArg x e⟩

namespace Survey
variable (B : Survey Q n g m x)

/-- All occupied slots requesting a flat step of a particular group. -/
def wants (j : Fin g) (u v : ℝ) := ∃ i : Fin m,
  slots (B.data i).x (B.data i).z (B.data i).m (B.mark i j) u v

theorem slot_range {i : Fin m} {j : Fin g}
    (h : slots (B.data i).x (B.data i).z (B.data i).m (B.mark i j) u v) :
    x i ≤ u ∧ u < v ∧ v ≤ x (i.val+1) := by
  obtain ⟨z,hz,_,rfl,rfl⟩ := h
  obtain ⟨e1,e2⟩ := B.bounds ⟨i,⟨z,hz⟩⟩
  exact ⟨e1,(B.data i).inc _ (Nat.lt_succ_of_lt hz),e2⟩

theorem wants_clear {j : Fin g} (h : B.wants j u v) : Clear (coordinates x m) u v := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨e,_,e'⟩ := B.slot_range hi
  intro y hy hy'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  rw [mem_range] at hz
  have he := fun a ha => (B.inc a ha).le
  rcases le_or_gt z i.val with h|h
  · have h1 : x z ≤ x i := h.eq_or_lt.elim (fun h => by rw [h])
      (fun h => (he _ (by omega)).trans (ordered_disjoint he h i.isLt.le))
    exact hy'.1.not_ge (h1.trans e)
  exact hy'.2.not_ge (e'.trans (ordered_disjoint he h (by omega)))

theorem slot_at {j : Fin g} {i : Fin m}
    (h : withinSpan (B.wants j) (x i) (x (i.val+1)) u v) :
    slots (B.data i).x (B.data i).z (B.data i).m (B.mark i j) u v := by
  obtain ⟨h1,h2,i',hi⟩ := h
  obtain ⟨e1,e2,e3⟩ := B.slot_range hi
  have he := fun a ha => (B.inc a ha).le
  rcases lt_trichotomy i i' with e|e|e
  · exact False.elim (e2.not_ge (h2.trans ((ordered_disjoint he e i'.isLt.le).trans e1)))
  · subst i';exact hi
  exact False.elim (e2.not_ge (e3.trans ((ordered_disjoint he e i.isLt.le).trans h1)))

end Survey
end SquareRootLimitPolyominoSitePerimeter.Regular
