/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Basic
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Scaling a packing

A packing can be scaled by any positive factor. Its area then changes by the square of the factor and its
cost by the factor itself, so `A ≤ S C²` holds without normalization.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Set

/-- Multiplication of the plane by a positive number, as a homeomorphism. -/
noncomputable def scaleHomeo (t : ℝ) (ht : 0 < t) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  Homeomorph.smulOfNeZero t ht.ne'

/-- The scaled polygon. -/
def scalePolygon {n : ℕ} (t : ℝ) (K : Polygon (ℝ × ℝ) n) : Polygon (ℝ × ℝ) n :=
  ⟨fun i => t • K i⟩

theorem scalePolygon_edgeSet {n : ℕ} (t : ℝ) (K : Polygon (ℝ × ℝ) n) (i : Fin n) :
    (scalePolygon t K).edgeSet ℝ i = (fun x => t • x) '' K.edgeSet ℝ i := by
  rw [Polygon.edgeSet, Polygon.edgeSet, affineSegment_eq_segment, affineSegment_eq_segment]
  exact (image_segment ℝ (LinearMap.lsmul ℝ (ℝ × ℝ) t).toAffineMap _ _).symm

theorem scalePolygon_boundary {n : ℕ} (t : ℝ) (K : Polygon (ℝ × ℝ) n) :
    (scalePolygon t K).boundary ℝ = (fun x => t • x) '' K.boundary ℝ := by
  simp only [Polygon.boundary, scalePolygon_edgeSet, image_iUnion]

theorem scalePolygon_isSimple {n : ℕ} {t : ℝ} (ht : 0 < t) {K : Polygon (ℝ × ℝ) n}
    (h : IsSimplePolygon K) : IsSimplePolygon (scalePolygon t K) := by
  have hinj : Function.Injective (fun x : ℝ × ℝ => t • x) := (scaleHomeo t ht).injective
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun i hi => h2 i (hinj hi), fun i => ?_, fun i j a b c => ?_⟩
  · rw [scalePolygon_edgeSet, scalePolygon_edgeSet, ← image_inter hinj, h3 i, image_singleton]
    rfl
  · rw [scalePolygon_edgeSet, scalePolygon_edgeSet, disjoint_image_iff hinj]
    exact h4 i j a b c

theorem scalePolygon_disk {n : ℕ} {t : ℝ} (ht : 0 < t) (K : Polygon (ℝ × ℝ) n) :
    (fun x => t • x) '' polygonDisk K ⊆ polygonDisk (scalePolygon t K) := by
  rintro _ ⟨x, hx | ⟨hx, hb⟩, rfl⟩
  · exact Or.inl ((scalePolygon_boundary t K).symm.subset ⟨x, hx, rfl⟩)
  have hinj : Function.Injective (fun x : ℝ × ℝ => t • x) := (scaleHomeo t ht).injective
  refine Or.inr ⟨?_, ?_⟩
  · rw [scalePolygon_boundary]
    rintro ⟨y, hy, hyx⟩
    exact hx (hinj hyx ▸ hy)
  · have hc : ((scalePolygon t K).boundary ℝ)ᶜ = scaleHomeo t ht '' (K.boundary ℝ)ᶜ := by
      rw [image_compl_eq (scaleHomeo t ht).bijective, scalePolygon_boundary]
      rfl
    have himg := (scaleHomeo t ht).image_connectedComponentIn (s := (K.boundary ℝ)ᶜ) hx
    rw [hc]
    refine Bornology.IsBounded.subset ?_ himg.symm.subset
    exact (hb.smul₀ t)

theorem polygonLength_scale {n : ℕ} {t : ℝ} (ht : 0 < t) (K : Polygon (ℝ × ℝ) n) :
    polygonLength (scalePolygon t K) = t * polygonLength K := by
  rw [polygonLength_eq_sum_dist, polygonLength_eq_sum_dist, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show dist (t • K i) (t • K (finRotate n i)) = _
  rw [dist_smul₀, Real.norm_of_nonneg ht.le]

/-- The scaled rectangle. -/
def MarkedRectangle.scale (t : ℝ) (ht : 0 < t) (R : MarkedRectangle) : MarkedRectangle where
  x₀ := t * R.x₀
  x₁ := t * R.x₁
  y₀ := t * R.y₀
  y₁ := t * R.y₁
  hx := mul_lt_mul_of_pos_left R.hx ht
  hy := mul_lt_mul_of_pos_left R.hy ht
  vertical := R.vertical
  free := R.free

theorem mem_scale_iff {t : ℝ} (ht : 0 < t) (a b x : ℝ) :
    (t * a ≤ x ∧ x ≤ t * b) ↔ (a ≤ t⁻¹ * x ∧ t⁻¹ * x ≤ b) := by
  rw [le_inv_mul_iff₀ ht, inv_mul_le_iff₀ ht]

theorem eq_scale_iff {t : ℝ} (ht : 0 < t) (a x : ℝ) : x = t * a ↔ t⁻¹ * x = a := by
  rw [inv_mul_eq_iff_eq_mul₀ ht.ne']

/-- The scaled packing. -/
def Packing.scale {n k : ℕ} (t : ℝ) (ht : 0 < t) (Q : Packing n k) : Packing n k where
  polygon := scalePolygon t Q.polygon
  rect i := (Q.rect i).scale t ht
  simple := scalePolygon_isSimple ht Q.simple
  inside i := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine scalePolygon_disk ht _ ⟨(t⁻¹ * x, t⁻¹ * y), Q.inside i
      ⟨(mem_scale_iff ht _ _ _).1 hx, (mem_scale_iff ht _ _ _).1 hy⟩, ?_⟩
    ext <;> simp [ht.ne']
  disjoint i j hij := by
    have h := Q.disjoint i j hij
    rw [Set.disjoint_left] at h ⊢
    have key : ∀ (R : MarkedRectangle) (x y : ℝ), (x, y) ∈ (R.scale t ht).inner →
        (t⁻¹ * x, t⁻¹ * y) ∈ R.inner := by
      rintro R x y ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨(lt_inv_mul_iff₀ ht).2 h1, (inv_mul_lt_iff₀ ht).2 h2⟩,
        (lt_inv_mul_iff₀ ht).2 h3, (inv_mul_lt_iff₀ ht).2 h4⟩
    rintro ⟨x, y⟩ h1 h2
    exact h (key _ _ _ h1) (key _ _ _ h2)
  freeEnd i hi := by
    have h := Q.freeEnd i hi
    have hin : ∀ x y : ℝ, (t⁻¹ * x, t⁻¹ * y) ∈ Q.polygon.boundary ℝ →
        (x, y) ∈ (scalePolygon t Q.polygon).boundary ℝ := by
      intro x y hxy
      rw [scalePolygon_boundary]
      exact ⟨_, hxy, by ext <;> simp [ht.ne']⟩
    unfold MarkedRectangle.HasEndIn at h ⊢
    by_cases hv : (Q.rect i).vertical = true
    · rw [ite_eq_left hv] at h
      rw [ite_eq_left (show ((Q.rect i).scale t ht).vertical = true from hv)]
      refine h.imp (fun h => ?_) (fun h => ?_) <;>
      · rintro ⟨x, y⟩ ⟨hx, hy⟩
        exact hin x y (h ⟨(mem_scale_iff ht _ _ _).1 hx, (eq_scale_iff ht _ _).1 hy⟩)
    · rw [ite_eq_right hv] at h
      rw [ite_eq_right (show ¬ ((Q.rect i).scale t ht).vertical = true from hv)]
      refine h.imp (fun h => ?_) (fun h => ?_) <;>
      · rintro ⟨x, y⟩ ⟨hx, hy⟩
        exact hin x y (h ⟨(eq_scale_iff ht _ _).1 hx, (mem_scale_iff ht _ _ _).1 hy⟩)

theorem Packing.area_scale {n k : ℕ} (t : ℝ) (ht : 0 < t) (Q : Packing n k) :
    (Q.scale t ht).area = t ^ 2 * Q.area := by
  rw [Packing.area, Packing.area, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Packing.scale, MarkedRectangle.scale, MarkedRectangle.area]
  ring

theorem Packing.cost_scale {n k : ℕ} (t : ℝ) (ht : 0 < t) (Q : Packing n k) :
    (Q.scale t ht).cost = t * Q.cost := by
  have h : (Q.scale t ht).paidWidth = t * Q.paidWidth := by
    rw [Packing.paidWidth, Packing.paidWidth, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Packing.scale, MarkedRectangle.scale, MarkedRectangle.width]
    by_cases hf : (Q.rect i).free = true <;> by_cases hv : (Q.rect i).vertical = true <;>
      simp only [hf, hv, ite_true, ite_false, Bool.false_eq_true, mul_zero, mul_sub]
  rw [Packing.cost, Packing.cost, h]
  show 2 * polygonLength (scalePolygon t Q.polygon) + _ = _
  rw [polygonLength_scale ht]
  ring

theorem polygonLength_pos {n : ℕ} {K : Polygon (ℝ × ℝ) n} (h : IsSimplePolygon K) :
    0 < polygonLength K := by
  rw [polygonLength_eq_sum_dist]
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) h.1
  exact Finset.sum_pos (fun i _ => dist_pos.2 (h.2.1 i)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem Packing.cost_pos {n k : ℕ} (Q : Packing n k) : 0 < Q.cost := by
  have h1 := polygonLength_pos Q.simple
  have h2 := Q.paidWidth_nonneg
  unfold Packing.cost
  linarith

theorem Packing.area_nonneg {n k : ℕ} (Q : Packing n k) : 0 ≤ Q.area :=
  Finset.sum_nonneg fun i _ => (Q.rect i).area_pos.le

theorem Packing.area_le_sup_mul_sq {n k : ℕ} (Q : Packing n k) :
    Q.area ≤ continuumPackingSup * Q.cost ^ 2 := by
  have hC := Q.cost_pos
  have h : (Q.scale Q.cost⁻¹ (inv_pos.2 hC)).area ≤ continuumPackingSup :=
    le_csSup bddAbove_feasibleAreas ⟨n, k, _, by
      rw [Packing.cost_scale, inv_mul_cancel₀ hC.ne'], rfl⟩
  rw [Packing.area_scale, inv_pow, inv_mul_le_iff₀ (by positivity)] at h
  linarith

theorem Packing.area_le_supBounded_mul_sq {n k m : ℕ} (Q : Packing n k) (hn : n ≤ m) (hk : k ≤ m) :
    Q.area ≤ continuumPackingSupBounded m * Q.cost ^ 2 := by
  have hC := Q.cost_pos
  have h : (Q.scale Q.cost⁻¹ (inv_pos.2 hC)).area ≤ continuumPackingSupBounded m :=
    le_csSup (bddAbove_feasibleAreas.mono (feasibleAreasBounded_subset m))
      ⟨n, k, _, hn, hk, by rw [Packing.cost_scale, inv_mul_cancel₀ hC.ne'], rfl⟩
  rw [Packing.area_scale, inv_pow, inv_mul_le_iff₀ (by positivity)] at h
  linarith

end SquareRootLimitPolyominoSitePerimeter
