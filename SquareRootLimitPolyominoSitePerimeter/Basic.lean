/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# First facts on polygons and packings

Boundedness of the closed polygonal disk by its length, and the resulting bound on the area of a packing
of cost at most one, which makes the suprema `S` and `S_m` finite.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Set

/-- The boundary controls the disk: a ray from the centre of a ball leads from any point outside the
ball to infinity without meeting the ball. -/
theorem polygonDisk_subset_closedBall {n : ℕ} (K : Polygon (ℝ × ℝ) n) (c : ℝ × ℝ) (r : ℝ)
    (h : K.boundary ℝ ⊆ Metric.closedBall c r) : polygonDisk K ⊆ Metric.closedBall c r := by
  rintro x (hx | ⟨hx, hb⟩)
  · exact h hx
  by_contra hxr
  rw [Metric.mem_closedBall, not_le, dist_eq_norm] at hxr
  by_cases hx0 : ‖x - c‖ = 0
  · rw [hx0] at hxr
    have hKe : K.boundary ℝ = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro y hy
      exact absurd (dist_nonneg.trans (Metric.mem_closedBall.1 (h hy))) (not_le.2 hxr)
    rw [hKe, Set.compl_empty, connectedComponentIn_univ,
      PreconnectedSpace.connectedComponent_eq_univ] at hb
    exact NormedSpace.noncompactSpace ℝ (ℝ × ℝ) |>.noncompact_univ
      (Metric.isCompact_of_isClosed_isBounded isClosed_univ hb)
  have hpos : 0 < ‖x - c‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
  set ray : ℝ → ℝ × ℝ := fun t => x + t • (x - c) with hray
  have hcont : Continuous ray := by fun_prop
  have hdist : ∀ t : ℝ, 0 ≤ t → ‖ray t - c‖ = (1 + t) * ‖x - c‖ := by
    intro t ht
    have : ray t - c = (1 + t) • (x - c) := by simp only [hray]; module
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
  have hsub : ray '' Ici 0 ⊆ connectedComponentIn (K.boundary ℝ)ᶜ x := by
    refine IsPreconnected.subset_connectedComponentIn
      ((convex_Ici (0 : ℝ)).isPreconnected.image _ hcont.continuousOn)
      ⟨0, self_mem_Ici, by simp [hray]⟩ ?_
    rintro _ ⟨t, ht, rfl⟩ hmem
    have h1 := Metric.mem_closedBall.1 (h hmem)
    rw [dist_eq_norm, hdist t ht] at h1
    have : ‖x - c‖ ≤ (1 + t) * ‖x - c‖ :=
      le_mul_of_one_le_left hpos.le (by linarith [mem_Ici.1 ht])
    linarith
  obtain ⟨R, hR⟩ := (hb.subset hsub).subset_closedBall c
  have ht : 0 ≤ (|R| + 1) / ‖x - c‖ := by positivity
  have h2 := Metric.mem_closedBall.1 (hR ⟨_, ht, rfl⟩)
  rw [dist_eq_norm, hdist _ ht, add_mul, div_mul_cancel₀ _ hpos.ne'] at h2
  linarith [le_abs_self R]

/-- The length is a sum of distances, because the distance of `ℝ × ℝ` is that of the maximum norm. -/
theorem polygonLength_eq_sum_dist {n : ℕ} (K : Polygon (ℝ × ℝ) n) :
    polygonLength K = ∑ i, dist (K i) (K (finRotate n i)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm (K i).1, abs_sub_comm (K i).2]

theorem polygonLength_nonneg {n : ℕ} (K : Polygon (ℝ × ℝ) n) : 0 ≤ polygonLength K := by
  rw [polygonLength_eq_sum_dist]
  exact Finset.sum_nonneg fun _ _ => dist_nonneg

/-- Walking along the polygon from its first vertex never takes one farther than its length. -/
theorem dist_vertex_le {m : ℕ} (K : Polygon (ℝ × ℝ) (m + 1)) (i : Fin (m + 1)) :
    dist (K 0) (K i) ≤ polygonLength K := by
  set f : ℕ → ℝ × ℝ := fun j => K (Fin.ofNat (m + 1) j) with hf
  have h0 : f 0 = K 0 := rfl
  have hi : f i = K i := by simp [hf]
  have hstep : ∀ j : Fin (m + 1), dist (f j) (f (j + 1)) = dist (K j) (K (finRotate (m + 1) j)) := by
    intro j
    have h1 : f j = K j := by simp [hf]
    have h2 : f (j + 1) = K (finRotate (m + 1) j) := by
      simp only [hf]
      congr 1
      rw [finRotate_apply]
      ext
      simp [Fin.val_add]
    rw [h1, h2]
  calc dist (K 0) (K i) = dist (f 0) (f i) := by rw [h0, hi]
    _ ≤ ∑ j ∈ Finset.range i, dist (f j) (f (j + 1)) := dist_le_range_sum_dist f i
    _ ≤ ∑ j ∈ Finset.range (m + 1), dist (f j) (f (j + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 i.2.le) fun _ _ _ => dist_nonneg
    _ = polygonLength K := by
        rw [polygonLength_eq_sum_dist, Finset.sum_range]
        exact Finset.sum_congr rfl fun j _ => hstep j

theorem polygonDisk_subset_length {m : ℕ} (K : Polygon (ℝ × ℝ) (m + 1)) :
    polygonDisk K ⊆ Metric.closedBall (K 0) (polygonLength K) := by
  apply polygonDisk_subset_closedBall
  refine iUnion_subset fun i => ?_
  rw [Polygon.edgeSet, affineSegment_eq_segment]
  refine (convex_closedBall _ _).segment_subset ?_ ?_ <;>
  · rw [Metric.mem_closedBall, dist_comm]
    exact dist_vertex_le K _

theorem MarkedRectangle.area_pos (R : MarkedRectangle) : 0 < R.area :=
  mul_pos (sub_pos.2 R.hx) (sub_pos.2 R.hy)

theorem MarkedRectangle.width_pos (R : MarkedRectangle) : 0 < R.width := by
  unfold MarkedRectangle.width
  split
  · exact sub_pos.2 R.hx
  · exact sub_pos.2 R.hy

theorem Packing.paidWidth_nonneg {n k : ℕ} (Q : Packing n k) : 0 ≤ Q.paidWidth :=
  Finset.sum_nonneg fun i _ => by
    split
    · exact le_rfl
    · exact (Q.rect i).width_pos.le

open MeasureTheory in
/-- The rectangles of a packing are disjoint and lie in a square of side `2 L`. -/
theorem Packing.area_le {n k : ℕ} (Q : Packing n k) :
    Q.area ≤ (2 * polygonLength Q.polygon) ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := Q.simple.1; omega⟩
  set r := polygonLength Q.polygon with hr
  have hr0 : 0 ≤ r := polygonLength_nonneg _
  have hvol : ∀ i, volume (Q.rect i).inner = ENNReal.ofReal (Q.rect i).area := by
    intro i
    rw [MarkedRectangle.inner, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
      Real.volume_Ioo, ← ENNReal.ofReal_mul (sub_pos.2 (Q.rect i).hx).le, MarkedRectangle.area]
  have hball : volume (Metric.closedBall (Q.polygon 0) r) = ENNReal.ofReal ((2 * r) ^ 2) := by
    rw [← Prod.mk.eta (p := Q.polygon 0), ← closedBall_prod_same, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_closedBall, Real.volume_closedBall,
      ← ENNReal.ofReal_mul (by positivity), pow_two]
  have hsub : ⋃ i, (Q.rect i).inner ⊆ Metric.closedBall (Q.polygon 0) r :=
    iUnion_subset fun i => (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans
      ((Q.inside i).trans (polygonDisk_subset_length _))
  have h := measure_mono (μ := volume) hsub
  rw [measure_iUnion (fun i j hij => Q.disjoint i j hij)
    (fun i => measurableSet_Ioo.prod measurableSet_Ioo), tsum_fintype, hball] at h
  simp only [hvol] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => (Q.rect i).area_pos.le] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

theorem Packing.area_le_one {n k : ℕ} (Q : Packing n k) (h : Q.cost ≤ 1) : Q.area ≤ 1 := by
  have h1 := Q.area_le
  have h2 := Q.paidWidth_nonneg
  have h3 := polygonLength_nonneg Q.polygon
  unfold Packing.cost at h
  nlinarith

theorem bddAbove_feasibleAreas : BddAbove feasibleAreas :=
  ⟨1, by rintro _ ⟨n, k, Q, hQ, rfl⟩; exact Q.area_le_one hQ⟩

theorem feasibleAreasBounded_subset (m : ℕ) : feasibleAreasBounded m ⊆ feasibleAreas := by
  rintro _ ⟨n, k, Q, -, -, hQ, rfl⟩
  exact ⟨n, k, Q, hQ, rfl⟩

end SquareRootLimitPolyominoSitePerimeter
