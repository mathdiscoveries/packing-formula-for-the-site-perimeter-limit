/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Profiles

/-!
# Vertical fibers of a packing

Any vertical line meets disjoint open intervals of total length at
most the cost. This bounds the multiplicity after short rectangles
are removed. A free lower end in the interior of the transverse
interval supplies a rising fiber.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Finset MeasureTheory
variable {a k n : ℕ}

/-- Active vertical rectangles over one transverse coordinate. -/
noncomputable def active (Q : Packing a k) (x : ℝ) :=
  Finset.univ.filter fun i => (Q.rect i).vertical = true ∧
    (Q.rect i).x₀ < x ∧ x < (Q.rect i).x₁

theorem active_disjoint (Q : Packing a k) (x : ℝ) :
    (active Q x : Set (Fin k)).PairwiseDisjoint
      (fun i => Set.Ioo (Q.rect i).y₀ (Q.rect i).y₁) := by
  intro i hi j hj he
  exact Set.disjoint_left.mpr fun y h1 h2 => Set.disjoint_left.mp (Q.disjoint i j he)
    (show (x,y) ∈ (Q.rect i).inner from ⟨(mem_filter.mp hi).2.2,h1⟩) ⟨(mem_filter.mp hj).2.2,h2⟩

theorem fiber_sum (Q : Packing a k) (x : ℝ) :
    ∑ i ∈ active Q x, (Q.rect i).long ≤ Q.cost := by
  obtain ⟨m,rfl⟩ : ∃ m, a = m+1 := ⟨a-1,by have := Q.simple.1;omega⟩
  let o := (Q.polygon 0).2
  let r := polygonLength Q.polygon
  have hr := polygonLength_pos Q.simple
  have hc : 2*r ≤ Q.cost := le_add_of_nonneg_right (div_nonneg Q.paidWidth_nonneg (by norm_num))
  apply le_trans _ hc
  have hs : (⋃ i ∈ active Q x, Set.Ioo (Q.rect i).y₀ (Q.rect i).y₁) ⊆ Set.Icc (o-r) (o+r) := by
    refine iUnion₂_subset fun i hi y hy => ?_
    have hi' : x ∈ Set.Ioo (Q.rect i).x₀ (Q.rect i).x₁ := (mem_filter.mp hi).2.2
    have hx : (x,y) ∈ (Q.rect i).carrier := ⟨Ioo_subset_Icc_self hi',Ioo_subset_Icc_self hy⟩
    have h := Metric.mem_closedBall.mp (polygonDisk_subset_length _ (Q.inside i hx))
    rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,abs_le,abs_le] at h
    change o-r ≤ y ∧ y ≤ o+r
    unfold o r; simp only at h;constructor <;> linarith
  have h := measure_mono (μ := volume) hs
  rw [measure_biUnion_finset (active_disjoint Q x) (fun _ _ => measurableSet_Ioo),
    Real.volume_Icc,show o+r-(o-r) = 2*r by ring] at h
  rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ 2*r by unfold r;positivity),
    ENNReal.ofReal_sum_of_nonneg]
  · refine le_trans (le_of_eq ?_) h
    refine sum_congr rfl fun i hi => ?_
    rw [Real.volume_Ioo,MarkedRectangle.long,ite_eq_left (mem_filter.mp hi).2.1]
  · intro i hi
    rw [MarkedRectangle.long,ite_eq_left (mem_filter.mp hi).2.1]
    exact (sub_pos.mpr (Q.rect i).hy).le

theorem active_bound (Q : Packing a k) (x : ℝ) (hQ : Q.cost ≤ 1) (hn : 0 < n)
    (h : ∀ i, 10 / (n:ℝ) ≤ (Q.rect i).long) : 10 * (active Q x).card ≤ n := by
  have he : ((active Q x).card:ℝ) * (10/n) ≤ 1 := by
    calc
      _ = ∑ _ ∈ active Q x, (10:ℝ)/n := by simp
      _ ≤ _ := (sum_le_sum (s := active Q x) fun i _ => h i).trans ((fiber_sum Q x).trans hQ)
  rw [← mul_div_assoc,div_le_one (by positivity),mul_comm] at he
  exact_mod_cast he

theorem rising_fiber (Q : Packing a k) {x : ℝ} {i : Fin k} (hi : i ∈ active Q x)
    (he : (x,(Q.rect i).y₀) ∈ Q.polygon.boundary ℝ)
    {Y : ℝ} (hY : Y ∈ Set.Ioo (Q.rect i).y₀ (Q.rect i).y₁) :
    Rises Q.polygon (x,(Q.rect i).y₀) Y := by
  refine ⟨he,hY.1,?_⟩
  intro y h1 h2
  have hx : x ∈ Set.Ioo (Q.rect i).x₀ (Q.rect i).x₁ := (mem_filter.mp hi).2.2
  have hy : y ∈ Set.Ioo (Q.rect i).y₀ (Q.rect i).y₁ := ⟨h1,h2.trans_lt hY.2⟩
  exact ⟨Q.inside i ⟨Ioo_subset_Icc_self hx,Ioo_subset_Icc_self hy⟩,
    fun hb => Round.avoid_inner Q i hb ⟨hx,hy⟩⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
