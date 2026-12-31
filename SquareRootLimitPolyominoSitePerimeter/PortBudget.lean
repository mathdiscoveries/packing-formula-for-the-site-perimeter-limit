/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Install

/-!
# Width charged to an old arc

Intersect the free ends with the strip and split their widths over
the edges of the assigned arc. An edge that is not horizontal meets
each such end in at most one point. On a horizontal edge, different
rectangles have disjoint open ends.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round MeasureTheory Finset
variable {a k n : ℕ} {l r : ℝ}

theorem portion_clip {x y : ℝ} (he : x < y) (h : l < r) :
    portion l r x y = max 0 (min r y - max l x) := by
  unfold portion
  simp only [min_def,max_def]
  split_ifs <;> grind

theorem arc_budget (Q : Packing a k) (I : Finset (Fin k)) (y : Fin k → ℝ)
    (hlr : l < r) (v : ℕ → ℝ × ℝ)
    (he : ∀ i ∈ I, IsEnd (Q.rect i) (Q.polygon.boundary ℝ) (y i))
    (hc : ∀ i ∈ I, ∀ x ∈ Set.Ioo l r, x ∈ Set.Ioo (Q.rect i).x₀ (Q.rect i).x₁ → OnChain v n (x,y i)) :
    ∑ i ∈ I, portion l r (Q.rect i).x₀ (Q.rect i).x₁ ≤
      ∑ j ∈ Finset.range n, if (v j).2 = (v (j+1)).2 then dist (v j) (v (j+1)) else 0 := by
  classical
  let U := fun i => Set.Ioo (max l (Q.rect i).x₀) (min r (Q.rect i).x₁)
  let Z := fun i j => U i ∩ (fun t => (t,y i)) ⁻¹' segment ℝ (v j) (v (j+1))
  have compact (j) : IsCompact (segment ℝ (v j) (v (j+1))) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hm (i j) : MeasurableSet (Z i j) :=
    measurableSet_Ioo.inter ((compact j).isClosed.preimage
      (by fun_prop : Continuous (fun t : ℝ => (t,y i)))).measurableSet
  have inner (i t) (h : t ∈ U i) :
      t ∈ Set.Ioo l r ∧ t ∈ Set.Ioo (Q.rect i).x₀ (Q.rect i).x₁ := by
    simp only [U,Set.mem_Ioo,max_lt_iff,lt_min_iff] at h ⊢;tauto
  have cover (i) (hi : i ∈ I) :
      ENNReal.ofReal (portion l r (Q.rect i).x₀ (Q.rect i).x₁) ≤
      ∑ j ∈ Finset.range n, volume (Z i j) := by
    rw [portion_clip (Q.rect i).hx hlr,max_comm,ENNReal.ofReal_max,ENNReal.ofReal_zero,
      max_eq_left zero_le,← Real.volume_Ioo]
    apply le_trans _ (measure_biUnion_finset_le (Finset.range n) (Z i))
    refine measure_mono fun t ht => ?_
    obtain ⟨j,hj,e⟩ := hc i hi t (inner i t ht).1 (inner i t ht).2
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_range.mpr hj,ht,e⟩
  have side (j : ℕ) : ∑ i ∈ I, volume (Z i j) ≤
      ENNReal.ofReal (if (v j).2 = (v (j+1)).2 then dist (v j) (v (j+1)) else 0) := by
    by_cases h : (v j).2 = (v (j+1)).2
    · rw [ite_eq_left h,← measure_biUnion_finset _ (fun i _ => hm i j)]
      · apply le_trans _ (ENNReal.ofReal_le_ofReal (show |(v (j+1)).1-(v j).1| ≤
            dist (v j) (v (j+1)) by rw [dist_comm,Prod.dist_eq,Real.dist_eq];exact le_max_left ..))
        rw [← Real.volume_interval]
        exact measure_mono (iUnion₂_subset fun i _ _ ht => (segment_flat h ht.2).2)
      · intro i hi t ht hit
        refine Set.disjoint_left.mpr fun x hx hx' => ?_
        have h1 : (x,y i) ∈ segment ℝ (v j) (v (j+1)) := hx.2
        have h2 : (x,y t) ∈ segment ℝ (v j) (v (j+1)) := hx'.2
        have h3 := (segment_flat h h1).1.trans (segment_flat h h2).1.symm
        exact no_overlap Q hit (he i hi) (h3 ▸ he t ht) (inner i x hx.1).2 (inner t x hx'.1).2
    rw [ite_eq_right h,ENNReal.ofReal_zero]
    exact (sum_eq_zero fun i _ => Set.Subsingleton.measure_zero
      (fun x hx z hz => segment_height h (x := x) (x' := z) (y := y i) hx.2 hz.2) _).le
  have h0 (i) : 0 ≤ portion l r (Q.rect i).x₀ (Q.rect i).x₁ := by
    rw [portion_clip (Q.rect i).hx hlr];exact le_max_left ..
  have h1 (j) : 0 ≤ if (v j).2 = (v (j+1)).2 then dist (v j) (v (j+1)) else 0 := by
    split <;> positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun i _ => h1 i),
    ENNReal.ofReal_sum_of_nonneg fun i _ => h0 i,
    ENNReal.ofReal_sum_of_nonneg fun j _ => h1 j]
  apply (sum_le_sum cover).trans
  rw [sum_comm]
  exact sum_le_sum fun j _ => side j

end SquareRootLimitPolyominoSitePerimeter.Regular
