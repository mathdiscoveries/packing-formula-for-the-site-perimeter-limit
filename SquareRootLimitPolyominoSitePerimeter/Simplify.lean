/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.PortBlocks
public import SquareRootLimitPolyominoSitePerimeter.Reduction

/-!
# Removing the side count from the approximation problem

For packings of cost at most one and at most k rectangles, rounding at
scale t loses at most 12 k t in scaled area, with at most four added
units of cost. Each resulting lattice packing admits a polygon with
at most its cost in sides and at most its squared cost in rectangles.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter
open Round Finset

theorem Packing.short_pieces {n k : ℕ} (Q : Packing n k) :
    ∃ (J : ℕ) (l : Fin J → ℕ) (R : ∀ j, LatPacking (l j)),
      Q.area - (∑ i, (Q.rect i).loss) ≤ ∑ j, (R j).area ∧
      ∑ j, (R j).cost ≤ Q.cost + 4 := by
  obtain ⟨v,κ,σ,m,hf,h,he,hm⟩ := fine Q.simple
  have hp : Ports Q.polygon (fun i => v (σ i)) m := by
    refine ⟨fun hb => coarse_port Q.simple hf h hb,?_⟩
    intro i y hb
    obtain ⟨j,hj,ej⟩ := coarse_port (Num.flip_isSimple Q.simple) hf.swap h.swap (i := i) (y := y)
      (fun x hx => (Num.mem_flip_boundary _ _).mpr (hb x hx))
    exact ⟨j,hj,congrArg Prod.swap ej⟩
  obtain ⟨J,l,R,ha,hc⟩ := Q.of_samples hp (by rw [h.last,h.zero,he]) h.short
    (fun a _ _ hs => group_wind Q hf h he a hs) hm
  exact ⟨J,l,R,ha,by linarith⟩

theorem Packing.loss_le {n k : ℕ} (Q : Packing n k) (a : Fin k) :
    (Q.rect a).loss ≤ 12 * Q.cost := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by have := Q.simple.1;omega⟩
  let r := Q.rect a
  have h1 : ((r.x₀,r.y₀) : ℝ × ℝ) ∈ r.carrier := ⟨⟨le_rfl,r.hx.le⟩,le_rfl,r.hy.le⟩
  have h2 : ((r.x₁,r.y₁) : ℝ × ℝ) ∈ r.carrier := ⟨⟨r.hx.le,le_rfl⟩,r.hy.le,le_rfl⟩
  have e1 := Metric.mem_closedBall.mp (polygonDisk_subset_length _ (Q.inside a h1))
  have e2 := Metric.mem_closedBall.mp (polygonDisk_subset_length _ (Q.inside a h2))
  have hh := (dist_triangle_right (r.x₁,r.y₁) (r.x₀,r.y₀) (Q.polygon 0)).trans (add_le_add e2 e1)
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le] at hh
  change 6*((r.x₁-r.x₀)+(r.y₁-r.y₀)) ≤ 12 * _
  unfold Packing.cost
  linarith [Q.paidWidth_nonneg]

theorem LatPacking.trace_size {k : ℕ} (Q : LatPacking k) :
    ∃ (n : ℕ) (T : Packing n k), (n:ℝ) ≤ Q.cost ∧ (k:ℝ) ≤ Q.cost^2 ∧
      T.area = Q.area ∧ T.cost = Q.cost := by
  obtain ⟨n,T,hn,ha,hc⟩ := Q.exists_packing_bdry
  refine ⟨n,T,?_,?_,ha,hc⟩
  · have h : (n:ℝ) ≤ 2 * triPerim Q.R := by
      rw [hn,← Trace.sum_len_bdry,mul_sum]
      calc
        _ = ∑ _ ∈ Trace.bdry Q.R, (1:ℝ) := by simp
        _ ≤ _ := sum_le_sum (by rintro ⟨x,y,s⟩ _; cases s <;> norm_num [Trace.len])
    exact h.trans (le_add_of_nonneg_right (div_nonneg
      (sum_nonneg fun a _ => by split <;> first | exact le_rfl | exact (Q.rect a).toMarked.width_pos.le)
      (by norm_num)))
  · have e : (k:ℝ) ≤ Q.area := by
      calc
        _ = ∑ _ : Fin k, (1:ℝ) := by simp
        _ ≤ _ := by
          refine sum_le_sum fun a _ => ?_
          let r := Q.rect a
          change 1 ≤ ((r.x₁:ℝ)-r.x₀)*((r.y₁:ℝ)-r.y₀)
          have hx := r.hx
          have hy := r.hy
          exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ r.x₁-r.x₀))
            (by exact_mod_cast (by omega : 1 ≤ r.y₁-r.y₀))
    have h := T.area_le_mul_cost_sq
    rw [ha,hc] at h
    nlinarith [sq_nonneg Q.cost]

end SquareRootLimitPolyominoSitePerimeter
