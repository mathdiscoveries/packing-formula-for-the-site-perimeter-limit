/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Snap

/-!
# Flat segments in the rounded walk

An interval on the boundary contains a right neighbourhood of each of
its points except the right endpoint. One of the finitely many original
edges reaches that point from the right. Its sampled path has a step
across the corresponding integer threshold.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Round
open Num Set Filter Topology

variable {n m : ℕ} {K : Polygon (ℝ × ℝ) n} {v : ℕ → ℝ × ℝ}

theorem rightward {x y z : ℝ} (hx : x < z)
    (hb : ∀ a, x < a → a < z → (a,y) ∈ K.boundary ℝ) :
    ∃ i : Fin n, (K i).2 = y ∧ (K (finRotate n i)).2 = y ∧
      ¬ (x < (K i).1 ↔ x < (K (finRotate n i)).1) := by
  have h : ∀ᶠ a in 𝓝[>] x, ∃ i : Fin n, (a,y) ∈ K.edgeSet ℝ i := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with a ha ha'
    exact mem_iUnion.mp (hb a ha ha')
  obtain ⟨i,hi⟩ := frequently_exists.mp h.frequently
  have h1 : (x,y) ∈ K.edgeSet ℝ i := (isCompact_edgeSet K i).isClosed.mem_of_frequently_of_tendsto
    hi ((continuous_id.prodMk continuous_const).continuousWithinAt)
  obtain ⟨a,h2,h3⟩ := (hi.and_eventually (show ∀ᶠ a in 𝓝[>] x, x < a from self_mem_nhdsWithin)).exists
  rw [edgeSet_eq] at h1 h2
  have he : (K i).2 = (K (finRotate n i)).2 := by
    by_contra hn
    exact h3.ne (segment_height hn h1 h2)
  have h4 := (segment_flat he h1).1
  refine ⟨i,h4.symm,he.symm.trans h4.symm,?_⟩
  have := segment_x h1
  have := segment_x h2
  grind

theorem change_step {l r : ℕ} (hl : l ≤ r) (p : ℕ → Prop) (hp : ¬(p l ↔ p r)) :
    ∃ j, l ≤ j ∧ j < r ∧ ¬(p j ↔ p (j+1)) := by
  by_contra! h
  apply hp
  clear hp
  induction r,hl using Nat.le_induction with
  | base => rfl
  | succ r hr ih => exact (ih fun j h1 h2 => h j h1 (by omega)).trans (h r hr (by omega))

theorem flat_step (hk : ∀ j < m, King (snap (v j)) (snap (v (j+1))))
    (hf : ∀ i : Fin n, ∃ l r, l ≤ r ∧ r ≤ m ∧ v l = K i ∧ v r = K (finRotate n i) ∧
      ∀ j, l ≤ j → j ≤ r → v j ∈ K.edgeSet ℝ i)
    {i : ℤ} {y z : ℝ} (hi : (i:ℝ) < z)
    (hb : ∀ a, (i:ℝ) < a → a < z → (a,y) ∈ K.boundary ℝ) :
    ∃ j < m, snap (v j) + snap (v (j+1)) = (2*i+1,2*⌈y⌉) := by
  obtain ⟨a,h1,h2,h3⟩ := rightward hi hb
  obtain ⟨l,r,hl,hr,h4,h5,h6⟩ := hf a
  obtain ⟨j,hjl,hjr,hj⟩ := change_step hl (fun b => i < ⌈(v b).1⌉)
    (by simp only [Int.lt_ceil,h4,h5]; exact h3)
  have hy (k : ℕ) (hkl : l ≤ k) (hkr : k ≤ r) : (v k).2 = y := by
    have := h6 k hkl hkr
    rw [edgeSet_eq] at this
    have := segment_y this
    grind
  have hm : j < m := hjr.trans_le hr
  have h7 := (hk j hm).1
  simp only [snap,abs_le] at h7
  refine ⟨j,hm,Prod.ext ?_ ?_⟩
  · simp only [Prod.fst_add,snap]; omega
  · simp only [Prod.snd_add,snap,hy j hjl hjr.le,hy (j+1) (by omega) hjr,two_mul]

theorem Samples.flatV (h : Samples K v m) {i : ℤ} {y z : ℝ} (hi : (i:ℝ) < z)
    (hb : ∀ a, (i:ℝ) < a → a < z → (a,y) ∈ K.boundary ℝ) :
    ∃ j < m, snap (v j) + snap (v (j+1)) = (2*i+1,2*⌈y⌉) :=
  flat_step (fun j hj => snap_short (h.short j hj)) h.follows hi hb

theorem Samples.flatH (h : Samples K v m) {i : ℤ} {x z : ℝ} (hi : (i:ℝ) < z)
    (hb : ∀ a, (i:ℝ) < a → a < z → (x,a) ∈ K.boundary ℝ) :
    ∃ j < m, snap (v j) + snap (v (j+1)) = (2*⌈x⌉,2*i+1) := by
  obtain ⟨j,hj,he⟩ := flat_step (K := flipPolygon K) (v := fun j => (v j).swap)
    (m := m) (fun j hj => (snap_short (h.short j hj)).swap) (by
      intro a
      obtain ⟨l,r,h1,h2,h3,h4,h5⟩ := h.follows a
      refine ⟨l,r,h1,h2,congrArg Prod.swap h3,congrArg Prod.swap h4,fun k hk hk' => ?_⟩
      rw [mem_flip_edgeSet, Prod.swap_swap]
      exact h5 k hk hk') hi (y := x) (fun a h1 h2 => (mem_flip_boundary _ _).mpr (hb a h1 h2))
  exact ⟨j,hj,congrArg Prod.swap he⟩

end SquareRootLimitPolyominoSitePerimeter.Round
