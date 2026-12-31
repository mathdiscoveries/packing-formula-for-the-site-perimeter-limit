/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Fine

/-!
# Winding after grouping

In a block of diameter at most one, the horizontal threshold test or
the vertical threshold test is constant for any retained square.
Thus the crossing contributions telescope even across the old vertices.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Round
open Finset Num Set Filter Topology
variable {n : ℕ} {K : Polygon (ℝ × ℝ) n} {v : ℕ → ℝ × ℝ} {κ σ : ℕ → ℕ} {l m : ℕ}

theorem Follows.onSide (h : Follows K v κ) (j : ℕ) (hj : j < κ n) :
    segment ℝ (v j) (v (j+1)) ⊆ K.boundary ℝ := by
  have he : ∃ i < n, κ i ≤ j ∧ j < κ (i+1) := by
    suffices ∀ N, j < κ N → ∃ i < N, κ i ≤ j ∧ j < κ (i+1) from this n hj
    intro N
    induction N with
    | zero => simp [h.zero]
    | succ t ih =>
      intro hj
      by_cases e : j < κ t
      · obtain ⟨i,hit,hh⟩ := ih e
        exact ⟨i,by omega,hh⟩
      · exact ⟨t,by omega,by omega,hj⟩
  obtain ⟨i,hit,h1,h2⟩ := he
  let z : Fin n := ⟨i,hit⟩
  have h3 := h.points z j h1 h2.le
  have h4 := h.points z (j+1) (by change κ i ≤ _;omega) h2
  have hb : K.edgeSet ℝ z ⊆ K.boundary ℝ := Set.subset_iUnion _ z
  rw [edgeSet_eq] at h3 h4 hb
  exact ((convex_segment _ _).segment_subset h3 h4).trans hb

theorem Follows.wind (h : Follows K v κ) (q : ℝ × ℝ) :
    chainWind v 0 (κ n) q = winding K q := by
  rw [← h.zero,chainWind_split h.mono,← Fin.sum_univ_eq_sum_range
    (fun i => chainWind v (κ i) (κ (i+1)) q)]
  refine sum_congr rfl fun i _ => interval_wind (h.left i) (h.right i)
    (h.mono (Nat.le_succ i.val)) ?_ q
  rw [← edgeSet_eq]; exact h.points i

theorem block_wind {i j : ℤ} {r : MarkedRectangle} {a b : ℕ}
    (hs : Safe r i j) (hab : a ≤ b)
    (hd : ∀ u w, a ≤ u → u ≤ b → a ≤ w → w ≤ b → dist (v u) (v w) ≤ 1)
    (hn : ∀ k, a ≤ k → k ≤ b → v k ∉ r.inner) (s : Side) :
    chainWind (fun k => toR (snap (v k))) a b (ctr (i,j,s)) =
      edgeWind (toR (snap (v a))) (toR (snap (v b))) (ctr (i,j,s)) := by
  let q := ctr (i,j,s)
  let u := fun k => toR (snap (v k))
  obtain ⟨h1,h2,h3,h4⟩ := ctr_bounds i j s
  have ex (k) : q.1 < (u k).1 ↔ (i:ℝ) < (v k).1 := side_test h1 h2 Iff.rfl
  have ey (k) : q.2 < (u k).2 ↔ (j:ℝ) < (v k).2 := side_test h3 h4 Iff.rfl
  by_cases hy : ∀ k, a ≤ k → k ≤ b → (q.2 < (u a).2 ↔ q.2 < (u k).2)
  · have hz : ∀ x y : ℝ × ℝ, (q.2 < x.2 ↔ q.2 < y.2) → edgeWind x y q = 0 := by
      intro x y hxy; unfold edgeWind; split_ifs <;> first | rfl | grind
    rw [hz _ _ (hy b hab le_rfl)]
    refine sum_eq_zero fun k hk => ?_
    obtain ⟨hk,hk'⟩ := Finset.mem_Ico.mp hk
    exact hz _ _ ((hy k hk hk'.le).symm.trans (hy _ (by omega) hk'))
  push Not at hy
  obtain ⟨w,hw,hw',hy⟩ := hy
  have hx : ∀ k, a ≤ k → k ≤ b → (q.1 < (u a).1 ↔ q.1 < (u k).1) := by
    intro k hk hk'
    rw [ex,ex]
    rw [ey,ey] at hy
    have e1 := hd a w le_rfl hab hw hw'
    have e2 := hd a k le_rfl hab hk hk'
    have e3 := hd k w hk hk' hw hw'
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le] at e1 e2 e3
    have n1 := hn a le_rfl hab
    have n2 := hn w hw hw'
    have n3 := hn k hk hk'
    simp only [MarkedRectangle.inner,mem_prod,Set.mem_Ioo] at n1 n2 n3
    unfold Safe at hs
    grind
  rw [edgeWind_side (hx b hab le_rfl)]
  change chainWind u a b q = _
  split_ifs with h
  · rw [chainWind,← sum_Ico_sub (fun k => up (u k) q) hab]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hk,hk'⟩ := Finset.mem_Ico.mp hk
    rw [edgeWind_side ((hx k hk hk'.le).symm.trans (hx _ (by omega) hk')),
      ite_eq_left ((hx k hk hk'.le).mp h)]
  · refine sum_eq_zero fun k hk => ?_
    obtain ⟨hk,hk'⟩ := Finset.mem_Ico.mp hk
    rw [edgeWind_side ((hx k hk hk'.le).symm.trans (hx _ (by omega) hk')),
      ite_eq_right (mt (hx k hk hk'.le).mpr h)]


theorem group_wind {k : ℕ} (Q : Packing n k) (hf : Follows Q.polygon v κ)
    (h : Groups v (κ n) σ m) (hloop : v (κ n) = v 0)
    (a : Fin k) {i j : ℤ} (hs : Safe (Q.rect a) i j) (s : Side) :
    winding (walkPoly (fun l => snap (v (σ l))) m) (ctr (i,j,s)) ≠ 0 := by
  have he : chainWind (fun k => toR (snap (v k))) 0 (κ n) (ctr (i,j,s)) =
      winding (walkPoly (fun l => snap (v (σ l))) m) (ctr (i,j,s)) := by
    rw [← h.zero,← h.last,chainWind_split h.mono,walkPoly,
      winding_chainPoly (by simp [h.last,h.zero,hloop]),chainWind,Nat.Ico_zero_eq_range]
    refine sum_congr rfl fun l hl => block_wind hs (h.mono (Nat.le_succ l))
      (h.diam l (mem_range.mp hl)) ?_ s
    intro u hu hu'
    have h1 := h.mono (show l+1 ≤ m from mem_range.mp hl)
    rw [h.last] at h1
    have h2 : v u ∈ Q.polygon.boundary ℝ := by
      rcases (hu'.trans h1).eq_or_lt with e|e
      · rw [e,hloop,← hf.zero]
        have hn : 0 < n := by have := Q.simple.1;omega
        let z : Fin n := ⟨0,hn⟩
        rw [show v (κ 0) = Q.polygon z from hf.left z]
        exact mem_iUnion.mpr ⟨z,left_mem_edgeSet _ _⟩
      exact hf.onSide u e (left_mem_segment _ _ _)
    exact avoid_inner Q a h2
  rw [← he]
  let r := Q.rect a
  have aux (x y : ℝ) : ∀ᶠ d in 𝓝[>] (0:ℝ), x+d < y ↔ x < y := by
    by_cases e : x < y
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr e))] with d hd
      exact iff_of_true (by change d < y-x at hd; linarith) e
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact iff_of_false (by change 0 < d at hd; linarith) e
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ l : Fin (κ n+1),
      ((i:ℝ)+d < (v l).1 ↔ (i:ℝ) < (v l).1) ∧ ((j:ℝ)+d < (v l).2 ↔ (j:ℝ) < (v l).2) := by
    rw [eventually_all]
    exact fun l => (aux _ _).and (aux _ _)
  obtain ⟨d,hv,hx,hy,hd⟩ := (he.and ((aux i r.x₁).and ((aux j r.y₁).and
    (show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin)))).exists
  let q : ℝ × ℝ := (i+d,j+d)
  have hq : q ∈ (Q.rect a).inner :=
    ⟨⟨lt_add_of_le_of_pos hs.1 hd,hx.mpr hs.2.1⟩,
      ⟨lt_add_of_le_of_pos hs.2.2.1 hd,hy.mpr hs.2.2.2.1⟩⟩
  have hn : q ∉ Q.polygon.boundary ℝ := fun e => avoid_inner Q a e hq
  have hi := (mem_polygonDisk_iff_winding Q.simple hn).mp
    (Q.inside a ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩)
  rw [← hf.wind q] at hi

  have hsd : ∀ l < κ n, dist (v l) (v (l+1)) ≤ 1 := by
    intro l hl
    have e : ∀ N, l < σ N → ∃ i < N, σ i ≤ l ∧ l < σ (i+1) := by
      intro N
      induction N with
      | zero => simp [h.zero]
      | succ N ih =>
        intro he
        by_cases a : l < σ N
        · obtain ⟨i,hi,e⟩ := ih a
          exact ⟨i,by omega,e⟩
        · exact ⟨N,by omega,by omega,he⟩
    obtain ⟨i,hi,h1,h2⟩ := e m (by rwa [h.last])
    exact h.diam i hi _ _ h1 h2.le (by omega) h2
  apply ne_of_eq_of_ne _ hi
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := (Finset.mem_Ico.mp hl).2
  exact snap_edge (hsd l hl') hs (fun _ e => avoid_inner Q a (hf.onSide l hl' e))
    (ctr_bounds i j s) (hv ⟨l,by omega⟩) (hv ⟨l+1,by omega⟩)

end SquareRootLimitPolyominoSitePerimeter.Round
