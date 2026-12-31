/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Histogram

/-!
# Compression of paid rectangles in one strip

Use at most n+1 groups, and at most n rectangles per group.
The weighted length already deducts twice the width of the grid.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {a k n : ℕ} {Q : Packing a k} {d l r : ℝ} {D : Finset ℝ}

theorem paid_strip (hQ : Q.cost ≤ 1) (hn : 0 < n) (h : Controls Q.polygon D d)
    (hd : 0 ≤ d) (hg : Guards Q D) (hc : Clear D l r) (hm : r-l ≤ d) (hlr : l < r)
    (hlong : ∀ i, 2*d < (Q.rect i).long) (hl : ∀ i, 10 / (n:ℝ) ≤ (Q.rect i).long) :
    ∃ T : Band Q d l r, T.size ≤ (n+1)*n ∧
      paidSum Q l r (fun i => (Q.rect i).long - 2*d) ≤ T.area ∧
      T.width = paidSum Q l r (fun _ => 1) := by
  let f := fun i => (Q.rect i).long - 2*d
  obtain ⟨x,z,h0,hN,hi,hz,hw,ha⟩ := histogram_paid Q hQ hn hl hlr f
  have hs (i : Fin (n+1)) : ∃ T : Band Q d (x i) (x (i.val+1)), T.size ≤ n ∧
      T.area = (x (i.val+1)-x i)*∑ j ∈ paidAt Q (z i), f j ∧
      T.width = (x (i.val+1)-x i)*((paidAt Q (z i)).card:ℝ) := by
    rcases (hi i i.isLt).eq_or_lt with he|he
    · refine ⟨emptyBand ..,?_⟩
      simp [Band.area,Band.width,Band.size,emptyBand,he,Finset.sum_of_isEmpty]
      exact (show Fintype.card Empty = 0 by decide).trans_le (Nat.zero_le n)
    have h1 : l ≤ x i := by
      rw [← h0]
      rcases Nat.eq_zero_or_pos i.val with h'|h'
      · rw [h']
      exact (hi 0 (by omega)).trans (ordered_disjoint hi h' i.isLt.le)
    have h2 : x (i.val+1) ≤ r := hN ▸ ordered_disjoint hi i.isLt le_rfl
    obtain ⟨T,e1,e2,e3⟩ := Band.slot h hd hg hc hm hlong he h1 h2 (hz i)
    refine ⟨T,e1.trans_le ?_,e2,e3⟩
    have := active_bound Q (z i) hQ hn hl
    exact (card_filter_le ..).trans (by omega)
  choose B hb he hw' using hs
  obtain ⟨T,h1,h2,h3⟩ := Band.gather hi h0.ge hN.le B
  refine ⟨T,?_,?_,?_⟩
  · rw [h1]
    simpa using (sum_le_sum (s := univ) fun i _ => hb i)
  · rw [h2];exact ha.trans_eq (sum_congr rfl fun i _ => (he i).symm)
  · rw [h3,← hw];exact sum_congr rfl fun i _ => hw' i

theorem total_portions {m : ℕ} {x : ℕ → ℝ} (h : Mesh D l r m x)
    (Q : Packing a k) (f : Fin k → ℝ) :
    ∑ i : Fin m, paidSum Q (x i) (x (i.val+1)) f = paidSum Q l r f := by
  let F := fun j => paidSum Q l (x j) f
  have e (j) : paidSum Q (x j) (x (j+1)) f = F (j+1) - F j := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact stripSum_add ..
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun j => F (j+1)-F j),sum_range_sub]
  simp [F,h.first,h.last,paidSum,stripSum,portion]

theorem paid_mesh (hQ : Q.cost ≤ 1) (hn : 0 < n) (h : Controls Q.polygon D d)
    (hd : 0 ≤ d) (hg : Guards Q D) {m : ℕ} {x : ℕ → ℝ} (hx : Mesh D l r m x)
    (hm : ∀ i < m, x (i+1)-x i ≤ d)
    (hlong : ∀ i, 2*d < (Q.rect i).long) (hl : ∀ i, 10 / (n:ℝ) ≤ (Q.rect i).long) :
    ∃ T : Band Q d l r, T.size ≤ m*((n+1)*n) ∧
      paidSum Q l r (fun i => (Q.rect i).long - 2*d) ≤ T.area ∧
      T.width = paidSum Q l r (fun _ => 1) := by
  have hi (i) (e : i < m) := hx.inc i _ i.lt_succ_self e
  choose B hb ha hw using fun i : Fin m =>
    paid_strip hQ hn h hd hg (hx.clear _ i.isLt) (hm _ i.isLt) (hi _ i.isLt) hlong hl
  obtain ⟨T,h1,h2,h3⟩ := Band.gather (fun i e => (hi i e).le) hx.first.ge hx.last.le B
  refine ⟨T,?_,?_,?_⟩
  · rw [h1];simpa using (sum_le_sum (s := univ) fun i _ => hb i)
  · rw [h2,← total_portions hx];exact sum_le_sum fun i _ => ha i
  · rw [h3,← total_portions hx];exact sum_congr rfl fun i _ => hw i

end SquareRootLimitPolyominoSitePerimeter.Regular
