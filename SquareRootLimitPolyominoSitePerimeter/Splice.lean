/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Destination

/-!
# Rejoining polygonal arcs

The two open chains are traversed in opposite directions between
their common endpoints. Concatenation preserves the sum of any
additive side statistic, including length and winding.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round Finset
variable {v w : ℕ → ℝ × ℝ} {n m : ℕ}

/-- A simple polygonal arc with its two endpoints distinguished. -/
structure Arc (v : ℕ → ℝ × ℝ) (n : ℕ) : Prop where
  pos : 0 < n
  ne : ∀ i < n, v i ≠ v (i+1)
  meet : ∀ i j, i < j → j < n → ∀ p, p ∈ segment ℝ (v i) (v (i+1)) →
    p ∈ segment ℝ (v j) (v (j+1)) → j = i+1 ∧ p = v j

theorem Arc.first (h : Arc v n) {i : ℕ} (hi : i < n)
    (hp : v 0 ∈ segment ℝ (v i) (v (i+1))) : i = 0 := by
  by_contra e
  obtain ⟨rfl,hp⟩ := h.meet 0 i (by omega) hi _ (left_mem_segment ..) hp
  exact h.ne 0 h.pos hp

theorem Arc.last (h : Arc v n) {i : ℕ} (hi : i < n)
    (hp : v n ∈ segment ℝ (v i) (v (i+1))) : i+1 = n := by
  by_contra e
  have hn : n-1+1 = n := by omega
  have hh := (h.meet i (n-1) (by omega) (by omega) _ hp
    (by rw [hn]; exact right_mem_segment ..)).2
  exact h.ne (n-1) (by omega) (by rw [hn];exact hh.symm)

/-- Concatenate two chains with a common intermediate vertex. -/
def splice (v w : ℕ → ℝ × ℝ) (n : ℕ) (i : ℕ) := if i < n then v i else w (i-n)

theorem splice_left (h : v n = w 0) {i : ℕ} (hi : i ≤ n) : splice v w n i = v i := by
  rcases hi.eq_or_lt with rfl|he
  · simp [splice,h]
  simp [splice,he]

theorem splice_right (v w : ℕ → ℝ × ℝ) (n i : ℕ) :
    splice v w n (n+i) = w i := by simp [splice]

theorem splice_loop (h : v n = w 0) (e : w m = v 0) :
    splice v w n (n+m) = splice v w n 0 := by
  rw [splice_right,splice_left h (Nat.zero_le _),e]

theorem splice_sum {M : Type} [AddCommMonoid M] (h : v n = w 0)
    (m : ℕ) (f : ℝ × ℝ → ℝ × ℝ → M) :
    ∑ j ∈ range (n+m), f (splice v w n j) (splice v w n (j+1)) =
      ∑ j ∈ range n, f (v j) (v (j+1)) + ∑ j ∈ range m, f (w j) (w (j+1)) := by
  rw [sum_range_add]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [splice_left h (mem_range.mp hi).le,splice_left h (mem_range.mp hi)]
  · refine sum_congr rfl fun i _ => ?_
    rw [add_assoc,splice_right,splice_right]

theorem splice_length (h : v n = w 0) (e : w m = v 0) :
    polygonLength (chainPoly (splice v w n) (n+m)) = time v n + time w m := by
  rw [polygonLength_eq_sum_dist]
  simp only [chainPoly,chain_next (splice_loop h e)]
  rw [Fin.sum_univ_eq_sum_range (fun i => dist (splice v w n i) (splice v w n (i+1)))]
  exact splice_sum h m dist

theorem splice_wind (h : v n = w 0) (e : w m = v 0) (z : ℝ × ℝ) :
    winding (chainPoly (splice v w n) (n+m)) z = chainWind v 0 n z + chainWind w 0 m z := by
  rw [winding_chainPoly (splice_loop h e)]
  simp only [chainWind,Nat.Ico_zero_eq_range]
  exact splice_sum h m (fun a b => edgeWind a b z)

theorem splice_boundary (h : v n = w 0) (e : w m = v 0) (z : ℝ × ℝ) :
    z ∈ (chainPoly (splice v w n) (n+m)).boundary ℝ ↔ OnChain v n z ∨ OnChain w m z := by
  rw [mem_chain_boundary (splice_loop h e)]
  constructor
  · rintro ⟨i,hi,hz⟩
    by_cases he : i < n
    · left;exact ⟨i,he,by rwa [splice_left h he.le,splice_left h he] at hz⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
    right; exact ⟨i,by omega,by rwa [add_assoc,splice_right,splice_right] at hz⟩
  · rintro (⟨i,hi,hz⟩|⟨i,hi,hz⟩)
    · exact ⟨i,by omega,by rwa [splice_left h hi.le,splice_left h hi]⟩
    · exact ⟨n+i,by omega,by rwa [add_assoc,splice_right,splice_right]⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
