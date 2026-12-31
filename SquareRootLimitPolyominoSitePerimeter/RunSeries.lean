/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.CommonMesh

/-!
# Combining a finite series of graph pieces

The number of edges and the time budgets add. The combined graph
realizes every requested slot from each of the pieces.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {A s Y : ℝ}

theorem run_series (P : ℕ → ℝ × ℝ) (N : ℕ → ℕ) (u : ℕ → ℝ)
    (F : ℕ → ℝ → ℝ → Prop) (m : ℕ) (hm : 0 < m)
    (hr : ∀ i < m, ∃ g, Run A s Y (P i) (P (i+1)) (N i) (u i) (F i) g) :
    ∃ g, Run A s Y (P 0) (P m) (∑ i ∈ range m, N i) (∑ i ∈ range m, u i)
      (fun l r => ∃ i < m, F i l r) g := by
  induction m with
  | zero => omega
  | succ m ih =>
    obtain ⟨f,hf⟩ := hr m (by omega)
    rcases Nat.eq_zero_or_pos m with rfl|h
    · simp only [sum_range_succ,sum_range_zero,zero_add]
      refine ⟨f,hf.weaken le_rfl ?_⟩
      rintro l r ⟨i,hi,he⟩
      rwa [show i = 0 by omega] at he
    obtain ⟨g,hg⟩ := ih h (fun i hi => hr i (by omega))
    rw [sum_range_succ,sum_range_succ]
    refine ⟨_,(hg.append hf).weaken le_rfl ?_⟩
    rintro l r ⟨i,hi,he⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|e
    · right;rwa [← e]
    exact Or.inl ⟨i,e,he⟩

theorem time_piece (v : ℕ → ℝ × ℝ) (i j : ℕ) (he : i ≤ j) :
    time (fun k => v (i+k)) (j-i) = time v j - time v i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le he
  unfold time
  rw [sum_range_add,Nat.add_sub_cancel_left,add_sub_cancel_left]
  simp [add_assoc]

theorem run_segments {m n : ℕ} (v : ℕ → ℝ × ℝ) (σ N : ℕ → ℕ)
    (F : ℕ → ℝ → ℝ → Prop) (η : ℝ) (hm : 0 < m)
    (h0 : σ 0 = 0) (hN : σ m = n) (hi : ∀ i < m, σ i ≤ σ (i+1))
    (hr : ∀ i < m, ∃ g, Run A s Y ((v (σ i)).1,(v (σ i)).2+30*η)
        ((v (σ (i+1))).1,(v (σ (i+1))).2+30*η) (N i)
        (time (fun j => v (σ i+j)) (σ (i+1)-σ i)) (F i) g) :
    ∃ g, Run A s Y ((v 0).1,(v 0).2+30*η) ((v n).1,(v n).2+30*η)
      (∑ i ∈ range m, N i) (time v n) (fun l r => ∃ i < m, F i l r) g := by
  let P := fun i => ((v (σ i)).1,(v (σ i)).2+30*η)
  let u := fun i => time v (σ (i+1)) - time v (σ i)
  have h : ∀ i < m, ∃ g, Run A s Y (P i) (P (i+1)) (N i) (u i) (F i) g := by
    intro i he
    obtain ⟨g,hg⟩ := hr i he
    rw [time_piece _ _ _ (hi i he)] at hg
    exact ⟨_,hg⟩
  have e := run_series P N u F m hm h
  unfold P u at e
  rw [sum_range_sub (fun i => time v (σ i)),hN,h0,show time v 0 = 0 by simp [time],sub_zero] at e
  exact e

end SquareRootLimitPolyominoSitePerimeter.Regular
