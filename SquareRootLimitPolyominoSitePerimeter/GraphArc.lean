/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Rejoin

/-!
# A graph with vertical connectors

Join a strictly advancing graph to two lower endpoints on the
extreme vertical lines. Only the two connectors may be vertical.
Their lengths are the only addition to the graph length.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Round Num Set Finset
variable {v : ℕ → ℝ × ℝ} {n : ℕ} {p q : ℝ × ℝ}

theorem same_abscissa {a b z t : ℝ × ℝ} (h : a.1 ≠ b.1)
    (hz : z ∈ segment ℝ a b) (ht : t ∈ segment ℝ a b) (he : z.1 = t.1) : z = t := by
  rw [segment_eq_image'] at hz ht
  obtain ⟨s,_,rfl⟩ := hz
  obtain ⟨u,_,rfl⟩ := ht
  change a.1+s*(b.1-a.1) = a.1+u*(b.1-a.1) at he
  rw [mul_right_cancel₀ (sub_ne_zero.mpr h.symm) (add_left_cancel he)]

theorem graph_arc (hn : 3 ≤ n) (hne : ∀ i < n, v i ≠ v (i+1))
    (h : ∀ i < n, (v i).1 ≤ (v (i+1)).1)
    (h' : ∀ i, 0 < i → i+1 < n → (v i).1 < (v (i+1)).1) : Arc v n := by
  refine ⟨by omega,hne,?_⟩
  intro i j hij hj z h1 h2
  have h3 := ordered_disjoint (x := fun i => (v i).1) h hij hj.le
  have h4 := segment_x h1
  have h5 := segment_x h2
  have hi := h i (by omega)
  have hj' := h j hj
  have e : (v (i+1)).1 = (v j).1 ∧ z.1 = (v j).1 := by grind
  have he : j = i+1 := by
    by_contra hne'
    have hs := h' (i+1) (by omega) (by omega)
    have h6 := ordered_disjoint (x := fun i => (v i).1) h (by omega : i+1 < j) hj.le
    exact (hs.trans_le h6).ne e.1
  refine ⟨he,?_⟩
  by_cases ht : j+1 < n
  · exact same_abscissa (h' j (by omega) ht).ne h2 (left_mem_segment ..) e.2
  rw [he]
  exact same_abscissa (h' i (by omega) (by omega)).ne h1 (right_mem_segment ..)
    (e.2.trans e.1.symm)

/-- Insert connectors before and after the graph. -/
def legs (p q : ℝ × ℝ) (v : ℕ → ℝ × ℝ) (n : ℕ) : ℕ → ℝ × ℝ
  | 0 => p
  | i+1 => if i ≤ n then v i else q

theorem legs_first (p q : ℝ × ℝ) (v : ℕ → ℝ × ℝ) (n : ℕ) : legs p q v n 0 = p := rfl

theorem legs_last (p q : ℝ × ℝ) (v : ℕ → ℝ × ℝ) (n : ℕ) : legs p q v n (n+2) = q :=
  ite_eq_right (Nat.not_succ_le_self _)

theorem legs_mid (p q : ℝ × ℝ) (v : ℕ → ℝ × ℝ) {i : ℕ} (hi : i ≤ n) :
    legs p q v n (i+1) = v i := ite_eq_left hi

theorem legs_arc (hn : 0 < n) (hx : ∀ i < n, (v i).1 < (v (i+1)).1)
    (h0 : p.1 = (v 0).1) (hn' : q.1 = (v n).1)
    (hp : p.2 < (v 0).2) (hq : q.2 < (v n).2) :
    Arc (legs p q v n) (n+2) := by
  have hm (i) (hi : i < n) : (legs p q v n (i+1)).1 < (legs p q v n (i+2)).1 := by
    rw [legs_mid _ _ _ hi.le,legs_mid _ _ _ hi];exact hx i hi
  apply graph_arc (by omega)
  · rintro (_|i) hi
    · rw [legs_first,legs_mid _ _ _ (Nat.zero_le _)]
      exact fun e => hp.ne (congrArg Prod.snd e)
    rcases (show i ≤ n by omega).eq_or_lt with rfl|hi'
    · rw [legs_last,legs_mid _ _ _ le_rfl]
      exact fun e => hq.ne (congrArg Prod.snd e.symm)
    exact fun e => (hm i hi').ne (congrArg Prod.fst e)
  · rintro (_|i) hi
    · rw [legs_first,legs_mid _ _ _ (Nat.zero_le _)];exact h0.le
    rcases (show i ≤ n by omega).eq_or_lt with rfl|hi'
    · rw [legs_last,legs_mid _ _ _ le_rfl];exact hn'.ge
    exact (hm i hi').le
  · rintro (_|i) hi hi'
    · omega
    exact hm i (by omega)

theorem legs_cases {z : ℝ × ℝ} :
    OnChain (legs p q v n) (n+2) z ↔
      z ∈ segment ℝ p (v 0) ∨ OnChain v n z ∨ z ∈ segment ℝ (v n) q := by
  constructor
  · rintro ⟨_|i,hi,h⟩
    · left;rwa [legs_first,legs_mid _ _ _ (Nat.zero_le _)] at h
    rcases (show i ≤ n by omega).eq_or_lt with rfl|hi'
    · right;right;rwa [legs_last,legs_mid _ _ _ le_rfl] at h
    exact Or.inr (Or.inl ⟨i,hi',by rwa [legs_mid _ _ _ hi'.le,legs_mid _ _ _ hi'] at h⟩)
  · rintro (he|⟨i,hi,he⟩|he)
    · exact ⟨0,by omega,by rwa [legs_first,legs_mid _ _ _ (Nat.zero_le _)]⟩
    · exact ⟨i+1,by omega,by rwa [legs_mid _ _ _ hi.le,legs_mid _ _ _ hi]⟩
    exact ⟨n+1,by omega,by rwa [legs_last,legs_mid _ _ _ le_rfl]⟩

theorem legs_length (h0 : p.1 = (v 0).1) (hn : q.1 = (v n).1)
    (hp : p.2 < (v 0).2) (hq : q.2 < (v n).2) :
    time (legs p q v n) (n+2) = time v n + ((v 0).2-p.2) + ((v n).2-q.2) := by
  rw [time_succ,legs_last,legs_mid _ _ _ le_rfl,time,sum_range_succ']
  have e : (∑ i ∈ range n, dist (legs p q v n (i+1)) (legs p q v n (i+2))) = time v n := by
    refine sum_congr rfl fun i hi => ?_
    rw [legs_mid _ _ _ (mem_range.mp hi).le,legs_mid _ _ _ (mem_range.mp hi)]
  rw [e,legs_first,legs_mid _ _ _ (Nat.zero_le _),dist_comm p,Prod.dist_eq,Prod.dist_eq,
    h0,hn,dist_self,dist_self,Real.dist_eq,Real.dist_eq,
    abs_of_pos (sub_pos.mpr hp),abs_of_pos (sub_pos.mpr hq),max_eq_right (by linarith),
    max_eq_right (by linarith)]

end SquareRootLimitPolyominoSitePerimeter.Regular
