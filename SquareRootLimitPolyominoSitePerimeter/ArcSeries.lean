/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.MoveGraph

/-!
# Joining a finite sequence of simple arcs

Each pair of pieces in an open sequence is disjoint, apart from
the common endpoint of successive pieces. Concatenation retains
every segment and adds times and signed crossings.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round Finset
variable {v w : ℕ → ℝ × ℝ} {n m : ℕ}

theorem splice_chain (h : v n = w 0) (m : ℕ) (z : ℝ × ℝ) :
    OnChain (splice v w n) (n+m) z ↔ OnChain v n z ∨ OnChain w m z := by
  constructor
  · rintro ⟨i,hi,hz⟩
    by_cases he : i < n
    · left;exact ⟨i,he,by rwa [splice_left h he.le,splice_left h he] at hz⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
    right; exact ⟨i,by omega,by rwa [add_assoc,splice_right,splice_right] at hz⟩
  · rintro (⟨i,hi,hz⟩|⟨i,hi,hz⟩)
    · exact ⟨i,by omega,by rwa [splice_left h hi.le,splice_left h hi]⟩
    · exact ⟨n+i,by omega,by rwa [add_assoc,splice_right,splice_right]⟩

theorem Arc.append (hv : Arc v n) (hw : Arc w m) (h : v n = w 0)
    (hs : ∀ p, OnChain v n p → OnChain w m p → p = v n) :
    Arc (splice v w n) (n+m) := by
  refine ⟨by have := hv.pos;omega,?_,?_⟩
  · intro i hi
    by_cases hi' : i < n
    · rw [splice_left h hi'.le,splice_left h hi']
      exact hv.ne _ hi'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hi')
    rw [add_assoc,splice_right,splice_right]
    exact hw.ne _ (by omega)
  intro i j hij hj p hi' hj'
  by_cases hjn : j < n
  · rw [splice_left h (hij.trans hjn).le,splice_left h (hij.trans hjn)] at hi'
    rw [splice_left h hjn.le,splice_left h hjn] at hj'
    rw [splice_left h hjn.le]
    exact hv.meet _ _ hij hjn p hi' hj'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hjn)
  rw [add_assoc,splice_right,splice_right] at hj'
  rw [splice_right]
  by_cases hin : i < n
  · rw [splice_left h hin.le,splice_left h hin] at hi'
    have e := hs p ⟨i,hin,hi'⟩ ⟨j,by omega,hj'⟩
    subst p
    have h1 := hv.last hin hi'
    have h2 := hw.first (show j < m by omega) (by rwa [← h])
    exact ⟨by omega,by rw [h2,h]⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hin)
  rw [add_assoc,splice_right,splice_right] at hi'
  obtain ⟨h1,h2⟩ := hw.meet i j (by omega) (by omega) p hi' hj'
  exact ⟨by omega,h2⟩

theorem arc_series (v : ℕ → ℕ → ℝ × ℝ) (N : ℕ → ℕ) (P : ℕ → ℝ × ℝ) (m : ℕ)
    (hm : 0 < m) (ha : ∀ i < m, Arc (v i) (N i))
    (h0 : ∀ i < m, v i 0 = P i) (h1 : ∀ i < m, v i (N i) = P (i+1))
    (hs : ∀ i j, i < j → j < m → ∀ p, OnChain (v i) (N i) p → OnChain (v j) (N j) p →
      j = i+1 ∧ p = P j) :
    ∃ g, Arc g (∑ i ∈ Finset.range m, N i) ∧ g 0 = P 0 ∧ g (∑ i ∈ Finset.range m, N i) = P m ∧
      (∀ p, OnChain g (∑ i ∈ Finset.range m, N i) p ↔ ∃ i < m, OnChain (v i) (N i) p) ∧
      time g (∑ i ∈ Finset.range m, N i) = ∑ i ∈ Finset.range m, time (v i) (N i) ∧
      ∀ z, chainWind g 0 (∑ i ∈ Finset.range m, N i) z =
        ∑ i ∈ Finset.range m, chainWind (v i) 0 (N i) z := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl|h
    · refine ⟨v 0,?_⟩
      simp [ha 0 hm,h0 0 hm,h1 0 hm]
    obtain ⟨g,hg,he,hf,hc,ht,hw⟩ := ih h (fun i hi => ha _ (by omega : i < m+1))
      (fun i hi => h0 _ (by omega : i < m+1)) (fun i hi => h1 _ (by omega : i < m+1))
      (fun i j hij hj => hs i j hij (by omega))
    let b := ∑ i ∈ Finset.range m, N i
    have e : g b = v m 0 := hf.trans (h0 m (by omega)).symm
    have e' : ∀ p, OnChain g b p → OnChain (v m) (N m) p → p = g b := by
      intro p hp hp'
      obtain ⟨i,hi,hz⟩ := (hc p).mp hp
      exact (hs _ _ hi (by omega) p hz hp').2.trans hf.symm
    simp only [sum_range_succ]
    refine ⟨splice g (v m) b,hg.append (ha _ (by omega)) e e',
      (splice_left e (Nat.zero_le _)).trans he,(splice_right ..).trans (h1 m (by omega)),?_,?_,?_⟩
    · intro p
      rw [splice_chain e,hc]
      constructor
      · rintro (⟨i,hi,hp⟩|hp)
        · exact ⟨i,by omega,hp⟩
        exact ⟨m,by omega,hp⟩
      rintro ⟨i,hi,hp⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hl
      · exact Or.inr hp
      exact Or.inl ⟨i,hl,hp⟩
    · rw [← ht]
      exact splice_sum e (N m) dist
    · intro z
      rw [← hw]
      simp only [chainWind,Nat.Ico_zero_eq_range]
      exact splice_sum e (N m) (fun a b => edgeWind a b z)

end SquareRootLimitPolyominoSitePerimeter.Regular
