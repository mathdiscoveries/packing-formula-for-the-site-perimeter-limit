/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Param

/-!
# Applying the regular scale to simple polygons

The traversal may wait at its last point after it closes. With the
unit cost budget it has returned by time one. Each dyadic window
therefore gives a short connected subset of the boundary.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set

/-- Polygon traversal with time measured by length. -/
structure Traverses {n : ℕ} (K : Polygon (ℝ × ℝ) n) (γ : ℝ → ℝ × ℝ) : Prop where
  lip : ∀ s t, dist (γ s) (γ t) ≤ |s-t|
  loop : γ (polygonLength K) = γ 0
  image : γ '' Icc 0 (polygonLength K) = K.boundary ℝ
  stays : ∀ t : ℝ, γ t ∈ K.boundary ℝ

theorem traversal {n : ℕ} {K : Polygon (ℝ × ℝ) n} (hs : IsSimplePolygon K) :
    ∃ γ, Traverses K γ := by
  have hn : 0 < n := by have := hs.1;omega
  let v := fun i : ℕ => K ⟨i%n,Nat.mod_lt _ hn⟩
  have hv : v n = v 0 := by simp [v]
  have hl : ∀ i : Fin n, v i = K i := fun i => by simp [v,Nat.mod_eq_of_lt i.isLt]
  have hr : ∀ i : Fin n, v (i.val+1) = K (finRotate n i) :=
    fun i => (Round.chain_next hv i).symm.trans (hl _)
  have ne (i) (hi : i < n) : v i ≠ v (i+1) := by
    rw [show v i = _ from hl ⟨i,hi⟩,show v (i+1) = _ from hr ⟨i,hi⟩]
    exact hs.2.1 _
  have e : time v n = polygonLength K := by
    rw [time,polygonLength_eq_sum_dist,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by rw [hl i,hr i]
  obtain ⟨γ,hg,h0,hN,hγ⟩ := path_aux v n ne
  have hseg (i : Fin n) : γ '' Icc (time v i) (time v (i.val+1)) = K.edgeSet ℝ i := by
    rw [Set.EqOn.image_eq (show EqOn γ (step v i) _ from hγ _ i.isLt),
      image_step _ _ (ne _ i.isLt),Num.edgeSet_eq,hr i,hl i]
  have him : γ '' Icc 0 (time v n) = K.boundary ℝ := by
    ext z
    rw [Polygon.boundary,mem_iUnion]
    constructor
    · rintro ⟨t,⟨h1,h2⟩,rfl⟩
      have hit : ∀ m, 0 < m → t ≤ time v m →
          ∃ i : Fin m, t ∈ Icc (time v i) (time v (i.val+1)) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          intro _ hm
          rcases le_total (time v m) t with h|h
          · exact ⟨⟨m,by omega⟩,h,hm⟩
          by_cases hm0 : m = 0
          · subst m
            exact ⟨0,by simpa [time] using h1,hm⟩
          obtain ⟨i,hi⟩ := ih (by omega) h
          exact ⟨i.castSucc,hi⟩
      obtain ⟨i,hi⟩ := hit n hn h2
      exact ⟨i,by rw [← hseg];exact ⟨t,hi,rfl⟩⟩
    · rintro ⟨i,hi⟩
      rw [← hseg] at hi
      exact image_mono (Icc_subset_Icc (by unfold time;positivity) (time_mono v i.isLt)) hi
  refine ⟨γ,hg,by rw [← e,h0 _ le_rfl,hN _ le_rfl,hv],by rwa [← e],?_⟩
  intro t
  rw [← him]
  have hlen : 0 ≤ time v n := by unfold time;positivity
  rcases le_total t 0 with ht|ht
  · exact ⟨0,⟨le_rfl,hlen⟩,by rw [h0 _ le_rfl,h0 _ ht]⟩
  rcases le_total t (time v n) with hh|hh
  · exact ⟨t,⟨ht,hh⟩,rfl⟩
  exact ⟨_,⟨hlen,le_rfl⟩,by rw [hN _ le_rfl,hN _ hh]⟩

theorem Traverses.continuous {a : ℕ} {K : Polygon (ℝ × ℝ) a} {γ : ℝ → ℝ × ℝ}
    (h : Traverses K γ) : Continuous γ := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  exact fun x y => by simpa [Real.dist_eq] using h.lip x y

theorem regular_polygon {a : ℕ} {K : Polygon (ℝ × ℝ) a} (hs : IsSimplePolygon K)
    {n : ℕ} (hn : 1000 ≤ n) :
    ∃ γ, Traverses K γ ∧ ∃ b : ℕ, b ≤ n^20 ∧ n^10 ≤ 2^b ∧
      ∃ D ⊆ Finset.range (2^b), D.card * n ≤ 2^b ∧
        ∀ i ∈ Finset.range (2^b), i ∉ D → ∀ t ∈ Icc (0:ℝ) 1,
          |deviation (fun s => (γ s).1) (2^b) i t| ≤ 1/(n:ℝ)^4 ∧
          |deviation (fun s => (γ s).2) (2^b) i t| ≤ 1/(n:ℝ)^4 := by
  obtain ⟨γ,h⟩ := traversal hs
  have he := h.lip
  simp only [Prod.dist_eq,Real.dist_eq,max_le_iff] at he
  exact ⟨γ,h,scale (fun s t => (he s t).1) (fun s t => (he s t).2) hn⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
