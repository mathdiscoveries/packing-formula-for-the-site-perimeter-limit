/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Timed

/-!
# Polygonal subarcs on a time interval

The breakpoints and the two endpoint times give a finite chain
covering the entire image, with length at most the elapsed time.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Finset
variable {a m : ℕ} {K : Polygon (ℝ × ℝ) a} {γ : ℝ → ℝ × ℝ}
    {s t : ℝ} {v : ℕ → ℝ × ℝ}

theorem mesh_hit {x : ℕ → ℝ} {D : Finset ℝ} (h : Mesh D s t m x)
    (hst : s < t) {u : ℝ} (hu : u ∈ Icc s t) :
    ∃ i < m, u ∈ Icc (x i) (x (i+1)) := by
  have hp : 0 < m := by
    have e := h.last
    by_contra! hh
    rw [show m = 0 by omega,h.first] at e
    exact hst.ne e
  have ht : ∃ i, i < m ∧ u ≤ x (i+1) :=
    ⟨m-1,by omega,by rw [show m-1+1 = m by omega,h.last];exact hu.2⟩
  obtain ⟨hi,hi'⟩ := Nat.find_spec ht
  refine ⟨_,hi,?_,hi'⟩
  rcases Nat.eq_zero_or_pos (Nat.find ht) with he|he
  · rw [he,h.first];exact hu.1
  by_contra! e
  apply Nat.find_min ht (show Nat.find ht - 1 < Nat.find ht by omega)
  exact ⟨by omega,by rw [Nat.sub_add_cancel he];exact e.le⟩

/-- An arc following the traversal between two times. -/
structure Part (γ : ℝ → ℝ × ℝ) (s t : ℝ) (v : ℕ → ℝ × ℝ) (m : ℕ) : Prop where
  arc : Arc v m
  left : v 0 = γ s
  right : v m = γ t
  image : ∀ p, OnChain v m p ↔ p ∈ γ '' Icc s t
  length : time v m ≤ t-s

theorem Timed.part (h : Timed K γ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ polygonLength K)
    (hne : s ≠ 0 ∨ t ≠ polygonLength K) :
    ∃ m v, Part γ s t v m := by
  obtain ⟨D,hd⟩ := h.straight
  obtain ⟨m,_,x,hx⟩ := mesh D hst
  let v := γ ∘ x
  have inj : InjOn γ (Icc s t) := by
    have aux : ∀ u ∈ Icc s t, ∀ w ∈ Icc s t, u < w → γ u ≠ γ w := by
      intro u hu w hw huw he
      obtain ⟨hu',hw'⟩ := h.unique _ _ (hs.trans hu.1) huw (hw.2.trans ht) he
      exact hne.elim (fun h => h (by linarith [hu.1])) (fun h => h (by linarith [hw.2]))
    intro u hu w hw he
    exact (lt_trichotomy u w).elim (fun e => False.elim (aux u hu w hw e he))
      (fun e => e.resolve_right (fun e => aux w hw u hu e he.symm))
  have mem (i) (hi : i ≤ m) : x i ∈ Icc s t := by
    rw [← hx.first,← hx.last]
    exact ⟨(Nat.zero_le i).eq_or_lt.elim (fun e => by rw [e]) (fun e => (hx.inc _ _ e hi).le),
      hi.eq_or_lt.elim (fun e => by rw [e]) (fun e => (hx.inc _ _ e le_rfl).le)⟩
  have sub (i) (hi : i < m) := Icc_subset_Icc (mem i hi.le).1 (mem _ hi).2
  have inc (i) (hi : i < m) := hx.inc _ _ i.lt_succ_self hi
  have eq (i) (hi : i < m) :
      segment ℝ (v i) (v (i+1)) = γ '' Icc (x i) (x (i+1)) :=
    (hd _ _ (hs.trans (mem i hi.le).1) (inc i hi) ((mem _ hi).2.trans ht) (hx.clear _ hi)).symm
  refine ⟨m,v,⟨?_,fun i hi e => (inc i hi).ne (inj (mem i hi.le) (mem _ hi) e),?_⟩,
    by simp [v,hx.first],by simp [v,hx.last],?_,?_⟩
  · obtain ⟨i,hi,_⟩ := mesh_hit hx hst (left_mem_Icc.mpr hst.le)
    omega
  · intro i j hij hj p hi he
    rw [eq i (hij.trans hj)] at hi
    rw [eq j hj] at he
    obtain ⟨u,hu,rfl⟩ := hi
    obtain ⟨w,hw,he⟩ := he
    have := inj (sub j hj hw) (sub i (hij.trans hj) hu) he
    subst w
    have e : j = i+1 := by
      by_contra hh
      exact (hx.inc (i+1) j (by omega) hj.le).not_ge (hw.1.trans hu.2)
    exact ⟨e,congrArg γ (le_antisymm (hu.2.trans_eq (by rw [e])) hw.1)⟩
  · intro p
    constructor
    · rintro ⟨i,hi,he⟩
      rw [eq i hi] at he
      exact image_mono (sub i hi) he
    rintro ⟨u,hu,rfl⟩
    obtain ⟨i,hi,hu⟩ := mesh_hit hx hst hu
    exact ⟨i,hi,by rw [eq i hi];exact ⟨_,hu,rfl⟩⟩
  calc
    _ ≤ ∑ i ∈ range m, (x (i+1)-x i) := by
      refine sum_le_sum fun i hi => ?_
      rw [dist_comm]
      exact (h.lip _ _).trans_eq (abs_of_pos (sub_pos.mpr (inc i (mem_range.mp hi))))
    _ = _ := by rw [sum_range_sub,hx.first,hx.last]

end SquareRootLimitPolyominoSitePerimeter.Regular
