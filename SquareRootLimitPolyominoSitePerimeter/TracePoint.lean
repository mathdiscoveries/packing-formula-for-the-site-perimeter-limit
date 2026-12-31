/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RunSeries

/-!
# Recovering the old boundary point after a small vertical move

A point moves vertically by at most d in a direction that stays
clear of the old boundary for distance 2d. Even when both directions
are used at once, the original point is unique.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round
variable {a n : ℕ} {v : ℕ → ℝ × ℝ} {K : Polygon (ℝ × ℝ) a} {d : ℝ}
  {p q z : ℝ × ℝ}

/-- The point z is obtained by moving p by at most d, with full
clearance for twice that distance in the chosen direction. -/
def Move (K : Polygon (ℝ × ℝ) a) (d : ℝ) (p z : ℝ × ℝ) : Prop :=
  p ∈ K.boundary ℝ ∧ p.1 = z.1 ∧ |z.2-p.2| ≤ d ∧
    ((p.2 ≤ z.2 ∧ ∀ y : ℝ, p.2 < y → y ≤ p.2+2*d → (p.1,y) ∉ K.boundary ℝ) ∨
     (z.2 ≤ p.2 ∧ ∀ y : ℝ, p.2-2*d ≤ y → y < p.2 → (p.1,y) ∉ K.boundary ℝ))

theorem Move.unique (hp : Move K d p z) (hq : Move K d q z) : p = q := by
  obtain ⟨hp,h1,h2,h3⟩ := hp
  obtain ⟨hq,h4,h5,h6⟩ := hq
  rw [abs_le] at h2 h5
  have e := h1.trans h4.symm
  refine Prod.ext e ?_
  by_contra he
  rcases lt_or_gt_of_ne he with h|h
  · rcases h3 with ⟨-,hu⟩|⟨hs,-⟩
    · exact hu _ h (by linarith) (by rwa [e])
    rcases h6 with ⟨ht,-⟩|⟨-,hd⟩
    · linarith
    exact hd _ (by linarith) h (by rwa [← e])
  · rcases h6 with ⟨-,hu⟩|⟨hs,-⟩
    · exact hu _ h (by linarith) (by rwa [← e])
    rcases h3 with ⟨ht,-⟩|⟨-,hd⟩
    · linarith
    exact hd _ (by linarith) h (by rwa [e])

theorem moved_disjoint {T U S V : Set (ℝ × ℝ)}
    (h : Disjoint T U)
    (hs : ∀ z ∈ S, ∃ p ∈ T, Move K d p z) (hv : ∀ z ∈ V, ∃ p ∈ U, Move K d p z) :
    Disjoint S V := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨p,hp,he⟩ := hs _ hz
  obtain ⟨q,hq,he'⟩ := hv _ hz'
  exact Set.disjoint_left.mp h hp ((he.unique he').symm ▸ hq)

theorem chain_compact (v : ℕ → ℝ × ℝ) (n : ℕ) :
    IsCompact {p | OnChain v n p} := by
  have h : {p | OnChain v n p} =
      ⋃ i ∈ Finset.range n, segment ℝ (v i) (v (i+1)) := by
    ext; simp [OnChain]
  rw [h]
  apply (Finset.finite_toSet _).isCompact_biUnion
  intro i _
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

theorem chain_at {x : ℝ} (hn : 0 < n) (hl : (v 0).1 ≤ x) (hr : x ≤ (v n).1) :
    ∃ y, OnChain v n (x,y) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : (v n).1 ≤ x
    · obtain ⟨p,hp,he⟩ := (convex_segment (v n) (v (n+1))).isPreconnected.intermediate_value
        (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) continuous_fst.continuousOn
        (show x ∈ Icc (v n).1 (v (n+1)).1 from ⟨h,hr⟩)
      exact ⟨p.2,n,by omega,by rw [← he]; exact hp⟩
    rcases Nat.eq_zero_or_pos n with rfl|hne
    · exact False.elim (h hl)
    obtain ⟨y,i,hi,he⟩ := ih hne (le_of_not_ge h)
    exact ⟨y,i,by omega,he⟩

theorem chain_top {x : ℝ} (hn : 0 < n) (hl : (v 0).1 ≤ x) (hr : x ≤ (v n).1) :
    ∃ y, OnChain v n (x,y) ∧ ∀ t, OnChain v n (x,t) → t ≤ y := by
  let T := {p : ℝ × ℝ | OnChain v n p} ∩ {p | p.1 = x}
  have ht : IsCompact T := (chain_compact ..).inter_right
    (isClosed_eq continuous_fst continuous_const)
  obtain ⟨u,hu⟩ := chain_at hn hl hr
  obtain ⟨⟨b,y⟩,⟨hy,hb⟩,he⟩ := ht.exists_isMaxOn
    (show T.Nonempty from ⟨(x,u),hu,rfl⟩) continuous_snd.continuousOn
  change b = x at hb
  subst b
  exact ⟨y,hy,fun t h => he (show (x,t) ∈ T from ⟨h,rfl⟩)⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
