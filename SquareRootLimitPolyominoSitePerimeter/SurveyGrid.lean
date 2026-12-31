/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.SurveyBound

/-!
# A common transverse refinement

At regular scale 1/p, take p² uniform steps and include the
endpoints of all group spans. Also include the controlling cuts
at scale 1/n. Their neighborhoods can be omitted independently
of the number of groups.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {a k p n : ℕ}

/-- The transverse step used with p parameter windows. -/
noncomputable def pitch (p : ℕ) : ℝ := 1/((p^2:ℕ):ℝ)

theorem survey_grid (Q : Packing a k) (hQ : Q.cost ≤ 1)
    (hn : 1000 ≤ n) (hp : n^10 ≤ p) (hp' : p ≤ 2^(n^20))
    (F : Finset ℝ) (hF : F.card ≤ 6*p) (hC : Controls Q.polygon F (1/n)) :
    ∃ (D : Finset ℝ) (l r : ℝ) (m : ℕ) (x : ℕ → ℝ),
      F ⊆ D ∧ (∀ i, l ≤ (Q.rect i).x₀ ∧ (Q.rect i).x₁ ≤ r) ∧
      Controls Q.polygon D (1/n) ∧ Mesh D l r m x ∧
      (∀ i < m, x (i+1)-x i ≤ pitch p) ∧ m ≤ 2^(n^24) := by
  have hnp : n ≤ p := le_trans (by simpa using Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 1 ≤ 10)) hp
  obtain ⟨a,rfl⟩ : ∃ b, a = b+1 := ⟨a-1,by have := Q.simple.1;omega⟩
  let u := (Q.polygon 0).1 - 1/2
  let G := (range (p^2+1)).image (fun j : ℕ => u+(j:ℝ)/((p^2:ℕ):ℝ))
  let D := F ∪ G
  have hD : F ⊆ D := subset_union_left
  have he : G.card ≤ p^2+1 := card_image_le.trans (card_range _).le
  obtain ⟨m,hm,x,hx⟩ := mesh D (show u < u+1 by linarith)
  refine ⟨D,u,u+1,m,x,hD,?_,hC.mono hD,hx,?_,?_⟩
  · intro i
    let b := Q.rect i
    have hxy (t) (ht : t ∈ Set.Icc b.x₀ b.x₁) : u ≤ t ∧ t ≤ u+1 := by
      have h := Metric.mem_closedBall.mp (polygonDisk_subset_length _
        (Q.inside i (show (t,b.y₀) ∈ b.carrier from ⟨ht,le_rfl,b.hy.le⟩)))
      rw [Prod.dist_eq,max_le_iff,Real.dist_eq,abs_le] at h
      have := Q.paidWidth_nonneg
      unfold Packing.cost at hQ
      unfold u
      simp only at h
      constructor <;> linarith
    exact ⟨(hxy _ ⟨le_rfl,b.hx.le⟩).1,(hxy _ ⟨b.hx.le,le_rfl⟩).2⟩
  · intro i hi
    have hpos : 0 < p := by omega
    apply grid_gap (show 0 < p^2 by positivity) (l := u)
    · rw [← hx.first]
      rcases Nat.eq_zero_or_pos i with rfl|h
      · exact le_rfl
      exact (hx.inc _ _ h hi.le).le
    · rw [← hx.last]
      rcases (show i+1 ≤ m from hi).eq_or_lt with h|h
      · rw [h]
      exact (hx.inc _ _ h le_rfl).le
    exact fun j hj => hx.clear i hi _ (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hj)))
  refine hm.trans (le_trans ?_ (scale_room hn hp'))
  have ht : D.card ≤ F.card + G.card := card_union_le ..
  have h2 : p^2 + 6*p + 2 ≤ p^2*2 := by nlinarith
  have h3 : p^2*2 ≤ p^2*p^2 := Nat.mul_le_mul_left _ (by nlinarith)
  rw [show p^4 = p^2*p^2 by ring];omega

end SquareRootLimitPolyominoSitePerimeter.Regular
