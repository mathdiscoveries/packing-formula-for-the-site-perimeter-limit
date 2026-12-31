/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Block

/-!
# Flat ends under short-arc compression

Count crossings to the right of a threshold on a specified horizontal
line, with sign. Only a single original edge contributes. The count
survives subdivision and grouping away from the ends of a boundary segment.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Round
open Num Set Metric Filter Topology
variable {n : ℕ} {K : Polygon (ℝ × ℝ) n} {v : ℕ → ℝ × ℝ} {κ σ : ℕ → ℕ} {l m : ℕ}

theorem flat_near (hs : IsSimplePolygon K) {x y : ℝ}
    (hb : ∀ z : ℝ, |z-x| ≤ 2 → (z,y) ∈ K.boundary ℝ)
    {z : ℝ} (hz : |z-x| < 2) :
    ∃ r > 0, ∀ a ∈ ball (z,y) r, a ∈ K.boundary ℝ → a.2 = y := by
  obtain ⟨r,hr,u,w,_,he⟩ := boundary_near hs (hb z hz.le)
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min hr (sub_pos.mpr hz))
  obtain ⟨hd₁,hd₂⟩ := lt_min_iff.mp hd'
  have hp : (z+d,y) ∈ rays (z,y) u w := by
    apply (he _ _).mp
    · exact hb _ (by rw [abs_le]; constructor <;> linarith [neg_le_abs (z-x),le_abs_self (z-x)])
    · simpa [mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos hd,hr] using hd₁
  have hn : (z-d,y) ∈ rays (z,y) u w := by
    apply (he _ _).mp
    · exact hb _ (by rw [abs_le]; constructor <;> linarith [neg_le_abs (z-x),le_abs_self (z-x)])
    · simpa [mem_ball,Prod.dist_eq,Real.dist_eq,abs_of_pos hd,hr] using hd₁
  obtain ⟨a,ha,ha'⟩ := hp
  obtain ⟨b,hb,hb'⟩ := hn
  have upos (v : ℝ × ℝ) (h : (z+d,y) = (z,y) + a • v) : 0 < v.1 ∧ v.2 = 0 := by
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at h
    have ht : 0 < a * v.1 := by linarith
    exact ⟨pos_of_mul_pos_right ht ha, (mul_eq_zero.mp (show a * v.2 = 0 by linarith)).resolve_left
      (left_ne_zero_of_mul ht.ne')⟩
  have uneg (v : ℝ × ℝ) (h : (z-d,y) = (z,y) + b • v) : v.1 < 0 ∧ v.2 = 0 := by
    simp only [Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] at h
    have ht : b * v.1 < 0 := by linarith
    exact ⟨lt_of_not_ge fun h => ht.not_ge (mul_nonneg hb h),
      (mul_eq_zero.mp (show b * v.2 = 0 by linarith)).resolve_left (left_ne_zero_of_mul ht.ne)⟩
  have hv : u.2 = 0 ∧ w.2 = 0 := by
    rcases ha' with h|h <;> rcases hb' with g|g <;> have := upos _ h <;> have := uneg _ g <;> grind
  refine ⟨r,hr,fun p hp h => ?_⟩
  obtain ⟨c,_,rfl|rfl⟩ := (he p hp).mp h <;> simp [hv]

theorem flat_next (hs : IsSimplePolygon K) {x y : ℝ}
    (hb : ∀ z : ℝ, |z-x| ≤ 2 → (z,y) ∈ K.boundary ℝ)
    {a b : ℝ × ℝ} (ha : |a.1-x| < 2) (hay : a.2 = y)
    (he : segment ℝ a b ⊆ K.boundary ℝ) : b.2 = y := by
  obtain ⟨r,hr,hh⟩ := flat_near hs hb ha
  have h : (a.1,y) = a := by rw [← hay]
  rw [h] at hh
  obtain ⟨d,h1,h2,h3⟩ := ((tendsto_dir a (b-a)).eventually (ball_mem_nhds a hr) |>.and
    ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))))).exists
  have hv := hh _ h1 (he (by rw [segment_eq_image']; exact ⟨d,⟨h2.le,le_of_lt h3⟩,rfl⟩))
  simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul,Prod.snd_sub] at hv
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (show d*(b.2-a.2) = 0 by linarith)).resolve_left h2.ne')).trans hay

end SquareRootLimitPolyominoSitePerimeter.Round
