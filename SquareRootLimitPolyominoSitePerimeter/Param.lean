/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Regular
public import SquareRootLimitPolyominoSitePerimeter.Trim

/-!
# Unit-speed traversal of the boundary

Each edge takes time equal to its maximum-norm length. Extend the
path constantly at the two ends to use the scale lemma on the real
line. The image up to the total length is exactly the boundary.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset Set
noncomputable section

/-- The time of a vertex on a polygonal path with the given vertices. -/
def time (v : ℕ → ℝ × ℝ) (i : ℕ) := ∑ j ∈ range i, dist (v j) (v (j+1))

theorem time_mono (v : ℕ → ℝ × ℝ) : Monotone (time v) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => dist_nonneg)

theorem time_succ (v : ℕ → ℝ × ℝ) (i : ℕ) :
    time v (i+1) = time v i + dist (v i) (v (i+1)) := sum_range_succ _ _

/-- Interpolation restricted to the segment between consecutive vertices. -/
def step (v : ℕ → ℝ × ℝ) (i : ℕ) (s : ℝ) : ℝ × ℝ :=
  AffineMap.lineMap (v i) (v (i+1)) ((min s (time v (i+1)) - time v i)/dist (v i) (v (i+1)))

theorem step_lip (v : ℕ → ℝ × ℝ) (i : ℕ) (hi : v i ≠ v (i+1)) (s t : ℝ) :
    dist (step v i s) (step v i t) ≤ |s-t| := by
  have hd := dist_pos.mpr hi
  rw [step,step,dist_lineMap_lineMap,Real.dist_eq,← sub_div,abs_div,abs_of_pos hd,
    div_mul_cancel₀ _ hd.ne']
  rw [abs_le]; constructor <;> cases le_total s (time v (i+1)) <;>
    cases le_total t (time v (i+1)) <;> simp only [min_def] <;> split_ifs <;>
    linarith [le_abs_self (s-t),neg_le_abs (s-t)]

theorem step_left (v : ℕ → ℝ × ℝ) (i : ℕ) : step v i (time v i) = v i := by
  simp [step,min_eq_left (time_mono v i.le_succ)]

theorem step_right (v : ℕ → ℝ × ℝ) (i : ℕ) (hi : v i ≠ v (i+1)) {s : ℝ}
    (hs : time v (i+1) ≤ s) : step v i s = v (i+1) := by
  rw [step,min_eq_right hs,time_succ,add_sub_cancel_left,div_self (dist_pos.mpr hi).ne']
  simp

theorem path_aux (v : ℕ → ℝ × ℝ) (N : ℕ) (hne : ∀ i < N, v i ≠ v (i+1)) :
    ∃ γ : ℝ → ℝ × ℝ, (∀ s t, dist (γ s) (γ t) ≤ |s-t|) ∧
      (∀ s ≤ 0, γ s = v 0) ∧ (∀ s ≥ time v N, γ s = v N) ∧
      ∀ i < N, ∀ s ∈ Set.Icc (time v i) (time v (i+1)), γ s = step v i s := by
  induction N with
  | zero => exact ⟨fun _ => v 0,by simp,by simp,by simp,by simp⟩
  | succ N ih =>
    obtain ⟨γ,hg,h0,hN,he⟩ := ih (fun i hi => hne i (by omega))
    have hn := hne N (by omega)
    let u := time v N
    let δ := fun s => if s ≤ u then γ s else step v N s
    have hleft (s) (hs : s ≤ u) : δ s = γ s := ite_eq_left hs
    have hright (s) (hs : u ≤ s) : δ s = step v N s := by
      rcases hs.eq_or_lt with rfl|hs
      · rw [hleft _ le_rfl,hN _ le_rfl,step_left]
      exact ite_eq_right hs.not_ge
    have hcross (s t) (hs : s ≤ u) (ht : u ≤ t) : dist (δ s) (δ t) ≤ |s-t| := by
      calc
        _ ≤ dist (δ s) (δ u) + dist (δ u) (δ t) := dist_triangle ..
        _ ≤ |s-u| + |u-t| := by
          apply add_le_add
          · rw [hleft s hs,hleft u le_rfl]; exact hg _ _
          · rw [hright u le_rfl,hright t ht];exact step_lip _ _ hn _ _
        _ = _ := by
          rw [abs_of_nonpos (sub_nonpos.mpr hs),abs_of_nonpos (sub_nonpos.mpr ht),
            abs_of_nonpos (sub_nonpos.mpr (hs.trans ht))]
          ring
    refine ⟨δ,?_,?_,?_,?_⟩
    · intro s t
      rcases le_total s u with hs|hs <;> rcases le_total t u with ht|ht
      · rw [hleft _ hs,hleft _ ht]; exact hg _ _
      · exact hcross s t hs ht
      · rw [dist_comm,abs_sub_comm]; exact hcross t s ht hs
      · rw [hright _ hs,hright _ ht]; exact step_lip _ _ hn _ _
    · intro s hs
      have huv : 0 ≤ u := by unfold u time; positivity
      rw [hleft _ (hs.trans huv),h0 _ hs]
    · intro s hs
      rw [hright _ ((time_mono v N.le_succ).trans hs),step_right _ _ hn hs]
    · intro i hi s hs
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
      · exact hright _ hs.1
      rw [hleft _ (hs.2.trans (time_mono v h)),he i h _ hs]

theorem image_step (v : ℕ → ℝ × ℝ) (i : ℕ) (hi : v i ≠ v (i+1)) :
    step v i '' Set.Icc (time v i) (time v (i+1)) = segment ℝ (v i) (v (i+1)) := by
  have hp := dist_pos.mpr hi
  ext z
  constructor
  · rintro ⟨s,⟨h1,h2⟩,rfl⟩
    rw [step,min_eq_left h2]
    rw [time_succ] at h2
    exact lineMap_mem_segment ℝ _ _ ⟨div_nonneg (sub_nonneg.mpr h1) hp.le,
      (div_le_one hp).mpr (by linarith)⟩
  · rw [segment_eq_image']
    rintro ⟨s,⟨h1,h2⟩,rfl⟩
    let t := time v i + s * dist (v i) (v (i+1))
    have ht : t ≤ time v (i+1) := by
      rw [time_succ];exact add_le_add le_rfl (mul_le_of_le_one_left hp.le h2)
    refine ⟨t,⟨le_add_of_nonneg_right (mul_nonneg h1 hp.le),ht⟩,?_⟩
    rw [step,min_eq_left ht,show t-time v i = s * dist (v i) (v (i+1)) by unfold t;ring,
      mul_div_cancel_right₀ _ hp.ne']
    simp [AffineMap.lineMap_apply_module',add_comm]

end
end SquareRootLimitPolyominoSitePerimeter.Regular
