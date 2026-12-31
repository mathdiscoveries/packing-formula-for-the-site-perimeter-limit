/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.SurveyGrid

/-!
# Cutting a simple polygon at prescribed times

A traversal that is injective up to the final identification and
affine between vertex times permits arbitrary additional cuts.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num
variable {a k : ℕ} {K : Polygon (ℝ × ℝ) a}

/-- Traversal with injectivity and a finite set of breakpoints. -/
structure Timed (K : Polygon (ℝ × ℝ) a) (γ : ℝ → ℝ × ℝ) : Prop extends Traverses K γ where
  unique : ∀ s t, 0 ≤ s → s < t → t ≤ polygonLength K → γ s = γ t →
    s = 0 ∧ t = polygonLength K
  straight : ∃ D : Finset ℝ, ∀ s t, 0 ≤ s → s < t → t ≤ polygonLength K → Clear D s t →
    γ '' Icc s t = segment ℝ (γ s) (γ t)

theorem on_step (v : ℕ → ℝ × ℝ) (i : ℕ) (hne : v i ≠ v (i+1))
    {s t : ℝ} (hs : s ∈ Icc (time v i) (time v (i+1)))
    (ht : t ∈ Icc (time v i) (time v (i+1))) :
    dist (step v i s) (step v i t) = |s-t| := by
  have hd := dist_pos.mpr hne
  rw [step,step,min_eq_left hs.2,min_eq_left ht.2,dist_lineMap_lineMap,Real.dist_eq,
    ← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hd,div_mul_cancel₀ _ hd.ne']

theorem step_piece (v : ℕ → ℝ × ℝ) (i : ℕ) {s t : ℝ}
    (hst : s < t) (ht : t ≤ time v (i+1)) :
    step v i '' Icc s t = segment ℝ (step v i s) (step v i t) := by
  let f : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap
    ((0-time v i)/dist (v i) (v (i+1))) ((1-time v i)/dist (v i) (v (i+1)))
  let g := (AffineMap.lineMap (k := ℝ) (v i) (v (i+1))).comp f
  have e (u : ℝ) (hu : u ≤ t) : step v i u = g u := by
    rw [step,min_eq_left (hu.trans ht)]
    change _ = AffineMap.lineMap (v i) (v (i+1)) (f u)
    congr 1
    simp only [f,AffineMap.lineMap_apply_module,smul_eq_mul]
    ring
  rw [EqOn.image_eq (show EqOn (step v i) g (Icc s t) from fun _ h => e _ h.2),
    e _ hst.le,e _ le_rfl,← segment_eq_Icc hst.le,image_segment]

theorem locate (v : ℕ → ℝ × ℝ) {s : ℝ} (hs : 0 ≤ s) (ht : s < time v a) :
    ∃ i : Fin a, s ∈ Ico (time v i) (time v (i.val+1)) := by
  induction a with
  | zero => simp [time] at ht;linarith
  | succ a ih =>
    rcases lt_or_ge s (time v a) with h|h
    · obtain ⟨i,hi⟩ := ih h
      exact ⟨i.castSucc,hi⟩
    exact ⟨⟨a,by omega⟩,h,ht⟩

theorem timed {n : ℕ} {K : Polygon (ℝ × ℝ) n} (hs : IsSimplePolygon K) :
    ∃ γ, Timed K γ := by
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
  have loop : γ (time v n) = γ 0 := by rw [h0 _ le_rfl,hN _ le_rfl,hv]
  have len := (polygonLength_pos hs).trans_eq e.symm
  have edge (i : Fin n) (t : ℝ) (ht : t ∈ Ico (time v i) (time v (i.val+1))) :
      γ t ∈ K.edgeSet ℝ i ∧ γ t ≠ K (finRotate n i) := by
    have ht' := Ico_subset_Icc_self ht
    refine ⟨by rw [← hseg];exact ⟨_,ht',rfl⟩,?_⟩
    rw [hγ _ i.isLt _ ht',← hr i]
    have hd := on_step v _ (ne _ i.isLt) ht'
      (right_mem_Icc.mpr (time_mono v i.val.le_succ))
    rw [step_right _ _ (ne _ i.isLt) le_rfl] at hd
    exact dist_ne_zero.mp (hd.trans_ne (abs_ne_zero.mpr (sub_ne_zero.mpr ht.2.ne)))
  have inj : InjOn γ (Ico 0 (time v n)) := by
    intro s hs' t ht he
    obtain ⟨i,hi⟩ := locate v hs'.1 hs'.2
    obtain ⟨j,hj⟩ := locate v ht.1 ht.2
    have hij : j = i := by
      by_contra h
      obtain ⟨hi₁,hi₂⟩ := edge i s hi
      obtain ⟨hj₁,hj₂⟩ := edge j t hj
      rw [← he] at hj₁ hj₂
      rcases edge_unique hs hi₁ hj₁ h with ⟨_,e'⟩|⟨e',e''⟩
      · exact hi₂ e'
      exact hj₂ (e''.trans (congrArg K e'))
    subst j
    have h1 := Ico_subset_Icc_self hi
    have h2 := Ico_subset_Icc_self hj
    have hd := on_step v _ (ne _ i.isLt) h1 h2
    rw [← hγ _ i.isLt _ h1,← hγ _ i.isLt _ h2,he,dist_self] at hd
    exact sub_eq_zero.mp (abs_eq_zero.mp hd.symm)
  have inside (s) (hs' : s ∈ Ico 0 (time v n)) : γ s ∈ K.boundary ℝ := by
    obtain ⟨i,hi⟩ := locate v hs'.1 hs'.2
    exact mem_iUnion.mpr ⟨i,(edge _ _ hi).1⟩
  have stays (s) : γ s ∈ K.boundary ℝ := by
    have hstart := inside 0 ⟨le_rfl,len⟩
    rcases le_total s 0 with h|h
    · rw [h0 _ h,← h0 _ le_rfl];exact hstart
    rcases lt_or_ge s (time v n) with h'|h'
    · exact inside _ ⟨h,h'⟩
    rw [hN _ h',← hN _ le_rfl,loop];exact hstart
  refine ⟨γ,⟨hg,by rwa [← e],?_,stays⟩,?_,?_⟩
  · refine Subset.antisymm (image_subset_iff.mpr fun s _ => stays s) ?_
    rw [Polygon.boundary,← e]
    refine iUnion_subset fun i => ?_
    rw [← hseg]
    exact image_mono (Icc_subset_Icc (by unfold time;positivity) (time_mono v i.isLt))
  · rw [← e]
    intro s t h1 h2 h3 he
    rcases h3.eq_or_lt with rfl|h
    · exact ⟨inj ⟨h1,h2⟩ ⟨le_rfl,len⟩ (he.trans loop),rfl⟩
    exact False.elim (h2.ne (inj ⟨h1,h2.trans h⟩ ⟨h1.trans h2.le,h⟩ he))
  refine ⟨(Finset.range (n+1)).image (time v),?_⟩
  rw [← e]
  intro s t h1 h2 h3 hc
  obtain ⟨i,hi⟩ := locate v h1 (h2.trans_le h3)
  have ht : t ≤ time v (i.val+1) := le_of_not_gt fun h =>
    hc _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_lt_succ i.isLt))) ⟨hi.2,h⟩
  have eq : EqOn γ (step v i) (Icc s t) :=
    fun u hu => hγ _ i.isLt _ (Icc_subset_Icc hi.1 ht hu)
  rw [eq.image_eq,eq (left_mem_Icc.mpr h2.le),eq (right_mem_Icc.mpr h2.le),step_piece v _ h2 ht]

end SquareRootLimitPolyominoSitePerimeter.Regular
