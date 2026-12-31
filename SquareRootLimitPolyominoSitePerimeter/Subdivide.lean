/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RoundWalk
public import SquareRootLimitPolyominoSitePerimeter.NumEnds
public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Subdividing a polygon before rounding

Follow each edge in at most its maximum-norm length plus one steps of length
at most one. Retain the time interval of each original edge. Within each
interval the signed crossing contributions telescope.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Round
open Finset Num Set

theorem segment_y {a b z : ℝ × ℝ} (hz : z ∈ segment ℝ a b) :
    (a.2 ≤ z.2 ∧ z.2 ≤ b.2) ∨ (b.2 ≤ z.2 ∧ z.2 ≤ a.2) :=
  mem_uIcc.mp (segment_subset_uIcc _ _ ((Prod.segment_subset _ _ hz).2))

theorem segment_x {a b z : ℝ × ℝ} (hz : z ∈ segment ℝ a b) :
    (a.1 ≤ z.1 ∧ z.1 ≤ b.1) ∨ (b.1 ≤ z.1 ∧ z.1 ≤ a.1) :=
  mem_uIcc.mp (segment_subset_uIcc _ _ ((Prod.segment_subset _ _ hz).1))

theorem interval_wind {v : ℕ → ℝ × ℝ} {l r : ℕ} {a b : ℝ × ℝ} (hl : v l = a) (hr : v r = b)
    (h : l ≤ r) (hv : ∀ k, l ≤ k → k ≤ r → v k ∈ segment ℝ a b) (q : ℝ × ℝ) :
    chainWind v l r q = edgeWind a b q := by
  have sub : ∀ k, l ≤ k → k < r → segment ℝ (v k) (v (k+1)) ⊆ segment ℝ a b :=
    fun k hk hk' => (convex_segment _ _).segment_subset (hv k hk hk'.le) (hv _ (by omega) hk')
  by_cases he : a.2 = b.2
  · have h0 : ∀ x y : ℝ × ℝ, x.2 = y.2 → edgeWind x y q = 0 := by
      intro x y hxy
      unfold edgeWind
      split_ifs <;> first | rfl | grind
    rw [h0 a b he,chainWind]
    refine sum_eq_zero fun k hk => h0 _ _ ?_
    obtain ⟨hk,hk'⟩ := mem_Ico.mp hk
    have := segment_y (hv k hk hk'.le)
    have := segment_y (hv (k+1) (by omega) hk')
    grind
  by_cases hL : ∀ x, (x,q.2) ∈ segment ℝ a b → x ≤ q.1
  · rw [edgeWind_left hL]
    exact chainWind_left fun k h1 h2 x hx => hL x (sub k h1 h2 hx)
  push Not at hL
  obtain ⟨x,hx,ht⟩ := hL
  have hh : ∀ y, (y,q.2) ∈ segment ℝ a b → q.1 < y :=
    fun _ hy => (segment_height he hx hy) ▸ ht
  rw [edgeWind_right hh, chainWind_right h (fun k h1 h2 y hy => hh y (sub k h1 h2 hy)), hl,hr]

theorem steps (a b : ℝ × ℝ) :
    ∃ (m : ℕ) (v : ℕ → ℝ × ℝ), (m : ℝ) ≤ dist a b + 1 ∧ v 0 = a ∧ v m = b ∧
      (∀ i ≤ m, v i ∈ segment ℝ a b) ∧ ∀ i < m, dist (v i) (v (i+1)) ≤ 1 := by
  let m := ⌊dist a b⌋₊ + 1
  have hm : 0 < (m : ℝ) := by unfold m; positivity
  have h : dist a b ≤ (m : ℝ) := by
    unfold m; push_cast; exact (Nat.lt_floor_add_one _).le
  refine ⟨m,fun i => AffineMap.lineMap a b ((i : ℝ)/m),?_,by simp,by simp [hm.ne'],?_,?_⟩
  · unfold m; push_cast; exact add_le_add_left (Nat.floor_le dist_nonneg) _
  · intro i hi
    exact lineMap_mem_segment ℝ a b ⟨by positivity,(div_le_one hm).mpr (by exact_mod_cast hi)⟩
  · intro i _
    rw [dist_lineMap_lineMap,Real.dist_eq,← sub_div]
    push_cast
    rw [show (i:ℝ)-(i+1) = -1 by ring, abs_div,abs_neg,abs_one,abs_of_pos hm,one_div,
      inv_mul_le_iff₀ hm, mul_one]
    exact h

/-- Edge times and the sampled path, up to a given number of edges. -/
theorem sample_aux (a : ℕ → ℝ × ℝ) (n : ℕ) :
    ∃ (κ : ℕ → ℕ) (v : ℕ → ℝ × ℝ), Monotone κ ∧ κ 0 = 0 ∧
      (κ n : ℝ) ≤ ∑ i ∈ range n, (dist (a i) (a (i+1)) + 1) ∧
      (∀ i ≤ n, v (κ i) = a i) ∧
      (∀ i < n, ∀ j, κ i ≤ j → j ≤ κ (i+1) → v j ∈ segment ℝ (a i) (a (i+1))) ∧
      ∀ j < κ n, dist (v j) (v (j+1)) ≤ 1 := by
  induction n with
  | zero => exact ⟨fun _ => 0,fun _ => a 0,monotone_const,rfl,by simp,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨κ,v,hκ,h0,hl,hv,hs,hd⟩ := ih
    obtain ⟨m,u,hm,hu,hu',hs',hd'⟩ := steps (a n) (a (n+1))
    let k := fun i => if i ≤ n then κ i else κ n + m
    let w := fun j => if j ≤ κ n then v j else u (j - κ n)
    have hw : ∀ j, κ n ≤ j → w j = u (j - κ n) := by
      intro j hj
      rcases hj.eq_or_lt with rfl|hj
      · simp [w, hu,hv n le_rfl]
      · simp [w, hj.not_ge]
    have hn : k (n+1) = κ n + m := by simp [k]
    refine ⟨k,w,?_,by simp [k,h0],?_,?_,?_,?_⟩
    · intro i j hij; unfold k; split_ifs <;> first | exact hκ hij | exact (hκ (by assumption)).trans (Nat.le_add_right _ _) | omega
    · rw [hn,sum_range_succ,Nat.cast_add]
      exact add_le_add hl hm
    · intro i hi
      rcases hi.eq_or_lt with rfl|hi
      · rw [hn,hw _ (by omega),Nat.add_sub_cancel_left,hu']
      · simp [k,show i ≤ n by omega,w,hκ (show i ≤ n by omega),hv i (by omega)]
    · intro i hi j hj hj'
      by_cases e : i = n
      · subst i
        simp only [hn,k,le_refl,ite_true] at hj hj'
        rw [hw j hj]
        exact hs' _ (by omega)
      · simp only [k,show i ≤ n by omega,show i+1 ≤ n by omega,ite_true] at hj hj'
        rw [show w j = v j from ite_eq_left (hj'.trans (hκ (by omega)))]
        exact hs i (by omega) _ hj hj'
    · intro j hj
      rw [hn] at hj
      by_cases hj' : j < κ n
      · simpa only [w, hj'.le,show j+1 ≤ κ n from hj',ite_true] using hd j hj'
      · rw [hw j (by omega),hw _ (by omega),show j+1-κ n = j-κ n+1 by omega]
        exact hd' _ (by omega)

variable {n : ℕ} {K : Polygon (ℝ × ℝ) n}

/-- Retained edge intervals for the sampled loop. -/
structure Samples (K : Polygon (ℝ × ℝ) n) (v : ℕ → ℝ × ℝ) (m : ℕ) : Prop where
  loop : v m = v 0
  length : (m : ℝ) ≤ polygonLength K + n
  short : ∀ j < m, dist (v j) (v (j+1)) ≤ 1
  onSide : ∀ j < m, segment ℝ (v j) (v (j+1)) ⊆ K.boundary ℝ
  follows : ∀ i : Fin n, ∃ l r, l ≤ r ∧ r ≤ m ∧ v l = K i ∧ v r = K (finRotate n i) ∧
    ∀ j, l ≤ j → j ≤ r → v j ∈ K.edgeSet ℝ i
  wind : ∀ q, chainWind v 0 m q = winding K q

theorem sample (hK : IsSimplePolygon K) : ∃ v m, Samples K v m := by
  have hn : 0 < n := by have := hK.1; omega
  let a := fun i : ℕ => K ⟨i % n,Nat.mod_lt _ hn⟩
  have ha : a n = a 0 := by simp [a]
  have hi : ∀ i : Fin n, a i = K i := fun i => by simp [a,Nat.mod_eq_of_lt i.isLt]
  have hi' : ∀ i : Fin n, a (i.val+1) = K (finRotate n i) :=
    fun i => (chain_next ha i).symm.trans (hi _)
  obtain ⟨κ,v,hκ,h0,hl,hv,hs,hd⟩ := sample_aux a n
  have hm : ∀ i : Fin n, ∀ j, κ i ≤ j → j ≤ κ (i.val+1) → v j ∈ K.edgeSet ℝ i := by
    intro i j h1 h2
    rw [edgeSet_eq,← hi i,← hi' i]
    exact hs _ i.isLt j h1 h2
  refine ⟨v,κ n,⟨by rw [hv n le_rfl,ha,← hv 0 (by omega),h0],?_,hd,?_,?_,?_⟩⟩
  · rw [polygonLength_eq_sum_dist]
    rw [← Fin.sum_univ_eq_sum_range (fun i => dist (a i) (a (i+1)) + 1)] at hl
    simpa only [hi',hi,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using hl
  · intro j hj
    have he : ∃ i < n, κ i ≤ j ∧ j < κ (i+1) := by
      suffices ∀ N, j < κ N → ∃ i < N, κ i ≤ j ∧ j < κ (i+1) from this n hj
      intro N
      induction N with
      | zero => omega
      | succ t ih =>
        intro hj
        by_cases e : j < κ t
        · obtain ⟨i,hit,h⟩ := ih e
          exact ⟨i,by omega,h⟩
        · exact ⟨t,by omega,by omega,hj⟩
    obtain ⟨i,hit,h1,h2⟩ := he
    let z : Fin n := ⟨i,hit⟩
    have h3 := hm z j h1 h2.le
    have h4 := hm z (j+1) (Nat.le_succ_of_le h1) h2
    rw [edgeSet_eq] at h3 h4
    have hb : K.edgeSet ℝ z ⊆ K.boundary ℝ := Set.subset_iUnion _ z
    rw [edgeSet_eq] at hb
    exact ((convex_segment _ _).segment_subset h3 h4).trans hb
  · intro i
    exact ⟨_,_,hκ (Nat.le_succ i.val),hκ i.isLt,(hv _ i.isLt.le).trans (hi i),
      (hv _ i.isLt).trans (hi' i),hm i⟩
  · intro q
    rw [← h0,chainWind_split hκ,← Fin.sum_univ_eq_sum_range
      (fun i => chainWind v (κ i) (κ (i+1)) q)]
    refine sum_congr rfl fun i _ => interval_wind ((hv _ i.isLt.le).trans (hi i))
      ((hv _ i.isLt).trans (hi' i)) (hκ (Nat.le_succ i.val)) ?_ q
    rw [← edgeSet_eq]; exact hm i

end SquareRootLimitPolyominoSitePerimeter.Round
