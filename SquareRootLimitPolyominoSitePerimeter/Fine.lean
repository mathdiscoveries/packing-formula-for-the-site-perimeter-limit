/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.SnapPack

/-!
# Sampling by length

Subdivide each edge finely, then group the resulting steps in blocks
of at most n, where n is the number of sides. A block has diameter
at most one. The number of blocks exceeds the length by at most two.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Round
open Finset Num Set

theorem fine_steps {D : ℕ} (hD : 0 < D) (a b : ℝ × ℝ) :
    ∃ (m : ℕ) (v : ℕ → ℝ × ℝ), (m : ℝ) ≤ D * dist a b + 1 ∧ v 0 = a ∧ v m = b ∧
      (∀ i ≤ m, v i ∈ segment ℝ a b) ∧ ∀ i < m, dist (v i) (v (i+1)) ≤ 1 / D := by
  let m := ⌊D * dist a b⌋₊ + 1
  have hm : 0 < (m : ℝ) := by unfold m; positivity
  have h : D * dist a b ≤ (m : ℝ) := by
    unfold m; push_cast; exact (Nat.lt_floor_add_one _).le
  refine ⟨m,fun i => AffineMap.lineMap a b ((i : ℝ)/m),?_,by simp,by simp [hm.ne'],?_,?_⟩
  · unfold m; push_cast; exact add_le_add_left (Nat.floor_le (by positivity)) _
  · intro i hi
    exact lineMap_mem_segment ℝ a b ⟨by positivity,(div_le_one hm).mpr (by exact_mod_cast hi)⟩
  · intro i _
    rw [dist_lineMap_lineMap,Real.dist_eq,← sub_div]
    push_cast
    rw [show (i:ℝ)-(i+1) = -1 by ring, abs_div,abs_neg,abs_one,abs_of_pos hm,one_div,
      inv_mul_le_iff₀ hm, ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
    exact h

/-- Edge times and the sampled path, up to a given number of edges. -/
theorem fine_aux {D : ℕ} (hD : 0 < D) (a : ℕ → ℝ × ℝ) (n : ℕ) :
    ∃ (κ : ℕ → ℕ) (v : ℕ → ℝ × ℝ), Monotone κ ∧ κ 0 = 0 ∧
      (κ n : ℝ) ≤ ∑ i ∈ range n, (D * dist (a i) (a (i+1)) + 1) ∧
      (∀ i ≤ n, v (κ i) = a i) ∧
      (∀ i < n, ∀ j, κ i ≤ j → j ≤ κ (i+1) → v j ∈ segment ℝ (a i) (a (i+1))) ∧
      ∀ j < κ n, dist (v j) (v (j+1)) ≤ 1 / D := by
  induction n with
  | zero => exact ⟨fun _ => 0,fun _ => a 0,monotone_const,rfl,by simp,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨κ,v,hκ,h0,hl,hv,hs,hd⟩ := ih
    obtain ⟨m,u,hm,hu,hu',hs',hd'⟩ := fine_steps hD (a n) (a (n+1))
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

/-- Locations of the old vertices on the fine path. -/
structure Follows {n : ℕ} (K : Polygon (ℝ × ℝ) n) (v : ℕ → ℝ × ℝ) (κ : ℕ → ℕ) : Prop where
  mono : Monotone κ
  zero : κ 0 = 0
  left : ∀ i : Fin n, v (κ i) = K i
  right : ∀ i : Fin n, v (κ (i.val+1)) = K (finRotate n i)
  points : ∀ i : Fin n, ∀ j, κ i ≤ j → j ≤ κ (i.val+1) → v j ∈ K.edgeSet ℝ i

/-- One short arc for each coarse step. -/
structure Groups (v : ℕ → ℝ × ℝ) (l : ℕ) (σ : ℕ → ℕ) (m : ℕ) : Prop where
  mono : Monotone σ
  zero : σ 0 = 0
  last : σ m = l
  diam : ∀ i < m, ∀ j k, σ i ≤ j → j ≤ σ (i+1) → σ i ≤ k → k ≤ σ (i+1) →
    dist (v j) (v k) ≤ 1

variable {n : ℕ} {K : Polygon (ℝ × ℝ) n} {v : ℕ → ℝ × ℝ} {κ σ : ℕ → ℕ} {l m : ℕ}

theorem Groups.short (h : Groups v l σ m) (i : ℕ) (hi : i < m) :
    dist (v (σ i)) (v (σ (i+1))) ≤ 1 :=
  h.diam i hi _ _ le_rfl (h.mono i.le_succ) (h.mono i.le_succ) le_rfl

theorem Follows.swap (h : Follows K v κ) :
    Follows (flipPolygon K) (fun i => (v i).swap) κ :=
  ⟨h.mono,h.zero,fun i => congrArg Prod.swap (h.left i),
    fun i => congrArg Prod.swap (h.right i),fun i j hj hj' =>
      (mem_flip_edgeSet _ _ _).mpr (by rw [Prod.swap_swap]; exact h.points i j hj hj')⟩

theorem Groups.swap (h : Groups v l σ m) : Groups (fun i => (v i).swap) l σ m :=
  ⟨h.mono,h.zero,h.last,by
    intro i hi j k h1 h2 h3 h4
    simpa [Prod.dist_eq,max_comm] using h.diam i hi j k h1 h2 h3 h4⟩

theorem fine (hK : IsSimplePolygon K) :
    ∃ v κ σ m, Follows K v κ ∧ Groups v (κ n) σ m ∧
      v (κ n) = v 0 ∧ (m:ℝ) ≤ polygonLength K + 2 := by
  have hn : 0 < n := by have := hK.1; omega
  let a := fun i : ℕ => K ⟨i % n,Nat.mod_lt _ hn⟩
  have ha : a n = a 0 := by simp [a]
  have hi : ∀ i : Fin n, a i = K i := fun i => by simp [a,Nat.mod_eq_of_lt i.isLt]
  have hi' : ∀ i : Fin n, a (i.val+1) = K (finRotate n i) :=
    fun i => (chain_next ha i).symm.trans (hi _)
  obtain ⟨κ,v,hκ,h0,hl,hv,hs,hd⟩ := fine_aux hn a n
  let σ := fun i => min (i*n) (κ n)
  let m := κ n / n + 1
  have hm : κ n < m*n := by
    unfold m; rw [Nat.succ_mul]; exact Nat.lt_div_mul_add hn
  refine ⟨v,κ,σ,m,⟨hκ,h0,fun i => (hv _ i.isLt.le).trans (hi i),
    fun i => (hv _ i.isLt).trans (hi' i),?_⟩,
    ⟨fun i j h => min_le_min (Nat.mul_le_mul_right _ h) le_rfl,by simp [σ],
      min_eq_right hm.le,?_⟩,by rw [hv n le_rfl,ha,← hv 0 (by omega),h0],?_⟩
  · intro i j h1 h2
    rw [edgeSet_eq,← hi i,← hi' i]
    exact hs _ i.isLt j h1 h2
  · have hdist : ∀ j k, j ≤ k → k ≤ κ n → dist (v j) (v k) ≤ ((k:ℝ)-j) / n := by
      intro j k hjk
      induction k,hjk using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        intro h
        apply (dist_triangle _ (v k) _).trans
        apply (add_le_add (ih (by omega)) (hd k h)).trans
        push_cast
        rw [← add_div]
        exact le_of_eq (by ring)
    intro i _ j k hj hj' hk hk'
    simp only [σ,Nat.succ_mul] at hj hj' hk hk'
    have hb (a b : ℕ) (h : a ≤ b) (h1 : b ≤ κ n) (h2 : b ≤ a+n) : dist (v a) (v b) ≤ 1 := by
      apply (hdist a b h h1).trans
      rw [div_le_one (by positivity),sub_le_iff_le_add,add_comm]
      exact_mod_cast h2
    rcases le_total j k with h|h
    · exact hb j k h (by omega) (by omega)
    · rw [dist_comm]; exact hb k j h (by omega) (by omega)
  · rw [polygonLength_eq_sum_dist]
    rw [← Fin.sum_univ_eq_sum_range (fun i => (n:ℝ)*dist (a i) (a (i+1)) + 1)] at hl
    simp only [hi',hi,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at hl
    have h1 : (κ n / n : ℕ) * (n:ℝ) ≤ κ n := by exact_mod_cast Nat.div_mul_le_self (κ n) n
    unfold m
    push_cast
    apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) by positivity)
    linarith

end SquareRootLimitPolyominoSitePerimeter.Round
