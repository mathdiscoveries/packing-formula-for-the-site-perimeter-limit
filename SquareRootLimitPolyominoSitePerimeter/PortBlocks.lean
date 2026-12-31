/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Flat
public import SquareRootLimitPolyominoSitePerimeter.FlatCount

/-!
# Retaining the flat steps

Each block containing a horizontal crossing at an interior threshold
stays on the same line. The nonzero signed count therefore forces
a crossing by the endpoints of some block.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Round
open Num Set
variable {n m : ℕ} {K : Polygon (ℝ × ℝ) n} {v : ℕ → ℝ × ℝ} {κ σ : ℕ → ℕ}

theorem flat_block (hs : IsSimplePolygon K) (hf : Follows K v κ)
    (h : Groups v (κ n) σ m) {x y : ℝ}
    (hb : ∀ z : ℝ, |z-x| ≤ 2 → (z,y) ∈ K.boundary ℝ)
    {i : ℕ} (hi : i < m)
    (hM : ∑ j ∈ Finset.Ico (σ i) (σ (i+1)), mark x y (v j) (v (j+1)) ≠ 0) :
    (v (σ i)).2 = y ∧ (v (σ (i+1))).2 = y ∧
      ¬ (x < (v (σ i)).1 ↔ x < (v (σ (i+1))).1) := by
  obtain ⟨j,hj,hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hM
  obtain ⟨h1,h2,h3⟩ := of_mark hj'
  obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hj
  have hx (k) (hk : σ i ≤ k) (hk' : k ≤ σ (i+1)) : |(v k).1-x| < 2 := by
    have e := h.diam i hi k j hk hk' hl hr.le
    have e' := h.diam i hi k (j+1) hk hk' (by omega) hr
    rw [Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le] at e e'
    rw [abs_lt]; grind
  have hu : σ (i+1) ≤ κ n := h.last ▸ h.mono hi
  have he (k) (hk : σ i ≤ k) (hk' : k < σ (i+1)) : (v k).2 = y ↔ (v (k+1)).2 = y := by
    have hp := hf.onSide k (hk'.trans_le hu)
    exact ⟨fun e => flat_next hs hb (hx k hk hk'.le) e hp,
      fun e => flat_next hs hb (hx _ (by omega) hk') e (by rw [segment_symm]; exact hp)⟩
  have he' (a b) (ha : σ i ≤ a) (ha' : a ≤ b) (hb : b ≤ σ (i+1)) :
      (v a).2 = y ↔ (v b).2 = y := by
    induction b,ha' using Nat.le_induction with
    | base => rfl
    | succ b h ih => exact (ih (by omega)).trans (he b (by omega) hb)
  have hy (k) (hk : σ i ≤ k) (hk' : k ≤ σ (i+1)) : (v k).2 = y :=
    (he' _ _ le_rfl hk hk').mp ((he' _ _ le_rfl hl hr.le).mpr h1)
  refine ⟨hy _ le_rfl (h.mono i.le_succ),hy _ (h.mono i.le_succ) le_rfl,fun hne => hM ?_⟩
  calc
    _ = ∑ j ∈ Finset.Ico (σ i) (σ (i+1)), (east x (v (j+1)) - east x (v j)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨hk,hk'⟩ := Finset.mem_Ico.mp hk
      rw [mark,ite_eq_left ⟨hy k hk hk'.le,hy _ (by omega) hk'⟩]
    _ = 0 := by
      rw [Finset.sum_Ico_sub (fun j => east x (v j)) (h.mono i.le_succ)]
      simp only [east,hne,sub_self]

theorem coarse_port (hs : IsSimplePolygon K) (hf : Follows K v κ)
    (h : Groups v (κ n) σ m) {i : ℤ} {y : ℝ}
    (hb : ∀ z : ℝ, |z-i| ≤ 2 → (z,y) ∈ K.boundary ℝ) :
    ∃ j < m, snap (v (σ j)) + snap (v (σ (j+1))) = (2*i+1,2*⌈y⌉) := by
  have ht := mark_total hs hb
  rw [← hf.mark_sum,← h.zero,← h.last,split_sum h.mono] at ht
  obtain ⟨j,hj,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  have hj' := Finset.mem_range.mp hj
  obtain ⟨ha,hb,hc⟩ := flat_block hs hf h hb hj' he
  rw [← Int.lt_ceil,← Int.lt_ceil] at hc
  have h7 := (snap_short (h.short j hj')).1
  simp only [snap,abs_le] at h7
  refine ⟨j,hj',Prod.ext ?_ ?_⟩
  · simp only [Prod.fst_add,snap]; omega
  · simp only [Prod.snd_add,snap,ha,hb,two_mul]

end SquareRootLimitPolyominoSitePerimeter.Round
