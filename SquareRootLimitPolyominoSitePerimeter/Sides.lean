/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Simplify

/-!
# Quantitative side reduction

A cost-one budget and a bound on rectangle count suffice to compare
the area with a problem bounding both counts, uniformly in the number
of original polygon vertices.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter
open Finset

theorem Packing.area_le_size {a k m : ℕ} (Q : Packing a k) (hQ : Q.cost ≤ 1)
    {t : ℝ} (ht : 1 ≤ t) (hm : (t+4)^2 ≤ (m:ℝ)) :
    Q.area ≤ continuumPackingSupBounded m + (12*k+24)/t := by
  have hp : 0 < t := by linarith
  have hm4 : 4 ≤ m := by exact_mod_cast (show (4:ℝ) ≤ m by nlinarith)
  have hs := bound_range hm4
  obtain ⟨J,l,R,ha,hc⟩ := (Q.scale t hp).short_pieces
  rw [cost_scale] at hc
  rw [area_scale] at ha
  have ht' := mul_le_of_le_one_right hp.le hQ
  have hsum : ∑ i, ((Q.scale t hp).rect i).loss ≤ k * (12*t) := by
    calc
      _ ≤ ∑ _ : Fin k, 12*t := sum_le_sum fun i _ => ((Q.scale t hp).loss_le i).trans
        (by rw [cost_scale];linarith)
      _ = _ := by simp
  have hpos : 0 ≤ ∑ j, (R j).cost := sum_nonneg fun j _ => (R j).cost_pos.le
  have hc' : ∑ j, (R j).cost ≤ t+4 := by linarith
  have hx : ∀ j, (R j).area ≤ continuumPackingSupBounded m * (R j).cost^2 := by
    intro j
    obtain ⟨n,T,hn,hk,h1,h2⟩ := (R j).trace_size
    have hj := (single_le_sum (f := fun i => (R i).cost)
      (fun i _ => (R i).cost_pos.le) (mem_univ j)).trans hc'
    have hnm : n ≤ m := by exact_mod_cast (show (n:ℝ) ≤ m by nlinarith)
    have hkm : l j ≤ m := by
      exact_mod_cast hk.trans ((pow_le_pow_left₀ (R j).cost_pos.le hj 2).trans hm)
    rw [← h1,← h2]; exact T.area_le_supBounded_mul_sq hnm hkm
  have h : ∑ j, (R j).area ≤ continuumPackingSupBounded m * (t+4)^2 := by
    calc
      _ ≤ ∑ j, continuumPackingSupBounded m * (R j).cost^2 := sum_le_sum fun j _ => hx j
      _ = _ := mul_sum _ _ _ |>.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((sum_sq_le_sq_sum_of_nonneg fun j _ => (R j).cost_pos.le).trans
          (pow_le_pow_left₀ hpos hc' 2)) hs.1.le
  have hv : continuumPackingSupBounded m * (8*t+16) ≤ 24*t :=
    (mul_le_of_le_one_left (by positivity) hs.2).trans (by linarith)
  rw [← sub_le_iff_le_add',le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ hp
  linarith

/-- Intermediate bound on the number of rectangles. -/
def rectLimit (n : ℕ) : ℕ := 2 ^ (2 ^ (n ^ 30))

theorem room {n : ℕ} (hn : 1000 ≤ n) :
    ((n:ℝ) * rectLimit n + 4)^2 ≤ complexity n := by
  have hp : 0 < n := by omega
  have h : n ≤ n^30 := by simpa using Nat.pow_le_pow_right hp (show 1 ≤ 30 by decide)
  have h1 : n+4 ≤ rectLimit n := by
    have he : n + 4 ≤ n^2 := by nlinarith
    exact (he.trans (Nat.pow_le_pow_right hp (by decide : 2 ≤ 30))).trans
      (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
  have h2 : n^30 + 2 ≤ n^40 := by
    have ht : n^30*2 ≤ n^31 := by rw [pow_succ];exact Nat.mul_le_mul_left _ (by omega)
    have := Nat.pow_le_pow_right hp (by decide : 31 ≤ 40)
    omega
  have h3 : rectLimit n ^ 4 ≤ complexity n := by
    unfold rectLimit complexity
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [show (4:ℕ) = 2^2 by rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) h2
  have h4 : n * rectLimit n + 4 ≤ rectLimit n ^ 2 := by nlinarith
  have hh := (Nat.pow_le_pow_left h4 2).trans (show (rectLimit n ^ 2)^2 ≤ complexity n by
    rw [← pow_mul]; exact h3)
  exact_mod_cast hh

theorem Packing.few_rectangles {a k n : ℕ} (Q : Packing a k) (hQ : Q.cost ≤ 1)
    (hn : 1000 ≤ n) (hk : k ≤ rectLimit n) :
    Q.area ≤ continuumPackingSupBounded (complexity n) + 36 / (n : ℝ) := by
  have hp : (0:ℝ) < n := by positivity
  have h1 : (1:ℝ) ≤ rectLimit n := by
    exact_mod_cast (show 1 ≤ rectLimit n by unfold rectLimit; exact Nat.one_le_pow _ _ (by decide))
  have h2 : 1 ≤ (n:ℝ)*rectLimit n :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast (by omega : 1 ≤ n)) h1
  apply (Q.area_le_size hQ h2 (room hn)).trans
  apply add_le_add_right
  rw [div_le_div_iff₀ (by linarith) hp]
  have hk' : (k:ℝ) ≤ rectLimit n := by exact_mod_cast hk
  nlinarith

theorem error_of_few_rectangles {n : ℕ} (hn : 1000 ≤ n)
    (hr : ∀ (a k : ℕ) (Q : Packing a k), Q.cost ≤ 1 →
      ∃ (b l : ℕ) (R : Packing b l), R.cost ≤ 1 ∧ l ≤ rectLimit n ∧
        Q.area ≤ R.area + 964 / (n:ℝ)) :
    continuumPackingSup - continuumPackingSupBounded (complexity n) ≤ 1000 / (n:ℝ) := by
  rw [sub_le_iff_le_add]
  refine csSup_le suprema_well_defined.1.1 ?_
  rintro _ ⟨a,k,Q,hQ,rfl⟩
  obtain ⟨_,_,R,hR,hk,h⟩ := hr a k Q hQ
  calc
    _ ≤ _ := h.trans (add_le_add_left (R.few_rectangles hR hn hk) _)
    _ = _ := by ring

end SquareRootLimitPolyominoSitePerimeter
