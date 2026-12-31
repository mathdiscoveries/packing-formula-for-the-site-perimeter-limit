/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Totals

/-!
# Space for representatives

The scale allowance leaves room to refine the transverse mesh and
then enumerate every Boolean pattern of active groups in each strip.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {a k n g m : ℕ} {Q : Packing a k} {x : ℕ → ℝ}

theorem scale_room (hn : 1000 ≤ n) {p : ℕ} (hp : p ≤ 2^(n^20)) :
    p^4 ≤ 2^(n^24) := by
  refine (Nat.pow_le_pow_left hp 4).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left _ (by omega : 4 ≤ n)).trans
    ((pow_succ n 20).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))

theorem Survey.capacity (B : Survey Q n g m x) (hn : 1000 ≤ n)
    (hg : g ≤ 2^(n^24)) (hm : m ≤ 2^(n^24)) :
    2*(Fintype.card B.columns.ι*n) ≤ rectLimit n := by
  let H := 2^(n^24)
  have hp : 0 < n := by omega
  have hnH : n ≤ H := le_trans (by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 24))
    (Nat.lt_two_pow_self.le : n^24 ≤ H)
  have h1 : n^24+3 ≤ n^25 := by
    have h := Nat.pow_le_pow_right hp (by decide : 1 ≤ 24)
    rw [pow_one] at h
    rw [pow_succ];nlinarith
  have h2 : (2^H)^8 ≤ freeLimit n := by
    unfold H freeLimit
    rw [← pow_mul,show (8:ℕ) = 2^3 by rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h1)
  have he : H < 2^H := Nat.lt_two_pow_self
  have h3 : g ≤ H := hg
  have h4 : m ≤ H := hm
  have h5 : Fintype.card B.columns.ι ≤ 2^H*((2^H)*2^H) :=
    B.card.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by decide) h3)))
  calc
    _ ≤ 2^H*((2^H*((2^H)*2^H))*2^H) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul h5 (by omega))
    _ = (2^H)^5 := by ring
    _ ≤ (2^H)^8 := Nat.pow_le_pow_right (by positivity) (by decide)
    _ ≤ freeLimit n := h2
    _ ≤ _ := Nat.le_of_add_right_le (free_room hn le_rfl)

theorem survey (Q : Packing a k) (hn : 1000 ≤ n) (hQ : Q.cost ≤ 1)
    (hl : ∀ i, 10/(n:ℝ) ≤ (Q.rect i).long)
    (hi : ∀ i < m, x i < x (i+1))
    (good : Fin m → Bool) (mark : Fin m → Fin g → ℝ → Bool) :
    ∃ B : Survey Q n g m x, B.good = good ∧ B.mark = mark := by
  have h0 : (1:ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hc : 0 < 1-1/(n:ℝ) := sub_pos.mpr ((div_lt_one (by linarith)).mpr h0)
  have hc' : 1-1/(n:ℝ) < 1 := sub_lt_self _ (by positivity)
  exact ⟨⟨hi,good,mark,fun i => Classical.choice
    (batch Q (by omega) hQ hl (mark i) (hi _ i.isLt) hc hc')⟩,rfl,rfl⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
