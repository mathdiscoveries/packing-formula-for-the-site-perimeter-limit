/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Exhaustion

/-!
# Reducing the quantitative bound to lattice packings

A sum of areas can be compared with a single bounded supremum by
summing the individual estimates and using positivity of the costs.
The limit of the lattice estimates then controls all real packings.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter

/-- the pieces of a rounded packing compete with `S_m` together -/
theorem sum_area_le {J m : ℕ} {k : Fin J → ℕ} (R : ∀ j, LatPacking (k j))
    (h : ∀ j, 3 * (R j).R.card ≤ m ∧ k j ≤ m) (hm : 0 ≤ continuumPackingSupBounded m) :
    ∑ j, (R j).area ≤ continuumPackingSupBounded m * (∑ j, (R j).cost) ^ 2 := by
  have h1 : ∀ j, 0 ≤ (R j).cost ∧ (R j).area ≤ continuumPackingSupBounded m * (R j).cost ^ 2 := by
    intro j
    obtain ⟨n, Q', hn, ha, hc⟩ := (R j).exists_packing
    have := Q'.area_le_supBounded_mul_sq (hn.trans (h j).1) (h j).2
    rw [ha, hc] at this
    exact ⟨hc ▸ Q'.cost_pos.le, this⟩
  calc _ ≤ ∑ j, continuumPackingSupBounded m * (R j).cost ^ 2 := Finset.sum_le_sum fun j _ => (h1 j).2
    _ = continuumPackingSupBounded m * ∑ j, (R j).cost ^ 2 := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => (h1 j).1) hm

theorem error_of_lattice (n : ℕ) (hn : 1000 ≤ n)
    (hr : ∀ k₀ (Q : LatPacking k₀),
      ∃ (J : ℕ) (k : Fin J → ℕ) (R : ∀ j, LatPacking (k j)) (t : ℝ), 0 < t ∧
        ∑ j, (R j).cost ≤ t * (1 + 100 / n) ∧
        t ^ 2 * (Q.area / Q.cost ^ 2 - 500 / n) ≤ ∑ j, (R j).area ∧
        ∀ j, 3 * (R j).R.card ≤ complexity n ∧ k j ≤ complexity n) :
    continuumPackingSup - continuumPackingSupBounded (complexity n) ≤ 1000 / (n : ℝ) := by
  have hs0 := (bound_range (complexity_ge hn)).1.le
  have hs1 := supBounded_le_sup (complexity_ge hn)
  have hs2 := sup_le
  have hn0 : (0 : ℝ) < n := by positivity
  have hn1 : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  rw [sub_le_iff_le_add]
  refine sup_le_of_lattice (by positivity) ?_
  intro k₀ Q
  obtain ⟨J,k,R,lam,hlam,hc,ha,hb⟩ := hr k₀ Q
  have h1 := sum_area_le R hb hs0
  have hc0 : 0 ≤ ∑ j, (R j).cost := Finset.sum_nonneg fun j _ => (R j).cost_pos.le
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hc 2) hs0
  have h3 : lam ^ 2 * (Q.area / Q.cost ^ 2 - 500 / n) ≤
      lam ^ 2 * (continuumPackingSupBounded (complexity n) * (1 + 100 / n) ^ 2) := by
    calc _ ≤ _ := ha.trans (h1.trans h2)
      _ = _ := by ring
  have h4 := le_of_mul_le_mul_left h3 (by positivity)
  apply (div_le_iff₀ (sq_pos_of_pos Q.cost_pos)).mp
  set u : ℝ := 1 / n with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hn1
  have e1 : (500 : ℝ) / n = 500 * u := by rw [hu]; ring
  have e2 : (100 : ℝ) / n = 100 * u := by rw [hu]; ring
  have e3 : (1000 : ℝ) / n = 1000 * u := by rw [hu]; ring
  rw [e1, e2] at h4
  rw [e3]
  have h5 := mul_le_mul_of_nonneg_right hu1 (mul_nonneg hs0 hu0.le)
  have h6 := mul_le_mul_of_nonneg_right (hs1.trans hs2) hu0.le
  linarith

end SquareRootLimitPolyominoSitePerimeter
