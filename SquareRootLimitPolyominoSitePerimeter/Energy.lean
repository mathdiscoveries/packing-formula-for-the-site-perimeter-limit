/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Square
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A quantitative scale for polygonal interpolation

For a coordinate with speed at most one, refinement increases the mean
square of the secant speeds by their mean squared deviation from the old
speeds. The same deviation controls the error at every subdivision point.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
noncomputable section

/-- The secant speed on one of m equal intervals. -/
def vel (f : ℝ → ℝ) (m i : ℕ) : ℝ :=
  m * (f ((i+1 : ℝ)/m) - f (i/m))

/-- Mean square speed on the subdivision. -/
def energy (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ range m, vel f m i ^ 2) / m

/-- Mean squared change of speed in one coarse interval. -/
def gap (f : ℝ → ℝ) (m r i : ℕ) : ℝ :=
  (∑ j ∈ range r, (vel f (m*r) (i*r+j) - vel f m i)^2) / r

theorem gap_nonneg (f : ℝ → ℝ) (m r i : ℕ) : 0 ≤ gap f m r i := by
  unfold gap; positivity

theorem energy_nonneg (f : ℝ → ℝ) (m : ℕ) : 0 ≤ energy f m := by
  unfold energy; positivity

variable {f : ℝ → ℝ} {m r : ℕ}

theorem vel_le (hf : ∀ x y, |f x - f y| ≤ |x-y|) (hm : 0 < m) (i : ℕ) :
    |vel f m i| ≤ 1 := by
  have h : (0:ℝ) < m := by positivity
  rw [vel, abs_mul, Nat.abs_cast]
  calc
    _ ≤ m * |((i:ℝ)+1)/m - i/m| := mul_le_mul_of_nonneg_left (hf _ _) h.le
    _ = 1 := by rw [← sub_div,add_sub_cancel_left,abs_of_pos (by positivity)]; field_simp

theorem energy_le (hf : ∀ x y, |f x - f y| ≤ |x-y|) (hm : 0 < m) :
    energy f m ≤ 1 := by
  rw [energy,div_le_iff₀ (by positivity),one_mul]
  calc
    _ ≤ ∑ _ ∈ range m, (1:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      simpa using pow_le_pow_left₀ (abs_nonneg _) (vel_le hf hm i) 2
    _ = _ := by simp

theorem regroup (a : ℕ → ℝ) (m r : ℕ) :
    ∑ i ∈ range (m*r), a i = ∑ i ∈ range m, ∑ j ∈ range r, a (i*r+j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih]

theorem prefix_sum (f : ℝ → ℝ) (hm : 0 < m) (hr : 0 < r) (i l : ℕ) :
    ∑ j ∈ range l, vel f (m*r) (i*r+j) =
      (m:ℝ)*r*(f (((i:ℝ)+l/r)/m) - f (i/m)) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [sum_range_succ,ih,vel]
    push_cast
    rw [show ((i:ℝ)*r+l+1)/(m*r) = (i+(l+1)/r)/m by field_simp;ring,
        show ((i:ℝ)*r+l)/(m*r) = (i+l/r)/m by field_simp]
    ring

theorem variance (f : ℝ → ℝ) (hm : 0 < m) (hr : 0 < r) (i : ℕ) :
    (r:ℝ)*gap f m r i =
    (∑ j ∈ range r, vel f (m*r) (i*r+j)^2) - r * vel f m i ^ 2 := by
  have e : ∑ j ∈ range r, vel f (m*r) (i*r+j) = r * vel f m i := by
    rw [prefix_sum f hm hr,div_self (by positivity),vel]; ring
  rw [gap,mul_div_cancel₀ _ (by positivity)]
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,e,
    sum_const,card_range,nsmul_eq_mul]
  ring

theorem energy_add (f : ℝ → ℝ) (hm : 0 < m) (hr : 0 < r) :
    (m:ℝ) * (energy f (m*r) - energy f m) = ∑ i ∈ range m, gap f m r i := by
  apply mul_left_cancel₀ (show (r:ℝ) ≠ 0 by positivity)
  rw [mul_sum (range m) (gap f m r)]
  simp_rw [variance f hm hr]
  rw [sum_sub_distrib,← mul_sum,energy,energy,regroup (fun i => vel f (m*r) i^2) m r]
  push_cast
  field_simp

theorem prefix_error (f : ℝ → ℝ) (hm : 0 < m) (hr : 0 < r) (i l : ℕ) (hl : l ≤ r) :
    ((m:ℝ)*(f (((i:ℝ)+l/r)/m) - f (i/m)) - (l:ℝ)/r * vel f m i)^2 ≤ gap f m r i := by
  let a := fun j => vel f (m*r) (i*r+j) - vel f m i
  have h : (∑ j ∈ range l, a j)^2 ≤ (r:ℝ) * ∑ j ∈ range r, (a j)^2 := by
    have hh := sum_mul_sq_le_sq_mul_sq (range l) (fun _ => (1:ℝ)) a
    simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at hh
    exact hh.trans (mul_le_mul (by exact_mod_cast hl)
      (sum_le_sum_of_subset_of_nonneg (range_mono hl) (fun _ _ _ => sq_nonneg _))
      (by positivity) (by positivity))
  have he : ∑ j ∈ range l, a j = (r:ℝ) *
      ((m:ℝ)*(f (((i:ℝ)+l/r)/m) - f (i/m)) - (l:ℝ)/r * vel f m i) := by
    unfold a
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,prefix_sum f hm hr]
    field_simp
  rw [he,mul_pow,sq (r:ℝ),mul_assoc] at h
  have h' := le_of_mul_le_mul_left h (show (0:ℝ) < r by positivity)
  rw [gap,le_div_iff₀ (by positivity),mul_comm]
  exact h'

end
end SquareRootLimitPolyominoSitePerimeter.Regular
