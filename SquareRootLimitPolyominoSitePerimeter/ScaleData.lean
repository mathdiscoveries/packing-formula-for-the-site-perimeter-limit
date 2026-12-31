/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.GroupEstimate

/-!
# Numerical allowances at the regular scale

Write h for the window duration and d for 1/n. Require a span
at least h*d and take the vertical shift to be 30*h*d².
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set
variable {n p g : ℕ}

noncomputable section

/-- Window parameters and the bounds used in selecting groups. -/
structure ScaleData (n p : ℕ) : Prop where
  large : 1000 ≤ n
  fine : n^10 ≤ p
  limit : p ≤ 2^(n^20)

/-- Duration of a window. -/
def duration (p : ℕ) : ℝ := 1/p

/-- Minimum span of a retained group. -/
def margin (n p : ℕ) : ℝ := duration p / n

/-- Error unit for the replacement graph. -/
def allowance (n p : ℕ) : ℝ := margin n p / n

namespace ScaleData
variable (h : ScaleData n p)
include h

theorem npos : 0 < n := by have := h.large;omega
theorem pbig : n^4 ≤ p := (Nat.pow_le_pow_right h.npos (by decide)).trans h.fine
theorem ppos : 0 < p := lt_of_lt_of_le (by have := h.npos;positivity) h.fine
theorem lower : (1000:ℝ) ≤ n := by exact_mod_cast h.large
theorem fine' : (n:ℝ)^4 ≤ p := by exact_mod_cast h.pbig
theorem pos : 0 < duration p := by have := h.ppos;unfold duration;positivity
theorem mpos : 0 < margin n p := div_pos h.pos (by have := h.npos;positivity)
theorem apos : 0 < allowance n p := div_pos h.mpos (by have := h.npos;positivity)
theorem pitch_pos : 0 < pitch p := by have := h.ppos;unfold pitch;positivity

theorem pitch_le : pitch p ≤ margin n p := by
  have h1 := h.npos
  have h2 := h.ppos
  have he : n ≤ p := (show n ≤ n^4 by simpa using Nat.pow_le_pow_right h1 (by decide : 1 ≤ 4)).trans h.pbig
  unfold pitch margin duration;push_cast;field_simp;exact_mod_cast he

theorem tiny : duration p ≤ (1/(n:ℝ))/1000 := by
  have h1 := h.npos
  have h2 := h.ppos
  unfold duration
  have ht : 1000*n ≤ p := calc
    _ ≤ n*n := Nat.mul_le_mul_right _ h.large
    _ ≤ p := (by rw [← sq]; exact (Nat.pow_le_pow_right h1 (by decide : 2 ≤ 4)).trans h.pbig)
  field_simp
  exact_mod_cast (show n*1000 ≤ p by rwa [mul_comm])

theorem small : 30 * allowance n p ≤ (1/(n:ℝ))/12 := by
  have h1 := h.lower
  have h2 := h.tiny
  unfold allowance margin
  have h3 : 0 < (n:ℝ) := by linarith
  have h4 : duration p / n ≤ duration p := div_le_self h.pos.le (by linarith)
  have h5 := div_le_self h.mpos.le (show (1:ℝ) ≤ n by linarith)
  unfold margin at h5;linarith [h.pos]

theorem budget (hg : g ≤ 2*p) : (2*(g:ℝ)+1)*(60*allowance n p) ≤ 5*(1/n) := by
  have h1 := h.npos
  have h2 := h.ppos
  have h3 : (g:ℝ) ≤ 2*p := by exact_mod_cast hg
  have h4 : (1:ℝ) ≤ p := by exact_mod_cast h2
  unfold allowance margin duration
  field_simp
  nlinarith [h.lower]

theorem slope {x y : ℝ} (hx : margin n p ≤ x) (hy : |y| ≤ duration p) :
    |y/x| ≤ n ∧ |y/x| * pitch p ≤ allowance n p := by
  have hn := h.npos
  have hp := h.ppos
  have hs : |y/x| ≤ n := by
    have he := h.mpos.trans_le hx
    rw [abs_div,abs_of_pos he,div_le_iff₀ he]
    exact hy.trans ((show duration p = (n:ℝ)*margin n p by unfold margin;field_simp).le.trans
      (mul_le_mul_of_nonneg_left hx (by positivity)))
  refine ⟨hs,(mul_le_mul_of_nonneg_right hs h.pitch_pos.le).trans ?_⟩
  unfold pitch allowance margin duration
  push_cast
  field_simp
  exact (pow_le_pow_right₀ (show (1:ℝ) ≤ n by exact_mod_cast hn) (by decide : 3 ≤ 4)).trans h.fine'

theorem error {x y f : ℝ} (hx : |(p:ℝ)*x| ≤ 2*(1/(n:ℝ)^4))
    (hy : |(p:ℝ)*y| ≤ 2*(1/(n:ℝ)^4)) (hf : |f| ≤ n) :
    |y-f*x| ≤ 3*allowance n p := by
  have hn := h.npos
  have hp := h.ppos
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < p)
  rw [← abs_of_pos (by positivity : (0:ℝ) < p),← abs_mul,abs_of_pos (by positivity : (0:ℝ) < p),
    mul_sub,mul_left_comm (p:ℝ) f x]
  refine (abs_sub ..).trans ?_
  rw [abs_mul f]
  refine (add_le_add hy (mul_le_mul hf hx (abs_nonneg _) (by positivity))).trans ?_
  unfold allowance margin duration
  field_simp
  nlinarith [h.lower]

end ScaleData
end
end SquareRootLimitPolyominoSitePerimeter.Regular
