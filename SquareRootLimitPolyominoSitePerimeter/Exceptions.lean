/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Distinct

/-!
# The exceptional intervals

Use one point at each window start, one interval per bad window,
one neighborhood per controlling cut and two margins for each
window and orientation. The enlarged widths include the cost of
discarding whole mesh strips meeting these intervals.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular.WindowData
open Set Finset
variable {a k n p : ℕ} {Q : Packing a k} {γ : ℝ → ℝ × ℝ}
    (W : WindowData Q γ n p)

noncomputable section

/-- Indices for the four families of exceptions. -/
abbrev Index := Fin p ⊕ ↥W.bad ⊕ ↥W.cuts ⊕ (Label p × Bool)

/-- Center of the exceptional interval. -/
def center : W.Index → ℝ
  | .inl j => (γ (start j)).1
  | .inr (.inl j) => (γ ((j.val:ℝ)/p)).1
  | .inr (.inr (.inl c)) => c.val
  | .inr (.inr (.inr (j,b))) => if b then sSup (W.pool j) else sInf (W.pool j)

/-- Radius before enlargement by the transverse step. -/
def radius : W.Index → ℝ
  | .inl _ => 0
  | .inr (.inl _) => duration p
  | .inr (.inr (.inl _)) => 2*duration p
  | .inr (.inr (.inr _)) => 3*margin n p

theorem nonneg (i : W.Index) : 0 ≤ W.radius i := by
  have := W.sc.pos
  have := W.sc.mpos
  rcases i with i|i|i|⟨i,b⟩ <;> simp only [radius] <;> positivity

theorem enlarged :
    (∑ i : W.Index, (W.center i+W.radius i-(W.center i-W.radius i)+2*pitch p)) ≤ 387/(n:ℝ) := by
  have hm := W.sc.pitch_le
  have h0 := W.sc.npos
  have h1 := W.sc.ppos
  have hh := W.sc.pos
  have hu : margin n p ≤ duration p :=
    div_le_self hh.le (by exact_mod_cast h0 : (1:ℝ) ≤ n)
  have h2 : ((W.bad.card:ℝ)*duration p) ≤ 1/n := by
    unfold duration
    field_simp
    exact_mod_cast W.few
  have h3 : ((W.cuts.card:ℝ)*duration p) ≤ 2/n := by
    have he : W.cuts.card*n ≤ 2*p := by
      calc
        _ ≤ (2*n)*n := Nat.mul_le_mul_right _ W.count
        _ = 2*n^2 := by ring
        _ ≤ 2*p := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right h0 (by decide : 2 ≤ 4)).trans W.sc.pbig)
    unfold duration
    field_simp
    exact_mod_cast (show W.cuts.card*n ≤ p*2 by rwa [mul_comm p])
  have h4 : (p:ℝ)*margin n p = 1/n := by unfold margin duration;field_simp
  have eq (i) : W.center i+W.radius i-(W.center i-W.radius i)+2*pitch p =
      2*W.radius i+2*pitch p := by ring
  simp_rw [eq]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [radius,sum_const,card_univ,Fintype.card_fin,Fintype.card_coe,nsmul_eq_mul,
    Label,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  have h5 := mul_le_mul_of_nonneg_left hm (show (0:ℝ) ≤ p by positivity)
  have h6 := mul_le_mul_of_nonneg_left (hm.trans hu) (show (0:ℝ) ≤ W.bad.card by positivity)
  have h7 := mul_le_mul_of_nonneg_left (hm.trans hu) (show (0:ℝ) ≤ W.cuts.card by positivity)
  linarith [show (387:ℝ)/n = 387*(1/n) by ring,show (2:ℝ)/n = 2*(1/n) by ring,
    show (0:ℝ) < 1/n by positivity]

/-- Surviving transverse lines. -/
def outside (z : ℝ) : Prop := ∀ i : W.Index, W.radius i < |z-W.center i|

theorem far {z} (hz : W.outside z) (j : Label p) : away (margin n p) (W.pool j) z :=
  ⟨hz (.inr (.inr (.inr (j,false)))),hz (.inr (.inr (.inr (j,true))))⟩

end
end SquareRootLimitPolyominoSitePerimeter.Regular.WindowData
