/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Clearance

/-!
# Collecting equal patterns in a transverse interval

One mesh is shared by all groups in an interval. A common contraction
leaves a final gap for changing height. The weighted sums keep track
of area, paid width and the demand for flat segments on each arc.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset

theorem mass_group {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (p : ι → β) (w : ι → ℝ) (f : β → ℝ) :
    ∑ b, (∑ i, if p i = b then w i else 0) * f b = ∑ i, w i * f (p i) := by
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm];simp

/-- Coordinates of a common mesh and the pattern assigned to each interval.
The extra interval after all pattern intervals is a gap. -/
structure Layout {ι β : Type} [Fintype ι] (p : ι → β) (w : ι → ℝ)
    (a b c : ℝ) (n : ℕ) (x : ℕ → ℝ) (label : ℕ → β) : Prop where
  first : x 0 = a
  last : x (n+1) = b
  gap : x n < b
  ordered : ∀ i < n+1, x i ≤ x (i+1)
  unique : ∀ i < n, ∀ j < n, label i = label j → i = j
  member : ∀ i < n, x i < x (i+1) → ∃ j, p j = label i
  account : ∀ f : β → ℝ, ∑ i ∈ range n, (x (i+1) - x i) * f (label i) =
    c * ∑ j, w j * f (p j)

theorem layout {ι β : Type} [Fintype ι] [Fintype β] [Nonempty β]
    (p : ι → β) (w : ι → ℝ) {a b c : ℝ} (hab : a < b)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = b-a) (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ x label, Layout p w a b c (Fintype.card β) x label := by
  classical
  let n := Fintype.card β
  let e := (Fintype.equivFin β).symm
  let label := fun j => if h : j < n then e ⟨j,h⟩ else Classical.arbitrary β
  let mass := fun b => ∑ i, if p i = b then w i else 0
  have hm (b) : 0 ≤ mass b := sum_nonneg fun i _ => by split;exact hw i;exact le_rfl
  have total (f : β → ℝ) :
      ∑ i ∈ range n, mass (label i)*f (label i) = ∑ j, w j * f (p j) := by
    rw [← Fin.sum_univ_eq_sum_range,← mass_group p w f]
    apply Eq.trans _ (Equiv.sum_comp e (fun b => mass b * f b))
    exact sum_congr rfl fun i _ => by simp [label,i.isLt]
  let x := fun i => if i ≤ n then a + c * ∑ j ∈ range i, mass (label j) else b
  have diff (i) (hi : i < n) : x (i+1) - x i = c * mass (label i) := by
    simp only [x,hi.le,show i+1 ≤ n from hi,ite_true,sum_range_succ]; ring
  have hlast : x (n+1) = b := by simp [x]
  have hgap : x n < b := by
    have he := total fun _ => 1
    simp only [mul_one,hs] at he
    simp only [x,le_refl,ite_true,he]
    nlinarith
  refine ⟨x,label,by
    change Layout p w a b c n x label
    refine ⟨by simp [x],hlast,hgap,?_,?_,?_,?_⟩
    · intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
      · rw [h,hlast];exact hgap.le
      exact sub_nonneg.mp ((diff i h).symm ▸ mul_nonneg hc (hm _))
    · intro i hi j hj h
      simp [label,hi,hj] at h
      exact h
    · intro i hi h
      by_contra! hn
      have hz : mass (label i) = 0 := sum_eq_zero fun j _ => ite_eq_right (hn j)
      linarith [diff i hi,show c*mass (label i) = 0 by rw [hz,mul_zero]]
    · intro f
      rw [← total f,mul_sum]
      exact sum_congr rfl fun i hi => by rw [diff i (mem_range.mp hi),mul_assoc]⟩

theorem Layout.place {ι β : Type} [Fintype ι] {p : ι → β} {w : ι → ℝ} {a b c : ℝ}
    {n : ℕ} {x : ℕ → ℝ} {label : ℕ → β} (h : Layout p w a b c n x label)
    (f : β → Bool) (u v : ℝ) :
    ∃ z : ℕ → ℝ × ℝ, z 0 = (a,u) ∧ z (n+1) = (b,v) ∧
      (∀ i ≤ n+1, (z i).1 = x i ∧ (z i).2 ∈ Set.uIcc u v) ∧
      (∀ i < n, f (label i) = true → (z i).2 = (z (i+1)).2) ∧
      time z (n+1) = max (b-a) (c * (∑ j, if f (p j) then w j else 0) + |v-u|) := by
  let mark := fun i => decide (i < n) && f (label i)
  have he : reserved x mark (n+1) = c * ∑ j, if f (p j) then w j else 0 := by
    rw [reserved,sum_range_succ]
    simp only [mark,lt_self_iff_false,decide_false,Bool.false_and,Bool.false_eq_true,ite_false,add_zero]
    have e := h.account (fun y => if f y then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at e
    apply Eq.trans _ e
    refine sum_congr rfl fun i hi => ?_
    simp [mem_range.mp hi]
  have hg : reserved x mark (n+1) < x (n+1)-x 0 := by
    rw [reserved,sum_range_succ,h.last]
    have h1 : mark n = false := by simp [mark]
    rw [h1,ite_eq_right (by decide),add_zero]
    apply lt_of_le_of_lt _ (show x n - x 0 < b - x 0 by linarith [h.gap])
    rw [← sum_range_sub x n]
    refine sum_le_sum fun i hi => ?_
    split
    · exact le_rfl
    exact sub_nonneg.mpr (h.ordered i (by have := mem_range.mp hi;omega))
  obtain ⟨z,h1,h2,h3,h4,h5⟩ := replacement x mark h.ordered hg u v
  rw [h.first] at h1
  rw [h.last] at h2
  rw [h.first,h.last,he] at h5
  exact ⟨z,h1,h2,h3,fun i hi e => h4 _ (by omega) (by simp [mark,hi,e]),h5⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
