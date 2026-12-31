/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ColumnBound

/-!
# Accounting for exceptional abscissas

A strip containing even one exceptional abscissa can be left
empty. Enlarge each exceptional interval by the strip mesh on
both sides and bound the total width discarded by addition.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {m : ℕ} {D : Finset ℝ} {l r δ : ℝ} {x : ℕ → ℝ}

theorem Mesh.skip {ι : Type} [Fintype ι] (h : Mesh D l r m x) (hm : ∀ i < m, x (i+1)-x i ≤ δ)
    (hd : 0 < δ) (u v : ι → ℝ) (hu : ∀ j, u j ≤ v j)
    (good : Fin m → Bool)
    (hbad : ∀ i : Fin m, good i = false →
      ∃ j, x i < v j ∧ u j < x (i.val+1)) :
    (∑ i : Fin m, if good i then 0 else x (i.val+1)-x i) ≤
      ∑ j, (v j-u j+2*δ) := by
  let p := fun i : Fin m => fun j => portion (x i) (x (i.val+1)) (u j-δ) (v j+δ)
  have hp (i : Fin m) (j) : 0 ≤ p i j := by
    unfold p
    rw [portion_clip (by linarith [hu j]) (h.inc _ _ i.val.lt_succ_self i.isLt)]
    exact le_max_left ..
  calc
    _ ≤ ∑ i : Fin m, ∑ j, p i j := by
      refine sum_le_sum fun i _ => ?_
      cases he : good i
      · obtain ⟨j,h1,h2⟩ := hbad i he
        refine le_trans ?_ (single_le_sum (f := p i) (fun j _ => hp i j) (mem_univ j))
        have := hm _ i.isLt
        have := h.inc _ _ i.val.lt_succ_self i.isLt
        simp only [Bool.false_eq_true,ite_false,p,portion,max_def,min_def]
        split_ifs <;> linarith
      exact sum_nonneg fun j _ => hp i j
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      let g := fun i => max (u j-δ) (min (x i) (v j+δ))
      change (∑ i : Fin m, (g (i.val+1)-g i.val)) ≤ _
      rw [Fin.sum_univ_eq_sum_range (fun i => g (i+1)-g i),sum_range_sub]
      have h1 : g m ≤ v j+δ := max_le (by linarith [hu j]) (min_le_right ..)
      have h2 : u j-δ ≤ g 0 := le_max_left ..
      linarith

variable {a k : ℕ}

theorem stripSum_telescope (h : Mesh D l r m x) (Q : Packing a k) (f : Fin k → ℝ) :
    (∑ i : Fin m, stripSum Q (x i) (x (i.val+1)) f) = stripSum Q l r f := by
  let F := fun j => stripSum Q l (x j) f
  have e (j) : stripSum Q (x j) (x (j+1)) f = F (j+1) - F j := by
    rw [eq_sub_iff_add_eq,add_comm]
    exact stripSum_add ..
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun j => F (j+1)-F j),sum_range_sub]
  simp [F,h.first,h.last,stripSum,portion]

theorem stripSum_full (Q : Packing a k)
    (hb : ∀ i, l ≤ (Q.rect i).x₀ ∧ (Q.rect i).x₁ ≤ r) (f : Fin k → ℝ) :
    stripSum Q l r f = ∑ i ∈ vertical Q, (Q.rect i).width * f i := by
  rw [stripSum,vertical,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  · rename_i he
    rw [MarkedRectangle.width,ite_eq_left he,portion,min_eq_right (hb i).2,
      max_eq_right (Q.rect i).hx.le,min_eq_left ((hb i).1.trans (Q.rect i).hx.le),
      max_eq_left (hb i).1]
  rfl

theorem stripSum_bounds (Q : Packing a k) (hQ : Q.cost ≤ 1) (hlr : l < r)
    (f : Fin k → ℝ) (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ (Q.rect i).long) :
    0 ≤ stripSum Q l r f ∧ stripSum Q l r f ≤ r-l := by
  obtain ⟨m,t,w,_,ht,hw,he⟩ := sample_lines Q hlr ∅
  rw [← he]
  refine ⟨sum_nonneg fun i _ => mul_nonneg (ht i).2.2.le (sum_nonneg fun j _ => hf j),?_⟩
  exact (sum_le_sum (s := univ) fun i _ => mul_le_of_le_one_right (ht i).2.2.le
    ((sum_le_sum (s := active Q (t i)) fun j _ => hf' j).trans
      ((fiber_sum Q _).trans hQ))).trans_eq hw

end SquareRootLimitPolyominoSitePerimeter.Regular
