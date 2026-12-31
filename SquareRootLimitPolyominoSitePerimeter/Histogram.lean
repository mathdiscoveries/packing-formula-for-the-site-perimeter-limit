/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Band

/-!
# Grouping lines with the same paid count

The length statistic includes the loss at both ends of each paid
rectangle. Grouping by count preserves total paid width exactly.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset

theorem histogram {n m : ℕ} [Nonempty (Fin m)]
    (p : Fin m → Fin n) (w f : Fin m → ℝ) (l r : ℝ)
    (hw : ∀ i, 0 ≤ w i) (he : ∑ i, w i = r-l) :
    ∃ (x : ℕ → ℝ) (z : Fin n → Fin m), x 0 = l ∧ x n = r ∧
      (∀ i < n, x i ≤ x (i+1)) ∧
      (∑ i : Fin n, (x (i.val+1)-x i)*((p (z i)).val:ℝ)) = ∑ i, w i*((p i).val:ℝ) ∧
      ∑ i, w i*f i ≤ ∑ i : Fin n, (x (i.val+1)-x i)*f (z i) := by
  obtain ⟨z,hz⟩ := representatives p f
  let W := fun b : Fin n => ∑ i, if p i = b then w i else 0
  let g := fun i => if h : i < n then W ⟨i,h⟩ else 0
  let x := fun i => l + ∑ j ∈ range i, g j
  have inc (i : Fin n) : x (i.val+1)-x i = W i := by simp [x,sum_range_succ,g,i.isLt]
  have tot (v : Fin m → ℝ) :
      ∑ i : Fin n, (x (i.val+1)-x i)*v (z i) = ∑ i, w i*v (z (p i)) := by
    simp_rw [inc]
    exact mass_group p w (fun b => v (z b))
  refine ⟨x,z,by simp [x],?_,?_,?_,?_⟩
  · have h := tot fun _ => 1
    simp only [mul_one,he,Fin.sum_univ_eq_sum_range (fun i => x (i+1)-x i),
      sum_range_sub] at h
    have h0 : x 0 = l := by simp [x]
    linarith
  · intro i hi
    apply sub_nonneg.mp
    rw [show x (i+1) - x i = _ from inc ⟨i,hi⟩]
    exact sum_nonneg fun j _ => by split;exact hw j;exact le_rfl
  · rw [tot (fun j => ((p j).val:ℝ))]
    exact sum_congr rfl fun i _ => by rw [(hz i).1]
  · rw [tot]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i).2 (hw i)

variable {a k n : ℕ}

/-- A weighted sum only over paid vertical rectangles. -/
noncomputable def paidSum (Q : Packing a k) (l r : ℝ) (f : Fin k → ℝ) :=
  stripSum Q l r (fun i => if (Q.rect i).free then 0 else f i)

theorem histogram_paid (Q : Packing a k) (hQ : Q.cost ≤ 1) (hn : 0 < n)
    (h : ∀ i, 10 / (n:ℝ) ≤ (Q.rect i).long)
    {l r : ℝ} (hlr : l < r) (f : Fin k → ℝ) :
    ∃ (x : ℕ → ℝ) (z : Fin (n+1) → ℝ), x 0 = l ∧ x (n+1) = r ∧
      (∀ i < n+1, x i ≤ x (i+1)) ∧ (∀ i, z i ∈ Set.Ioo l r) ∧
      (∑ i : Fin (n+1), (x (i.val+1)-x i)*((paidAt Q (z i)).card:ℝ)) = paidSum Q l r (fun _ => 1) ∧
      paidSum Q l r f ≤ ∑ i : Fin (n+1), (x (i.val+1)-x i)*∑ j ∈ paidAt Q (z i), f j := by
  obtain ⟨m,t,w,hm,ht,hs,he⟩ := sample_lines Q hlr ∅
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have h1 (i) : (paidAt Q (t i)).card ≤ n := by
    have h2 := card_filter_le (active Q (t i)) (fun j => (Q.rect j).free = false)
    have h3 := active_bound Q (t i) hQ hn h
    unfold paidAt
    omega
  let p := fun i => (⟨_,Nat.lt_succ_of_le (h1 i)⟩ : Fin (n+1))
  have hh (v : Fin k → ℝ) : paidSum Q l r v = ∑ i, w i * ∑ j ∈ paidAt Q (t i), v j := by
    rw [paidSum,← he]
    refine sum_congr rfl fun i _ => congrArg (w i * ·) ?_
    rw [paidAt,sum_filter]
    exact sum_congr rfl fun j _ => by cases (Q.rect j).free <;> simp
  obtain ⟨x,z,h0,hN,hi,hp,ha⟩ := histogram p w
    (fun i => ∑ j ∈ paidAt Q (t i), f j) l r (fun i => (ht i).2.2.le) hs
  refine ⟨x,fun i => t (z i),h0,hN,hi,fun i => (ht _).1,?_,by rw [hh];exact ha⟩
  rw [hh]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact hp

end SquareRootLimitPolyominoSitePerimeter.Regular
