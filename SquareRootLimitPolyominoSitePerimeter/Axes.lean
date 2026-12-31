/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Patterns

/-!
# Reducing the error estimate to one longitudinal direction

A construction for the vertical family can be applied twice after
rescaling and exchanging coordinates. The intermediate bound only
needs to control the number of surviving horizontal rectangles by
their original number. Short rectangles can be removed before each
application.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter
open Finset Num
variable {a k n : ℕ}

theorem Packing.dir_total (Q : Packing a k) : Q.countDir true + Q.countDir false = k := by
  simpa [countDir] using card_filter_add_card_filter_not
    (s := (univ : Finset (Fin k))) (p := fun i => (Q.rect i).vertical = true)

theorem Packing.dir_flip (Q : Packing a k) (b : Bool) :
    (flipPacking Q).countDir b = Q.countDir (!b) := by
  cases b <;> simp [flipPacking,countDir,flipRect]

theorem Packing.area_flip (Q : Packing a k) : (flipPacking Q).area = Q.area := by
  simp [area,flipPacking,flipRect,MarkedRectangle.area,mul_comm]

theorem Packing.cost_flip (Q : Packing a k) : (flipPacking Q).cost = Q.cost := by
  have e : (flipPacking Q).paidWidth = Q.paidWidth := by
    rw [paidWidth,paidWidth]
    refine sum_congr rfl fun i _ => ?_
    cases h : (Q.rect i).vertical <;> simp [flipPacking,flipRect,MarkedRectangle.width,h]
  rw [cost,cost,e]
  simp [flipPacking,flipPolygon,polygonLength,max_comm]

theorem Packing.dir_scale (Q : Packing a k) {s : ℝ} (hs : 0 < s) (b : Bool) :
    (Q.scale s hs).countDir b = Q.countDir b := rfl

theorem error_of_vertical (hn : 1000 ≤ n)
    (hr : ∀ (a k : ℕ) (Q : Packing a k), Q.cost ≤ 1 → (∀ i, 10 / (n:ℝ) ≤ (Q.rect i).long) →
      ∃ (b l : ℕ) (R : Packing b l), R.cost ≤ 1 + 10 / (n:ℝ) ∧
        2 * R.countDir true ≤ rectLimit n ∧ R.countDir false ≤ Q.countDir false ∧
        Q.area ≤ R.area + 400 / (n:ℝ)) :
    continuumPackingSup - continuumPackingSupBounded (complexity n) ≤ 1000 / (n:ℝ) := by
  have hp : (0:ℝ) < n := by positivity
  have hu : 10 / (n:ℝ) ≤ 1 := by rw [div_le_one hp];exact_mod_cast (by omega : 10 ≤ n)
  have haux : ∀ (a k : ℕ) (Q : Packing a k), Q.cost ≤ 1 →
      ∃ (b l : ℕ) (R : Packing b l), R.cost ≤ 1 ∧
        2 * R.countDir true ≤ rectLimit n ∧ R.countDir false ≤ Q.countDir false ∧
        Q.area ≤ R.area + 450 / (n:ℝ) := by
    intro a k Q hQ
    obtain ⟨l,R,hR,ha,hc,_,hl⟩ := Q.trim_dir hQ (show 0 ≤ 10 / (n:ℝ) by positivity)
    obtain ⟨b,j,T,hT,ht,hf,ht'⟩ := hr a l R hR hl
    let u := 10 / (n:ℝ)
    have h0 : 0 < u := by unfold u;positivity
    let S := T.scale (1+u)⁻¹ (by positivity)
    have hs : S.cost ≤ 1 := by
      unfold S;rw [Packing.cost_scale, inv_mul_le_iff₀ (by positivity),mul_one];exact hT
    refine ⟨b,j,S,hs,ht,hf.trans hc,?_⟩
    have he : T.area = (1+u)^2 * S.area := by
      unfold S;rw [Packing.area_scale];field_simp
    have h1 : T.area - S.area ≤ 3*u := by
      have hh : u ≤ 1 := hu
      calc
        _ = (2*u+u^2)*S.area := by linarith
        _ ≤ (2*u+u^2) := mul_le_of_le_one_right (by positivity) (S.area_le_one hs)
        _ ≤ _ := by nlinarith
    unfold u at h1
    linarith [show (450:ℝ)/n = 400/n + 5*(10/n) by ring]
  apply error_of_few_rectangles hn
  intro a k Q hQ
  obtain ⟨b,l,R,hR,ht,_,ha⟩ := haux a k Q hQ
  obtain ⟨c,j,T,hT,hv,hh,hb⟩ := haux b l (flipPacking R) (by rwa [Packing.cost_flip])
  rw [Packing.dir_flip] at hh
  rw [Packing.area_flip] at hb
  refine ⟨c,j,T,hT,?_,?_⟩
  · simp only [Bool.not_false] at hh
    have := T.dir_total
    omega
  · linarith [show (450:ℝ)/n + 450/n ≤ 964/n by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hp.le]

end SquareRootLimitPolyominoSitePerimeter
