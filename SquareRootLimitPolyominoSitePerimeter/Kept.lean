/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.PaidGeometry

/-!
# Trimming unmarked ends

For a horizontal rectangle retain at most one boundary end. The
longitudinal loss is at most twice the strip width. No trimming is
needed on a vertical rectangle that stays in place.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set
variable {a k : ℕ} {d : ℝ}

theorem keep (Q : Packing a k) (hd : 0 ≤ d)
    (hl : ∀ i, 2*d < (Q.rect i).long) (i : Fin k) :
    ∃ S, Kept Q.polygon d (Q.rect i) S := by
  let R := Q.rect i
  have hf : R.free = true → R.HasEndIn (Q.polygon.boundary ℝ) := Q.freeEnd i
  have hv : 0 ≤ 2*d*R.width := by have := R.width_pos;positivity
  cases h : R.vertical
  case true =>
    exact ⟨R,Subset.rfl,Subset.rfl,hf,rfl,rfl,rfl,le_add_of_nonneg_right hv,
      fun e => False.elim (Bool.false_ne_true (e.symm.trans h)),fun e => False.elim (Bool.false_ne_true (e.symm.trans h))⟩
  have hlen : 2*d < R.x₁-R.x₀ := by
    have he : 2*d < R.long := hl i
    simpa [MarkedRectangle.long,h] using he
  simp only [MarkedRectangle.HasEndIn,h,Bool.false_eq_true,ite_false] at hf
  let K := Q.polygon.boundary ℝ
  obtain ⟨u,v,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ : ∃ u v : ℝ, R.x₀ ≤ u ∧ u ≤ R.x₀+d ∧
      R.x₁-d ≤ v ∧ v ≤ R.x₁ ∧
      (R.x₀+d ≤ u ∨ {R.x₀} ×ˢ Icc R.y₀ R.y₁ ⊆ K) ∧
      (v ≤ R.x₁-d ∨ {R.x₁} ×ˢ Icc R.y₀ R.y₁ ⊆ K) ∧
      (R.free = true → {u} ×ˢ Icc R.y₀ R.y₁ ⊆ K ∨ {v} ×ˢ Icc R.y₀ R.y₁ ⊆ K) := by
    by_cases he : R.free = true
    · rcases hf he with e|e
      · exact ⟨_,_,le_rfl,by linarith,le_rfl,by linarith,Or.inr e,Or.inl le_rfl,fun _ => Or.inl e⟩
      exact ⟨_,_,by linarith,le_rfl,by linarith,le_rfl,Or.inl le_rfl,Or.inr e,fun _ => Or.inr e⟩
    exact ⟨_,_,by linarith,le_rfl,le_rfl,by linarith,Or.inl le_rfl,Or.inl le_rfl,fun e => False.elim (he e)⟩
  let S : MarkedRectangle := ⟨u,v,R.y₀,R.y₁,by linarith,R.hy,false,R.free⟩
  refine ⟨S,?_,?_,?_,h.symm,rfl,?_,?_,?_,?_⟩
  · exact fun _ hz => ⟨Icc_subset_Icc h₀ h₃ hz.1,hz.2⟩
  · exact fun _ hz => ⟨Ioo_subset_Ioo h₀ h₃ hz.1,hz.2⟩
  · exact h₆
  · change R.y₁-R.y₀ = R.width
    simp [MarkedRectangle.width,h]
  · change R.area ≤ S.area + 2*d*R.width
    simp only [S,MarkedRectangle.area,MarkedRectangle.width,h,Bool.false_eq_true,ite_false]
    nlinarith [mul_le_mul_of_nonneg_right (show R.x₁-R.x₀ ≤ v-u+2*d by linarith)
      (sub_pos.mpr R.hy).le]
  · exact fun _ => h₄.imp_right fun e y hy => e ⟨rfl,Ioo_subset_Icc_self hy⟩
  · exact fun _ => h₅.imp_right fun e y hy => e ⟨rfl,Ioo_subset_Icc_self hy⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
