/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.EncValue
public import SquareRootLimitPolyominoSitePerimeter.EncForm

/-!
# Algebraicity and rational comparisons

An upper bound that lies below all upper bounds is the unique real
defined by the supremum formula. Elimination of the quantifiers gives
algebraicity and both weak comparisons uniformly in the size bound.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter
open QE
namespace Enc

/-- The variable at index zero is the least upper bound. -/
def lubF (m : ℕ) : Fm :=
  Fm.and (ubF m) (Fm.all (Fm.imp (ubF m) (Fm.le (varM 1) (varM 0))))

theorem holds_lubF {m : ℕ} (hm : 4 ≤ m) (u : ℕ → ℝ) :
    (lubF m).Holds u ↔ u 0 = continuumPackingSupBounded m := by
  simp only [lubF,Fm.holds_and,holds_ubF hm,Fm.holds_all,Fm.holds_imp,Fm.holds_le,ev_varM,cns]
  exact ⟨fun h => le_antisymm (h.2 _ le_rfl) h.1,fun h => ⟨h.ge,fun _ hy => h.le.trans hy⟩⟩

theorem pr_lubF {α : Type*} [Primcodable α] {f : α → ℕ} (hf : Primrec f) :
    Primrec fun a => lubF (f a) := by
      unfold lubF
      exact Fm.pr_and (pr_ubF hf) (Fm.pr_all (Fm.pr_imp (pr_ubF hf) (Primrec.const _)))

/-- A comparison selected by a flag, with a guard for the admissible range. -/
def cmp (b : Bool) (x : ℕ × ℕ × ℕ) : Fm :=
  if 4 ≤ x.1 then Fm.ex (Fm.and (lubF x.1)
    (if b then Fm.le (natM x.2.1) (mulM (natM x.2.2) (varM 0))
     else Fm.le (mulM (natM x.2.2) (varM 0)) (natM x.2.1)))
  else Fm.neg Fm.tt

theorem pr_cmp (b : Bool) : PrimrecPred fun x => (cmp b x).Holds (fun _ => 0) := by
  apply Fm.primrecPred_holds.comp
  cases b <;> unfold cmp <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · exact pr_ite (pr_decide_le (Primrec.const _) Primrec.fst)
      (Fm.pr_ex
        (Fm.pr_and (pr_lubF Primrec.fst)
          (Fm.pr_le (pr_mulM (pr_natM (pr_snd Primrec.snd)) (Primrec.const _))
            (pr_natM (pr_fst Primrec.snd)))))
      (Primrec.const _)
  · exact pr_ite (pr_decide_le (Primrec.const _) Primrec.fst)
      (Fm.pr_ex
        (Fm.pr_and (pr_lubF Primrec.fst)
          (Fm.pr_le (pr_natM (pr_fst Primrec.snd))
            (pr_mulM (pr_natM (pr_snd Primrec.snd)) (Primrec.const _)))))
      (Primrec.const _)

end Enc
open Enc

theorem bounded_algebraic (m : ℕ) (hm : 4 ≤ m) :
    IsAlgebraic ℚ (continuumPackingSupBounded m) :=
  Fm.algebraic (lubF m) _ fun _ => holds_lubF hm _

theorem lower_comparison : PrimrecPred (fun x : ℕ × ℕ × ℕ =>
    4 ≤ x.1 ∧ (x.2.1 : ℝ) ≤ (x.2.2 : ℝ) * continuumPackingSupBounded x.1) := by
  refine (pr_cmp true).of_eq fun x => ?_
  by_cases h : 4 ≤ x.1
  · simp [Enc.cmp,h,holds_lubF h,cns]
  · simp [Enc.cmp,h]

theorem upper_comparison : PrimrecPred (fun x : ℕ × ℕ × ℕ =>
    4 ≤ x.1 ∧ (x.2.2 : ℝ) * continuumPackingSupBounded x.1 ≤ (x.2.1 : ℝ)) := by
  refine (pr_cmp false).of_eq fun x => ?_
  by_cases h : 4 ≤ x.1
  · simp [Enc.cmp,h,holds_lubF h,cns]
  · simp [Enc.cmp,h]

end SquareRootLimitPolyominoSitePerimeter
