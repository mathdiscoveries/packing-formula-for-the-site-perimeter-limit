/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Cover

/-!
# Uniform finite approximation of the packing supremum

Select at most one group of each orientation per regular window.
Their disjoint time intervals allow all changes to be made at
once. Apply the resulting vertical reduction in both coordinates,
then the independent bound on polygonal complexity.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter
open Finset
namespace Regular

theorem vertical_reduction {a k n : ℕ} (hn : 1000 ≤ n)
    (Q : Packing a k) (hQ : Q.cost ≤ 1) (hl : ∀ i, 10/(n:ℝ) ≤ (Q.rect i).long) :
    ∃ (b j : ℕ) (R : Packing b j), R.cost ≤ 1 + 10 / (n:ℝ) ∧
      2 * R.countDir true ≤ rectLimit n ∧ R.countDir false ≤ Q.countDir false ∧
      Q.area ≤ R.area + 400 / (n:ℝ) := by
  classical
  obtain ⟨p,γ,⟨W⟩⟩ := window_data hn hQ hl
  let I := {j : Label p // W.live j}
  let g := Fintype.card I
  have hg : g ≤ 2*p := calc
    _ ≤ Fintype.card (Label p) := Fintype.card_le_of_injective (fun j : I => j.val)
      (fun _ _ => Subtype.ext)
    _ = _ := by simp [Label,mul_comm]
  let E := (Fintype.equivFin I).symm
  choose G hG using fun i : Fin g => W.select (E i).val (E i).property
  have hs (i j : Fin g) (he : i ≠ j) := (hG i).disjoint (hG j) (fun eq =>
    he (E.injective (Subtype.ext eq)))
  refine group_estimate hn hQ hl W.timed W.sc.fine W.sc.limit G hg hs W.sc.apos (W.sc.budget hg)
    (fun i => W.center i-W.radius i) (fun i => W.center i+W.radius i)
    (fun i => by linarith [W.nonneg i]) W.enlarged ?_
  intro z i hi hf
  by_cases hz : W.outside z
  · obtain ⟨j,hj,h⟩ := W.cover hz i hi hf
    obtain ⟨u,hu⟩ := E.surjective ⟨j,hj⟩
    apply Or.inl
    refine ⟨u,h _ ?_⟩
    have he := hG u
    rw [hu] at he
    exact he
  unfold WindowData.outside at hz
  push Not at hz
  obtain ⟨u,hu⟩ := hz
  rw [abs_le] at hu
  exact Or.inr ⟨u,by constructor <;> linarith⟩

end Regular

/-- For n ≥ 1000 the error at the prescribed doubly exponential
bound on both sides and rectangles is at most 1000/n. -/
theorem sup_sub_bounded_le (n : ℕ) (hn : 1000 ≤ n) :
    continuumPackingSup - continuumPackingSupBounded (complexity n) ≤ 1000/(n:ℝ) :=
  error_of_vertical hn fun _ _ => Regular.vertical_reduction hn

/-- Computability of the unrestricted supremum with reciprocal precision. -/
theorem computable_sup : IsComputableReal continuumPackingSup :=
  computable_of_error sup_sub_bounded_le

end SquareRootLimitPolyominoSitePerimeter
