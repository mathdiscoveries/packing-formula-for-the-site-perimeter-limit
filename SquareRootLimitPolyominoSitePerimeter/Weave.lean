/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Rail

/-!
# Joining strip graphs along a parameter interval

Induct on the finite set of cuts. At each interior cut the
two parameter intervals have exactly additive time budgets.
This works in either order of the two extreme times.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Finset
variable {a : ℕ} {K : Polygon (ℝ × ℝ) a} {γ : ℝ → ℝ × ℝ}
    {s t Y B A b U η : ℝ}

/-- The requested slots within a specified range. -/
def withinSpan (F : ℝ → ℝ → Prop) (x y l r : ℝ) : Prop :=
  x ≤ l ∧ r ≤ y ∧ F l r

/-- A graph on a parameter subinterval, with a budget in elapsed time. -/
def Draw (γ : ℝ → ℝ × ℝ) (A b U η : ℝ) (F : ℝ → ℝ → Prop) (s t : ℝ) : Prop :=
  ∃ n g, Run A b U ((γ s).1,(γ s).2+30*η) ((γ t).1,(γ t).2+30*η)
    n |t-s| (withinSpan F (γ s).1 (γ t).1) g

theorem Rail.weave (h : Rail K γ s t B Y) (F : ℝ → ℝ → Prop) (D E : Finset ℝ) (hD : D ⊆ E)
    (h1 : (γ s).1 ∈ E) (h2 : (γ t).1 ∈ E)
    (hc : ∀ l r, F l r → Clear D l r)
    (hr : ∀ u ∈ uIcc s t, ∀ w ∈ uIcc s t, Rail K γ u w B Y →
      (γ s).1 ≤ (γ u).1 → (γ w).1 ≤ (γ t).1 →
      (γ u).1 ∈ E → (γ w).1 ∈ E → Clear D (γ u).1 (γ w).1 → Draw γ A b U η F u w) :
    Draw γ A b U η F s t := by
  classical
  induction D using Finset.induction_on generalizing s t with
  | empty => exact hr _ left_mem_uIcc _ right_mem_uIcc h le_rfl le_rfl h1 h2 (by simp [Clear])
  | @insert x D _hx ih =>
    have hD' : D ⊆ E := fun y hy => hD (mem_insert_of_mem hy)
    have hc' : ∀ l r, F l r → Clear D l r :=
      fun l r hf y hy => hc l r hf _ (mem_insert_of_mem hy)
    by_cases he : x ∈ Ioo (γ s).1 (γ t).1
    · obtain ⟨u,hu,hu',hu''⟩ := h.cut (Ioo_subset_Icc_self he)
      have huE : (γ u).1 ∈ E := by rw [hu'];exact hD (mem_insert_self ..)
      have hl := h.sub left_mem_uIcc hu h.left hu'' (he.1.trans_eq hu'.symm)
      have ht := h.sub hu right_mem_uIcc hu'' h.right (hu'.trans_lt he.2)
      have left : Draw γ A b U η F s u := by
        apply ih hl hD' h1 huE hc'
        intro p hp q hq h' ep eq hpE hqE e
        apply hr _ (uIcc_subset_uIcc_left hu hp) _ (uIcc_subset_uIcc_left hu hq) h' ep (eq.trans (hu'.le.trans he.2.le)) hpE hqE
        intro y hy hy'
        rcases mem_insert.mp hy with rfl|hy
        · exact hy'.2.not_ge (eq.trans hu'.le)
        exact e _ hy hy'
      have right : Draw γ A b U η F u t := by
        apply ih ht hD' huE h2 hc'
        intro p hp q hq h' ep eq hpE hqE e
        apply hr _ (uIcc_subset_uIcc_right hu hp) _ (uIcc_subset_uIcc_right hu hq) h' (he.1.le.trans (hu'.ge.trans ep)) eq hpE hqE
        intro y hy hy'
        rcases mem_insert.mp hy with rfl|hy
        · exact hy'.1.not_ge (hu'.ge.trans ep)
        exact e _ hy hy'
      obtain ⟨m,f,hf⟩ := left
      obtain ⟨n,g,hg⟩ := right
      refine ⟨_,_,(hf.append hg).weaken ?_ ?_⟩
      · rcases mem_uIcc.mp hu with ⟨h1,h2⟩|⟨h1,h2⟩
        · rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg (sub_nonneg.mpr h2),abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))];linarith
        rw [abs_of_nonpos (sub_nonpos.mpr h2),abs_of_nonpos (sub_nonpos.mpr h1),abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))];linarith
      rintro l r ⟨h1,h2,h3⟩
      have e := hc _ _ h3 x (mem_insert_self ..)
      rw [Set.mem_Ioo] at e
      unfold withinSpan
      grind
    apply ih h hD' h1 h2 hc'
    intro p hp q hq h' ep eq hpE hqE e
    apply hr _ hp _ hq h' ep eq hpE hqE
    intro y hy hy'
    rcases mem_insert.mp hy with rfl|hy
    · exact he ⟨ep.trans_lt hy'.1,hy'.2.trans_le eq⟩
    exact e _ hy hy'

end SquareRootLimitPolyominoSitePerimeter.Regular
