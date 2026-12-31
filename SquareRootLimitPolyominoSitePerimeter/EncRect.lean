/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.EncSimple

/-!
# Interpreting the rectangle variables

Read the four coordinates and two flags of each rectangle and check the
containment, disjointness, free ends, paid widths and total area formulas.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Enc
open QE Set
variable {u : ℕ → ℝ} {n k m : ℕ}

/-- The rectangle data read at block i. -/
structure Reads (u : ℕ → ℝ) (i : ℕ) (r : MarkedRectangle) : Prop where
  x₀ : u (10*i+2) = r.x₀
  x₁ : u (10*i+3) = r.x₁
  y₀ : u (10*i+4) = r.y₀
  y₁ : u (10*i+5) = r.y₁
  v : u (10*i+6) = 0 ↔ r.vertical = false
  f : u (10*i+7) = 0 ↔ r.free = false

theorem holds_posF : (posF k).Holds u ↔
    ∃ r : Fin k → MarkedRectangle, ∀ i : Fin k, Reads u i (r i) := by
  classical
  rw [posF,holds_fin]
  simp only [Fm.holds_and,Fm.holds_lt,ev_varM]
  constructor
  · intro h
    refine ⟨fun i => ⟨_,_,_,_,(h i).1,(h i).2,decide (u (10*i+6) ≠ 0),
      decide (u (10*i+7) ≠ 0)⟩, fun i => ⟨rfl,rfl,rfl,rfl,?_,?_⟩⟩ <;> simp
  · rintro ⟨r,hr⟩ i
    rw [(hr i).x₀,(hr i).x₁,(hr i).y₀,(hr i).y₁]
    exact ⟨(r i).hx,(r i).hy⟩

variable {r : Fin k → MarkedRectangle}

theorem holds_insF (h : IsSimplePolygon (plg n u)) (hr : ∀ i : Fin k, Reads u i (r i)) :
    (insF n k).Holds u ↔ ∀ i, (r i).carrier ⊆ polygonDisk (plg n u) := by
  rw [insF,holds_fin]
  apply forall_congr'
  intro i
  rw [holds_allP]
  simp only [btw, Fm.holds_imp, Fm.holds_and, Fm.holds_le, ev_ptT1, ev_ptT2, ev_up,
    (hr i).x₀, (hr i).x₁, (hr i).y₀, (hr i).y₁, holds_diskF h]
  rfl

theorem holds_innF {i : ℕ} {R : MarkedRectangle} (hr : Reads u i R) (p : ℝ × ℝ) :
    (innF i).Holds (pt p u) ↔ p ∈ R.inner := by
  simp only [innF,sbtw,Fm.holds_and,Fm.holds_lt,ev_ptT1,ev_ptT2,ev_up,
    hr.x₀,hr.x₁,hr.y₀,hr.y₁]
  rfl

theorem holds_djF (hr : ∀ i : Fin k, Reads u i (r i)) :
    (djF k).Holds u ↔ ∀ i j, i ≠ j → Disjoint (r i).inner (r j).inner := by
  rw [djF,holds_fin]
  apply forall_congr'
  intro i
  rw [holds_fin]
  apply forall_congr'
  intro j
  by_cases e : i = j
  · subst j; simp
  · rw [ite_eq_right (fun h => e (Fin.ext h)),holds_allP]
    simp only [Fm.holds_neg,Fm.holds_and,holds_innF (hr i),holds_innF (hr j),e,ne_eq,
      not_false_eq_true,true_implies,disjoint_left,not_and]

theorem holds_endV {i c : ℕ} {R : MarkedRectangle} (hr : Reads u i R) :
    (endV n i c).Holds u ↔ Icc R.x₀ R.x₁ ×ˢ {u c} ⊆ (plg n u).boundary ℝ := by
  rw [endV,holds_allP]
  simp only [btw,Fm.holds_imp,Fm.holds_and,Fm.holds_le,Fm.holds_eq,ev_ptT1,ev_ptT2,
    ev_up,hr.x₀,hr.x₁,holds_bdF]
  rfl

theorem holds_endH {i c : ℕ} {R : MarkedRectangle} (hr : Reads u i R) :
    (endH n i c).Holds u ↔ {u c} ×ˢ Icc R.y₀ R.y₁ ⊆ (plg n u).boundary ℝ := by
  rw [endH,holds_allP]
  simp only [btw,Fm.holds_imp,Fm.holds_and,Fm.holds_le,Fm.holds_eq,ev_ptT1,ev_ptT2,
    ev_up,hr.y₀,hr.y₁,holds_bdF]
  rfl

theorem holds_freeF (hr : ∀ i : Fin k, Reads u i (r i)) :
    (freeF n k).Holds u ↔ ∀ i, (r i).free = true → (r i).HasEndIn ((plg n u).boundary ℝ) := by
  rw [freeF,holds_fin]
  apply forall_congr'
  intro i
  simp only [zeroF,Fm.holds_eq,Fm.holds_or,Fm.holds_neg,Fm.holds_and,ev_varM,ev_nil,
    (hr i).f,(hr i).v,holds_endV (hr i),holds_endH (hr i),(hr i).x₀,(hr i).x₁,(hr i).y₀,
    (hr i).y₁,MarkedRectangle.HasEndIn]
  cases (r i).free <;> cases (r i).vertical <;> simp

theorem holds_widF (hr : ∀ i : Fin k, Reads u i (r i)) :
    (widF k).Holds u ↔ ∀ i : Fin k,
      (if (r i).free then 0 else (r i).width) ≤ u (10*i+9) := by
  rw [widF,holds_fin]
  apply forall_congr'
  intro i
  cases he : (r i).free <;> cases hv : (r i).vertical <;>
    simp [zeroF,(hr i).f,(hr i).v,(hr i).x₀,(hr i).x₁,(hr i).y₀,
      (hr i).y₁,he,hv,MarkedRectangle.width]

theorem holds_areaF (hr : ∀ i : Fin k, Reads u i (r i)) :
    (areaF m k).Holds u ↔ ∑ i, (r i).area = u (10*m) := by
  rw [areaF,Fm.holds_eq,ev_sumM,List.map_map,sum_range_map,ev_varM]
  have h (i : Fin k) := hr i
  simp [MarkedRectangle.area, fun i => (h i).x₀,fun i => (h i).x₁,
    fun i => (h i).y₀,fun i => (h i).y₁]

theorem holds_costF : (costF n k).Holds u ↔
    4 * (∑ i : Fin n, u (10*i+8)) + (∑ i : Fin k, u (10*i+9)) ≤ 2 := by
  simp only [costF,Fm.holds_le,ev_append,ev_mulM,ev_natM,ev_sumM,List.map_map,sum_range_map,
    Function.comp_apply,ev_varM]
  norm_num

end SquareRootLimitPolyominoSitePerimeter.Enc
