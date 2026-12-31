/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Main
public import SquareRootLimitPolyominoSitePerimeter.Outline
public import SquareRootLimitPolyominoSitePerimeter.Square
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Computability.PartrecCode

/-!
# Witnesses and tests

Named theorems only. The first part shows that the hypotheses inside the compared theorems can be met.
The rest tests each definition of `Challenge.lean`: a theorem ending in `_holds` is a case in which it
gives the expected value or property, and one ending in `_fails` a case in which it does not.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter.Sanity

open SquareRootLimitPolyominoSitePerimeter

/-! ## Polyominoes -/

theorem nbrs_holds : ((1, 0) : ℤ × ℤ) ∈ nbrs (0, 0) := by decide
theorem nbrs_fails : ¬ ((1, 1) : ℤ × ℤ) ∈ nbrs (0, 0) := by decide

theorem cellGraph_holds : cellGraph.Adj (0, 0) (0, 1) :=
  (cellGraph_adj _ _).2 (by decide)
theorem cellGraph_fails : ¬ cellGraph.Adj (0, 0) (1, 1) := fun h =>
  absurd ((cellGraph_adj _ _).1 h) (by decide)

/-- A single cell is admissible. -/
theorem admissible_holds : AdmissibleHoleFree {(0, 0)} := admissible_singleton

/-- If a cell of `s` has no neighbour in `s`, and `s` has another cell, then `s` is not connected. -/
theorem not_connected_of_isolated (s : Set (ℤ × ℤ)) (c d : ℤ × ℤ) (hc : c ∈ s) (hd : d ∈ s)
    (hcd : c ≠ d) (h : ∀ e ∈ nbrs c, e ∉ s) : ¬ (cellGraph.induce s).Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn.preconnected ⟨c, hc⟩ ⟨d, hd⟩
  cases w with
  | nil => exact hcd rfl
  | cons hadj _ => exact h _ ((cellGraph_adj _ _).1 hadj) (Subtype.property _)

/-- Two cells that touch only at a corner are not connected. -/
theorem admissible_fails : ¬ AdmissibleHoleFree {(0, 0), (1, 1)} := fun h =>
  not_connected_of_isolated _ (0, 0) (1, 1) (by simp) (by simp) (by decide)
    (by intro e he; rw [Finset.mem_coe]; revert e; decide) h.1

/-- The ring of eight cells around one empty cell is connected but has a hole. -/
theorem admissible_fails_hole : ¬ AdmissibleHoleFree
    {(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)} := fun h =>
  not_connected_of_isolated _ (0, 0) (5, 5) (by simp) (by simp) (by decide)
    (by intro e he; rw [Set.mem_compl_iff, not_not, Finset.mem_coe]; revert e; decide) h.2

theorem edgePerim_holds : edgePerim {(0, 0), (1, 0)} = 6 := by decide
theorem edgePerim_fails : edgePerim {(0, 0), (1, 0)} ≠ 8 := by decide
/-- An L-shaped triple has edge perimeter 8, but the cell in its corner is counted once. -/
theorem sitePerim_holds : sitePerim {(0, 0), (1, 0), (0, 1)} = 7 := by decide
theorem sitePerim_fails : sitePerim {(0, 0), (1, 0), (0, 1)} ≠ 8 := by decide

/-- Every nonempty finite set of cells touches at least four outside cells. -/
theorem four_le_sitePerim (P : Finset (ℤ × ℤ)) (hP : P.Nonempty) : 4 ≤ sitePerim P := by
  obtain ⟨e, he, hE⟩ := P.exists_max_image Prod.fst hP
  obtain ⟨w, hw, hW⟩ := P.exists_min_image Prod.fst hP
  obtain ⟨n, hn, hN⟩ := P.exists_max_image Prod.snd hP
  obtain ⟨s, hs, hS⟩ := P.exists_min_image Prod.snd hP
  have h1 := hE _ hw
  have h2 := hN _ hs
  have h3 := hE _ hn
  have h4 := hE _ hs
  have h5 := hW _ hn
  have h6 := hW _ hs
  have hsub : ({(e.1 + 1, e.2), (w.1 - 1, w.2), (n.1, n.2 + 1), (s.1, s.2 - 1)} : Finset (ℤ × ℤ)) ⊆
      P.biUnion nbrs \ P := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rw [Finset.mem_sdiff, Finset.mem_biUnion]
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨⟨e, he, by simp [nbrs]⟩, fun h => by have := hE _ h; simp at this⟩
    · exact ⟨⟨w, hw, by simp [nbrs]⟩, fun h => by have := hW _ h; simp at this⟩
    · exact ⟨⟨n, hn, by simp [nbrs]⟩, fun h => by have := hN _ h; simp at this⟩
    · exact ⟨⟨s, hs, by simp [nbrs]⟩, fun h => by have := hS _ h; simp at this⟩
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega

theorem minSitePerim_holds : minSitePerim 4 = 4 := by
  have hmem : 4 ∈ {b : ℕ | ∃ P : Finset (ℤ × ℤ),
      AdmissibleHoleFree P ∧ edgePerim P = 4 ∧ sitePerim P = b} :=
    ⟨{(0, 0)}, admissible_holds, by decide, by decide⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  obtain ⟨P, hP, -, hb⟩ := Nat.sInf_mem ⟨4, hmem⟩
  have hne : P.Nonempty := by
    obtain ⟨⟨c, hc⟩⟩ := hP.1.nonempty
    exact ⟨c, hc⟩
  exact (four_le_sitePerim P hne).trans hb.le
theorem minSitePerim_fails : minSitePerim 4 ≠ 3 := by rw [minSitePerim_holds]; decide

/-! ## Computable real numbers -/

theorem isComputableReal_holds : IsComputableReal 1 := by
  refine ⟨fun k => k + 1, fun _ => 0, Computable.succ, Computable.const 0, fun k => ?_⟩
  have h : ((k : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero, div_self h, sub_self, abs_zero]
  positivity

/-- The computable real numbers form a countable set. -/
theorem countable_isComputableReal : {x : ℝ | IsComputableReal x}.Countable := by
  have hc : {f : ℕ → ℕ | Computable f}.Countable := by
    have hr : (Set.range fun (c : Nat.Partrec.Code) => c.eval).Countable := Set.countable_range _
    refine (hr.preimage_of_injOn (f := fun f : ℕ → ℕ => (f : ℕ →. ℕ)) ?_).mono ?_
    · intro f _ g _ h
      funext n
      exact Part.some_injective (congrFun h n)
    · intro f hf
      exact Nat.Partrec.Code.exists_code.1 (Partrec.nat_iff.1 hf)
  have hx : ∀ x : {x : ℝ | IsComputableReal x}, ∃ q : (ℕ → ℕ) × (ℕ → ℕ),
      q ∈ {f : ℕ → ℕ | Computable f} ×ˢ {f : ℕ → ℕ | Computable f} ∧
      ∀ k : ℕ, |(x : ℝ) - ((q.1 k : ℝ) - (q.2 k : ℝ)) / ((k : ℝ) + 1)| ≤ 1 / ((k : ℝ) + 1) := by
    rintro ⟨x, f, g, hf, hg, h⟩
    exact ⟨(f, g), ⟨hf, hg⟩, h⟩
  choose q hq hk using hx
  have := (hc.prod hc).to_subtype
  rw [← Set.countable_coe_iff]
  refine Function.Injective.countable (f := fun x =>
    (⟨q x, hq x⟩ : ({f : ℕ → ℕ | Computable f} ×ˢ {f : ℕ → ℕ | Computable f} : Set _))) ?_
  intro x y hxy
  have he : q x = q y := congrArg Subtype.val hxy
  apply Subtype.ext
  by_contra hne
  obtain ⟨k, hkk⟩ := exists_nat_one_div_lt (half_pos (abs_pos.2 (sub_ne_zero.2 hne)))
  have h1 := hk x k
  have h2 := hk y k
  rw [← he] at h2
  have h3 := abs_sub_le (x : ℝ) (((q x).1 k - (q x).2 k) / ((k : ℝ) + 1)) y
  rw [abs_sub_comm (((q x).1 k - (q x).2 k) / ((k : ℝ) + 1)) (y : ℝ)] at h3
  linarith

theorem exists_not_isComputableReal : ∃ x : ℝ, ¬ IsComputableReal x := by
  by_contra h
  push Not at h
  exact Set.not_countable_univ (α := ℝ) (countable_isComputableReal.mono fun x _ => h x)

/-- Some real number that is not computable. -/
noncomputable def uncomputableReal : ℝ := Classical.choose exists_not_isComputableReal
theorem isComputableReal_fails : ¬ IsComputableReal uncomputableReal :=
  Classical.choose_spec exists_not_isComputableReal

/-! ## Polygons, rectangles and packings -/

open Set

/-- Two crossing diagonals of a square and two of its sides. -/
def bowtie : Polygon (ℝ × ℝ) 4 := ⟨![(0, 0), (1, 1), (1, 0), (0, 1)]⟩

theorem isSimplePolygon_holds : IsSimplePolygon (square 1) := square_isSimple one_pos
/-- The sides from `(0, 0)` to `(1, 1)` and from `(1, 0)` to `(0, 1)` cross. -/
theorem isSimplePolygon_fails : ¬ IsSimplePolygon bowtie := by
  rintro ⟨-, -, -, h⟩
  have h02 := h 0 2 (by decide) (by decide) (by decide)
  rw [Polygon.edgeSet, Polygon.edgeSet, affineSegment_eq_segment, affineSegment_eq_segment,
    rot0, rot2] at h02
  have hd := Set.disjoint_left.1 h02
  refine @hd ((1 / 2 : ℝ), (1 / 2 : ℝ)) ?_ ?_
  · show _ ∈ segment ℝ ((0 : ℝ), (0 : ℝ)) (1, 1)
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩
  · show _ ∈ segment ℝ ((1 : ℝ), (0 : ℝ)) (0, 1)
    exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext <;> norm_num⟩

theorem polygonDisk_holds : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ polygonDisk (square 1) :=
  square_subset_disk one_pos (by constructor <;> constructor <;> norm_num)
/-- A point outside the square is not in its disk. -/
theorem polygonDisk_fails : ¬ ((2, 0) : ℝ × ℝ) ∈ polygonDisk (square 1) := by
  intro h
  have hb : (square 1).boundary ℝ ⊆ Metric.closedBall ((1 / 2, 1 / 2) : ℝ × ℝ) (1 / 2) := by
    rintro ⟨x, y⟩ hxy
    rw [← closedBall_prod_same, Real.closedBall_eq_Icc]
    rcases (mem_boundary_square one_pos x y).1 hxy with
      ⟨⟨h1, h2⟩, rfl⟩ | ⟨rfl, h1, h2⟩ | ⟨⟨h1, h2⟩, rfl⟩ | ⟨rfl, h1, h2⟩ <;>
    constructor <;> constructor <;> dsimp only <;> linarith
  have h2 := polygonDisk_subset_closedBall _ _ _ hb h
  rw [← closedBall_prod_same, Real.closedBall_eq_Icc] at h2
  have h3 := h2.1.2
  norm_num at h3

/-- A right triangle whose slanted side has length one in the maximum norm. -/
def triangle : Polygon (ℝ × ℝ) 3 := ⟨![(0, 0), (1, 0), (0, 1)]⟩

theorem polygonLength_holds : polygonLength triangle = 3 := by
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have v0 : triangle 0 = (0, 0) := rfl
  have v1 : triangle 1 = (1, 0) := rfl
  have v2 : triangle 2 = (0, 1) := rfl
  rw [polygonLength, Fin.sum_univ_three, r0, r1, r2, v0, v1, v2]
  norm_num
theorem polygonLength_fails : polygonLength triangle ≠ 4 := by
  rw [polygonLength_holds]; norm_num

theorem markedRectangle_holds : ∃ R : MarkedRectangle, R.x₁ - R.x₀ = 2 ∧ R.free = true :=
  ⟨box 2 1 two_pos one_pos true true, sub_zero _, rfl⟩
/-- No marked rectangle is degenerate. -/
theorem markedRectangle_fails : ¬ ∃ R : MarkedRectangle, R.x₀ = R.x₁ :=
  fun ⟨R, h⟩ => R.hx.ne h
theorem carrier_holds :
    ((2, 1) : ℝ × ℝ) ∈ MarkedRectangle.carrier (box 2 1 two_pos one_pos true true) :=
  ⟨⟨two_pos.le, le_rfl⟩, one_pos.le, le_rfl⟩
theorem carrier_fails :
    ¬ ((1, 2) : ℝ × ℝ) ∈ MarkedRectangle.carrier (box 2 1 two_pos one_pos true true) :=
  fun h => absurd h.2.2 (by simp [box])
theorem inner_holds :
    ((1, 1 / 2) : ℝ × ℝ) ∈ MarkedRectangle.inner (box 2 1 two_pos one_pos true true) := by
  constructor <;> constructor <;> norm_num [box]
theorem inner_fails : ¬ ((2, 1) : ℝ × ℝ) ∈ MarkedRectangle.inner (box 2 1 two_pos one_pos true true) :=
  fun h => lt_irrefl _ h.1.2
theorem rect_area_holds : MarkedRectangle.area (box 2 1 two_pos one_pos true true) = 2 := by
  norm_num [box, MarkedRectangle.area]
theorem rect_area_fails : MarkedRectangle.area (box 2 1 two_pos one_pos true true) ≠ 3 := by
  norm_num [box, MarkedRectangle.area]
/-- With the vertical axis selected, the width of `[0, 2] × [0, 1]` is `2`. -/
theorem width_holds : MarkedRectangle.width (box 2 1 two_pos one_pos true true) = 2 := by
  norm_num [box, MarkedRectangle.width]
/-- With the horizontal axis selected, the width of `[0, 2] × [0, 1]` is not `2`. -/
theorem width_fails : MarkedRectangle.width (box 2 1 two_pos one_pos false true) ≠ 2 := by
  norm_num [box, MarkedRectangle.width]
/-- With the vertical axis selected, the lower side is an end. -/
theorem hasEndIn_holds :
    MarkedRectangle.HasEndIn (box 2 1 two_pos one_pos true true) (Icc 0 2 ×ˢ {0}) := by
  rw [MarkedRectangle.HasEndIn, ite_eq_left (by rfl)]
  exact Or.inl subset_rfl
/-- With the horizontal axis selected, the lower side is not an end. -/
theorem hasEndIn_fails :
    ¬ MarkedRectangle.HasEndIn (box 2 1 two_pos one_pos false true) (Icc 0 2 ×ˢ {0}) := by
  rw [MarkedRectangle.HasEndIn, ite_eq_right (by simp [box])]
  rintro (h | h)
  · have := (h (show ((0, 1) : ℝ × ℝ) ∈ _ from ⟨rfl, one_pos.le, le_rfl⟩)).2
    exact one_ne_zero this
  · have := (h (show ((2, 1) : ℝ × ℝ) ∈ _ from ⟨rfl, one_pos.le, le_rfl⟩)).2
    exact one_ne_zero this

theorem packing_holds : Nonempty (Packing 4 1) := ⟨squarePacking 1 one_pos true⟩
/-- No polygon has two sides. -/
theorem packing_fails : ¬ Nonempty (Packing 2 1) := fun ⟨Q⟩ => absurd Q.simple.1 (by norm_num)

theorem packing_area_holds : Packing.area (squarePacking 2 two_pos true) = 4 := by
  rw [area_squarePacking]; norm_num
theorem packing_area_fails : Packing.area (squarePacking 2 two_pos true) ≠ 2 := by
  rw [area_squarePacking]; norm_num

/-- A paid rectangle counts with its width. -/
theorem paidWidth_holds : Packing.paidWidth (squarePacking 2 two_pos false) = 2 := by
  simp [Packing.paidWidth, squarePacking, box, MarkedRectangle.width]
/-- A free rectangle does not count. -/
theorem paidWidth_fails : Packing.paidWidth (squarePacking 2 two_pos true) ≠ 2 := by
  rw [paidWidth_free]; norm_num

/-- Here `L = 8` and `W = 2`. -/
theorem cost_holds : Packing.cost (squarePacking 2 two_pos false) = 17 := by
  rw [Packing.cost, paidWidth_holds]
  show 2 * polygonLength (square 2) + 2 / 2 = 17
  rw [polygonLength_square two_pos]; norm_num
/-- Here `L = 8` and `W = 0`. -/
theorem cost_fails : Packing.cost (squarePacking 2 two_pos true) ≠ 17 := by
  rw [cost_free]; norm_num

theorem feasibleAreasBounded_holds : (1 / 64 : ℝ) ∈ feasibleAreasBounded 4 :=
  ⟨4, 1, squarePacking (1 / 8) (by norm_num) true, le_rfl, by norm_num,
    by rw [cost_free]; norm_num, by rw [area_squarePacking]; norm_num⟩
/-- A polygon has at least three sides. -/
theorem feasibleAreasBounded_fails : ¬ (1 / 64 : ℝ) ∈ feasibleAreasBounded 2 := by
  rintro ⟨n, k, Q, hn, -⟩
  exact absurd (Q.simple.1.trans hn) (by norm_num)
theorem feasibleAreas_holds : (1 / 64 : ℝ) ∈ feasibleAreas :=
  feasibleAreasBounded_subset 4 feasibleAreasBounded_holds
theorem feasibleAreas_fails : ¬ (2 : ℝ) ∈ feasibleAreas := by
  rintro ⟨n, k, Q, hQ, h⟩
  have := Q.area_le_one hQ
  linarith

theorem continuumPackingSup_holds : (1 / 64 : ℝ) ≤ continuumPackingSup :=
  le_csSup bddAbove_feasibleAreas feasibleAreas_holds
theorem continuumPackingSup_fails : continuumPackingSup ≠ 0 :=
  (lt_of_lt_of_le (by norm_num) continuumPackingSup_holds).ne'
theorem continuumPackingSupBounded_holds : (1 / 64 : ℝ) ≤ continuumPackingSupBounded 4 :=
  le_csSup (bddAbove_feasibleAreas.mono (feasibleAreasBounded_subset 4)) feasibleAreasBounded_holds
theorem continuumPackingSupBounded_fails : continuumPackingSupBounded 4 ≠ 0 :=
  (lt_of_lt_of_le (by norm_num) continuumPackingSupBounded_holds).ne'

/-! ## The hypotheses can be met -/

/-- There are an admissible set of cells, a packing of positive area, an integer `n ≥ 1000` and an
integer `m ≥ 4`, as the parts of the main theorem ask. -/
theorem polyomino_min_site_perimeter_limit_and_bounds_nonvacuous :
    (∃ P : Finset (ℤ × ℤ), AdmissibleHoleFree P) ∧
    (∃ (n k : ℕ) (Q : Packing n k), 0 < Q.area) ∧ (∃ n : ℕ, 1000 ≤ n) ∧ ∃ m : ℕ, 4 ≤ m :=
  ⟨⟨_, admissible_holds⟩,
    ⟨4, 1, squarePacking 1 one_pos true, by rw [area_squarePacking]; norm_num⟩,
    ⟨1000, le_rfl⟩, ⟨4, le_rfl⟩⟩

/-- There are an admissible set of cells and an even number `p ≥ 4`. -/
theorem min_site_perimeter_attained_nonvacuous :
    (∃ P : Finset (ℤ × ℤ), AdmissibleHoleFree P) ∧ ∃ p : ℕ, Even p ∧ 4 ≤ p :=
  ⟨⟨_, admissible_holds⟩, 4, by decide, le_rfl⟩

/-- There is an integer `m ≥ 4`, as the second part of `packing_suprema_well_defined` asks. -/
theorem packing_suprema_well_defined_nonvacuous : ∃ m : ℕ, ∃ _ : 4 ≤ m, True :=
  ⟨4, le_rfl, trivial⟩

end SquareRootLimitPolyominoSitePerimeter.Sanity
