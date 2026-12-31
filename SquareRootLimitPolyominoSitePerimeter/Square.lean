/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Scaling

/-!
# The square filled by one rectangle

The simplest packing. It shows that `S` is positive, and the tests of the definitions use it.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Set

/-- The square `[0, s] × [0, s]` as a polygon with four vertices. -/
def square (s : ℝ) : Polygon (ℝ × ℝ) 4 := ⟨![(0, 0), (s, 0), (s, s), (0, s)]⟩

theorem rot0 : finRotate 4 0 = 1 := by decide
theorem rot1 : finRotate 4 1 = 2 := by decide
theorem rot2 : finRotate 4 2 = 3 := by decide
theorem rot3 : finRotate 4 3 = 0 := by decide

theorem segment_horizontal (a b c : ℝ) : segment ℝ (a, c) (b, c) = uIcc a b ×ˢ {c} := by
  rw [← Prod.image_mk_segment_left, segment_eq_uIcc]
  ext ⟨x, y⟩
  simp only [mem_image, Prod.mk.injEq, mem_prod, mem_singleton_iff]
  exact ⟨fun ⟨t, ht, h1, h2⟩ => ⟨h1 ▸ ht, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨x, h1, rfl, h2.symm⟩⟩

theorem segment_vertical (a b c : ℝ) : segment ℝ (c, a) (c, b) = {c} ×ˢ uIcc a b := by
  rw [← Prod.image_mk_segment_right, segment_eq_uIcc]
  ext ⟨x, y⟩
  simp only [mem_image, Prod.mk.injEq, mem_prod, mem_singleton_iff]
  exact ⟨fun ⟨t, ht, h1, h2⟩ => ⟨h1.symm, h2 ▸ ht⟩, fun ⟨h1, h2⟩ => ⟨y, h2, h1.symm, rfl⟩⟩

theorem edge0 {s : ℝ} (hs : 0 < s) : (square s).edgeSet ℝ 0 = Icc 0 s ×ˢ {0} := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, rot0]
  exact (segment_horizontal 0 s 0).trans (by rw [uIcc_of_le hs.le])
theorem edge1 {s : ℝ} (hs : 0 < s) : (square s).edgeSet ℝ 1 = {s} ×ˢ Icc 0 s := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, rot1]
  exact (segment_vertical 0 s s).trans (by rw [uIcc_of_le hs.le])
theorem edge2 {s : ℝ} (hs : 0 < s) : (square s).edgeSet ℝ 2 = Icc 0 s ×ˢ {s} := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, rot2]
  exact (segment_horizontal s 0 s).trans (by rw [uIcc_of_ge hs.le])
theorem edge3 {s : ℝ} (hs : 0 < s) : (square s).edgeSet ℝ 3 = {0} ×ˢ Icc 0 s := by
  rw [Polygon.edgeSet, affineSegment_eq_segment, rot3]
  exact (segment_vertical s 0 0).trans (by rw [uIcc_of_ge hs.le])

theorem mem_boundary_square {s : ℝ} (hs : 0 < s) (x y : ℝ) : (x, y) ∈ (square s).boundary ℝ ↔
    ((0 ≤ x ∧ x ≤ s) ∧ y = 0) ∨ (x = s ∧ 0 ≤ y ∧ y ≤ s) ∨ ((0 ≤ x ∧ x ≤ s) ∧ y = s) ∨
      (x = 0 ∧ 0 ≤ y ∧ y ≤ s) := by
  rw [Polygon.boundary, mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (by simpa using (edge0 hs).subset hi)
    · exact Or.inr (Or.inl (by simpa using (edge1 hs).subset hi))
    · exact Or.inr (Or.inr (Or.inl (by simpa using (edge2 hs).subset hi)))
    · exact Or.inr (Or.inr (Or.inr (by simpa using (edge3 hs).subset hi)))
  · rintro (h | h | h | h)
    · exact ⟨0, (edge0 hs).superset (by simpa using h)⟩
    · exact ⟨1, (edge1 hs).superset (by simpa using h)⟩
    · exact ⟨2, (edge2 hs).superset (by simpa using h)⟩
    · exact ⟨3, (edge3 hs).superset (by simpa using h)⟩

theorem square_isSimple {s : ℝ} (hs : 0 < s) : IsSimplePolygon (square s) := by
  have hs' := hs.ne'
  have v0 : square s 0 = (0, 0) := rfl
  have v1 : square s 1 = (s, 0) := rfl
  have v2 : square s 2 = (s, s) := rfl
  have v3 : square s 3 = (0, s) := rfl
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · show square s 0 ≠ square s (finRotate 4 0)
      rw [rot0, v0, v1]; simp [hs'.symm]
    · show square s 1 ≠ square s (finRotate 4 1)
      rw [rot1, v1, v2]; simp [hs'.symm]
    · show square s 2 ≠ square s (finRotate 4 2)
      rw [rot2, v2, v3]; simp [hs']
    · show square s 3 ≠ square s (finRotate 4 3)
      rw [rot3, v3, v0]; simp [hs']
  · intro i
    fin_cases i
    · show (square s).edgeSet ℝ 0 ∩ (square s).edgeSet ℝ (finRotate 4 0) = {square s (finRotate 4 0)}
      rw [rot0, v1, edge0 hs, edge1 hs]
      ext ⟨x, y⟩
      simp only [mem_inter_iff, mem_prod, mem_Icc, mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨-, h⟩, h', -⟩; exact ⟨h', h⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨⟨hs.le, le_rfl⟩, rfl⟩, rfl, le_rfl, hs.le⟩
    · show (square s).edgeSet ℝ 1 ∩ (square s).edgeSet ℝ (finRotate 4 1) = {square s (finRotate 4 1)}
      rw [rot1, v2, edge1 hs, edge2 hs]
      ext ⟨x, y⟩
      simp only [mem_inter_iff, mem_prod, mem_Icc, mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h, -⟩, -, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, hs.le, le_rfl⟩, ⟨hs.le, le_rfl⟩, rfl⟩
    · show (square s).edgeSet ℝ 2 ∩ (square s).edgeSet ℝ (finRotate 4 2) = {square s (finRotate 4 2)}
      rw [rot2, v3, edge2 hs, edge3 hs]
      ext ⟨x, y⟩
      simp only [mem_inter_iff, mem_prod, mem_Icc, mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨-, h⟩, h', -⟩; exact ⟨h', h⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨⟨le_rfl, hs.le⟩, rfl⟩, rfl, hs.le, le_rfl⟩
    · show (square s).edgeSet ℝ 3 ∩ (square s).edgeSet ℝ (finRotate 4 3) = {square s (finRotate 4 3)}
      rw [rot3, v0, edge3 hs, edge0 hs]
      ext ⟨x, y⟩
      simp only [mem_inter_iff, mem_prod, mem_Icc, mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h, -⟩, -, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, le_rfl, hs.le⟩, ⟨le_rfl, hs.le⟩, rfl⟩
  · have h02 : Disjoint ((square s).edgeSet ℝ 0) ((square s).edgeSet ℝ 2) := by
      rw [edge0 hs, edge2 hs, disjoint_left]
      rintro ⟨x, y⟩ ⟨-, h⟩ ⟨-, h'⟩
      exact hs' (h'.symm.trans h)
    have h13 : Disjoint ((square s).edgeSet ℝ 1) ((square s).edgeSet ℝ 3) := by
      rw [edge1 hs, edge3 hs, disjoint_left]
      rintro ⟨x, y⟩ ⟨h, -⟩ ⟨h', -⟩
      exact hs' (h.symm.trans h')
    intro i j h1 h2 h3
    have hij : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by
      revert i j; decide
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h02, h02.symm, h13, h13.symm]

/-- The disk of the square contains the whole closed square. -/
theorem square_subset_disk {s : ℝ} (hs : 0 < s) :
    Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) s ⊆ polygonDisk (square s) := by
  rintro ⟨x, y⟩ ⟨⟨hx0, hxs⟩, hy0, hys⟩
  by_cases hb : (x, y) ∈ (square s).boundary ℝ
  · exact Or.inl hb
  refine Or.inr ⟨hb, ?_⟩
  have hxy := (mem_boundary_square hs x y).not.1 hb
  push Not at hxy
  obtain ⟨h1, h2, h3, h4⟩ := hxy
  dsimp only at hx0 hxs hy0 hys
  have hx0' : 0 < x := lt_of_le_of_ne hx0 fun h => absurd hys (not_le.2 (h4 h.symm hy0))
  have hxs' : x < s := lt_of_le_of_ne hxs fun h => absurd hys (not_le.2 (h2 h hy0))
  have hy0' : 0 < y := lt_of_le_of_ne hy0 fun h => h1 ⟨hx0, hxs⟩ h.symm
  have hys' : y < s := lt_of_le_of_ne hys fun h => h3 ⟨hx0, hxs⟩ h
  have hbdd : Bornology.IsBounded (Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) s) :=
    (Metric.isBounded_Icc 0 s).prod (Metric.isBounded_Icc 0 s)
  refine hbdd.subset (Subset.trans ?_ (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  refine IsPreconnected.subset_left_of_subset_union (v := (Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) s)ᶜ)
    (isOpen_Ioo.prod isOpen_Ioo) (isClosed_Icc.prod isClosed_Icc).isOpen_compl ?_ ?_ ?_
    isPreconnected_connectedComponentIn
  · exact disjoint_left.2 fun z hz hz' => hz' ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  · rintro ⟨a, b⟩ hab
    have hc := (mem_boundary_square hs a b).not.1 (connectedComponentIn_subset _ _ hab)
    by_cases hin : (a, b) ∈ Icc (0 : ℝ) s ×ˢ Icc (0 : ℝ) s
    · left
      obtain ⟨⟨ha0, has⟩, hb0, hbs⟩ := hin
      dsimp only at ha0 has hb0 hbs
      push Not at hc
      obtain ⟨h1, h2, h3, h4⟩ := hc
      exact ⟨⟨lt_of_le_of_ne ha0 fun h => absurd hbs (not_le.2 (h4 h.symm hb0)),
        lt_of_le_of_ne has fun h => absurd hbs (not_le.2 (h2 h hb0))⟩,
        lt_of_le_of_ne hb0 fun h => h1 ⟨ha0, has⟩ h.symm,
        lt_of_le_of_ne hbs fun h => h3 ⟨ha0, has⟩ h⟩
    · exact Or.inr hin
  · exact ⟨(x, y), mem_connectedComponentIn hb, ⟨hx0', hxs'⟩, hy0', hys'⟩

theorem polygonLength_square {s : ℝ} (hs : 0 < s) : polygonLength (square s) = 4 * s := by
  have v0 : square s 0 = (0, 0) := rfl
  have v1 : square s 1 = (s, 0) := rfl
  have v2 : square s 2 = (s, s) := rfl
  have v3 : square s 3 = (0, s) := rfl
  rw [polygonLength, Fin.sum_univ_four, rot0, rot1, rot2, rot3, v0, v1, v2, v3]
  simp only [sub_zero, zero_sub, sub_self, abs_neg, abs_zero, abs_of_pos hs, max_eq_left hs.le,
    max_eq_right hs.le]
  ring

/-- The rectangle `[0, a] × [0, b]` with the given marks. -/
def box (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (vertical free : Bool) : MarkedRectangle :=
  ⟨0, a, 0, b, ha, hb, vertical, free⟩

/-- The square of side `s` filled by one rectangle, which is free or paid. -/
def squarePacking (s : ℝ) (hs : 0 < s) (free : Bool) : Packing 4 1 where
  polygon := square s
  rect _ := box s s hs hs true free
  simple := square_isSimple hs
  inside _ := square_subset_disk hs
  disjoint i j h := absurd (Subsingleton.elim i j) h
  freeEnd _ _ := by
    rw [MarkedRectangle.HasEndIn, ite_eq_left (by rfl)]
    left
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact (mem_boundary_square hs x y).2 (Or.inl ⟨hx, hy⟩)

theorem area_squarePacking (s : ℝ) (hs : 0 < s) (free : Bool) :
    (squarePacking s hs free).area = s ^ 2 := by
  simp only [Packing.area, squarePacking, box, MarkedRectangle.area, Finset.univ_unique,
    Finset.sum_singleton, sub_zero, pow_two]
theorem paidWidth_free (s : ℝ) (hs : 0 < s) : (squarePacking s hs true).paidWidth = 0 := by
  simp [Packing.paidWidth, squarePacking, box]
theorem cost_free (s : ℝ) (hs : 0 < s) : (squarePacking s hs true).cost = 8 * s := by
  rw [Packing.cost, paidWidth_free]
  show 2 * polygonLength (square s) + 0 / 2 = 8 * s
  rw [polygonLength_square hs]; ring
theorem continuumPackingSup_pos : 0 < continuumPackingSup := by
  have h := (squarePacking 1 one_pos true).area_le_sup_mul_sq
  rw [area_squarePacking, cost_free] at h
  norm_num at h
  linarith

theorem one_div_64_mem_bounded {m : ℕ} (hm : 4 ≤ m) : (1 / 64 : ℝ) ∈ feasibleAreasBounded m :=
  ⟨4, 1, squarePacking (1 / 8) (by norm_num) true, hm, by omega,
    by rw [cost_free]; norm_num, by rw [area_squarePacking]; norm_num⟩

/-- `S` and `S_m` are least upper bounds of nonempty sets. -/
theorem suprema_well_defined :
    (feasibleAreas.Nonempty ∧ IsLUB feasibleAreas continuumPackingSup) ∧
    ∀ m : ℕ, 4 ≤ m → (feasibleAreasBounded m).Nonempty ∧
      IsLUB (feasibleAreasBounded m) (continuumPackingSupBounded m) := by
  have hne : feasibleAreas.Nonempty :=
    ⟨_, feasibleAreasBounded_subset 4 (one_div_64_mem_bounded le_rfl)⟩
  refine ⟨⟨hne, isLUB_csSup hne bddAbove_feasibleAreas⟩, fun m hm => ?_⟩
  have hm' : (feasibleAreasBounded m).Nonempty := ⟨_, one_div_64_mem_bounded hm⟩
  exact ⟨hm', isLUB_csSup hm' (bddAbove_feasibleAreas.mono (feasibleAreasBounded_subset m))⟩

theorem supBounded_le_sup {m : ℕ} (hm : 4 ≤ m) :
    continuumPackingSupBounded m ≤ continuumPackingSup :=
  csSup_le_csSup bddAbove_feasibleAreas ⟨_, one_div_64_mem_bounded hm⟩
    (feasibleAreasBounded_subset m)

end SquareRootLimitPolyominoSitePerimeter
