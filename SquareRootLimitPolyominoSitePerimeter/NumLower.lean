/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Square
public import SquareRootLimitPolyominoSitePerimeter.Scaling
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# The lower bound `1 / 39` for `S`

The square `|x| + |y| ≤ 9` clipped by `|x| ≤ 8` and `y ≤ 7` has seven sides and length `36`. It is filled
up to an area `14 / N` by vertical strips of width `1 / N`, free for `|x| ≤ 2` and paid elsewhere.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Num

open Set

/-- If the frontier of a bounded open set `U` lies on the boundary of `K`, then the closure of `U` lies in the
closed disk of `K`. -/
theorem closure_subset_disk {n : ℕ} {K : Polygon (ℝ × ℝ) n} {U : Set (ℝ × ℝ)} (ho : IsOpen U)
    (hb : Bornology.IsBounded U) (hf : frontier U ⊆ K.boundary ℝ) : closure U ⊆ polygonDisk K := by
  intro x hx
  by_cases hxK : x ∈ K.boundary ℝ
  · exact Or.inl hxK
  have hxU : x ∈ U := by
    by_contra hxU
    exact hxK (hf (by rw [ho.frontier_eq]; exact ⟨hx, hxU⟩))
  refine Or.inr ⟨hxK, hb.subset ?_⟩
  refine IsPreconnected.subset_left_of_subset_union (v := (closure U)ᶜ) ho isClosed_closure.isOpen_compl
    (disjoint_left.2 fun z hz hz' => hz' (subset_closure hz)) (fun z hz => ?_)
    ⟨x, mem_connectedComponentIn hxK, hxU⟩ isPreconnected_connectedComponentIn
  by_cases hzU : z ∈ U
  · exact Or.inl hzU
  · refine Or.inr fun hzc => connectedComponentIn_subset _ _ hz (hf ?_)
    rw [ho.frontier_eq]; exact ⟨hzc, hzU⟩

theorem carrier_subset_closure_inner (R : MarkedRectangle) : R.carrier ⊆ closure R.inner := by
  rw [MarkedRectangle.inner, closure_prod_eq, closure_Ioo R.hx.ne, closure_Ioo R.hy.ne]
  exact Subset.rfl

/-- The numbering of the rectangles is irrelevant. -/
theorem exists_packing_of_fintype {n : ℕ} {ι : Type*} [Fintype ι] (K : Polygon (ℝ × ℝ) n)
    (hK : IsSimplePolygon K) (rect : ι → MarkedRectangle)
    (inside : ∀ i, (rect i).carrier ⊆ polygonDisk K)
    (disjoint : ∀ i j, i ≠ j → Disjoint (rect i).inner (rect j).inner)
    (freeEnd : ∀ i, (rect i).free = true → (rect i).HasEndIn (K.boundary ℝ)) :
    ∃ Q : Packing n (Fintype.card ι), Q.area = ∑ i, (rect i).area ∧ Q.cost = 2 * polygonLength K +
      (∑ i, if (rect i).free then 0 else (rect i).width) / 2 := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨K, fun i => rect (e i), hK, fun i => inside _,
    fun i j hij => disjoint _ _ fun h => hij (e.injective h), fun i => freeEnd _⟩, ?_, ?_⟩
  · exact Equiv.sum_comp e fun i => (rect i).area
  · show 2 * polygonLength K + (∑ i, if (rect (e i)).free then 0 else (rect (e i)).width) / 2 = _
    rw [Equiv.sum_comp e fun i => if (rect i).free then 0 else (rect i).width]

/-! ### The heptagon -/

/-- The clipped square. -/
def hept : Polygon (ℝ × ℝ) 7 := ⟨![(2, 7), (-2, 7), (-8, 1), (-8, -1), (0, -9), (8, -1), (8, 1)]⟩

/-- The equation and the two inequalities of each side. -/
def heptSide (i : Fin 7) (x y : ℝ) : Prop :=
  match i with
  | 0 => y = 7 ∧ -2 ≤ x ∧ x ≤ 2
  | 1 => y = x + 9 ∧ -8 ≤ x ∧ x ≤ -2
  | 2 => x = -8 ∧ -1 ≤ y ∧ y ≤ 1
  | 3 => y = -x - 9 ∧ -8 ≤ x ∧ x ≤ 0
  | 4 => y = x - 9 ∧ 0 ≤ x ∧ x ≤ 8
  | 5 => x = 8 ∧ -1 ≤ y ∧ y ≤ 1
  | 6 => y = 9 - x ∧ 2 ≤ x ∧ x ≤ 8

theorem mem_seg (a b c d x y : ℝ) : (x, y) ∈ segment ℝ (a, b) (c, d) ↔
    ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ x = a + t * (c - a) ∧ y = b + t * (d - b) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩
  · rintro ⟨t, ht, h1, h2⟩
    exact ⟨t, ht, Prod.ext h1.symm h2.symm⟩

theorem r0 : finRotate 7 0 = 1 := by decide
theorem r1 : finRotate 7 1 = 2 := by decide
theorem r2 : finRotate 7 2 = 3 := by decide
theorem r3 : finRotate 7 3 = 4 := by decide
theorem r4 : finRotate 7 4 = 5 := by decide
theorem r5 : finRotate 7 5 = 6 := by decide
theorem r6 : finRotate 7 6 = 0 := by decide

theorem mem_hept_side (i : Fin 7) (x y : ℝ) : (x, y) ∈ hept.edgeSet ℝ i ↔ heptSide i x y := by
  rw [Polygon.edgeSet, affineSegment_eq_segment]
  match i with
  | 0 =>
    rw [r0]; refine (mem_seg 2 7 (-2) 7 x y).trans ⟨?_, ?_⟩
    · rintro ⟨t, ⟨h0, h1⟩, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩; refine ⟨(2 - x) / 4, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  | 1 =>
    rw [r1]; refine (mem_seg (-2) 7 (-8) 1 x y).trans ⟨?_, ?_⟩
    · rintro ⟨t, ⟨h0, h1⟩, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩; refine ⟨(-2 - x) / 6, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  | 2 =>
    rw [r2]; refine (mem_seg (-8) 1 (-8) (-1) x y).trans ⟨?_, ?_⟩
    · rintro ⟨t, ⟨h0, h1⟩, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩; refine ⟨(1 - y) / 2, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  | 3 =>
    rw [r3]; refine (mem_seg (-8) (-1) 0 (-9) x y).trans ⟨?_, ?_⟩
    · rintro ⟨t, ⟨h0, h1⟩, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩; refine ⟨(x + 8) / 8, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  | 4 =>
    rw [r4]; refine (mem_seg 0 (-9) 8 (-1) x y).trans ⟨?_, ?_⟩
    · rintro ⟨t, ⟨h0, h1⟩, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩; refine ⟨x / 8, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  | 5 =>
    rw [r5]; refine (mem_seg 8 (-1) 8 1 x y).trans ⟨?_, ?_⟩
    · rintro ⟨t, ⟨h0, h1⟩, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩; refine ⟨(y + 1) / 2, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  | 6 =>
    rw [r6]; refine (mem_seg 8 1 2 7 x y).trans ⟨?_, ?_⟩
    · rintro ⟨t, ⟨h0, h1⟩, h2, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩; refine ⟨(8 - x) / 6, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem hept_inter (i j : Fin 7) (a b : ℝ)
    (h : ∀ x y, heptSide i x y → heptSide j x y → x = a ∧ y = b) (hi : heptSide i a b)
    (hj : heptSide j a b) : hept.edgeSet ℝ i ∩ hept.edgeSet ℝ j = {(a, b)} := by
  refine Subset.antisymm ?_ ?_
  · rintro ⟨x, y⟩ ⟨h1, h2⟩
    obtain ⟨rfl, rfl⟩ := h x y ((mem_hept_side i x y).1 h1) ((mem_hept_side j x y).1 h2)
    rfl
  · rintro _ rfl
    exact ⟨(mem_hept_side i a b).2 hi, (mem_hept_side j a b).2 hj⟩

theorem hept_isSimple : IsSimplePolygon hept := by
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · intro i
    match i with
    | 0 => rw [r0]; intro h; have := congrArg Prod.fst h; norm_num [hept] at this
    | 1 => rw [r1]; intro h; have := congrArg Prod.fst h; norm_num [hept] at this
    | 2 => rw [r2]; intro h; have := congrArg Prod.snd h; norm_num [hept] at this
    | 3 => rw [r3]; intro h; have := congrArg Prod.fst h; norm_num [hept] at this
    | 4 => rw [r4]; intro h; have := congrArg Prod.fst h; norm_num [hept] at this
    | 5 => rw [r5]; intro h; have := congrArg Prod.snd h; norm_num [hept] at this
    | 6 => rw [r6]; intro h; have := congrArg Prod.fst h; norm_num [hept] at this
  · intro i
    match i with
    | 0 =>
      rw [r0]; refine hept_inter 0 1 (-2) 7 ?_ ?_ ?_
      · rintro x y ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩; constructor <;> linarith
      all_goals simp only [heptSide]; norm_num
    | 1 =>
      rw [r1]; refine hept_inter 1 2 (-8) 1 ?_ ?_ ?_
      · rintro x y ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩; constructor <;> linarith
      all_goals simp only [heptSide]; norm_num
    | 2 =>
      rw [r2]; refine hept_inter 2 3 (-8) (-1) ?_ ?_ ?_
      · rintro x y ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩; constructor <;> linarith
      all_goals simp only [heptSide]; norm_num
    | 3 =>
      rw [r3]; refine hept_inter 3 4 0 (-9) ?_ ?_ ?_
      · rintro x y ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩; constructor <;> linarith
      all_goals simp only [heptSide]; norm_num
    | 4 =>
      rw [r4]; refine hept_inter 4 5 8 (-1) ?_ ?_ ?_
      · rintro x y ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩; constructor <;> linarith
      all_goals simp only [heptSide]; norm_num
    | 5 =>
      rw [r5]; refine hept_inter 5 6 8 1 ?_ ?_ ?_
      · rintro x y ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩; constructor <;> linarith
      all_goals simp only [heptSide]; norm_num
    | 6 =>
      rw [r6]; refine hept_inter 6 0 2 7 ?_ ?_ ?_
      · rintro x y ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩; constructor <;> linarith
      all_goals simp only [heptSide]; norm_num
  · have key : ∀ i j : Fin 7, i < j → j ≠ finRotate 7 i → i ≠ finRotate 7 j →
        Disjoint (hept.edgeSet ℝ i) (hept.edgeSet ℝ j) := by
      intro i j h1 h2 h3
      rw [disjoint_left]
      rintro ⟨x, y⟩ hx hy
      rw [mem_hept_side] at hx hy
      have hij : (i, j) ∈ [((0 : Fin 7), (2 : Fin 7)), (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5),
          (1, 6), (2, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 6)] := by
        clear hx hy; revert i j; decide
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hij
      rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;>
      · obtain ⟨a1, a2, a3⟩ := hx
        obtain ⟨b1, b2, b3⟩ := hy
        linarith
    intro i j h1 h2 h3
    rcases lt_or_gt_of_ne h1 with h | h
    · exact (key j i h h3 h2).symm
    · exact key i j h h2 h3

theorem polygonLength_hept : polygonLength hept = 36 := by
  have v0 : hept 0 = (2, 7) := rfl
  have v1 : hept 1 = (-2, 7) := rfl
  have v2 : hept 2 = (-8, 1) := rfl
  have v3 : hept 3 = (-8, -1) := rfl
  have v4 : hept 4 = (0, -9) := rfl
  have v5 : hept 5 = (8, -1) := rfl
  have v6 : hept 6 = (8, 1) := rfl
  rw [polygonLength, Fin.sum_univ_seven, r0, r1, r2, r3, r4, r5, r6, v0, v1, v2, v3, v4, v5, v6]
  norm_num [abs_of_pos, abs_of_neg]

/-- The open region bounded by the heptagon. -/
def heptInner : Set (ℝ × ℝ) := {z | z.2 < 7 ∧ z.2 - z.1 < 9 ∧ -8 < z.1 ∧ -z.1 - z.2 < 9 ∧
  z.1 - z.2 < 9 ∧ z.1 < 8 ∧ z.1 + z.2 < 9}

theorem closure_heptInner_subset : closure heptInner ⊆ polygonDisk hept := by
  have hcl : closure heptInner ⊆ {z | z.2 ≤ 7 ∧ z.2 - z.1 ≤ 9 ∧ -8 ≤ z.1 ∧ -z.1 - z.2 ≤ 9 ∧
      z.1 - z.2 ≤ 9 ∧ z.1 ≤ 8 ∧ z.1 + z.2 ≤ 9} := by
    refine closure_minimal (fun z h => ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.1.le,
      h.2.2.2.2.2.1.le, h.2.2.2.2.2.2.le⟩) ?_
    refine IsClosed.inter (isClosed_le (f := fun z : ℝ × ℝ => z.2) (g := fun z : ℝ × ℝ => 7)
      (by fun_prop) (by fun_prop)) ?_
    refine IsClosed.inter (isClosed_le (f := fun z : ℝ × ℝ => z.2 - z.1) (g := fun z : ℝ × ℝ => 9)
      (by fun_prop) (by fun_prop)) ?_
    refine IsClosed.inter (isClosed_le (f := fun z : ℝ × ℝ => -8) (g := fun z : ℝ × ℝ => z.1)
      (by fun_prop) (by fun_prop)) ?_
    refine IsClosed.inter (isClosed_le (f := fun z : ℝ × ℝ => -z.1 - z.2) (g := fun z : ℝ × ℝ => 9)
      (by fun_prop) (by fun_prop)) ?_
    refine IsClosed.inter (isClosed_le (f := fun z : ℝ × ℝ => z.1 - z.2) (g := fun z : ℝ × ℝ => 9)
      (by fun_prop) (by fun_prop)) ?_
    refine IsClosed.inter (isClosed_le (f := fun z : ℝ × ℝ => z.1) (g := fun z : ℝ × ℝ => 8)
      (by fun_prop) (by fun_prop)) ?_
    exact isClosed_le (f := fun z : ℝ × ℝ => z.1 + z.2) (g := fun z : ℝ × ℝ => 9)
      (by fun_prop) (by fun_prop)
  have ho : IsOpen heptInner := by
    refine IsOpen.inter (isOpen_lt (f := fun z : ℝ × ℝ => z.2) (g := fun z : ℝ × ℝ => 7)
      (by fun_prop) (by fun_prop)) ?_
    refine IsOpen.inter (isOpen_lt (f := fun z : ℝ × ℝ => z.2 - z.1) (g := fun z : ℝ × ℝ => 9)
      (by fun_prop) (by fun_prop)) ?_
    refine IsOpen.inter (isOpen_lt (f := fun z : ℝ × ℝ => -8) (g := fun z : ℝ × ℝ => z.1)
      (by fun_prop) (by fun_prop)) ?_
    refine IsOpen.inter (isOpen_lt (f := fun z : ℝ × ℝ => -z.1 - z.2) (g := fun z : ℝ × ℝ => 9)
      (by fun_prop) (by fun_prop)) ?_
    refine IsOpen.inter (isOpen_lt (f := fun z : ℝ × ℝ => z.1 - z.2) (g := fun z : ℝ × ℝ => 9)
      (by fun_prop) (by fun_prop)) ?_
    refine IsOpen.inter (isOpen_lt (f := fun z : ℝ × ℝ => z.1) (g := fun z : ℝ × ℝ => 8)
      (by fun_prop) (by fun_prop)) ?_
    exact isOpen_lt (f := fun z : ℝ × ℝ => z.1 + z.2) (g := fun z : ℝ × ℝ => 9)
      (by fun_prop) (by fun_prop)
  refine closure_subset_disk ho ?_ ?_
  · refine ((Metric.isBounded_Icc (-8 : ℝ) 8).prod (Metric.isBounded_Icc (-9 : ℝ) 7)).subset ?_
    rintro ⟨x, y⟩ ⟨h1, h2, h3, h4, h5, h6, h7⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    exact ⟨⟨h3.le, h6.le⟩, by show -9 ≤ y; linarith, h1.le⟩
  · rw [ho.frontier_eq]
    rintro ⟨x, y⟩ ⟨hz, hn⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hcl hz
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    have side : ∀ i, heptSide i x y → (x, y) ∈ hept.boundary ℝ := fun i hi =>
      mem_iUnion.2 ⟨i, (mem_hept_side i x y).2 hi⟩
    by_contra hcon
    refine hn ⟨lt_of_le_of_ne h1 fun h => hcon (side 0 ⟨h, ?_, ?_⟩),
      lt_of_le_of_ne h2 fun h => hcon (side 1 ⟨?_, ?_, ?_⟩),
      lt_of_le_of_ne h3 fun h => hcon (side 2 ⟨h.symm, ?_, ?_⟩),
      lt_of_le_of_ne h4 fun h => hcon (side 3 ⟨?_, ?_, ?_⟩),
      lt_of_le_of_ne h5 fun h => hcon (side 4 ⟨?_, ?_, ?_⟩),
      lt_of_le_of_ne h6 fun h => hcon (side 5 ⟨h, ?_, ?_⟩),
      lt_of_le_of_ne h7 fun h => hcon (side 6 ⟨?_, ?_, ?_⟩)⟩ <;> dsimp only at h <;> linarith

/-! ### The strips -/

/-- A vertical strip over `[a, b]` or, for `s = false`, over `[-b, -a]`. -/
def strip (s : Bool) (a b top : ℝ) (hab : a < b) (ht : b - 9 < top) (free : Bool) : MarkedRectangle where
  x₀ := if s then a else -b
  x₁ := if s then b else -a
  y₀ := b - 9
  y₁ := top
  hx := by cases s <;> simp [hab]
  hy := ht
  vertical := true
  free := free

theorem strip_mem {s : Bool} {a b top : ℝ} {hab : a < b} {ht : b - 9 < top} {free : Bool} {x y : ℝ}
    (h : (x, y) ∈ (strip s a b top hab ht free).inner) : (a < if s then x else -x) ∧
      (if s then x else -x) < b ∧ b - 9 < y ∧ y < top := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  cases s
  · simp only [strip, Bool.false_eq_true, ite_false] at h1 h2 ⊢
    exact ⟨by linarith, by linarith, h3, h4⟩
  · exact ⟨h1, h2, h3, h4⟩

theorem strip_inner_subset (s : Bool) (a b top : ℝ) (hab : a < b) (ht : b - 9 < top) (free : Bool)
    (ha : 0 ≤ a) (hb : b ≤ 8) (h7 : top ≤ 7) (h9 : top + b ≤ 9) :
    (strip s a b top hab ht free).inner ⊆ heptInner := by
  rintro ⟨x, y⟩ h
  obtain ⟨h1, h2, h3, h4⟩ := strip_mem h
  cases s
  · simp only [Bool.false_eq_true, ite_false] at h1 h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith
  · simp only [ite_true] at h1 h2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith

theorem sum_strip (c d N : ℝ) (M : ℕ) :
    ∑ i : Fin M, (c - d * (((i : ℕ) : ℝ) + 1) / N) / N = c * M / N - d * (M * (M + 1)) / (2 * N ^ 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (c - d * ((i : ℝ) + 1) / N) / N) M]
  by_cases hN : N = 0
  · simp [hN]
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem strips_bounded {N m : ℕ} (hN : 0 < N) (hm : 16 * N ≤ m) :
    156 - 14 / (N : ℝ) ≤ continuumPackingSupBounded m * 78 ^ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ha2 : ∀ i : Fin (2 * N), (((i : ℕ) : ℝ) + 1) / N ≤ 2 := by
    intro i
    rw [div_le_iff₀ hN']
    exact_mod_cast i.2
  have ha6 : ∀ i : Fin (6 * N), (((i : ℕ) : ℝ) + 1) / N ≤ 6 := by
    intro i
    rw [div_le_iff₀ hN']
    exact_mod_cast i.2
  have hlt : ∀ i : ℕ, (i : ℝ) / N < ((i : ℝ) + 1) / N := fun i =>
    (div_lt_div_iff_of_pos_right hN').2 (by linarith)
  have h0 : ∀ i : ℕ, 0 ≤ (i : ℝ) / N := fun i => by positivity
  let rect : Bool × (Fin (2 * N) ⊕ Fin (6 * N)) → MarkedRectangle := fun z =>
    match z with
    | (s, Sum.inl i) => strip s (((i : ℕ) : ℝ) / N) ((((i : ℕ) : ℝ) + 1) / N) 7 (hlt i)
        (by linarith [ha2 i]) true
    | (s, Sum.inr i) => strip s (2 + ((i : ℕ) : ℝ) / N) (2 + (((i : ℕ) : ℝ) + 1) / N)
        (9 - (2 + (((i : ℕ) : ℝ) + 1) / N)) (by linarith [hlt i]) (by linarith [ha6 i]) false
  -- the number of the strip, counted from the axis
  let num : Fin (2 * N) ⊕ Fin (6 * N) → ℕ := Sum.elim (fun i => i) (fun i => 2 * N + i)
  have hnum : Function.Injective num := by
    rintro (i | i) (j | j) h
    · have h : (i : ℕ) = j := h
      rw [Fin.ext h]
    · have h : (i : ℕ) = 2 * N + j := h
      omega
    · have h : 2 * N + (i : ℕ) = j := h
      omega
    · have h : 2 * N + (i : ℕ) = 2 * N + j := h
      rw [Fin.ext (by omega : (i : ℕ) = j)]
  have hrect : ∀ s z x y, (x, y) ∈ (rect (s, z)).inner → ((num z : ℝ) / N < if s then x else -x) ∧
      (if s then x else -x) < ((num z : ℝ) + 1) / N := by
    rintro s (i | i) x y h
    · exact ⟨(strip_mem h).1, (strip_mem h).2.1⟩
    · obtain ⟨h1, h2, -⟩ := strip_mem h
      have e : ((num (Sum.inr i) : ℕ) : ℝ) = 2 * N + (i : ℕ) := by
        show ((2 * N + (i : ℕ) : ℕ) : ℝ) = _
        push_cast; ring
      rw [e, show (2 * (N : ℝ) + (i : ℕ)) / N = 2 + ((i : ℕ) : ℝ) / N by field_simp,
        show (2 * (N : ℝ) + (i : ℕ) + 1) / N = 2 + (((i : ℕ) : ℝ) + 1) / N by field_simp; ring]
      exact ⟨h1, h2⟩
  obtain ⟨Q, hA, hC⟩ := exists_packing_of_fintype hept hept_isSimple rect
    (by
      refine fun z => ((carrier_subset_closure_inner _).trans (closure_mono ?_)).trans
        closure_heptInner_subset
      rcases z with ⟨s, i | i⟩
      · exact strip_inner_subset _ _ _ _ _ _ _ (h0 i) (by linarith [ha2 i]) le_rfl
          (by linarith [ha2 i])
      · exact strip_inner_subset _ _ _ _ _ _ _ (by linarith [h0 i]) (by linarith [ha6 i])
          (by linarith [h0 i, hlt i]) (by linarith))
    (by
      rintro ⟨s, z⟩ ⟨s', z'⟩ hne
      rw [disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      obtain ⟨a1, a2⟩ := hrect s z x y h1
      obtain ⟨b1, b2⟩ := hrect s' z' x y h2
      have hz : ∀ z : Fin (2 * N) ⊕ Fin (6 * N), 0 ≤ (num z : ℝ) / N := fun z => by positivity
      have hs : s = s' := by
        cases s <;> cases s' <;> first
          | rfl
          | (exfalso
             simp only [ite_true, Bool.false_eq_true, ite_false] at a1 b1
             linarith [hz z, hz z'])
      subst hs
      have c1 := (div_lt_div_iff_of_pos_right hN').1 (a1.trans b2)
      have c2 := (div_lt_div_iff_of_pos_right hN').1 (b1.trans a2)
      have c1' : num z < num z' + 1 := by exact_mod_cast c1
      have c2' : num z' < num z + 1 := by exact_mod_cast c2
      exact hne (by rw [hnum (by omega : num z = num z')]))
    (by
      rintro ⟨s, i | i⟩ hf
      · rw [MarkedRectangle.HasEndIn, ite_eq_left (by rfl)]
        right
        rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, hy⟩
        refine mem_iUnion.2 ⟨0, (mem_hept_side 0 x y).2 ⟨hy, ?_⟩⟩
        have h1 := h0 i
        have h2 := ha2 i
        have h3 := hlt i
        cases s
        · have hx1 : -((((i : ℕ) : ℝ) + 1) / N) ≤ x := hx1
          have hx2 : x ≤ -(((i : ℕ) : ℝ) / N) := hx2
          constructor <;> linarith
        · have hx1 : ((i : ℕ) : ℝ) / N ≤ x := hx1
          have hx2 : x ≤ (((i : ℕ) : ℝ) + 1) / N := hx2
          constructor <;> linarith
      · exact absurd hf (by simp [rect, strip]))
  have hstep : ∀ i : ℕ, ((i : ℝ) + 1) / N - (i : ℝ) / N = 1 / N := fun i => by ring
  have a1 : ∀ s i, (rect (s, Sum.inl i)).area = (16 - 1 * (((i : ℕ) : ℝ) + 1) / N) / N := by
    intro s i
    cases s <;> simp only [rect, strip, MarkedRectangle.area, Bool.false_eq_true, ite_false, ite_true] <;>
      field_simp <;> ring
  have a2 : ∀ s i, (rect (s, Sum.inr i)).area = (14 - 2 * (((i : ℕ) : ℝ) + 1) / N) / N := by
    intro s i
    cases s <;> simp only [rect, strip, MarkedRectangle.area, Bool.false_eq_true, ite_false, ite_true] <;>
      field_simp <;> ring
  have w1 : ∀ s i, (if (rect (s, Sum.inl i)).free then 0 else (rect (s, Sum.inl i)).width) = 0 := by
    intro s i; rfl
  have w2 : ∀ s i, (if (rect (s, Sum.inr i)).free then 0 else (rect (s, Sum.inr i)).width) =
      1 / (N : ℝ) := by
    intro s i
    cases s <;> simp only [rect, strip, MarkedRectangle.width, Bool.false_eq_true, ite_false, ite_true] <;>
      field_simp <;> ring
  have hA' : Q.area = 156 - 14 / N := by
    rw [hA, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [a1, a2, sum_strip]
    push_cast
    field_simp
    ring
  have hC' : Q.cost = 78 := by
    rw [hC, polygonLength_hept, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_sum_type,
      Fintype.sum_sum_type]
    simp only [w1, w2, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
    norm_num
  have h := Q.area_le_supBounded_mul_sq (m := m) (by omega) (by simp; omega)
  rwa [hA', hC'] at h

theorem strips_estimate (N : ℕ) (hN : 0 < N) :
    156 - 14 / (N : ℝ) ≤ continuumPackingSup * 78 ^ 2 := by
  exact (strips_bounded hN le_rfl).trans
    (mul_le_mul_of_nonneg_right (supBounded_le_sup (by omega)) (by norm_num))

end Num

/-- The lower bound for `S`. -/
theorem one_div_39_le_sup : 1 / 39 ≤ continuumPackingSup := by
  by_contra hcon
  push Not at hcon
  have hd : 0 < 156 - continuumPackingSup * 78 ^ 2 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (14 / (156 - continuumPackingSup * 78 ^ 2))
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have h1 := Num.strips_estimate N (by exact_mod_cast hN0)
  rw [div_lt_iff₀ hd] at hN
  have h2 : 14 / (N : ℝ) < 156 - continuumPackingSup * 78 ^ 2 := by
    rw [div_lt_iff₀ hN0]; linarith
  linarith

end SquareRootLimitPolyominoSitePerimeter
