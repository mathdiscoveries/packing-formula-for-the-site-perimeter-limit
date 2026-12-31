/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.TraceCycle
public import SquareRootLimitPolyominoSitePerimeter.TraceGeom

/-!
# From lattice packings to packings

The boundary of a lattice packing is one simple polygon. Its vertices are integer points and centres of
unit squares, its length is the boundary length of the set of triangles, and its disk contains the
rectangles. So every lattice packing is a packing with the same area and the same cost, and the number of
sides is at most three times the number of triangles.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Trace

open Set

/-- A cyclic sequence read through the rotation of the indices. -/
theorem apply_finRotate {α : Type*} {n : ℕ} (f : ℕ → α) (h : f n = f 0) (i : Fin n) :
    f (finRotate n i) = f (i + 1) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    rw [coe_finRotate]
    split_ifs with hi
    · rw [hi, Fin.val_last, h]
    · rfl

theorem finRotate_finRotate_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : finRotate n (finRotate n i) ≠ i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro h
  have h1 := congrArg Fin.val h
  rw [coe_finRotate, coe_finRotate] at h1
  simp only [Fin.ext_iff, coe_finRotate, Fin.val_last] at h1
  have := i.2
  split_ifs at h1 <;> omega

theorem seg_of_ends {e : Edge} {a b : Vert} (h : ends e = s(a, b)) :
    seg e = segment ℝ (pos a) (pos b) := by
  rw [ends, Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact segment_symm ℝ _ _

theorem len_src_tgt (e : Edge) :
    max |(pos (tgt e)).1 - (pos (src e)).1| |(pos (tgt e)).2 - (pos (src e)).2| = len e := by
  obtain ⟨i, j, k⟩ := e
  have h1 : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  have h2 : |(-(1 / 2) : ℝ)| = 1 / 2 := by rw [abs_neg, h1]
  cases k <;> simp only [src, tgt, pos, len] <;> push_cast
  · rw [show (i : ℝ) + 1 - i = 1 by ring, show (j : ℝ) - j = 0 by ring]; simp
  · rw [show (j : ℝ) + 1 - j = 1 by ring, show (i : ℝ) - i = 0 by ring]; simp
  · rw [show (i : ℝ) - (i + 1 / 2) = -(1 / 2) by ring, show (j : ℝ) - (j + 1 / 2) = -(1 / 2) by ring,
      h2, max_self]
  · rw [show (i : ℝ) + 1 - (i + 1 / 2) = 1 / 2 by ring,
      show (j : ℝ) - (j + 1 / 2) = -(1 / 2) by ring, h1, h2, max_self]
  · rw [show (i : ℝ) + 1 - (i + 1 / 2) = 1 / 2 by ring,
      show (j : ℝ) + 1 - (j + 1 / 2) = 1 / 2 by ring, h1, max_self]
  · rw [show (i : ℝ) - (i + 1 / 2) = -(1 / 2) by ring,
      show (j : ℝ) + 1 - (j + 1 / 2) = 1 / 2 by ring, h1, h2, max_self]

theorem len_of_ends {e : Edge} {a b : Vert} (h : ends e = s(a, b)) :
    max |(pos b).1 - (pos a).1| |(pos b).2 - (pos a).2| = len e := by
  rw [ends, Sym2.eq_iff] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact len_src_tgt e
  · rw [abs_sub_comm, abs_sub_comm (pos (src e)).2]
    exact len_src_tgt e

/-- The boundary as a polygon. -/
theorem exists_polygon (R : Finset Tri) (h1 : (triGraph.induce (R : Set Tri)).Connected)
    (h2 : (triGraph.induce ((R : Set Tri)ᶜ)).Connected) :
    ∃ (n : ℕ) (K : Polygon (ℝ × ℝ) n), n = (bdry R).card ∧ IsSimplePolygon K ∧
      K.boundary ℝ = ⋃ e ∈ bdry R, seg e ∧ polygonLength K = triPerim R := by
  obtain ⟨v, c, hc, hE⟩ := exists_cycle_eq_bdry R h1 h2
  have hn := hc.three_le_length
  set g : Fin c.length → Vert := fun i => c.getVert i with hg
  have hrot : ∀ i, g (finRotate _ i) = c.getVert (i + 1) := fun i =>
    apply_finRotate c.getVert (by rw [c.getVert_length, c.getVert_zero]) i
  have ginj : Function.Injective g := by
    intro i j hij
    have hi := i.2
    have hj := j.2
    exact Fin.ext (hc.getVert_injOn' (mem_ofPred_eq ▸ (by omega : (i : ℕ) ≤ c.length - 1))
      (mem_ofPred_eq ▸ (by omega : (j : ℕ) ≤ c.length - 1)) hij)
  have hex : ∀ i : Fin c.length, ∃ e ∈ bdry R, ends e = s(g i, g (finRotate _ i)) := by
    intro i
    rw [hrot]
    exact (bdryGraph_adj R _ _).1 (c.adj_getVert_succ i.2)
  choose f hf hfe using hex
  have finj : Function.Injective f := by
    intro i j hij
    have h3 := hfe i
    rw [hij, hfe j, Sym2.eq_iff] at h3
    rcases h3 with h3 | h3
    · exact (ginj h3.1).symm
    · have h4 := ginj h3.1
      have h5 := ginj h3.2
      rw [h4] at h5
      exact absurd h5 (finRotate_finRotate_ne hn i)
  have fsurj : ∀ e ∈ bdry R, ∃ i, f i = e := by
    intro e he
    obtain ⟨i, hi, h3⟩ := (c.mk_mem_edges_iff_exists).1 ((hE e).2 he)
    refine ⟨⟨i, hi⟩, ends_injective ?_⟩
    rw [hfe, hrot]
    exact h3
  set K : Polygon (ℝ × ℝ) c.length := ⟨fun i => pos (g i)⟩ with hK
  have hKv : ∀ i, K i = pos (g i) := fun _ => rfl
  have hedge : ∀ i, K.edgeSet ℝ i = seg (f i) := by
    intro i
    rw [Polygon.edgeSet, affineSegment_eq_segment, hKv, hKv, seg_of_ends (hfe i)]
  have hrne : ∀ i : Fin c.length, finRotate _ i ≠ i := fun i h =>
    finRotate_finRotate_ne hn i (by rw [h, h])
  have hmeet : ∀ i j, i ≠ j → ∀ x, x ∈ K.edgeSet ℝ i → x ∈ K.edgeSet ℝ j →
      ∃ a, x = K a ∧ (a = i ∨ a = finRotate _ i) ∧ (a = j ∨ a = finRotate _ j) := by
    intro i j hij x hx hx'
    rw [hedge] at hx hx'
    obtain ⟨w, rfl, h3, h4⟩ := inter_seg (fun h => hij (finj h)) hx hx'
    have h3' : w ∈ ends (f i) := Sym2.mem_iff.2 h3
    have h4' : w ∈ ends (f j) := Sym2.mem_iff.2 h4
    rw [hfe, Sym2.mem_iff] at h3' h4'
    rcases h3' with rfl | rfl
    · exact ⟨i, rfl, Or.inl rfl, h4'.imp (fun h => ginj h) (fun h => ginj h)⟩
    · exact ⟨_, rfl, Or.inr rfl, h4'.imp (fun h => ginj h) (fun h => ginj h)⟩
  refine ⟨c.length, K, ?_, ⟨hn, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [← Finset.card_fin c.length]
    exact Finset.card_nbij f (fun i _ => hf i) finj.injOn
      (fun e he => (fsurj e he).imp fun i hi => ⟨Finset.mem_coe.2 (Finset.mem_univ i), hi⟩)
  · intro i h
    exact hrne i (ginj (pos_injective h)).symm
  · intro i
    ext x
    rw [mem_singleton_iff]
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨a, rfl, h3 | rfl, h4 | h4⟩ := hmeet _ _ (hrne i).symm x hx hx'
      · exact absurd (h4.symm.trans h3) (hrne i)
      · exact absurd (h4.symm.trans h3) (finRotate_finRotate_ne hn i)
      · rfl
      · rfl
    · rintro rfl
      constructor <;> rw [Polygon.edgeSet, affineSegment_eq_segment]
      · exact right_mem_segment ℝ _ _
      · exact left_mem_segment ℝ _ _
  · intro i j hji hj hi
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨a, -, rfl | rfl, h4 | h4⟩ := hmeet _ _ hji.symm x hx hx'
    · exact hji h4.symm
    · exact hi h4
    · exact hj h4.symm
    · exact hji ((finRotate _).injective h4).symm
  · rw [Polygon.boundary]
    ext x
    simp only [mem_iUnion, hedge, exists_prop]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hf i, hi⟩
    · rintro ⟨e, he, hx⟩
      obtain ⟨i, rfl⟩ := fsurj e he
      exact ⟨i, hx⟩
  · rw [← sum_len_bdry, polygonLength]
    exact Finset.sum_nbij f (fun i _ => hf i) finj.injOn
      (fun e he => (fsurj e he).imp fun i hi => ⟨Finset.mem_coe.2 (Finset.mem_univ i), hi⟩)
      (fun i _ => len_of_ends (hfe i))

/-- A real number between two integers lies in a unit interval between them. -/
theorem exists_unit_interval {a b : ℤ} (hab : a < b) {r : ℝ} (h1 : a ≤ r) (h2 : r ≤ b) :
    ∃ i : ℤ, a ≤ i ∧ i < b ∧ (i : ℝ) ≤ r ∧ r ≤ i + 1 := by
  rcases h2.eq_or_lt with h | h
  · refine ⟨b - 1, by omega, by omega, ?_, ?_⟩ <;> push_cast <;> linarith
  · exact ⟨⌊r⌋, Int.le_floor.2 h1, Int.floor_lt.2 h, Int.floor_le r, (Int.lt_floor_add_one r).le⟩

theorem row_subset {R : Finset Tri} {B : Set (ℝ × ℝ)} (hB : B = ⋃ e ∈ bdry R, seg e) {a b j : ℤ}
    (hab : a < b) (h : ∀ i, a ≤ i → i < b → (i, j, Kind.h) ∈ bdry R) :
    Icc (a : ℝ) b ×ˢ {(j : ℝ)} ⊆ B := by
  rintro ⟨x, y⟩ ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨i, h4, h5, h6, h7⟩ := exists_unit_interval hab h1 h2
  rw [hB]
  exact mem_iUnion₂.2 ⟨_, h i h4 h5, (mem_seg _ _).2 ⟨h3, h6, h7⟩⟩

theorem col_subset {R : Finset Tri} {B : Set (ℝ × ℝ)} (hB : B = ⋃ e ∈ bdry R, seg e) {a b i : ℤ}
    (hab : a < b) (h : ∀ j, a ≤ j → j < b → (i, j, Kind.v) ∈ bdry R) :
    {(i : ℝ)} ×ˢ Icc (a : ℝ) b ⊆ B := by
  rintro ⟨x, y⟩ ⟨h3, h1, h2⟩
  obtain ⟨j, h4, h5, h6, h7⟩ := exists_unit_interval hab h1 h2
  rw [hB]
  exact mem_iUnion₂.2 ⟨_, h j h4 h5, (mem_seg _ _).2 ⟨h3, h6, h7⟩⟩

/-- A free end of an integer rectangle is a union of boundary edges. -/
theorem hasEndIn {R : Finset Tri} {B : Set (ℝ × ℝ)} (hB : B = ⋃ e ∈ bdry R, seg e) (r : LatRect)
    (hr : ∀ i j, r.HasSquare i j → ∀ s, (i, j, s) ∈ R) (hf : r.HasFreeEnd R) :
    r.toMarked.HasEndIn B := by
  have hx := r.hx
  have hy := r.hy
  by_cases hv : r.vertical = true
  · rw [LatRect.HasFreeEnd, ite_eq_left hv] at hf
    rw [MarkedRectangle.HasEndIn, ite_eq_left (show r.toMarked.vertical = true from hv)]
    refine hf.imp (fun h => row_subset hB hx fun i h1 h2 => (mem_bdry _ _).2 (Or.inl ⟨?_, h i h1 h2⟩))
      (fun h => row_subset hB hx fun i h1 h2 => (mem_bdry _ _).2 (Or.inr ⟨h i h1 h2, ?_⟩))
    · exact hr i r.y₀ ⟨h1, h2, le_rfl, hy⟩ .S
    · exact hr i (r.y₁ - 1) ⟨h1, h2, by omega, by omega⟩ .N
  · rw [LatRect.HasFreeEnd, ite_eq_right hv] at hf
    rw [MarkedRectangle.HasEndIn, ite_eq_right (show ¬ r.toMarked.vertical = true from hv)]
    refine hf.imp (fun h => col_subset hB hy fun j h1 h2 => (mem_bdry _ _).2 (Or.inl ⟨?_, h j h1 h2⟩))
      (fun h => col_subset hB hy fun j h1 h2 => (mem_bdry _ _).2 (Or.inr ⟨h j h1 h2, ?_⟩))
    · exact hr r.x₀ j ⟨le_rfl, hx, h1, h2⟩ .W
    · exact hr (r.x₁ - 1) j ⟨by omega, by omega, h1, h2⟩ .E

theorem carrier_subset_region {R : Finset Tri} (r : LatRect)
    (hr : ∀ i j, r.HasSquare i j → ∀ s, (i, j, s) ∈ R) :
    r.toMarked.carrier ⊆ region (R : Set Tri) := by
  rintro x ⟨⟨h1, h2⟩, h3, h4⟩
  obtain ⟨i, a1, a2, a3, a4⟩ := exists_unit_interval r.hx h1 h2
  obtain ⟨j, b1, b2, b3, b4⟩ := exists_unit_interval r.hy h3 h4
  obtain ⟨s, hs⟩ := OnSq.exists_onTri (i := i) (j := j) (x := x) ⟨⟨a3, a4⟩, b3, b4⟩
  exact mem_region.2 ⟨_, hr i j ⟨a1, a2, b1, b2⟩ s, hs⟩

theorem hasSquare_floor {r : LatRect} {x : ℝ × ℝ} (h : x ∈ r.toMarked.inner) :
    r.HasSquare ⌊x.1⌋ ⌊x.2⌋ := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  exact ⟨Int.le_floor.2 h1.le, Int.floor_lt.2 h2, Int.le_floor.2 h3.le, Int.floor_lt.2 h4⟩

end Trace

open Trace in
/-- Every lattice packing is a packing of the same area and cost. -/
theorem LatPacking.exists_packing_bdry {k : ℕ} (Q : LatPacking k) :
    ∃ (n : ℕ) (Q' : Packing n k), n = (bdry Q.R).card ∧ Q'.area = Q.area ∧ Q'.cost = Q.cost := by
  obtain ⟨n, K, hn, hK, hB, hL⟩ := exists_polygon Q.R Q.conn Q.coconn
  refine ⟨n, ⟨K, fun a => (Q.rect a).toMarked, hK, fun a => ?_, fun a b hab => ?_, fun a ha => ?_⟩,
    hn, rfl, ?_⟩
  · exact (carrier_subset_region _ (Q.inside a)).trans (region_subset_polygonDisk Q.R K hB)
  · rw [Set.disjoint_left]
    intro x hx hx'
    exact Q.disjoint a b hab _ _ (hasSquare_floor hx) (hasSquare_floor hx')
  · exact hasEndIn hB _ (Q.inside a) (Q.freeEnd a ha)
  · rw [Packing.cost, LatPacking.cost, ← hL]
    rfl

theorem LatPacking.exists_packing {k : ℕ} (Q : LatPacking k) :
    ∃ (n : ℕ) (Q' : Packing n k), n ≤ 3 * Q.R.card ∧ Q'.area = Q.area ∧ Q'.cost = Q.cost := by
  obtain ⟨n,T,hn,hT⟩ := Q.exists_packing_bdry
  exact ⟨n,T,hn.le.trans (Trace.card_bdry_le _),hT⟩

end SquareRootLimitPolyominoSitePerimeter
