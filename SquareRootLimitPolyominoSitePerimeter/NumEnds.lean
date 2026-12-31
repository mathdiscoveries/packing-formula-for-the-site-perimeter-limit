/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.NumDisk
public import SquareRootLimitPolyominoSitePerimeter.Scaling

/-!
# The free ends on the boundary of the polygon

The widths of the free rectangles add up to at most the total length of the axis-parallel sides, because two
free ends overlap at most in an end point. The vertical rectangles are treated first and the horizontal ones
follow by exchanging the coordinates.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter.Num

open Set MeasureTheory

/-! ### Exchange of the coordinates -/

/-- The polygon with exchanged coordinates. -/
def flipPolygon {n : ℕ} (K : Polygon (ℝ × ℝ) n) : Polygon (ℝ × ℝ) n := ⟨fun i => (K i).swap⟩

theorem mem_flip_edgeSet {n : ℕ} (K : Polygon (ℝ × ℝ) n) (i : Fin n) (x : ℝ × ℝ) :
    x ∈ (flipPolygon K).edgeSet ℝ i ↔ x.swap ∈ K.edgeSet ℝ i := by
  rw [edgeSet_eq, edgeSet_eq, segment_eq_image', segment_eq_image']
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, ?_⟩
    rw [← Prod.swap_swap x, ← h]; rfl

theorem mem_flip_boundary {n : ℕ} (K : Polygon (ℝ × ℝ) n) (x : ℝ × ℝ) :
    x ∈ (flipPolygon K).boundary ℝ ↔ x.swap ∈ K.boundary ℝ := by
  simp only [Polygon.boundary, mem_iUnion, mem_flip_edgeSet]

theorem isBounded_swap {s : Set (ℝ × ℝ)} (h : Bornology.IsBounded s) :
    Bornology.IsBounded (Prod.swap '' s) := by
  obtain ⟨R, hR⟩ := h.subset_closedBall 0
  refine Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := R) |>.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have h1 := hR hx
  rw [mem_closedBall_zero_iff, Prod.norm_def] at h1 ⊢
  rwa [max_comm]

theorem flip_disk {n : ℕ} (K : Polygon (ℝ × ℝ) n) {x : ℝ × ℝ} (h : x.swap ∈ polygonDisk K) :
    x ∈ polygonDisk (flipPolygon K) := by
  rcases h with h | ⟨h, hb⟩
  · exact Or.inl ((mem_flip_boundary K x).2 h)
  · refine Or.inr ⟨fun h' => h ((mem_flip_boundary K x).1 h'), ?_⟩
    have e : ((flipPolygon K).boundary ℝ)ᶜ = Homeomorph.prodComm ℝ ℝ '' (K.boundary ℝ)ᶜ := by
      ext z
      constructor
      · intro hz
        exact ⟨z.swap, fun h' => hz ((mem_flip_boundary K z).2 h'), Prod.swap_swap z⟩
      · rintro ⟨w, hw, rfl⟩ h'
        exact hw ((mem_flip_boundary K _).1 h')
    have himg := (Homeomorph.prodComm ℝ ℝ).image_connectedComponentIn (s := (K.boundary ℝ)ᶜ) h
    have hx : Homeomorph.prodComm ℝ ℝ x.swap = x := Prod.swap_swap x
    rw [hx, ← e] at himg
    rw [← himg]
    exact isBounded_swap hb

theorem flip_isSimple {n : ℕ} {K : Polygon (ℝ × ℝ) n} (h : IsSimplePolygon K) :
    IsSimplePolygon (flipPolygon K) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun i hi => h2 i (Prod.swap_injective hi), fun i => ?_, fun i j a b c => ?_⟩
  · ext x
    have h5 : x.swap ∈ K.edgeSet ℝ i ∩ K.edgeSet ℝ (finRotate n i) ↔ x.swap = K (finRotate n i) := by
      rw [h3 i, mem_singleton_iff]
    rw [mem_inter_iff, mem_flip_edgeSet, mem_flip_edgeSet, mem_singleton_iff]
    refine h5.trans ⟨fun h => ?_, fun h => ?_⟩
    · rw [← Prod.swap_swap x, h]; rfl
    · rw [h]; rfl
  · refine disjoint_left.2 fun x hx hy => ?_
    exact disjoint_left.1 (h4 i j a b c) ((mem_flip_edgeSet K i x).1 hx) ((mem_flip_edgeSet K j x).1 hy)

/-- The rectangle with exchanged coordinates. -/
def flipRect (R : MarkedRectangle) : MarkedRectangle :=
  ⟨R.y₀, R.y₁, R.x₀, R.x₁, R.hy, R.hx, !R.vertical, R.free⟩

/-- The packing with exchanged coordinates. -/
def flipPacking {n k : ℕ} (Q : Packing n k) : Packing n k where
  polygon := flipPolygon Q.polygon
  rect i := flipRect (Q.rect i)
  simple := flip_isSimple Q.simple
  inside i := fun x hx => flip_disk _ (Q.inside i ⟨hx.2, hx.1⟩)
  disjoint i j hij := disjoint_left.2 fun x hx hy =>
    have hx' : x.swap ∈ (Q.rect i).inner := ⟨hx.2, hx.1⟩
    have hy' : x.swap ∈ (Q.rect j).inner := ⟨hy.2, hy.1⟩
    disjoint_left.1 (Q.disjoint i j hij) hx' hy'
  freeEnd i hi := by
    have h := Q.freeEnd i hi
    unfold MarkedRectangle.HasEndIn at h ⊢
    by_cases hv : (Q.rect i).vertical = true
    · rw [ite_eq_left hv] at h
      rw [ite_eq_right (by simp [flipRect, hv])]
      exact h.imp (fun h x hx => (mem_flip_boundary _ x).2 (h ⟨hx.2, hx.1⟩))
        (fun h x hx => (mem_flip_boundary _ x).2 (h ⟨hx.2, hx.1⟩))
    · rw [ite_eq_right hv] at h
      rw [ite_eq_left (by simp [flipRect, hv])]
      exact h.imp (fun h x hx => (mem_flip_boundary _ x).2 (h ⟨hx.2, hx.1⟩))
        (fun h x hx => (mem_flip_boundary _ x).2 (h ⟨hx.2, hx.1⟩))

/-! ### Overlap of free ends -/

/-- The height of a free end of a vertical rectangle. -/
def IsEnd (R : MarkedRectangle) (B : Set (ℝ × ℝ)) (y : ℝ) : Prop :=
  (y = R.y₀ ∨ y = R.y₁) ∧ Icc R.x₀ R.x₁ ×ˢ {y} ⊆ B

/-- The case of two rectangles on opposite sides of their common end. -/
theorem no_opposite {n k : ℕ} (Q : Packing n k) {i j : Fin k} {x y : ℝ}
    (hb : (x, y) ∈ Q.polygon.boundary ℝ) (hi : x ∈ Ioo (Q.rect i).x₀ (Q.rect i).x₁)
    (hj : x ∈ Ioo (Q.rect j).x₀ (Q.rect j).x₁) (h1 : y = (Q.rect i).y₀) (h2 : y = (Q.rect j).y₁) :
    False := by
  have hN : IsOpen ((Ioo (Q.rect i).x₀ (Q.rect i).x₁ ∩ Ioo (Q.rect j).x₀ (Q.rect j).x₁) ×ˢ
      Ioo (Q.rect j).y₀ (Q.rect i).y₁) := (isOpen_Ioo.inter isOpen_Ioo).prod isOpen_Ioo
  obtain ⟨⟨a, b⟩, ⟨⟨ha, ha'⟩, hb1, hb2⟩, hz⟩ := mem_closure_iff.1
    (boundary_subset_closure_compl Q.simple hb) _ hN
    ⟨⟨hi, hj⟩, by rw [h2]; exact (Q.rect j).hy, by rw [h1]; exact (Q.rect i).hy⟩
  rcases le_total y b with h | h
  · exact hz (Q.inside i ⟨Ioo_subset_Icc_self ha, h1 ▸ h, hb2.le⟩)
  · exact hz (Q.inside j ⟨Ioo_subset_Icc_self ha', hb1.le, h2 ▸ h⟩)

theorem no_overlap {n k : ℕ} (Q : Packing n k) {i j : Fin k} (hij : i ≠ j) {x y : ℝ}
    (ei : IsEnd (Q.rect i) (Q.polygon.boundary ℝ) y) (ej : IsEnd (Q.rect j) (Q.polygon.boundary ℝ) y)
    (hi : x ∈ Ioo (Q.rect i).x₀ (Q.rect i).x₁) (hj : x ∈ Ioo (Q.rect j).x₀ (Q.rect j).x₁) : False := by
  have hb : (x, y) ∈ Q.polygon.boundary ℝ := ei.2 ⟨Ioo_subset_Icc_self hi, rfl⟩
  have hdis : ∀ z, z ∈ (Q.rect i).inner → z ∉ (Q.rect j).inner := fun z hz =>
    disjoint_left.1 (Q.disjoint i j hij) hz
  have h1 := (Q.rect i).hy
  have h2 := (Q.rect j).hy
  rcases ei.1 with a | a <;> rcases ej.1 with b | b
  · obtain ⟨z, hz1, hz2⟩ := exists_between (lt_min (a ▸ h1 : y < _) (b ▸ h2 : y < _))
    rw [lt_min_iff] at hz2
    exact hdis (x, z) ⟨hi, a ▸ hz1, hz2.1⟩ ⟨hj, b ▸ hz1, hz2.2⟩
  · exact no_opposite Q hb hi hj a b
  · exact no_opposite Q hb hj hi b a
  · obtain ⟨z, hz1, hz2⟩ := exists_between (max_lt (a ▸ h1 : _ < y) (b ▸ h2 : _ < y))
    rw [max_lt_iff] at hz1
    exact hdis (x, z) ⟨hi, hz1.1, a ▸ hz2⟩ ⟨hj, hz1.2, b ▸ hz2⟩

/-! ### The sum of the widths -/

theorem segment_height {a b : ℝ × ℝ} {x x' y : ℝ} (h : a.2 ≠ b.2) (h1 : (x, y) ∈ segment ℝ a b)
    (h2 : (x', y) ∈ segment ℝ a b) : x = x' := by
  rw [segment_eq_image'] at h1 h2
  obtain ⟨t, -, ht⟩ := h1
  obtain ⟨t', -, ht'⟩ := h2
  have e1 : a.2 + t * (b.2 - a.2) = y := congrArg Prod.snd ht
  have e2 : a.2 + t' * (b.2 - a.2) = y := congrArg Prod.snd ht'
  have e3 : a.1 + t * (b.1 - a.1) = x := congrArg Prod.fst ht
  have e4 : a.1 + t' * (b.1 - a.1) = x' := congrArg Prod.fst ht'
  have : t = t' := by
    have h3 : (t - t') * (b.2 - a.2) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · exact absurd (by linarith) h
  rw [← e3, ← e4, this]

theorem segment_flat {a b : ℝ × ℝ} {x y : ℝ} (h : a.2 = b.2) (h1 : (x, y) ∈ segment ℝ a b) :
    y = a.2 ∧ x ∈ uIcc a.1 b.1 := by
  have e : segment ℝ a b = (fun x => (x, a.2)) '' segment ℝ a.1 b.1 := by
    rw [Prod.image_mk_segment_left]
    congr 1
    exact Prod.ext rfl h.symm
  rw [e, segment_eq_uIcc] at h1
  obtain ⟨z, hz, h2⟩ := h1
  have h3 : z = x := congrArg Prod.fst h2
  exact ⟨(congrArg Prod.snd h2).symm, h3 ▸ hz⟩

/-- The vertical free rectangles and the horizontal sides. -/
theorem sum_free_vertical {n k : ℕ} (Q : Packing n k) :
    ∑ i, (if (Q.rect i).free = true ∧ (Q.rect i).vertical = true then (Q.rect i).x₁ - (Q.rect i).x₀
      else 0) ≤ ∑ e, if (Q.polygon e).2 = (Q.polygon (finRotate n e)).2 then
        |(Q.polygon (finRotate n e)).1 - (Q.polygon e).1| else 0 := by
  classical
  set K := Q.polygon with hK
  have hend : ∀ i, ∃ y, (Q.rect i).free = true ∧ (Q.rect i).vertical = true →
      IsEnd (Q.rect i) (K.boundary ℝ) y := by
    intro i
    by_cases h : (Q.rect i).free = true ∧ (Q.rect i).vertical = true
    · have h1 := Q.freeEnd i h.1
      rw [MarkedRectangle.HasEndIn, ite_eq_left h.2] at h1
      rcases h1 with h1 | h1
      · exact ⟨_, fun _ => ⟨Or.inl rfl, h1⟩⟩
      · exact ⟨_, fun _ => ⟨Or.inr rfl, h1⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose y hy using hend
  set s : Finset (Fin k) := Finset.univ.filter fun i =>
    (Q.rect i).free = true ∧ (Q.rect i).vertical = true with hs
  have hys : ∀ i ∈ s, IsEnd (Q.rect i) (K.boundary ℝ) (y i) := fun i hi =>
    hy i (Finset.mem_filter.1 hi).2
  set Z : Fin k → Fin n → Set ℝ := fun i e =>
    Ioo (Q.rect i).x₀ (Q.rect i).x₁ ∩ (fun x => (x, y i)) ⁻¹' K.edgeSet ℝ e with hZ
  have hZm : ∀ i e, MeasurableSet (Z i e) := fun i e => measurableSet_Ioo.inter
    ((isCompact_edgeSet K e).isClosed.preimage (by fun_prop)).measurableSet
  have hcover : ∀ i ∈ s, ENNReal.ofReal ((Q.rect i).x₁ - (Q.rect i).x₀) ≤ ∑ e, volume (Z i e) := by
    intro i hi
    rw [← Real.volume_Ioo]
    refine (measure_mono fun x hx => ?_).trans (measure_iUnion_fintype_le volume (Z i))
    have h1 := (hys i hi).2 (⟨Ioo_subset_Icc_self hx, rfl⟩ : (x, y i) ∈ _ ×ˢ _)
    obtain ⟨e, he⟩ := mem_iUnion.1 h1
    exact mem_iUnion.2 ⟨e, hx, he⟩
  have hside : ∀ e, ∑ i ∈ s, volume (Z i e) ≤ ENNReal.ofReal (if (K e).2 = (K (finRotate n e)).2 then
      |(K (finRotate n e)).1 - (K e).1| else 0) := by
    intro e
    by_cases h : (K e).2 = (K (finRotate n e)).2
    · rw [ite_eq_left h, ← Real.volume_interval, ← measure_biUnion_finset _ fun i _ => hZm i e]
      · refine measure_mono (iUnion₂_subset fun i hi x hx => ?_)
        have h1 := hx.2
        rw [mem_preimage, edgeSet_eq] at h1
        exact (segment_flat h h1).2
      · intro i hi j hj hij
        refine disjoint_left.2 fun x hx hx' => ?_
        have h1 := hx.2
        have h2 := hx'.2
        rw [mem_preimage, edgeSet_eq] at h1 h2
        have h3 := (segment_flat h h1).1.trans (segment_flat h h2).1.symm
        exact no_overlap Q hij (hys i hi) (h3 ▸ hys j hj) hx.1 hx'.1
    · rw [ite_eq_right h, ENNReal.ofReal_zero]
      refine (Finset.sum_eq_zero fun i _ => Set.Subsingleton.measure_zero (fun x hx x' hx' => ?_) _).le
      have h1 := hx.2
      have h2 := hx'.2
      rw [mem_preimage, edgeSet_eq] at h1 h2
      exact segment_height h h1 h2
  rw [← Finset.sum_filter, ← hs]
  have h0 : ∀ e, 0 ≤ (if (K e).2 = (K (finRotate n e)).2 then
      |(K (finRotate n e)).1 - (K e).1| else 0) := fun e => by split <;> positivity
  rw [← ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun e _ => h0 e),
    ENNReal.ofReal_sum_of_nonneg fun i _ => (sub_pos.2 (Q.rect i).hx).le,
    ENNReal.ofReal_sum_of_nonneg fun e _ => h0 e]
  refine (Finset.sum_le_sum hcover).trans ?_
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun e _ => hside e

/-- The horizontal free rectangles and the vertical sides. -/
theorem sum_free_horizontal {n k : ℕ} (Q : Packing n k) :
    ∑ i, (if (Q.rect i).free = true ∧ ¬ (Q.rect i).vertical = true then
      (Q.rect i).y₁ - (Q.rect i).y₀ else 0) ≤
      ∑ e, if (Q.polygon e).1 = (Q.polygon (finRotate n e)).1 then
        |(Q.polygon (finRotate n e)).2 - (Q.polygon e).2| else 0 := by
  have h := sum_free_vertical (flipPacking Q)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
  simp only [flipPacking, flipRect, Bool.not_eq_true', Bool.not_eq_true]

end SquareRootLimitPolyominoSitePerimeter.Num
