/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Surgery

/-!
# Free rectangles at new flat steps

Above an interior point of a flat step, follow the vertical line
up to the seam. It avoids the new boundary, so its winding there
determines membership along the whole line. Closure takes care
of the two extreme columns.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Round Num
variable {a b n m k : ℕ} {K : Polygon (ℝ × ℝ) a} {P : Polygon (ℝ × ℝ) b}
  {g v w : ℕ → ℝ × ℝ} {x y Y B : ℝ}

theorem graph_strict (hx : ∀ i < k, (g i).1 < (g (i+1)).1)
    {i j : ℕ} (hij : i < j) (hj : j ≤ k) : (g i).1 < (g j).1 :=
  (hx i (hij.trans_le hj)).trans_le
    (ordered_disjoint (x := fun i => (g i).1) (fun i e => (hx i e).le) hij hj)

theorem graph_unique (hx : ∀ i < k, (g i).1 < (g (i+1)).1)
    {i : ℕ} (hi : i < k) (hx' : x ∈ Ioo (g i).1 (g (i+1)).1)
    (hz : OnChain g k (x,y)) : (x,y) ∈ segment ℝ (g i) (g (i+1)) := by
  obtain ⟨j,hj,he⟩ := hz
  have := segment_x he
  have := hx j hj
  rw [mem_Ioo] at hx'
  rcases lt_trichotomy i j with h|rfl|h
  · have := ordered_disjoint (x := fun i => (g i).1) (fun i e => (hx i e).le) h hj.le
    grind
  · exact he
  have := ordered_disjoint (x := fun i => (g i).1) (fun i e => (hx i e).le) h hi.le
  grind

theorem flat_on_chain {i : ℕ} (hi : i < k) (hf : (g i).2 = (g (i+1)).2)
    (hx : x ∈ Icc (g i).1 (g (i+1)).1) :
    OnChain g k (x,(g i).2) := by
  refine ⟨i,hi,?_⟩
  change (x,(g i).2) ∈ segment ℝ ((g i).1,(g i).2) ((g (i+1)).1,(g (i+1)).2)
  rw [← hf,segment_horizontal]
  exact ⟨mem_uIcc.mpr (Or.inl hx),rfl⟩

theorem seam_column (hs : IsSimplePolygon P)
    (hy : y < Y) (hn : winding P (x,Y) ≠ 0)
    (he : ∀ t ∈ Icc y Y, (x,t) ∉ P.boundary ℝ) :
    (x,y) ∈ polygonDisk P := by
  let T := (fun t => (x,t)) '' Icc y Y
  have ht : IsPreconnected T := isPreconnected_Icc.image _ (by fun_prop)
  have hoff : T ⊆ (P.boundary ℝ)ᶜ := by rintro _ ⟨t,ht,rfl⟩;exact he t ht
  apply (mem_polygonDisk_iff_winding hs (he y ⟨le_rfl,hy.le⟩)).mpr
  rwa [winding_const P ht hoff (show (x,y) ∈ T from ⟨_,⟨le_rfl,hy.le⟩,rfl⟩)
    (show (x,Y) ∈ T from ⟨_,⟨hy.le,le_rfl⟩,rfl⟩)]

theorem new_port (h : ShortArc K v n Y) (hb : ∀ i ≤ n, (v i).2 < B) (hy : B < Y)
    (hl : Rises K (v 0) Y) (hr : Rises K (v n) Y)
    (hx : ∀ i < k, (g i).1 < (g (i+1)).1)
    (h0 : (v 0).1 = (g 0).1) (hn : (v n).1 = (g k).1)
    (ht : ∀ i ≤ k, (g i).2 < Y)
    (hc : ∀ z, OnChain g k z → ∀ u, OnChain v n (z.1,u) → u < z.2)
    (hw : ∀ p, OnChain w m p → p ∈ K.boundary ℝ)
    (hs : IsSimplePolygon P)
    (he : ∀ z, z ∈ P.boundary ℝ ↔ OnChain (legs (v 0) (v n) g k) (k+2) z ∨ OnChain w m z)
    (hwnd : ∀ z : ℝ × ℝ, Y ≤ z.2 → winding P z = winding K z)
    (hY : ∀ t ∈ Ioo (v 0).1 (v n).1, (t,Y) ∉ K.boundary ℝ)
    {i : ℕ} (hi : i < k) (hf : (g i).2 = (g (i+1)).2) :
    let R : MarkedRectangle :=
      ⟨(g i).1,(g (i+1)).1,(g i).2,Y,hx i hi,ht i hi.le,true,true⟩
    R.carrier ⊆ polygonDisk P ∧ R.HasEndIn (P.boundary ℝ) := by
  intro R
  constructor
  · refine (carrier_subset_closure_inner R).trans (closure_minimal ?_ (closed_disk hs))
    rintro ⟨x,y⟩ ⟨hx',hy'⟩
    change x ∈ Ioo (g i).1 (g (i+1)).1 at hx'
    change y ∈ Ioo (g i).2 Y at hy'
    have hlo : (v 0).1 < x := by
      rw [h0]
      rcases Nat.eq_zero_or_pos i with e|e
      · rw [e] at hx'; exact hx'.1
      exact (graph_strict hx e hi.le).trans hx'.1
    have hhi : x < (v n).1 := by
      rw [hn]
      rcases (show i+1 ≤ k from hi).eq_or_lt with e|e
      · rw [← e];exact hx'.2
      exact hx'.2.trans (graph_strict hx e le_rfl)
    have hp : (x,Y) ∈ polygonDisk K := by
      apply h.seam 0 (by omega) n le_rfl
      rw [segment_horizontal]
      exact ⟨mem_uIcc.mpr (Or.inl ⟨hlo.le,hhi.le⟩),rfl⟩
    apply seam_column hs hy'.2
    · rw [hwnd _ le_rfl]
      exact (mem_polygonDisk_iff_winding h.simple (hY _ ⟨hlo,hhi⟩)).mp hp
    intro t hty hpt
    have ht' := hy'.1.trans_le hty.1
    rcases (he _).mp hpt with hz|hz
    · rcases legs_cases.mp hz with e|e|e
      · have := segment_x e;grind
      · exact ht'.ne (segment_flat hf (graph_unique hx hi hx' e)).1.symm
      · have := segment_x e;grind
    rcases hty.2.eq_or_lt with rfl|hu
    · exact hY _ ⟨hlo,hhi⟩ (hw _ hz)
    exact (pocket h.simple hb hy (fun z e => Or.inl (h.follows z e))
      (by rw [segment_symm];exact hl.toSegment) hr.toSegment (h.seam n le_rfl 0 (by omega))
      hlo hhi hu (fun u hu' => (hc _ (flat_on_chain hi hf (Ioo_subset_Icc_self hx')) u hu').trans ht')).2
        (hw _ hz)
  · change (Icc _ _ ×ˢ {_} ⊆ P.boundary ℝ) ∨ _
    left
    rintro ⟨x,y⟩ ⟨hx',hy'⟩
    change y = (g i).2 at hy'
    subst y
    exact (he _).mpr (Or.inl (legs_cases.mpr (Or.inr (Or.inl (flat_on_chain hi hf hx')))))

end SquareRootLimitPolyominoSitePerimeter.Regular
