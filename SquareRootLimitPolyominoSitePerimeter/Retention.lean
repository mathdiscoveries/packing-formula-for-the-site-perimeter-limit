/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Agreement

/-!
# Containment after a family of local changes

The old winding is preserved on the open interior of a long
rectangle if both sets of arcs miss it and every change fits in
a sufficiently small box. The boundary of the rectangle follows
by closure. A vertically trimmed fiber moved sideways also misses
all the changed arcs when its trimming includes the displacement
of the new boundary.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round Finset Topology
variable {a b k m : ℕ} {K : Polygon (ℝ × ℝ) a} {P : Polygon (ℝ × ℝ) b}

/-- Each changed pair has matching endpoints and stays in a box
with both side lengths at most d. An unchanged pair has no size restriction. -/
def LocalChange (d : ℝ) (v : ℕ → ℝ × ℝ) (n : ℕ) (w : ℕ → ℝ × ℝ) (m : ℕ) : Prop :=
  (v = w ∧ n = m) ∨ (v 0 = w 0 ∧ v n = w m ∧ ∃ l r b t : ℝ, max (r-l) (t-b) ≤ d ∧
      (∀ i ≤ n, v i ∈ Set.Icc l r ×ˢ Set.Icc b t) ∧ (∀ i ≤ m, w i ∈ Set.Icc l r ×ˢ Set.Icc b t))

theorem retain (v w : ℕ → ℕ → ℝ × ℝ) (N M : ℕ → ℕ)
    (hK : IsSimplePolygon K) (hP : IsSimplePolygon P)
    (hv : ∀ z, z ∈ K.boundary ℝ ↔ ∃ i ≤ m, OnChain (v i) (N i) z)
    (hw : ∀ z, z ∈ P.boundary ℝ ↔ ∃ i ≤ m, OnChain (w i) (M i) z)
    (ht : ∀ z, winding K z = ∑ i ∈ Finset.range (m+1), chainWind (v i) 0 (N i) z)
    (ht' : ∀ z, winding P z = ∑ i ∈ Finset.range (m+1), chainWind (w i) 0 (M i) z)
    {d : ℝ} (hc : ∀ i ≤ m, LocalChange d (v i) (N i) (w i) (M i))
    (R : MarkedRectangle) (hl : d < R.long)
    (hr : R.carrier ⊆ polygonDisk K) (ho : ∀ z ∈ R.inner, z ∉ P.boundary ℝ) :
    R.carrier ⊆ polygonDisk P := by
  have hh (z) (hz : z ∈ R.inner) : z ∉ K.boundary ℝ := by
    intro h
    have hp : R.inner ∈ 𝓝 z := (isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz
    obtain ⟨q,hq,hq'⟩ := mem_closure_iff_nhds.mp (boundary_subset_closure_compl hK h) _ hp
    exact hq' (hr ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩)
  refine (carrier_subset_closure_inner R).trans (closure_minimal ?_ (closed_disk hP))
  intro p hp
  apply (mem_polygonDisk_iff_winding hP (ho p hp)).mpr
  have e : winding K p = winding P p := by
    rw [ht,ht']
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rcases hc i hi' with ⟨e1,e2⟩|⟨h0,h1,l,r,B,t,hb,hv',hw'⟩
    · rw [e1,e2]
    exact long_agree R h0 h1 hv' hw' (hb.trans_lt hl)
      (fun z hz h => hh _ hz ((hv _).mpr ⟨i,hi',h⟩))
      (fun z hz h => ho _ hz ((hw _).mpr ⟨i,hi',h⟩)) hp
  rw [← e]
  exact (mem_polygonDisk_iff_winding hK (hh p hp)).mp
    (hr ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩)

theorem moved_core (Q : Packing a k) {D : Finset ℝ} {d e l r x y z : ℝ}
    (h : Controls Q.polygon D d) (hd : 0 ≤ d) (hc : Clear D l r)
    (hx : x ∈ Set.Ioo l r) (hz : z ∈ Set.Ioo l r)
    (i : Fin k) (hi : x ∈ Set.Ioo (Q.rect i).x₀ (Q.rect i).x₁)
    (hy : (Q.rect i).y₀+d+e < y) (hy' : y+e+d < (Q.rect i).y₁)
    (hp : ∀ p ∈ P.boundary ℝ, p ∈ Q.polygon.boundary ℝ ∨
      ∃ q, Move Q.polygon e q p) (he : 0 ≤ e) :
    (z,y) ∉ P.boundary ℝ := by
  intro hb
  rcases hp _ hb with h'|⟨q,hq,hx',he',_⟩
  · exact (h.vertical Q hd hc hx i hi (by linarith) (by linarith) hz).2 h'
  change |y-q.2| ≤ e at he'
  rw [abs_le] at he'
  change q.1 = z at hx'
  exact (h.vertical Q hd hc hx i hi (y := q.2) (by linarith) (by linarith) hz).2
    (by rwa [← hx'])

end SquareRootLimitPolyominoSitePerimeter.Regular
