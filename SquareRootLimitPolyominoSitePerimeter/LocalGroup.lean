/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.StrictProfiles

/-!
# One group on one transverse interval

For a short arc satisfying the chord error and slope conditions,
replace it by a graph on a strictly advancing layout. The marked
slots give free rectangles to the seam. The only increase over
the old arc length is bounded by the two connector heights.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round
variable {a k n m : ℕ} {K : Polygon (ℝ × ℝ) a} {v w : ℕ → ℝ × ℝ}
  {ι β : Type} [Fintype ι] {p : ι → β} {wt : ι → ℝ} {x : ℕ → ℝ} {label : ℕ → β}
  {Y B c A s δ η : ℝ}

theorem Layout.local_group
    (h : Layout p wt (v 0).1 (v n).1 c k x label)
    (hs : Function.Surjective p) (hw : ∀ i, 0 < wt i) (hc : 0 < c) (f : β → Bool)
    (hbudget : c * (∑ j, if f (p j) then wt j else 0) ≤
      ∑ i ∈ Finset.range n, if (v i).2 = (v (i+1)).2 then dist (v i) (v (i+1)) else 0)
    (ha : ShortArc K v n Y) (hb : ∀ i ≤ n, (v i).2 < B) (hy : B + 30*η < Y)
    (hl : Rises K (v 0) Y) (hr : Rises K (v n) Y)
    (hη : 0 < η) (hd : |(v 0).1-(v n).1| ≤ δ) (hslope : |s| * δ ≤ η)
    (he : ∀ z, OnChain v n z → |z.2-(A+s*z.1)| ≤ 6*η)
    (harc : Arc w m) (h1 : v n = w 0) (h2 : w m = v 0)
    (hwK : ∀ z, OnChain w m z → z ∈ K.boundary ℝ)
    (hsum : ∀ z, winding K z = chainWind v 0 n z + chainWind w 0 m z)
    (hY : ∀ t ∈ Ioo (v 0).1 (v n).1, (t,Y) ∉ K.boundary ℝ) :
    ∃ (P : Polygon (ℝ × ℝ) (k+1+2+m)) (g : ℕ → ℝ × ℝ), IsSimplePolygon P ∧
      polygonLength P ≤ time v n + time w m + 60*η ∧
      (∀ z, OnChain w m z → z ∈ P.boundary ℝ) ∧
      (∀ z : ℝ × ℝ, Y ≤ z.2 → winding P z = winding K z) ∧
      ∀ i < k, f (label i) = true →
        ∃ R : MarkedRectangle, R.vertical = true ∧ R.free = true ∧
          R.x₀ = x i ∧ R.x₁ = x (i+1) ∧ R.y₀ = (g i).2 ∧ R.y₁ = Y ∧
          R.carrier ⊆ polygonDisk P ∧ R.HasEndIn (P.boundary ℝ) := by
  obtain ⟨g,hg0,hgn,hx,hg,hf,ht⟩ := h.flat_graph (δ := 30*η) hs hw hc f
    (q := v) (n := n) rfl rfl hbudget
  have h0 : (v 0).1 = (g 0).1 := by rw [hg0]
  have hn : (v n).1 = (g (k+1)).1 := by rw [hgn]
  have hp : (v 0).2 < (g 0).2 := by rw [hg0];dsimp;linarith
  have hq : (v n).2 < (g (k+1)).2 := by rw [hgn];dsimp;linarith
  have hbt : B < Y := by linarith
  have hv (i) (hi : i ≤ k+1) : (g i).2 < Y := by
    have := hb 0 (by omega)
    have := hb n le_rfl
    rcases mem_uIcc.mp (hg i hi).2 with h|h <;> linarith
  have hlt : (v 0).1 < (v n).1 := by
    rw [h0,hn];exact graph_strict hx (by omega) le_rfl
  have hnp : 0 < n := by
    by_contra! hn
    rw [show n = 0 by omega] at hlt
    exact lt_irrefl _ hlt
  have e1 := he _ ⟨0,hnp,left_mem_segment ..⟩
  have e2 := he (v n) ⟨n-1,by omega,by rw [Nat.sub_add_cancel hnp];exact right_mem_segment ..⟩
  have above (z) (hz : OnChain g (k+1) z) (u) (hu : OnChain v n (z.1,u)) : u < z.2 := by
    have hz' : z.1 ∈ uIcc (v 0).1 (v n).1 := by
      rw [h0,hn,uIcc_of_le (h0 ▸ hn ▸ hlt.le)]
      rcases graph_section (by omega) hx hz with rfl|rfl|h'
      · exact ⟨le_rfl,(graph_strict hx (by omega) le_rfl).le⟩
      · exact ⟨(graph_strict hx (by omega) le_rfl).le,le_rfl⟩
      exact ⟨h'.1.le,h'.2.le⟩
    refine (shifted_gap (z := z.2) (y := u) hz' hd hslope hη (he (z.1,u) hu) e1 e2 ?_).1
    obtain ⟨i,hi,hz⟩ := hz
    exact (convex_uIcc _ _).segment_subset (hg _ hi.le).2 (hg _ hi).2
      ((Prod.segment_subset _ _ hz).2)
  obtain ⟨P,hP,hL,hbdy,hwind⟩ := rejoin_graph ha hb hbt hl hr (by omega) hx h0 hn hp hq hv
    above harc h1 h2 hwK hsum
  refine ⟨P,g,hP,?_,fun z hz => (hbdy z).mpr (Or.inr hz),hwind,?_⟩
  · rw [hL,hg0,hgn];dsimp;linarith
  · intro i hi hfi
    have hi' : i < k+1 := by omega
    have hR := new_port ha hb hbt hl hr hx h0 hn hv above hwK hP hbdy hwind hY hi' (hf i hi hfi)
    exact ⟨⟨_,_,_,_,hx _ hi',hv i hi'.le,true,true⟩,rfl,rfl,(hg i hi'.le).1,
      (hg _ hi').1,rfl,rfl,hR⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
