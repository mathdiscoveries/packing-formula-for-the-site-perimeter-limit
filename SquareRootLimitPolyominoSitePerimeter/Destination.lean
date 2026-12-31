/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Contacts

/-!
# Which side a vertical fiber can reach

A long vertical fiber with an end on an intervening boundary arc
has to pass through the seam. Winding propagates along the fiber
until the seam, since neither stem lies on its vertical line.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Filter Topology Num Round
variable {a k n m : ℕ} {v w : ℕ → ℝ × ℝ} {Y L B x y : ℝ}

theorem arch_low (hl : ∀ i ≤ n, L ≤ (v i).2) (hy : L ≤ Y) (he : y < L) :
    winding (chainPoly (arch v n Y) (n+3)) (x,y) = 0 := by
  have h (i) (hi : i ≤ n+3) : L ≤ (arch v n Y i).2 := by
    unfold arch
    split
    · exact hl _ (by omega)
    split
    · exact hy
    split
    · exact hy
    exact hl _ (by omega)
  rw [winding_chainPoly (arch_loop v n Y)]
  apply chainWind_left
  intro i _ hi u hu
  have := h _ hi.le
  have := h _ hi
  have := segment_y hu
  grind

theorem arch_high (hv : ∀ i ≤ n, (v i).2 < B) (hy : B < Y)
    (hx : (v 0).1 < (v n).1)
    (he : winding (chainPoly (arch v n Y) (n+3)) (x,B) ≠ 0) :
    x ∈ Icc (v 0).1 (v n).1 := by
  have ht (i) (hi : i < n+3) (u)
      (hu : (u,B) ∈ segment ℝ (arch v n Y i) (arch v n Y (i+1))) :
      u ∈ Icc (v 0).1 (v n).1 := by
    have h : (u,B) ∈ (chainPoly (arch v n Y) (n+3)).boundary ℝ :=
      (mem_chain_boundary (arch_loop v n Y) _).mpr ⟨i,hi,hu⟩
    rcases arch_cases h with ⟨j,hj,e⟩|e|e|e
    · have := hv _ hj.le
      have := hv _ hj
      have := segment_y e
      grind
    · have := segment_x e;rw [mem_Icc];grind
    · have := segment_y e;grind
    · have := segment_x e;rw [mem_Icc];grind
  rw [winding_chainPoly (arch_loop v n Y)] at he
  constructor
  · by_contra! h
    apply he
    rw [chainWind_right (Nat.zero_le _) (fun i _ hi u hu => h.trans_le (ht i hi u hu).1),
      arch_loop,sub_self]
  · by_contra! h
    exact he (chainWind_left fun i _ hi u hu => ((ht i hi u hu).2.trans h.le))

theorem vertical_destination (Q : Packing a k)
    (hl : ∀ i ≤ n, L ≤ (v i).2) (hv : ∀ i ≤ n, (v i).2 < B) (hy : B < Y)
    (hx : (v 0).1 < (v n).1)
    (hf : ∀ p, OnChain v n p → p ∈ Q.polygon.boundary ℝ)
    (h1 : v 0 = w m) (h2 : v n = w 0)
    (hs : ∀ z, winding Q.polygon z = chainWind v 0 n z + chainWind w 0 m z)
    (hi : (chainPoly (arch w m Y) (m+3)).boundary ℝ ⊆ polygonDisk Q.polygon)
    (j : Fin k) (hj : (Q.rect j).vertical = true) (hw : Y-L < (Q.rect j).long)
    (hp : OnChain v n (x,y)) (he : (x,y) ∉ (chainPoly (arch w m Y) (m+3)).boundary ℝ)
    (hlx : x ≠ (v 0).1) (hrx : x ≠ (v n).1)
    (hix : x ∈ Ioo (Q.rect j).x₀ (Q.rect j).x₁)
    (hiy : y ∈ Icc (Q.rect j).y₀ (Q.rect j).y₁) :
    y = (Q.rect j).y₀ ∧ Y < (Q.rect j).y₁ ∧ x ∈ Ioo (v 0).1 (v n).1 := by
  let P := chainPoly (arch v n Y) (n+3)
  let C := chainPoly (arch w m Y) (m+3)
  let U := Ioo (Q.rect j).y₀ (Q.rect j).y₁
  have hb : winding C (x,y) = 0 := by
    by_contra he'
    exact enclosed_off Q.simple hi he he' (hf _ hp)
  have hu : y < B := by
    obtain ⟨i,h,e⟩ := hp
    have := hv _ h.le
    have := hv _ h
    have := segment_y e
    grind
  have hN : ∀ᶠ t in 𝓝 y, t < Y ∧ winding C (x,t) = 0 := by
    have hc : Continuous (fun t : ℝ => (x,t)) := by fun_prop
    filter_upwards [gt_mem_nhds (hu.trans hy),hc.continuousAt.eventually
      (winding_locallyConstant C he)] with t ht he'
    exact ⟨ht,he'.trans hb⟩
  have hcl : y ∈ closure U := by unfold U;rw [closure_Ioo (Q.rect j).hy.ne];exact hiy
  obtain ⟨t,⟨ht,hc⟩,hU⟩ := mem_closure_iff_nhds.mp hcl _ hN
  have hz : winding P (x,t) ≠ 0 := by
    have htz : (x,t) ∈ (Q.rect j).inner := ⟨hix,hU⟩
    have hd := (mem_polygonDisk_iff_winding Q.simple
      (fun h => avoid_inner Q j h htz)).mp (Q.inside j ⟨Ioo_subset_Icc_self hix,Ioo_subset_Icc_self hU⟩)
    rw [hs,← arch_add h1 h2 Y,hc,add_zero] at hd
    exact hd
  have hwind (s) (hu' : s ∈ U) (hs' : s < Y) : winding P (x,s) ≠ 0 := by
    let T := (fun u => (x,u)) '' (U ∩ Iio Y)
    have hT : IsPreconnected T :=
      ((convex_Ioo _ _).inter (convex_Iio _)).isPreconnected.image _ (by fun_prop)
    have hoff : T ⊆ (P.boundary ℝ)ᶜ := by
      rintro _ ⟨u,⟨hu',huY⟩,rfl⟩ e
      change u < Y at huY
      rcases arch_cases e with h|h|h|h
      · exact avoid_inner Q j (hf _ h) ⟨hix,hu'⟩
      · have := segment_x h;grind
      · have := segment_y h;grind
      · have := segment_x h;grind
    rwa [winding_const P hT hoff (show (x,s) ∈ T from ⟨s,⟨hu',hs'⟩,rfl⟩)
      (show (x,t) ∈ T from ⟨t,⟨hU,ht⟩,rfl⟩)]
  have hlow : L ≤ (Q.rect j).y₀ := by
    have hLY := (hl 0 (by omega)).trans ((hv 0 (by omega)).trans hy).le
    by_contra! e
    obtain ⟨s,hs1,hs2⟩ := exists_between (lt_min e (Q.rect j).hy)
    exact hwind s ⟨hs1,(lt_min_iff.mp hs2).2⟩ ((lt_min_iff.mp hs2).1.trans_le hLY)
      (arch_low hl hLY (lt_min_iff.mp hs2).1)
  rw [MarkedRectangle.long,ite_eq_left hj] at hw
  have htop : Y < (Q.rect j).y₁ := by linarith
  have hleft : (Q.rect j).y₀ ≤ y := hiy.1
  have ha := arch_high hv hy hx (hwind B ⟨hleft.trans_lt hu,hy.trans htop⟩ hy)
  refine ⟨?_,htop,ha.1.lt_of_ne hlx.symm,ha.2.lt_of_ne hrx⟩
  exact hleft.eq_or_lt.elim Eq.symm fun h' =>
    False.elim (avoid_inner Q j (hf _ hp) ⟨hix,h',hu.trans (hy.trans htop)⟩)

end SquareRootLimitPolyominoSitePerimeter.Regular
