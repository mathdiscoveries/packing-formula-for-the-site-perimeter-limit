/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Separation

/-!
# Contacts on a boundary arc

Closing each of two complementary boundary chains along the
same three segments gives loops whose windings add. Away from
the closing segments, the complementary loop has zero winding
near a boundary point on the first chain. Thus a long horizontal
rectangle cannot even touch that part of the first chain.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Filter Topology Num Round
variable {a k n m : ℕ} {v w : ℕ → ℝ × ℝ} {Y l r : ℝ}

theorem wind_reverse (a b z : ℝ × ℝ) : edgeWind a b z = -edgeWind b a z := by
  have e : (a.1-b.1)*(z.2-b.2)-(a.2-b.2)*(z.1-b.1) =
      -((b.1-a.1)*(z.2-a.2)-(b.2-a.2)*(z.1-a.1)) := by ring
  unfold edgeWind
  rw [e]
  split_ifs <;> first | norm_num1;done | grind

theorem arch_eq (v : ℕ → ℝ × ℝ) (n : ℕ) (Y : ℝ) (z : ℝ × ℝ) :
    winding (chainPoly (arch v n Y) (n+3)) z =
      chainWind v 0 n z + edgeWind (v n) ((v n).1,Y) z +
      edgeWind ((v n).1,Y) ((v 0).1,Y) z + edgeWind ((v 0).1,Y) (v 0) z := by
  rw [winding_chainPoly (arch_loop v n Y),chainWind,chainWind,
    Nat.Ico_zero_eq_range,Nat.Ico_zero_eq_range,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_succ]
  have hh : ∑ i ∈ Finset.range n, edgeWind (arch v n Y i) (arch v n Y (i+1)) z =
      ∑ i ∈ Finset.range n, edgeWind (v i) (v (i+1)) z := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := Finset.mem_range.mp hi
    rw [arch,arch,ite_eq_left h.le,ite_eq_left (show i+1 ≤ n from h)]
  rw [hh]
  simp [arch]

theorem arch_add (hl : v 0 = w m) (hr : v n = w 0) (Y : ℝ) (z : ℝ × ℝ) :
    winding (chainPoly (arch v n Y) (n+3)) z +
    winding (chainPoly (arch w m Y) (m+3)) z =
    chainWind v 0 n z + chainWind w 0 m z := by
  rw [arch_eq,arch_eq,hl,hr,wind_reverse (w 0) _,wind_reverse ((w 0).1,Y) ((w m).1,Y),
    wind_reverse ((w m).1,Y) (w m)]
  ring

theorem arch_zero_horizontal (Q : Packing a k)
    (hv : ∀ i ≤ n, (v i).1 ∈ Icc l r) (h0 : (v 0).2 < Y) (hn : (v n).2 < Y)
    (hf : ∀ p, OnChain v n p → p ∈ Q.polygon.boundary ℝ)
    (hl : Stem Q (v 0) Y) (hr : Stem Q (v n) Y)
    (j : Fin k) (hj : (Q.rect j).vertical = false) (hw : r-l < (Q.rect j).long)
    {z : ℝ × ℝ} (hz : z ∈ (Q.rect j).inner) (hu : z.2 < Y) :
    winding (chainPoly (arch v n Y) (n+3)) z = 0 := by
  obtain ⟨x,y⟩ := z
  by_contra he
  rw [MarkedRectangle.long,ite_eq_right (by simp [hj])] at hw
  refine hw.not_ge (arch_span hv he hz.1 ?_)
  intro u heu he
  have iz : (u,y) ∈ (Q.rect j).inner := ⟨heu,hz.2⟩
  rcases arch_cases he with e|e|e|e
  · exact avoid_inner Q j (hf _ e) iz
  · exact hr.avoids hj iz hn e
  · have := segment_y e;grind
  · rw [segment_symm] at e
    exact hl.avoids hj iz h0 e

theorem horizontal_contact (Q : Packing a k)
    (hv : ∀ i ≤ n, (v i).1 ∈ Icc l r) (h0 : (v 0).2 < Y) (hn : (v n).2 < Y)
    (hf : ∀ p, OnChain v n p → p ∈ Q.polygon.boundary ℝ)
    (hl : Stem Q (v 0) Y) (hr : Stem Q (v n) Y)
    (h1 : v 0 = w m) (h2 : v n = w 0)
    (hs : ∀ z, winding Q.polygon z = chainWind v 0 n z + chainWind w 0 m z)
    (hi : (chainPoly (arch w m Y) (m+3)).boundary ℝ ⊆ polygonDisk Q.polygon)
    (j : Fin k) (hj : (Q.rect j).vertical = false) (hw : r-l < (Q.rect j).long)
    {p : ℝ × ℝ} (hp : OnChain v n p) (hu : p.2 < Y)
    (he : p ∉ (chainPoly (arch w m Y) (m+3)).boundary ℝ) :
    p ∉ (Q.rect j).carrier := by
  intro hp'
  let B := chainPoly (arch w m Y) (m+3)
  have hb : winding B p = 0 := by
    by_contra he'
    exact enclosed_off Q.simple hi he he' (hf _ hp)
  have hN : ∀ᶠ z in 𝓝 p, z.2 < Y ∧ winding B z = 0 := by
    filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hu),
      winding_locallyConstant B he] with z hz hz'
    exact ⟨hz,hz'.trans hb⟩
  obtain ⟨z,⟨hz,hz'⟩,hzr⟩ := mem_closure_iff_nhds.mp (carrier_subset_closure_inner _ hp') _ hN
  have hd := (mem_polygonDisk_iff_winding Q.simple
    (fun h => avoid_inner Q j h hzr)).mp (Q.inside j
      ⟨Ioo_subset_Icc_self hzr.1,Ioo_subset_Icc_self hzr.2⟩)
  apply hd
  rw [hs,← arch_add h1 h2 Y,arch_zero_horizontal Q hv h0 hn hf hl hr j hj hw hzr hz,
    zero_add]
  exact hz'

end SquareRootLimitPolyominoSitePerimeter.Regular
