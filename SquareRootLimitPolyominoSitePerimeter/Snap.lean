/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Subdivide

/-!
# Rounding with one transverse margin

Take ceilings in both coordinates. To test the winding at any interior point
of a retained unit square, test the original loop just above and to the right
of its lower left corner. A margin across the strips keeps a step that crosses
the test height on the same side of the test point after rounding.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Round
open Num Set Filter Topology

/-- Coordinatewise ceiling. -/
noncomputable def snap (p : ℝ × ℝ) : ℤ × ℤ := (⌈p.1⌉,⌈p.2⌉)

theorem snap_short {a b : ℝ × ℝ} (h : dist a b ≤ 1) : King (snap a) (snap b) := by
  have aux : ∀ x y : ℝ, |x-y| ≤ 1 → |⌈y⌉-⌈x⌉| ≤ 1 := by
    intro x y hxy
    rw [abs_le] at hxy ⊢
    have h1 : ⌈x⌉ ≤ ⌈y⌉ + 1 := by
      rw [Int.ceil_le]; push_cast; linarith [Int.le_ceil y]
    have h2 : ⌈y⌉ ≤ ⌈x⌉ + 1 := by
      rw [Int.ceil_le]; push_cast; linarith [Int.le_ceil x]
    omega
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at h
  exact ⟨aux _ _ h.1,aux _ _ h.2⟩

/-- The integer square lies in the rounded box, with a margin on one axis. -/
def Safe (r : MarkedRectangle) (i j : ℤ) : Prop :=
  r.x₀ ≤ i ∧ (i:ℝ) < r.x₁ ∧ r.y₀ ≤ j ∧ (j:ℝ) < r.y₁ ∧
    r.x₀ + 3 < r.x₁ ∧ r.y₀ + 3 < r.y₁ ∧
    (r.x₀ + 1 < i ∧ (i:ℝ) + 1 < r.x₁ ∨ r.y₀ + 1 < j ∧ (j:ℝ) + 1 < r.y₁)

theorem edgeWind_side {a b q : ℝ × ℝ} (h : q.1 < a.1 ↔ q.1 < b.1) :
    edgeWind a b q = if q.1 < a.1 then up b q - up a q else 0 := by
  split
  · rename_i ha
    have hb := h.mp ha
    apply edgeWind_right
    intro x hx
    have e := segment_x hx
    change _ ∧ x ≤ _ ∨ _ ∧ x ≤ _ at e
    rcases e with e|e <;> exact lt_of_lt_of_le (by assumption) e.1
  · rename_i ha
    have hb := not_lt.mp (mt h.mpr ha)
    have ha' := not_lt.mp ha
    apply edgeWind_left
    intro x hx
    rcases segment_x hx with e|e
    · exact e.2.trans hb
    · exact e.2.trans ha'

theorem side_test {x u v : ℝ} {i : ℤ} (h : (i:ℝ) < u) (h' : u < (i:ℝ)+1)
    (e : v < x ↔ (i:ℝ) < x) : u < (↑⌈x⌉ : ℝ) ↔ v < x := by
  rw [e,← Int.lt_ceil]
  constructor
  · intro h₁
    exact_mod_cast lt_trans h h₁
  · intro h₁
    exact h'.trans_le (by exact_mod_cast (show i+1 ≤ ⌈x⌉ by omega))

theorem snap_edge {a b p q : ℝ × ℝ} {i j : ℤ} {r : MarkedRectangle}
    (hd : dist a b ≤ 1) (hs : Safe r i j)
    (hn : ∀ z ∈ segment ℝ a b, z ∉ r.inner)
    (hp : (i:ℝ) < p.1 ∧ p.1 < (i:ℝ)+1 ∧ (j:ℝ) < p.2 ∧ p.2 < (j:ℝ)+1)
    (ha : (q.1 < a.1 ↔ (i:ℝ) < a.1) ∧ (q.2 < a.2 ↔ (j:ℝ) < a.2))
    (hb : (q.1 < b.1 ↔ (i:ℝ) < b.1) ∧ (q.2 < b.2 ↔ (j:ℝ) < b.2)) :
    edgeWind (toR (snap a)) (toR (snap b)) p = edgeWind a b q := by
  obtain ⟨h1,h2,h3,h4⟩ := hp
  have ex : p.1 < (toR (snap a)).1 ↔ q.1 < a.1 := side_test h1 h2 ha.1
  have ey : p.2 < (toR (snap a)).2 ↔ q.2 < a.2 := side_test h3 h4 ha.2
  have fx : p.1 < (toR (snap b)).1 ↔ q.1 < b.1 := side_test h1 h2 hb.1
  have fy : p.2 < (toR (snap b)).2 ↔ q.2 < b.2 := side_test h3 h4 hb.2
  by_cases h : q.2 < a.2 ↔ q.2 < b.2
  · have hz : ∀ x y z : ℝ × ℝ, (z.2 < x.2 ↔ z.2 < y.2) → edgeWind x y z = 0 := by
      intro x y z hxy
      unfold edgeWind
      split_ifs <;> first | rfl | grind
    rw [hz _ _ _ (ey.trans (h.trans fy.symm)),hz a b q h]
  have hx : q.1 < a.1 ↔ q.1 < b.1 := by
    rw [ha.1,hb.1]
    rw [ha.2,hb.2] at h
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff,abs_le,abs_le] at hd
    have hna := hn a (left_mem_segment _ _ _)
    have hnb := hn b (right_mem_segment _ _ _)
    simp only [MarkedRectangle.inner,mem_prod,mem_Ioo] at hna hnb
    unfold Safe at hs
    grind
  rw [edgeWind_side (ex.trans (hx.trans fx.symm)),edgeWind_side hx]
  simp only [ex,up,ey,fy]

theorem ctr_bounds (i j : ℤ) (s : Side) :
    (i:ℝ) < (ctr (i,j,s)).1 ∧ (ctr (i,j,s)).1 < (i:ℝ)+1 ∧
    (j:ℝ) < (ctr (i,j,s)).2 ∧ (ctr (i,j,s)).2 < (j:ℝ)+1 := by
  cases s <;> simp only [ctr] <;> constructor <;> first | linarith | constructor <;> first | linarith | constructor <;> linarith

theorem avoid_inner {n k : ℕ} (Q : Packing n k) (a : Fin k) {z : ℝ × ℝ}
    (h : z ∈ Q.polygon.boundary ℝ) : z ∉ (Q.rect a).inner := by
  intro hz
  obtain ⟨p,hp,hp'⟩ := mem_closure_iff.mp (boundary_subset_closure_compl Q.simple h) _
    (isOpen_Ioo.prod isOpen_Ioo) hz
  exact hp' (Q.inside a ⟨Ioo_subset_Icc_self hp.1,Ioo_subset_Icc_self hp.2⟩)

theorem sample_wind {n k m : ℕ} {v : ℕ → ℝ × ℝ} (Q : Packing n k) (h : Samples Q.polygon v m)
    (a : Fin k) {i j : ℤ} (hs : Safe (Q.rect a) i j) (s : Side) :
    winding (walkPoly (fun l => snap (v l)) m) (ctr (i,j,s)) ≠ 0 := by
  let r := Q.rect a
  have aux (x y : ℝ) : ∀ᶠ d in 𝓝[>] (0:ℝ), x+d < y ↔ x < y := by
    by_cases e : x < y
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr e))] with d hd
      exact iff_of_true (by change d < y-x at hd; linarith) e
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact iff_of_false (by change 0 < d at hd; linarith) e
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ l : Fin (m+1),
      ((i:ℝ)+d < (v l).1 ↔ (i:ℝ) < (v l).1) ∧ ((j:ℝ)+d < (v l).2 ↔ (j:ℝ) < (v l).2) := by
    rw [eventually_all]
    exact fun l => (aux _ _).and (aux _ _)
  obtain ⟨d,hv,hx,hy,hd⟩ := (he.and ((aux i r.x₁).and ((aux j r.y₁).and
    (show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin)))).exists
  let q : ℝ × ℝ := (i+d,j+d)
  have hq : q ∈ (Q.rect a).inner :=
    ⟨⟨lt_add_of_le_of_pos hs.1 hd,hx.mpr hs.2.1⟩,
      ⟨lt_add_of_le_of_pos hs.2.2.1 hd,hy.mpr hs.2.2.2.1⟩⟩
  have hn : q ∉ Q.polygon.boundary ℝ := fun e => avoid_inner Q a e hq
  have hi := (mem_polygonDisk_iff_winding Q.simple hn).mp
    (Q.inside a ⟨Ioo_subset_Icc_self hq.1,Ioo_subset_Icc_self hq.2⟩)
  rw [← h.wind q] at hi
  rw [walkPoly,winding_chainPoly (by simp [h.loop])]
  apply ne_of_eq_of_ne _ hi
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' := (Finset.mem_Ico.mp hl).2
  exact snap_edge (h.short l hl') hs (fun _ e => avoid_inner Q a (h.onSide l hl' e))
    (ctr_bounds i j s) (hv ⟨l,by omega⟩) (hv ⟨l+1,by omega⟩)

end SquareRootLimitPolyominoSitePerimeter.Round
