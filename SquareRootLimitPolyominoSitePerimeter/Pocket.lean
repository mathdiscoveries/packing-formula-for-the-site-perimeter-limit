/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Windows

/-!
# Interior of a pocket bounded by two fibers

A closed polygonal walk contained in a simple polygonal disk has
zero winding outside the disk. Close a short arc by two vertical
segments and a horizontal seam. Between the arc and the seam this
loop has nonzero winding, even when the arc backtracks in projection.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Metric Filter Topology Num Round
variable {a b : ℕ} {K : Polygon (ℝ × ℝ) a} {P : Polygon (ℝ × ℝ) b}

theorem enclosed {z : ℝ × ℝ} (hin : P.boundary ℝ ⊆ polygonDisk K)
    (hw : winding P z ≠ 0) : z ∈ polygonDisk K := by
  by_contra hz
  have hb : z ∈ (K.boundary ℝ)ᶜ := fun h => hz (Or.inl h)
  let C := connectedComponentIn (K.boundary ℝ)ᶜ z
  have hu : ¬ Bornology.IsBounded C := fun h => hz (Or.inr ⟨hb,h⟩)
  have hc : C ⊆ (P.boundary ℝ)ᶜ := by
    intro w h h'
    rcases hin h' with h1|⟨-,h1⟩
    · exact connectedComponentIn_subset _ _ h h1
    have he : connectedComponentIn (K.boundary ℝ)ᶜ w = C := (connectedComponentIn_eq h).symm
    exact hu (he ▸ h1)
  obtain ⟨R,_,hR⟩ := exists_outer P
  apply hu
  refine (isBounded_closedBall (x := (0:ℝ × ℝ)) (r := R)).subset ?_
  apply Subset.trans _ (compl_outer_subset R)
  intro w h h'
  exact hw ((winding_const P isPreconnected_connectedComponentIn hc
    (mem_connectedComponentIn hb) h).trans (hR w h'))

theorem enclosed_off {z : ℝ × ℝ} (hs : IsSimplePolygon K)
    (hin : P.boundary ℝ ⊆ polygonDisk K)
    (hz : z ∉ P.boundary ℝ) (hw : winding P z ≠ 0) : z ∉ K.boundary ℝ := by
  intro hb
  have h : ∀ᶠ w in 𝓝 z, w ∈ polygonDisk K := by
    filter_upwards [winding_locallyConstant P hz] with w he
    exact enclosed hin (he.trans_ne hw)
  obtain ⟨w,h1,h2⟩ := mem_closure_iff_nhds.mp (boundary_subset_closure_compl hs hb)
    (polygonDisk K) h
  exact h2 h1

/-- A chain closed at the top by a horizontal segment at height Y. -/
def arch (v : ℕ → ℝ × ℝ) (n : ℕ) (Y : ℝ) (i : ℕ) :=
  if i ≤ n then v i else if i = n+1 then ((v n).1,Y) else
    if i = n+2 then ((v 0).1,Y) else v 0

theorem arch_loop (v : ℕ → ℝ × ℝ) (n : ℕ) (Y : ℝ) :
    arch v n Y (n+3) = arch v n Y 0 := by simp [arch]

/-- Membership in the union of the segments of an open chain. -/
def OnChain (v : ℕ → ℝ × ℝ) (n : ℕ) (p : ℝ × ℝ) : Prop :=
  ∃ i < n, p ∈ segment ℝ (v i) (v (i+1))

theorem arch_cases {v : ℕ → ℝ × ℝ} {n : ℕ} {Y : ℝ} {p : ℝ × ℝ}
    (h : p ∈ (chainPoly (arch v n Y) (n+3)).boundary ℝ) :
    OnChain v n p ∨ p ∈ segment ℝ (v n) ((v n).1,Y) ∨
    p ∈ segment ℝ ((v n).1,Y) ((v 0).1,Y) ∨ p ∈ segment ℝ ((v 0).1,Y) (v 0) := by
  obtain ⟨i,hi,hp⟩ := (mem_chain_boundary (arch_loop v n Y) _).mp h
  by_cases e : i < n
  · left; exact ⟨i,e,by simpa [arch,e.le,show i+1 ≤ n from e] using hp⟩
  right
  have : i = n ∨ i = n+1 ∨ i = n+2 := by omega
  rcases this with rfl|rfl|rfl
  · left;simpa [arch] using hp
  · right;left;simpa [arch] using hp
  · right;right;simpa [arch] using hp

theorem arch_wind {v : ℕ → ℝ × ℝ} {n : ℕ} {Y x B : ℝ}
    (hv : ∀ i ≤ n, (v i).2 ≤ B) (hy : B < Y)
    (hx : (v 0).1 < x) (hx' : x < (v n).1) :
    winding (chainPoly (arch v n Y) (n+3)) (x,B) = 1 := by
  rw [winding_chainPoly (arch_loop v n Y),chainWind,Nat.Ico_zero_eq_range,
    Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ]
  have he : ∑ i ∈ Finset.range n, edgeWind (arch v n Y i) (arch v n Y (i+1)) (x,B) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have h := Finset.mem_range.mp hi
    rw [arch,arch,ite_eq_left h.le,ite_eq_left (show i+1 ≤ n from h)]
    have := hv i h.le
    have := hv (i+1) h
    unfold edgeWind
    split_ifs <;> grind
  rw [he]
  simp only [arch,le_refl,ite_true,Nat.not_succ_le_self,ite_false]
  have h1 := hv 0 (Nat.zero_le _)
  have h2 := hv n le_rfl
  have h3 := mul_neg_of_pos_of_neg (sub_pos.mpr (h2.trans_lt hy)) (sub_neg.mpr hx')
  have h4 := mul_neg_of_neg_of_pos (sub_neg.mpr (h1.trans_lt hy)) (sub_pos.mpr hx)
  simp [edgeWind,h1,h2,hy,hy.not_ge,h1.not_gt,h3,h4.le]

theorem pocket {v : ℕ → ℝ × ℝ} {n : ℕ} {Y x B y : ℝ}
    (hs : IsSimplePolygon K) (hv : ∀ i ≤ n, (v i).2 < B) (hy : B < Y)
    (hγ : ∀ p, OnChain v n p → p ∈ polygonDisk K)
    (hl : segment ℝ ((v 0).1,Y) (v 0) ⊆ polygonDisk K)
    (hr : segment ℝ (v n) ((v n).1,Y) ⊆ polygonDisk K)
    (ht : segment ℝ ((v n).1,Y) ((v 0).1,Y) ⊆ polygonDisk K)
    (hx : (v 0).1 < x) (hx' : x < (v n).1) (hu : y < Y)
    (h : ∀ w : ℝ, OnChain v n (x,w) → w < y) :
    (x,y) ∈ polygonDisk K ∧ (x,y) ∉ K.boundary ℝ := by
  let P := chainPoly (arch v n Y) (n+3)
  have hin : P.boundary ℝ ⊆ polygonDisk K := by
    intro p hp
    rcases arch_cases hp with h1|h1|h1|h1
    · exact hγ _ h1
    · exact hr h1
    · exact ht h1
    · exact hl h1
  let Z := segment ℝ (x,y) (x,B)
  have hZ : Z ⊆ (P.boundary ℝ)ᶜ := by
    rintro ⟨u,w⟩ hp he
    have e : u = x := by have := segment_x hp;grind
    subst u
    have hw := segment_y hp
    rcases arch_cases he with hc|hc|hc|hc
    · have h1 := h w hc
      obtain ⟨i,hi,hh⟩ := hc
      have := segment_y hh
      have := hv _ hi.le
      have := hv (i+1) hi
      grind
    · have := segment_x hc;grind
    · have := segment_y hc;grind
    · have := segment_x hc;grind
  have hw : winding P (x,y) ≠ 0 := by
    rw [winding_const P (convex_segment _ _).isPreconnected hZ
      (left_mem_segment _ _ _) (right_mem_segment _ _ _),arch_wind (fun i hi => (hv i hi).le) hy hx hx']
    norm_num
  exact ⟨enclosed hin hw,enclosed_off hs hin (hZ (left_mem_segment _ _ _)) hw⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
