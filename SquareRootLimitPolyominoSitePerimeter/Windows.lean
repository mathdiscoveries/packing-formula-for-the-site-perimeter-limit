/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.BoundaryPath
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Cuts transverse to the long direction

Project each short arc to the transverse axis and retain its two
extrema. Between consecutive cuts, moving the transverse coordinate
can change the boundary heights by at most the window length, in the
sense of matching every old boundary point to a nearby new one.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set
variable {a k m : ℕ} {K : Polygon (ℝ × ℝ) a}

/-- A finite set of cuts suitable for vertical fibers. -/
def Controls (K : Polygon (ℝ × ℝ) a) (D : Finset ℝ) (d : ℝ) : Prop :=
  ∀ x y z : ℝ, (x,y) ∈ K.boundary ℝ → (∀ c ∈ D, c ∉ uIcc x z) →
    ∃ w : ℝ, (z,w) ∈ K.boundary ℝ ∧ |w-y| ≤ d

theorem cuts (hs : IsSimplePolygon K) (hl : polygonLength K < 1) (hm : 0 < m) :
    ∃ D : Finset ℝ, D.card ≤ 2*m ∧ Controls K D (1/m) := by
  classical
  obtain ⟨γ,h⟩ := traversal hs
  have hp : (0:ℝ) < m := by positivity
  let W := fun i : Fin m => Icc ((i.val:ℝ)/m) ((i.val+1:ℝ)/m)
  have hw (i : Fin m) : (W i).Nonempty :=
    nonempty_Icc.mpr ((div_le_div_iff_of_pos_right hp).mpr (by linarith))
  let f := fun s => (γ s).1
  have hf : Continuous f := h.continuous.fst
  choose l hmin hm₁ using fun i => isCompact_Icc.exists_isMinOn (hw i) hf.continuousOn
  choose r hmax hm₂ using fun i => isCompact_Icc.exists_isMaxOn (hw i) hf.continuousOn
  let L := Finset.univ.image (fun i => f (l i))
  let R := Finset.univ.image (fun i => f (r i))
  have h1 : L.card ≤ m := (Finset.card_image_le).trans (by simp)
  have h2 : R.card ≤ m := (Finset.card_image_le).trans (by simp)
  refine ⟨L ∪ R,(Finset.card_union_le _ _).trans (by omega),?_⟩
  intro x y z hxy hD
  rw [← h.image] at hxy
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := hxy
  have hi : ⌊t*m⌋₊ < m :=
    (Nat.floor_lt (mul_nonneg ht hp.le)).mpr (mul_lt_of_lt_one_left hp (ht'.trans_lt hl))
  let i : Fin m := ⟨_,hi⟩
  have hti : t ∈ W i := ⟨(div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg ht hp.le)),
    (le_div_iff₀ hp).mpr (Nat.lt_floor_add_one _).le⟩
  have zl := hD (f (l i)) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have zr := hD (f (r i)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have lo : f (l i) ≤ x := (hm₁ i hti).trans_eq (congrArg Prod.fst he)
  have hi' : x ≤ f (r i) := (congrArg Prod.fst he.symm).trans_le (hm₂ i hti)
  rw [mem_uIcc] at zl zr
  have hz : z ∈ Icc (f (l i)) (f (r i)) := by rw [mem_Icc];grind
  obtain ⟨s,hs',hsz⟩ := isPreconnected_Icc.intermediate_value (hmin i) (hmax i) hf.continuousOn hz
  refine ⟨(γ s).2,?_,?_⟩
  · rw [← hsz]; exact h.stays s
  have h3 := h.lip s t
  rw [he,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at h3
  apply h3.2.trans
  have e : ((i.val:ℝ)+1)/m = (i.val:ℝ)/m+1/m := add_div _ _ _
  change s ∈ W i at hs'
  simp only [W,mem_Icc] at hs' hti
  rw [abs_le];constructor <;> linarith

theorem packing_cuts (Q : Packing a k) (hQ : Q.cost ≤ 1) (hm : 0 < m) :
    ∃ D : Finset ℝ, D.card ≤ 2*m ∧ Controls Q.polygon D (1/m) := by
  apply cuts Q.simple _ hm
  unfold Packing.cost at hQ
  linarith [Q.paidWidth_nonneg]

/-- A strip with none of the projected cuts. -/
def Clear (D : Finset ℝ) (l r : ℝ) : Prop := ∀ c ∈ D, c ∉ Ioo l r

theorem Controls.move {D : Finset ℝ} {d : ℝ} (h : Controls K D d)
    (hs : IsSimplePolygon K) {l r x y : ℝ}
    (hc : Clear D l r) (hx : x ∈ Ioo l r)
    (hi : (x,y) ∈ polygonDisk K)
    (hv : ∀ w : ℝ, |w-y| ≤ d → (x,w) ∉ K.boundary ℝ)
    {z : ℝ} (hz : z ∈ Ioo l r) :
    (z,y) ∈ polygonDisk K ∧ (z,y) ∉ K.boundary ℝ := by
  let T := (fun a => (a,y)) '' Ioo l r
  have ht : IsPreconnected T := isPreconnected_Ioo.image _ (by fun_prop)
  have hoff : T ⊆ (K.boundary ℝ)ᶜ := by
    rintro _ ⟨u,hu,rfl⟩ h1
    obtain ⟨w,hw,hw'⟩ := h u y x h1 (by
      intro c hcd hcu
      apply hc _ hcd
      rw [mem_uIcc] at hcu
      simp only [mem_Ioo] at hu hx ⊢
      grind)
    exact hv w hw' hw
  have hx' : (x,y) ∈ T := ⟨x,hx,rfl⟩
  have hz' : (z,y) ∈ T := ⟨z,hz,rfl⟩
  refine ⟨(Num.mem_polygonDisk_iff_winding hs (hoff hz')).mpr ?_,hoff hz'⟩
  rw [Num.winding_const K ht hoff hz' hx']
  exact (Num.mem_polygonDisk_iff_winding hs (hoff hx')).mp hi

theorem Controls.vertical (Q : Packing a k) {D : Finset ℝ} {d : ℝ}
    (h : Controls Q.polygon D d) (hd : 0 ≤ d)
    {l r x y : ℝ} (hc : Clear D l r) (hx : x ∈ Ioo l r) (i : Fin k)
    (hi : x ∈ Ioo (Q.rect i).x₀ (Q.rect i).x₁)
    (hy : (Q.rect i).y₀ + d < y) (hy' : y + d < (Q.rect i).y₁)
    {z : ℝ} (hz : z ∈ Ioo l r) :
    (z,y) ∈ polygonDisk Q.polygon ∧ (z,y) ∉ Q.polygon.boundary ℝ := by
  refine h.move Q.simple hc hx (Q.inside i ⟨Ioo_subset_Icc_self hi,by constructor <;> linarith⟩) ?_ hz
  intro w hw hb
  rw [abs_le] at hw
  exact Round.avoid_inner Q i hb ⟨hi,by constructor <;> linarith⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
