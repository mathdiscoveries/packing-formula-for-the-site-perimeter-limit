/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Kept

/-!
# Vertical rectangles in adjacent strips

A band of paid rectangles records the area and width totals and
compatibility with every retained rectangle. Concatenation along
the transverse axis preserves these properties.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {a k : ℕ} {Q : Packing a k} {d l r : ℝ}

/-- Rectangles left in place transversely. -/
def stays (R : MarkedRectangle) : Prop := R.vertical = false ∨ R.free = true

/-- Data for a vertical family of paid replacements. -/
structure Band (Q : Packing a k) (d l r : ℝ) where
  ι : Type
  fin : Fintype ι
  box : ι → MarkedRectangle
  paid : ∀ i, (box i).free = false
  vert : ∀ i, (box i).vertical = true
  range : ∀ i, l ≤ (box i).x₀ ∧ (box i).x₁ ≤ r
  inside : ∀ i, (box i).carrier ⊆ polygonDisk Q.polygon
  disj : ∀ i j, i ≠ j → Disjoint (box i).inner (box j).inner
  avoid : ∀ i j, stays (Q.rect j) → ∀ S, Kept Q.polygon d (Q.rect j) S →
    Disjoint (box i).inner S.inner

attribute [instance] Band.fin

noncomputable def Band.area (B : Band Q d l r) := ∑ i, (B.box i).area
noncomputable def Band.width (B : Band Q d l r) := ∑ i, (B.box i).width
noncomputable def Band.size (B : Band Q d l r) := Fintype.card B.ι

def emptyBand (Q : Packing a k) (d l r : ℝ) : Band Q d l r :=
  ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,fun i => i.elim,fun i => i.elim,
    fun i => i.elim,fun i => i.elim,fun i => i.elim⟩

theorem ordered_disjoint {i j : ℕ} {m : ℕ} {x : ℕ → ℝ}
    (hx : ∀ i < m, x i ≤ x (i+1)) (hi : i < j) (hj : j ≤ m) : x (i+1) ≤ x j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
    · rw [he]
    exact (ih he (by omega)).trans (hx j hj)

theorem Band.gather {m : ℕ} {x : ℕ → ℝ}
    (hx : ∀ i < m, x i ≤ x (i+1)) (hl : l ≤ x 0) (hr : x m ≤ r)
    (B : ∀ j : Fin m, Band Q d (x j) (x (j.val+1))) :
    ∃ T : Band Q d l r, T.size = ∑ j, (B j).size ∧
      T.area = ∑ j, (B j).area ∧ T.width = ∑ j, (B j).width := by
  let I := Σ j, (B j).ι
  let f := fun i : I => (B i.1).box i.2
  have hrange (i : I) : l ≤ (f i).x₀ ∧ (f i).x₁ ≤ r := by
    obtain ⟨u,v⟩ := (B i.1).range i.2
    have h1 : x 0 ≤ x i.1 := by
      rcases Nat.eq_zero_or_pos i.1.val with he|he
      · rw [he]
      exact (hx _ (by omega)).trans (ordered_disjoint hx he i.1.isLt.le)
    have h2 : x (i.1.val+1) ≤ x m := ordered_disjoint hx i.1.isLt le_rfl
    exact ⟨hl.trans (h1.trans u),v.trans (h2.trans hr)⟩
  have sep (i j : I) (h : i.1 < j.1) : Disjoint (f i).inner (f j).inner := by
    have h' : (f i).x₁ ≤ (f j).x₀ := ((B i.1).range i.2).2.trans
      ((ordered_disjoint hx h j.1.isLt.le).trans ((B j.1).range j.2).1)
    exact Set.disjoint_left.mpr fun _ hi hj => (hi.1.2.trans_le h').not_ge hj.1.1.le
  have hd (i j : I) (h : i ≠ j) : Disjoint (f i).inner (f j).inner := by
    rcases lt_trichotomy i.1 j.1 with e|e|e
    · exact sep i j e
    · obtain ⟨i,u⟩ := i
      obtain ⟨j,v⟩ := j
      change i = j at e
      subst j
      exact (B i).disj u v (fun he => h (congrArg (Sigma.mk i) he))
    exact (sep j i e).symm
  let T : Band Q d l r := ⟨I,inferInstance,f,fun i => (B i.1).paid i.2,
    fun i => (B i.1).vert i.2,hrange,fun i => (B i.1).inside i.2,hd,
    fun i => (B i.1).avoid i.2⟩
  exact ⟨T,Fintype.card_sigma,Fintype.sum_sigma (fun i => (f i).area),
    Fintype.sum_sigma (fun i => (f i).width)⟩

theorem Band.slot {D : Finset ℝ} (h : Controls Q.polygon D d) (hd : 0 ≤ d)
    (hg : Guards Q D) (hc : Clear D l r) (hm : r-l ≤ d)
    (hlong : ∀ i, 2*d < (Q.rect i).long)
    {u v x : ℝ} (hu : u < v) (hl : l ≤ u) (hr : v ≤ r) (hx : x ∈ Set.Ioo l r) :
    ∃ T : Band Q d u v, T.size = (paidAt Q x).card ∧
      T.area = (v-u) * ∑ i ∈ paidAt Q x, ((Q.rect i).long - 2*d) ∧
      T.width = (v-u) * (paidAt Q x).card := by
  let I := ↥(paidAt Q x)
  have vert (i : I) := (paidAt_iff.mp i.property).1
  have hy (i : I) : (Q.rect i).y₀+d < (Q.rect i).y₁-d := by
    have := hlong i
    rw [MarkedRectangle.long,ite_eq_left (vert i)] at this
    linarith
  let f := fun i : I => copy (Q.rect i) d u v hu (hy i)
  have sep (i j : I) (e : i ≠ j) : Disjoint (f i).inner (f j).inner := by
    apply Set.disjoint_left.mpr
    rintro ⟨z,y⟩ ⟨_,h1⟩ ⟨_,h2⟩
    have key (a : I) (ha : y ∈ Set.Ioo (f a).y₀ (f a).y₁) : (x,y) ∈ (Q.rect a).inner := by
      change (Q.rect a).y₀+d < y ∧ y < (Q.rect a).y₁-d at ha
      exact ⟨(paidAt_iff.mp a.property).2.1,by constructor <;> linarith⟩
    exact Set.disjoint_left.mp (Q.disjoint i j (fun h => e (Subtype.ext h))) (key i h1) (key j h2)
  let T : Band Q d u v := ⟨I,inferInstance,f,fun _ => rfl,fun _ => rfl,fun _ => ⟨le_rfl,le_rfl⟩,
    fun i => copy_inside Q h hd hc hx i.property hu hl hr (hy i),sep,
    fun i _ hj _ hs => copy_avoids Q h hd hg hc hm hx i.property hu hl hr (hy i) hj hs⟩
  refine ⟨T,Fintype.card_coe _,?_,?_⟩
  · rw [← sum_coe_sort (paidAt Q x),mul_sum]
    change ∑ i : I, (f i).area = _
    refine sum_congr rfl fun i _ => ?_
    rw [MarkedRectangle.long,ite_eq_left (vert i)]
    unfold f copy MarkedRectangle.area
    dsimp;ring
  · change (∑ _ : I, (v-u)) = _
    simp [I,mul_comm,sub_mul]

end SquareRootLimitPolyominoSitePerimeter.Regular
