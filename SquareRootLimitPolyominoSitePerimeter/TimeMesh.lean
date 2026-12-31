/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Service

/-!
# The mesh of endpoints of disjoint time intervals

Each closed interval that is to be changed becomes one mesh
step. No two changed steps share an endpoint. The initial and
final gaps are both nonempty.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {g : ℕ} {L : ℝ} {s t : Fin g → ℝ}

/-- Time intervals strictly within the traversal and pairwise disjoint. -/
structure Schedule (L : ℝ) (s t : Fin g → ℝ) : Prop where
  start : ∀ j, 0 < s j
  stop : ∀ j, t j < L
  strict : ∀ j, s j < t j
  sep : ∀ i j, i ≠ j → Disjoint (Set.Icc (s i) (t i)) (Set.Icc (s j) (t j))

theorem Schedule.mesh (h : Schedule L s t) (hg : 0 < g) :
    ∃ (m : ℕ) (x : ℕ → ℝ) (κ : Fin g → ℕ) (D : Finset ℝ),
      3 ≤ m ∧ m ≤ 2*g+1 ∧ Mesh D 0 L m x ∧
      ∀ j, κ j < m ∧ x (κ j) = s j ∧ x (κ j+1) = t j := by
  let D := insert 0 (insert L (univ.image s ∪ univ.image t))
  have h1 : 0 ∈ D := mem_insert_self ..
  have h2 : L ∈ D := mem_insert_of_mem (mem_insert_self ..)
  have h3 (j) : s j ∈ D := by simp [D]
  have h4 (j) : t j ∈ D := by simp [D]
  obtain ⟨m,hm⟩ : ∃ m, D.card = m+1 := ⟨D.card-1,by
    have := card_pos.mpr (show D.Nonempty from ⟨0,h1⟩)
    omega⟩
  let e := D.orderEmbOfFin hm
  let x := fun i => if h : i < m+1 then e ⟨i,h⟩ else L
  have hx (i : Fin (m+1)) : x i = e i := dite_eq_left i.isLt
  have hi : ∀ i j, i < j → j ≤ m → x i < x j := by
    intro i j hij hj
    rw [show x i = _ from hx ⟨i,by omega⟩,show x j = _ from hx ⟨j,by omega⟩]
    exact e.strictMono (show (⟨i,by omega⟩ : Fin (m+1)) < ⟨j,by omega⟩ from hij)
  have hmem (z) : z ∈ D ↔ ∃ i ≤ m, x i = z := by
    constructor
    · intro hz
      obtain ⟨i,rfl⟩ := (show z ∈ Set.range e by simp [e,hz])
      exact ⟨i,by omega,hx i⟩
    · rintro ⟨i,hi,rfl⟩
      rw [show x i = _ from hx ⟨i,by omega⟩]; exact orderEmbOfFin_mem ..
  have hL := (h.start ⟨0,hg⟩).trans ((h.strict _).trans (h.stop _))
  have hb (i) (hi : i ≤ m) : 0 ≤ x i ∧ x i ≤ L := by
    have := (hmem _).mpr ⟨i,hi,rfl⟩
    simp only [D,mem_insert,mem_union,mem_image,mem_univ,true_and] at this
    rcases this with h'|h'|⟨j,h'⟩|⟨j,h'⟩
    · exact ⟨h'.ge,h'.le.trans hL.le⟩
    · exact ⟨hL.le.trans h'.ge,h'.le⟩
    · rw [← h'];exact ⟨(h.start _).le,((h.strict _).trans (h.stop _)).le⟩
    rw [← h'];exact ⟨((h.start _).trans (h.strict _)).le,(h.stop _).le⟩
  have H : Mesh D 0 L m x := by
    refine ⟨?_,?_,hi,?_⟩
    · obtain ⟨i,hu,hv⟩ := (hmem _).mp h1
      rcases Nat.eq_zero_or_pos i with rfl|he
      · exact hv
      exact False.elim ((hi _ _ he hu).not_ge (hv.le.trans (hb 0 (by omega)).1))
    · obtain ⟨i,hu,hv⟩ := (hmem _).mp h2
      rcases hu.eq_or_lt with rfl|hu
      · exact hv
      exact False.elim ((hi _ _ hu le_rfl).not_ge ((hb m le_rfl).2.trans hv.ge))
    intro i hu z hz he
    obtain ⟨j,hj,rfl⟩ := (hmem _).mp hz
    rcases lt_trichotomy j i with e|e|e
    · exact he.1.not_ge (hi _ _ e hu.le).le
    · exact he.1.ne (congrArg x e.symm)
    exact he.2.not_ge ((show i+1 ≤ j from e).eq_or_lt.elim
      (fun e => by rw [e]) (fun e => (hi _ _ e hj).le))
  have hD : coordinates x m = D := by
    ext z; simp only [coordinates,mem_image,mem_range,Nat.lt_succ_iff,hmem]
  have clear (j) : Clear (coordinates x m) (s j) (t j) := by
    rw [hD]
    intro z hz he
    simp only [D,mem_insert,mem_union,mem_image,mem_univ,true_and] at hz
    rcases hz with rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩
    · exact he.1.not_ge (h.start _).le
    · exact he.2.not_ge (h.stop _).le
    · have hn : i ≠ j := fun e => he.1.ne (congrArg s e.symm)
      exact Set.disjoint_left.mp (h.sep _ _ hn) ⟨le_rfl,(h.strict _).le⟩ (Set.Ioo_subset_Icc_self he)
    have hn : i ≠ j := fun e => he.2.ne (congrArg t e)
    exact Set.disjoint_left.mp (h.sep _ _ hn) ⟨(h.strict _).le,le_rfl⟩ (Set.Ioo_subset_Icc_self he)
  choose κ hκ using fun j => H.single (by rw [hD];exact h3 j)
    (by rw [hD];exact h4 j) (h.strict j) (clear j)
  refine ⟨m,x,fun j => κ j,D,?_,?_,H,fun j => ⟨(κ j).isLt,hκ j⟩⟩
  · let j : Fin g := ⟨0,hg⟩
    have ha : (κ j).val ≠ 0 := fun he => (h.start j).ne
      (H.first.symm.trans ((congrArg x he.symm).trans (hκ j).1))
    have hb : (κ j).val+1 ≠ m := fun he => (h.stop j).ne
      ((hκ j).2.symm.trans ((congrArg x he).trans H.last))
    omega
  have hu : (univ.image s ∪ univ.image t).card ≤ g+g :=
    (card_union_le ..).trans (add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))
  have hz := card_insert_le L (univ.image s ∪ univ.image t)
  have h0 := card_insert_le 0 (insert L (univ.image s ∪ univ.image t))
  unfold D at hm
  omega

end SquareRootLimitPolyominoSitePerimeter.Regular
