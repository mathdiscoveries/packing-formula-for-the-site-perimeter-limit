/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Fibers
public import Mathlib.Data.Finset.Sort

/-!
# Subdivision of transverse intervals

Split an interval at a given finite set of cuts. Midpoint sampling on
the resulting mesh integrates the indicator of any interval whose
endpoints are among the cuts, ignoring all endpoint conventions.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset

/-- Strict subdivision of [a,b] with all interior cuts present. -/
structure Mesh (D : Finset ℝ) (a b : ℝ) (m : ℕ) (x : ℕ → ℝ) : Prop where
  first : x 0 = a
  last : x m = b
  inc : ∀ i j, i < j → j ≤ m → x i < x j
  clear : ∀ i < m, Clear D (x i) (x (i+1))

theorem mesh (D : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ m ≤ D.card + 1, ∃ x, Mesh D a b m x := by
  let S := insert a (insert b (D.filter fun t => a < t ∧ t < b))
  have ha : a ∈ S := by simp [S]
  have hb : b ∈ S := by simp [S]
  obtain ⟨m,hm⟩ : ∃ m, S.card = m+1 := ⟨S.card-1,by
    have := card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
    omega⟩
  let e := S.orderEmbOfFin hm
  let x := fun i => if h : i < m+1 then e ⟨i,h⟩ else b
  have hx (i : Fin (m+1)) : x i = e i := dite_eq_left i.isLt
  have hi : ∀ i j, i < j → j ≤ m → x i < x j := by
    intro i j hij hj
    rw [show x i = _ from hx ⟨i,by omega⟩,show x j = _ from hx ⟨j,by omega⟩]
    exact e.strictMono (show (⟨i,by omega⟩ : Fin (m+1)) < ⟨j,by omega⟩ from hij)
  have hmem (t) : t ∈ S ↔ ∃ i ≤ m, x i = t := by
    constructor
    · intro ht
      obtain ⟨i,rfl⟩ := (show t ∈ Set.range e by simp [e,ht])
      exact ⟨i,by omega,hx i⟩
    · rintro ⟨i,hi,rfl⟩
      rw [show x i = _ from hx ⟨i,by omega⟩]; exact orderEmbOfFin_mem ..
  have hbounds (i) (hi : i ≤ m) : a ≤ x i ∧ x i ≤ b := by
    have := (hmem _).mpr ⟨i,hi,rfl⟩
    simp only [S,mem_insert,mem_filter] at this
    grind
  have hc : S.card ≤ D.card + 2 := by
    have e1 := card_insert_le a (insert b (D.filter fun t => a < t ∧ t < b))
    have e2 := card_insert_le b (D.filter fun t => a < t ∧ t < b)
    have e3 := card_filter_le D (fun t => a < t ∧ t < b)
    unfold S;omega
  refine ⟨m,by omega,x,?_,?_,hi,?_⟩
  · obtain ⟨i,h1,h2⟩ := (hmem _).mp ha
    rcases Nat.eq_zero_or_pos i with rfl|h
    · exact h2
    exact False.elim ((hi 0 i h h1).not_ge (h2 ▸ (hbounds 0 (by omega)).1))
  · obtain ⟨i,h1,h2⟩ := (hmem _).mp hb
    rcases h1.eq_or_lt with rfl|h
    · exact h2
    exact False.elim ((hi i m h le_rfl).not_ge (h2 ▸ (hbounds m le_rfl).2))
  · intro i hi' t ht h
    have h1 := (hbounds i hi'.le).1.trans_lt h.1
    have h2 := h.2.trans_le (hbounds _ hi').2
    obtain ⟨j,hj,rfl⟩ := (hmem t).mp (by simp [S,ht,h1,h2])
    rcases le_or_gt j i with hji|hji
    · exact h.1.not_ge (hji.eq_or_lt.elim (fun e => by rw [e]) (fun e => (hi _ _ e hi'.le).le))
    exact h.2.not_ge ((show i+1 ≤ j from hji) |>.eq_or_lt.elim
      (fun e => by rw [e]) (fun e => (hi _ _ e hj).le))

/-- Width inside the fixed interval. -/
def portion (a b u v : ℝ) := max u (min b v) - max u (min a v)

variable {a b u v : ℝ} {D : Finset ℝ} {m : ℕ} {x : ℕ → ℝ}

theorem part_single (hab : a < b) (hc : Clear D a b)
    (hu : u ∈ D) (hv : v ∈ D) (he : u < v) :
    portion a b u v = if u < (a+b)/2 ∧ (a+b)/2 < v then b-a else 0 := by
  have e1 := hc u hu
  have e2 := hc v hv
  rw [Set.mem_Ioo] at e1 e2
  simp only [portion,min_def,max_def]
  split_ifs <;> grind

theorem Mesh.integrate (h : Mesh D a b m x)
    (hu : u ∈ D) (hv : v ∈ D) (he : u < v) :
    ∑ i ∈ range m, (if u < (x i+x (i+1))/2 ∧ (x i+x (i+1))/2 < v then
      x (i+1)-x i else 0) = portion a b u v := by
  calc
    _ = ∑ i ∈ range m, portion (x i) (x (i+1)) u v := by
      refine sum_congr rfl fun i hi => ?_
      exact (part_single (h.inc _ _ i.lt_succ_self (mem_range.mp hi))
        (h.clear i (mem_range.mp hi)) hu hv he).symm
    _ = _ := by
      unfold portion
      rw [sum_range_sub (fun i => max u (min (x i) v)),h.first,h.last]

end SquareRootLimitPolyominoSitePerimeter.Regular
