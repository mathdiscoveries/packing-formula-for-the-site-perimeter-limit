/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Lattice
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.LinearCombination

/-!
# The edges between the triangles

The edges and vertices of the subdivision of the plane into the triangles `Tri`, the edges between a set
of triangles and its complement, and the parity argument: a finite set of edges that has an even number
of edges at every vertex separates the triangles into two classes.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Trace

open Finset

/-- The kinds of edges: horizontal, vertical, and the four half diagonals of a unit square. -/
inductive Kind
  | h | v | sw | se | ne | nw
  deriving DecidableEq

/-- `(i, j, h)` and `(i, j, v)` start at the point `(i, j)` and go east and north. The other four join
the centre of the square `[i, i + 1] × [j, j + 1]` to its corners. -/
abbrev Edge := ℤ × ℤ × Kind

/-- `(i, j, false)` is the point `(i, j)`, and `(i, j, true)` is the centre of the square
`[i, i + 1] × [j, j + 1]`. -/
abbrev Vert := ℤ × ℤ × Bool

/-- The first endpoint. -/
def src : Edge → Vert
  | (i, j, .h) => (i, j, false)
  | (i, j, .v) => (i, j, false)
  | (i, j, .sw) => (i, j, true)
  | (i, j, .se) => (i, j, true)
  | (i, j, .ne) => (i, j, true)
  | (i, j, .nw) => (i, j, true)

/-- The second endpoint. -/
def tgt : Edge → Vert
  | (i, j, .h) => (i + 1, j, false)
  | (i, j, .v) => (i, j + 1, false)
  | (i, j, .sw) => (i, j, false)
  | (i, j, .se) => (i + 1, j, false)
  | (i, j, .ne) => (i + 1, j + 1, false)
  | (i, j, .nw) => (i, j + 1, false)

/-- One of the two triangles at the edge. -/
def lft : Edge → Tri
  | (i, j, .h) => (i, j, .S)
  | (i, j, .v) => (i, j, .W)
  | (i, j, .sw) => (i, j, .W)
  | (i, j, .se) => (i, j, .S)
  | (i, j, .ne) => (i, j, .E)
  | (i, j, .nw) => (i, j, .N)

/-- The other triangle at the edge. -/
def rgt : Edge → Tri
  | (i, j, .h) => (i, j - 1, .N)
  | (i, j, .v) => (i - 1, j, .E)
  | (i, j, .sw) => (i, j, .S)
  | (i, j, .se) => (i, j, .E)
  | (i, j, .ne) => (i, j, .N)
  | (i, j, .nw) => (i, j, .W)

/-- The unordered pair of endpoints. -/
def ends (e : Edge) : Sym2 Vert := s(src e, tgt e)

theorem src_ne_tgt (e : Edge) : src e ≠ tgt e := by
  obtain ⟨i, j, k⟩ := e
  cases k <;> simp [src, tgt]

theorem lft_ne_rgt (e : Edge) : lft e ≠ rgt e := by
  obtain ⟨i, j, k⟩ := e
  cases k <;> simp [lft, rgt]

theorem ends_injective : Function.Injective ends := by
  rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ h
  cases k <;> cases k' <;>
    simp only [ends, src, tgt, Sym2.eq_iff, Prod.mk.injEq, and_true, and_false, false_and, or_false,
      reduceCtorEq] at h ⊢ <;> omega

/-- The edges at a vertex. -/
def incid : Vert → Finset Edge
  | (i, j, false) => {(i, j, .h), (i - 1, j, .h), (i, j, .v), (i, j - 1, .v), (i, j, .sw),
      (i - 1, j, .se), (i - 1, j - 1, .ne), (i, j - 1, .nw)}
  | (i, j, true) => {(i, j, .sw), (i, j, .se), (i, j, .ne), (i, j, .nw)}

theorem mem_incid (e : Edge) (v : Vert) : e ∈ incid v ↔ v = src e ∨ v = tgt e := by
  obtain ⟨i, j, k⟩ := e
  obtain ⟨m, n, b⟩ := v
  cases k <;> cases b <;>
    simp only [incid, src, tgt, mem_insert, mem_singleton, Prod.mk.injEq, and_true, and_false,
      or_false, false_or, reduceCtorEq] <;> omega

theorem sum_incid_false {M : Type*} [AddCommMonoid M] (f : Edge → M) (i j : ℤ) :
    ∑ e ∈ incid (i, j, false), f e = f (i, j, .h) + (f (i - 1, j, .h) + (f (i, j, .v) +
      (f (i, j - 1, .v) + (f (i, j, .sw) + (f (i - 1, j, .se) + (f (i - 1, j - 1, .ne) +
        f (i, j - 1, .nw))))))) := by
  rw [incid, sum_insert, sum_insert, sum_insert, sum_insert, sum_insert, sum_insert, sum_insert,
    sum_singleton] <;> simp <;> omega

theorem sum_incid_true {M : Type*} [AddCommMonoid M] (f : Edge → M) (i j : ℤ) :
    ∑ e ∈ incid (i, j, true), f e = f (i, j, .sw) + (f (i, j, .se) + (f (i, j, .ne) +
      f (i, j, .nw))) := by
  rw [incid, sum_insert, sum_insert, sum_insert, sum_singleton] <;> simp

/-- Going around a vertex one returns to the first triangle. -/
theorem sum_incid_coboundary (r : Tri → ZMod 2) (v : Vert) :
    ∑ e ∈ incid v, (r (lft e) + r (rgt e)) = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  obtain ⟨i, j, b⟩ := v
  cases b
  · rw [sum_incid_false]
    simp only [lft, rgt]
    linear_combination (r (i, j, .S) + r (i, j - 1, .N) + r (i - 1, j, .S) + r (i - 1, j - 1, .N) +
      r (i, j, .W) + r (i - 1, j, .E) + r (i, j - 1, .W) + r (i - 1, j - 1, .E)) * h2
  · rw [sum_incid_true]
    simp only [lft, rgt]
    linear_combination (r (i, j, .S) + r (i, j, .N) + r (i, j, .W) + r (i, j, .E)) * h2

/-- The parity argument. The class of a triangle is the number of edges of the set to the left of it in
its row, modulo two. -/
theorem exists_potential (x : Edge → ZMod 2) (M : ℤ) (hM : ∀ i j k, i ≤ M → x (i, j, k) = 0)
    (hx : ∀ v, ∑ e ∈ incid v, x e = 0) :
    ∃ w : Tri → ZMod 2, ∀ e, w (lft e) + w (rgt e) = x e := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  set g : ℤ → ℤ → ZMod 2 := fun j i => x (i, j, .sw) + x (i, j, .se) + x (i + 1, j, .v) with hg
  set W : ℤ → ℤ → ZMod 2 := fun i j => ∑ a ∈ Ico M i, g j a with hW
  have hW0 : ∀ i j, i ≤ M → W i j = 0 := fun i j hi => by
    simp only [hW]; rw [Ico_eq_empty (by omega), sum_empty]
  have hWs : ∀ i j, W (i + 1) j = W i j + g j i := by
    intro i j
    rcases le_or_gt M i with hi | hi
    · simp only [hW]
      rw [← insert_Ico_right_eq_Ico_add_one hi, sum_insert (by simp), add_comm]
    · rw [hW0 _ _ (by omega), hW0 _ _ (by omega)]
      simp only [hg]
      rw [hM _ _ _ (by omega), hM _ _ _ (by omega), hM _ _ _ (by omega)]
      simp
  have hc : ∀ i j, x (i, j, .sw) + (x (i, j, .se) + (x (i, j, .ne) + x (i, j, .nw))) = 0 :=
    fun i j => by rw [← sum_incid_true]; exact hx _
  have hv : ∀ i j, x (i + 1, j, .h) + (x (i, j, .h) + (x (i + 1, j, .v) +
      (x (i + 1, j - 1, .v) + (x (i + 1, j, .sw) + (x (i, j, .se) + (x (i, j - 1, .ne) +
        x (i + 1, j - 1, .nw))))))) = 0 := fun i j => by
    have := hx (i + 1, j, false)
    rw [sum_incid_false] at this
    simpa only [add_sub_cancel_right] using this
  have hh : ∀ i j, W i j + x (i, j, .sw) + (W i (j - 1) + x (i, j - 1, .nw)) = x (i, j, .h) := by
    intro i j
    rcases le_total i M with hi | hi
    · rw [hW0 _ _ hi, hW0 _ _ hi, hM _ _ _ hi, hM _ _ _ hi, hM _ _ _ hi]; simp
    · induction i, hi using Int.leInduction with
      | base =>
        rw [hW0 _ _ le_rfl, hW0 _ _ le_rfl, hM _ _ _ le_rfl, hM _ _ _ le_rfl, hM _ _ _ le_rfl]
        simp
      | succ i hi ih =>
        rw [hWs, hWs]
        simp only [hg]
        linear_combination ih + hc i (j - 1) + hv i j - (x (i + 1, j, .h) + x (i, j - 1, .nw) +
          x (i, j - 1, .ne)) * h2
  refine ⟨fun t => match t with
    | (i, j, .W) => W i j
    | (i, j, .S) => W i j + x (i, j, .sw)
    | (i, j, .E) => W i j + x (i, j, .sw) + x (i, j, .se)
    | (i, j, .N) => W i j + x (i, j, .nw), ?_⟩
  rintro ⟨i, j, k⟩
  cases k
  · exact hh i j
  · have := hWs (i - 1) j
    simp only [hg, sub_add_cancel] at this
    simp only [lft, rgt]
    linear_combination this + (W (i - 1) j + x (i - 1, j, .sw) + x (i - 1, j, .se)) * h2
  · simp only [lft, rgt]
    linear_combination W i j * h2
  · simp only [lft, rgt]
    linear_combination (W i j + x (i, j, .sw)) * h2
  · simp only [lft, rgt]
    linear_combination hc i j + (W i j - x (i, j, .ne)) * h2
  · simp only [lft, rgt]
    linear_combination W i j * h2

/-- The three edges of a triangle: the base, then the edges to the next and to the previous triangle. -/
def sides : Tri → Finset Edge
  | (i, j, .S) => {(i, j, .h), (i, j, .se), (i, j, .sw)}
  | (i, j, .E) => {(i + 1, j, .v), (i, j, .ne), (i, j, .se)}
  | (i, j, .N) => {(i, j + 1, .h), (i, j, .nw), (i, j, .ne)}
  | (i, j, .W) => {(i, j, .v), (i, j, .sw), (i, j, .nw)}

theorem mem_sides (e : Edge) (t : Tri) : e ∈ sides t ↔ lft e = t ∨ rgt e = t := by
  obtain ⟨i, j, k⟩ := e
  obtain ⟨m, n, s⟩ := t
  cases k <;> cases s <;>
    simp only [sides, lft, rgt, mem_insert, mem_singleton, Prod.mk.injEq, and_true, and_false,
      or_false, false_or, reduceCtorEq] <;> omega

/-- The edges between `R` and its complement. -/
def bdry (R : Finset Tri) : Finset Edge :=
  R.biUnion fun t => (sides t).filter fun e => ¬ (lft e ∈ R ∧ rgt e ∈ R)

theorem mem_bdry (R : Finset Tri) (e : Edge) :
    e ∈ bdry R ↔ (lft e ∈ R ∧ rgt e ∉ R) ∨ (lft e ∉ R ∧ rgt e ∈ R) := by
  simp only [bdry, mem_biUnion, mem_filter, mem_sides]
  constructor
  · rintro ⟨t, ht, rfl | rfl, h⟩ <;> tauto
  · rintro (h | h)
    · exact ⟨_, h.1, Or.inl rfl, by tauto⟩
    · exact ⟨_, h.2, Or.inr rfl, by tauto⟩

/-- The length of an edge in the maximum norm. -/
noncomputable def len : Edge → ℝ
  | (_, _, .h) => 1
  | (_, _, .v) => 1
  | _ => 1 / 2

theorem card_bdry_le (R : Finset Tri) : (bdry R).card ≤ 3 * R.card := by
  rw [mul_comm]
  refine card_biUnion_le_card_mul _ _ _ fun t _ => (card_filter_le _ _).trans ?_
  obtain ⟨i, j, s⟩ := t
  cases s <;> exact card_le_three

theorem sum_len_bdry (R : Finset Tri) : ∑ e ∈ bdry R, len e = triPerim R := by
  rw [bdry, sum_biUnion, triPerim]
  · refine sum_congr rfl ?_
    rintro ⟨i, j, s⟩ ht
    rw [sum_filter]
    cases s <;>
    · rw [sides, sum_insert (by simp), sum_insert (by simp), sum_singleton]
      simp only [lft, rgt, len, Tri.across, Tri.next, Tri.prev, ht, add_sub_cancel_right, true_and,
        and_true, ite_not, add_assoc]
      split_ifs <;> simp [*]
  · intro t ht u hu htu
    rw [Function.onFun, disjoint_left]
    intro e he he'
    rw [mem_filter, mem_sides] at he he'
    rcases he with ⟨rfl | rfl, h⟩ <;> rcases he' with ⟨h' | h', -⟩
    · exact htu h'
    · exact h ⟨ht, h' ▸ hu⟩
    · exact h ⟨h' ▸ hu, ht⟩
    · exact htu h'

/-- Two joined triangles have a common edge. -/
theorem exists_edge_of_adj {t u : Tri} (h : triGraph.Adj t u) :
    ∃ e, (lft e = t ∧ rgt e = u) ∨ (lft e = u ∧ rgt e = t) := by
  have key : ∀ t u : Tri, (u = t.across ∨ u = t.next ∨ u = t.prev) →
      ∃ e, (lft e = t ∧ rgt e = u) ∨ (lft e = u ∧ rgt e = t) := by
    rintro ⟨i, j, s⟩ u (rfl | rfl | rfl) <;> cases s
    · exact ⟨(i, j, .h), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(i + 1, j, .v), Or.inr ⟨rfl, by simp [rgt]⟩⟩
    · exact ⟨(i, j + 1, .h), Or.inr ⟨rfl, by simp [rgt]⟩⟩
    · exact ⟨(i, j, .v), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(i, j, .se), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(i, j, .ne), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(i, j, .nw), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(i, j, .sw), Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(i, j, .sw), Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨(i, j, .se), Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨(i, j, .ne), Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨(i, j, .nw), Or.inr ⟨rfl, rfl⟩⟩
  rw [triGraph, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact key t u h
  · obtain ⟨e, he⟩ := key u t h
    exact ⟨e, he.symm⟩

end Trace

end SquareRootLimitPolyominoSitePerimeter
