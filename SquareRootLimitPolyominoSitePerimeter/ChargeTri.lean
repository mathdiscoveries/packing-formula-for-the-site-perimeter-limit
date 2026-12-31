/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ChargeFrame
public import SquareRootLimitPolyominoSitePerimeter.Lattice

/-!
# Triangles in local coordinates

Every frame names the triangle whose base runs from `(0, 0)` to `(0, 1)` and whose apex lies on the
side of `(1, 0)`. Every triangle has exactly two such names, one for each end of its base.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Charge

/-- The triangle on the base from `(0, 0)` to `(0, 1)`, on the side of `(1, 0)`. -/
def tri (g : Frame) : Tri :=
  match g with
  | ⟨x, y, false, r, m⟩ =>
    (if m then x - 1 else x, if r then y - 1 else y, if m then Side.E else Side.W)
  | ⟨x, y, true, r, m⟩ =>
    (if r then x - 1 else x, if m then y - 1 else y, if m then Side.N else Side.S)

theorem Frame.ext_pt {g h : Frame} (h0 : g.pt 0 0 = h.pt 0 0) (h1 : g.pt 0 1 = h.pt 0 1)
    (h2 : g.pt 1 0 = h.pt 1 0) : g = h := by
  rcases g with ⟨x, y, sw, r, m⟩
  rcases h with ⟨x', y', sw', r', m'⟩
  cases sw <;> cases r <;> cases m <;> cases sw' <;> cases r' <;> cases m' <;>
    simp only [Frame.pt, sg, Bool.false_eq_true, ite_true, ite_false, Prod.mk.injEq, mul_zero,
      mul_one, add_zero] at h0 h1 h2 <;>
    first
    | (exfalso; omega)
    | (obtain ⟨rfl, rfl⟩ := h0; rfl)

/-- The frame at the other end of the base. -/
def Frame.other (g : Frame) : Frame := (g.mv 0 1).rv

theorem Frame.pt_other (g : Frame) (a b : ℤ) : g.other.pt a b = g.pt a (1 - b) := by
  simp [Frame.other, sub_eq_add_neg]

theorem tri_flip (g : Frame) : tri g.flip = (tri g).across := by
  rcases g with ⟨x, y, sw, r, m⟩
  cases sw <;> cases r <;> cases m <;> simp [tri, Frame.flip, Tri.across]

theorem tri_other (g : Frame) : tri g.other = tri g := by
  rcases g with ⟨x, y, sw, r, m⟩
  cases sw <;> cases r <;> cases m <;> simp [tri, Frame.other, Frame.rv, Frame.mv, Frame.pt, sub_eq_add_neg]

theorem tri_turn (g : Frame) :
    (tri g.turn = (tri g).next ∧ tri g.other.turn = (tri g).prev) ∨
      (tri g.turn = (tri g).prev ∧ tri g.other.turn = (tri g).next) := by
  rcases g with ⟨x, y, sw, r, m⟩
  cases sw <;> cases r <;> cases m <;>
    simp [tri, Frame.other, Frame.rv, Frame.mv, Frame.pt, Frame.turn, Tri.next, Tri.prev, sub_eq_add_neg]

theorem eq_or_other_of_tri_eq {g h : Frame} (e : tri g = tri h) : g = h ∨ g = h.other := by
  rcases g with ⟨x, y, sw, r, m⟩
  rcases h with ⟨x', y', sw', r', m'⟩
  cases sw <;> cases r <;> cases m <;> cases sw' <;> cases r' <;> cases m' <;>
    simp [tri, Frame.other, Frame.rv, Frame.mv, Frame.pt] at e ⊢ <;> omega

/-- The two names of a triangle; the first turns to the next triangle and the second to the previous
one. -/
def name (t : Tri) (b : Bool) : Frame :=
  match t, b with
  | (i, j, .S), false => ⟨i + 1, j, true, true, false⟩
  | (i, j, .S), true => ⟨i, j, true, false, false⟩
  | (i, j, .E), false => ⟨i + 1, j + 1, false, true, true⟩
  | (i, j, .E), true => ⟨i + 1, j, false, false, true⟩
  | (i, j, .N), false => ⟨i, j + 1, true, false, true⟩
  | (i, j, .N), true => ⟨i + 1, j + 1, true, true, true⟩
  | (i, j, .W), false => ⟨i, j, false, false, false⟩
  | (i, j, .W), true => ⟨i, j + 1, false, true, false⟩

theorem tri_name (t : Tri) (b : Bool) : tri (name t b) = t := by
  obtain ⟨i, j, s⟩ := t
  cases s <;> cases b <;> simp [tri, name]

theorem tri_name_turn (t : Tri) : tri (name t false).turn = t.next ∧ tri (name t true).turn = t.prev := by
  obtain ⟨i, j, s⟩ := t
  cases s <;> simp [tri, name, Frame.turn, Tri.next, Tri.prev]

theorem name_injective : Function.Injective fun q : Tri × Bool => name q.1 q.2 := by
  rintro ⟨t, b⟩ ⟨t', b'⟩ h
  have h1 : t = t' := by
    have := congrArg tri h
    simpa only [tri_name] using this
  subst h1
  obtain ⟨i, j, s⟩ := t
  cases s <;> cases b <;> cases b' <;> simp [name] at h ⊢

theorem exists_tri (t : Tri) : ∃ g, tri g = t := ⟨name t true, tri_name t true⟩

theorem triGraph_adj (t u : Tri) :
    triGraph.Adj t u ↔ u = t.across ∨ u = t.next ∨ u = t.prev := by
  obtain ⟨i, j, s⟩ := t
  obtain ⟨i', j', s'⟩ := u
  rw [triGraph, SimpleGraph.fromRel_adj]
  cases s <;> cases s' <;>
    simp only [Tri.across, Tri.next, Tri.prev, Prod.mk.injEq, ne_eq, reduceCtorEq, and_false, and_true,
      or_false, false_or, not_false_eq_true, true_and, not_and] <;> omega

theorem adj_flip (g : Frame) : triGraph.Adj (tri g) (tri g.flip) :=
  (triGraph_adj _ _).2 (Or.inl (tri_flip g))

theorem adj_turn (g : Frame) : triGraph.Adj (tri g) (tri g.turn) := by
  refine (triGraph_adj _ _).2 (Or.inr ?_)
  rcases tri_turn g with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- The three neighbours of a triangle, by frames. -/
theorem adj_cases {g : Frame} {u : Tri} (h : triGraph.Adj (tri g) u) :
    u = tri g.flip ∨ u = tri g.turn ∨ u = tri g.other.turn := by
  rcases (triGraph_adj _ _).1 h with rfl | rfl | rfl
  · exact Or.inl (tri_flip g).symm
  · rcases tri_turn g with h | h
    · exact Or.inr (Or.inl h.1.symm)
    · exact Or.inr (Or.inr h.2.symm)
  · rcases tri_turn g with h | h
    · exact Or.inr (Or.inr h.2.symm)
    · exact Or.inr (Or.inl h.1.symm)

end Charge

end SquareRootLimitPolyominoSitePerimeter
