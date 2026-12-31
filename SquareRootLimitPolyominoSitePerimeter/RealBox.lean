/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RealTri

/-!
# Nodes and corridors in coordinates

A cell that is close to a point of the refined lattice lies only in triangles that contain that point. Two
corridors along unit steps of the refined lattice meet only near a common end.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Finset

namespace Real

/-- The closed scaled triangle `t` contains the cell `c`. -/
def InT (M : ℤ) (t : Tri) (c : ℤ × ℤ) : Prop := ∃ a b, Tc M a b ∧ loc M t (a, b) = c

/-- Every triangle that contains the node belongs to `R`. -/
def Good (R : Finset Tri) (n : ℤ × ℤ) : Prop := ∀ t, InT 2 t n → t ∈ R

/-- A triangle that contains a cell close to a node contains the node. -/
theorem InT.node {N : ℤ} (hN : 1 ≤ N) {t : Tri} {n : ℤ × ℤ} {x y : ℤ}
    (h : InT (8 * N) t (4 * N * n.1 + x, 4 * N * n.2 + y)) (h1 : x + y < 4 * N) (h2 : x - y < 4 * N)
    (h3 : y - x < 4 * N) (h4 : -x - y < 4 * N) : InT 2 t n := by
  obtain ⟨n1, n2⟩ := n
  obtain ⟨i, j, s⟩ := t
  obtain ⟨a, b, hab, he⟩ := h
  have hb := loc_bounds (i := i) (j := j) (s := s) hab
  rw [he] at hb
  obtain ⟨p1, p2, p3, p4⟩ := hb
  simp only at p1 p2 p3 p4
  obtain ⟨k, rfl⟩ : ∃ k, n1 = 2 * i + k := ⟨n1 - 2 * i, by ring⟩
  obtain ⟨l, rfl⟩ : ∃ l, n2 = 2 * j + l := ⟨n2 - 2 * j, by ring⟩
  have k1 : -1 < k := by
    by_contra h; nlinarith [mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (show 0 ≤ N by omega)]
  have k2 : k < 3 := by
    by_contra h; nlinarith [mul_le_mul_of_nonneg_left (show 3 ≤ k by omega) (show 0 ≤ N by omega)]
  have l1 : -1 < l := by
    by_contra h; nlinarith [mul_le_mul_of_nonneg_left (show l ≤ -1 by omega) (show 0 ≤ N by omega)]
  have l2 : l < 3 := by
    by_contra h; nlinarith [mul_le_mul_of_nonneg_left (show 3 ≤ l by omega) (show 0 ≤ N by omega)]
  obtain ⟨q1, q2, q3⟩ := hab
  have e1 : (i + 1) * (8 * N) = 8 * (N * i) + 8 * N := by ring
  have e2 : (j + 1) * (8 * N) = 8 * (N * j) + 8 * N := by ring
  have e3 : i * (8 * N) = 8 * (N * i) := by ring
  have e4 : j * (8 * N) = 8 * (N * j) := by ring
  have e5 : 4 * N * (2 * i + k) = 8 * (N * i) + 4 * N * k := by ring
  have e6 : 4 * N * (2 * j + l) = 8 * (N * j) + 4 * N * l := by ring
  cases s <;> simp only [loc, Prod.mk.injEq, e1, e2, e3, e4, e5, e6] at he
  · refine ⟨k, l, ?_, by simp only [loc, Prod.mk.injEq]; omega⟩
    unfold Tc
    interval_cases k <;> interval_cases l <;> omega
  · refine ⟨l, 2 - k, ?_, by simp only [loc, Prod.mk.injEq]; omega⟩
    unfold Tc
    interval_cases k <;> interval_cases l <;> omega
  · refine ⟨2 - k, 2 - l, ?_, by simp only [loc, Prod.mk.injEq]; omega⟩
    unfold Tc
    interval_cases k <;> interval_cases l <;> omega
  · refine ⟨2 - l, k, ?_, by simp only [loc, Prod.mk.injEq]; omega⟩
    unfold Tc
    interval_cases k <;> interval_cases l <;> omega

/-- The four unit vectors. -/
def IsUnit4 (d : ℤ × ℤ) : Prop := d = (1, 0) ∨ d = (-1, 0) ∨ d = (0, 1) ∨ d = (0, -1)

/-- The cells of the corridor from `n` towards `n + d`, on the side of `n`. -/
def box (N : ℤ) (n d : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {c | ∃ x y : ℤ, -1 ≤ x ∧ x ≤ 4 * N - 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧
    c = (4 * N * n.1 + x * d.1 - y * d.2, 4 * N * n.2 + x * d.2 + y * d.1)}

/-- A corridor that meets the cells ahead of `v` in direction `d` starts at `v`, or has the next node as one
of its ends. -/
theorem box_ahead {N : ℤ} (hN : 2 ≤ N) {v d n d' : ℤ × ℤ} (hd : IsUnit4 d) (hd' : IsUnit4 d')
    {a b : ℤ} (h1 : 1 ≤ a) (h2 : a ≤ 4 * N + 2) (h3 : -2 ≤ b) (h4 : b ≤ 2) (h5 : a = 1 → b = 0)
    (h : (4 * N * v.1 + a * d.1 - b * d.2, 4 * N * v.2 + a * d.2 + b * d.1) ∈ box N n d') :
    n = v + d ∨ n + d' = v + d ∨ (n = v ∧ a = 1) := by
  obtain ⟨v1, v2⟩ := v
  obtain ⟨n1, n2⟩ := n
  obtain ⟨x, y, w1, w2, w3, w4, he⟩ := h
  obtain ⟨k, rfl⟩ : ∃ k, n1 = v1 + k := ⟨n1 - v1, by ring⟩
  obtain ⟨l, rfl⟩ : ∃ l, n2 = v2 + l := ⟨n2 - v2, by ring⟩
  simp only [Prod.mk.injEq] at he
  obtain ⟨he1, he2⟩ := he
  have e1 : 4 * N * (v1 + k) = 4 * N * v1 + 4 * N * k := by ring
  have e2 : 4 * N * (v2 + l) = 4 * N * v2 + 4 * N * l := by ring
  rw [e1] at he1
  rw [e2] at he2
  have e3 : 4 * N * k = 4 * (N * k) := by ring
  have e4 : 4 * N * l = 4 * (N * l) := by ring
  have hb : -3 < k ∧ k < 3 ∧ -3 < l ∧ l < 3 := by
    rcases hd with rfl | rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl <;>
      simp only [mul_one, mul_zero, mul_neg, add_zero, sub_zero, sub_neg_eq_add] at he1 he2 <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc <;> rw [not_lt] at hc <;>
      have hc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ N by omega) <;> omega
  obtain ⟨k1, k2, l1, l2⟩ := hb
  clear e1 e2 e3 e4
  simp only [Prod.ext_iff]
  rcases hd with rfl | rfl | rfl | rfl <;> rcases hd' with rfl | rfl | rfl | rfl <;>
    simp only [mul_one, mul_zero, mul_neg, add_zero, sub_zero, sub_neg_eq_add,
      Prod.fst_add, Prod.snd_add] at he1 he2 ⊢ <;>
    interval_cases k <;> first
      | omega
      | (interval_cases l <;> omega)

end Real

end SquareRootLimitPolyominoSitePerimeter
