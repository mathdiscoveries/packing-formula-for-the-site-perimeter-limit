/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RealFrame
public import SquareRootLimitPolyominoSitePerimeter.Lattice

/-!
# Local coordinates in a scaled triangle

Each triangle of the lattice, scaled by `M`, is read in the frame in which its base runs from `(0, 0)` to
`(M, 0)` and its apex is `(M / 2, M / 2)`. The file records how these frames fit together along the three
sides, which triangles contain a given cell, and the shape of the zigzag that replaces an exposed base.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Finset

namespace Real

/-- The cell with local coordinates `a, b` in the triangle `t` scaled by `M`. -/
def loc (M : ℤ) : Tri → ℤ × ℤ → ℤ × ℤ
  | (i, j, .S), (a, b) => (i * M + a, j * M + b)
  | (i, j, .E), (a, b) => ((i + 1) * M - b, j * M + a)
  | (i, j, .N), (a, b) => ((i + 1) * M - a, (j + 1) * M - b)
  | (i, j, .W), (a, b) => (i * M + b, (j + 1) * M - a)

/-- The local coordinates of the closed scaled triangle. -/
def Tc (M a b : ℤ) : Prop := 0 ≤ b ∧ b ≤ a ∧ a + b ≤ M

theorem next_prev (t : Tri) : t.next.prev = t := by
  obtain ⟨i, j, s⟩ := t; cases s <;> rfl

theorem prev_next (t : Tri) : t.prev.next = t := by
  obtain ⟨i, j, s⟩ := t; cases s <;> rfl

theorem across_across (t : Tri) : t.across.across = t := by
  obtain ⟨i, j, s⟩ := t
  cases s <;> simp [Tri.across]

theorem loc_next (M : ℤ) (t : Tri) (a b : ℤ) : loc M t.next (a, b) = loc M t (M - b, a) := by
  obtain ⟨i, j, s⟩ := t
  cases s <;> refine Prod.ext ?_ ?_ <;> simp only [Tri.next, loc] <;> ring

theorem loc_prev (M : ℤ) (t : Tri) (a b : ℤ) : loc M t.prev (a, b) = loc M t (b, M - a) := by
  obtain ⟨i, j, s⟩ := t
  cases s <;> refine Prod.ext ?_ ?_ <;> simp only [Tri.prev, loc] <;> ring

theorem loc_across (M : ℤ) (t : Tri) (a b : ℤ) : loc M t.across (a, b) = loc M t (M - a, -b) := by
  obtain ⟨i, j, s⟩ := t
  cases s <;> refine Prod.ext ?_ ?_ <;> simp only [Tri.across, loc] <;> ring

theorem loc_nbrs {M : ℤ} {t : Tri} {a b a' b' : ℤ} (h : (a', b') ∈ nbrs (a, b)) :
    loc M t (a', b') ∈ nbrs (loc M t (a, b)) := by
  obtain ⟨i, j, s⟩ := t
  simp only [nbrs, mem_insert, mem_singleton, Prod.mk.injEq] at h
  cases s <;> simp only [loc, nbrs, mem_insert, mem_singleton, Prod.mk.injEq] <;> omega

/-- The neighbours of a cell in local coordinates. -/
theorem nbrs_loc {M : ℤ} {t : Tri} {a b : ℤ} {c : ℤ × ℤ} (h : c ∈ nbrs (loc M t (a, b))) :
    c = loc M t (a + 1, b) ∨ c = loc M t (a - 1, b) ∨ c = loc M t (a, b + 1) ∨
      c = loc M t (a, b - 1) := by
  obtain ⟨i, j, s⟩ := t
  obtain ⟨c1, c2⟩ := c
  cases s <;> simp only [loc, nbrs, mem_insert, mem_singleton, Prod.mk.injEq] at h ⊢ <;> omega

theorem near {M : ℤ} (hM : 0 < M) {i i' x : ℤ} (h1 : i * M ≤ x) (h2 : x ≤ (i + 1) * M)
    (h3 : i' * M ≤ x) (h4 : x ≤ (i' + 1) * M) : i' = i - 1 ∨ i' = i ∨ i' = i + 1 := by
  have a1 : i' ≤ i + 1 := le_of_mul_le_mul_right (h3.trans h2) hM
  have a2 : i ≤ i' + 1 := le_of_mul_le_mul_right (h1.trans h4) hM
  omega

/-- The square of a triangle contains it. -/
theorem loc_bounds {M : ℤ} {i j : ℤ} {s : Side} {a b : ℤ} (h : Tc M a b) :
    i * M ≤ (loc M (i, j, s) (a, b)).1 ∧ (loc M (i, j, s) (a, b)).1 ≤ (i + 1) * M ∧
      j * M ≤ (loc M (i, j, s) (a, b)).2 ∧ (loc M (i, j, s) (a, b)).2 ≤ (j + 1) * M := by
  obtain ⟨h1, h2, h3⟩ := h
  cases s <;> simp only [loc, add_mul, one_mul] <;> omega

/-- Every cell lies in a closed scaled triangle. -/
theorem exists_loc {M : ℤ} (hM : 0 < M) (c : ℤ × ℤ) : ∃ t a b, Tc M a b ∧ loc M t (a, b) = c := by
  obtain ⟨x, y⟩ := c
  have hx := Int.emod_add_mul_ediv x M
  have hy := Int.emod_add_mul_ediv y M
  have hx0 := Int.emod_nonneg x hM.ne'
  have hx1 := Int.emod_lt_of_pos x hM
  have hy0 := Int.emod_nonneg y hM.ne'
  have hy1 := Int.emod_lt_of_pos y hM
  rw [mul_comm] at hx hy
  generalize x % M = u at *
  generalize y % M = v at *
  generalize x / M = i at *
  generalize y / M = j at *
  by_cases h1 : v ≤ u
  · by_cases h2 : u + v ≤ M
    · exact ⟨(i, j, .S), u, v, ⟨hy0, h1, h2⟩, by simp only [loc, Prod.mk.injEq]; omega⟩
    · exact ⟨(i, j, .E), v, M - u, ⟨by omega, by omega, by omega⟩, by
        simp only [loc, Prod.mk.injEq, add_mul, one_mul]; omega⟩
  · by_cases h2 : u + v ≤ M
    · exact ⟨(i, j, .W), M - v, u, ⟨by omega, by omega, by omega⟩, by
        simp only [loc, Prod.mk.injEq, add_mul, one_mul]; omega⟩
    · exact ⟨(i, j, .N), M - u, M - v, ⟨by omega, by omega, by omega⟩, by
        simp only [loc, Prod.mk.injEq, add_mul, one_mul]; omega⟩

/-- The closed triangles that contain a cell which is neither a corner of the lattice nor the centre of a
square. -/
theorem loc_unique {M : ℤ} (hM : 0 < M) {t t' : Tri} {a b a' b' : ℤ} (h : Tc M a b)
    (h' : Tc M a' b') (he : loc M t' (a', b') = loc M t (a, b)) (hv : b = 0 → 0 < a ∧ a < M)
    (hc : 2 * b < M) :
    (t' = t ∧ a' = a ∧ b' = b) ∨ (t' = t.across ∧ a' = M - a ∧ b = 0 ∧ b' = 0) ∨
      (t' = t.next ∧ a + b = M ∧ a' = b ∧ b' = b) ∨ (t' = t.prev ∧ a = b ∧ a' = M - b ∧ b' = b) := by
  obtain ⟨i, j, s⟩ := t
  obtain ⟨i', j', s'⟩ := t'
  obtain ⟨p1, p2, p3, p4⟩ := loc_bounds (i := i) (j := j) (s := s) h
  obtain ⟨q1, q2, q3, q4⟩ := loc_bounds (i := i') (j := j') (s := s') h'
  rw [he] at q1 q2 q3 q4
  have hi := near hM p1 p2 q1 q2
  have hj := near hM p3 p4 q3 q4
  clear p1 p2 p3 p4 q1 q2 q3 q4
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> cases s <;> cases s' <;>
    simp only [loc, Prod.mk.injEq, add_mul, sub_mul, one_mul] at he <;>
    simp only [Tri.across, Tri.next, Tri.prev, Prod.mk.injEq, reduceCtorEq, and_false, false_and,
      or_false, false_or, and_true, true_and] <;> omega

/-- The depth of the zigzag that replaces an exposed base. -/
def zig (M a : ℤ) : ℤ :=
  if a < 4 ∨ M - 4 < a then 0 else if a % 4 = 0 then 0 else if a % 4 = 2 then 2 else 1

theorem zig_spec (M a : ℤ) : (a < 4 ∧ zig M a = 0) ∨ (M - 4 < a ∧ zig M a = 0) ∨
    (4 ≤ a ∧ a ≤ M - 4 ∧ ((a % 4 = 0 ∧ zig M a = 0) ∨ (a % 4 = 1 ∧ zig M a = 1) ∨
      (a % 4 = 2 ∧ zig M a = 2) ∨ (a % 4 = 3 ∧ zig M a = 1))) := by
  unfold zig
  split_ifs <;> omega

theorem zig_symm (N a : ℤ) : zig (8 * N) (8 * N - a) = zig (8 * N) a := by
  have h1 := zig_spec (8 * N) a
  have h2 := zig_spec (8 * N) (8 * N - a)
  omega

end Real

end SquareRootLimitPolyominoSitePerimeter
