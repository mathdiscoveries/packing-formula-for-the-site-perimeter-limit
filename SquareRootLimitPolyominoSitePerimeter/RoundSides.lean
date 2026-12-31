/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RoundAssemble
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

/-!
# Steps of a lattice walk and sides of triangles

A step of a lattice walk joins two lattice points that differ by at most one in each coordinate. If it
meets the segment between the centres of two neighbouring triangles, then it runs along their common side.
Each step pays for the sides on it.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Round

open Finset

/-- A point inside each triangle. -/
noncomputable def ctr : Tri → ℝ × ℝ
  | (i, j, .S) => ((i : ℝ) + 1 / 2, (j : ℝ) + 1 / 4)
  | (i, j, .E) => ((i : ℝ) + 3 / 4, (j : ℝ) + 1 / 2)
  | (i, j, .N) => ((i : ℝ) + 1 / 2, (j : ℝ) + 3 / 4)
  | (i, j, .W) => ((i : ℝ) + 1 / 4, (j : ℝ) + 1 / 2)

/-- The sum of the two ends of the base. -/
def baseSum : Tri → ℤ × ℤ
  | (i, j, .S) => (2 * i + 1, 2 * j)
  | (i, j, .E) => (2 * i + 2, 2 * j + 1)
  | (i, j, .N) => (2 * i + 1, 2 * j + 2)
  | (i, j, .W) => (2 * i, 2 * j + 1)

/-- The slope of the diagonal through the side shared with the next triangle. -/
def slopeNext : Side → ℤ
  | .S => -1
  | .E => 1
  | .N => -1
  | .W => 1

/-- The step from `a` to `b` moves by at most one in each coordinate. -/
def King (a b : ℤ × ℤ) : Prop := |b.1 - a.1| ≤ 1 ∧ |b.2 - a.2| ≤ 1

/-- The lattice point as a real one. -/
def toR (a : ℤ × ℤ) : ℝ × ℝ := ((a.1 : ℝ), (a.2 : ℝ))

/-- The step runs along the base of `t`. -/
def OnBase (a b : ℤ × ℤ) (t : Tri) : Prop := a + b = baseSum t

/-- The step runs along the side shared by `t` and the next triangle. -/
def OnNext (a b : ℤ × ℤ) (t : Tri) : Prop :=
  a + b = (2 * t.1 + 1, 2 * t.2.1 + 1) ∧ (b.1 - a.1) * (b.2 - a.2) = slopeNext t.2.2

/-- The step runs along the side shared by `t` and the previous triangle. -/
def OnPrev (a b : ℤ × ℤ) (t : Tri) : Prop :=
  a + b = (2 * t.1 + 1, 2 * t.2.1 + 1) ∧ (b.1 - a.1) * (b.2 - a.2) = -slopeNext t.2.2

theorem int_zero {x : ℤ} (h1 : (-1 : ℝ) < x) (h2 : (x : ℝ) < 1) : x = 0 := by
  have h1' : (-1 : ℤ) < x := by exact_mod_cast h1
  have h2' : x < (1 : ℤ) := by exact_mod_cast h2
  omega

theorem king_cases {a b : ℤ × ℤ} (h : King a b) :
    ∃ d e : ℤ, (d = -1 ∨ d = 0 ∨ d = 1) ∧ (e = -1 ∨ e = 0 ∨ e = 1) ∧ b = (a.1 + d, a.2 + e) := by
  obtain ⟨h1, h2⟩ := h
  rw [abs_le] at h1 h2
  exact ⟨b.1 - a.1, b.2 - a.2, by omega, by omega, Prod.ext (by simp) (by simp)⟩

theorem mem_step {a : ℤ × ℤ} {d e : ℤ} {z : ℝ × ℝ}
    (h : z ∈ segment ℝ (toR a) (toR (a.1 + d, a.2 + e))) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z.1 = a.1 + s * d ∧ z.2 = a.2 + s * e := by
  rw [segment_eq_image'] at h
  obtain ⟨s, ⟨h0, h1⟩, rfl⟩ := h
  refine ⟨s, h0, h1, ?_, ?_⟩ <;> simp [toR]

theorem mem_seg_pts {z p q : ℝ × ℝ} (h : z ∈ segment ℝ p q) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ z.1 = p.1 + s * (q.1 - p.1) ∧ z.2 = p.2 + s * (q.2 - p.2) := by
  rw [segment_eq_image'] at h
  obtain ⟨s, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨s, h0, h1, by simp, by simp⟩

/-- A step through a vertical segment across a horizontal base. -/
theorem step_vert {a b : ℤ × ℤ} (hab : King a b) {i j : ℤ} {x y : ℝ}
    (hz : (x, y) ∈ segment ℝ (toR a) (toR b)) (hx : x = i + 1 / 2)
    (hy1 : (j : ℝ) - 1 / 4 ≤ y) (hy2 : y ≤ j + 1 / 4) : a + b = (2 * i + 1, 2 * j) := by
  obtain ⟨d, e, hd, he, rfl⟩ := king_cases hab
  obtain ⟨s, h0, h1, e1, e2⟩ := mem_step hz
  simp only at e1 e2
  rcases hd with rfl | rfl | rfl
  · have ha : a.1 - i - 1 = 0 := int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
    have ha' : (a.1 : ℝ) = i + 1 := by exact_mod_cast (by omega : a.1 = i + 1)
    have hs : s = 1 / 2 := by push_cast at *; linarith
    subst hs
    rcases he with rfl | rfl | rfl
    · exfalso
      have : a.2 - j - 0 = 0 := int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
      have h' : (a.2 : ℝ) = j := by exact_mod_cast (by omega : a.2 = j)
      push_cast at *; linarith
    · have : a.2 - j = 0 := int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
      exact Prod.ext (by simp; omega) (by simp; omega)
    · exfalso
      have : a.2 - j - 0 = 0 := int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
      have h' : (a.2 : ℝ) = j := by exact_mod_cast (by omega : a.2 = j)
      push_cast at *; linarith
  · exfalso
    have : a.1 - i = 0 := int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
    have h' : (a.1 : ℝ) = i := by exact_mod_cast (by omega : a.1 = i)
    push_cast at *; linarith
  · have ha : a.1 - i = 0 := int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
    have ha' : (a.1 : ℝ) = i := by exact_mod_cast (by omega : a.1 = i)
    have hs : s = 1 / 2 := by push_cast at *; linarith
    subst hs
    rcases he with rfl | rfl | rfl
    · exfalso
      have : a.2 - j - 0 = 0 := int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
      have h' : (a.2 : ℝ) = j := by exact_mod_cast (by omega : a.2 = j)
      push_cast at *; linarith
    · have : a.2 - j = 0 := int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
      exact Prod.ext (by simp; omega) (by simp; omega)
    · exfalso
      have : a.2 - j - 0 = 0 := int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
      have h' : (a.2 : ℝ) = j := by exact_mod_cast (by omega : a.2 = j)
      push_cast at *; linarith

theorem King.swap {a b : ℤ × ℤ} (h : King a b) : King a.swap b.swap := ⟨h.2, h.1⟩

theorem swap_mem_segment {z p q : ℝ × ℝ} (h : z ∈ segment ℝ p q) :
    z.swap ∈ segment ℝ p.swap q.swap := by
  rw [segment_eq_image'] at h ⊢
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s, hs, by ext <;> simp⟩

theorem step_horiz {a b : ℤ × ℤ} (hab : King a b) {i j : ℤ} {x y : ℝ}
    (hz : (x, y) ∈ segment ℝ (toR a) (toR b)) (hy : y = j + 1 / 2)
    (hx1 : (i : ℝ) - 1 / 4 ≤ x) (hx2 : x ≤ i + 1 / 4) : a + b = (2 * i, 2 * j + 1) := by
  have h := step_vert hab.swap (i := j) (j := i) (swap_mem_segment hz) hy hx1 hx2
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext h2 h1

/-- A step through a segment around the centre of a half diagonal. The four half diagonals are given by the
signs `u`, `v`, seen from the centre of the square. -/
theorem step_diag {a b : ℤ × ℤ} (hab : King a b) {i j u v : ℤ} {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (toR a) (toR b)) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h1 : z.1 = i + 1 / 2 + u * (s / 4))
    (h2 : z.2 = j + 1 / 2 + v * ((1 - s) / 4)) :
    a + b = (2 * i + 1, 2 * j + 1) ∧ (b.1 - a.1) * (b.2 - a.2) = u * v := by
  obtain ⟨d, e, hd, he, rfl⟩ := king_cases hab
  obtain ⟨r, h0, h1', e1, e2⟩ := mem_step hz
  rw [h1] at e1
  rw [h2] at e2
  -- both coordinates of the point are at distance at least `1/4` from the integers
  have hd0 : d ≠ 0 := by
    rintro rfl
    rcases hu with rfl | rfl
    · have : a.1 - i = 0 := int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
      have h' : (a.1 : ℝ) = i := by exact_mod_cast (by omega : a.1 = i)
      push_cast at *; linarith
    · have : a.1 - i = 0 := int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
      have h' : (a.1 : ℝ) = i := by exact_mod_cast (by omega : a.1 = i)
      push_cast at *; linarith
  have he0 : e ≠ 0 := by
    rintro rfl
    rcases hv with rfl | rfl
    · have : a.2 - j = 0 := int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
      have h' : (a.2 : ℝ) = j := by exact_mod_cast (by omega : a.2 = j)
      push_cast at *; linarith
    · have : a.2 - j = 0 := int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
      have h' : (a.2 : ℝ) = j := by exact_mod_cast (by omega : a.2 = j)
      push_cast at *; linarith
  have ha1 : a.1 = i ∧ d = 1 ∨ a.1 = i + 1 ∧ d = -1 := by
    rcases hd with rfl | rfl | rfl
    · right
      have : a.1 - i - 1 = 0 := by
        rcases hu with rfl | rfl <;>
          exact int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
      exact ⟨by omega, rfl⟩
    · exact absurd rfl hd0
    · left
      have : a.1 - i = 0 := by
        rcases hu with rfl | rfl <;>
          exact int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
      exact ⟨by omega, rfl⟩
  have ha2 : a.2 = j ∧ e = 1 ∨ a.2 = j + 1 ∧ e = -1 := by
    rcases he with rfl | rfl | rfl
    · right
      have : a.2 - j - 1 = 0 := by
        rcases hv with rfl | rfl <;>
          exact int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
      exact ⟨by omega, rfl⟩
    · exact absurd rfl he0
    · left
      have : a.2 - j = 0 := by
        rcases hv with rfl | rfl <;>
          exact int_zero (by push_cast at *; linarith) (by push_cast at *; linarith)
      exact ⟨by omega, rfl⟩
  refine ⟨Prod.ext (by simp; omega) (by simp; omega), ?_⟩
  simp only [add_sub_cancel_left]
  rcases ha1 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩ <;> rcases ha2 with ⟨h4, rfl⟩ | ⟨h4, rfl⟩ <;>
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> norm_num <;> rw [h3] at e1 <;>
    rw [h4] at e2 <;> push_cast at e1 e2 <;> linarith

theorem onBase_of_meet {a b : ℤ × ℤ} (hab : King a b) (t : Tri) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (toR a) (toR b)) (h : z ∈ segment ℝ (ctr t) (ctr t.across)) :
    OnBase a b t := by
  obtain ⟨i, j, s⟩ := t
  obtain ⟨r, h0, h1, e1, e2⟩ := mem_seg_pts h
  cases s <;> simp only [ctr, Tri.across] at e1 e2 <;> push_cast at e1 e2
  · exact step_vert hab (i := i) (j := j) hz (by linarith) (by linarith) (by linarith)
  · have := step_horiz hab (i := i + 1) (j := j) hz (by linarith) (by push_cast; linarith)
      (by push_cast; linarith)
    rw [OnBase, this]; simp only [baseSum]; ring_nf
  · have := step_vert hab (i := i) (j := j + 1) hz (by linarith) (by push_cast; linarith)
      (by push_cast; linarith)
    rw [OnBase, this]; simp only [baseSum]; ring_nf
  · exact step_horiz hab (i := i) (j := j) hz (by linarith) (by linarith) (by linarith)

theorem onNext_of_meet {a b : ℤ × ℤ} (hab : King a b) (t : Tri) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (toR a) (toR b)) (h : z ∈ segment ℝ (ctr t) (ctr t.next)) :
    OnNext a b t := by
  obtain ⟨i, j, s⟩ := t
  obtain ⟨r, h0, h1, e1, e2⟩ := mem_seg_pts h
  cases s <;> simp only [ctr, Tri.next] at e1 e2
  · exact step_diag hab (i := i) (j := j) (u := 1) (v := -1) hz (by simp) (by simp) h0 h1
      (by push_cast; linarith) (by push_cast; linarith)
  · exact step_diag hab (i := i) (j := j) (u := 1) (v := 1) (s := 1 - r) hz (by simp) (by simp) (by linarith)
      (by linarith) (by push_cast; linarith) (by push_cast; linarith)
  · exact step_diag hab (i := i) (j := j) (u := -1) (v := 1) hz (by simp) (by simp) h0 h1
      (by push_cast; linarith) (by push_cast; linarith)
  · exact step_diag hab (i := i) (j := j) (u := -1) (v := -1) (s := 1 - r) hz (by simp) (by simp) (by linarith)
      (by linarith) (by push_cast; linarith) (by push_cast; linarith)

theorem onPrev_of_meet {a b : ℤ × ℤ} (hab : King a b) (t : Tri) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (toR a) (toR b)) (h : z ∈ segment ℝ (ctr t) (ctr t.prev)) :
    OnPrev a b t := by
  have h1 := onNext_of_meet hab t.prev hz (by rwa [next_prev, segment_symm])
  obtain ⟨i, j, s⟩ := t
  cases s <;> exact h1

end Round

end SquareRootLimitPolyominoSitePerimeter
