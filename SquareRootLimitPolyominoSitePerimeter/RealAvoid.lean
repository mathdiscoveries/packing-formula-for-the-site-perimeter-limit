/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RealNodes

/-!
# Rectangles and corridors

Scaled rectangles do not meet, their inner cells belong to the uncut shape, and the corridors of the
network contain no cell of a rectangle at distance two or more from each of its sides. For a side without
good nodes, such as an exposed end, the distance from that side does not matter.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Finset

namespace Real

/-- The scaled closed rectangle. -/
def clR (N : ℤ) (r : LatRect) : Set (ℤ × ℤ) :=
  {c | r.x₀ * (8 * N) ≤ c.1 ∧ c.1 ≤ r.x₁ * (8 * N) ∧ r.y₀ * (8 * N) ≤ c.2 ∧ c.2 ≤ r.y₁ * (8 * N)}

/-- The cells strictly inside the scaled rectangle. -/
def opR (N : ℤ) (r : LatRect) : Set (ℤ × ℤ) :=
  {c | r.x₀ * (8 * N) < c.1 ∧ c.1 < r.x₁ * (8 * N) ∧ r.y₀ * (8 * N) < c.2 ∧ c.2 < r.y₁ * (8 * N)}

theorem exists_unit {M x₀ x₁ x : ℤ} (hM : 0 < M) (h : x₀ < x₁) (h1 : x₀ * M ≤ x) (h2 : x ≤ x₁ * M) :
    ∃ i, x₀ ≤ i ∧ i < x₁ ∧ i * M ≤ x ∧ x ≤ (i + 1) * M := by
  by_cases hx : x = x₁ * M
  · exact ⟨x₁ - 1, by omega, by omega, by rw [hx]; nlinarith, by rw [hx, sub_add_cancel]⟩
  · have e := Int.emod_add_mul_ediv x M
    have e1 := Int.emod_nonneg x hM.ne'
    have e2 := Int.emod_lt_of_pos x hM
    have e3 : x / M * M ≤ x := by rw [mul_comm]; omega
    have e4 : x < (x / M + 1) * M := by rw [add_mul, one_mul, mul_comm]; omega
    refine ⟨x / M, ?_, ?_, e3, e4.le⟩
    · exact Int.lt_add_one_iff.1 (lt_of_mul_lt_mul_right (h1.trans_lt e4) hM.le)
    · exact lt_of_mul_lt_mul_right (e3.trans_lt (lt_of_le_of_ne h2 hx)) hM.le

/-- Rectangles without a common unit square do not meet, even when one of them is closed. -/
theorem clR_opR {N : ℤ} (hN : 0 < N) {r r' : LatRect}
    (h : ∀ i j, r.HasSquare i j → ¬ r'.HasSquare i j) {c : ℤ × ℤ} (hc : c ∈ clR N r) :
    c ∉ opR N r' := by
  rintro ⟨q1, q2, q3, q4⟩
  obtain ⟨p1, p2, p3, p4⟩ := hc
  have hM : 0 < 8 * N := by omega
  obtain ⟨i, i1, i2, i3, i4⟩ := exists_unit hM r.hx p1 p2
  obtain ⟨j, j1, j2, j3, j4⟩ := exists_unit hM r.hy p3 p4
  refine h i j ⟨i1, i2, j1, j2⟩ ⟨?_, ?_, ?_, ?_⟩
  · exact Int.lt_add_one_iff.1 (lt_of_mul_lt_mul_right (q1.trans_le i4) hM.le)
  · exact lt_of_mul_lt_mul_right (i3.trans_lt q2) hM.le
  · exact Int.lt_add_one_iff.1 (lt_of_mul_lt_mul_right (q3.trans_le j4) hM.le)
  · exact lt_of_mul_lt_mul_right (j3.trans_lt q4) hM.le

/-- Cells strictly inside a rectangle belong to the uncut shape. -/
theorem opR_subset {N : ℕ} (hN : 0 < N) {R : Finset Tri} {r : LatRect}
    (h : ∀ i j, r.HasSquare i j → ∀ s, (i, j, s) ∈ R) {c : ℤ × ℤ} (hc : c ∈ opR N r) :
    c ∈ base N R := by
  rw [mem_base (by omega)]
  rintro ⟨⟨i, j, s⟩, ht, a, b, hab, he, -⟩
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hM : (0 : ℤ) < 8 * N := by omega
  obtain ⟨p1, p2, p3, p4⟩ := loc_bounds (i := i) (j := j) (s := s) hab
  rw [he] at p1 p2 p3 p4
  refine ht (h i j ⟨?_, ?_, ?_, ?_⟩ s)
  · exact Int.lt_add_one_iff.1 (lt_of_mul_lt_mul_right (q1.trans_le p2) hM.le)
  · exact lt_of_mul_lt_mul_right (p1.trans_lt q2) hM.le
  · exact Int.lt_add_one_iff.1 (lt_of_mul_lt_mul_right (q3.trans_le p4) hM.le)
  · exact lt_of_mul_lt_mul_right (p3.trans_lt q4) hM.le

/-- Nodes strictly inside a rectangle are good. -/
theorem LatRect.Inner.good {R : Finset Tri} {r : LatRect}
    (h : ∀ i j, r.HasSquare i j → ∀ s, (i, j, s) ∈ R) {n : ℤ × ℤ} (hn : LatRect.Inner r n) :
    Good R n := by
  rintro ⟨i, j, s⟩ ⟨a, b, hab, he⟩
  obtain ⟨q1, q2, q3, q4⟩ := hn
  obtain ⟨p1, p2, p3, p4⟩ := loc_bounds (i := i) (j := j) (s := s) hab
  rw [he] at p1 p2 p3 p4
  exact h i j ⟨by omega, by omega, by omega, by omega⟩ s

theorem le_of_scaled {N p q s : ℤ} (hN : 0 < N) (h : 4 * N * p ≤ 4 * N * q + s) (hs : s < 4 * N) :
    p ≤ q := by
  by_contra hc
  nlinarith [mul_le_mul_of_nonneg_left (show q + 1 ≤ p by omega) hN.le]

/-- Corridors contain no cell of a rectangle at distance two or more from each of its sides. For a side
without good nodes the distance from that side does not matter. -/
theorem net_avoid {N : ℤ} (hN : 1 ≤ N) {k : ℕ} (Q : LatPacking k) (a : Fin k) {c : ℤ × ℤ}
    (hc : c ∈ Net N Q.R (nodes Q))
    (hl : (Q.rect a).x₀ * (8 * N) + 2 ≤ c.1 ∨ ((Q.rect a).x₀ * (8 * N) ≤ c.1 ∧
      ∀ j, 2 * (Q.rect a).y₀ ≤ j → j ≤ 2 * (Q.rect a).y₁ → ¬ Good Q.R (2 * (Q.rect a).x₀, j)))
    (hr : c.1 ≤ (Q.rect a).x₁ * (8 * N) - 2 ∨ (c.1 ≤ (Q.rect a).x₁ * (8 * N) ∧
      ∀ j, 2 * (Q.rect a).y₀ ≤ j → j ≤ 2 * (Q.rect a).y₁ → ¬ Good Q.R (2 * (Q.rect a).x₁, j)))
    (hb : (Q.rect a).y₀ * (8 * N) + 2 ≤ c.2 ∨ ((Q.rect a).y₀ * (8 * N) ≤ c.2 ∧
      ∀ i, 2 * (Q.rect a).x₀ ≤ i → i ≤ 2 * (Q.rect a).x₁ → ¬ Good Q.R (i, 2 * (Q.rect a).y₀)))
    (ht : c.2 ≤ (Q.rect a).y₁ * (8 * N) - 2 ∨ (c.2 ≤ (Q.rect a).y₁ * (8 * N) ∧
      ∀ i, 2 * (Q.rect a).x₀ ≤ i → i ≤ 2 * (Q.rect a).x₁ → ¬ Good Q.R (i, 2 * (Q.rect a).y₁))) :
    False := by
  obtain ⟨⟨n1, n2⟩, hn, d, hd, hnd, x, y, w1, w2, w3, w4, rfl⟩ := hc
  have hgood := (mem_nodes.1 hn).1
  have hni := (mem_nodes.1 hn).2 a
  have hni' : ¬ LatRect.Inner (Q.rect a) ((n1, n2) + d) := by
    intro hi
    rcases hnd with h | h
    · exact (mem_nodes.1 h).2 a hi
    · exact h (hi.good (Q.inside a))
  have hx := (Q.rect a).hx
  have hy := (Q.rect a).hy
  unfold LatRect.Inner at hni hni'
  generalize (Q.rect a).x₀ = X0 at *
  generalize (Q.rect a).x₁ = X1 at *
  generalize (Q.rect a).y₀ = Y0 at *
  generalize (Q.rect a).y₁ = Y1 at *
  have hN' : 0 < N := by omega
  have e1 : ∀ z : ℤ, z * (8 * N) = 4 * N * (2 * z) := fun z => by ring
  simp only [e1] at hl hr hb ht
  -- a node on or inside the closed rectangle
  have hin : 2 * X0 ≤ n1 → n1 ≤ 2 * X1 → 2 * Y0 ≤ n2 → n2 ≤ 2 * Y1 →
      n1 = 2 * X0 ∨ n1 = 2 * X1 ∨ n2 = 2 * Y0 ∨ n2 = 2 * Y1 := by
    intro h1 h2 h3 h4
    by_contra hc
    exact hni ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩
  have hgl : n1 = 2 * X0 → 2 * Y0 ≤ n2 → n2 ≤ 2 * Y1 →
      4 * N * (2 * X0) + 2 ≤ 4 * N * n1 + x * d.1 - y * d.2 := by
    rintro rfl h1 h2
    exact hl.elim id fun h => absurd hgood (h.2 _ h1 h2)
  have hgr : n1 = 2 * X1 → 2 * Y0 ≤ n2 → n2 ≤ 2 * Y1 →
      4 * N * n1 + x * d.1 - y * d.2 ≤ 4 * N * (2 * X1) - 2 := by
    rintro rfl h1 h2
    exact hr.elim id fun h => absurd hgood (h.2 _ h1 h2)
  have hgb : n2 = 2 * Y0 → 2 * X0 ≤ n1 → n1 ≤ 2 * X1 →
      4 * N * (2 * Y0) + 2 ≤ 4 * N * n2 + x * d.2 + y * d.1 := by
    rintro rfl h1 h2
    exact hb.elim id fun h => absurd hgood (h.2 _ h1 h2)
  have hgt : n2 = 2 * Y1 → 2 * X0 ≤ n1 → n1 ≤ 2 * X1 →
      4 * N * n2 + x * d.2 + y * d.1 ≤ 4 * N * (2 * Y1) - 2 := by
    rintro rfl h1 h2
    exact ht.elim id fun h => absurd hgood (h.2 _ h1 h2)
  have hl' : 4 * N * (2 * X0) ≤ 4 * N * n1 + x * d.1 - y * d.2 := by
    rcases hl with h | h
    · omega
    · exact h.1
  have hr' : 4 * N * n1 + x * d.1 - y * d.2 ≤ 4 * N * (2 * X1) := by
    rcases hr with h | h
    · omega
    · exact h.1
  have hb' : 4 * N * (2 * Y0) ≤ 4 * N * n2 + x * d.2 + y * d.1 := by
    rcases hb with h | h
    · omega
    · exact h.1
  have ht' : 4 * N * n2 + x * d.2 + y * d.1 ≤ 4 * N * (2 * Y1) := by
    rcases ht with h | h
    · omega
    · exact h.1
  clear hl hr hb ht
  have hd1 : d.1 = 1 ∧ d.2 = 0 ∨ d.1 = -1 ∧ d.2 = 0 ∨ d.1 = 0 ∧ d.2 = 1 ∨ d.1 = 0 ∧ d.2 = -1 := by
    rcases hd with rfl | rfl | rfl | rfl <;> simp
  have hni2 : ¬ (2 * X0 < n1 + d.1 ∧ n1 + d.1 < 2 * X1 ∧ 2 * Y0 < n2 + d.2 ∧ n2 + d.2 < 2 * Y1) := hni'
  have hbd : -(4 * N) < x * d.1 - y * d.2 ∧ x * d.1 - y * d.2 < 4 * N ∧
      -(4 * N) < x * d.2 + y * d.1 ∧ x * d.2 + y * d.1 < 4 * N := by
    rcases hd1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> omega
  have b1 : 2 * X0 ≤ n1 := le_of_scaled hN' (s := x * d.1 - y * d.2) (by omega) hbd.2.1
  have b2 : n1 ≤ 2 * X1 := le_of_scaled hN' (s := -(x * d.1 - y * d.2)) (by omega) (by omega)
  have b3 : 2 * Y0 ≤ n2 := le_of_scaled hN' (s := x * d.2 + y * d.1) (by omega) hbd.2.2.2
  have b4 : n2 ≤ 2 * Y1 := le_of_scaled hN' (s := -(x * d.2 + y * d.1)) (by omega) (by omega)
  have c1 := hin b1 b2 b3 b4
  have c2 : n1 = 2 * X0 → 2 ≤ x * d.1 - y * d.2 := fun h => by
    have := hgl h b3 b4; rw [h] at this; omega
  have c3 : n1 = 2 * X1 → x * d.1 - y * d.2 ≤ -2 := fun h => by
    have := hgr h b3 b4; rw [h] at this; omega
  have c4 : n2 = 2 * Y0 → 2 ≤ x * d.2 + y * d.1 := fun h => by
    have := hgb h b1 b2; rw [h] at this; omega
  have c5 : n2 = 2 * Y1 → x * d.2 + y * d.1 ≤ -2 := fun h => by
    have := hgt h b1 b2; rw [h] at this; omega
  clear hgl hgr hgb hgt hl' hr' hb' ht' hbd hin
  rcases hd1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hni2 c2 c3 c4 c5 <;>
    omega

theorem notMem_of_notMem_base {N lo : ℕ} {R : Finset Tri} {S P : Finset (ℤ × ℤ)}
    (h : Stage N lo R S P) {c : ℤ × ℤ} (hc : c ∉ base N R) : c ∉ P := h.cut.notMem hc

end Real

end SquareRootLimitPolyominoSitePerimeter
