/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RealFree

/-!
# Paid rectangles and the realization theorem

A paid rectangle is entered from the network of corridors, or from the boundary, at the middle of one base.
With the combs of all rectangles in place, a lattice packing scaled by `8 N`, for large `N`, yields an
admissible set of cells for every even perimeter from a fixed multiple of `N` up to the scaled area, with an
excess of at most the scaled cost. The bounds by the scaled area and by the scaled cost hold up to terms of
lower order.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Finset

namespace Real

variable {k : ℕ}

/-- The corridors stay out of the neighbourhood of the middle of an exposed base. -/
theorem net_near {N : ℤ} (hN : 4 ≤ N) (Q : LatPacking k) {t : Tri} (hu : t.across ∉ Q.R)
    {a : Fin k} (hin : LatRect.Inner (Q.rect a) (loc 2 t (1, 1))) {x y : ℤ} (h1 : 0 ≤ x) (h2 : x ≤ 1)
    (h3 : -2 ≤ y) (h4 : y ≤ 2) : loc (8 * N) t (4 * N + y, x) ∉ Net N Q.R (nodes Q) := by
  rintro ⟨n, hn, d, hd, -, x', y', w1, w2, w3, w4, he⟩
  have b0 := bad_base hu (a := 0) (by omega) (by omega)
  have b1 := bad_base hu (a := 1) (by omega) (by omega)
  have b2 := bad_base hu (a := 2) (by omega) (by omega)
  have hg := (mem_nodes.1 hn).1
  have hi := (mem_nodes.1 hn).2 a
  -- the node is one of four
  have key : n = loc 2 t (0, 0) ∨ n = loc 2 t (1, 0) ∨ n = loc 2 t (2, 0) ∨ n = loc 2 t (1, 1) := by
    obtain ⟨i, j, s⟩ := t
    obtain ⟨n1, n2⟩ := n
    clear hin b0 b1 b2 hg hi hn hu
    obtain ⟨k', rfl⟩ : ∃ k', n1 = 2 * i + k' := ⟨n1 - 2 * i, by ring⟩
    obtain ⟨l, rfl⟩ : ∃ l, n2 = 2 * j + l := ⟨n2 - 2 * j, by ring⟩
    have e1 : (i + 1) * (8 * N) = i * (8 * N) + 8 * N := by ring
    have e2 : (j + 1) * (8 * N) = j * (8 * N) + 8 * N := by ring
    have e3 : 4 * N * (2 * i + k') = i * (8 * N) + 4 * (N * k') := by ring
    have e4 : 4 * N * (2 * j + l) = j * (8 * N) + 4 * (N * l) := by ring
    have hb : -3 < k' ∧ k' < 5 ∧ -3 < l ∧ l < 5 := by
      rcases hd with rfl | rfl | rfl | rfl <;> cases s <;>
        simp only [loc, Prod.mk.injEq, e1, e2, e3, e4, mul_one, mul_zero, mul_neg, add_zero, sub_zero,
          sub_neg_eq_add] at he <;>
        refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra hc <;> rw [not_lt] at hc <;>
        have hc' := mul_le_mul_of_nonneg_left hc (show 0 ≤ N by omega) <;> omega
    obtain ⟨k1, k2, l1, l2⟩ := hb
    rcases hd with rfl | rfl | rfl | rfl <;> cases s <;>
      simp only [loc, Prod.mk.injEq, e1, e2, e3, e4, mul_one, mul_zero, mul_neg, add_zero, sub_zero,
        sub_neg_eq_add] at he ⊢ <;>
      interval_cases k' <;> first
        | omega
        | (interval_cases l <;> omega)
  rcases key with rfl | rfl | rfl | rfl
  · exact b0 hg
  · exact b1 hg
  · exact b2 hg
  · exact hi hin

theorem paid_op {N lo : ℕ} (hN : 4 ≤ N) (Q : LatPacking k) {P₀ P : Finset (ℤ × ℤ)}
    (hst : Stage N lo Q.R (nodes Q) P₀) (a : Fin k) (hP : P ⊆ P₀)
    (hcl : ∀ c ∈ clR N (Q.rect a), c ∈ P₀ → c ∈ P) :
    ∃ P', Cut lo P P' (opR N (Q.rect a)) (4 * N * wid (Q.rect a))
      (64 * N ^ 2 * cells (Q.rect a) - 224 * N * cells (Q.rect a)) := by
  have hinside := Q.inside a
  have hNZ : (4 : ℤ) ≤ N := by exact_mod_cast hN
  have hx := (Q.rect a).hx
  have hy := (Q.rect a).hy
  -- cells at distance two from the sides are still there
  have hdeep : ∀ c : ℤ × ℤ, (Q.rect a).x₀ * (8 * N) + 2 ≤ c.1 → c.1 ≤ (Q.rect a).x₁ * (8 * N) - 2 →
      (Q.rect a).y₀ * (8 * N) + 2 ≤ c.2 → c.2 ≤ (Q.rect a).y₁ * (8 * N) - 2 → c ∈ P := by
    intro c h1 h2 h3 h4
    refine hcl c ⟨by omega, by omega, by omega, by omega⟩ (hst.cut.mem (opR_subset (by omega) hinside
      ⟨by omega, by omega, by omega, by omega⟩) fun hc => ?_)
    exact net_avoid (by omega) Q a hc (Or.inl h1) (Or.inl h2) (Or.inl h3) (Or.inl h4)
  have key : ∀ (t : Tri) (w h : ℕ), 1 ≤ h → 1 ≤ w → w * h = cells (Q.rect a) → w = wid (Q.rect a) →
      t ∈ Q.R → LatRect.Inner (Q.rect a) (loc 2 t (1, 1)) →
      (∀ b, ¬ LatRect.Inner (Q.rect b) (loc 2 t (1, 0))) →
      (∀ x y : ℤ, 2 ≤ x → x ≤ 8 * N * h - 2 → 2 ≤ y → y ≤ 8 * N * w - 2 →
        loc (8 * N) t (y, x) ∈ P) →
      (∀ x y : ℤ, 1 ≤ x → x ≤ 8 * N * h - 2 → 2 ≤ y → y ≤ 8 * N * w - 2 →
        loc (8 * N) t (y, x) ∈ opR N (Q.rect a)) →
      (∀ x y : ℤ, 0 ≤ x → x ≤ 1 → 2 ≤ y → y ≤ 8 * N - 2 → loc (8 * N) t (y, x) ∈ clR N (Q.rect a)) →
      ∃ P', Cut lo P P' (opR N (Q.rect a)) (4 * N * wid (Q.rect a))
        (64 * N ^ 2 * cells (Q.rect a) - 224 * N * cells (Q.rect a)) := by
    intro t w h hh hw hwh hwid ht hin hside h1 h2 h3
    have hNh : 8 * (N : ℤ) ≤ 8 * N * h := by
      have : (1 : ℤ) ≤ h := by exact_mod_cast hh
      nlinarith
    have hNw : 8 * (N : ℤ) ≤ 8 * N * w := by
      have : (1 : ℤ) ≤ w := by exact_mod_cast hw
      nlinarith
    obtain ⟨P', h5⟩ := paid_cut lo hN hh hw t (P := P) (Q.rect a) (by
      by_cases hu : t.across ∈ Q.R
      · right
        have hg := good_mid ht hu
        have := hst.hub _ (mem_nodes.2 ⟨hg, hside⟩) (dv t.2.2)
          (by obtain ⟨i, j, s⟩ := t; cases s <;> dsimp only <;> decide)
        intro hc
        refine this ?_
        have e : loc (8 * N) t (4 * N, 1) = (4 * (N : ℤ) * (loc 2 t (1, 0)).1 + (dv t.2.2).1,
            4 * (N : ℤ) * (loc 2 t (1, 0)).2 + (dv t.2.2).2) := by
          obtain ⟨i, j, s⟩ := t
          cases s <;> refine Prod.ext ?_ ?_ <;> simp only [loc, dv] <;> ring
        rw [← e]
        exact hP hc
      · left
        constructor
        · intro hc
          refine (mem_base (by omega)).1 (hst.cut.sub (hP hc)) ?_
          have := out_zig (N := N) (by omega) hu (a := 4 * N) (by omega) (by omega)
          have hz := zig_spec (8 * N) (4 * N)
          rwa [show zig (8 * N) (4 * (N : ℤ)) = 0 by omega, neg_zero] at this
        · intro x y q1 q2 q3 q4 q5
          rw [Ne, Prod.mk.injEq] at q5
          refine hcl _ (h3 _ _ q1 q2 (by omega) (by omega)) (hst.cut.mem ?_
            (net_near hNZ Q hu hin q1 q2 q3 q4))
          rcases eq_or_lt_of_le q1 with rfl | hq
          · have hz := zig_spec (8 * N) (4 * N + y)
            have h3 := mem_zig (N := N) (by omega) ht (a := 4 * N + y) (b := 0) (by omega) (by omega)
              le_rfl (by omega)
            rwa [neg_zero] at h3
          · exact opR_subset (by omega) hinside (h2 _ _ (by omega) (by omega) (by omega) (by omega)))
      h1 h2
    refine ⟨P', h5.mono subset_rfl (by rw [hwid]) (hwh ▸ paid_gain hN hh hw)⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, (Q.rect a).x₁ = (Q.rect a).x₀ + w :=
    ⟨((Q.rect a).x₁ - (Q.rect a).x₀).toNat, by omega⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ, (Q.rect a).y₁ = (Q.rect a).y₀ + h :=
    ⟨((Q.rect a).y₁ - (Q.rect a).y₀).toNat, by omega⟩
  have hw' : ((Q.rect a).x₁ - (Q.rect a).x₀).toNat = w := by omega
  have hh' : ((Q.rect a).y₁ - (Q.rect a).y₀).toNat = h := by omega
  have hw1 : 1 ≤ w := by omega
  have hh1 : 1 ≤ h := by omega
  have ew : ((Q.rect a).x₀ + (w : ℤ)) * (8 * N) = (Q.rect a).x₀ * (8 * N) + 8 * N * w := by ring
  have eh : ((Q.rect a).y₀ + (h : ℤ)) * (8 * N) = (Q.rect a).y₀ * (8 * N) + 8 * N * h := by ring
  have hNw : 8 * (N : ℤ) ≤ 8 * N * w := by
    have : (1 : ℤ) ≤ w := by exact_mod_cast hw1
    nlinarith
  have hNh : 8 * (N : ℤ) ≤ 8 * N * h := by
    have : (1 : ℤ) ≤ h := by exact_mod_cast hh1
    nlinarith
  -- nodes on a side are not strictly inside another rectangle
  have hside : ∀ i j : ℤ, 2 * (Q.rect a).x₀ ≤ i → i < 2 * (Q.rect a).x₁ → 2 * (Q.rect a).y₀ ≤ j →
      j < 2 * (Q.rect a).y₁ → (i = 2 * (Q.rect a).x₀ ∨ j = 2 * (Q.rect a).y₀) →
      ∀ b, ¬ LatRect.Inner (Q.rect b) (i, j) := by
    intro i j h1 h2 h3 h4 h5 b hb
    obtain ⟨b1, b2, b3, b4⟩ := hb
    simp only at b1 b2 b3 b4
    have hab : a ≠ b := by rintro rfl; omega
    exact Q.disjoint a b hab (i / 2) (j / 2) ⟨by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega⟩
  by_cases hv : (Q.rect a).vertical = true
  · refine key ((Q.rect a).x₀, (Q.rect a).y₀, .S) w h hh1 hw1 (by unfold cells; rw [hw', hh'])
      (by unfold wid; rw [ite_eq_left hv, hw']) (hinside _ _ ⟨le_rfl, hx, le_rfl, hy⟩ _) ?_ ?_ ?_ ?_ ?_
    · simp only [loc, LatRect.Inner]; omega
    · simp only [loc]
      exact hside _ _ (by omega) (by omega) (by omega) (by omega) (Or.inr (by omega))
    · intro x y q1 q2 q3 q4
      simp only [loc]
      refine hdeep _ ?_ ?_ ?_ ?_ <;> simp only <;> (try rw [hw, ew]) <;> (try rw [hh, eh]) <;> omega
    · intro x y q1 q2 q3 q4
      simp only [loc, opR]
      rw [hw, hh, ew, eh]
      exact ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩
    · intro x y q1 q2 q3 q4
      simp only [loc, clR]
      rw [hw, hh, ew, eh]
      exact ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩
  · have e1 : ((Q.rect a).y₁ - 1 + 1) = (Q.rect a).y₀ + h := by omega
    refine key ((Q.rect a).x₀, (Q.rect a).y₁ - 1, .W) h w hw1 hh1
      (by unfold cells; rw [hw', hh', mul_comm])
      (by unfold wid; rw [ite_eq_right hv, hh']) (hinside _ _ ⟨le_rfl, hx, by omega, by omega⟩ _)
      ?_ ?_ ?_ ?_ ?_
    · simp only [loc, LatRect.Inner]; omega
    · simp only [loc]
      exact hside _ _ (by omega) (by omega) (by omega) (by omega) (Or.inl (by omega))
    · intro x y q1 q2 q3 q4
      simp only [loc, e1, eh]
      refine hdeep _ ?_ ?_ ?_ ?_ <;> simp only <;> (try rw [hw, ew]) <;> (try rw [hh, eh]) <;> omega
    · intro x y q1 q2 q3 q4
      simp only [loc, opR, e1, eh]
      rw [hw, hh, ew, eh]
      exact ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩
    · intro x y q1 q2 q3 q4
      simp only [loc, clR, e1, eh]
      rw [hw, hh, ew, eh]
      exact ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩

/-- All combs together. -/
theorem all_cuts {N : ℕ} (hN : 4 ≤ N) (Q : LatPacking k) :
    ∃ P, Cov (edgePerim (base N Q.R)) (2 * ∑ t ∈ Q.R, (wt N Q.R t : ℤ) + 144 * Q.R.card +
        42 * (nodes Q).card + ∑ a, if (Q.rect a).free then 0 else 4 * N * (wid (Q.rect a) : ℤ)) P ∧
      64 * N ^ 2 * ∑ a, cells (Q.rect a) ≤ edgePerim P + 224 * N * ∑ a, cells (Q.rect a) := by
  classical
  set lo := edgePerim (base N Q.R) with hlo
  obtain ⟨P₀, hst⟩ := exists_network hN Q lo
  obtain ⟨P, hP⟩ := comb lo P₀ (fun a => opR N (Q.rect a)) (fun a => clR N (Q.rect a))
    (fun a => if (Q.rect a).free then 0 else 4 * N * (wid (Q.rect a) : ℤ))
    (fun a => 64 * N ^ 2 * cells (Q.rect a) - 224 * N * cells (Q.rect a)) univ (by
      intro a _ P hP hcl
      by_cases hf : (Q.rect a).free = true
      · simp only [hf, ite_true]
        exact free_op hN Q hst a hP hcl hf
      · simp only [hf]
        exact paid_op hN Q hst a hP hcl)
    (fun a _ b _ hab c hc => clR_opR (by omega) (Q.disjoint a b hab) hc)
  have h0 := Cov.init (base_admissible (N := N) (by omega) Q.conn Q.coconn)
  have h1 := hP.cov _ (hst.cut.cov _ h0)
  refine ⟨P, ?_, ?_⟩
  · have h2 := exc_base_le (N := N) (by omega) Q.R
    refine ⟨h1.adm, h1.exc_le.trans (by omega), fun p q1 q2 q3 => ?_⟩
    obtain ⟨P', w1, w2, w3⟩ := h1.cover p q1 q2 q3
    exact ⟨P', w1, w2, by omega⟩
  · have h2 := hP.gain
    rw [mul_sum, mul_sum]
    have h3 : ∑ a, 64 * N ^ 2 * cells (Q.rect a) ≤
        ∑ a, (64 * N ^ 2 * cells (Q.rect a) - 224 * N * cells (Q.rect a)) +
          ∑ a, 224 * N * cells (Q.rect a) := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun a _ => by omega
    omega

end Real

open SquareRootLimitPolyominoSitePerimeter.Real in
/-- **Lattice packings give polyominoes.** For some positive natural number `c` and some natural number `K`,
at every scale `c F` with `F` large, every even perimeter from `K F` up to the scaled area minus `K F` is
attained by an admissible set whose excess is at most the scaled cost plus `K`. -/
theorem LatPacking.realize {k : ℕ} (Q : LatPacking k) :
    ∃ c K F₀ : ℕ, 0 < c ∧ ∀ F : ℕ, F₀ ≤ F → ∀ p : ℕ, Even p → K * F ≤ p →
      (p : ℝ) ≤ Q.area * (c * F : ℝ) ^ 2 - K * F →
      ∃ P : Finset (ℤ × ℤ), AdmissibleHoleFree P ∧ edgePerim P = p ∧
        8 * (sitePerim P : ℝ) - 3 * (edgePerim P : ℝ) ≤ Q.cost * (c * F : ℝ) + K := by
  set A := ∑ a, cells (Q.rect a) with hA
  have hcells : ∀ r : LatRect, (cells r : ℝ) = r.toMarked.area := by
    intro r
    unfold cells MarkedRectangle.area LatRect.toMarked
    have h1 : (((r.x₁ - r.x₀).toNat : ℤ)) = r.x₁ - r.x₀ := Int.toNat_of_nonneg (by have := r.hx; omega)
    have h2 : (((r.y₁ - r.y₀).toNat : ℤ)) = r.y₁ - r.y₀ := Int.toNat_of_nonneg (by have := r.hy; omega)
    have h1' : ((r.x₁ - r.x₀).toNat : ℝ) = r.x₁ - r.x₀ := by exact_mod_cast h1
    have h2' : ((r.y₁ - r.y₀).toNat : ℝ) = r.y₁ - r.y₀ := by exact_mod_cast h2
    push_cast
    rw [h1', h2']
  have hwid : ∀ r : LatRect, (wid r : ℝ) = r.toMarked.width := by
    intro r
    have h1 : (((r.x₁ - r.x₀).toNat : ℤ)) = r.x₁ - r.x₀ := Int.toNat_of_nonneg (by have := r.hx; omega)
    have h2 : (((r.y₁ - r.y₀).toNat : ℤ)) = r.y₁ - r.y₀ := Int.toNat_of_nonneg (by have := r.hy; omega)
    have h1' : ((r.x₁ - r.x₀).toNat : ℝ) = r.x₁ - r.x₀ := by exact_mod_cast h1
    have h2' : ((r.y₁ - r.y₀).toNat : ℝ) = r.y₁ - r.y₀ := by exact_mod_cast h2
    unfold wid MarkedRectangle.width LatRect.toMarked
    simp only
    split_ifs
    · exact h1'
    · exact h2'
  have hAr : Q.area = A := by
    unfold LatPacking.area
    rw [hA]; push_cast
    exact sum_congr rfl fun a _ => (hcells _).symm
  refine ⟨8, 144 * Q.R.card + 42 * (nodes Q).card + 224 * A + 60, 4, by norm_num, ?_⟩
  intro F hF p hp h1 h2
  obtain ⟨P, hP, hgain⟩ := all_cuts hF Q
  rw [← hA] at hgain
  have hlo : edgePerim (base F Q.R) ≤ p := by
    refine (edgePerim_base_le (by omega) Q.R).trans (le_trans ?_ h1)
    nlinarith [Nat.zero_le (F * Q.R.card), Nat.zero_le (F * (nodes Q).card), Nat.zero_le (F * A)]
  have hhi : p ≤ edgePerim P := by
    have h3 : (64 * (F : ℝ) ^ 2 * A) ≤ edgePerim P + 224 * F * A := by exact_mod_cast hgain
    rw [hAr] at h2
    push_cast at h2
    have : (p : ℝ) ≤ edgePerim P := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) F) (Nat.cast_nonneg (α := ℝ) Q.R.card),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) F) (Nat.cast_nonneg (α := ℝ) (nodes Q).card),
        Nat.cast_nonneg (α := ℝ) F]
    exact_mod_cast this
  obtain ⟨P', w1, w2, w3⟩ := hP.cover p hp hlo hhi
  refine ⟨P', w1, w2, ?_⟩
  unfold exc at w3
  have w4 : 8 * (sitePerim P' : ℝ) - 3 * (edgePerim P' : ℝ) ≤
      2 * ∑ t ∈ Q.R, (wt F Q.R t : ℝ) + 144 * Q.R.card + 42 * (nodes Q).card +
        ∑ a, (if (Q.rect a).free then 0 else 4 * F * (wid (Q.rect a) : ℝ)) + 60 := by
    exact_mod_cast w3
  refine w4.trans ?_
  rw [sum_wt]
  have w5 : ∑ a, (if (Q.rect a).free then 0 else 4 * F * (wid (Q.rect a) : ℝ)) =
      4 * F * ∑ a, if (Q.rect a).free then 0 else (Q.rect a).toMarked.width := by
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    split_ifs
    · rw [mul_zero]
    · rw [hwid]
  rw [w5]
  unfold LatPacking.cost
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) A]

end SquareRootLimitPolyominoSitePerimeter
