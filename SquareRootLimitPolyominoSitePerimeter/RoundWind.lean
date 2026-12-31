/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.NumWinding

/-!
# Crossings on one side of a point

The crossing number of a side depends only on its ends when the side passes the height of the point on a known
side of the point. So the winding number is a sum over pieces of the closed curve that pass to the right.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Round

open Finset Num

/-- `1` when `a` is higher than `q`. -/
noncomputable def up (a q : ℝ × ℝ) : ℤ := if q.2 < a.2 then 1 else 0

theorem crossing_point {a b q : ℝ × ℝ} (h1 : a.2 ≤ q.2) (h2 : q.2 ≤ b.2) (h3 : a.2 < b.2) :
    ∃ x : ℝ, (x, q.2) ∈ segment ℝ a b ∧
      (b.1 - a.1) * (q.2 - a.2) - (b.2 - a.2) * (q.1 - a.1) = (b.2 - a.2) * (x - q.1) := by
  have h0 : 0 < b.2 - a.2 := sub_pos.2 h3
  refine ⟨a.1 + (q.2 - a.2) / (b.2 - a.2) * (b.1 - a.1), ?_, ?_⟩
  · rw [segment_eq_image']
    refine ⟨(q.2 - a.2) / (b.2 - a.2), ⟨div_nonneg (by linarith) h0.le,
      (div_le_one h0).2 (by linarith)⟩, Prod.ext ?_ ?_⟩
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
      field_simp
      ring
  · field_simp
    ring

/-- A side to the right of `q`. -/
theorem edgeWind_right {a b q : ℝ × ℝ} (h : ∀ x, (x, q.2) ∈ segment ℝ a b → q.1 < x) :
    edgeWind a b q = up b q - up a q := by
  unfold edgeWind up
  rcases lt_trichotomy a.2 b.2 with hab | hab | hab
  · by_cases h1 : a.2 ≤ q.2 ∧ q.2 < b.2
    · obtain ⟨x, hx, e⟩ := crossing_point h1.1 h1.2.le hab
      have : 0 < (b.2 - a.2) * (x - q.1) := mul_pos (sub_pos.2 hab) (sub_pos.2 (h x hx))
      rw [ite_eq_left ⟨h1.1, h1.2, by rw [e]; exact this⟩, ite_eq_left h1.2, ite_eq_right (not_lt.2 h1.1)]
      rfl
    · rw [ite_eq_right fun h' => h1 ⟨h'.1, h'.2.1⟩, ite_eq_right fun h' => by linarith [h'.1, h'.2.1]]
      by_cases h2 : q.2 < a.2
      · rw [ite_eq_left (h2.trans hab), ite_eq_left h2]; rfl
      · have h3 : ¬ q.2 < b.2 := fun h3 => h1 ⟨not_lt.1 h2, h3⟩
        rw [ite_eq_right h3, ite_eq_right h2]; rfl
  · rw [ite_eq_right fun h' => by linarith [h'.1, h'.2.1], ite_eq_right fun h' => by linarith [h'.1, h'.2.1], hab,
      sub_self]
  · by_cases h1 : b.2 ≤ q.2 ∧ q.2 < a.2
    · obtain ⟨x, hx, e⟩ := crossing_point h1.1 h1.2.le hab
      have h4 : 0 < (a.2 - b.2) * (x - q.1) :=
        mul_pos (sub_pos.2 hab) (sub_pos.2 (h x (by rwa [segment_symm])))
      rw [ite_eq_right fun h' => by linarith [h'.1, h'.2.1], ite_eq_left ⟨h1.1, h1.2, by linarith⟩,
        ite_eq_right (not_lt.2 h1.1), ite_eq_left h1.2]
      rfl
    · rw [ite_eq_right fun h' => by linarith [h'.1, h'.2.1], ite_eq_right fun h' => h1 ⟨h'.1, h'.2.1⟩]
      by_cases h2 : q.2 < b.2
      · rw [ite_eq_left h2, ite_eq_left (h2.trans hab)]; rfl
      · have h3 : ¬ q.2 < a.2 := fun h3 => h1 ⟨not_lt.1 h2, h3⟩
        rw [ite_eq_right h2, ite_eq_right h3]; rfl

/-- A side to the left of `q`. -/
theorem edgeWind_left {a b q : ℝ × ℝ} (h : ∀ x, (x, q.2) ∈ segment ℝ a b → x ≤ q.1) :
    edgeWind a b q = 0 := by
  unfold edgeWind
  rw [ite_eq_right, ite_eq_right]
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨x, hx, e⟩ := crossing_point h1 h2.le (h1.trans_lt h2)
    have : (a.2 - b.2) * (x - q.1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [h x (by rwa [segment_symm])])
    linarith
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨x, hx, e⟩ := crossing_point h1 h2.le (h1.trans_lt h2)
    have : (b.2 - a.2) * (x - q.1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [h x hx])
    linarith

/-- The crossings of a finite chain of sides. -/
noncomputable def chainWind (v : ℕ → ℝ × ℝ) (m n : ℕ) (q : ℝ × ℝ) : ℤ :=
  ∑ k ∈ Finset.Ico m n, edgeWind (v k) (v (k + 1)) q

theorem chainWind_right {v : ℕ → ℝ × ℝ} {m n : ℕ} (hmn : m ≤ n) {q : ℝ × ℝ}
    (h : ∀ k, m ≤ k → k < n → ∀ x, (x, q.2) ∈ segment ℝ (v k) (v (k + 1)) → q.1 < x) :
    chainWind v m n q = up (v n) q - up (v m) q := by
  rw [chainWind, ← Finset.sum_Ico_sub (fun k => up (v k) q) hmn]
  exact sum_congr rfl fun k hk => edgeWind_right (h k (mem_Ico.1 hk).1 (mem_Ico.1 hk).2)

theorem chainWind_left {v : ℕ → ℝ × ℝ} {m n : ℕ} {q : ℝ × ℝ}
    (h : ∀ k, m ≤ k → k < n → ∀ x, (x, q.2) ∈ segment ℝ (v k) (v (k + 1)) → x ≤ q.1) :
    chainWind v m n q = 0 :=
  sum_eq_zero fun k hk => edgeWind_left (h k (mem_Ico.1 hk).1 (mem_Ico.1 hk).2)

theorem chainWind_split {v : ℕ → ℝ × ℝ} {κ : ℕ → ℕ} (hκ : Monotone κ) (H : ℕ) (q : ℝ × ℝ) :
    chainWind v (κ 0) (κ H) q = ∑ c ∈ range H, chainWind v (κ c) (κ (c + 1)) q := by
  induction H with
  | zero => simp [chainWind]
  | succ H ih =>
    rw [sum_range_succ, ← ih, chainWind, chainWind, chainWind,
      sum_Ico_consecutive _ (hκ (Nat.zero_le _)) (hκ (Nat.le_succ _))]

/-- The closed polygon through `v 0, …, v (n - 1)`. -/
def chainPoly (v : ℕ → ℝ × ℝ) (n : ℕ) : Polygon (ℝ × ℝ) n := ⟨fun i => v i⟩

theorem chain_next {v : ℕ → ℝ × ℝ} {n : ℕ} (hv : v n = v 0) (i : Fin n) :
    v (finRotate n i : Fin n) = v (i + 1) := by
  obtain _ | n := n
  · exact i.elim0
  by_cases h : i = Fin.last n
  · subst h
    rw [finRotate_last]
    simpa using hv.symm
  · rw [coe_finRotate_of_ne_last h]

theorem winding_chainPoly {v : ℕ → ℝ × ℝ} {n : ℕ} (hv : v n = v 0) (q : ℝ × ℝ) :
    winding (chainPoly v n) q = chainWind v 0 n q := by
  rw [winding, chainWind, ← range_eq_Ico, ← Fin.sum_univ_eq_sum_range
    (fun k => edgeWind (v k) (v (k + 1)) q)]
  refine sum_congr rfl fun i _ => ?_
  show edgeWind (v i) (v (finRotate n i : Fin n)) q = _
  rw [chain_next hv]

theorem mem_chain_boundary {v : ℕ → ℝ × ℝ} {n : ℕ} (hv : v n = v 0) (z : ℝ × ℝ) :
    z ∈ (chainPoly v n).boundary ℝ ↔ ∃ k < n, z ∈ segment ℝ (v k) (v (k + 1)) := by
  have e : ∀ i : Fin n, (chainPoly v n).edgeSet ℝ i = segment ℝ (v i) (v (i + 1)) := by
    intro i
    show affineSegment ℝ (v i) (v (finRotate n i : Fin n)) = _
    rw [chain_next hv, affineSegment_eq_segment]
  rw [Polygon.boundary, Set.mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, i.2, by rwa [e] at hi⟩
  · rintro ⟨k, hk, hz⟩
    exact ⟨⟨k, hk⟩, by rwa [e]⟩

/-- Points outside a square that contains the vertices have winding number zero. -/
theorem winding_outside {v : ℕ → ℝ × ℝ} {n : ℕ} (hv : v n = v 0) {N : ℝ} {q : ℝ × ℝ}
    (hN : ∀ k ≤ n, |(v k).1| ≤ N ∧ |(v k).2| ≤ N) (hq : N < |q.1| ∨ N < |q.2|) :
    winding (chainPoly v n) q = 0 := by
  rw [winding_chainPoly hv]
  have hseg : ∀ k, k < n → ∀ x, (x, q.2) ∈ segment ℝ (v k) (v (k + 1)) → |x| ≤ N ∧ |q.2| ≤ N := by
    intro k hk x hx
    have hc : Convex ℝ (Set.Icc (-N) N ×ˢ Set.Icc (-N) N) := (convex_Icc _ _).prod (convex_Icc _ _)
    have hm : ∀ m ≤ n, v m ∈ Set.Icc (-N) N ×ˢ Set.Icc (-N) N := fun m hm =>
      ⟨abs_le.1 (hN m hm).1, abs_le.1 (hN m hm).2⟩
    have := hc.segment_subset (hm k hk.le) (hm (k + 1) hk) hx
    exact ⟨abs_le.2 this.1, abs_le.2 this.2⟩
  by_cases h2 : N < |q.2|
  · exact chainWind_left fun k _ hk x hx => absurd (hseg k hk x hx).2 (not_le.2 h2)
  have h1 : N < |q.1| := hq.resolve_right h2
  rcases lt_abs.1 h1 with h | h
  · exact chainWind_left fun k _ hk x hx => ((abs_le.1 (hseg k hk x hx).1).2.trans h.le)
  · rw [chainWind_right (Nat.zero_le n) fun k _ hk x hx => by
      linarith [(abs_le.1 (hseg k hk x hx).1).1], hv, sub_self]

end Round

end SquareRootLimitPolyominoSitePerimeter
