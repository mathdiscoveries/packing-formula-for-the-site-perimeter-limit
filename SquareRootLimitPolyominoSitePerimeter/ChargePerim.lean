/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ChargeSum

/-!
# The perimeter of the region within the budget

The exposed half diagonals of the region are paid by the first rule and its exposed bases are units of
bases at open ends. What the rules demand beyond this is the payment `pay`, which is available for the
widths of the strips.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Charge

open Finset ENNReal

variable {P : Finset (ℤ × ℤ)} {n : ℤ}

theorem next_ne_across : ∀ t : Tri, t.next ≠ t.across ∧ t.prev ≠ t.across
  | (i, j, s) => by cases s <;> simp [Tri.next, Tri.prev, Tri.across]

theorem turn_ne_flip (h : Frame) : tri h.turn ≠ tri h.flip := by
  rw [tri_flip]
  rcases tri_turn h with h2 | h2
  · rw [h2.1]; exact (next_ne_across _).1
  · rw [h2.1]; exact (next_ne_across _).2

/-- An exposed half diagonal of the region is one of the first rule. -/
theorem exh_of_exposed (hn : Inside P n) {h : Frame} (h1 : tri h ∈ region P n)
    (h2 : tri h.turn ∉ region P n) : Exh (region P n) P h.turn := by
  refine ⟨h2, ?_⟩
  have h3 := not_cov_of_not_region hn h2
  have hz := zero_of_not_cov h3
  rcases cov_cases (cov_of_exposed hn h1 (adj_turn h) h2) with hf | ⟨g, hg, k, hk, e⟩
  · intro h4
    simp only [Frame.pt_turn] at hz h4
    exact hf ⟨hz.1, h4⟩
  · exfalso
    have ha : triGraph.Adj (tri k) (tri h.turn) := e ▸ adj_turn h
    rcases ot_nbr hg hk ha with hc | ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact h3 hc
    · refine turn_ne_flip h ?_
      rw [h5, tri_flip h, ← e, ← tri_flip, h6, Frame.flip_flip]
    · refine turn_ne_flip h ?_
      rw [h5, tri_flip h, ← e, ← tri_flip, h6, Frame.flip_flip]

/-- An exposed base of the region is a unit of the base at an open end. -/
theorem base_of_exposed (hn : Inside P n) {t : Tri} (h1 : t ∈ region P n)
    (h2 : t.across ∉ region P n) : ∃ g, Opn P g ∧
      ((t = tri g.inn.flip ∧ tri g.inn ∉ region P n) ∨
        (t = tri g.out.flip ∧ tri g.out ∉ region P n)) := by
  obtain ⟨h, rfl⟩ := exists_tri t
  rw [← tri_flip] at h2
  have h3 := not_cov_of_not_region hn h2
  have hz := zero_of_not_cov h3
  rcases cov_cases (cov_of_exposed hn h1 (adj_flip h) h2) with hf | ⟨g, hg, k, hk, e⟩
  · exfalso
    simp only [Frame.pt_flip, neg_zero] at hz
    exact hf hz
  · have ha : triGraph.Adj (tri k) (tri h.flip) := e ▸ adj_flip h
    refine ⟨g, hg, ?_⟩
    rcases ot_nbr hg hk ha with hc | ⟨h5, h6⟩ | ⟨h5, h6⟩
    · exact absurd hc h3
    · exact Or.inl ⟨by rw [← e, h6], h5 ▸ h2⟩
    · exact Or.inr ⟨by rw [← e, h6], h5 ▸ h2⟩

open Classical in
/-- The number of exposed half diagonals. -/
noncomputable def halves (R : Finset Tri) : ℕ :=
  ((R ×ˢ (univ : Finset Bool)).filter fun q => tri (name q.1 q.2).turn ∉ R).card

open Classical in
/-- The number of exposed bases. -/
noncomputable def bases (R : Finset Tri) : ℕ := (R.filter fun t => t.across ∉ R).card

theorem triPerim_eq (R : Finset Tri) : 2 * triPerim R = 2 * bases R + halves R := by
  classical
  rw [triPerim, bases, halves, card_filter, card_filter, sum_product]
  push_cast
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_bool, (tri_name_turn t).1, (tri_name_turn t).2]
  by_cases h1 : t.across ∈ R <;> by_cases h2 : t.next ∈ R <;> by_cases h3 : t.prev ∈ R <;>
    simp [h1, h2, h3] <;> norm_num

theorem halves_le (hn : Inside P n) :
    (halves (region P n) : ℝ≥0∞) ≤ tot (Exh (region P n) P) := by
  classical
  rw [halves, card_eq_sum_ones, Nat.cast_sum]
  have h1 : ∀ q ∈ (region P n ×ˢ (univ : Finset Bool)).filter
      (fun q => tri (name q.1 q.2).turn ∉ region P n),
      ((1 : ℕ) : ℝ≥0∞) ≤ ind (Exh (region P n) P (name q.1 q.2).turn) := by
    intro q hq
    rw [mem_filter, mem_product] at hq
    rw [ind_pos (exh_of_exposed hn (by rw [tri_name]; exact hq.1.1) hq.2), Nat.cast_one]
  refine (sum_le_sum h1).trans ((ENNReal.sum_le_tsum _).trans ?_)
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun q : Tri × Bool => (name q.1 q.2).turn)
    (Frame.turnE.injective.comp name_injective) fun g => ind (Exh (region P n) P g)

theorem bases_le (hn : Inside P n) : (bases (region P n) : ℝ≥0∞) ≤
    tot (fun g => Opn P g ∧ tri g.inn ∉ region P n) +
      tot (fun g => Opn P g ∧ tri g.out ∉ region P n) := by
  classical
  let top : Frame × Bool → Frame := fun q => if q.2 then q.1.out else q.1.inn
  let ψ : Frame × Bool → Prop := fun q => Opn P q.1 ∧ tri (top q) ∉ region P n
  have h0 : ∀ t : ((region P n).filter fun t => t.across ∉ region P n),
      ∃ q, ψ q ∧ (t : Tri) = tri (top q).flip := by
    rintro ⟨t, ht⟩
    rw [mem_filter] at ht
    obtain ⟨g, hg, h | h⟩ := base_of_exposed hn ht.1 ht.2
    · exact ⟨(g, false), ⟨hg, h.2⟩, h.1⟩
    · exact ⟨(g, true), ⟨hg, h.2⟩, h.1⟩
  choose s hs hst using h0
  have hinj : Function.Injective s := by
    intro t t' h
    exact Subtype.ext (by rw [hst t, hst t', h])
  have h1 := ENNReal.tsum_comp_le_tsum_of_injective hinj fun q => ind (ψ q)
  have h2 : ∑' t, ind (ψ (s t)) = (bases (region P n) : ℝ≥0∞) := by
    rw [tsum_congr fun t => ind_pos (hs t), tsum_fintype, sum_const, nsmul_eq_mul, mul_one, bases,
      card_univ, Fintype.card_coe]
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  refine (ENNReal.tsum_prod (f := fun g b => ind (ψ (g, b)))).trans ?_
  simp only [tsum_bool, ENNReal.tsum_add]
  rfl

/-- What remains of the demands at a frame for the widths of the strips; the exits are read at the zero
from which they lead. -/
noncomputable def pay (R : Finset Tri) (P : Finset (ℤ × ℤ)) (δ : ℤ × ℤ → ℕ) (g : Frame) : ℝ≥0∞ :=
  4 * ind (Jag P g) + 4 * ind (SglA P g) + 4 * ind (SglB P g) + 2 * ind (Ext P δ (g.mv 0 1)) +
    (ind (Opn P g ∧ tri g.inn ∈ R) + ind (Opn P g ∧ tri g.out ∈ R))

theorem open_units (o a b : Prop) :
    ind (o ∧ a) + ind (o ∧ b) + 4 * (ind (o ∧ ¬a) + ind (o ∧ ¬b)) ≤
      2 * ind o + 4 * ind (o ∧ (¬a ∨ ¬b)) + 2 * ind (o ∧ ¬a ∧ ¬b) := by
  by_cases ho : o <;> by_cases ha : a <;> by_cases hb : b <;> simp [ind, ho, ha, hb] <;> norm_num

/-- The perimeter of the region and the payments stay within the budget. -/
theorem perim_pay (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) (hn : Inside P n)
    (δ : ℤ × ℤ → ℕ) :
    4 * (bases (region P n) : ℝ≥0∞) + 2 * halves (region P n) + ∑' g, pay (region P n) P δ g ≤
      2 * tot (Live P) + tot (Str P) := by
  set R := region P n with hR
  refine le_trans ?_ (charge hP h3 (fun t => region_of_cov hn) δ)
  rw [add_comm (4 * _), add_assoc]
  refine add_le_add (mul_le_mul_right (halves_le hn) 2) ?_
  have hx : ∑' g : Frame, ind (Ext P δ (g.mv 0 1)) = tot (Ext P δ) :=
    (Frame.mvE 0 1).tsum_eq fun g => ind (Ext P δ g)
  have h1 : ∑' g, pay R P δ g = 4 * tot (Jag P) + 4 * tot (SglA P) + 4 * tot (SglB P) +
      2 * tot (Ext P δ) + ∑' g, (ind (Opn P g ∧ tri g.inn ∈ R) + ind (Opn P g ∧ tri g.out ∈ R)) := by
    simp only [pay, ENNReal.tsum_add, ENNReal.tsum_mul_left, hx]
    rfl
  have h2 := ENNReal.tsum_le_tsum fun g : Frame =>
    open_units (Opn P g) (tri g.inn ∈ R) (tri g.out ∈ R)
  have h4 := bases_le hn
  rw [← hR] at h4
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_add (f := fun g => ind (Opn P g ∧ tri g.inn ∉ R))] at h2
  have h5 : ∑' g : Frame, (2 * ind (Opn P g) + 4 * ind (Opn P g ∧ (tri g.inn ∉ R ∨ tri g.out ∉ R)) +
      2 * ind (Opn P g ∧ tri g.inn ∉ R ∧ tri g.out ∉ R)) =
      2 * tot (Opn P) + 4 * tot (OpnL R P) + 2 * tot (OpnT R P) := by
    simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    rfl
  rw [h5] at h2
  rw [h1, tsum_dem]
  calc _ = 4 * tot (Jag P) + 4 * tot (SglA P) + 4 * tot (SglB P) + 2 * tot (Ext P δ) +
        (∑' g, (ind (Opn P g ∧ tri g.inn ∈ R) + ind (Opn P g ∧ tri g.out ∈ R)) + 4 * bases R) := by
        ring
    _ ≤ 4 * tot (Jag P) + 4 * tot (SglA P) + 4 * tot (SglB P) + 2 * tot (Ext P δ) +
        (2 * tot (Opn P) + 4 * tot (OpnL R P) + 2 * tot (OpnT R P)) :=
        add_le_add le_rfl (le_trans (add_le_add le_rfl (mul_le_mul_right h4 4)) h2)
    _ = _ := by ring

end Charge

end SquareRootLimitPolyominoSitePerimeter
