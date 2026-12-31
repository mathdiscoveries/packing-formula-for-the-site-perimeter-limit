/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RealAvoid

/-!
# Combs in scaled rectangles

The combs of the standard frame are placed in a scaled free rectangle, strip by strip from its exposed end,
and in a scaled paid rectangle, from the middle of one base.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Finset

namespace Real

/-- Depth and position along the base as a frame. -/
def dv : Side → ℤ × ℤ
  | .S => (0, 1)
  | .E => (-1, 0)
  | .N => (0, -1)
  | .W => (1, 0)

/-- The direction of the base. -/
def av : Side → ℤ × ℤ
  | .S => (1, 0)
  | .E => (0, 1)
  | .N => (-1, 0)
  | .W => (0, -1)

theorem orth_dv (s : Side) : Orth (dv s) (av s) := by
  cases s <;> simp [Orth, dv, av]

theorem fr_loc (M : ℤ) (t : Tri) (b₀ a b : ℤ) :
    fr (loc M t (b₀, 0)) (dv t.2.2) (av t.2.2) (a, b) = loc M t (b₀ + b, a) := by
  obtain ⟨i, j, s⟩ := t
  cases s <;> refine Prod.ext ?_ ?_ <;> simp only [fr, loc, dv, av] <;> ring

/-- The comb of one unit strip whose end is an exposed base. -/
theorem strip_cut (lo : ℕ) {N h : ℕ} (hN : 4 ≤ N) (hh : 1 ≤ h) {R : Finset Tri} {t : Tri}
    (ht : t ∈ R) (hu : t.across ∉ R) {P : Finset (ℤ × ℤ)} (hP : P ⊆ base N R)
    (hin : ∀ a b : ℤ, 0 ≤ a → a ≤ 8 * N * h - 2 → 2 ≤ b → b ≤ 8 * N - 2 →
      loc (8 * N) t (b, a) ∈ base N R → loc (8 * N) t (b, a) ∈ P)
    (hop : ∀ a b : ℤ, 1 ≤ a → a ≤ 8 * N * h - 2 → 2 ≤ b → b ≤ 8 * N - 2 →
      loc (8 * N) t (b, a) ∈ base N R) :
    ∃ P', Cut lo P P' {c | ∃ a b : ℤ, 1 ≤ a ∧ a ≤ 8 * N * h - 2 ∧ 2 ≤ b ∧ b ≤ 8 * N - 2 ∧
      c = loc (8 * N) t (b, a)} 0 (8 * (4 * N * h - 2) * (2 * N - 3)) := by
  have hf := orth_dv t.2.2
  set f := frame (loc (8 * N) t (0, 0)) (dv t.2.2) (av t.2.2) hf with hfd
  have hfc : ∀ a b : ℤ, f (a, b) = loc (8 * N) t (b, a) := fun a b => by
    have := fr_loc (8 * N) t 0 a b
    rwa [zero_add] at this
  have hNh : 4 ≤ N * h := le_trans hN (Nat.le_mul_of_pos_right N hh)
  have en : ((4 * N * h - 2 : ℕ) : ℤ) = 4 * (N * h) - 2 := by
    rw [mul_assoc]; omega
  have em : ((2 * N - 3 : ℕ) : ℤ) = 2 * N - 3 := by omega
  have eh : 8 * (N : ℤ) * h = 8 * (N * h) := by ring
  have hNh' : (4 : ℤ) ≤ N * h := by exact_mod_cast hNh
  obtain ⟨P', h1⟩ := free_std lo (pull f P) (4 * N * h - 2) (2 * N - 3) (by
    intro k hk hk'
    rw [mem_pull, hfc]
    intro hc
    refine (mem_base (by omega)).1 (hP hc) ?_
    have := out_zig (N := N) (by omega) hu (a := 4 * k) (by omega) (by omega)
    have hz := zig_spec (8 * N) (4 * k)
    rwa [show zig (8 * N) (4 * (k : ℤ)) = 0 by omega, neg_zero] at this) (by
    intro a b q1 q2 q3 q4 q5
    rw [mem_pull, hfc]
    rw [en] at q2
    rw [em] at q4
    refine hin a b q1 (by omega) (by omega) (by omega) ?_
    rcases eq_or_lt_of_le q1 with rfl | hq
    · have hz := zig_spec (8 * N) b
      have := q5 rfl
      have h3 := mem_zig (N := N) (by omega) ht (a := b) (b := 0) (by omega) (by omega) le_rfl (by omega)
      rwa [neg_zero] at h3
    · exact hop a b (by omega) (by omega) (by omega) (by omega))
  refine ⟨_, (h1.push (isSym_frame hf _)).mono ?_ le_rfl le_rfl⟩
  intro c hc
  obtain ⟨⟨a, b⟩, hab⟩ : ∃ x, f.symm c = x := ⟨_, rfl⟩
  have hc : f.symm c ∈ {c : ℤ × ℤ | 1 ≤ c.1 ∧ c.1 ≤ 2 * ((4 * N * h - 2 : ℕ) : ℤ) ∧ 7 ≤ c.2 ∧
    c.2 ≤ 4 * ((2 * N - 3 : ℕ) : ℤ) + 5} := hc
  rw [hab] at hc
  obtain ⟨q1, q2, q3, q4⟩ := hc
  simp only at q1 q2 q3 q4
  rw [en] at q2
  rw [em] at q4
  refine ⟨a, b, q1, by omega, by omega, by omega, ?_⟩
  rw [← hfc, ← hab, f.apply_symm_apply]

/-- The comb of a free rectangle, one strip after another. -/
theorem free_cut (lo : ℕ) {N h w : ℕ} (hN : 4 ≤ N) (hh : 1 ≤ h) {R : Finset Tri} (t : ℕ → Tri)
    (ht : ∀ i < w, t i ∈ R) (hu : ∀ i < w, (t i).across ∉ R) {P : Finset (ℤ × ℤ)}
    (hP : P ⊆ base N R) (r : LatRect)
    (hin : ∀ i < w, ∀ a b : ℤ, 0 ≤ a → a ≤ 8 * N * h - 2 → 2 ≤ b → b ≤ 8 * N - 2 →
      loc (8 * N) (t i) (b, a) ∈ base N R → loc (8 * N) (t i) (b, a) ∈ P)
    (hop : ∀ i < w, ∀ a b : ℤ, 1 ≤ a → a ≤ 8 * N * h - 2 → 2 ≤ b → b ≤ 8 * N - 2 →
      loc (8 * N) (t i) (b, a) ∈ base N R ∧ loc (8 * N) (t i) (b, a) ∈ opR N r)
    (hd : ∀ i < w, ∀ i' < w, i ≠ i' → ∀ a b a' b' : ℤ, 2 ≤ b → b ≤ 8 * N - 2 → 2 ≤ b' →
      b' ≤ 8 * N - 2 → loc (8 * N) (t i) (b, a) ≠ loc (8 * N) (t i') (b', a')) :
    ∃ P', Cut lo P P' (opR N r) 0 (w * (8 * (4 * N * h - 2) * (2 * N - 3))) := by
  obtain ⟨P', h1⟩ := comb lo P (fun i => {c | ∃ a b : ℤ, 1 ≤ a ∧ a ≤ 8 * N * h - 2 ∧ 2 ≤ b ∧
      b ≤ 8 * N - 2 ∧ c = loc (8 * N) (t i) (b, a)})
    (fun i => {c | ∃ a b : ℤ, 2 ≤ b ∧ b ≤ 8 * N - 2 ∧ c = loc (8 * N) (t i) (b, a)})
    (fun _ => 0) (fun _ => 8 * (4 * N * h - 2) * (2 * N - 3)) (range w) (by
      intro i hi P₁ hP₁ hN₁
      rw [mem_range] at hi
      exact strip_cut lo hN hh (ht i hi) (hu i hi) (hP₁.trans hP)
        (fun a b q1 q2 q3 q4 q5 => hN₁ _ ⟨a, b, q3, q4, rfl⟩ (hin i hi a b q1 q2 q3 q4 q5))
        (fun a b q1 q2 q3 q4 => (hop i hi a b q1 q2 q3 q4).1)) (by
      rintro i hi i' hi' hne c ⟨a, b, q1, q2, rfl⟩ ⟨a', b', -, -, q3, q4, q5⟩
      rw [mem_range] at hi hi'
      exact hd i hi i' hi' hne a b a' b' q1 q2 q3 q4 q5)
  refine ⟨P', h1.mono ?_ (by simp) (by simp)⟩
  rintro c ⟨i, hi, a, b, q1, q2, q3, q4, rfl⟩
  exact (hop i (mem_range.1 hi) a b q1 q2 q3 q4).2

/-- The comb of a paid rectangle, entered at the middle of the base of `t`. -/
theorem paid_cut (lo : ℕ) {N h w : ℕ} (hN : 4 ≤ N) (hh : 1 ≤ h) (hw : 1 ≤ w) (t : Tri)
    {P : Finset (ℤ × ℤ)} (r : LatRect)
    (h0 : (loc (8 * N) t (4 * N, 0) ∉ P ∧ ∀ a b : ℤ, 0 ≤ a → a ≤ 1 → -2 ≤ b → b ≤ 2 →
      (a, b) ≠ (0, 0) → loc (8 * N) t (4 * N + b, a) ∈ P) ∨ loc (8 * N) t (4 * N, 1) ∉ P)
    (hin : ∀ a b : ℤ, 2 ≤ a → a ≤ 8 * N * h - 2 → 2 ≤ b → b ≤ 8 * N * w - 2 →
      loc (8 * N) t (b, a) ∈ P)
    (hop : ∀ a b : ℤ, 1 ≤ a → a ≤ 8 * N * h - 2 → 2 ≤ b → b ≤ 8 * N * w - 2 →
      loc (8 * N) t (b, a) ∈ opR N r) :
    ∃ P', Cut lo P P' (opR N r) (4 * N * w) (8 * (4 * N * h - 6) * (2 * N * w - 4)) := by
  have hf := orth_dv t.2.2
  set f := frame (loc (8 * N) t (4 * N, 0)) (dv t.2.2) (av t.2.2) hf with hfd
  have hfc : ∀ a b : ℤ, f (a, b) = loc (8 * N) t (4 * N + b, a) := fun a b =>
    fr_loc (8 * N) t (4 * N) a b
  have hNh : 4 ≤ N * h := le_trans hN (Nat.le_mul_of_pos_right N hh)
  have hNw : N ≤ N * w := Nat.le_mul_of_pos_right N hw
  have en : ((4 * N * h - 6 : ℕ) : ℤ) = 4 * (N * h) - 6 := by
    rw [mul_assoc]; push_cast [show 6 ≤ 4 * (N * h) by omega]; ring
  have em : ((2 * (N * w) - N - 2 : ℕ) : ℤ) = 2 * (N * w) - N - 2 := by
    push_cast [show N ≤ 2 * (N * w) by omega, show 2 ≤ 2 * (N * w) - N by omega]; ring
  have em' : ((N - 2 : ℕ) : ℤ) = N - 2 := by omega
  have eh : 8 * (N : ℤ) * h = 8 * (N * h) := by ring
  have ew : 8 * (N : ℤ) * w = 8 * (N * w) := by ring
  have ew' : 4 * (N : ℤ) * w = 4 * (N * w) := by ring
  have hNh' : (4 : ℤ) ≤ N * h := by exact_mod_cast hNh
  have hNw' : (N : ℤ) ≤ N * w := by exact_mod_cast hNw
  obtain ⟨P', h1⟩ := paid_std lo (pull f P) (4 * N * h - 6) (2 * (N * w) - N - 2) (N - 2) (by
    rcases h0 with ⟨h0, h0'⟩ | h0
    · refine Or.inl ⟨?_, fun a b q1 q2 q3 q4 q5 => ?_⟩
      · rw [mem_pull, hfc, add_zero]; exact h0
      · rw [mem_pull, hfc]; exact h0' a b q1 q2 q3 q4 q5
    · right
      rw [mem_pull, hfc, add_zero]; exact h0) (by
    intro a b q1 q2 q3 q4
    rw [mem_pull, hfc]
    rw [en] at q2
    rw [em'] at q3
    rw [em] at q4
    exact hin a (4 * N + b) q1 (by omega) (by omega) (by omega))
  have es : 2 * (N * w) - N - 2 + (N - 2) = 2 * N * w - 4 := by rw [mul_assoc]; omega
  refine ⟨_, (h1.push (isSym_frame hf _)).mono ?_ ?_ ?_⟩
  · intro c hc
    obtain ⟨⟨a, b⟩, hab⟩ : ∃ x, f.symm c = x := ⟨_, rfl⟩
    have hc : f.symm c ∈ {c : ℤ × ℤ | 1 ≤ c.1 ∧ c.1 ≤ 2 * ((4 * N * h - 6 : ℕ) : ℤ) + 9 ∧
      -(4 * ((N - 2 : ℕ) : ℤ) + 4) ≤ c.2 ∧ c.2 ≤ 4 * ((2 * (N * w) - N - 2 : ℕ) : ℤ) + 4 ∧
      (c.1 = 1 → -1 ≤ c.2 ∧ c.2 ≤ 1)} := hc
    rw [hab] at hc
    obtain ⟨q1, q2, q3, q4, -⟩ := hc
    simp only at q1 q2 q3 q4
    rw [en] at q2
    rw [em'] at q3
    rw [em] at q4
    have := hop a (4 * N + b) q1 (by omega) (by omega) (by omega)
    rwa [← hfc, ← hab, f.apply_symm_apply] at this
  · rw [em, em']; omega
  · rw [es]

end Real

end SquareRootLimitPolyominoSitePerimeter
