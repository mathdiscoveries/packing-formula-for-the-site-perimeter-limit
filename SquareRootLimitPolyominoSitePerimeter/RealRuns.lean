/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RealFrame

/-!
# Chains, corridors and combs

Chains of crosses, and what is built from them: a corridor that joins two hubs, a corridor that starts at
a boundary corner, the comb of a rectangle whose end lies on the boundary, and the comb of a rectangle
that is entered through a transverse row.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Finset

namespace Real

theorem mk_mem_cross4 {a b x y : ℤ} : (a, b) ∈ cross4 x y ↔ (a = x ∧ b = y) ∨ (a = x + 1 ∧ b = y) ∨
    (a = x ∧ b = y + 1) ∨ (a = x ∧ b = y - 1) := by
  simp only [cross4, mem_insert, mem_singleton, Prod.mk.injEq]

theorem mk_mem_cross5 {a b x y : ℤ} : (a, b) ∈ cross5 x y ↔ (a = x ∧ b = y) ∨ (a = x + 1 ∧ b = y) ∨
    (a = x ∧ b = y + 1) ∨ (a = x ∧ b = y - 1) ∨ (a = x - 1 ∧ b = y) := by
  simp only [cross5, mem_insert, mem_singleton, Prod.mk.injEq]

/-- The cells of a chain of `n` crosses whose first tip is the origin. -/
def runZone (n : ℕ) : Set (ℤ × ℤ) :=
  {c | 1 ≤ c.1 ∧ c.1 ≤ 2 * n ∧ -1 ≤ c.2 ∧ c.2 ≤ 1 ∧ (c.2 = 0 ∨ c.1 % 2 = 1)}

theorem mem_runZone {n : ℕ} {a b : ℤ} :
    (a, b) ∈ runZone n ↔ 1 ≤ a ∧ a ≤ 2 * n ∧ -1 ≤ b ∧ b ≤ 1 ∧ (b = 0 ∨ a % 2 = 1) := Iff.rfl

/-- A straight chain in the standard frame. -/
theorem run_std (lo : ℕ) (P : Finset (ℤ × ℤ)) (h0 : (0, 0) ∉ P) : ∀ n : ℕ,
    (∀ a b : ℤ, 0 ≤ a → a ≤ 2 * n + 1 → -2 ≤ b → b ≤ 2 → (a, b) ≠ (0, 0) → (a, b) ∈ P) →
    ∃ P', Cut lo P P' (runZone n) 0 (8 * n) ∧ (2 * (n : ℤ), 0) ∉ P' ∧
      ∀ k : ℤ, 0 ≤ k → k < n → ∀ c ∈ cross5 (2 * k + 1) 0, c ∉ P' := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨P, Cut.refl _ _ _, by simpa using h0, fun k h1 h2 => absurd h2 (by push_cast; omega)⟩
  | succ n ih =>
    intro hP
    push_cast at hP
    obtain ⟨P', h1, h2, h3⟩ := ih fun a b ha hb hc hd => hP a b ha (by omega) hc hd
    have hc := cut_cross4 lo (P := P') (x := 2 * n + 1) (y := 0)
      (by rwa [show (2 * (n : ℤ) + 1 - 1) = 2 * n by ring]) (by
        intro a b ha hb hc hd hne
        rw [Ne, Prod.mk.injEq] at hne
        refine h1.mem (hP a b (by omega) (by omega) (by omega) (by omega) ?_) ?_
        · rw [Ne, Prod.mk.injEq]
          omega
        · rw [mem_runZone]
          omega)
    refine ⟨_, (h1.trans hc (W := runZone (n + 1)) ?_ ?_).mono subset_rfl (by omega) (by omega), ?_, ?_⟩
    · rintro ⟨a, b⟩ hq
      rw [mem_runZone] at hq ⊢
      push_cast
      omega
    · rintro ⟨a, b⟩ hq
      rw [mem_coe, mk_mem_cross4] at hq
      rw [mem_runZone]
      push_cast
      omega
    · intro h
      refine (mem_sdiff.1 h).2 ?_
      rw [mk_mem_cross4]
      omega
    · intro k hk hk' c hcc hcP
      push_cast at hk'
      by_cases hkn : k < n
      · exact h3 k hk hkn c hcc (hc.sub hcP)
      · obtain rfl : k = n := by omega
        obtain ⟨a, b⟩ := c
        rw [mk_mem_cross5] at hcc
        by_cases hq : (a, b) ∈ cross4 (2 * n + 1) 0
        · exact (mem_sdiff.1 hcP).2 hq
        · rw [mk_mem_cross4] at hq
          have h5 : (a, b) = (2 * (n : ℤ), 0) := Prod.ext (by simp only; omega) (by simp only; omega)
          rw [h5] at hcP
          exact h2 (hc.sub hcP)

theorem frame_symm_mem {o d e : ℤ × ℤ} (hf : Orth d e) (P' : Finset (ℤ × ℤ)) (c : ℤ × ℤ) :
    fr o d e c ∈ pull (frame o d e hf).symm P' ↔ c ∈ P' := by
  rw [mem_pull]
  exact iff_of_eq (congrArg (· ∈ P') (frInv_fr hf o c))

theorem fr_zero (o d e : ℤ × ℤ) : fr o d e (0, 0) = o := by simp [fr]

/-- A straight chain from an outside cell `o` in direction `d`. -/
theorem run_fr (lo : ℕ) (P : Finset (ℤ × ℤ)) {o d e : ℤ × ℤ} (hf : Orth d e) (h0 : o ∉ P) (n : ℕ)
    (hP : ∀ a b : ℤ, 0 ≤ a → a ≤ 2 * n + 1 → -2 ≤ b → b ≤ 2 → (a, b) ≠ (0, 0) →
      fr o d e (a, b) ∈ P) :
    ∃ P', Cut lo P P' {c | frInv o d e c ∈ runZone n} 0 (8 * n) ∧ fr o d e (2 * (n : ℤ), 0) ∉ P' ∧
      ∀ k : ℤ, 0 ≤ k → k < n → ∀ c ∈ cross5 (2 * k + 1) 0, fr o d e c ∉ P' := by
  have hs := isSym_frame hf o
  obtain ⟨P', h1, h2, h3⟩ := run_std lo (pull (frame o d e hf) P)
    (by rw [mem_pull, show frame o d e hf (0, 0) = o from fr_zero o d e]; exact h0) n
    (fun a b q1 q2 q3 q4 q5 => mem_pull.2 (hP a b q1 q2 q3 q4 q5))
  exact ⟨_, h1.push hs, (frame_symm_mem hf _ _).not.2 h2, fun k q1 q2 c hc =>
    (frame_symm_mem hf _ _).not.2 (h3 k q1 q2 c hc)⟩

/-- The cells of a chain that starts with a whole cross facing the origin. -/
def jrunZone (n : ℕ) : Set (ℤ × ℤ) :=
  {c | 1 ≤ c.1 ∧ c.1 ≤ 2 * n + 3 ∧ -1 ≤ c.2 ∧ c.2 ≤ 1 ∧ (c.2 = 0 ∨ c.1 % 2 = 0)}

theorem mem_jrunZone {n : ℕ} {a b : ℤ} :
    (a, b) ∈ jrunZone n ↔ 1 ≤ a ∧ a ≤ 2 * n + 3 ∧ -1 ≤ b ∧ b ≤ 1 ∧ (b = 0 ∨ a % 2 = 0) := Iff.rfl

theorem fr_std (x y a b : ℤ) : fr (x, y) (1, 0) (0, 1) (a, b) = (x + a, y + b) := by
  simp only [fr, Prod.mk.injEq]; constructor <;> ring

theorem frInv_std (x y a b : ℤ) : frInv (x, y) (1, 0) (0, 1) (a, b) = (a - x, b - y) := by
  simp only [frInv, Prod.mk.injEq]; constructor <;> ring

theorem orth_std : Orth (1, 0) (0, 1) := Or.inl ⟨Or.inl rfl, Or.inl rfl⟩

theorem jrun_std (lo : ℕ) (P : Finset (ℤ × ℤ)) (h0 : (0, 0) ∉ P) (n : ℕ)
    (hP : ∀ a b : ℤ, 1 ≤ a → a ≤ 2 * n + 4 → -2 ≤ b → b ≤ 2 → (a, b) ∈ P) :
    ∃ P', Cut lo P P' (jrunZone n) 2 (8 * n + 10) ∧
      ∀ k : ℤ, 0 ≤ k → k ≤ n → ∀ c ∈ cross5 (2 * k + 2) 0, c ∉ P' := by
  have hc := cut_cross5 lo (P := P) (x := 2) (y := 0) (by simpa using h0)
    (fun a b h1 h2 h3 h4 => hP a b (by omega) (by omega) (by omega) (by omega))
  obtain ⟨P', h1, h2, h3⟩ := run_fr lo (P \ cross5 2 0) (o := (3, 0)) orth_std
    (by rw [mem_sdiff, mk_mem_cross5]; omega) n (by
    intro a b q1 q2 q3 q4 q5
    rw [fr_std]
    rw [Ne, Prod.mk.injEq] at q5
    refine mem_sdiff.2 ⟨hP _ _ (by omega) (by omega) (by omega) (by omega), ?_⟩
    rw [mk_mem_cross5]
    omega)
  refine ⟨P', (hc.trans h1 (W := jrunZone n) ?_ ?_).mono subset_rfl (by omega) (by omega), ?_⟩
  · rintro ⟨a, b⟩ hq
    rw [mem_coe, mk_mem_cross5] at hq
    rw [mem_jrunZone]
    omega
  · rintro ⟨a, b⟩ hq
    have hq : frInv (3, 0) (1, 0) (0, 1) (a, b) ∈ runZone n := hq
    rw [frInv_std, mem_runZone] at hq
    rw [mem_jrunZone]
    omega
  · intro k q1 q2 c hc'
    rcases eq_or_lt_of_le q1 with rfl | hk
    · exact h1.notMem fun h => (mem_sdiff.1 h).2 hc'
    · obtain ⟨a, b⟩ := c
      have := h3 (k - 1) (by omega) (by omega) (a - 3, b) (by
        rw [mk_mem_cross5] at hc' ⊢
        omega)
      rwa [fr_std, show 3 + (a - 3) = a by ring, zero_add] at this

/-- A chain in direction `d` that starts with a whole cross facing the outside cell `o`. -/
theorem jrun_fr (lo : ℕ) (P : Finset (ℤ × ℤ)) {o d e : ℤ × ℤ} (hf : Orth d e) (h0 : o ∉ P) (n : ℕ)
    (hP : ∀ a b : ℤ, 1 ≤ a → a ≤ 2 * n + 4 → -2 ≤ b → b ≤ 2 → fr o d e (a, b) ∈ P) :
    ∃ P', Cut lo P P' {c | frInv o d e c ∈ jrunZone n} 2 (8 * n + 10) ∧
      ∀ k : ℤ, 0 ≤ k → k ≤ n → ∀ c ∈ cross5 (2 * k + 2) 0, fr o d e c ∉ P' := by
  have hs := isSym_frame hf o
  obtain ⟨P', h1, h3⟩ := jrun_std lo (pull (frame o d e hf) P)
    (by rw [mem_pull, show frame o d e hf (0, 0) = o from fr_zero o d e]; exact h0) n
    (fun a b q1 q2 q3 q4 => mem_pull.2 (hP a b q1 q2 q3 q4))
  exact ⟨_, h1.push hs, fun k q1 q2 c hc => (frame_symm_mem hf _ _).not.2 (h3 k q1 q2 c hc)⟩

/-- Many cuts that do not disturb each other. -/
theorem comb {ι : Type*} [DecidableEq ι] (lo : ℕ) (P₀ : Finset (ℤ × ℤ)) (Z N : ι → Set (ℤ × ℤ))
    (j : ι → ℤ) (g : ι → ℕ) (s : Finset ι)
    (hop : ∀ k ∈ s, ∀ P ⊆ P₀, (∀ c ∈ N k, c ∈ P₀ → c ∈ P) → ∃ P', Cut lo P P' (Z k) (j k) (g k))
    (hd : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → ∀ c ∈ N k, c ∉ Z l) :
    ∃ P', Cut lo P₀ P' {c | ∃ k ∈ s, c ∈ Z k} (∑ k ∈ s, j k) (∑ k ∈ s, g k) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨P₀, by simpa using Cut.refl lo P₀ _⟩
  | insert k s hk ih =>
    obtain ⟨P', h1⟩ := ih (fun l hl => hop l (mem_insert_of_mem hl))
      (fun l hl l' hl' => hd l (mem_insert_of_mem hl) l' (mem_insert_of_mem hl'))
    obtain ⟨P'', h2⟩ := hop k (mem_insert_self _ _) P' h1.sub (by
      intro c hc hc0
      refine h1.mem hc0 ?_
      rintro ⟨l, hl, hcl⟩
      exact hd k (mem_insert_self _ _) l (mem_insert_of_mem hl) (fun h => hk (h ▸ hl)) c hc hcl)
    refine ⟨P'', ?_⟩
    rw [sum_insert hk, sum_insert hk, add_comm (j k), add_comm (g k)]
    refine h1.trans h2 ?_ ?_
    · rintro c ⟨l, hl, hcl⟩
      exact ⟨l, mem_insert_of_mem hl, hcl⟩
    · intro c hc
      exact ⟨k, mem_insert_self _ _, hc⟩

/-- A corridor of length `2 n + 6` between two hubs, in the standard frame: the hub at the origin has the
tip `(1, 0)`, the new one is centred at `(2 n + 6, 0)`. -/
theorem link_std (lo : ℕ) (P : Finset (ℤ × ℤ)) (h0 : (1, 0) ∉ P) (n : ℕ)
    (hP : ∀ a b : ℤ, 2 ≤ a → a ≤ 2 * n + 8 → -2 ≤ b → b ≤ 2 → (a, b) ∈ P) :
    ∃ P', Cut lo P P' {c | 2 ≤ c.1 ∧ c.1 ≤ 2 * n + 7 ∧ -1 ≤ c.2 ∧ c.2 ≤ 1} 4 0 ∧
      ∀ c ∈ cross5 (2 * n + 6) 0, c ∉ P' := by
  obtain ⟨P', h1, h2⟩ := jrun_fr lo P (o := (1, 0)) orth_std h0 n (by
    intro a b q1 q2 q3 q4
    rw [fr_std]
    exact hP _ _ (by omega) (by omega) (by omega) (by omega))
  have h2' := h2 n (by omega) le_rfl (2 * n + 3, 0) (by rw [mk_mem_cross5]; omega)
  rw [fr_std] at h2'
  have hc := cut_cross5 lo (P := P') (x := 2 * n + 6) (y := 0)
    (by convert h2' using 2; ring_nf) (by
      intro a b q1 q2 q3 q4
      refine h1.mem (hP a b (by omega) (by omega) (by omega) (by omega)) fun hq => ?_
      have hq : frInv (1, 0) (1, 0) (0, 1) (a, b) ∈ jrunZone n := hq
      rw [frInv_std, mem_jrunZone] at hq
      omega)
  refine ⟨_, (h1.trans hc ?_ ?_).mono subset_rfl (by omega) (by omega), ?_⟩
  · rintro ⟨a, b⟩ hq
    have hq : frInv (1, 0) (1, 0) (0, 1) (a, b) ∈ jrunZone n := hq
    rw [frInv_std, mem_jrunZone] at hq
    change 2 ≤ a ∧ a ≤ 2 * n + 7 ∧ -1 ≤ b ∧ b ≤ 1
    omega
  · rintro ⟨a, b⟩ hq
    rw [mem_coe, mk_mem_cross5] at hq
    change 2 ≤ a ∧ a ≤ 2 * n + 7 ∧ -1 ≤ b ∧ b ≤ 1
    omega
  · exact fun c h h' => (mem_sdiff.1 h').2 h

/-- Removing one cell that has an outside cell to the west and three cells of the set to the east. -/
theorem erase_std {lo : ℕ} {B : ℤ} {P : Finset (ℤ × ℤ)} (h : Cov lo B P) {x y : ℤ}
    (hv : (x - 1, y) ∉ P) (hq : (x, y) ∈ P) (h1 : (x + 1, y) ∈ P) (h2 : (x + 1, y + 1) ∈ P)
    (h3 : (x + 1, y - 1) ∈ P) : Cov lo (B + 14) (P.erase (x, y)) := by
  have hp := edgePerim_erase hq
  rw [card_filter_nbrs, ite_eq_left h1, ite_eq_right hv] at hp
  have hs := sitePerim_sdiff_le (P := P) (S := {(x, y)}) (A := {(x, y)}) fun s hs _ _ _ => hs
  rw [card_singleton] at hs
  rw [← sdiff_singleton_eq_erase] at hp ⊢
  have m1 : (x + 1, y) ∈ P \ {(x, y)} := by simp [h1]
  have m2 : (x + 1, y + 1) ∈ P \ {(x, y)} := by simp [h2]
  have m3 : (x + 1, y - 1) ∈ P \ {(x, y)} := by simp [h3]
  have hadm : AdmissibleHoleFree (P \ {(x, y)}) := by
    refine admissible_sdiff h.adm (x + 1, y) (x - 1, y) m1 hv ?_ ?_
    · intro s hs c hcs hc
      rw [mem_singleton] at hs
      subst hs
      have hcP := (mem_sdiff.1 hc).1
      simp only [nbrs, mem_insert, mem_singleton] at hcs
      rcases hcs with rfl | rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact absurd hcP hv
      · exact (reach_adj (s := ((P \ {(x, y)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) hc m2
          (by simp [nbrs])).trans (reach_adj _ m1 (by simp [nbrs]))
      · exact (reach_adj (s := ((P \ {(x, y)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) hc m3
          (by simp [nbrs])).trans (reach_adj _ m1 (by simp [nbrs]))
    · intro s hs hsS
      rw [mem_singleton] at hsS
      subst hsS
      exact reach_adj _ _ (by simp [nbrs])
  have he := h.exc_le
  refine h.step hadm ?_ (by omega) ?_
  · split_ifs at hp <;> omega
  · unfold exc at he ⊢
    split_ifs at hp <;> omega

/-- A corridor that starts at an outside corner, in the standard frame: the corner is the origin and the hub
is centred at `(2 n + 4, 0)`. Only the cells in the quadrant between the diagonals are known to belong
to the set near the corner. -/
theorem start_std (lo : ℕ) (P : Finset (ℤ × ℤ)) (h0 : (0, 0) ∉ P) (n : ℕ)
    (hP : ∀ a b : ℤ, 1 ≤ a → a ≤ 2 * n + 6 → -2 ≤ b → b ≤ 2 → b < a → -a < b → (a, b) ∈ P) :
    ∃ P', Cut lo P P' {c | 1 ≤ c.1 ∧ c.1 ≤ 2 * n + 5 ∧ -1 ≤ c.2 ∧ c.2 ≤ 1} 42 0 ∧
      ∀ c ∈ cross5 (2 * n + 4) 0, c ∉ P' := by
  have t10 : (1, 0) ∈ P := hP _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t20 : (2, 0) ∈ P := hP _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t21 : (2, 1) ∈ P := hP _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t22 : (2, -1) ∈ P := hP _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t30 : (3, 0) ∈ P := hP _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t31 : (3, 1) ∈ P := hP _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t32 : (3, -1) ∈ P := hP _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t40 : (4, 0) ∈ P := hP _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t41 : (4, 1) ∈ P := hP _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have t42 : (4, -1) ∈ P := hP _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have m2 : (2, 0) ∈ P.erase (1, 0) := by simp [t20]
  have m3 : (3, 0) ∈ (P.erase (1, 0)).erase (2, 0) := by simp [t30]
  have p1 := edgePerim_erase t10
  have p2 := edgePerim_erase m2
  have p3 := edgePerim_erase m3
  rw [card_filter_nbrs] at p1 p2 p3
  simp [t20, t21, t22, t30, t31, t32, t40, h0] at p1 p2 p3
  have hc : Cut lo P (((P.erase (1, 0)).erase (2, 0)).erase (3, 0))
      {c | 1 ≤ c.1 ∧ c.1 ≤ 3 ∧ c.2 = 0} 42 0 := by
    refine ⟨fun c hc => mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hc)), ?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ h1 h2
      change 1 ≤ a ∧ a ≤ 3 ∧ b = 0
      by_contra hq
      refine h2 (mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, mem_erase.2 ⟨?_, h1⟩⟩⟩) <;>
      · rw [Ne, Prod.mk.injEq]
        omega
    · intro B hB
      have b1 := erase_std (x := 1) (y := 0) hB (by simpa using h0) t10 (by simpa using t20)
        (by simpa using t21) (by simpa using t22)
      have b2 := erase_std (x := 2) (y := 0) b1 (by simp) m2 (by simpa using t30)
        (by simpa using t31) (by simpa using t32)
      have b3 := erase_std (x := 3) (y := 0) b2 (by simp) m3 (by simpa using t40)
        (by simpa using t41) (by simpa using t42)
      rwa [show B + 42 = B + 14 + 14 + 14 by ring]
    · split_ifs at p1 <;> omega
  obtain ⟨P', h1, h2, h3⟩ := run_fr lo _ (o := (3, 0)) orth_std
    (show (3, 0) ∉ ((P.erase (1, 0)).erase (2, 0)).erase (3, 0) by simp) (n + 1) (by
      intro a b q1 q2 q3 q4 q5
      push_cast at q2
      rw [fr_std]
      rw [Ne, Prod.mk.injEq] at q5
      refine hc.mem (hP _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
      change ¬ (1 ≤ 3 + a ∧ 3 + a ≤ 3 ∧ 0 + b = 0)
      omega)
  refine ⟨P', (hc.trans h1 ?_ ?_).mono subset_rfl (by omega) (by omega), ?_⟩
  · rintro ⟨a, b⟩ hq
    have hq : 1 ≤ a ∧ a ≤ 3 ∧ b = 0 := hq
    change 1 ≤ a ∧ a ≤ 2 * n + 5 ∧ -1 ≤ b ∧ b ≤ 1
    omega
  · rintro ⟨a, b⟩ hq
    have hq : frInv (3, 0) (1, 0) (0, 1) (a, b) ∈ runZone (n + 1) := hq
    rw [frInv_std, mem_runZone] at hq
    push_cast at hq
    change 1 ≤ a ∧ a ≤ 2 * n + 5 ∧ -1 ≤ b ∧ b ≤ 1
    omega
  · rintro ⟨a, b⟩ hc'
    have := h3 n (by omega) (by push_cast; omega) (a - 3, b) (by
      rw [mk_mem_cross5] at hc' ⊢
      omega)
    rwa [fr_std, show 3 + (a - 3) = a by ring, zero_add] at this

/-- The comb of a rectangle with its end on the boundary, in the standard frame: teeth grow in direction
`(1, 0)` from the notches `(0, 4 k)`, `2 ≤ k < m + 2`. -/
theorem free_std (lo : ℕ) (P : Finset (ℤ × ℤ)) (n m : ℕ)
    (h0 : ∀ k : ℕ, 2 ≤ k → k < m + 2 → (0, 4 * (k : ℤ)) ∉ P)
    (hP : ∀ a b : ℤ, 0 ≤ a → a ≤ 2 * n + 1 → 6 ≤ b → b ≤ 4 * m + 6 → (a = 0 → b % 4 ≠ 0) →
      (a, b) ∈ P) :
    ∃ P', Cut lo P P' {c | 1 ≤ c.1 ∧ c.1 ≤ 2 * n ∧ 7 ≤ c.2 ∧ c.2 ≤ 4 * m + 5} 0 (8 * n * m) := by
  obtain ⟨P', h⟩ := comb lo P (fun k : ℕ => {c | 1 ≤ c.1 ∧ c.1 ≤ 2 * n ∧ 4 * (k : ℤ) + 7 ≤ c.2 ∧
      c.2 ≤ 4 * k + 9}) (fun k : ℕ => {c | 4 * (k : ℤ) + 6 ≤ c.2 ∧ c.2 ≤ 4 * k + 10})
    (fun _ => 0) (fun _ => 8 * n) (range m) (by
      intro k hk Q hQ hN
      rw [mem_range] at hk
      have hn := h0 (k + 2) (by omega) (by omega)
      push_cast at hn
      obtain ⟨P', h1, -⟩ := run_fr lo Q (o := (0, 4 * (k : ℤ) + 8)) orth_std
        (fun h => hn (by convert hQ h using 2; ring)) n (by
          intro a b q1 q2 q3 q4 q5
          rw [fr_std]
          rw [Ne, Prod.mk.injEq] at q5
          exact hN _ (show 4 * (k : ℤ) + 6 ≤ 4 * k + 8 + b ∧ 4 * k + 8 + b ≤ 4 * k + 10 by omega)
            (hP _ _ (by omega) (by omega) (by omega) (by omega) (by omega)))
      refine ⟨P', h1.mono ?_ le_rfl le_rfl⟩
      rintro ⟨a, b⟩ hq
      have hq : frInv (0, 4 * (k : ℤ) + 8) (1, 0) (0, 1) (a, b) ∈ runZone n := hq
      rw [frInv_std, mem_runZone] at hq
      change 1 ≤ a ∧ a ≤ 2 * n ∧ 4 * (k : ℤ) + 7 ≤ b ∧ b ≤ 4 * k + 9
      omega) (by
      rintro k hk l hl hkl ⟨a, b⟩ hq hq'
      have hq : 4 * (k : ℤ) + 6 ≤ b ∧ b ≤ 4 * k + 10 := hq
      have hq' : 1 ≤ a ∧ a ≤ 2 * n ∧ 4 * (l : ℤ) + 7 ≤ b ∧ b ≤ 4 * l + 9 := hq'
      omega)
  refine ⟨P', h.mono ?_ (by simp) (by simp [mul_comm])⟩
  rintro ⟨a, b⟩ ⟨k, hk, hq⟩
  have hq : 1 ≤ a ∧ a ≤ 2 * n ∧ 4 * (k : ℤ) + 7 ≤ b ∧ b ≤ 4 * k + 9 := hq
  rw [mem_range] at hk
  change 1 ≤ a ∧ a ≤ 2 * n ∧ 7 ≤ b ∧ b ≤ 4 * m + 5
  omega

/-- Half of the comb of an entered rectangle, in the standard frame: a transverse row grows in direction
`(1, 0)` from the outside cell at the origin and `m` teeth grow from it in direction `(0, 1)`. -/
theorem half_std (lo : ℕ) (P : Finset (ℤ × ℤ)) (h0 : (0, 0) ∉ P) (n m : ℕ)
    (hP : ∀ a b : ℤ, 0 ≤ a → a ≤ 4 * m + 4 → -2 ≤ b → b ≤ 2 * n + 5 → (a = 0 → 2 ≤ b) →
      (a, b) ∈ P) :
    ∃ P', Cut lo P P' {c | 1 ≤ c.1 ∧ c.1 ≤ 4 * m + 3 ∧ -1 ≤ c.2 ∧ c.2 ≤ 2 * n + 4} (2 + 2 * m)
      (8 * n * m) := by
  obtain ⟨P₁, h1, h2⟩ := jrun_std lo P h0 (2 * m) (by
    intro a b q1 q2 q3 q4
    push_cast at q2
    exact hP a b (by omega) (by omega) q3 (by omega) (by omega))
  have hf : Orth (0, 1) (1, 0) := Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
  have hfr : ∀ x y a b : ℤ, fr (x, y) (0, 1) (1, 0) (a, b) = (x + b, y + a) := fun x y a b => by
    simp only [fr, Prod.mk.injEq]; constructor <;> ring
  have hfi : ∀ x y a b : ℤ, frInv (x, y) (0, 1) (1, 0) (a, b) = (b - y, a - x) := fun x y a b => by
    simp only [frInv, Prod.mk.injEq]; constructor <;> ring
  obtain ⟨P', h⟩ := comb lo P₁ (fun k : ℕ => {c | 2 ≤ c.2 ∧ c.2 ≤ 2 * n + 4 ∧ 4 * (k : ℤ) + 1 ≤ c.1 ∧
      c.1 ≤ 4 * k + 3}) (fun k : ℕ => {c | 4 * (k : ℤ) ≤ c.1 ∧ c.1 ≤ 4 * k + 4 ∧ 2 ≤ c.2})
    (fun _ => 2) (fun _ => 8 * n + 10) (range m) (by
      intro k hk Q hQ hN
      rw [mem_range] at hk
      have hn := h2 (2 * k) (by omega) (by push_cast; omega) (4 * k + 2, 1)
        (by rw [mk_mem_cross5]; omega)
      obtain ⟨P', h1', -⟩ := jrun_fr lo Q (o := (4 * (k : ℤ) + 2, 1)) hf (fun h => hn (hQ h)) n (by
          intro a b q1 q2 q3 q4
          rw [hfr]
          refine hN _ (show 4 * (k : ℤ) ≤ 4 * k + 2 + b ∧ 4 * k + 2 + b ≤ 4 * k + 4 ∧ 2 ≤ 1 + a by omega)
            ?_
          refine h1.mem (hP _ _ (by omega) (by omega) (by omega) (by omega) (by omega)) ?_
          rw [mem_jrunZone]
          omega)
      refine ⟨P', h1'.mono ?_ le_rfl le_rfl⟩
      rintro ⟨a, b⟩ hq
      have hq : frInv (4 * (k : ℤ) + 2, 1) (0, 1) (1, 0) (a, b) ∈ jrunZone n := hq
      rw [hfi, mem_jrunZone] at hq
      change 2 ≤ b ∧ b ≤ 2 * n + 4 ∧ 4 * (k : ℤ) + 1 ≤ a ∧ a ≤ 4 * k + 3
      omega) (by
      rintro k hk l hl hkl ⟨a, b⟩ hq hq'
      have hq : 4 * (k : ℤ) ≤ a ∧ a ≤ 4 * k + 4 ∧ 2 ≤ b := hq
      have hq' : 2 ≤ b ∧ b ≤ 2 * n + 4 ∧ 4 * (l : ℤ) + 1 ≤ a ∧ a ≤ 4 * l + 3 := hq'
      omega)
  refine ⟨P', (h1.trans h ?_ ?_).mono subset_rfl (by simp; omega) ?_⟩
  · rintro ⟨a, b⟩ hq
    rw [mem_jrunZone] at hq
    push_cast at hq
    change 1 ≤ a ∧ a ≤ 4 * m + 3 ∧ -1 ≤ b ∧ b ≤ 2 * n + 4
    omega
  · rintro ⟨a, b⟩ ⟨k, hk, hq⟩
    have hq : 2 ≤ b ∧ b ≤ 2 * n + 4 ∧ 4 * (k : ℤ) + 1 ≤ a ∧ a ≤ 4 * k + 3 := hq
    rw [mem_range] at hk
    change 1 ≤ a ∧ a ≤ 4 * m + 3 ∧ -1 ≤ b ∧ b ≤ 2 * n + 4
    omega
  · rw [sum_const, card_range, smul_eq_mul]
    nlinarith

/-- The comb of an entered rectangle, in the standard frame. Depth is the first coordinate. The entry is
either a notch at the origin or a hub whose tip is `(1, 0)`. The row lies at depth `5`, with `m` teeth on
one side of the entry and `m'` on the other. -/
theorem paid_std (lo : ℕ) (P : Finset (ℤ × ℤ)) (n m m' : ℕ)
    (h0 : ((0, 0) ∉ P ∧ ∀ a b : ℤ, 0 ≤ a → a ≤ 1 → -2 ≤ b → b ≤ 2 → (a, b) ≠ (0, 0) → (a, b) ∈ P) ∨
      (1, 0) ∉ P)
    (hP : ∀ a b : ℤ, 2 ≤ a → a ≤ 2 * n + 10 → -(4 * m' + 5) ≤ b → b ≤ 4 * m + 5 → (a, b) ∈ P) :
    ∃ P', Cut lo P P' {c | 1 ≤ c.1 ∧ c.1 ≤ 2 * n + 9 ∧ -(4 * m' + 4) ≤ c.2 ∧ c.2 ≤ 4 * m + 4 ∧
        (c.1 = 1 → -1 ≤ c.2 ∧ c.2 ≤ 1)}
      (2 * (m + m') + 6) (8 * n * (m + m')) := by
  -- the entry column
  obtain ⟨P₁, h1, h2, h3⟩ : ∃ P₁, Cut lo P P₁ {c | 1 ≤ c.1 ∧ c.1 ≤ 6 ∧ -1 ≤ c.2 ∧ c.2 ≤ 1} 2 0 ∧
      (5, 1) ∉ P₁ ∧ (5, -1) ∉ P₁ := by
    rcases h0 with ⟨h0, h0'⟩ | h0
    · obtain ⟨P₁, h1, -, h2⟩ := run_fr lo P (o := (0, 0)) orth_std h0 3 (by
        intro a b q1 q2 q3 q4 q5
        rw [fr_std, zero_add, zero_add]
        by_cases ha : a ≤ 1
        · exact h0' a b q1 ha q3 q4 q5
        · exact hP a b (by omega) (by push_cast at q2; omega) (by omega) (by omega))
      have e1 := h2 2 (by omega) (by omega) (5, 1) (by rw [mk_mem_cross5]; omega)
      have e2 := h2 2 (by omega) (by omega) (5, -1) (by rw [mk_mem_cross5]; omega)
      rw [fr_std, zero_add, zero_add] at e1 e2
      refine ⟨P₁, h1.mono ?_ (by omega) (by omega), e1, e2⟩
      rintro ⟨a, b⟩ hq
      have hq : frInv (0, 0) (1, 0) (0, 1) (a, b) ∈ runZone 3 := hq
      rw [frInv_std, mem_runZone] at hq
      change 1 ≤ a ∧ a ≤ 6 ∧ -1 ≤ b ∧ b ≤ 1
      omega
    · obtain ⟨P₁, h1, h2⟩ := jrun_fr lo P (o := (1, 0)) orth_std h0 1 (by
        intro a b q1 q2 q3 q4
        rw [fr_std]
        exact hP _ _ (by omega) (by push_cast at q2; omega) (by omega) (by omega))
      have e1 := h2 1 (by omega) (by omega) (4, 1) (by rw [mk_mem_cross5]; omega)
      have e2 := h2 1 (by omega) (by omega) (4, -1) (by rw [mk_mem_cross5]; omega)
      rw [fr_std, zero_add] at e1 e2
      refine ⟨P₁, h1.mono ?_ (by omega) (by omega), e1, e2⟩
      rintro ⟨a, b⟩ hq
      have hq : frInv (1, 0) (1, 0) (0, 1) (a, b) ∈ jrunZone 1 := hq
      rw [frInv_std, mem_jrunZone] at hq
      change 1 ≤ a ∧ a ≤ 6 ∧ -1 ≤ b ∧ b ≤ 1
      omega
  -- a half, on either side
  have hhalf : ∀ (s : ℤ) (_ : s = 1 ∨ s = -1) (m : ℕ) (Q : Finset (ℤ × ℤ)), (5, s) ∉ Q →
      (∀ a b : ℤ, 3 ≤ a → a ≤ 2 * n + 10 → 1 ≤ s * b → s * b ≤ 4 * m + 5 → (s * b = 1 → 7 ≤ a) →
        (a, b) ∈ Q) →
      ∃ P', Cut lo Q P' {c | 4 ≤ c.1 ∧ c.1 ≤ 2 * n + 9 ∧ 2 ≤ s * c.2 ∧ s * c.2 ≤ 4 * m + 4}
        (2 + 2 * m) (8 * n * m) := by
    intro s hs m Q hQ hQ'
    have hf : Orth (0, s) (1, 0) := by
      rcases hs with rfl | rfl
      · exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
      · exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    obtain ⟨P', h⟩ := half_std lo (pull (frame (5, s) (0, s) (1, 0) hf) Q)
      (by rw [mem_pull, show frame (5, s) (0, s) (1, 0) hf (0, 0) = (5, s) from fr_zero _ _ _]
          exact hQ) n m (by
        intro a b q1 q2 q3 q4 q5
        rw [mem_pull]
        have : frame (5, s) (0, s) (1, 0) hf (a, b) = (5 + b, s * (1 + a)) := by
          change fr (5, s) (0, s) (1, 0) (a, b) = _
          simp only [fr, Prod.mk.injEq]; constructor <;> ring
        rw [this]
        have e : s * (s * (1 + a)) = 1 + a := by rw [← mul_assoc, hss, one_mul]
        refine hQ' _ _ (by omega) (by omega) ?_ ?_ ?_ <;> rw [e] <;> omega)
    refine ⟨_, (h.push (isSym_frame hf _)).mono ?_ le_rfl le_rfl⟩
    rintro ⟨a, b⟩ hq
    have hq : frInv (5, s) (0, s) (1, 0) (a, b) ∈ {c : ℤ × ℤ | 1 ≤ c.1 ∧ c.1 ≤ 4 * m + 3 ∧ -1 ≤ c.2 ∧
      c.2 ≤ 2 * n + 4} := hq
    have : frInv (5, s) (0, s) (1, 0) (a, b) = (s * b - 1, a - 5) := by
      simp only [frInv, Prod.mk.injEq]
      exact ⟨by linear_combination -hss, by ring⟩
    rw [this] at hq
    have hq : 1 ≤ s * b - 1 ∧ s * b - 1 ≤ 4 * m + 3 ∧ -1 ≤ a - 5 ∧ a - 5 ≤ 2 * n + 4 := hq
    change 4 ≤ a ∧ a ≤ 2 * n + 9 ∧ 2 ≤ s * b ∧ s * b ≤ 4 * m + 4
    omega
  obtain ⟨P₂, h4⟩ := hhalf 1 (Or.inl rfl) m P₁ h2 (by
    intro a b q1 q2 q3 q4 q5
    refine h1.mem (hP _ _ (by omega) (by omega) (by omega) (by omega)) ?_
    change ¬ (1 ≤ a ∧ a ≤ 6 ∧ -1 ≤ b ∧ b ≤ 1)
    omega)
  obtain ⟨P₃, h5⟩ := hhalf (-1) (Or.inr rfl) m' P₂ (h4.notMem h3) (by
    intro a b q1 q2 q3 q4 q5
    refine h4.mem (h1.mem (hP _ _ (by omega) (by omega) (by omega) (by omega)) ?_) ?_
    · change ¬ (1 ≤ a ∧ a ≤ 6 ∧ -1 ≤ b ∧ b ≤ 1)
      omega
    · change ¬ (4 ≤ a ∧ a ≤ 2 * n + 9 ∧ 2 ≤ 1 * b ∧ 1 * b ≤ 4 * m + 4)
      omega)
  set W : Set (ℤ × ℤ) := {c | 1 ≤ c.1 ∧ c.1 ≤ 2 * n + 9 ∧ -(4 * m' + 4) ≤ c.2 ∧ c.2 ≤ 4 * m + 4 ∧
        (c.1 = 1 → -1 ≤ c.2 ∧ c.2 ≤ 1)} with hW
  refine ⟨P₃, ((h1.trans h4 (W := W) ?_ ?_).trans h5 subset_rfl ?_).mono subset_rfl ?_ ?_⟩
  · rintro ⟨a, b⟩ hq
    have hq : 1 ≤ a ∧ a ≤ 6 ∧ -1 ≤ b ∧ b ≤ 1 := hq
    change 1 ≤ a ∧ a ≤ 2 * n + 9 ∧ -(4 * m' + 4) ≤ b ∧ b ≤ 4 * m + 4 ∧ (a = 1 → -1 ≤ b ∧ b ≤ 1)
    omega
  · rintro ⟨a, b⟩ hq
    have hq : 4 ≤ a ∧ a ≤ 2 * n + 9 ∧ 2 ≤ 1 * b ∧ 1 * b ≤ 4 * m + 4 := hq
    change 1 ≤ a ∧ a ≤ 2 * n + 9 ∧ -(4 * m' + 4) ≤ b ∧ b ≤ 4 * m + 4 ∧ (a = 1 → -1 ≤ b ∧ b ≤ 1)
    omega
  · rintro ⟨a, b⟩ hq
    have hq : 4 ≤ a ∧ a ≤ 2 * n + 9 ∧ 2 ≤ -1 * b ∧ -1 * b ≤ 4 * m' + 4 := hq
    change 1 ≤ a ∧ a ≤ 2 * n + 9 ∧ -(4 * m' + 4) ≤ b ∧ b ≤ 4 * m + 4 ∧ (a = 1 → -1 ≤ b ∧ b ≤ 1)
    omega
  · omega
  · rw [mul_add]; omega

end Real

end SquareRootLimitPolyominoSitePerimeter
