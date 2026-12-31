/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ChargeClash
public import SquareRootLimitPolyominoSitePerimeter.ChargeFill
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The charging inequality

The demands of all rules together are at most the number of live frames and straight vertices, that is
`8 b - 3 p - 4` in the units of the outline identity. The sums run over all frames and are taken in the
extended nonnegative reals, so that a rule can be moved to the frame it demands without any condition.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Charge

open Finset ENNReal

variable {P : Finset (ℤ × ℤ)} {R : Finset Tri}

/-- The indicator with values in the extended nonnegative reals. -/
noncomputable def ind (p : Prop) : ℝ≥0∞ := by classical exact if p then 1 else 0

theorem ind_pos {p : Prop} (h : p) : ind p = 1 := by simp [ind, h]
theorem ind_neg {p : Prop} (h : ¬p) : ind p = 0 := by simp [ind, h]

theorem ind_mono {p q : Prop} (h : p → q) : ind p ≤ ind q := by
  by_cases hp : p
  · rw [ind_pos hp, ind_pos (h hp)]
  · rw [ind_neg hp]; exact zero_le

theorem ind_add {s : ℝ≥0∞} {p q : Prop} (h : s ≤ ind p) (hpq : p → q → False) :
    s + ind q ≤ ind (p ∨ q) := by
  by_cases hp : p
  · rw [ind_neg (hpq hp), add_zero, ind_pos (Or.inl hp)]
    rwa [ind_pos hp] at h
  · rw [ind_neg hp] at h
    rw [nonpos_iff_eq_zero.1 h, zero_add]
    exact ind_mono Or.inr

/-- The number of frames with the property `φ`. -/
noncomputable def tot (φ : Frame → Prop) : ℝ≥0∞ := ∑' g, ind (φ g)

theorem tot_comp (φ : Frame → Prop) (e : Equiv.Perm Frame) : tot φ = ∑' h, ind (φ (e h)) :=
  (e.tsum_eq fun g => ind (φ g)).symm

/-- For a property that forces the cell into the box, `tot` is the finite sum of the outline identity. -/
theorem tot_eq_fsum {n : ℤ} (φ : Frame → Prop) (h : ∀ g, φ g → (g.x, g.y) ∈ box n) :
    ∃ N : ℕ, (N : ℤ) = fsum n φ ∧ tot φ = N := by
  classical
  let e : (ℤ × ℤ) × (Bool × Bool × Bool) ≃ Frame :=
    ⟨fun q => ⟨q.1.1, q.1.2, q.2.1, q.2.2.1, q.2.2.2⟩, fun g => ((g.x, g.y), g.sw, g.rev, g.mir),
      fun _ => rfl, fun _ => rfl⟩
  let bit : Frame → ℕ := fun g => if φ g then 1 else 0
  have hbr : ∀ g, br (φ g) = (bit g : ℤ) := by
    intro g
    by_cases hg : φ g
    · simp [bit, hg]
    · simp [bit, hg]
  have hind : ∀ g, ind (φ g) = (bit g : ℝ≥0∞) := by
    intro g
    by_cases hg : φ g
    · simp [bit, ind, hg]
    · simp [bit, ind, hg]
  refine ⟨∑ q ∈ box n ×ˢ univ, bit (e q), ?_, ?_⟩
  · rw [sum_product, fsum]
    push_cast
    refine sum_congr rfl fun c _ => ?_
    simp only [fr8, hbr, Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk]
    ring
  · rw [tot, ← e.tsum_eq, tsum_eq_sum (s := box n ×ˢ univ)]
    · push_cast
      exact sum_congr rfl fun q _ => hind _
    · intro q hq
      refine ind_neg fun hφ => hq ?_
      exact mem_product.2 ⟨h _ hφ, mem_univ _⟩

theorem flags_le (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) (hR : ∀ t, Cov P t → t ∈ R)
    (δ : ℤ × ℤ → ℕ) (h : Frame) :
    ind (Exh R P (h.mv 0 1).turn.flip) +
    ind (Jag P (h.mv 0 1).turn.flip) +
    ind (Jag P (h.mv 0 1).rv) +
    ind (SglA P (h.mv 0 (-1)).turn) +
    ind (SglB P (h.mv 1 0).flip) +
    ind (SglB P (h.mv (-1) 0)) +
    ind (Opn P (h.mv 0 1).turn.flip) +
    ind (OpnL R P (h.mv 1 0).flip) +
    ind (OpnA R P (h.mv 1 1).turn.rv.flip) +
    ind (OpnB R P (h.mv (-1) 2).turn.flip) +
    ind (OpnT R P (h.mv 2 (-1)).flip) +
    ind (ExtA P δ (h.mv 0 1).rv) ≤
    ind (Live P h) := by
  have s0 := le_refl (ind (Exh R P (h.mv 0 1).turn.flip))
  have s1 := ind_add s0 (q := Jag P (h.mv 0 1).turn.flip) (by
    rintro a b
    exacts [cl_E_J1z hR a b])
  have s2 := ind_add s1 (q := Jag P (h.mv 0 1).rv) (by
    rintro (a | a) b
    exacts [cl_E_J1T hR a b,
      cl_J1z_J1T hP h3 a b])
  have s3 := ind_add s2 (q := SglA P (h.mv 0 (-1)).turn) (by
    rintro ((a | a) | a) b
    exacts [cl_E_S1 hP h3 hR a b,
      cl_J1z_S1 hP h3 a b,
      cl_J1T_S1 hP h3 a b])
  have s4 := ind_add s3 (q := SglB P (h.mv 1 0).flip) (by
    rintro (((a | a) | a) | a) b
    exacts [cl_E_S2a hR a b,
      cl_J1z_S2a a b,
      cl_J1T_S2a a b,
      cl_S1_S2a a b])
  have s5 := ind_add s4 (q := SglB P (h.mv (-1) 0)) (by
    rintro ((((a | a) | a) | a) | a) b
    exacts [cl_E_S2b hR a b,
      cl_J1z_S2b a b,
      cl_J1T_S2b a b,
      cl_S1_S2b a b,
      cl_S2a_S2b a b])
  have s6 := ind_add s5 (q := Opn P (h.mv 0 1).turn.flip) (by
    rintro (((((a | a) | a) | a) | a) | a) b
    exacts [cl_E_O1 hR a b,
      cl_J1z_O1 a b,
      cl_J1T_O1 a b,
      cl_S1_O1 a b,
      cl_S2a_O1 a b,
      cl_S2b_O1 a b])
  have s7 := ind_add s6 (q := OpnL R P (h.mv 1 0).flip) (by
    rintro ((((((a | a) | a) | a) | a) | a) | a) b
    exacts [cl_E_O2 hR a b,
      cl_J1z_O2 hR a b,
      cl_J1T_O2 hR a b,
      cl_S1_O2 hR a b,
      cl_S2a_O2 hR a b,
      cl_S2b_O2 hR a b,
      cl_O1_O2 hR a b])
  have s8 := ind_add s7 (q := OpnA R P (h.mv 1 1).turn.rv.flip) (by
    rintro (((((((a | a) | a) | a) | a) | a) | a) | a) b
    exacts [cl_E_O3K hR a b,
      cl_J1z_O3K hR a b,
      cl_J1T_O3K hR a b,
      cl_S1_O3K hR a b,
      cl_S2a_O3K hR a b,
      cl_S2b_O3K hR a b,
      cl_O1_O3K hR a b,
      cl_O2_O3K hR a b])
  have s9 := ind_add s8 (q := OpnB R P (h.mv (-1) 2).turn.flip) (by
    rintro ((((((((a | a) | a) | a) | a) | a) | a) | a) | a) b
    exacts [cl_E_O3 hR a b,
      cl_J1z_O3 hR a b,
      cl_J1T_O3 hR a b,
      cl_S1_O3 hP hR a b,
      cl_S2a_O3 hR a b,
      cl_S2b_O3 hR a b,
      cl_O1_O3 hR a b,
      cl_O2_O3 hR a b,
      cl_O3K_O3 hR a b])
  have s10 := ind_add s9 (q := OpnT R P (h.mv 2 (-1)).flip) (by
    rintro (((((((((a | a) | a) | a) | a) | a) | a) | a) | a) | a) b
    exacts [cl_E_O4 hR a b,
      cl_J1z_O4 hR a b,
      cl_J1T_O4 hR a b,
      cl_S1_O4 hR a b,
      cl_S2a_O4 hR a b,
      cl_S2b_O4 hR a b,
      cl_O1_O4 hR a b,
      cl_O2_O4 hR a b,
      cl_O3K_O4 hR a b,
      cl_O3_O4 hR a b])
  have s11 := ind_add s10 (q := ExtA P δ (h.mv 0 1).rv) (by
    rintro ((((((((((a | a) | a) | a) | a) | a) | a) | a) | a) | a) | a) b
    exacts [cl_E_Xh hR a b,
      cl_J1z_Xh a b,
      cl_J1T_Xh a b,
      cl_S1_Xh a b,
      cl_S2a_Xh a b,
      cl_S2b_Xh a b,
      cl_O1_Xh a b,
      cl_O2_Xh hR a b,
      cl_O3K_Xh hR a b,
      cl_O3_Xh hR a b,
      cl_O4_Xh hR a b])
  refine s11.trans (ind_mono ?_)
  rintro (((((((((((a | a) | a) | a) | a) | a) | a) | a) | a) | a) | a) | a)
  exacts [liveE hR a,
    liveJ1z a,
    liveJ1T a,
    liveS1 a,
    liveS2a a,
    liveS2b a,
    liveO1 a,
    liveO2 hR a,
    liveO3K hR a,
    liveO3 hR a,
    liveO4 hR a,
    liveXh a]

theorem strs_le (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) (δ : ℤ × ℤ → ℕ) (h : Frame) :
    ind (SglA P (h.mv 0 (-1)).turn.rv) +
    ind (SglA P (h.mv 0 2).turn.rv.flip) +
    ind (ExtB P δ h) +
    ind (ExtB P δ (h.mv 0 1).rv) ≤ ind (Str P h) := by
  have s0 := le_refl (ind (SglA P (h.mv 0 (-1)).turn.rv))
  have s1 := ind_add s0 (q := SglA P (h.mv 0 2).turn.rv.flip) (by
    rintro a b
    exacts [clv_S1v_S1vo hP h3 a b])
  have s2 := ind_add s1 (q := ExtB P δ h) (by
    rintro (a | a) b
    exacts [clv_S1v_Xv a b,
      clv_S1vo_Xv a b])
  have s3 := ind_add s2 (q := ExtB P δ (h.mv 0 1).rv) (by
    rintro ((a | a) | a) b
    exacts [clv_S1v_Xvo a b,
      clv_S1vo_Xvo a b,
      clv_Xv_Xvo a b])
  refine s3.trans (ind_mono ?_)
  rintro (((a | a) | a) | a)
  exacts [strS1v hP h3 a, strS1vo hP h3 a, strXv a, strXvo a]

/-- The demand of the rules at one frame, apart from the exposed half diagonals. -/
noncomputable def dem (R : Finset Tri) (P : Finset (ℤ × ℤ)) (δ : ℤ × ℤ → ℕ) (g : Frame) : ℝ≥0∞ :=
  2 * ind (Jag P g) + 2 * ind (SglA P g) + 2 * ind (SglB P g) + ind (Ext P δ g) + ind (Opn P g) +
    2 * ind (OpnL R P g) + ind (OpnT R P g)

theorem ind_split {p : Prop} (q : Prop) : ind p = ind (p ∧ q) + ind (p ∧ ¬q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [ind, hp, hq]

theorem flags_tot (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) (hR : ∀ t, Cov P t → t ∈ R)
    (δ : ℤ × ℤ → ℕ) :
    tot (Exh R P) + 2 * tot (Jag P) + tot (SglA P) + 2 * tot (SglB P) + tot (Opn P) +
      2 * tot (OpnL R P) + tot (OpnT R P) + tot (ExtA P δ) ≤ tot (Live P) := by
  have h0 := ENNReal.tsum_le_tsum (flags_le hP h3 hR δ)
  simp only [ENNReal.tsum_add] at h0
  have eE : ∑' h : Frame, ind (Exh R P (h.mv 0 1).turn.flip) = tot (Exh R P) :=
    Equiv.tsum_eq ((Frame.mvE 0 1).trans (Frame.turnE.trans Frame.flipE))
      fun g => ind (Exh R P g)
  have eJ1z : ∑' h : Frame, ind (Jag P (h.mv 0 1).turn.flip) = tot (Jag P) :=
    Equiv.tsum_eq ((Frame.mvE 0 1).trans (Frame.turnE.trans Frame.flipE))
      fun g => ind (Jag P g)
  have eJ1T : ∑' h : Frame, ind (Jag P (h.mv 0 1).rv) = tot (Jag P) :=
    Equiv.tsum_eq ((Frame.mvE 0 1).trans Frame.rvE)
      fun g => ind (Jag P g)
  have eS1 : ∑' h : Frame, ind (SglA P (h.mv 0 (-1)).turn) = tot (SglA P) :=
    Equiv.tsum_eq ((Frame.mvE 0 (-1)).trans Frame.turnE)
      fun g => ind (SglA P g)
  have eS2a : ∑' h : Frame, ind (SglB P (h.mv 1 0).flip) = tot (SglB P) :=
    Equiv.tsum_eq ((Frame.mvE 1 0).trans Frame.flipE)
      fun g => ind (SglB P g)
  have eS2b : ∑' h : Frame, ind (SglB P (h.mv (-1) 0)) = tot (SglB P) :=
    Equiv.tsum_eq (Frame.mvE (-1) 0)
      fun g => ind (SglB P g)
  have eO1 : ∑' h : Frame, ind (Opn P (h.mv 0 1).turn.flip) = tot (Opn P) :=
    Equiv.tsum_eq ((Frame.mvE 0 1).trans (Frame.turnE.trans Frame.flipE))
      fun g => ind (Opn P g)
  have eO2 : ∑' h : Frame, ind (OpnL R P (h.mv 1 0).flip) = tot (OpnL R P) :=
    Equiv.tsum_eq ((Frame.mvE 1 0).trans Frame.flipE)
      fun g => ind (OpnL R P g)
  have eO3K : ∑' h : Frame, ind (OpnA R P (h.mv 1 1).turn.rv.flip) = tot (OpnA R P) :=
    Equiv.tsum_eq ((Frame.mvE 1 1).trans (Frame.turnE.trans (Frame.rvE.trans Frame.flipE)))
      fun g => ind (OpnA R P g)
  have eO3 : ∑' h : Frame, ind (OpnB R P (h.mv (-1) 2).turn.flip) = tot (OpnB R P) :=
    Equiv.tsum_eq ((Frame.mvE (-1) 2).trans (Frame.turnE.trans Frame.flipE))
      fun g => ind (OpnB R P g)
  have eO4 : ∑' h : Frame, ind (OpnT R P (h.mv 2 (-1)).flip) = tot (OpnT R P) :=
    Equiv.tsum_eq ((Frame.mvE 2 (-1)).trans Frame.flipE)
      fun g => ind (OpnT R P g)
  have eXh : ∑' h : Frame, ind (ExtA P δ (h.mv 0 1).rv) = tot (ExtA P δ) :=
    Equiv.tsum_eq ((Frame.mvE 0 1).trans Frame.rvE)
      fun g => ind (ExtA P δ g)
  have e : tot (OpnL R P) = tot (OpnA R P) + tot (OpnB R P) := by
    unfold tot
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun g => ind_split (g.pt 2 1 ∈ P)
  rw [eE, eJ1z, eJ1T, eS1, eS2a, eS2b, eO1, eO2, eO3K, eO3, eO4, eXh] at h0
  rw [two_mul, two_mul, two_mul]
  nth_rewrite 2 [e]
  refine le_trans (le_of_eq ?_) h0
  ring

theorem strs_tot (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) (δ : ℤ × ℤ → ℕ) :
    2 * tot (SglA P) + 2 * tot (ExtB P δ) ≤ tot (Str P) := by
  have h0 := ENNReal.tsum_le_tsum (strs_le hP h3 δ)
  simp only [ENNReal.tsum_add] at h0
  have eS1v : ∑' h : Frame, ind (SglA P (h.mv 0 (-1)).turn.rv) = tot (SglA P) :=
    Equiv.tsum_eq ((Frame.mvE 0 (-1)).trans (Frame.turnE.trans Frame.rvE))
      fun g => ind (SglA P g)
  have eS1vo : ∑' h : Frame, ind (SglA P (h.mv 0 2).turn.rv.flip) = tot (SglA P) :=
    Equiv.tsum_eq ((Frame.mvE 0 2).trans (Frame.turnE.trans (Frame.rvE.trans Frame.flipE)))
      fun g => ind (SglA P g)
  have eXv : ∑' h : Frame, ind (ExtB P δ h) = tot (ExtB P δ) :=
    Equiv.tsum_eq (Equiv.refl _)
      fun g => ind (ExtB P δ g)
  have eXvo : ∑' h : Frame, ind (ExtB P δ (h.mv 0 1).rv) = tot (ExtB P δ) :=
    Equiv.tsum_eq ((Frame.mvE 0 1).trans Frame.rvE)
      fun g => ind (ExtB P δ g)
  rw [eS1v, eS1vo, eXv, eXvo] at h0
  refine le_trans (le_of_eq ?_) h0
  ring

theorem bounded_live {n : ℤ} (hn : Inside P n) (g : Frame) (h : Live P g) : (g.x, g.y) ∈ box n := by
  rw [← g.pt_zero]
  have : (g.pt 0 0) = ((g.pt 0 0).1, (g.pt 0 0).2) := rfl
  rw [this, mem_box]
  rcases h.2.2.2 with h | h
  · have := pt_near hn g (a := 0) (b := 0) h (by omega) (by omega)
    omega
  · have := pt_near hn g (a := 0) (b := 0) h (by omega) (by omega)
    omega

theorem bounded_str {n : ℤ} (hn : Inside P n) (g : Frame) (h : Str P g) : (g.x, g.y) ∈ box n := by
  rw [← g.pt_zero]
  have : (g.pt 0 0) = ((g.pt 0 0).1, (g.pt 0 0).2) := rfl
  rw [this, mem_box]
  have := pt_near hn g (a := 0) (b := 0) h.2.2.1 (by omega) (by omega)
  omega

/-- The budget: twice the excess minus eight. -/
theorem budget (hP : AdmissibleHoleFree P) : ∃ m : ℕ,
    (m : ℤ) = 2 * (8 * (sitePerim P : ℤ) - 3 * edgePerim P) - 8 ∧
      2 * tot (Live P) + tot (Str P) = m := by
  obtain ⟨n, -, hn⟩ := exists_inside P
  obtain ⟨N, h1, h2⟩ := tot_eq_fsum (n := n) (Live P) (bounded_live hn)
  obtain ⟨M, h3, h4⟩ := tot_eq_fsum (n := n) (Str P) (bounded_str hn)
  have h5 := outline hP hn
  refine ⟨2 * N + M, ?_, ?_⟩
  · push_cast
    linarith
  · rw [h2, h4]
    push_cast
    rfl

theorem tsum_dem (δ : ℤ × ℤ → ℕ) : ∑' g, dem R P δ g = 2 * tot (Jag P) + 2 * tot (SglA P) +
    2 * tot (SglB P) + tot (Ext P δ) + tot (Opn P) + 2 * tot (OpnL R P) + tot (OpnT R P) := by
  simp only [dem, ENNReal.tsum_add, ENNReal.tsum_mul_left, tot]

/-- All demands together stay within the budget. -/
theorem charge (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) (hR : ∀ t, Cov P t → t ∈ R)
    (δ : ℤ × ℤ → ℕ) :
    2 * tot (Exh R P) + 2 * ∑' g, dem R P δ g ≤ 2 * tot (Live P) + tot (Str P) := by
  have h1 := flags_tot hP h3 hR δ
  have h2 := strs_tot hP h3 δ
  have e : tot (Ext P δ) = tot (ExtB P δ) + tot (ExtA P δ) := by
    unfold tot
    rw [← ENNReal.tsum_add]
    exact tsum_congr fun g => ind_split (g.pt 1 1 ∈ P)
  rw [tsum_dem, e]
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_right h1 2) h2)
  ring

/-- Without any chain only the exposed half diagonals are paid. -/
theorem charge_exh (hR : ∀ t, Cov P t → t ∈ R) :
    2 * tot (Exh R P) ≤ 2 * tot (Live P) + tot (Str P) := by
  have h : tot (Exh R P) ≤ tot (Live P) := by
    rw [tot_comp (Exh R P) ((Frame.mvE 0 1).trans (Frame.turnE.trans Frame.flipE))]
    exact ENNReal.tsum_le_tsum fun h => ind_mono fun c => liveE hR c
  exact (mul_le_mul_right h 2).trans le_self_add

end Charge

end SquareRootLimitPolyominoSitePerimeter
