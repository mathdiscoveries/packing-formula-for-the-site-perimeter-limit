/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Lattice
public import SquareRootLimitPolyominoSitePerimeter.Outline
public import SquareRootLimitPolyominoSitePerimeter.Square
public import Mathlib.Computability.PartrecCode
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# From the estimates to the limit

The analytic end of the proof. The statements here take the finite lower estimate and the realization of
packings as hypotheses, and derive the limit, its enclosure and the refutation of `3/(2√2)`, the limit
this project had conjectured, from them.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Filter Topology

/-- The even integers going to infinity. -/
abbrev evenTop : Filter ℕ := atTop ⊓ 𝓟 {p : ℕ | Even p}

instance evenTop_neBot : NeBot evenTop := by
  rw [evenTop, ← frequently_mem_iff_neBot]
  exact Filter.frequently_atTop.2 fun a => ⟨2 * a, by omega, even_two_mul a⟩

theorem tendsto_sqrt_evenTop : Tendsto (fun p : ℕ => √(p : ℝ)) evenTop atTop :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).mono_left inf_le_left

theorem eventually_evenTop {P : ℕ → Prop} :
    (∀ᶠ p in evenTop, P p) ↔ ∃ N, ∀ p, N ≤ p → Even p → P p := by
  rw [evenTop, eventually_inf_principal, eventually_atTop]
  rfl

/-- The lower limit: solve the quadratic inequality for `D`. -/
theorem excess_lower {S : ℝ} (hS : 0 < S)
    (h : ∀ p : ℕ, Even p → 4 ≤ p → 0 ≤ 8 * (minSitePerim p : ℝ) - 3 * p ∧
      (p : ℝ) ≤ S * (8 * (minSitePerim p : ℝ) - 3 * p) ^ 2 + 200 * (8 * (minSitePerim p : ℝ) - 3 * p))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in evenTop, 1 / √S - ε ≤ (8 * (minSitePerim p : ℝ) - 3 * p) / √(p : ℝ) := by
  obtain ⟨N, hN⟩ := eventually_evenTop.1
    (tendsto_sqrt_evenTop.eventually_ge_atTop (200 / (S * ε) + 1))
  refine eventually_evenTop.2 ⟨max N 4, fun p hp he => ?_⟩
  have h4 : 4 ≤ p := le_trans (le_max_right _ _) hp
  have hs := hN p (le_trans (le_max_left _ _) hp) he
  obtain ⟨hD, hq⟩ := h p he h4
  set D := 8 * (minSitePerim p : ℝ) - 3 * p
  set s := √(p : ℝ) with hsdef
  have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hss : s ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
  set c := √S
  have hc : 0 < c := Real.sqrt_pos.2 hS
  have hcc : c ^ 2 = S := Real.sq_sqrt hS.le
  rw [le_div_iff₀ hspos]
  by_contra hlt
  push Not at hlt
  -- with `D < (1/c - ε) s` the quadratic bound contradicts `s ≥ 200/(Sε)`
  have hse : 200 < s * (S * ε) := by
    have := (div_lt_iff₀ (by positivity : 0 < S * ε)).1 (lt_of_lt_of_le (lt_add_one _) hs)
    exact this
  have h1 : c * D < (1 - c * ε) * s := by
    have := mul_lt_mul_of_pos_left hlt hc
    have h2 : c * ((1 / c - ε) * s) = (1 - c * ε) * s := by field_simp
    linarith
  have hcD : 0 ≤ c * D := by positivity
  have hfac : 0 < 1 - c * ε := by
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg hspos.le
    linarith
  have h3 : (c * D) ^ 2 ≤ (1 - c * ε) * s * (c * D) := by nlinarith
  have h5 : (c * D) * (1 - c * ε) * s ≤ (1 - c * ε) * s * s := by
    have h6 : c * D ≤ s := by nlinarith [mul_pos hc hε]
    have := mul_le_mul_of_nonneg_left h6 (mul_pos hfac hspos).le
    linarith
  have h7 : 200 * D * c < 200 * s := by nlinarith [mul_pos hc hε]
  have h8 : 200 * s * c ≤ 200 * s * c := le_rfl
  -- `s² ≤ (1 - cε) s² + 200 D`
  have h9 : s ^ 2 ≤ (1 - c * ε) * s ^ 2 + 200 * D := by
    have : S * D ^ 2 = (c * D) ^ 2 := by rw [mul_pow, hcc]
    nlinarith
  have h10 : c * ε * s ^ 2 ≤ 200 * D := by linarith
  have h11 : c * (c * ε * s ^ 2) < 200 * s := by nlinarith
  have h12 : c * (c * ε * s ^ 2) = s * (S * ε) * s := by rw [← hcc]; ring
  rw [h12] at h11
  exact absurd (lt_of_mul_lt_mul_right h11 hspos.le) (not_lt.2 hse.le)

/-- The limit, from the finite estimate and the realization of near-optimal packings. -/
theorem tendsto_excess {S : ℝ} (hS : 0 < S)
    (h : ∀ p : ℕ, Even p → 4 ≤ p → 0 ≤ 8 * (minSitePerim p : ℝ) - 3 * p ∧
      (p : ℝ) ≤ S * (8 * (minSitePerim p : ℝ) - 3 * p) ^ 2 + 200 * (8 * (minSitePerim p : ℝ) - 3 * p))
    (hU : ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in evenTop,
      (8 * (minSitePerim p : ℝ) - 3 * p) / √(p : ℝ) ≤ 1 / √S + ε) :
    Tendsto (fun p : ℕ => (8 * (minSitePerim p : ℝ) - 3 * (p : ℝ)) / √(p : ℝ)) evenTop
      (𝓝 (1 / √S)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [excess_lower hS h (ε / 2) (half_pos hε), hU (ε / 2) (half_pos hε)] with p h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The normalization of the statement is one eighth of the excess. -/
theorem tendsto_normalized {S : ℝ}
    (h : Tendsto (fun p : ℕ => (8 * (minSitePerim p : ℝ) - 3 * (p : ℝ)) / √(p : ℝ)) evenTop
      (𝓝 (1 / √S))) :
    Tendsto (fun p : ℕ => ((minSitePerim p : ℝ) - 3 * (p : ℝ) / 8) / √(p : ℝ)) evenTop
      (𝓝 (1 / (8 * √S))) := by
  have h2 := h.div_const 8
  rw [show (1 : ℝ) / (8 * √S) = 1 / √S / 8 by rw [div_div, mul_comm]]
  refine h2.congr fun p => ?_
  ring

/-- A packing of positive area cannot beat the optimum. -/
theorem one_div_sqrt_sup_le {n k : ℕ} (Q : Packing n k) (hA : 0 < Q.area) :
    1 / √continuumPackingSup ≤ Q.cost / √Q.area := by
  have hS := continuumPackingSup_pos
  have h := Q.area_le_sup_mul_sq
  have hC : 0 < Q.cost := Q.cost_pos
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 hS) (Real.sqrt_pos.2 hA), one_mul]
  calc √Q.area ≤ √(continuumPackingSup * Q.cost ^ 2) := Real.sqrt_le_sqrt h
    _ = Q.cost * √continuumPackingSup := by
        rw [Real.sqrt_mul hS.le, Real.sqrt_sq hC.le, mul_comm]

/-- The converse estimate for each packing follows from the limit. -/
theorem limsup_le_packing
    (h : Tendsto (fun p : ℕ => (8 * (minSitePerim p : ℝ) - 3 * (p : ℝ)) / √(p : ℝ)) evenTop
      (𝓝 (1 / √continuumPackingSup)))
    (n k : ℕ) (Q : Packing n k) (hA : 0 < Q.area) :
    limsup (fun p : ℕ => (8 * (minSitePerim p : ℝ) - 3 * (p : ℝ)) / √(p : ℝ)) evenTop
        ≤ Q.cost / √Q.area ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in evenTop,
        (8 * (minSitePerim p : ℝ) - 3 * (p : ℝ)) / √(p : ℝ) ≤ Q.cost / √Q.area + ε := by
  have h1 := one_div_sqrt_sup_le Q hA
  refine ⟨h.limsup_eq.trans_le h1, fun ε hε => ?_⟩
  exact (h.eventually (eventually_le_nhds (lt_of_le_of_lt h1 (lt_add_of_pos_right _ hε)))).mono
    fun _ hp => hp

/-- The numerical enclosure of the limit. -/
theorem limit_bounds {S : ℝ} (h1 : 1 / 39 ≤ S) (h2 : S ≤ 15 / 512) :
    √(8 / 15) ≤ 1 / (8 * √S) ∧ 1 / (8 * √S) ≤ √39 / 8 := by
  have hS : 0 < S := by linarith
  have hs := Real.sqrt_pos.2 hS
  have e : 1 / (8 * √S) = √(1 / (64 * S)) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num),
      show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  constructor
  · rw [e]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · rw [e, show √39 / 8 = √(39 / 64) by
      rw [Real.sqrt_div (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

theorem sqrt_39_lt : √39 / 8 < 3 / (2 * √2) := by
  have h2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  have h3 : √39 * √2 = √78 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h4 : √78 < 12 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  nlinarith

/-- A limit below `3/(2√2)` refutes that constant in both senses. -/
theorem refute_constant {c : ℝ} (hc : c < 3 / (2 * √2))
    (h : Tendsto (fun p : ℕ => ((minSitePerim p : ℝ) - 3 * (p : ℝ) / 8) / √(p : ℝ)) evenTop (𝓝 c)) :
    ¬ Tendsto (fun p : ℕ => ((minSitePerim p : ℝ) - 3 * (p : ℝ) / 8) / √(p : ℝ)) evenTop
        (𝓝 (3 / (2 * √2))) ∧
      ∀ᶠ p : ℕ in evenTop, (minSitePerim p : ℝ) < 3 * (p : ℝ) / 8 + 3 / (2 * √2) * √(p : ℝ) := by
  refine ⟨fun h' => hc.ne (tendsto_nhds_unique h h'), ?_⟩
  filter_upwards [h.eventually (eventually_lt_nhds hc),
    tendsto_sqrt_evenTop.eventually_gt_atTop 0] with p h1 h2
  rw [div_lt_iff₀ h2] at h1
  linarith

end SquareRootLimitPolyominoSitePerimeter
