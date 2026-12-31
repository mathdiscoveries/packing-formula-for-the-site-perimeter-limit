/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Assembly
public import SquareRootLimitPolyominoSitePerimeter.RealMain
public import SquareRootLimitPolyominoSitePerimeter.ChargeMain
public import SquareRootLimitPolyominoSitePerimeter.NumLower
public import SquareRootLimitPolyominoSitePerimeter.NumUpper

/-!
# Bounds for the excess at even perimeters

Use the lattice construction at the first scale large enough to absorb its
linear error. This yields an upper estimate at all sufficiently large even
perimeters, for every fixed lattice packing of positive area. The finite
inequality gives the opposite estimate for the minimum.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter
open Filter Topology

theorem sup_le : continuumPackingSup ≤ 15 / 512 := by
  refine csSup_le suprema_well_defined.1.1 ?_
  rintro _ ⟨n, k, Q, hQ, rfl⟩
  have := Q.area_le_mul_cost_sq
  nlinarith [Q.cost_pos]

theorem min_estimate (p : ℕ) (he : Even p) (h4 : 4 ≤ p) :
    0 ≤ 8 * (minSitePerim p : ℝ) - 3 * p ∧
      (p : ℝ) ≤ continuumPackingSup * (8 * (minSitePerim p : ℝ) - 3 * p) ^ 2 +
        200 * (8 * (minSitePerim p : ℝ) - 3 * p) := by
  obtain ⟨P, hP, hp, hb⟩ := (minSitePerim_isLeast he h4).1
  simpa only [hp, hb] using finite_estimate P hP

theorem excess_lower_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in evenTop, 1 / √continuumPackingSup - ε ≤
      (8 * (minSitePerim p : ℝ) - 3 * p) / √(p : ℝ) :=
  excess_lower continuumPackingSup_pos min_estimate ε hε

theorem LatPacking.cost_pos {k : ℕ} (Q : LatPacking k) : 0 < Q.cost := by
  obtain ⟨_,T,_,_,e⟩ := Q.exists_packing
  exact e ▸ T.cost_pos

/-- Choose the dilation in the exact perimeter adjustment of Part II of `sources/proof.md`. -/
theorem choose_scale (d : ℝ) (hd : 0 < d) (K F₀ : ℕ) :
    ∀ᶠ p : ℕ in evenTop, ∃ F : ℕ, F₀ ≤ F ∧ K * F ≤ p ∧
      (p : ℝ) ≤ (d * F) ^ 2 - K * F ∧ d * F ≤ √(p : ℝ) + (K / d + d) := by
  let B := (K : ℝ) / d
  have hb : 0 ≤ B := by unfold B; positivity
  have hb' : B * d = K := div_mul_cancel₀ _ hd.ne'
  filter_upwards [tendsto_sqrt_evenTop.eventually_ge_atTop (d * F₀),
    tendsto_sqrt_evenTop.eventually_ge_atTop (B + d),
    tendsto_sqrt_evenTop.eventually_ge_atTop (2*B)] with p h0 h1 h2
  let x := √(p : ℝ)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hxx : x ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  let F := ⌈(x+B)/d⌉₊
  have hl : x + B ≤ (F : ℝ) * d := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have hu : (F : ℝ) * d ≤ x+B+d := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ (x+B)/d by positivity)) hd
    rw [add_mul,div_mul_cancel₀ _ hd.ne'] at this
    linarith
  change d * F₀ ≤ x at h0
  change B + d ≤ x at h1
  change 2*B ≤ x at h2
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · have h : (F₀ : ℝ) ≤ F := le_of_mul_le_mul_left (by linarith : d * F₀ ≤ d * F) hd
    exact_mod_cast h
  · have h : (K : ℝ) * F ≤ p := by
      calc
        _ = B * ((F : ℝ) * d) := by rw [← hb']; ring
        _ ≤ B * (2*x) := mul_le_mul_of_nonneg_left (by linarith) hb
        _ ≤ x ^ 2 := by nlinarith
        _ = _ := hxx
    exact_mod_cast h
  · have hk : (K : ℝ) * F = B * (d * F) := by rw [← hb']; ring
    rw [hk, ← hxx]
    have h3 : B * (d * F) ≤ (d * F - x) * (d * F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : x ≤ d * F) hx]
  · change d * F ≤ x + (B + d)
    linarith

theorem LatPacking.upper {k : ℕ} (Q : LatPacking k) (hA : 0 < Q.area) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in evenTop,
      (8 * (minSitePerim p : ℝ) - 3 * p) / √(p : ℝ) ≤ Q.cost / √Q.area + ε := by
  obtain ⟨c,K,F₀,hc,h⟩ := Q.realize
  have hs := Real.sqrt_pos.mpr hA
  let d := √Q.area * c
  have hd : 0 < d := by unfold d; positivity
  let r := Q.cost / √Q.area
  have hr : 0 < r := div_pos Q.cost_pos hs
  have hrd : r * d = Q.cost * c := by
    unfold r d
    field_simp
  have he : ∀ᶠ p in evenTop, Even p := eventually_evenTop.mpr ⟨0,fun _ _ h => h⟩
  filter_upwards [choose_scale d hd K F₀, he, tendsto_sqrt_evenTop.eventually_gt_atTop 0,
    tendsto_sqrt_evenTop.eventually_ge_atTop ((r * (K / d + d) + K) / ε)] with p hF hp hpos hb
  obtain ⟨F,hF,hlo,hhi,hup⟩ := hF
  have hd2 : (d * F) ^ 2 = Q.area * (c * F : ℝ) ^ 2 := by
    rw [show d = √Q.area * c from rfl,mul_assoc,mul_pow,Real.sq_sqrt hA.le]
  rw [hd2] at hhi
  obtain ⟨P,hP,hep,hex⟩ := h F hF p hp hlo hhi
  have hmin := minSitePerim_le hP
  rw [hep] at hex hmin
  have hm : (minSitePerim p : ℝ) ≤ sitePerim P := by exact_mod_cast hmin
  have h1 := mul_le_mul_of_nonneg_left hup hr.le
  rw [← mul_assoc,hrd] at h1
  have h2 := (div_le_iff₀ hε).mp hb
  change _ ≤ r + ε
  rw [div_le_iff₀ hpos]
  linarith

end SquareRootLimitPolyominoSitePerimeter
