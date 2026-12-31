/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Elementary
public import SquareRootLimitPolyominoSitePerimeter.SnapPack

/-!
# The limit through even perimeters

Any nonnegative coefficient bounding area by squared cost times that
coefficient for all lattice packings also bounds the continuum supremum.
A lattice packing above each smaller coefficient therefore supplies
the required eventual upper estimate for the minimum.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter
open Filter Topology

theorem sup_le_of_lattice {b : ℝ} (hb : 0 ≤ b)
    (hl : ∀ k (Q : LatPacking k), Q.area ≤ b * Q.cost ^ 2) :
    continuumPackingSup ≤ b := by
  refine csSup_le suprema_well_defined.1.1 ?_
  rintro _ ⟨n,k,Q,hc,rfl⟩
  let d := ∑ i, (Q.rect i).loss
  have h : ∀ᶠ t : ℝ in atTop, Q.area - d/t ≤ b * (Q.cost + 2*n/t)^2 := by
    filter_upwards [Q.approx,eventually_gt_atTop 0] with t he ht
    obtain ⟨J,l,R,ha,hR⟩ := he
    have hpos : 0 ≤ ∑ j, (R j).cost := Finset.sum_nonneg fun j _ => (R j).cost_pos.le
    have h₁ : ∑ j, (R j).area ≤ b * (t * Q.cost + 2 * n)^2 := by
      calc
        _ ≤ ∑ j, b * (R j).cost ^ 2 := Finset.sum_le_sum fun j _ => hl _ _
        _ = b * ∑ j, (R j).cost ^ 2 := by rw [Finset.mul_sum]
        _ ≤ b * (∑ j, (R j).cost)^2 := mul_le_mul_of_nonneg_left
          (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => (R j).cost_pos.le) hb
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hR 2) hb
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht)
    calc
      _ = t^2 * Q.area - t*d := by field_simp
      _ ≤ _ := ha.trans h₁
      _ = _ := by field_simp
  have h1 : Tendsto (fun t : ℝ => Q.area - d/t) atTop (𝓝 Q.area) := by
    have e : Tendsto (fun t : ℝ => d/t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := Q.area)).sub e
  have h2 : Tendsto (fun t : ℝ => b * (Q.cost + 2*n/t)^2) atTop (𝓝 (b * Q.cost^2)) := by
    have e : Tendsto (fun t : ℝ => 2*(n:ℝ)/t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (tendsto_const_nhds (x := b)).mul (((tendsto_const_nhds (x := Q.cost)).add e).pow 2)
  exact (le_of_tendsto_of_tendsto h1 h2 h).trans (mul_le_of_le_one_right hb
    (by nlinarith [Q.cost_pos]))

theorem excess_upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p : ℕ in evenTop,
      (8 * (minSitePerim p : ℝ) - 3 * p) / √(p : ℝ) ≤ 1 / √continuumPackingSup + ε := by
  have hS := continuumPackingSup_pos
  have hs := Real.sqrt_pos.mpr hS
  let c := 1 / √continuumPackingSup + ε / 2
  have hc : 0 < c := by unfold c; positivity
  have hlt : 1 / c^2 < continuumPackingSup := by
    rw [div_lt_iff₀ (by positivity)]
    have he : 1 < c * √continuumPackingSup := (div_lt_iff₀ hs).mp
      (lt_add_of_pos_right _ (half_pos hε))
    have hsq : 1 < (c * √continuumPackingSup)^2 := by nlinarith
    rwa [mul_pow,Real.sq_sqrt hS.le,mul_comm] at hsq
  have hex : ∃ k, ∃ Q : LatPacking k, 1 / c^2 * Q.cost^2 < Q.area := by
    by_contra! h
    exact hlt.not_ge (sup_le_of_lattice (by positivity) h)
  obtain ⟨k,Q,hQ⟩ := hex
  have hA : 0 < Q.area := lt_of_le_of_lt (by positivity) hQ
  have hu : Q.cost / √Q.area ≤ c := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hA)]
    rw [div_mul_eq_mul_div,one_mul,div_lt_iff₀ (by positivity)] at hQ
    have hh : Q.cost^2 ≤ (c * √Q.area)^2 := by rw [mul_pow,Real.sq_sqrt hA.le,mul_comm];exact hQ.le
    exact le_of_sq_le_sq hh (by positivity)
  filter_upwards [Q.upper hA (ε/2) (half_pos hε)] with p hp
  unfold c at hu
  linarith

/-- The excess before the final division by eight. -/
theorem excess_limit :
    Tendsto (fun p : ℕ => (8 * (minSitePerim p : ℝ) - 3 * (p : ℝ)) / √(p : ℝ)) evenTop
      (𝓝 (1 / √continuumPackingSup)) :=
  tendsto_excess continuumPackingSup_pos min_estimate excess_upper_bound

/-- The limiting correction to three eighths of the perimeter. -/
theorem site_limit :
    Tendsto (fun p : ℕ => ((minSitePerim p : ℝ) - 3 * (p : ℝ) / 8) / √(p : ℝ))
      (atTop ⊓ 𝓟 {p : ℕ | Even p}) (𝓝 (1 / (8 * √continuumPackingSup))) :=
  tendsto_normalized excess_limit

/-- **The limit lies between `√(8/15)` and `√39/8`.** The quotients `(B(p) - 3p/8)/√p` converge as
`p → ∞` through the even integers, and their limit `c` satisfies `√(8/15) ≤ c ≤ √39/8`. -/
theorem limit_enclosure :
    ∃ c : ℝ, Tendsto (fun p : ℕ => ((minSitePerim p : ℝ) - 3 * (p : ℝ) / 8) / √(p : ℝ))
        (atTop ⊓ 𝓟 {p : ℕ | Even p}) (𝓝 c) ∧
      √(8 / 15) ≤ c ∧ c ≤ √39 / 8 := by
  exact ⟨_,site_limit,limit_bounds one_div_39_le_sup sup_le⟩

end SquareRootLimitPolyominoSitePerimeter
