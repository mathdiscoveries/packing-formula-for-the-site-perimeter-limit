/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Limit
public import SquareRootLimitPolyominoSitePerimeter.Compute

/-!
# Exhausting the packing problem by size

Every packing belongs to a bounded problem. The clipped diamond also
gives a lower estimate with a specified number of rectangles.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter
open Filter Topology

theorem bounded_mono {k m : ℕ} (hk : 4 ≤ k) (hkm : k ≤ m) :
    continuumPackingSupBounded k ≤ continuumPackingSupBounded m := by
  apply (suprema_well_defined.2 k hk).2.2
  rintro _ ⟨n,l,Q,hn,hl,hc,rfl⟩
  exact (suprema_well_defined.2 m (hk.trans hkm)).2.1
    ⟨n,l,Q,hn.trans hkm,hl.trans hkm,hc,rfl⟩

theorem bounded_tendsto :
    Tendsto continuumPackingSupBounded atTop (𝓝 continuumPackingSup) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · obtain ⟨_,⟨n,k,Q,hc,rfl⟩,hlt⟩ := exists_lt_of_lt_csSup suprema_well_defined.1.1 ha
    filter_upwards [eventually_ge_atTop n,eventually_ge_atTop k,eventually_ge_atTop 4]
      with m hn hk hm
    exact hlt.trans_le ((suprema_well_defined.2 m hm).2.1 ⟨n,k,Q,hn,hk,hc,rfl⟩)
  · filter_upwards [eventually_ge_atTop 4] with m hm
    exact (supBounded_le_sup hm).trans_lt hb

theorem complexity_large {n : ℕ} (hn : 1000 ≤ n) : 16 * n ≤ complexity n := by
  calc
    _ ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ n^40 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ 2^(n^40) := Nat.lt_two_pow_self.le
    _ ≤ complexity n := Nat.lt_two_pow_self.le

theorem complexity_tendsto : Tendsto complexity atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [eventually_ge_atTop 1000,eventually_ge_atTop k] with n hn hk
  exact le_trans (by omega : k ≤ 16*n) (complexity_large hn)

theorem error_nonneg {n : ℕ} (hn : 1000 ≤ n) :
    0 ≤ continuumPackingSup - continuumPackingSupBounded (complexity n) :=
  sub_nonneg.mpr (supBounded_le_sup (complexity_ge hn))

theorem error_tendsto :
    Tendsto (fun n => continuumPackingSup - continuumPackingSupBounded (complexity n))
      atTop (𝓝 0) := by
  simpa [Function.comp_def] using (tendsto_const_nhds (x := continuumPackingSup)).sub
    (bounded_tendsto.comp complexity_tendsto)

theorem error_initial {n : ℕ} (hn : 1000 ≤ n) (hu : n ≤ 273000) :
    continuumPackingSup - continuumPackingSupBounded (complexity n) ≤ 1000 / (n : ℝ) := by
  have h := Num.strips_bounded (by omega : 0 < n) (complexity_large hn)
  have hp : 0 < (n : ℝ) := by positivity
  have h1 : (n : ℝ) ≤ 273000 := by exact_mod_cast hu
  have h2 : (1 : ℝ)/273000 ≤ 1/n := one_div_le_one_div_of_le hp h1
  rw [show (14:ℝ)/n = 14*(1/n) by ring] at h
  rw [show (1000:ℝ)/n = 1000*(1/n) by ring]
  linarith [sup_le]

end SquareRootLimitPolyominoSitePerimeter
