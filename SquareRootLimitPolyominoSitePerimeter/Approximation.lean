/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.PaidReduction
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Unconditional rational lower approximations

The bounded decision procedure produces a primitive recursive
sequence of rational lower estimates tending to the unrestricted
supremum. Its error is bounded by the sum of the geometric error
and the mesh of the rational approximation.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter
open Filter Topology

theorem lower_approximations :
    ∃ f : ℕ → ℕ, Primrec f ∧
      (∀ k : ℕ, (f k : ℝ) / (k+1) ≤ continuumPackingSup ∧
        continuumPackingSup - (f k : ℝ) / (k+1) ≤
          continuumPackingSup - continuumPackingSupBounded (complexity (k+1000)) +
            1 / ((k:ℝ)+1)) ∧
      Tendsto (fun k : ℕ => (f k : ℝ) / (k+1)) atTop (𝓝 continuumPackingSup) := by
  let m := fun k : ℕ => complexity (k+1000)
  have hm : Primrec m := complexity_primrec.comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 1000))
  have h4 : ∀ k, 4 ≤ m k := fun _ => complexity_ge (by omega)
  let g := fun k : ℕ => ⌈((k+1 : ℕ):ℝ)*continuumPackingSupBounded (m k)⌉₊
  let f := fun k => g k - 1
  have hf : Primrec f := Primrec.nat_sub.comp (ceil_primrec hm h4) (Primrec.const 1)
  have he (k : ℕ) : (f k : ℝ)/((k:ℝ)+1) ≤ continuumPackingSup ∧
      continuumPackingSupBounded (m k) - 1 / ((k:ℝ)+1) ≤ (f k : ℝ)/((k:ℝ)+1) := by
    let x := continuumPackingSupBounded (m k)
    have hp : 0 < ((k:ℝ)+1)*x := mul_pos (by positivity) (bound_range (h4 _)).1
    have hg : g k = ⌈((k:ℝ)+1)*x⌉₊ := by simp [g,x]
    have h1 : 1 ≤ g k := by rw [hg];exact Nat.ceil_pos.mpr hp
    have h2 : (f k:ℝ) = (g k:ℝ)-1 := by unfold f;rw [Nat.cast_sub h1,Nat.cast_one]
    rw [h2,hg]
    have hd : (0:ℝ) < k+1 := by positivity
    constructor
    · apply le_trans _ (supBounded_le_sup (h4 k))
      change _ ≤ x
      rw [div_le_iff₀ hd]
      linarith [Nat.ceil_lt_add_one hp.le]
    · change x - _ ≤ _
      rw [le_div_iff₀ hd,sub_mul,div_mul_cancel₀ _ hd.ne']
      linarith [Nat.le_ceil (((k:ℝ)+1)*x)]
  refine ⟨f,hf,fun k => ⟨(he k).1,?_⟩,?_⟩
  · change _ ≤ continuumPackingSup - continuumPackingSupBounded (m k) + _
    linarith [(he k).2]
  · have ht : Tendsto m atTop atTop := complexity_tendsto.comp (tendsto_add_atTop_nat 1000)
    have hb := (bounded_tendsto.comp ht).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hb tendsto_const_nhds
      (fun k => (he k).2) (fun k => (he k).1)

end SquareRootLimitPolyominoSitePerimeter
