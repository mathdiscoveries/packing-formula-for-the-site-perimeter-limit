/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Scaling
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Areas in a box with diagonal sides

The area of a box with sides of slope `1` and `-1`, the area that an axis-parallel strip has in its outer
shell, and the areas of the four corners.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter.Num

open Set MeasureTheory

/-- The box between the values `a, b` of `x + y` and `c, d` of `x - y`. -/
def dbox (a b c d : ℝ) : Set (ℝ × ℝ) :=
  {z | (a ≤ z.1 + z.2 ∧ z.1 + z.2 ≤ b) ∧ c ≤ z.1 - z.2 ∧ z.1 - z.2 ≤ d}

theorem isClosed_dbox (a b c d : ℝ) : IsClosed (dbox a b c d) := by
  have h1 : IsClosed ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Icc a b) := isClosed_Icc.preimage (by fun_prop)
  have h2 : IsClosed ((fun z : ℝ × ℝ => z.1 - z.2) ⁻¹' Icc c d) := isClosed_Icc.preimage (by fun_prop)
  exact h1.inter h2

theorem isAddHaarMeasure_plane : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]; infer_instance

/-- The coordinates `x + y` and `x - y`. -/
def diag : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).prod (LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ)

theorem det_diag : LinearMap.det diag = -2 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
    Module.Basis.coe_finTwoProd_repr, diag, LinearMap.prod_apply, Function.prod, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  norm_num

theorem volume_dbox {a b c d : ℝ} (hab : a ≤ b) :
    volume (dbox a b c d) = ENNReal.ofReal ((b - a) * (d - c) / 2) := by
  have := isAddHaarMeasure_plane
  have h : dbox a b c d = diag ⁻¹' (Icc a b ×ˢ Icc c d) := rfl
  rw [h, Measure.addHaar_preimage_linearMap volume (by rw [det_diag]; norm_num), det_diag,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_of_neg (by norm_num)]
  ring

/-! ### The outer shell -/

theorem volume_two_intervals {s : Set ℝ} {lo hi k : ℝ} (hk : 0 ≤ k)
    (h : s ⊆ Icc lo (lo + k) ∪ Icc (hi - k) hi) : volume s ≤ ENNReal.ofReal (2 * k) := by
  refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem slice_vertical {a b c d k x : ℝ} : (Prod.mk x) ⁻¹' (dbox a b c d \
    dbox (a + k) (b - k) (c + k) (d - k)) ⊆ Icc (max (a - x) (x - d)) (max (a - x) (x - d) + k) ∪
      Icc (min (b - x) (x - c) - k) (min (b - x) (x - c)) := by
  rintro y ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
  dsimp only at h1 h2 h3 h4
  have l1 : max (a - x) (x - d) ≤ y := max_le (by linarith) (by linarith)
  have l2 : y ≤ min (b - x) (x - c) := le_min (by linarith) (by linarith)
  by_contra hcon
  simp only [mem_union, mem_Icc, not_or, not_and, not_le] at hcon
  have h6 := hcon.1 l1
  have h7 : y < min (b - x) (x - c) - k := by
    by_contra h8
    exact absurd l2 (not_le.2 (hcon.2 (not_lt.1 h8)))
  have m1 := le_max_left (a - x) (x - d)
  have m2 := le_max_right (a - x) (x - d)
  have m3 := min_le_left (b - x) (x - c)
  have m4 := min_le_right (b - x) (x - c)
  exact h5 ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, by dsimp only; linarith,
    by dsimp only; linarith⟩

theorem slice_horizontal {a b c d k y : ℝ} : (fun x => (x, y)) ⁻¹' (dbox a b c d \
    dbox (a + k) (b - k) (c + k) (d - k)) ⊆ Icc (max (a - y) (c + y)) (max (a - y) (c + y) + k) ∪
      Icc (min (b - y) (d + y) - k) (min (b - y) (d + y)) := by
  rintro x ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
  dsimp only at h1 h2 h3 h4
  have l1 : max (a - y) (c + y) ≤ x := max_le (by linarith) (by linarith)
  have l2 : x ≤ min (b - y) (d + y) := le_min (by linarith) (by linarith)
  by_contra hcon
  simp only [mem_union, mem_Icc, not_or, not_and, not_le] at hcon
  have h6 := hcon.1 l1
  have h7 : x < min (b - y) (d + y) - k := by
    by_contra h8
    exact absurd l2 (not_le.2 (hcon.2 (not_lt.1 h8)))
  have m1 := le_max_left (a - y) (c + y)
  have m2 := le_max_right (a - y) (c + y)
  have m3 := min_le_left (b - y) (d + y)
  have m4 := min_le_right (b - y) (d + y)
  exact h5 ⟨⟨by dsimp only; linarith, by dsimp only; linarith⟩, by dsimp only; linarith,
    by dsimp only; linarith⟩

theorem measurableSet_inner (R : MarkedRectangle) : MeasurableSet R.inner :=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem volume_inner (R : MarkedRectangle) : volume R.inner = ENNReal.ofReal R.area := by
  rw [MarkedRectangle.inner, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo,
    Real.volume_Ioo, ← ENNReal.ofReal_mul (sub_pos.2 R.hx).le, MarkedRectangle.area]

/-- The shell estimate for one rectangle, by integration over the lines along it. -/
theorem volume_shell (R : MarkedRectangle) {a b c d k : ℝ} (hk : 0 ≤ k) (hR : R.inner ⊆ dbox a b c d) :
    volume (R.inner \ dbox (a + k) (b - k) (c + k) (d - k)) ≤ ENNReal.ofReal (2 * k * R.width) := by
  have hm : MeasurableSet (R.inner \ dbox (a + k) (b - k) (c + k) (d - k)) :=
    (measurableSet_inner R).diff (isClosed_dbox _ _ _ _).measurableSet
  have hsub : R.inner \ dbox (a + k) (b - k) (c + k) (d - k) ⊆
      dbox a b c d \ dbox (a + k) (b - k) (c + k) (d - k) := sdiff_subset_sdiff_left hR
  unfold MarkedRectangle.width
  by_cases hv : R.vertical = true
  · rw [ite_eq_left hv, Measure.volume_eq_prod, Measure.prod_apply hm]
    calc _ ≤ ∫⁻ x, (Ioo R.x₀ R.x₁).indicator (fun _ => ENNReal.ofReal (2 * k)) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ Ioo R.x₀ R.x₁
          · rw [indicator_of_mem hx]
            exact volume_two_intervals hk ((preimage_mono hsub).trans slice_vertical)
          · rw [indicator_of_notMem hx]
            refine le_of_eq ?_
            convert measure_empty (μ := (volume : Measure ℝ))
            exact eq_empty_of_forall_notMem fun y hy => hx hy.1.1
      _ = _ := by
          rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo,
            ← ENNReal.ofReal_mul (by positivity)]
  · rw [ite_eq_right hv, Measure.volume_eq_prod, Measure.prod_apply_symm hm]
    calc _ ≤ ∫⁻ y, (Ioo R.y₀ R.y₁).indicator (fun _ => ENNReal.ofReal (2 * k)) y := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ Ioo R.y₀ R.y₁
          · rw [indicator_of_mem hy]
            exact volume_two_intervals hk ((preimage_mono hsub).trans slice_horizontal)
          · rw [indicator_of_notMem hy]
            refine le_of_eq ?_
            convert measure_empty (μ := (volume : Measure ℝ))
            exact eq_empty_of_forall_notMem fun x hx => hy hx.1.2
      _ = _ := by
          rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo,
            ← ENNReal.ofReal_mul (by positivity)]

/-- The shell estimate for the whole family. -/
theorem area_le_shell {ι : Type*} [Fintype ι] (R : ι → MarkedRectangle) {a b c d k : ℝ} (hk : 0 ≤ k)
    (hab : a + k ≤ b - k) (hcd : c + k ≤ d - k) (hR : ∀ i, (R i).inner ⊆ dbox a b c d)
    (hdis : ∀ i j, i ≠ j → Disjoint (R i).inner (R j).inner) :
    ∑ i, (R i).area ≤ (b - a - 2 * k) * (d - c - 2 * k) / 2 + 2 * k * ∑ i, (R i).width := by
  set I := dbox (a + k) (b - k) (c + k) (d - k) with hI
  have hIm : MeasurableSet I := (isClosed_dbox _ _ _ _).measurableSet
  have hw : ∀ i, 0 ≤ 2 * k * (R i).width := fun i => mul_nonneg (by linarith) (R i).width_pos.le
  have h1 : ∀ i, ENNReal.ofReal (R i).area ≤
      volume ((R i).inner ∩ I) + ENNReal.ofReal (2 * k * (R i).width) := by
    intro i
    rw [← volume_inner, ← measure_inter_add_sdiff (R i).inner hIm]
    exact add_le_add_right (volume_shell (R i) hk (hR i)) _
  have h2 : ∑ i, volume ((R i).inner ∩ I) ≤ ENNReal.ofReal ((b - a - 2 * k) * (d - c - 2 * k) / 2) := by
    rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion
      (fun i j hij => (hdis i j hij).mono inter_subset_left inter_subset_left)
      fun i => (measurableSet_inner _).inter hIm]
    refine (measure_mono (iUnion_subset fun i => inter_subset_right)).trans ?_
    rw [hI, volume_dbox hab]
    exact le_of_eq (by congr 1; ring)
  have h0 : 0 ≤ (b - a - 2 * k) * (d - c - 2 * k) / 2 :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  rw [Finset.mul_sum, ← ENNReal.ofReal_le_ofReal_iff (add_nonneg h0 (Finset.sum_nonneg fun i _ => hw i)),
    ENNReal.ofReal_add h0 (Finset.sum_nonneg fun i _ => hw i),
    ENNReal.ofReal_sum_of_nonneg fun i _ => (R i).area_pos.le,
    ENNReal.ofReal_sum_of_nonneg fun i _ => hw i]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add_left h2 _

/-! ### The corners -/

/-- The corner of depth `t` at the right end `(p, q)` of a box. -/
def corner (p q t : ℝ) : Set (ℝ × ℝ) := {z | p - t < z.1 ∧ z.1 + z.2 < p + q ∧ z.1 - z.2 < p - q}

theorem isOpen_corner (p q t : ℝ) : IsOpen (corner p q t) := by
  have h1 : IsOpen ((fun z : ℝ × ℝ => z.1) ⁻¹' Ioi (p - t)) := isOpen_Ioi.preimage (by fun_prop)
  have h2 : IsOpen ((fun z : ℝ × ℝ => z.1 + z.2) ⁻¹' Iio (p + q)) := isOpen_Iio.preimage (by fun_prop)
  have h3 : IsOpen ((fun z : ℝ × ℝ => z.1 - z.2) ⁻¹' Iio (p - q)) := isOpen_Iio.preimage (by fun_prop)
  exact h1.inter (h2.inter h3)

theorem volume_corner {p q t : ℝ} (ht : 0 ≤ t) : volume (corner p q t) = ENNReal.ofReal (t ^ 2) := by
  have e : corner p q t = regionBetween (fun x => q - (p - x)) (fun x => q + (p - x)) (Ioc (p - t) p) := by
    ext ⟨x, y⟩
    simp only [corner, regionBetween, mem_ofPred_eq, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, by linarith, by linarith⟩
  have i1 : IntegrableOn (fun x => q - (p - x)) (Ioc (p - t) p) volume :=
    ((by fun_prop : Continuous fun x => q - (p - x)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have i2 : IntegrableOn (fun x => q + (p - x)) (Ioc (p - t) p) volume :=
    ((by fun_prop : Continuous fun x => q + (p - x)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [e, Measure.volume_eq_prod, volume_regionBetween_eq_integral i1 i2 measurableSet_Ioc
    fun x hx => by linarith [hx.2], ← intervalIntegral.integral_of_le (by linarith)]
  congr 1
  have h1 : ∀ x ∈ uIcc (p - t) p, HasDerivAt (fun x => -(p - x) ^ 2)
      (((fun x => q + (p - x)) - fun x => q - (p - x)) x) x := by
    intro x _
    have h2 : HasDerivAt (fun x : ℝ => p - x) (-1) x := by simpa using (hasDerivAt_id x).const_sub p
    have h3 := (h2.pow 2).neg
    convert h3 using 1
    simp only [Pi.sub_apply]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h1]
  · ring
  · exact Continuous.intervalIntegrable (by
      show Continuous fun x => q + (p - x) - (q - (p - x))
      fun_prop) _ _

theorem volume_neg_preimage (s : Set (ℝ × ℝ)) : volume ((fun z => -z) ⁻¹' s) = volume s := by
  have := isAddHaarMeasure_plane
  exact Measure.measure_preimage_neg volume s

theorem volume_swap_preimage {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    volume (Prod.swap ⁻¹' s) = volume s :=
  (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).measure_preimage
    hs.nullMeasurableSet

end SquareRootLimitPolyominoSitePerimeter.Num
