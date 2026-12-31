/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.NumEnds
public import SquareRootLimitPolyominoSitePerimeter.NumShell

/-!
# The upper bound `15 / 512` for `S`

The polygon lies in a box with diagonal sides whose half perimeter bounds the length from below. The
rectangles miss a part of the outer shell of the box, because every axis-parallel line meets the shell in a
short piece, and they miss the corners of the box that the polygon does not reach.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Num

open Set MeasureTheory

/-! ### The spans of a polygon and its length -/

/-- The total variation of one coordinate along the polygon. -/
theorem two_mul_span_le {n : ℕ} (f : Fin n → ℝ) (p q : Fin n) :
    2 * (f p - f q) ≤ ∑ i, |f (finRotate n i) - f i| := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := p.2; omega⟩
  set g : ℕ → ℝ := fun j => f (Fin.ofNat (m + 1) j) with hg
  have hval : ∀ i : Fin (m + 1), g i = f i := fun i => by simp [hg]
  have hstep : ∀ i : Fin (m + 1), g (i + 1) = f (finRotate (m + 1) i) := by
    intro i
    simp only [hg]
    congr 1
    rw [finRotate_apply]
    ext
    simp [Fin.val_add]
  have hend : g (m + 1) = g 0 := by simp [hg]
  have hsum : ∑ i, |f (finRotate (m + 1) i) - f i| = ∑ j ∈ Finset.Ico 0 (m + 1), dist (g j) (g (j + 1)) := by
    rw [← Finset.range_eq_Ico, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hval, hstep, Real.dist_eq, abs_sub_comm]
  have key : ∀ a b : ℕ, a ≤ b → b ≤ m + 1 →
      2 * |g a - g b| ≤ ∑ j ∈ Finset.Ico 0 (m + 1), dist (g j) (g (j + 1)) := by
    intro a b hab hb
    rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le a) (hab.trans hb),
      ← Finset.sum_Ico_consecutive _ hab hb]
    have h1 := dist_le_Ico_sum_dist g (Nat.zero_le a)
    have h2 := dist_le_Ico_sum_dist g hab
    have h3 := dist_le_Ico_sum_dist g hb
    rw [hend] at h3
    have h4 := dist_triangle (g b) (g 0) (g a)
    rw [← Real.dist_eq]
    rw [dist_comm (g b) (g a)] at h4
    linarith
  rw [hsum]
  rcases le_total (p : ℕ) q with h | h
  · have h1 := key p q h q.2.le
    rw [hval, hval] at h1
    linarith [le_abs_self (f p - f q)]
  · have h1 := key q p h p.2.le
    rw [hval, hval, abs_sub_comm] at h1
    linarith [le_abs_self (f p - f q)]

theorem two_max_eq (x y : ℝ) : 2 * max |x| |y| = |x + y| + |x - y| := by
  rcases le_total |x| |y| with h | h
  · rw [max_eq_right h]
    rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases y with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (x + y) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rcases abs_cases (x - y) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> rw [h1, h2] at h <;> rw [h2, h3, h4] <;> linarith
  · rw [max_eq_left h]
    rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases y with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases abs_cases (x + y) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
    rcases abs_cases (x - y) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> rw [h1, h2] at h <;> rw [h1, h3, h4] <;> linarith

theorem diagonal_spans_le {n : ℕ} (K : Polygon (ℝ × ℝ) n) (p q r s : Fin n) :
    (((K p).1 + (K p).2) - ((K q).1 + (K q).2)) + (((K r).1 - (K r).2) - ((K s).1 - (K s).2)) ≤
      polygonLength K := by
  have h1 := two_mul_span_le (fun i => (K i).1 + (K i).2) p q
  have h2 := two_mul_span_le (fun i => (K i).1 - (K i).2) r s
  have h3 : 2 * polygonLength K =
      ∑ i, |((K (finRotate n i)).1 + (K (finRotate n i)).2) - ((K i).1 + (K i).2)| +
      ∑ i, |((K (finRotate n i)).1 - (K (finRotate n i)).2) - ((K i).1 - (K i).2)| := by
    rw [polygonLength, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [two_max_eq]
    congr 2 <;> ring
  linarith

theorem axial_spans_le {n : ℕ} (K : Polygon (ℝ × ℝ) n) (p q r s : Fin n) :
    2 * ((K p).1 - (K q).1) + 2 * ((K r).2 - (K s).2) +
      ((∑ e, if (K e).2 = (K (finRotate n e)).2 then |(K (finRotate n e)).1 - (K e).1| else 0) +
        ∑ e, if (K e).1 = (K (finRotate n e)).1 then |(K (finRotate n e)).2 - (K e).2| else 0) ≤
      2 * polygonLength K := by
  have h1 := two_mul_span_le (fun i => (K i).1) p q
  have h2 := two_mul_span_le (fun i => (K i).2) r s
  refine (add_le_add_left (add_le_add h1 h2) _).trans ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, polygonLength,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have m1 := le_max_left |(K (finRotate n e)).1 - (K e).1| |(K (finRotate n e)).2 - (K e).2|
  have m2 := le_max_right |(K (finRotate n e)).1 - (K e).1| |(K (finRotate n e)).2 - (K e).2|
  by_cases ha : (K e).2 = (K (finRotate n e)).2 <;> by_cases hb : (K e).1 = (K (finRotate n e)).1
  · simp [ha, hb]
  · rw [ite_eq_left ha, ite_eq_right hb]
    have : |(K (finRotate n e)).2 - (K e).2| = 0 := by rw [ha, sub_self, abs_zero]
    linarith
  · rw [ite_eq_right ha, ite_eq_left hb]
    have : |(K (finRotate n e)).1 - (K e).1| = 0 := by rw [hb, sub_self, abs_zero]
    linarith
  · rw [ite_eq_right ha, ite_eq_right hb]
    linarith

/-! ### Half planes contain the disk with the vertices -/

theorem disk_le {n : ℕ} (K : Polygon (ℝ × ℝ) n) {a b M : ℝ} (hab : 0 < a ^ 2 + b ^ 2)
    (h : ∀ i, a * (K i).1 + b * (K i).2 ≤ M) {x : ℝ × ℝ} (hx : x ∈ polygonDisk K) :
    a * x.1 + b * x.2 ≤ M := by
  have hbd : ∀ y ∈ K.boundary ℝ, a * y.1 + b * y.2 ≤ M := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    rw [edgeSet_eq, segment_eq_image'] at hi
    obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := hi
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (h (finRotate n i)) h0,
      mul_le_mul_of_nonneg_left (h i) (sub_nonneg.2 h1)]
  rcases hx with hx | ⟨hx, hb⟩
  · exact hbd x hx
  by_contra hcon
  rw [not_le] at hcon
  have hsub : {z : ℝ × ℝ | M < a * z.1 + b * z.2} ⊆ connectedComponentIn (K.boundary ℝ)ᶜ x :=
    (convex_halfPlane a b M).isPreconnected.subset_connectedComponentIn hcon
      fun z hz hz' => absurd (hbd z hz') (not_le.2 hz)
  obtain ⟨R, hR⟩ := (hb.subset hsub).subset_closedBall 0
  -- the ray in the direction `(a, b)`
  set t : ℝ := (|R| + 1) * (|a| + |b|) / (a ^ 2 + b ^ 2) + (|a * x.1 + b * x.2|) / (a ^ 2 + b ^ 2)
    with ht
  have ht0 : 0 ≤ t := by positivity
  have hmem : ((x.1 + t * a, x.2 + t * b) : ℝ × ℝ) ∈ {z : ℝ × ℝ | M < a * z.1 + b * z.2} := by
    show M < a * (x.1 + t * a) + b * (x.2 + t * b)
    nlinarith [mul_nonneg ht0 hab.le]
  have h1 := hR hmem
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have h2 : t * (a ^ 2 + b ^ 2) = (|R| + 1) * (|a| + |b|) + |a * x.1 + b * x.2| := by
    rw [ht, add_mul, div_mul_cancel₀ _ hab.ne', div_mul_cancel₀ _ hab.ne']
  have h3 : a * (x.1 + t * a) ≤ |a| * R := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1.1 (abs_nonneg _)
  have h4 : b * (x.2 + t * b) ≤ |b| * R := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1.2 (abs_nonneg _)
  have h5 : 0 < |a| + |b| := by
    by_contra h6
    have ha : |a| = 0 := by linarith [abs_nonneg a, abs_nonneg b]
    have hb' : |b| = 0 := by linarith [abs_nonneg a, abs_nonneg b]
    rw [abs_eq_zero.1 ha, abs_eq_zero.1 hb'] at hab
    norm_num at hab
  have h6 : (|a| + |b|) * R ≤ (|a| + |b|) * |R| := mul_le_mul_of_nonneg_left (le_abs_self R) h5.le
  have h7 := neg_abs_le (a * x.1 + b * x.2)
  linarith

/-! ### The corners of the box -/

theorem min_facts {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) : 0 ≤ min a c ∧ min a c ≤ a ∧ min a c ≤ c :=
  ⟨le_min ha hc, min_le_left _ _, min_le_right _ _⟩

/-- The estimate by the four corners that the polygon does not reach. -/
theorem area_add_corners_le {ι : Type*} [Fintype ι] (R : ι → MarkedRectangle)
    {a b c d x₀ x₁ y₀ y₁ s : ℝ} (hs : 0 < s) (hsum : (b - a) + (d - c) = 4 * s)
    (hU : 3 / 2 * s ≤ b - a) (hV : 3 / 2 * s ≤ d - c) (hR : ∀ i, (R i).inner ⊆ dbox a b c d)
    (hx : ∀ i, ∀ z ∈ (R i).inner, (x₀ ≤ z.1 ∧ z.1 ≤ x₁) ∧ y₀ ≤ z.2 ∧ z.2 ≤ y₁)
    (hdis : ∀ i j, i ≠ j → Disjoint (R i).inner (R j).inner)
    {t₁ t₂ t₃ t₄ : ℝ} (h1 : 0 ≤ t₁ ∧ t₁ ≤ (b + d) / 2 - x₁ ∧ t₁ ≤ 3 / 8 * s)
    (h2 : 0 ≤ t₂ ∧ t₂ ≤ x₀ - (a + c) / 2 ∧ t₂ ≤ 3 / 8 * s)
    (h3 : 0 ≤ t₃ ∧ t₃ ≤ (b - c) / 2 - y₁ ∧ t₃ ≤ 3 / 8 * s)
    (h4 : 0 ≤ t₄ ∧ t₄ ≤ y₀ - (a - d) / 2 ∧ t₄ ≤ 3 / 8 * s) :
    ∑ i, (R i).area + (t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2) ≤ (b - a) * (d - c) / 2 := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  obtain ⟨a3, b3, c3⟩ := h3
  obtain ⟨a4, b4, c4⟩ := h4
  set E := ⋃ i, (R i).inner with hE
  set P1 := corner ((b + d) / 2) ((b - d) / 2) t₁ with hP1
  set P2 := (fun z : ℝ × ℝ => -z) ⁻¹' corner (-(a + c) / 2) (-(a - c) / 2) t₂ with hP2
  set P3 := Prod.swap ⁻¹' corner ((b - c) / 2) ((b + c) / 2) t₃ with hP3
  set P4 := (fun z : ℝ × ℝ => -z) ⁻¹' (Prod.swap ⁻¹' corner (-(a - d) / 2) (-(a + d) / 2) t₄) with hP4
  have m1 : MeasurableSet P1 := (isOpen_corner _ _ _).measurableSet
  have m2 : MeasurableSet P2 := ((isOpen_corner _ _ _).preimage continuous_neg).measurableSet
  have m3 : MeasurableSet P3 := ((isOpen_corner _ _ _).preimage continuous_swap).measurableSet
  have m4 : MeasurableSet P4 :=
    (((isOpen_corner _ _ _).preimage continuous_swap).preimage continuous_neg).measurableSet
  have e1 : ∀ z ∈ P1, (b + d) / 2 - t₁ < z.1 ∧ z.1 + z.2 < b ∧ z.1 - z.2 < d := by
    rintro z ⟨h1, h2, h3⟩; exact ⟨h1, by linarith, by linarith⟩
  have e2 : ∀ z ∈ P2, z.1 < (a + c) / 2 + t₂ ∧ a < z.1 + z.2 ∧ c < z.1 - z.2 := by
    rintro z ⟨h1, h2, h3⟩
    simp only [Prod.fst_neg, Prod.snd_neg] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  have e3 : ∀ z ∈ P3, (b - c) / 2 - t₃ < z.2 ∧ z.1 + z.2 < b ∧ c < z.1 - z.2 := by
    rintro z ⟨h1, h2, h3⟩
    simp only [Prod.fst_swap, Prod.snd_swap] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  have e4 : ∀ z ∈ P4, z.2 < (a - d) / 2 + t₄ ∧ a < z.1 + z.2 ∧ z.1 - z.2 < d := by
    rintro z ⟨h1, h2, h3⟩
    simp only [Prod.fst_swap, Prod.snd_swap, Prod.fst_neg, Prod.snd_neg] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  have eE : ∀ z ∈ E, (x₀ ≤ z.1 ∧ z.1 ≤ x₁) ∧ y₀ ≤ z.2 ∧ z.2 ≤ y₁ := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact hx i z hi
  have d1 : Disjoint E P1 := disjoint_left.2 fun z h h' => by linarith [(eE z h).1.2, (e1 z h').1]
  have d2 : Disjoint (E ∪ P1) P2 := disjoint_left.2 fun z h h' => by
    have q := e2 z h'
    rcases h with h | h
    · linarith [(eE z h).1.1]
    · linarith [(e1 z h).1]
  have d3 : Disjoint (E ∪ P1 ∪ P2) P3 := disjoint_left.2 fun z h h' => by
    have q := e3 z h'
    rcases h with (h | h) | h
    · linarith [(eE z h).2.2]
    · linarith [(e1 z h).1]
    · linarith [(e2 z h).1]
  have d4 : Disjoint (E ∪ P1 ∪ P2 ∪ P3) P4 := disjoint_left.2 fun z h h' => by
    have q := e4 z h'
    rcases h with ((h | h) | h) | h
    · linarith [(eE z h).2.1]
    · linarith [(e1 z h).1]
    · linarith [(e2 z h).1]
    · linarith [(e3 z h).1]
  have hsub : E ∪ P1 ∪ P2 ∪ P3 ∪ P4 ⊆ dbox a b c d := by
    rintro z ((((h | h) | h) | h) | h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hR i hi
    · obtain ⟨q1, q2, q3⟩ := e1 z h
      exact ⟨⟨by linarith, q2.le⟩, by linarith, q3.le⟩
    · obtain ⟨q1, q2, q3⟩ := e2 z h
      exact ⟨⟨q2.le, by linarith⟩, q3.le, by linarith⟩
    · obtain ⟨q1, q2, q3⟩ := e3 z h
      exact ⟨⟨by linarith, q2.le⟩, q3.le, by linarith⟩
    · obtain ⟨q1, q2, q3⟩ := e4 z h
      exact ⟨⟨q2.le, by linarith⟩, by linarith, q3.le⟩
  have hvE : volume E = ENNReal.ofReal (∑ i, (R i).area) := by
    rw [hE, measure_iUnion (fun i j hij => hdis i j hij) fun i => measurableSet_inner _, tsum_fintype,
      ENNReal.ofReal_sum_of_nonneg fun i _ => (R i).area_pos.le]
    exact Finset.sum_congr rfl fun i _ => volume_inner _
  have v1 : volume P1 = ENNReal.ofReal (t₁ ^ 2) := volume_corner a1
  have v2 : volume P2 = ENNReal.ofReal (t₂ ^ 2) := by rw [hP2, volume_neg_preimage, volume_corner a2]
  have v3 : volume P3 = ENNReal.ofReal (t₃ ^ 2) := by
    rw [hP3, volume_swap_preimage (isOpen_corner _ _ _).measurableSet, volume_corner a3]
  have v4 : volume P4 = ENNReal.ofReal (t₄ ^ 2) := by
    rw [hP4, volume_neg_preimage, volume_swap_preimage (isOpen_corner _ _ _).measurableSet,
      volume_corner a4]
  have hA : 0 ≤ ∑ i, (R i).area := Finset.sum_nonneg fun i _ => (R i).area_pos.le
  have h := measure_mono (μ := volume) hsub
  rw [measure_union d4 m4, measure_union d3 m3, measure_union d2 m2, measure_union d1 m1, hvE, v1, v2,
    v3, v4, volume_dbox (by linarith), ← ENNReal.ofReal_add hA (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by
      refine div_nonneg (mul_nonneg ?_ ?_) (by norm_num) <;> linarith)] at h
  linarith

/-! ### The inequality between the real numbers -/

theorem final_inequality {A U V s e c t₁ t₂ t₃ t₄ T a₁ a₂ a₃ a₄ : ℝ} (hs : 0 < s) (he : 0 ≤ e)
    (hUV : U + V = 4 * s) (hc : a₁ + a₂ + a₃ + a₄ = c)
    (h1 : t₁ = min a₁ (3 / 8 * s)) (h2 : t₂ = min a₂ (3 / 8 * s)) (h3 : t₃ = min a₃ (3 / 8 * s))
    (h4 : t₄ = min a₄ (3 / 8 * s)) (hT : T ≤ 2 * c + 2 * e)
    (hA1 : A + (t₁ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2) ≤ U * V / 2)
    (hA2 : A ≤ (U - 2 * (s / 4)) * (V - 2 * (s / 4)) / 2 + 2 * (s / 4) * T) :
    A ≤ 15 / 512 * (8 * s + e) ^ 2 := by
  have hp : U * V ≤ 4 * s ^ 2 := by nlinarith [sq_nonneg (U - V)]
  have hse : 0 ≤ s * e := mul_nonneg hs.le he
  have hC : 15 / 8 * s ^ 2 + 15 / 32 * (s * e) ≤ 15 / 512 * (8 * s + e) ^ 2 := by
    nlinarith [sq_nonneg e]
  have big : ∀ t : ℝ, t = 3 / 8 * s → A + t ^ 2 ≤ U * V / 2 → A ≤ 15 / 512 * (8 * s + e) ^ 2 := by
    rintro t rfl h
    nlinarith [sq_nonneg s]
  have q1 := sq_nonneg t₁
  have q2 := sq_nonneg t₂
  have q3 := sq_nonneg t₃
  have q4 := sq_nonneg t₄
  rcases min_choice a₁ (3 / 8 * s) with g1 | g1
  swap; · exact big t₁ (h1.trans g1) (by linarith)
  rcases min_choice a₂ (3 / 8 * s) with g2 | g2
  swap; · exact big t₂ (h2.trans g2) (by linarith)
  rcases min_choice a₃ (3 / 8 * s) with g3 | g3
  swap; · exact big t₃ (h3.trans g3) (by linarith)
  rcases min_choice a₄ (3 / 8 * s) with g4 | g4
  swap; · exact big t₄ (h4.trans g4) (by linarith)
  rw [h1.trans g1, h2.trans g2, h3.trans g3, h4.trans g4] at hA1
  have l1 : A + (3 / 8 * (s * c) - 9 / 64 * s ^ 2) ≤ 2 * s ^ 2 := by
    rw [← hc]
    nlinarith [sq_nonneg (a₁ - 3 / 16 * s), sq_nonneg (a₂ - 3 / 16 * s), sq_nonneg (a₃ - 3 / 16 * s),
      sq_nonneg (a₄ - 3 / 16 * s)]
  have l2 : s * T ≤ s * (2 * c + 2 * e) := mul_le_mul_of_nonneg_left hT hs.le
  have l3 : (U - 2 * (s / 4)) * (V - 2 * (s / 4)) / 2 = U * V / 2 - 7 / 8 * s ^ 2 := by
    have : V = 4 * s - U := by linarith
    rw [this]; ring
  have l4 : A ≤ 9 / 8 * s ^ 2 + s * c + s * e := by
    rw [l3] at hA2
    linarith
  linarith [sq_nonneg s]

/-- The estimate for rectangles in a box of given spans. -/
theorem area_le_of_spans {ι : Type*} [Fintype ι] (R : ι → MarkedRectangle)
    {a b c d x₀ x₁ y₀ y₁ L W C : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hpos : 0 < (b - a) + (d - c))
    (hR : ∀ i, (R i).inner ⊆ dbox a b c d)
    (hx : ∀ i, ∀ z ∈ (R i).inner, (x₀ ≤ z.1 ∧ z.1 ≤ x₁) ∧ y₀ ≤ z.2 ∧ z.2 ≤ y₁)
    (hdis : ∀ i j, i ≠ j → Disjoint (R i).inner (R j).inner)
    (hL : (b - a) + (d - c) ≤ L) (hW : 0 ≤ W) (hC : C = 2 * L + W / 2)
    (hT : ∑ i, (R i).width ≤ 2 * L - 2 * (x₁ - x₀) - 2 * (y₁ - y₀) + W)
    (k1 : 0 ≤ (b + d) / 2 - x₁) (k2 : 0 ≤ x₀ - (a + c) / 2) (k3 : 0 ≤ (b - c) / 2 - y₁)
    (k4 : 0 ≤ y₀ - (a - d) / 2) : ∑ i, (R i).area ≤ 15 / 512 * C ^ 2 := by
  obtain ⟨s, hs⟩ : ∃ s, (b - a) + (d - c) = 4 * s := ⟨((b - a) + (d - c)) / 4, by ring⟩
  have hs0 : 0 < s := by linarith
  have he : 0 ≤ C - 8 * s := by rw [hC]; linarith
  by_cases hUV : 3 / 2 * s ≤ b - a ∧ 3 / 2 * s ≤ d - c
  · have hs8 : 0 ≤ 3 / 8 * s := by linarith
    have hA1 := area_add_corners_le R hs0 hs hUV.1 hUV.2 hR hx hdis
      (min_facts k1 hs8) (min_facts k2 hs8) (min_facts k3 hs8) (min_facts k4 hs8)
    have hA2 := area_le_shell R (k := s / 4) (by linarith) (by linarith [hUV.1])
      (by linarith [hUV.2]) hR hdis
    have h := final_inequality hs0 he hs rfl rfl rfl rfl rfl (hT.trans (by rw [hC]; linarith)) hA1 hA2
    rwa [add_sub_cancel] at h
  · have h1 := area_le_shell R le_rfl (by linarith) (by linarith) hR hdis
    have h2 : (b - a - 2 * 0) * (d - c - 2 * 0) / 2 ≤ 15 / 8 * s ^ 2 := by
      have h3 : d - c = 4 * s - (b - a) := by linarith
      rw [h3]
      rcases not_and_or.1 hUV with h | h
      · rw [not_le] at h
        nlinarith [mul_pos (sub_pos.2 h) hs0]
      · rw [not_le, h3] at h
        nlinarith [mul_pos (sub_pos.2 h) hs0]
    have h4 : (8 * s) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith

end Num

open Num Set in
/-- The upper bound for the area of a packing by its cost. -/
theorem Packing.area_le_mul_cost_sq {n k : ℕ} (Q : Packing n k) :
    Q.area ≤ 15 / 512 * Q.cost ^ 2 := by
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) Q.simple.1
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set K := Q.polygon with hK
  have hmax : ∀ f : Fin n → ℝ, ∃ p, ∀ i, f i ≤ f p := fun f => by
    obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ f hne
    exact ⟨p, fun i => hp i (Finset.mem_univ _)⟩
  have hmin : ∀ f : Fin n → ℝ, ∃ p, ∀ i, f p ≤ f i := fun f => by
    obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ f hne
    exact ⟨p, fun i => hp i (Finset.mem_univ _)⟩
  obtain ⟨u₁, hu₁⟩ := hmax fun i => (K i).1 + (K i).2
  obtain ⟨u₀, hu₀⟩ := hmin fun i => (K i).1 + (K i).2
  obtain ⟨v₁, hv₁⟩ := hmax fun i => (K i).1 - (K i).2
  obtain ⟨v₀, hv₀⟩ := hmin fun i => (K i).1 - (K i).2
  obtain ⟨x₁, hx₁⟩ := hmax fun i => (K i).1
  obtain ⟨x₀, hx₀⟩ := hmin fun i => (K i).1
  obtain ⟨y₁, hy₁⟩ := hmax fun i => (K i).2
  obtain ⟨y₀, hy₀⟩ := hmin fun i => (K i).2
  have hL1 := diagonal_spans_le K u₁ u₀ v₁ v₀
  have hL2 := axial_spans_le K x₁ x₀ y₁ y₀
  have hF1 := sum_free_vertical Q
  have hF2 := sum_free_horizontal Q
  -- the disk lies in the box and in the axis-parallel bounds
  have inner_disk : ∀ i, (Q.rect i).inner ⊆ polygonDisk K := fun i =>
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans (Q.inside i)
  have hbox : ∀ i, (Q.rect i).inner ⊆ dbox ((K u₀).1 + (K u₀).2) ((K u₁).1 + (K u₁).2)
      ((K v₀).1 - (K v₀).2) ((K v₁).1 - (K v₁).2) := by
    intro i z hz
    have hz' := inner_disk i hz
    have g1 := disk_le K (a := 1) (b := 1) (M := (K u₁).1 + (K u₁).2) (by norm_num)
      (fun i => by linarith [hu₁ i]) hz'
    have g2 := disk_le K (a := -1) (b := -1) (M := -((K u₀).1 + (K u₀).2)) (by norm_num)
      (fun i => by linarith [hu₀ i]) hz'
    have g3 := disk_le K (a := 1) (b := -1) (M := (K v₁).1 - (K v₁).2) (by norm_num)
      (fun i => by linarith [hv₁ i]) hz'
    have g4 := disk_le K (a := -1) (b := 1) (M := -((K v₀).1 - (K v₀).2)) (by norm_num)
      (fun i => by linarith [hv₀ i]) hz'
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have haxis : ∀ i, ∀ z ∈ (Q.rect i).inner, ((K x₀).1 ≤ z.1 ∧ z.1 ≤ (K x₁).1) ∧
      (K y₀).2 ≤ z.2 ∧ z.2 ≤ (K y₁).2 := by
    intro i z hz
    have hz' := inner_disk i hz
    have g1 := disk_le K (a := 1) (b := 0) (M := (K x₁).1) (by norm_num)
      (fun i => by linarith [hx₁ i]) hz'
    have g2 := disk_le K (a := -1) (b := 0) (M := -(K x₀).1) (by norm_num)
      (fun i => by linarith [hx₀ i]) hz'
    have g3 := disk_le K (a := 0) (b := 1) (M := (K y₁).2) (by norm_num)
      (fun i => by linarith [hy₁ i]) hz'
    have g4 := disk_le K (a := 0) (b := -1) (M := -(K y₀).2) (by norm_num)
      (fun i => by linarith [hy₀ i]) hz'
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  -- the sum of all widths
  have hT : ∑ i, (Q.rect i).width =
      (∑ i, (if (Q.rect i).free = true ∧ (Q.rect i).vertical = true then
        (Q.rect i).x₁ - (Q.rect i).x₀ else 0) +
      ∑ i, (if (Q.rect i).free = true ∧ ¬ (Q.rect i).vertical = true then
        (Q.rect i).y₁ - (Q.rect i).y₀ else 0)) + Q.paidWidth := by
    rw [Packing.paidWidth, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold MarkedRectangle.width
    by_cases hf : (Q.rect i).free = true <;> by_cases hv : (Q.rect i).vertical = true <;> simp [hf, hv]
  -- the box is not a point
  have hpos : 0 < ((K u₁).1 + (K u₁).2 - ((K u₀).1 + (K u₀).2)) +
      ((K v₁).1 - (K v₁).2 - ((K v₀).1 - (K v₀).2)) := by
    by_contra h0
    have g1 := hu₀ u₁
    have g2 := hv₀ v₁
    have i1 := hu₀ ⟨0, hn⟩
    have i2 := hu₁ ⟨0, hn⟩
    have i3 := hv₀ ⟨0, hn⟩
    have i4 := hv₁ ⟨0, hn⟩
    have j1 := hu₀ (finRotate n ⟨0, hn⟩)
    have j2 := hu₁ (finRotate n ⟨0, hn⟩)
    have j3 := hv₀ (finRotate n ⟨0, hn⟩)
    have j4 := hv₁ (finRotate n ⟨0, hn⟩)
    refine Q.simple.2.1 ⟨0, hn⟩ (Prod.ext ?_ ?_) <;> linarith
  refine area_le_of_spans Q.rect (hu₀ u₁) (hv₀ v₁) hpos hbox haxis Q.disjoint hL1 Q.paidWidth_nonneg rfl
    (by rw [hT]; linarith) ?_ ?_ ?_ ?_
  · linarith [hu₁ x₁, hv₁ x₁]
  · linarith [hu₀ x₀, hv₀ x₀]
  · linarith [hu₁ y₁, hv₀ y₁]
  · linarith [hu₀ y₀, hv₁ y₀]

end SquareRootLimitPolyominoSitePerimeter
