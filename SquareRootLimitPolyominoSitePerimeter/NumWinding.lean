/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.NumSector

/-!
# The winding number of a polygon with real vertices

The winding number is an explicit finite sum of conditions on the coordinates. It is locally constant off the
boundary, zero above the polygon, and it changes by one across a side.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter.Num

open Set Metric Filter Topology

/-- The signed crossing of the directed side from `a` to `b` with the horizontal ray from `q` to the right:
`1` for a crossing upwards, `-1` for a crossing downwards and `0` for none. The lower end of a side counts as
a point of the side and the upper end does not. -/
noncomputable def edgeWind (a b q : ℝ × ℝ) : ℤ :=
  if a.2 ≤ q.2 ∧ q.2 < b.2 ∧ 0 < (b.1 - a.1) * (q.2 - a.2) - (b.2 - a.2) * (q.1 - a.1) then 1
  else if b.2 ≤ q.2 ∧ q.2 < a.2 ∧ (b.1 - a.1) * (q.2 - a.2) - (b.2 - a.2) * (q.1 - a.1) < 0 then -1
  else 0

/-- The winding number of the polygon about `q`: the sum of the signed crossings of its sides. -/
noncomputable def winding {n : ℕ} (K : Polygon (ℝ × ℝ) n) (q : ℝ × ℝ) : ℤ :=
  ∑ i, edgeWind (K i) (K (finRotate n i)) q

/-- The change of the crossing of a side near a point `p` that is caused by its end `a`. It occurs when `a`
lies on the ray from `p`, and the next side compensates it. -/
noncomputable def endJump (a p q : ℝ × ℝ) : ℤ :=
  if a.2 = p.2 ∧ p.1 < a.1 ∧ q.2 < a.2 then -1 else 0

theorem mem_segment_of_cross {a b p : ℝ × ℝ} (h1 : a.2 ≤ p.2) (h2 : p.2 ≤ b.2) (h3 : a.2 < b.2)
    (h : (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1) = 0) : p ∈ segment ℝ a b := by
  have h0 : 0 < b.2 - a.2 := sub_pos.2 h3
  rw [segment_eq_image']
  refine ⟨(p.2 - a.2) / (b.2 - a.2), ⟨div_nonneg (by linarith) h0.le,
    (div_le_one h0).2 (by linarith)⟩, Prod.ext ?_ ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    field_simp
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    field_simp
    ring

theorem edgeWind_near {a b p : ℝ × ℝ} (hp : p ∉ segment ℝ a b) :
    ∀ᶠ q in 𝓝 p, edgeWind a b q = edgeWind a b p + endJump a p q - endJump b p q := by
  set f : ℝ × ℝ → ℝ := fun q => (b.1 - a.1) * (q.2 - a.2) - (b.2 - a.2) * (q.1 - a.1) with hf
  have hfc : Continuous f := by fun_prop
  have c2 : Continuous fun q : ℝ × ℝ => q.2 := continuous_snd
  have E1 : ∀ c : ℝ, ∀ᶠ q : ℝ × ℝ in 𝓝 p, c < p.2 → c < q.2 := fun c => by
    by_cases h : c < p.2
    · filter_upwards [c2.tendsto p |>.eventually (lt_mem_nhds h)] with q hq _ using hq
    · exact Eventually.of_forall fun q h' => absurd h' h
  have E2 : ∀ c : ℝ, ∀ᶠ q : ℝ × ℝ in 𝓝 p, p.2 < c → q.2 < c := fun c => by
    by_cases h : p.2 < c
    · filter_upwards [c2.tendsto p |>.eventually (gt_mem_nhds h)] with q hq _ using hq
    · exact Eventually.of_forall fun q h' => absurd h' h
  have E3 : ∀ᶠ q in 𝓝 p, 0 < f p → 0 < f q := by
    by_cases h : 0 < f p
    · filter_upwards [hfc.tendsto p |>.eventually (lt_mem_nhds h)] with q hq _ using hq
    · exact Eventually.of_forall fun q h' => absurd h' h
  have E4 : ∀ᶠ q in 𝓝 p, f p < 0 → f q < 0 := by
    by_cases h : f p < 0
    · filter_upwards [hfc.tendsto p |>.eventually (gt_mem_nhds h)] with q hq _ using hq
    · exact Eventually.of_forall fun q h' => absurd h' h
  have hup : a.2 ≤ p.2 → p.2 ≤ b.2 → a.2 < b.2 → f p ≠ 0 := fun h1 h2 h3 h =>
    hp (mem_segment_of_cross h1 h2 h3 h)
  have hdn : b.2 ≤ p.2 → p.2 ≤ a.2 → b.2 < a.2 → f p ≠ 0 := fun h1 h2 h3 h => by
    rw [segment_symm] at hp
    refine hp (mem_segment_of_cross h1 h2 h3 ?_)
    simp only [hf] at h
    linarith
  have fa : a.2 = p.2 → f p = (b.2 - a.2) * (a.1 - p.1) := fun h => by
    simp only [hf, h]; ring
  have fb : b.2 = p.2 → f p = (b.2 - a.2) * (b.1 - p.1) := fun h => by
    simp only [hf, ← h]; ring
  filter_upwards [E1 a.2, E1 b.2, E2 a.2, E2 b.2, E3, E4] with q a1 b1 a2 b2 h3 h4
  show (if a.2 ≤ q.2 ∧ q.2 < b.2 ∧ 0 < f q then (1 : ℤ)
    else if b.2 ≤ q.2 ∧ q.2 < a.2 ∧ f q < 0 then -1 else 0) =
    (if a.2 ≤ p.2 ∧ p.2 < b.2 ∧ 0 < f p then (1 : ℤ)
      else if b.2 ≤ p.2 ∧ p.2 < a.2 ∧ f p < 0 then -1 else 0) + _ - _
  unfold endJump
  rcases lt_trichotomy a.2 p.2 with ha | ha | ha <;> rcases lt_trichotomy b.2 p.2 with hb | hb | hb
  · have := a1 ha; have := b1 hb
    simp [ha.ne, hb.ne, not_lt.2 ha.le, not_lt.2 hb.le, not_lt.2 (a1 ha).le, not_lt.2 (b1 hb).le]
  · -- `b` at the height of `p`, `a` below
    have h5 := a1 ha
    have h6 := hup ha.le hb.ge (hb ▸ ha)
    have h7 := fb hb
    rcases lt_or_gt_of_ne h6 with h | h
    · have h8 := h4 h
      have h9 : ¬ p.1 < b.1 := fun h' => by nlinarith
      simp [ha.ne, not_lt.2 ha.le, not_lt.2 h5.le, not_lt.2 h8.le, h9, not_lt.2 h.le]
    · have h8 := h3 h
      have h9 : p.1 < b.1 := by by_contra h'; nlinarith
      by_cases h10 : q.2 < b.2 <;>
      simp [ha.ne, ha.le, not_lt.2 ha.le, h5.le, not_lt.2 h5.le, h8, h9, h, hb, hb ▸ h10]
  · have h5 := a1 ha
    have h6 := b2 hb
    have h7 := hup ha.le hb.le (ha.trans hb)
    rcases lt_or_gt_of_ne h7 with h | h
    · simp [ha.ne, hb.ne', not_lt.2 ha.le, not_lt.2 h5.le, not_lt.2 (h4 h).le, not_lt.2 h.le]
    · simp [ha.ne, hb.ne', ha.le, h5.le, h, h3 h, hb, h6]
  · have h5 := b1 hb
    have h6 := hdn hb.le ha.ge (ha ▸ hb)
    have h7 := fa ha
    rcases lt_or_gt_of_ne h6 with h | h
    · have h8 := h4 h
      have h9 : p.1 < a.1 := by by_contra h'; nlinarith
      by_cases h10 : q.2 < a.2 <;>
      simp [hb.ne, hb.le, not_lt.2 hb.le, h5.le, not_lt.2 h5.le, h8, not_lt.2 h8.le, h9, h,
        ha, ha ▸ h10]
    · have h8 := h3 h
      have h9 : ¬ p.1 < a.1 := fun h' => by nlinarith
      simp [hb.ne, not_lt.2 hb.le, not_lt.2 h5.le, not_lt.2 h8.le, h9, not_lt.2 h.le]
  · -- a horizontal side on the line through `p`
    have hab : p.1 < a.1 ↔ p.1 < b.1 := by
      by_contra hcon
      apply hp
      have h2 : a.2 = b.2 := ha.trans hb.symm
      rw [show a = (a.1, a.2) from rfl, show b = (b.1, a.2) from Prod.ext rfl h2.symm,
        ← Prod.image_mk_segment_left, segment_eq_uIcc]
      refine ⟨p.1, ?_, Prod.ext rfl ha⟩
      rw [mem_uIcc]
      by_contra h3
      push Not at h3 hcon
      rcases hcon with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact absurd h (not_lt.2 (h3.2 h').le)
      · exact absurd h' (not_lt.2 (h3.1 h).le)
    by_cases h5 : q.2 < p.2 <;> simp [ha, hb, hab, h5, not_le.2, not_lt.1]
  · have h5 := b2 hb
    have h6 := hup ha.le hb.le (ha ▸ hb)
    have h7 := fa ha
    rcases lt_or_gt_of_ne h6 with h | h
    · have h8 := h4 h
      have h9 : ¬ p.1 < a.1 := fun h' => by nlinarith
      simp [hb.ne', not_le.2 hb, not_le.2 h5, not_lt.2 h8.le, h9, not_lt.2 h.le]
    · have h8 := h3 h
      have h9 : p.1 < a.1 := by by_contra h'; nlinarith
      by_cases h10 : q.2 < p.2
      · simp [hb.ne', not_le.2 h5, h8, h9, h, ha, h10, hb]
      · simp [hb.ne', h8, h9, h, ha, h10, hb, h5, not_lt.1 h10]
  · have h5 := a2 ha
    have h6 := b1 hb
    have h7 := hdn hb.le ha.le (hb.trans ha)
    rcases lt_or_gt_of_ne h7 with h | h
    · simp [ha.ne', hb.ne, not_le.2 ha, not_le.2 h5, hb.le, h6.le, ha, h5, h, h4 h]
    · simp [ha.ne', hb.ne, not_le.2 ha, not_le.2 h5, not_lt.2 h.le, not_lt.2 (h3 h).le]
  · have h5 := a2 ha
    have h6 := hdn hb.le ha.le (hb ▸ ha)
    have h7 := fb hb
    rcases lt_or_gt_of_ne h6 with h | h
    · have h8 := h4 h
      have h9 : p.1 < b.1 := by by_contra h'; nlinarith
      by_cases h10 : q.2 < p.2
      · simp [ha.ne', not_le.2 ha, not_le.2 h5, h8, h9, h, hb, h10, ha]
      · simp [ha.ne', not_le.2 ha, not_le.2 h5, h8, h9, h, hb, h10, ha, h5, not_lt.1 h10]
    · have h8 := h3 h
      have h9 : ¬ p.1 < b.1 := fun h' => by nlinarith
      simp [ha.ne', not_le.2 ha, not_le.2 h5, not_lt.2 h8.le, h9, not_lt.2 h.le]
  · simp [ha.ne', hb.ne', not_le.2 ha, not_le.2 hb, not_le.2 (a2 ha), not_le.2 (b2 hb)]

theorem sum_endJump {n : ℕ} (K : Polygon (ℝ × ℝ) n) (p q : ℝ × ℝ) :
    ∑ i, endJump (K (finRotate n i)) p q = ∑ i, endJump (K i) p q :=
  Equiv.sum_comp (finRotate n) fun i => endJump (K i) p q

/-- Summation of the local formula over all sides but one, for the jump across that side. -/
theorem winding_near {n : ℕ} (K : Polygon (ℝ × ℝ) n) (i : Fin n) {p : ℝ × ℝ}
    (h : ∀ j, j ≠ i → p ∉ K.edgeSet ℝ j) : ∃ c : ℤ, ∀ᶠ q in 𝓝 p, winding K q =
      c + edgeWind (K i) (K (finRotate n i)) q - endJump (K i) p q + endJump (K (finRotate n i)) p q := by
  refine ⟨∑ j ∈ Finset.univ.erase i, edgeWind (K j) (K (finRotate n j)) p, ?_⟩
  have h1 : ∀ᶠ q in 𝓝 p, ∀ j, j ≠ i → edgeWind (K j) (K (finRotate n j)) q =
      edgeWind (K j) (K (finRotate n j)) p + endJump (K j) p q - endJump (K (finRotate n j)) p q := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun q h' => absurd hj h'
    · have h2 := h j hj
      rw [Polygon.edgeSet, affineSegment_eq_segment] at h2
      filter_upwards [edgeWind_near h2] with q hq _ using hq
  filter_upwards [h1] with q hq
  have h3 := sum_endJump K p q
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    at h3
  rw [winding, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Finset.sum_congr rfl fun j hj => hq j (Finset.ne_of_mem_erase hj), Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  linarith

theorem winding_locallyConstant {n : ℕ} (K : Polygon (ℝ × ℝ) n) {p : ℝ × ℝ}
    (h : p ∉ K.boundary ℝ) : ∀ᶠ q in 𝓝 p, winding K q = winding K p := by
  have h1 : ∀ᶠ q in 𝓝 p, ∀ j, edgeWind (K j) (K (finRotate n j)) q =
      edgeWind (K j) (K (finRotate n j)) p + endJump (K j) p q - endJump (K (finRotate n j)) p q := by
    rw [eventually_all]
    intro j
    have h2 : p ∉ K.edgeSet ℝ j := fun h' => h (mem_iUnion.2 ⟨j, h'⟩)
    rw [Polygon.edgeSet, affineSegment_eq_segment] at h2
    exact edgeWind_near h2
  filter_upwards [h1] with q hq
  rw [winding, Finset.sum_congr rfl fun j _ => hq j, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_endJump, winding]
  ring

theorem winding_const {n : ℕ} (K : Polygon (ℝ × ℝ) n) {s : Set (ℝ × ℝ)} (hs : IsPreconnected s)
    (hK : s ⊆ (K.boundary ℝ)ᶜ) {x y : ℝ × ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    winding K x = winding K y := by
  refine hs.constant (f := winding K) (fun p hp => ?_) hx hy
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, nhds_discrete ℤ, tendsto_pure]
  exact winding_locallyConstant K (hK hp)

theorem winding_above {n : ℕ} (K : Polygon (ℝ × ℝ) n) {q : ℝ × ℝ} (h : ∀ i, (K i).2 ≤ q.2) :
    winding K q = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [edgeWind, ite_eq_right fun h' => absurd h'.2.1 (not_lt.2 (h _)),
    ite_eq_right fun h' => absurd h'.2.1 (not_lt.2 (h _))]

/-- The jump across a side, needed to tell the two components apart. -/
theorem winding_jump {n : ℕ} (K : Polygon (ℝ × ℝ) n) (i : Fin n) (hi : K i ≠ K (finRotate n i))
    {p : ℝ × ℝ} (hpm : p = (1 / 2 : ℝ) • (K i + K (finRotate n i)))
    (h : ∀ j, j ≠ i → p ∉ K.edgeSet ℝ j) {N : Set (ℝ × ℝ)} (hN : N ∈ 𝓝 p) :
    ∃ q ∈ N, ∃ q' ∈ N, q ∉ K.boundary ℝ ∧ q' ∉ K.boundary ℝ ∧ |winding K q - winding K q'| = 1 := by
  obtain ⟨c, hc⟩ := winding_near K i h
  set a := K i with ha
  set b := K (finRotate n i) with hb
  have hoff : ∀ᶠ q in 𝓝 p, ∀ j, j ≠ i → q ∉ K.edgeSet ℝ j := by
    rw [eventually_all]
    intro j
    by_cases hj : j = i
    · exact Eventually.of_forall fun q h' => absurd hj h'
    · have hcl : IsClosed (K.edgeSet ℝ j) := by
        rw [Polygon.edgeSet, affineSegment_eq_segment, segment_eq_image_lineMap]
        exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds (h j hj)] with q hq _ using hq
  have hline : ∀ q ∈ K.edgeSet ℝ i,
      (b.1 - a.1) * (q.2 - a.2) - (b.2 - a.2) * (q.1 - a.1) = 0 := by
    intro q hq
    rw [Polygon.edgeSet, affineSegment_eq_segment, segment_eq_image'] at hq
    obtain ⟨t, -, rfl⟩ := hq
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
      smul_eq_mul, ← ha, ← hb]
    ring
  have hall := (hc.and hoff).and hN
  have hbd : ∀ q, (∀ j, j ≠ i → q ∉ K.edgeSet ℝ j) →
      (b.1 - a.1) * (q.2 - a.2) - (b.2 - a.2) * (q.1 - a.1) ≠ 0 → q ∉ K.boundary ℝ := by
    intro q h1 h2 h3
    obtain ⟨j, hj⟩ := mem_iUnion.1 h3
    by_cases hji : j = i
    · subst hji; exact h2 (hline q hj)
    · exact h1 j hji hj
  have hp1 : p.1 = (a.1 + b.1) / 2 := by
    rw [hpm]; simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; ring
  have hp2 : p.2 = (a.2 + b.2) / 2 := by
    rw [hpm]; simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; ring
  by_cases h2 : a.2 = b.2
  · have h1 : a.1 ≠ b.1 := fun h1 => hi (Prod.ext h1 h2)
    obtain ⟨e, he, hq⟩ : ∃ e : ℝ, 0 < e ∧ p + e • ((0, 1) : ℝ × ℝ) ∈ {q | (( _ ∧ _) ∧ _)} := by
      obtain ⟨e, h3, h4⟩ := ((tendsto_dir p (0, 1)).eventually hall |>.and self_mem_nhdsWithin).exists
      exact ⟨e, h4, h3⟩
    obtain ⟨e', he', hq'⟩ : ∃ e : ℝ, 0 < e ∧ p + e • ((0, -1) : ℝ × ℝ) ∈ {q | ((_ ∧ _) ∧ _)} := by
      obtain ⟨e, h3, h4⟩ := ((tendsto_dir p (0, -1)).eventually hall |>.and self_mem_nhdsWithin).exists
      exact ⟨e, h4, h3⟩
    obtain ⟨⟨w1, o1⟩, n1⟩ := hq
    obtain ⟨⟨w2, o2⟩, n2⟩ := hq'
    have x1 : (p + e • ((0, 1) : ℝ × ℝ)).2 = p.2 + e := by simp
    have x2 : (p + e' • ((0, -1) : ℝ × ℝ)).2 = p.2 - e' := by simp [sub_eq_add_neg]
    have h1' : b.1 - a.1 ≠ 0 := fun h => h1 (by linarith)
    refine ⟨_, n1, _, n2, hbd _ o1 ?_, hbd _ o2 ?_, ?_⟩
    · rw [x1, hp2, h2, sub_self, zero_mul, sub_zero]
      exact mul_ne_zero h1' (by linarith)
    · rw [x2, hp2, h2, sub_self, zero_mul, sub_zero]
      exact mul_ne_zero h1' (by linarith)
    · have ew : ∀ q, edgeWind a b q = 0 := fun q => by
        rw [edgeWind, ite_eq_right, ite_eq_right]
        · rintro ⟨h3, h4, -⟩; linarith
        · rintro ⟨h3, h4, -⟩; linarith
      have ha2 : a.2 = p.2 := by linarith
      have hb2 : b.2 = p.2 := by linarith
      rw [w1, w2, ew, ew]
      simp only [endJump, x1, x2, ha2, hb2, true_and, show ¬ p.2 + e < p.2 by linarith,
        show p.2 - e' < p.2 by linarith, and_false, and_true, ite_false]
      rcases lt_or_gt_of_ne h1 with h3 | h3
      · rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]; ring_nf; norm_num
      · rw [ite_eq_left (by linarith), ite_eq_right (by linarith)]; ring_nf; norm_num
  · obtain ⟨e, he, hq⟩ : ∃ e : ℝ, 0 < e ∧ p + e • ((1, 0) : ℝ × ℝ) ∈ {q | ((_ ∧ _) ∧ _)} := by
      obtain ⟨e, h3, h4⟩ := ((tendsto_dir p (1, 0)).eventually hall |>.and self_mem_nhdsWithin).exists
      exact ⟨e, h4, h3⟩
    obtain ⟨e', he', hq'⟩ : ∃ e : ℝ, 0 < e ∧ p + e • ((-1, 0) : ℝ × ℝ) ∈ {q | ((_ ∧ _) ∧ _)} := by
      obtain ⟨e, h3, h4⟩ := ((tendsto_dir p (-1, 0)).eventually hall |>.and self_mem_nhdsWithin).exists
      exact ⟨e, h4, h3⟩
    obtain ⟨⟨w1, o1⟩, n1⟩ := hq
    obtain ⟨⟨w2, o2⟩, n2⟩ := hq'
    have x1 : (p + e • ((1, 0) : ℝ × ℝ)).2 = p.2 := by simp
    have x2 : (p + e' • ((-1, 0) : ℝ × ℝ)).2 = p.2 := by simp
    have y1 : (p + e • ((1, 0) : ℝ × ℝ)).1 = p.1 + e := by simp
    have y2 : (p + e' • ((-1, 0) : ℝ × ℝ)).1 = p.1 - e' := by simp [sub_eq_add_neg]
    have c1 : (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 + e - a.1) = - ((b.2 - a.2) * e) := by
      rw [hp1, hp2]; ring
    have c2 : (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - e' - a.1) = (b.2 - a.2) * e' := by
      rw [hp1, hp2]; ring
    have h2' : b.2 - a.2 ≠ 0 := fun h => h2 (by linarith)
    refine ⟨_, n1, _, n2, hbd _ o1 ?_, hbd _ o2 ?_, ?_⟩
    · rw [x1, y1, c1]; exact neg_ne_zero.2 (mul_ne_zero h2' he.ne')
    · rw [x2, y2, c2]; exact mul_ne_zero h2' he'.ne'
    · have ha2 : a.2 ≠ p.2 := fun h => h2 (by linarith)
      have hb2 : b.2 ≠ p.2 := fun h => h2 (by linarith)
      rw [w1, w2]
      simp only [endJump, ha2, hb2, false_and, ite_false, edgeWind, x1, x2, y1, y2, c1, c2]
      rcases lt_or_gt_of_ne h2 with h3 | h3
      · have h4 : 0 < (b.2 - a.2) * e := mul_pos (by linarith) he
        have h5 : 0 < (b.2 - a.2) * e' := mul_pos (by linarith) he'
        rw [ite_eq_right (by rintro ⟨-, -, h⟩; linarith), ite_eq_right (by rintro ⟨h, -, -⟩; linarith),
          ite_eq_left ⟨by linarith, by linarith, h5⟩]
        ring_nf; norm_num
      · have h4 : (b.2 - a.2) * e < 0 := mul_neg_of_neg_of_pos (by linarith) he
        have h5 : (b.2 - a.2) * e' < 0 := mul_neg_of_neg_of_pos (by linarith) he'
        rw [ite_eq_right (by rintro ⟨h, -, -⟩; linarith), ite_eq_right (by rintro ⟨-, -, h⟩; linarith),
          ite_eq_right (by rintro ⟨h, -, -⟩; linarith), ite_eq_left ⟨by linarith, by linarith, h5⟩]
        ring_nf; norm_num

end SquareRootLimitPolyominoSitePerimeter.Num
