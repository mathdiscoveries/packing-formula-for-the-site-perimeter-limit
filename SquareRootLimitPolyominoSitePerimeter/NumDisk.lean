/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.NumWinding

/-!
# The disk of a simple polygon

The complement of the boundary of a simple polygon has two components, a bounded and an unbounded one, and
each of them touches every point of the boundary. The winding number is `0` on the unbounded component and `1`
or `-1` on the bounded one, so it decides membership in the closed disk.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter.Num

open Set Metric Filter Topology

variable {n : ℕ} {K : Polygon (ℝ × ℝ) n}

theorem edgeSet_eq (K : Polygon (ℝ × ℝ) n) (i : Fin n) :
    K.edgeSet ℝ i = segment ℝ (K i) (K (finRotate n i)) := by
  rw [Polygon.edgeSet, affineSegment_eq_segment]

theorem isCompact_edgeSet (K : Polygon (ℝ × ℝ) n) (i : Fin n) : IsCompact (K.edgeSet ℝ i) := by
  rw [edgeSet_eq, segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

theorem isCompact_boundary (K : Polygon (ℝ × ℝ) n) : IsCompact (K.boundary ℝ) :=
  isCompact_iUnion fun i => isCompact_edgeSet K i

theorem left_mem_edgeSet (K : Polygon (ℝ × ℝ) n) (i : Fin n) : K i ∈ K.edgeSet ℝ i := by
  rw [edgeSet_eq]; exact left_mem_segment _ _ _

theorem right_mem_edgeSet (K : Polygon (ℝ × ℝ) n) (i : Fin n) :
    K (finRotate n i) ∈ K.edgeSet ℝ i := by
  rw [edgeSet_eq]; exact right_mem_segment _ _ _

theorem isPreconnected_boundary (K : Polygon (ℝ × ℝ) n) : IsPreconnected (K.boundary ℝ) := by
  rcases n with _ | m
  · rw [Polygon.boundary, iUnion_of_empty]; exact isPreconnected_empty
  have hstep : ∀ j : ℕ, ((K.edgeSet ℝ (Fin.ofNat (m + 1) j)) ∩
      K.edgeSet ℝ (Fin.ofNat (m + 1) (j + 1))).Nonempty := by
    intro j
    have h : Fin.ofNat (m + 1) (j + 1) = finRotate (m + 1) (Fin.ofNat (m + 1) j) := by
      rw [finRotate_apply]
      ext
      simp [Fin.val_add]
    rw [h]
    exact ⟨_, right_mem_edgeSet K _, left_mem_edgeSet K _⟩
  have h1 := IsPreconnected.iUnion_of_chain (s := fun j : ℕ => K.edgeSet ℝ (Fin.ofNat (m + 1) j))
    (fun j => by rw [edgeSet_eq]; exact (convex_segment _ _).isPreconnected) hstep
  convert h1 using 1
  refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun j => subset_iUnion _ _)
  refine subset_iUnion_of_subset (i : ℕ) ?_
  simp

/-- The use of simplicity in the local description of the boundary. -/
theorem edge_unique (h : IsSimplePolygon K) {i j : Fin n} {p : ℝ × ℝ} (hi : p ∈ K.edgeSet ℝ i)
    (hj : p ∈ K.edgeSet ℝ j) (hij : j ≠ i) :
    (j = finRotate n i ∧ p = K (finRotate n i)) ∨ (i = finRotate n j ∧ p = K i) := by
  by_cases h1 : j = finRotate n i
  · subst h1
    exact Or.inl ⟨rfl, (h.2.2.1 i).subset ⟨hi, hj⟩⟩
  by_cases h2 : i = finRotate n j
  · refine Or.inr ⟨h2, ?_⟩
    rw [h2] at hi ⊢
    exact (h.2.2.1 j).subset ⟨hj, hi⟩
  · exact absurd hj (disjoint_left.1 (h.2.2.2 i j hij h1 h2) hi)

theorem ray_mem_segment {p q x : ℝ × ℝ} {r : ℝ} (hr : r ≤ ‖q - p‖) (hx : x ∈ ball p r) :
    x ∈ segment ℝ p q ↔ ∃ t : ℝ, 0 ≤ t ∧ x = p + t • (q - p) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht.1, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht] at hx
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (q - p)]

theorem apart_of_inter {p a b : ℝ × ℝ} (ha : a ≠ p) (hb : b ≠ p)
    (h : segment ℝ p a ∩ segment ℝ p b ⊆ {p}) : Apart (a - p) (b - p) := by
  by_cases hc : cross (a - p) (b - p) = 0
  · right
    have ha' : a - p ≠ 0 := sub_ne_zero.2 ha
    have hb' : b - p ≠ 0 := sub_ne_zero.2 hb
    obtain ⟨c, hcb⟩ := eq_smul_of_cross ha' hc
    refine ⟨ha', -c, ?_, by rw [neg_neg]; exact hcb⟩
    by_contra hneg
    have hc0 : 0 < c := by
      rcases lt_trichotomy c 0 with h' | h' | h'
      · exact absurd (by linarith) hneg
      · rw [h', zero_smul] at hcb; exact absurd hcb hb'
      · exact h'
    rcases le_total c 1 with h1 | h1
    · have : b ∈ segment ℝ p a ∩ segment ℝ p b := by
        refine ⟨?_, right_mem_segment _ _ _⟩
        rw [segment_eq_image']
        exact ⟨c, ⟨hc0.le, h1⟩, by simp only [← hcb]; abel⟩
      exact hb (h this)
    · have : a ∈ segment ℝ p a ∩ segment ℝ p b := by
        refine ⟨right_mem_segment _ _ _, ?_⟩
        rw [segment_eq_image']
        refine ⟨c⁻¹, ⟨(inv_pos.2 hc0).le, inv_le_one_of_one_le₀ h1⟩, ?_⟩
        simp only [hcb, smul_smul, inv_mul_cancel₀ hc0.ne', one_smul]
        abel
      exact ha (h this)
  · exact Or.inl hc

theorem exists_ball_off (K : Polygon (ℝ × ℝ) n) (p : ℝ × ℝ) :
    ∃ r > 0, ∀ j, p ∉ K.edgeSet ℝ j → ∀ x ∈ ball p r, x ∉ K.edgeSet ℝ j := by
  have h : ∀ᶠ x in 𝓝 p, ∀ j, p ∉ K.edgeSet ℝ j → x ∉ K.edgeSet ℝ j := by
    rw [eventually_all]
    intro j
    by_cases hj : p ∈ K.edgeSet ℝ j
    · exact Eventually.of_forall fun x h => absurd hj h
    · filter_upwards [(isCompact_edgeSet K j).isClosed.isOpen_compl.mem_nhds hj] with x hx _ using hx
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 h
  exact ⟨r, hr, fun j hj x hx => h1 x hx j hj⟩

theorem boundary_near (h : IsSimplePolygon K) {p : ℝ × ℝ} (hp : p ∈ K.boundary ℝ) :
    ∃ r > 0, ∃ u v, Apart u v ∧ ∀ x ∈ ball p r, x ∈ K.boundary ℝ ↔ x ∈ rays p u v := by
  obtain ⟨r, hr, hoff⟩ := exists_ball_off K p
  by_cases hv : ∃ k, p = K k
  · obtain ⟨k, hk⟩ := hv
    obtain ⟨i, rfl⟩ := (finRotate n).surjective k
    set m := finRotate n i with hm
    have hpi : p ∈ K.edgeSet ℝ i := hk ▸ right_mem_edgeSet K i
    have hpm : p ∈ K.edgeSet ℝ m := hk ▸ left_mem_edgeSet K m
    have ha : K i ≠ p := hk ▸ h.2.1 i
    have hb : K (finRotate n m) ≠ p := hk ▸ (h.2.1 m).symm
    have hei : K.edgeSet ℝ i = segment ℝ p (K i) := by rw [edgeSet_eq, segment_symm, hk]
    have hem : K.edgeSet ℝ m = segment ℝ p (K (finRotate n m)) := by rw [edgeSet_eq, hk]
    have hapart : Apart (K i - p) (K (finRotate n m) - p) := by
      refine apart_of_inter ha hb ?_
      rw [← hei, ← hem, h.2.2.1 i, ← hk]
    have honly : ∀ j, p ∈ K.edgeSet ℝ j → j = i ∨ j = m := by
      intro j hj
      by_contra hcon
      push Not at hcon
      rcases edge_unique h hpi hj hcon.1 with h1 | h1
      · exact hcon.2 h1.1
      · exact ha h1.2.symm
    refine ⟨min r (min ‖K i - p‖ ‖K (finRotate n m) - p‖), ?_, _, _, hapart, fun x hx => ?_⟩
    · exact lt_min hr (lt_min (norm_pos_iff.2 (sub_ne_zero.2 ha)) (norm_pos_iff.2 (sub_ne_zero.2 hb)))
    have hxr : x ∈ ball p r := ball_subset_ball (min_le_left _ _) hx
    have h1 := ray_mem_segment ((min_le_right r _).trans (min_le_left _ _)) hx
    have h2 := ray_mem_segment ((min_le_right r _).trans (min_le_right _ _)) hx
    rw [← hei] at h1
    rw [← hem] at h2
    constructor
    · intro hxK
      obtain ⟨j, hj⟩ := mem_iUnion.1 hxK
      have hpj : p ∈ K.edgeSet ℝ j := by
        by_contra hcon; exact hoff j hcon x hxr hj
      rcases honly j hpj with rfl | rfl
      · obtain ⟨t, ht, e⟩ := h1.1 hj; exact ⟨t, ht, Or.inl e⟩
      · obtain ⟨t, ht, e⟩ := h2.1 hj; exact ⟨t, ht, Or.inr e⟩
    · rintro ⟨t, ht, e | e⟩
      · exact mem_iUnion.2 ⟨i, h1.2 ⟨t, ht, e⟩⟩
      · exact mem_iUnion.2 ⟨m, h2.2 ⟨t, ht, e⟩⟩
  · push Not at hv
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    have honly : ∀ j, p ∈ K.edgeSet ℝ j → j = i := by
      intro j hj
      by_contra hcon
      rcases edge_unique h hi hj hcon with h1 | h1
      · exact hv _ h1.2
      · exact hv _ h1.2
    set a := K i with ha
    set b := K (finRotate n i) with hb
    have hi' := hi
    rw [edgeSet_eq, segment_eq_image'] at hi'
    obtain ⟨t, ⟨ht0, ht1⟩, hpt⟩ := hi'
    have hpt : a + t • (b - a) = p := hpt
    have hpa : a ≠ p := (hv i).symm
    have hpb : b ≠ p := (hv _).symm
    have ht0' : 0 < t := by
      refine lt_of_le_of_ne ht0 fun h0 => hpa ?_
      rw [← hpt, ← h0, zero_smul, add_zero]
    have ht1' : t < 1 := by
      refine lt_of_le_of_ne ht1 fun h0 => hpb ?_
      rw [← hpt, h0, one_smul]; abel
    have ea : a - p = (-t) • (b - a) := by rw [← hpt]; module
    have eb : b - p = (1 - t) • (b - a) := by rw [← hpt]; module
    have hseg1 : segment ℝ p a ⊆ K.edgeSet ℝ i := by
      rw [edgeSet_eq] at hi ⊢
      exact (convex_segment _ _).segment_subset hi (left_mem_segment _ _ _)
    have hseg2 : segment ℝ p b ⊆ K.edgeSet ℝ i := by
      rw [edgeSet_eq] at hi ⊢
      exact (convex_segment _ _).segment_subset hi (right_mem_segment _ _ _)
    refine ⟨min r (min ‖a - p‖ ‖b - p‖), ?_, a - p, b - p,
      Or.inr ⟨sub_ne_zero.2 hpa, (1 - t) / t, div_pos (by linarith) ht0', ?_⟩, fun x hx => ?_⟩
    · exact lt_min hr (lt_min (norm_pos_iff.2 (sub_ne_zero.2 hpa)) (norm_pos_iff.2 (sub_ne_zero.2 hpb)))
    · rw [ea, eb, smul_smul]; congr 1; field_simp
    have hxr : x ∈ ball p r := ball_subset_ball (min_le_left _ _) hx
    have h1 := ray_mem_segment ((min_le_right r _).trans (min_le_left _ _)) hx
    have h2 := ray_mem_segment ((min_le_right r _).trans (min_le_right _ _)) hx
    constructor
    · intro hxK
      obtain ⟨j, hj⟩ := mem_iUnion.1 hxK
      have hpj : p ∈ K.edgeSet ℝ j := by
        by_contra hcon; exact hoff j hcon x hxr hj
      rw [honly j hpj, edgeSet_eq, segment_eq_image'] at hj
      obtain ⟨s, -, hs⟩ := hj
      have hs : a + s • (b - a) = x := hs
      rcases le_total t s with hts | hts
      · refine ⟨(s - t) / (1 - t), div_nonneg (by linarith) (by linarith), Or.inr ?_⟩
        have h3 : 1 - t ≠ 0 := by linarith
        rw [eb, smul_smul, div_mul_cancel₀ _ h3, ← hs, ← hpt]; module
      · refine ⟨(t - s) / t, div_nonneg (by linarith) ht0'.le, Or.inl ?_⟩
        rw [ea, smul_smul, show (t - s) / t * -t = s - t by field_simp; ring, ← hs, ← hpt]; module
    · rintro ⟨t, ht, e | e⟩
      · exact mem_iUnion.2 ⟨i, hseg1 (h1.2 ⟨t, ht, e⟩)⟩
      · exact mem_iUnion.2 ⟨i, hseg2 (h2.2 ⟨t, ht, e⟩)⟩

theorem boundary_twoSided (h : IsSimplePolygon K) {p : ℝ × ℝ} (hp : p ∈ K.boundary ℝ) :
    ∃ N A B, IsOpen N ∧ p ∈ N ∧ TwoSided (K.boundary ℝ) N A B := by
  obtain ⟨r, hr, u, v, ha, he⟩ := boundary_near h hp
  obtain ⟨A, B, hA, hB, hs⟩ := twoSided_rays (p := p) hr ha
  exact ⟨ball p r, A, B, isOpen_ball, mem_ball_self hr, hs.congr hA hB he⟩

theorem boundary_subset_closure (h : IsSimplePolygon K) {x : ℝ × ℝ} (hx : x ∉ K.boundary ℝ) :
    K.boundary ℝ ⊆ closure (connectedComponentIn (K.boundary ℝ)ᶜ x) := by
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) h.1
  exact subset_closure_component (isCompact_boundary K).isClosed (isPreconnected_boundary K)
    ⟨_, mem_iUnion.2 ⟨⟨0, hn⟩, left_mem_edgeSet K _⟩⟩ (fun p hp => boundary_twoSided h hp) hx

/-! ### The exterior of a large square -/

/-- The points outside a square about the origin. -/
def outer (R : ℝ) : Set (ℝ × ℝ) := {x | R < x.1} ∪ {x | R < x.2} ∪ {x | x.1 < -R} ∪ {x | x.2 < -R}

theorem isPreconnected_outer (R : ℝ) : IsPreconnected (outer R) := by
  have c1 : Convex ℝ {x : ℝ × ℝ | R < x.1} := by
    convert convex_halfPlane 1 0 R using 1; ext x; simp
  have c2 : Convex ℝ {x : ℝ × ℝ | R < x.2} := by
    convert convex_halfPlane 0 1 R using 1; ext x; simp
  have c3 : Convex ℝ {x : ℝ × ℝ | x.1 < -R} := by
    convert convex_halfPlane (-1) 0 R using 1; ext x; simp [lt_neg]
  have c4 : Convex ℝ {x : ℝ × ℝ | x.2 < -R} := by
    convert convex_halfPlane 0 (-1) R using 1; ext x; simp [lt_neg]
  have h1 : R < |R| + 1 := by linarith [le_abs_self R]
  have h2 : -(|R| + 1) < -R := by linarith
  refine IsPreconnected.union (|R| + 1, -(|R| + 1)) (Or.inl (Or.inl h1)) h2
    (IsPreconnected.union (-(|R| + 1), |R| + 1) (Or.inr h1) h2
      (IsPreconnected.union (|R| + 1, |R| + 1) h1 h1 c1.isPreconnected c2.isPreconnected)
      c3.isPreconnected) c4.isPreconnected

theorem not_isBounded_outer (R : ℝ) : ¬ Bornology.IsBounded (outer R) := by
  intro h
  obtain ⟨M, hM⟩ := h.subset_closedBall 0
  have h1 : ((|R| + |M| + 1, 0) : ℝ × ℝ) ∈ outer R :=
    Or.inl (Or.inl (Or.inl (by
      show R < |R| + |M| + 1
      linarith [le_abs_self R, abs_nonneg M])))
  have h2 := hM h1
  rw [mem_closedBall_zero_iff] at h2
  have h3 := (norm_fst_le ((|R| + |M| + 1, 0) : ℝ × ℝ)).trans h2
  rw [Real.norm_of_nonneg (by positivity)] at h3
  linarith [le_abs_self M, abs_nonneg R]

theorem compl_outer_subset (R : ℝ) : (outer R)ᶜ ⊆ closedBall 0 R := by
  intro x hx
  simp only [outer, mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt] at hx
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le,
    abs_le]
  exact ⟨⟨hx.1.2, hx.1.1.1⟩, hx.2, hx.1.1.2⟩

theorem exists_outer (K : Polygon (ℝ × ℝ) n) : ∃ R, outer R ⊆ (K.boundary ℝ)ᶜ ∧
    ∀ x ∈ outer R, winding K x = 0 := by
  obtain ⟨R, hR⟩ := (isCompact_boundary K).isBounded.subset_closedBall 0
  have hsub : outer R ⊆ (K.boundary ℝ)ᶜ := by
    intro x hx hxK
    have h1 := hR hxK
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, abs_le,
      abs_le] at h1
    rcases hx with ((h | h) | h) | h
    · exact absurd h1.1.2 (not_le.2 h)
    · exact absurd h1.2.2 (not_le.2 h)
    · exact absurd h1.1.1 (not_le.2 h)
    · exact absurd h1.2.1 (not_le.2 h)
  refine ⟨R, hsub, fun x hx => ?_⟩
  have hy : ((0, R + 1) : ℝ × ℝ) ∈ outer R :=
    Or.inl (Or.inl (Or.inr (by show R < R + 1; linarith)))
  rw [winding_const K (isPreconnected_outer R) hsub hx hy]
  refine winding_above K fun i => ?_
  have h1 := hR (mem_iUnion.2 ⟨i, left_mem_edgeSet K i⟩)
  rw [mem_closedBall_zero_iff] at h1
  have h2 := (norm_snd_le (K i)).trans h1
  rw [Real.norm_eq_abs, abs_le] at h2
  show (K i).2 ≤ R + 1
  linarith

/-! ### The two components -/

/-- **The Jordan curve theorem for a simple polygon**, with the winding number on both components. -/
theorem exists_components (h : IsSimplePolygon K) : ∃ U V : Set (ℝ × ℝ),
    (IsOpen U ∧ IsConnected U ∧ ¬ Bornology.IsBounded U ∧ K.boundary ℝ ⊆ closure U ∧
      ∀ x ∈ U, connectedComponentIn (K.boundary ℝ)ᶜ x = U ∧ winding K x = 0) ∧
    (IsOpen V ∧ IsConnected V ∧ Bornology.IsBounded V ∧ K.boundary ℝ ⊆ closure V ∧
      ∀ x ∈ V, connectedComponentIn (K.boundary ℝ)ᶜ x = V ∧ |winding K x| = 1) ∧
    Disjoint U V ∧ U ∪ V = (K.boundary ℝ)ᶜ := by
  set Γ := K.boundary ℝ with hΓ
  have hcl : IsClosed Γ := (isCompact_boundary K).isClosed
  set C : ℝ × ℝ → Set (ℝ × ℝ) := connectedComponentIn Γᶜ with hC
  have hsubC : ∀ x, C x ⊆ Γᶜ := fun x => connectedComponentIn_subset _ _
  have hself : ∀ x, x ∉ Γ → x ∈ C x := fun x hx => mem_connectedComponentIn hx
  have heq : ∀ x y, y ∈ C x → C y = C x := fun x y hy => (connectedComponentIn_eq hy).symm
  have hwc : ∀ x y, y ∈ C x → x ∉ Γ → winding K y = winding K x := fun x y hy hx =>
    winding_const K isPreconnected_connectedComponentIn (hsubC x) hy (hself x hx)
  -- two points near the middle of a side with different winding numbers
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) h.1
  set i : Fin n := ⟨0, hn⟩ with hi
  set p : ℝ × ℝ := (1 / 2 : ℝ) • (K i + K (finRotate n i)) with hp
  have hpi : p ∈ K.edgeSet ℝ i := by
    rw [edgeSet_eq, segment_eq_image']
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp only [hp]; module⟩
  have hne := h.2.1 i
  have hpa : p ≠ K i := by
    intro h0
    apply hne
    have h1 : K (finRotate n i) = (2 : ℝ) • p - K i := by rw [hp]; module
    rw [h1, h0]; module
  have hpb : p ≠ K (finRotate n i) := by
    intro h0
    apply hne
    have h1 : K i = (2 : ℝ) • p - K (finRotate n i) := by rw [hp]; module
    rw [h1, h0]; module
  have honly : ∀ j, j ≠ i → p ∉ K.edgeSet ℝ j := by
    intro j hj hpj
    rcases edge_unique h hpi hpj hj with h1 | h1
    · exact hpb h1.2
    · exact hpa h1.2
  have hpΓ : p ∈ Γ := mem_iUnion.2 ⟨i, hpi⟩
  obtain ⟨N, A, B, hN, hpN, hs⟩ := boundary_twoSided h hpΓ
  obtain ⟨q, hqN, q', hqN', hq, hq', hjump⟩ :=
    winding_jump K i hne hp honly (hN.mem_nhds hpN)
  -- each component contains one of the two sides there
  have hside : ∀ x, x ∉ Γ → (∃ a ∈ A, a ∈ C x) ∨ (∃ b ∈ B, b ∈ C x) := by
    intro x hx
    obtain ⟨z, hzN, hz⟩ := mem_closure_iff.1 (boundary_subset_closure h hx hpΓ) N hN hpN
    rcases hs.cover ⟨hzN, hsubC x hz⟩ with h1 | h1
    · exact Or.inl ⟨z, h1, hz⟩
    · exact Or.inr ⟨z, h1, hz⟩
  have hAeq : ∀ x y a b, a ∈ A → b ∈ A → a ∈ C x → b ∈ C y → C x = C y := by
    intro x y a b ha hb hax hby
    rw [← heq x a hax, ← heq y b hby]
    exact connectedComponentIn_eq (hs.preA.subset_connectedComponentIn ha hs.subA hb)
  have hBeq : ∀ x y a b, a ∈ B → b ∈ B → a ∈ C x → b ∈ C y → C x = C y := by
    intro x y a b ha hb hax hby
    rw [← heq x a hax, ← heq y b hby]
    exact connectedComponentIn_eq (hs.preB.subset_connectedComponentIn ha hs.subB hb)
  have hqq : C q ≠ C q' := by
    intro h0
    have h1 := hwc q' q (h0 ▸ hself q hq) hq'
    rw [h1, sub_self, abs_zero] at hjump
    exact absurd hjump (by norm_num)
  have htwo : ∀ x, x ∉ Γ → C x = C q ∨ C x = C q' := by
    intro x hx
    rcases hside x hx with ⟨a, ha, ha'⟩ | ⟨a, ha, ha'⟩ <;>
    rcases hside q hq with ⟨b, hb, hb'⟩ | ⟨b, hb, hb'⟩ <;>
    rcases hside q' hq' with ⟨c, hc, hc'⟩ | ⟨c, hc, hc'⟩
    · exact Or.inl (hAeq _ _ _ _ ha hb ha' hb')
    · exact Or.inl (hAeq _ _ _ _ ha hb ha' hb')
    · exact Or.inr (hAeq _ _ _ _ ha hc ha' hc')
    · exact absurd (hBeq _ _ _ _ hb hc hb' hc') hqq
    · exact absurd (hAeq _ _ _ _ hb hc hb' hc') hqq
    · exact Or.inr (hBeq _ _ _ _ ha hc ha' hc')
    · exact Or.inl (hBeq _ _ _ _ ha hb ha' hb')
    · exact Or.inl (hBeq _ _ _ _ ha hb ha' hb')
  -- the component of the far points
  obtain ⟨R, hR, hR0⟩ := exists_outer K
  obtain ⟨z, hz⟩ : (outer R).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    exact not_isBounded_outer R (h0 ▸ Bornology.isBounded_empty)
  have hzΓ : z ∉ Γ := hR hz
  have houter : outer R ⊆ C z := (isPreconnected_outer R).subset_connectedComponentIn hz hR
  have hunb : ¬ Bornology.IsBounded (C z) := fun h0 => not_isBounded_outer R (h0.subset houter)
  have hbdd : ∀ x, x ∉ Γ → C x ≠ C z → Bornology.IsBounded (C x) := by
    intro x hx hxz
    have h1 : C x ⊆ (outer R)ᶜ := by
      intro y hy hyR
      exact hxz (by rw [← heq x y hy, heq z y (houter hyR)])
    exact isBounded_closedBall.subset (h1.trans (compl_outer_subset R))
  -- the other component
  obtain ⟨w, hwΓ, hwz, hww, hall⟩ : ∃ w, w ∉ Γ ∧ C w ≠ C z ∧ |winding K w| = 1 ∧
      ∀ x, x ∉ Γ → C x = C z ∨ C x = C w := by
    rcases htwo z hzΓ with h1 | h1
    · refine ⟨q', hq', fun h2 => hqq (h1.symm.trans h2.symm), ?_, fun x hx => ?_⟩
      · rwa [hwc z q (h1 ▸ hself q hq) hzΓ, hR0 z hz, zero_sub, abs_neg] at hjump
      · rw [h1]; exact htwo x hx
    · refine ⟨q, hq, fun h2 => hqq (h2.trans h1), ?_, fun x hx => ?_⟩
      · rwa [hwc z q' (h1 ▸ hself q' hq') hzΓ, hR0 z hz, sub_zero] at hjump
      · rw [h1]; exact (htwo x hx).symm
  refine ⟨C z, C w, ⟨hcl.isOpen_compl.connectedComponentIn, ⟨⟨z, hself z hzΓ⟩,
      isPreconnected_connectedComponentIn⟩, hunb, boundary_subset_closure h hzΓ, fun x hx =>
      ⟨heq z x hx, (hwc z x hx hzΓ).trans (hR0 z hz)⟩⟩,
    ⟨hcl.isOpen_compl.connectedComponentIn, ⟨⟨w, hself w hwΓ⟩, isPreconnected_connectedComponentIn⟩,
      hbdd w hwΓ hwz, boundary_subset_closure h hwΓ, fun x hx =>
      ⟨heq w x hx, by rw [hwc w x hx hwΓ, hww]⟩⟩, ?_, ?_⟩
  · refine disjoint_left.2 fun x h1 h2 => hwz ?_
    rw [← heq w x h2, heq z x h1]
  · refine Subset.antisymm (union_subset (hsubC z) (hsubC w)) fun x hx => ?_
    rcases hall x hx with h1 | h1
    · exact Or.inl (h1 ▸ hself x hx)
    · exact Or.inr (h1 ▸ hself x hx)

/-- The criterion for the disk by finitely many conditions on the coordinates. -/
theorem mem_polygonDisk_iff_winding (h : IsSimplePolygon K) {x : ℝ × ℝ} (hx : x ∉ K.boundary ℝ) :
    x ∈ polygonDisk K ↔ winding K x ≠ 0 := by
  obtain ⟨U, V, ⟨-, -, hU, -, hU'⟩, ⟨-, -, hV, -, hV'⟩, -, hUV⟩ := exists_components h
  have hd : x ∈ polygonDisk K ↔ Bornology.IsBounded (connectedComponentIn (K.boundary ℝ)ᶜ x) :=
    ⟨fun h' => (h'.resolve_left hx).2, fun h' => Or.inr ⟨hx, h'⟩⟩
  rw [hd]
  rcases hUV.superset hx with hxU | hxV
  · rw [(hU' x hxU).1, (hU' x hxU).2]
    exact iff_of_false hU fun h' => h' rfl
  · rw [(hV' x hxV).1]
    refine iff_of_true hV fun h' => ?_
    have := (hV' x hxV).2
    rw [h', abs_zero] at this
    exact absurd this (by norm_num)

/-- The same criterion with the parity of the crossings. -/
theorem mem_polygonDisk_iff_odd (h : IsSimplePolygon K) {x : ℝ × ℝ} (hx : x ∉ K.boundary ℝ) :
    x ∈ polygonDisk K ↔ Odd (winding K x) := by
  rw [mem_polygonDisk_iff_winding h hx]
  obtain ⟨U, V, ⟨-, -, -, -, hU'⟩, ⟨-, -, -, -, hV'⟩, -, hUV⟩ := exists_components h
  rcases hUV.superset hx with hxU | hxV
  · rw [(hU' x hxU).2]; simp
  · rcases (abs_eq (by norm_num)).1 (hV' x hxV).2 with h1 | h1 <;> rw [h1] <;> decide

/-- Used to show that free ends do not overlap. -/
theorem boundary_subset_closure_compl (h : IsSimplePolygon K) :
    K.boundary ℝ ⊆ closure (polygonDisk K)ᶜ := by
  obtain ⟨U, V, ⟨-, -, hU, hcl, hU'⟩, -, -, hUV⟩ := exists_components h
  refine hcl.trans (closure_mono fun x hx hd => ?_)
  have hxΓ : x ∈ (K.boundary ℝ)ᶜ := hUV.subset (Or.inl hx)
  have := (hd.resolve_left hxΓ).2
  rw [(hU' x hx).1] at this
  exact hU this

end SquareRootLimitPolyominoSitePerimeter.Num
