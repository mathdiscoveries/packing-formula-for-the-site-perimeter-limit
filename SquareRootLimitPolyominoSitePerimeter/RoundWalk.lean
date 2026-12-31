/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RoundSides
public import SquareRootLimitPolyominoSitePerimeter.RoundWind

/-!
# From a closed lattice walk to lattice packings

The triangles about which a closed lattice walk has a nonzero winding number form a finite region whose sides
lie on steps of the walk. With unit rectangles in this region, whose ports lie on steps, it splits into lattice
packings of total cost at most twice the number of steps plus half the number of paid rectangles.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Round

open Finset Num

/-- What one triangle of `R` with possible port contributes, as far as it lies on the step from `a` to `b`. -/
noncomputable def pay (R P : Finset Tri) (a b : ℤ × ℤ) (t : Tri) : ℝ := by
  classical exact
  (if OnBase a b t then (if t.across ∈ R then (if t ∈ P then 1 / 2 else 0) else 2) else 0) +
    (if OnNext a b t then (if t.next ∈ R then 0 else 1) else 0) +
    (if OnPrev a b t then (if t.prev ∈ R then 0 else 1) else 0)

theorem pay_nonneg (R P : Finset Tri) (a b : ℤ × ℤ) (t : Tri) : 0 ≤ pay R P a b t := by
  unfold pay
  split_ifs <;> norm_num

theorem baseSum_across (t : Tri) : baseSum t.across = baseSum t := by
  obtain ⟨i, j, s⟩ := t
  cases s <;> simp [Tri.across, baseSum] <;> ring

theorem baseSum_inj {t u : Tri} (h : baseSum t = baseSum u) : t = u ∨ t = u.across := by
  obtain ⟨i, j, s⟩ := t
  obtain ⟨i', j', s'⟩ := u
  cases s <;> cases s' <;> simp only [baseSum, Tri.across, Prod.mk.injEq] at h ⊢ <;> simp <;> omega

theorem baseSum_ne (t : Tri) (i j : ℤ) : baseSum t ≠ (2 * i + 1, 2 * j + 1) := by
  obtain ⟨i', j', s⟩ := t
  cases s <;> simp only [baseSum, ne_eq, Prod.mk.injEq] <;> omega

theorem sum_le_of_support {R S : Finset Tri} {f : Tri → ℝ} (_hf : ∀ t, 0 ≤ f t)
    (h : ∀ t ∈ R, t ∉ S → f t = 0) : ∑ t ∈ R, f t ≤ ∑ t ∈ S, if t ∈ R then f t else 0 := by
  rw [sum_ite_mem, inter_comm]
  refine (sum_subset inter_subset_left fun t ht hn => h t ht fun hS => hn ?_).symm.le
  exact mem_inter.2 ⟨ht, hS⟩

/-- One step pays at most `2`. -/
theorem sum_pay_le (R P : Finset Tri) (a b : ℤ × ℤ) : ∑ t ∈ R, pay R P a b t ≤ 2 := by
  classical
  by_cases h1 : ∃ t, OnBase a b t
  · obtain ⟨t, ht⟩ := h1
    have hn : ∀ u, ¬ OnNext a b u := fun u hu => baseSum_ne t _ _ (ht.symm.trans hu.1)
    have hp : ∀ u, ¬ OnPrev a b u := fun u hu => baseSum_ne t _ _ (ht.symm.trans hu.1)
    refine (sum_le_of_support (S := {t, t.across}) (pay_nonneg R P a b) ?_).trans ?_
    · intro u _ hu
      have : ¬ OnBase a b u := fun h => by
        rcases baseSum_inj (h.symm.trans ht) with h | h
        · exact hu (by simp [h])
        · exact hu (by simp [h])
      simp [pay, this, hn, hp]
    · rw [sum_pair (across_ne t).symm]
      have ht' : OnBase a b t.across := by rw [OnBase, baseSum_across]; exact ht
      simp only [pay, hn, hp, ht, ht', ite_true, ite_false, across_across, add_zero]
      by_cases e1 : t ∈ R <;> by_cases e2 : t.across ∈ R <;> by_cases e3 : t ∈ P <;>
        by_cases e4 : t.across ∈ P <;> simp [e1, e2, e3, e4] <;> norm_num
  · by_cases h2 : ∃ i j : ℤ, a + b = (2 * i + 1, 2 * j + 1)
    · obtain ⟨i, j, hij⟩ := h2
      have hb : ∀ u, ¬ OnBase a b u := fun u hu => h1 ⟨u, hu⟩
      have hsq : ∀ {u : Tri}, a + b = (2 * u.1 + 1, 2 * u.2.1 + 1) → u.1 = i ∧ u.2.1 = j := by
        intro u hu
        rw [hij, Prod.mk.injEq] at hu
        omega
      refine (sum_le_of_support (S := {(i, j, .S), (i, j, .E), (i, j, .N), (i, j, .W)})
        (pay_nonneg R P a b) ?_).trans ?_
      · intro u _ hu
        have hu' : ¬ a + b = (2 * u.1 + 1, 2 * u.2.1 + 1) := by
          intro h
          obtain ⟨h3, h4⟩ := hsq h
          obtain ⟨i', j', s⟩ := u
          simp only at h3 h4
          subst h3 h4
          cases s <;> simp at hu
        have e1 : ¬ OnNext a b u := fun h => hu' h.1
        have e2 : ¬ OnPrev a b u := fun h => hu' h.1
        simp [pay, hb, e1, e2]
      · rw [sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_singleton]
        simp only [pay, hb, ite_false, zero_add, OnNext, OnPrev, hij, true_and, slopeNext, Tri.next,
          Tri.prev, neg_neg]
        by_cases e0 : (b.1 - a.1) * (b.2 - a.2) = 1
        · simp only [e0]
          by_cases e1 : ((i, j, .S) : Tri) ∈ R <;> by_cases e2 : ((i, j, .E) : Tri) ∈ R <;>
            by_cases e3 : ((i, j, .N) : Tri) ∈ R <;> by_cases e4 : ((i, j, .W) : Tri) ∈ R <;>
            simp [e1, e2, e3, e4] <;> norm_num
        · by_cases e5 : (b.1 - a.1) * (b.2 - a.2) = -1
          · simp only [e5]
            by_cases e1 : ((i, j, .S) : Tri) ∈ R <;> by_cases e2 : ((i, j, .E) : Tri) ∈ R <;>
              by_cases e3 : ((i, j, .N) : Tri) ∈ R <;> by_cases e4 : ((i, j, .W) : Tri) ∈ R <;>
              simp [e1, e2, e3, e4] <;> norm_num
          · simp [e0, e5]
    · have hb : ∀ u, ¬ OnBase a b u := fun u hu => h1 ⟨u, hu⟩
      have hn : ∀ u, ¬ OnNext a b u := fun u hu => h2 ⟨_, _, hu.1⟩
      have hp : ∀ u, ¬ OnPrev a b u := fun u hu => h2 ⟨_, _, hu.1⟩
      rw [sum_eq_zero fun u _ => by simp [pay, hb, hn, hp]]
      norm_num

/-- If every exposed side and every port lies on a step, then the steps pay for all of them. -/
theorem perim_le {R P : Finset Tri} {c : ℕ → ℤ × ℤ} {n : ℕ} (hP : P ⊆ R)
    (h1 : ∀ t ∈ R, t.across ∉ R → ∃ k < n, OnBase (c k) (c (k + 1)) t)
    (h2 : ∀ t ∈ R, t.next ∉ R → ∃ k < n, OnNext (c k) (c (k + 1)) t)
    (h3 : ∀ t ∈ R, t.prev ∉ R → ∃ k < n, OnPrev (c k) (c (k + 1)) t)
    (h4 : ∀ t ∈ P, ∃ k < n, OnBase (c k) (c (k + 1)) t) :
    2 * triPerim R + (∑ t ∈ P, if t.across ∈ R then (1 : ℝ) else 0) / 2 ≤ 2 * n := by
  classical
  have key : ∀ (p : ℕ → Prop) [DecidablePred p] (w : ℝ), 0 ≤ w → (w ≠ 0 → ∃ k < n, p k) →
      w ≤ ∑ k ∈ range n, if p k then w else 0 := by
    intro p _ w hw h
    by_cases h0 : w = 0
    · subst h0; simp
    · obtain ⟨k, hk, hpk⟩ := h h0
      calc w = if p k then w else 0 := by simp [hpk]
        _ ≤ _ := single_le_sum (f := fun k => if p k then w else 0)
          (fun i _ => by split_ifs <;> simp [hw]) (mem_range.2 hk)
  have e1 : (∑ t ∈ P, if t.across ∈ R then (1 : ℝ) else 0) / 2 =
      ∑ t ∈ R, if t ∈ P then (if t.across ∈ R then (1 / 2 : ℝ) else 0) else 0 := by
    rw [sum_ite_mem, inter_eq_right.2 hP, sum_div]
    exact sum_congr rfl fun t _ => by split_ifs <;> norm_num
  have e2 : 2 * triPerim R + (∑ t ∈ P, if t.across ∈ R then (1 : ℝ) else 0) / 2 ≤
      ∑ t ∈ R, ∑ k ∈ range n, pay R P (c k) (c (k + 1)) t := by
    rw [e1, triPerim_eq, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    have k1 := key (fun k => OnBase (c k) (c (k + 1)) t)
      (if t.across ∈ R then (if t ∈ P then 1 / 2 else 0) else 2) (by split_ifs <;> norm_num)
      (fun h => by
        by_cases h5 : t.across ∈ R
        · by_cases h6 : t ∈ P
          · exact h4 t h6
          · simp [h5, h6] at h
        · exact h1 t ht h5)
    have k2 := key (fun k => OnNext (c k) (c (k + 1)) t) (if t.next ∈ R then 0 else 1)
      (by split_ifs <;> norm_num) (fun h => h2 t ht fun h' => by simp [h'] at h)
    have k3 := key (fun k => OnPrev (c k) (c (k + 1)) t) (if t.prev ∈ R then 0 else 1)
      (by split_ifs <;> norm_num) (fun h => h3 t ht fun h' => by simp [h'] at h)
    simp only [pay, sum_add_distrib]
    refine le_trans (le_of_eq ?_) (add_le_add (add_le_add k1 k2) k3)
    unfold ex
    split_ifs <;> norm_num
  refine e2.trans ?_
  rw [sum_comm]
  calc _ ≤ ∑ _k ∈ range n, (2 : ℝ) := sum_le_sum fun k _ => sum_pay_le R P _ _
    _ = 2 * n := by simp [mul_comm]

/-- The polygon of a lattice walk. -/
noncomputable def walkPoly (c : ℕ → ℤ × ℤ) (n : ℕ) : Polygon (ℝ × ℝ) n := chainPoly (fun k => toR (c k)) n

/-- A side between triangles of different winding number lies on a step. -/
theorem exists_step {c : ℕ → ℤ × ℤ} {n : ℕ} (hc : c n = c 0) {t u : Tri}
    (h : winding (walkPoly c n) (ctr t) ≠ winding (walkPoly c n) (ctr u)) :
    ∃ k < n, ∃ z, z ∈ segment ℝ (toR (c k)) (toR (c (k + 1))) ∧ z ∈ segment ℝ (ctr t) (ctr u) := by
  by_contra hcon
  refine h (winding_const _ (convex_segment (ctr t) (ctr u)).isPreconnected ?_
    (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _))
  intro z hz hzb
  obtain ⟨k, hk, hzk⟩ := (mem_chain_boundary (v := fun k => toR (c k)) (by simp only [hc]) z).1 hzb
  exact hcon ⟨k, hk, z, hzk, hz⟩

theorem ctr_outside {N : ℕ} {t : Tri} (ht : ¬ InBox N t) :
    (N : ℝ) < |(ctr t).1| ∨ (N : ℝ) < |(ctr t).2| := by
  obtain ⟨i, j, s⟩ := t
  have hi : ∀ x : ℤ, ((N : ℤ) ≤ x ∨ x < -N) → ∀ y : ℝ, 0 < y → y < 1 → (N : ℝ) < |(x : ℝ) + y| := by
    intro x hx y h0 h1
    rcases hx with hx | hx
    · have : (N : ℝ) ≤ x := by exact_mod_cast hx
      exact lt_abs.2 (Or.inl (by linarith))
    · have : (x : ℝ) ≤ -N - 1 := by exact_mod_cast (by omega : x ≤ -N - 1)
      exact lt_abs.2 (Or.inr (by linarith))
  have h : ((N : ℤ) ≤ i ∨ i < -N) ∨ ((N : ℤ) ≤ j ∨ j < -N) := by
    simp only [InBox] at ht
    omega
  rcases h with h | h
  · left; cases s <;> exact hi i h _ (by norm_num) (by norm_num)
  · right; cases s <;> exact hi j h _ (by norm_num) (by norm_num)

/-- A closed lattice walk with unit rectangles in its region gives lattice packings. -/
theorem pieces_of_walk (c : ℕ → ℤ × ℤ) (n : ℕ) (hc : c n = c 0)
    (hk : ∀ k < n, King (c k) (c (k + 1))) {N : ℕ} (hN : ∀ k ≤ n, |(c k).1| ≤ N ∧ |(c k).2| ≤ N)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι → UnitRect) (port : ι → Bool)
    (hin : ∀ a i j, (u a).r.HasSquare i j → ∀ s, winding (walkPoly c n) (ctr (i, j, s)) ≠ 0)
    (hdis : ∀ a b, a ≠ b → ∀ i j, (u a).r.HasSquare i j → ¬ (u b).r.HasSquare i j)
    (hport : ∀ a, port a = true → ∃ k < n, OnBase (c k) (c (k + 1)) (u a).base) :
    ∃ (J : ℕ) (k : Fin J → ℕ) (P : ∀ j, LatPacking (k j)),
      ∑ j, (P j).area = ∑ a, (u a).r.toMarked.area ∧
      ∑ j, (P j).cost ≤ 2 * n + (∑ a, if port a = true then (0 : ℝ) else 1) / 2 ∧
      ∀ j, (P j).R.card ≤ 16 * N ^ 2 ∧ k j ≤ Fintype.card ι := by
  classical
  set R : Finset Tri := (box N).filter fun t => winding (walkPoly c n) (ctr t) ≠ 0 with hRdef
  have hR : ∀ t, t ∈ R ↔ winding (walkPoly c n) (ctr t) ≠ 0 := by
    intro t
    rw [hRdef, mem_filter, and_iff_right_iff_imp]
    intro h
    by_contra hb
    rw [mem_box] at hb
    refine h (winding_outside (v := fun k => toR (c k)) (by simp only [hc]) (N := N) ?_ (ctr_outside hb))
    intro k hkn
    obtain ⟨h1, h2⟩ := hN k hkn
    exact ⟨by simp only [toR]; exact_mod_cast h1, by simp only [toR]; exact_mod_cast h2⟩
  have hinR : ∀ a, (u a).In R := fun a i j hij s => (hR _).2 (hin a i j hij s)
  have hbase : ∀ a b, (u a).base = (u b).base → a = b := by
    intro a b hab
    by_contra h
    exact hdis a b h _ _ (u a).base_mem (by rw [hab]; exact (u b).base_mem)
  obtain ⟨J, k, P, h1, h2, h3⟩ := exists_pieces (filter_subset _ _ : R ⊆ box N) u port hinR hdis
  refine ⟨J, k, P, h1, h2.trans ?_, h3⟩
  have hside : ∀ {t u : Tri}, t ∈ R → u ∉ R →
      winding (walkPoly c n) (ctr t) ≠ winding (walkPoly c n) (ctr u) := by
    intro t u ht hu
    rw [hR] at ht hu
    rw [not_not.1 hu]
    exact ht
  set A : Finset ι := univ.filter fun a => port a = true
  have hp := perim_le (R := R) (P := A.image fun a => (u a).base) (c := c) (n := n)
    (by
      intro t ht
      obtain ⟨a, -, rfl⟩ := mem_image.1 ht
      exact UnitRect.base_in (r := u a) (hinR a))
    (fun t ht h => by
      obtain ⟨k, hkn, z, hz, hz'⟩ := exists_step hc (hside ht h)
      exact ⟨k, hkn, onBase_of_meet (hk k hkn) t hz hz'⟩)
    (fun t ht h => by
      obtain ⟨k, hkn, z, hz, hz'⟩ := exists_step hc (hside ht h)
      exact ⟨k, hkn, onNext_of_meet (hk k hkn) t hz hz'⟩)
    (fun t ht h => by
      obtain ⟨k, hkn, z, hz, hz'⟩ := exists_step hc (hside ht h)
      exact ⟨k, hkn, onPrev_of_meet (hk k hkn) t hz hz'⟩)
    (fun t ht => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
      exact hport a (mem_filter.1 ha).2)
  rw [sum_image fun a _ b _ h => hbase a b h, sum_filter] at hp
  have hsplit : (∑ a, if port a = true ∧ (u a).base.across ∉ R then (0 : ℝ) else 1) =
      (∑ a, if port a = true then (0 : ℝ) else 1) +
        ∑ a, if port a = true then (if (u a).base.across ∈ R then (1 : ℝ) else 0) else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases e1 : port a = true <;> by_cases e2 : (u a).base.across ∈ R <;> simp [e1, e2]
  rw [hsplit]
  linarith

end Round

end SquareRootLimitPolyominoSitePerimeter
