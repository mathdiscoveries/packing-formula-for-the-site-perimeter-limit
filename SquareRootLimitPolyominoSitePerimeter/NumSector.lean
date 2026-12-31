/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Connected.LocallyConnected

/-!
# The two sides of a curve near each of its points

A closed connected set `Γ` that is two-sided near each of its points lies in the closure of every component
of its complement. Two rays from a point in different directions are two-sided.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter.Num

open Set Metric Filter Topology

/-- Two connected sets `A` and `B` that fill the part of `N` off `Γ` and touch each point of `Γ` in `N`. -/
structure TwoSided {X : Type*} [TopologicalSpace X] (Γ N A B : Set X) : Prop where
  preA : IsPreconnected A
  preB : IsPreconnected B
  subA : A ⊆ Γᶜ
  subB : B ⊆ Γᶜ
  cover : N \ Γ ⊆ A ∪ B
  clA : N ∩ Γ ⊆ closure A
  clB : N ∩ Γ ⊆ closure B

theorem closure_component {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X] {Γ : Set X}
    (hc : IsClosed Γ) {x y : X} (hy : y ∈ closure (connectedComponentIn Γᶜ x)) (hyΓ : y ∉ Γ) :
    y ∈ connectedComponentIn Γᶜ x := by
  have ho : IsOpen (connectedComponentIn Γᶜ y) := hc.isOpen_compl.connectedComponentIn
  obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hy _ ho (mem_connectedComponentIn hyΓ)
  rw [connectedComponentIn_eq hz2, ← connectedComponentIn_eq hz1]
  exact mem_connectedComponentIn hyΓ

theorem subset_closure_component {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    [PreconnectedSpace X] {Γ : Set X} (hc : IsClosed Γ) (hp : IsPreconnected Γ) (hne : Γ.Nonempty)
    (h : ∀ p ∈ Γ, ∃ N A B, IsOpen N ∧ p ∈ N ∧ TwoSided Γ N A B) {x : X} (hx : x ∉ Γ) :
    Γ ⊆ closure (connectedComponentIn Γᶜ x) := by
  set U := connectedComponentIn Γᶜ x with hU
  have hUo : IsOpen U := hc.isOpen_compl.connectedComponentIn
  have hxU : x ∈ U := mem_connectedComponentIn hx
  have hUΓ : U ⊆ Γᶜ := connectedComponentIn_subset _ _
  have hmeet : ∃ p ∈ Γ, p ∈ closure U := by
    by_contra hcon
    push Not at hcon
    have hcl : IsClosed U := by
      refine isClosed_of_closure_subset fun y hy => closure_component hc hy fun hyΓ => hcon y hyΓ hy
    have huniv : U = univ := IsClopen.eq_univ ⟨hcl, hUo⟩ ⟨x, hxU⟩
    obtain ⟨p, hpΓ⟩ := hne
    exact hUΓ (huniv ▸ mem_univ p) hpΓ
  by_contra hcon
  rw [not_subset] at hcon
  obtain ⟨q, hqΓ, hq⟩ := hcon
  obtain ⟨p, hpΓ, hpU⟩ := hmeet
  set O : Set X := ⋃₀ {N | IsOpen N ∧ N ∩ Γ ⊆ closure U} with hO
  have hOo : IsOpen O := isOpen_sUnion fun N hN => hN.1
  have key : ∀ p ∈ Γ, p ∈ closure U → p ∈ O := by
    intro p hpΓ hpU
    obtain ⟨N, A, B, hN, hpN, hs⟩ := h p hpΓ
    refine ⟨N, ⟨hN, ?_⟩, hpN⟩
    obtain ⟨z, hzN, hzU⟩ := mem_closure_iff.1 hpU N hN hpN
    rcases hs.cover ⟨hzN, hUΓ hzU⟩ with hz | hz
    · have : A ⊆ U := by
        rw [hU, connectedComponentIn_eq hzU]
        exact hs.preA.subset_connectedComponentIn hz hs.subA
      exact hs.clA.trans (closure_mono this)
    · have : B ⊆ U := by
        rw [hU, connectedComponentIn_eq hzU]
        exact hs.preB.subset_connectedComponentIn hz hs.subB
      exact hs.clB.trans (closure_mono this)
  obtain ⟨z, hzΓ, ⟨N, hN, hzN⟩, hz⟩ := hp O (closure U)ᶜ hOo isClosed_closure.isOpen_compl
    (fun y hy => by
      by_cases hyU : y ∈ closure U
      · exact Or.inl (key y hy hyU)
      · exact Or.inr hyU) ⟨p, hpΓ, key p hpΓ hpU⟩ ⟨q, hqΓ, hq⟩
  exact hz (hN.2 ⟨hzN, hzΓ⟩)

/-! ### Two rays -/

/-- The two-dimensional cross product. -/
def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

theorem convex_halfPlane (a b c : ℝ) : Convex ℝ {x : ℝ × ℝ | c < a * x.1 + b * x.2} := by
  refine convex_halfSpace_gt (f := fun x : ℝ × ℝ => a * x.1 + b * x.2) ⟨?_, ?_⟩ c
  · intro x y; simp only [Prod.fst_add, Prod.snd_add]; ring
  · intro t x; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem convex_side (w p : ℝ × ℝ) : Convex ℝ {x : ℝ × ℝ | 0 < cross w (x - p)} := by
  convert convex_halfPlane (-w.2) w.1 (cross w p) using 1
  ext x
  simp only [mem_ofPred_eq, cross, Prod.fst_sub, Prod.snd_sub]
  constructor <;> intro h <;> linarith

/-- The two rays from `p` in the directions `u` and `v`. -/
def rays (p u v : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ (x = p + t • u ∨ x = p + t • v)}

theorem tendsto_dir (x w : ℝ × ℝ) : Tendsto (fun e : ℝ => x + e • w) (𝓝[>] 0) (𝓝 x) := by
  have h : Continuous fun e : ℝ => x + e • w := by fun_prop
  have h1 := h.tendsto 0
  simp only [zero_smul, add_zero] at h1
  exact h1.mono_left nhdsWithin_le_nhds

theorem exists_dir {N : Set (ℝ × ℝ)} (hN : IsOpen N) {x : ℝ × ℝ} (hx : x ∈ N) (w : ℝ × ℝ) :
    ∃ e : ℝ, 0 < e ∧ x + e • w ∈ N := by
  have h1 := (tendsto_dir x w).eventually (hN.mem_nhds hx)
  obtain ⟨e, he, h0⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨e, h0, he⟩

theorem mem_closure_dir {N A : Set (ℝ × ℝ)} (hN : IsOpen N) {x : ℝ × ℝ} (hx : x ∈ N) (w : ℝ × ℝ)
    (h : ∀ e : ℝ, 0 < e → x + e • w ∈ N → x + e • w ∈ A) : x ∈ closure A := by
  refine mem_closure_of_tendsto (tendsto_dir x w) ?_
  filter_upwards [(tendsto_dir x w).eventually (hN.mem_nhds hx), self_mem_nhdsWithin] with e h1 h2
  exact h e h2 h1

theorem eq_smul_of_cross {u x : ℝ × ℝ} (hu : u ≠ 0) (h : cross u x = 0) : ∃ t : ℝ, x = t • u := by
  unfold cross at h
  by_cases h1 : u.1 = 0
  · have h2 : u.2 ≠ 0 := fun h2 => hu (Prod.ext h1 h2)
    refine ⟨x.2 / u.2, Prod.ext ?_ ?_⟩
    · have : u.2 * x.1 = 0 := by rw [h1] at h; linarith
      simp only [Prod.smul_fst, smul_eq_mul, h1, mul_zero]
      exact (mul_eq_zero.1 this).resolve_left h2
    · simp only [Prod.smul_snd, smul_eq_mul]; field_simp
  · refine ⟨x.1 / u.1, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]; field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]; field_simp; linarith

theorem cross_add_smul (w x : ℝ × ℝ) (t : ℝ) (y : ℝ × ℝ) :
    cross w (x + t • y) = cross w x + t * cross w y := by
  simp only [cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem twoSided_rays_pos {p u v : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (h : 0 < cross u v) :
    ∃ A B, A ⊆ ball p r ∧ B ⊆ ball p r ∧ TwoSided (rays p u v) (ball p r) A B := by
  have hu : u ≠ 0 := by rintro rfl; simp [cross] at h
  have hv : v ≠ 0 := by rintro rfl; simp [cross] at h
  have e1 : ∀ x : ℝ × ℝ, p + x - p = x := fun x => by abel
  have cuu : cross u u = 0 := by simp only [cross]; ring
  have cvv : cross v v = 0 := by simp only [cross]; ring
  have cvu : cross v u = - cross u v := by simp only [cross]; ring
  have cnu : ∀ x, cross (-u) x = - cross u x := fun x => by
    simp only [cross, Prod.fst_neg, Prod.snd_neg]; ring
  have cnv : ∀ x, cross (-v) x = - cross v x := fun x => by
    simp only [cross, Prod.fst_neg, Prod.snd_neg]; ring
  have c0 : ∀ w, cross w 0 = 0 := fun w => by simp [cross]
  have csm : ∀ w (t : ℝ) y, cross w (t • y) = t * cross w y := fun w t y => by
    simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have cad : ∀ w x y, cross w (x + y) = cross w x + cross w y := fun w x y => by
    simp only [cross, Prod.fst_add, Prod.snd_add]; ring
  refine ⟨ball p r ∩ ({x | 0 < cross u (x - p)} ∩ {x | 0 < cross (-v) (x - p)}),
    ball p r ∩ {x | 0 < cross (-u) (x - p)} ∪ ball p r ∩ {x | 0 < cross v (x - p)},
    inter_subset_left, union_subset inter_subset_left inter_subset_left, ?_⟩
  have hb : Convex ℝ (ball p r) := convex_ball p r
  refine ⟨(hb.inter ((convex_side _ _).inter (convex_side _ _))).isPreconnected, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, he, hm⟩ := exists_dir isOpen_ball (mem_ball_self hr) (-(u + v))
    refine IsPreconnected.union (p + e • -(u + v)) ⟨hm, ?_⟩ ⟨hm, ?_⟩
      (hb.inter (convex_side _ _)).isPreconnected (hb.inter (convex_side _ _)).isPreconnected
    · show 0 < cross (-u) _
      rw [e1, csm, cnu, ← neg_one_smul ℝ (u + v), csm, cad, cuu]
      nlinarith
    · show 0 < cross v _
      rw [e1, csm, ← neg_one_smul ℝ (u + v), csm, cad, cvv, cvu]
      nlinarith
  · rintro x ⟨-, h1, h2⟩ ⟨t, ht, rfl | rfl⟩
    · have h1 : 0 < cross u _ := h1
      rw [e1, csm, cuu] at h1; linarith
    · have h2 : 0 < cross (-v) _ := h2
      rw [e1, csm, cnv, cvv] at h2; linarith
  · rintro x (⟨-, h1⟩ | ⟨-, h1⟩) ⟨t, ht, rfl | rfl⟩
    · have h1 : 0 < cross (-u) _ := h1
      rw [e1, csm, cnu, cuu] at h1; linarith
    · have h1 : 0 < cross (-u) _ := h1
      rw [e1, csm, cnu] at h1; nlinarith
    · have h1 : 0 < cross v _ := h1
      rw [e1, csm, cvu] at h1; nlinarith
    · have h1 : 0 < cross v _ := h1
      rw [e1, csm, cvv] at h1; linarith
  · rintro x ⟨hx, hxr⟩
    by_contra hcon
    simp only [mem_union, mem_inter_iff, mem_ofPred_eq, hx, true_and, not_or, not_and, not_lt,
      cnu, cnv] at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have hex : x = p + (x - p) := by abel
    by_cases h0 : cross u (x - p) = 0
    · obtain ⟨t, ht⟩ := eq_smul_of_cross hu h0
      refine hxr ⟨t, ?_, Or.inl (by rw [← ht]; exact hex)⟩
      rw [ht, csm, cvu] at h3
      by_contra hneg
      nlinarith
    · have h4 : 0 < cross u (x - p) := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      have h5 : cross v (x - p) = 0 := le_antisymm h3 (by linarith [h1 h4])
      obtain ⟨t, ht⟩ := eq_smul_of_cross hv h5
      refine hxr ⟨t, ?_, Or.inr (by rw [← ht]; exact hex)⟩
      rw [ht, csm] at h4
      by_contra hneg
      nlinarith
  · rintro x ⟨hx, t, ht, hxe⟩
    refine mem_closure_dir isOpen_ball hx (u + v) fun e he hN => ⟨hN, ?_, ?_⟩
    · show 0 < cross u _
      rcases hxe with rfl | rfl
      · rw [show p + t • u + e • (u + v) - p = t • u + e • (u + v) by abel, cad, csm, csm, cad, cuu]
        nlinarith [mul_pos he h]
      · rw [show p + t • v + e • (u + v) - p = t • v + e • (u + v) by abel, cad, csm, csm, cad, cuu]
        nlinarith [mul_pos he h, mul_nonneg ht h.le]
    · show 0 < cross (-v) _
      rcases hxe with rfl | rfl
      · rw [show p + t • u + e • (u + v) - p = t • u + e • (u + v) by abel, cad, csm, csm, cad,
          cnv, cnv, cvv, cvu]
        nlinarith [mul_pos he h, mul_nonneg ht h.le]
      · rw [show p + t • v + e • (u + v) - p = t • v + e • (u + v) by abel, cad, csm, csm, cad,
          cnv, cnv, cvv, cvu]
        nlinarith [mul_pos he h]
  · rintro x ⟨hx, t, ht, hxe⟩
    refine mem_closure_dir isOpen_ball hx (-(u + v)) fun e he hN => ?_
    rw [← neg_one_smul ℝ (u + v)] at hN ⊢
    rcases hxe with rfl | rfl
    · refine Or.inl ⟨hN, ?_⟩
      show 0 < cross (-u) _
      rw [show p + t • u + e • (-1 : ℝ) • (u + v) - p = t • u + e • (-1 : ℝ) • (u + v) by abel, cad, csm,
        csm, csm, cad, cnu, cnu, cuu]
      nlinarith [mul_pos he h]
    · refine Or.inr ⟨hN, ?_⟩
      show 0 < cross v _
      rw [show p + t • v + e • (-1 : ℝ) • (u + v) - p = t • v + e • (-1 : ℝ) • (u + v) by abel, cad, csm,
        csm, csm, cad, cvv, cvu]
      nlinarith [mul_pos he h]

theorem twoSided_rays_opp {p u : ℝ × ℝ} {s r : ℝ} (hu : u ≠ 0) (hs : 0 < s) :
    ∃ A B, A ⊆ ball p r ∧ B ⊆ ball p r ∧ TwoSided (rays p u (-s • u)) (ball p r) A B := by
  have e1 : ∀ x : ℝ × ℝ, p + x - p = x := fun x => by abel
  have cuu : cross u u = 0 := by simp only [cross]; ring
  have cnu : ∀ x, cross (-u) x = - cross u x := fun x => by
    simp only [cross, Prod.fst_neg, Prod.snd_neg]; ring
  have csm : ∀ w (t : ℝ) y, cross w (t • y) = t * cross w y := fun w t y => by
    simp only [cross, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hq : 0 < cross u (-u.2, u.1) := by
    simp only [cross]
    by_cases h1 : u.1 = 0
    · have h2 : u.2 ≠ 0 := fun h2 => hu (Prod.ext h1 h2)
      nlinarith [mul_self_pos.2 h2, mul_self_nonneg u.1]
    · nlinarith [mul_self_pos.2 h1, mul_self_nonneg u.2]
  have hz : ∀ x ∈ rays p u (-s • u), cross u (x - p) = 0 := by
    rintro x ⟨t, ht, rfl | rfl⟩
    · rw [e1, csm, cuu, mul_zero]
    · rw [e1, csm, csm, cuu, mul_zero, mul_zero]
  have hb : Convex ℝ (ball p r) := convex_ball p r
  refine ⟨ball p r ∩ {x | 0 < cross u (x - p)}, ball p r ∩ {x | 0 < cross (-u) (x - p)},
    inter_subset_left, inter_subset_left, (hb.inter (convex_side _ _)).isPreconnected,
    (hb.inter (convex_side _ _)).isPreconnected, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨-, h1⟩ hx
    exact absurd (hz x hx) (ne_of_gt h1)
  · rintro x ⟨-, h1⟩ hx
    have h1 : 0 < cross (-u) _ := h1
    rw [cnu, hz x hx] at h1; linarith
  · rintro x ⟨hx, hxr⟩
    rcases lt_trichotomy (cross u (x - p)) 0 with h | h | h
    · exact Or.inr ⟨hx, by show 0 < cross (-u) _; rw [cnu]; linarith⟩
    · exfalso
      obtain ⟨t, ht⟩ := eq_smul_of_cross hu h
      have hex : x = p + (x - p) := by abel
      rcases le_total 0 t with h0 | h0
      · exact hxr ⟨t, h0, Or.inl (by rw [← ht]; exact hex)⟩
      · refine hxr ⟨-t / s, div_nonneg (by linarith) hs.le, Or.inr ?_⟩
        rw [smul_smul, show -t / s * -s = t by field_simp, ← ht]; exact hex
    · exact Or.inl ⟨hx, h⟩
  · rintro x ⟨hx, hxr⟩
    refine mem_closure_dir isOpen_ball hx (-u.2, u.1) fun e he hN => ⟨hN, ?_⟩
    show 0 < cross u _
    rw [show x + e • (-u.2, u.1) - p = (x - p) + e • (-u.2, u.1) by abel, cross_add_smul, hz x hxr]
    nlinarith [mul_pos he hq]
  · rintro x ⟨hx, hxr⟩
    refine mem_closure_dir isOpen_ball hx (-(-u.2, u.1)) fun e he hN => ⟨hN, ?_⟩
    show 0 < cross (-u) _
    rw [← neg_one_smul ℝ (-u.2, u.1), show x + e • (-1 : ℝ) • (-u.2, u.1) - p =
      (x - p) + e • (-1 : ℝ) • (-u.2, u.1) by abel, cross_add_smul, csm, cnu, cnu, hz x hxr]
    nlinarith [mul_pos he hq]

/-- Two rays that leave `p` in different directions. -/
def Apart (u v : ℝ × ℝ) : Prop := cross u v ≠ 0 ∨ (u ≠ 0 ∧ ∃ s : ℝ, 0 < s ∧ v = -s • u)

theorem rays_symm (p u v : ℝ × ℝ) : rays p u v = rays p v u := by
  ext x; simp only [rays, mem_ofPred_eq, or_comm]

theorem twoSided_rays {p u v : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (h : Apart u v) :
    ∃ A B, A ⊆ ball p r ∧ B ⊆ ball p r ∧ TwoSided (rays p u v) (ball p r) A B := by
  rcases h with h | ⟨hu, s, hs, rfl⟩
  · rcases lt_or_gt_of_ne h with h | h
    · rw [rays_symm]
      exact twoSided_rays_pos hr (by unfold cross at h ⊢; linarith)
    · exact twoSided_rays_pos hr h
  · exact twoSided_rays_opp hu hs

theorem TwoSided.congr {Γ Γ' N A B : Set (ℝ × ℝ)} (h : TwoSided Γ N A B) (hA : A ⊆ N) (hB : B ⊆ N)
    (he : ∀ x ∈ N, x ∈ Γ' ↔ x ∈ Γ) : TwoSided Γ' N A B where
  preA := h.preA
  preB := h.preB
  subA x hx hx' := h.subA hx ((he x (hA hx)).1 hx')
  subB x hx hx' := h.subB hx ((he x (hB hx)).1 hx')
  cover x hx := h.cover ⟨hx.1, fun hx' => hx.2 ((he x hx.1).2 hx')⟩
  clA x hx := h.clA ⟨hx.1, (he x hx.1).1 hx.2⟩
  clB x hx := h.clB ⟨hx.1, (he x hx.1).1 hx.2⟩

end SquareRootLimitPolyominoSitePerimeter.Num
