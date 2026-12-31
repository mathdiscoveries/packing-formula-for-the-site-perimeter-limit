/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RoundFill
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# From a finite region with unit rectangles to lattice packings

A finite set of triangles need not be connected and may have holes. Its components that contain
rectangles are filled, and each becomes a lattice packing. A port that is no longer exposed turns its
rectangle into a paid one, which the vanished side compensates.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Round

open Finset

/-- A rectangle of width one with a chosen end, given by the triangle of the rectangle at that end. -/
structure UnitRect where
  /-- the rectangle -/
  r : LatRect
  /-- its triangle at the chosen end -/
  base : Tri
  width_eq : r.toMarked.width = 1
  base_mem : r.HasSquare base.1 base.2.1
  freeEnd : ∀ R : Finset Tri, base.across ∉ R → r.HasFreeEnd R

/-- The part of the boundary length that belongs to one triangle. -/
noncomputable def ex (R : Finset Tri) (t : Tri) : ℝ :=
  (if t.across ∈ R then 0 else 1) + (if t.next ∈ R then 0 else 1 / 2) +
    (if t.prev ∈ R then 0 else 1 / 2)

theorem triPerim_eq (R : Finset Tri) : triPerim R = ∑ t ∈ R, ex R t := rfl

theorem ite_mono {p q : Prop} [Decidable p] [Decidable q] (h : q → p) {w : ℝ} (hw : 0 ≤ w) :
    (if p then 0 else w) ≤ if q then 0 else w := by
  by_cases hq : q
  · simp [hq, h hq]
  · by_cases hp : p <;> simp [hq, hp, hw]

theorem ex_mono {R R' : Finset Tri} (t : Tri)
    (h : ∀ u, triGraph.Adj t u → u ∈ R → u ∈ R') : ex R' t ≤ ex R t :=
  add_le_add (add_le_add (ite_mono (h _ (adj_across t)) zero_le_one)
    (ite_mono (h _ (adj_next t)) (by norm_num))) (ite_mono (h _ (adj_prev t)) (by norm_num))

theorem ex_nonneg (R : Finset Tri) (t : Tri) : 0 ≤ ex R t := by
  unfold ex
  split_ifs <;> norm_num

theorem ex_mono_add_one {R R' : Finset Tri} (t : Tri)
    (h : ∀ u, triGraph.Adj t u → u ∈ R → u ∈ R') (h1 : t.across ∈ R') (h2 : t.across ∉ R) :
    ex R' t + 1 ≤ ex R t := by
  have e1 := ite_mono (w := 1 / 2) (h _ (adj_next t)) (by norm_num)
  have e2 := ite_mono (w := 1 / 2) (h _ (adj_prev t)) (by norm_num)
  unfold ex
  rw [ite_eq_left h1, ite_eq_right h2]
  linarith

theorem ex_eq_zero {R : Finset Tri} (t : Tri) (h : ∀ u, triGraph.Adj t u → u ∈ R) : ex R t = 0 := by
  simp [ex, h _ (adj_across t), h _ (adj_next t), h _ (adj_prev t)]

/-- The box as a finite set. -/
def box (N : ℕ) : Finset Tri := Finset.Ico (-(N : ℤ)) N ×ˢ Finset.Ico (-(N : ℤ)) N ×ˢ Finset.univ

theorem mem_box (N : ℕ) (t : Tri) : t ∈ box N ↔ InBox N t := by
  simp only [box, mem_product, mem_Ico, mem_univ, and_true, InBox]
  tauto

theorem card_box (N : ℕ) : (box N).card = 16 * N ^ 2 := by
  have h : (Finset.univ : Finset Side).card = 4 := by decide
  rw [box, card_product, card_product, h, Int.card_Ico]
  have : ((N : ℤ) - -N).toNat = 2 * N := by omega
  rw [this]
  ring

open Classical in
/-- The filled set as a finite set. -/
noncomputable def fill (N : ℕ) (C : Finset Tri) : Finset Tri :=
  (box N).filter fun t => t ∈ fillSet N (C : Set Tri)

theorem coe_fill {N : ℕ} {C : Finset Tri} (hC : C ⊆ box N) :
    ((fill N C : Finset Tri) : Set Tri) = fillSet N (C : Set Tri) := by
  ext t
  simp only [fill, coe_filter, Set.mem_ofPred_eq, mem_box, and_iff_right_iff_imp]
  exact fillSet_subset_box fun u hu => (mem_box N u).1 (hC hu)

theorem mem_fill {N : ℕ} {C : Finset Tri} (hC : C ⊆ box N) (t : Tri) :
    t ∈ fill N C ↔ t ∈ fillSet N (C : Set Tri) := by
  rw [← coe_fill hC, mem_coe]

theorem subset_fill {N : ℕ} {C : Finset Tri} (hC : C ⊆ box N) : C ⊆ fill N C := fun t ht =>
  (mem_fill hC t).2 (subset_fillSet (mem_coe.2 ht))

/-- Filling removes at least the ports `V` that are covered by it. -/
theorem triPerim_fill_add_le {N : ℕ} {C R₀ : Finset Tri} (hC : C ⊆ box N)
    (hcl : ∀ t ∈ C, ∀ u ∈ R₀, triGraph.Adj t u → u ∈ C) (V : Finset Tri) (hV : V ⊆ C)
    (hV1 : ∀ t ∈ V, t.across ∈ fill N C) (hV2 : ∀ t ∈ V, t.across ∉ R₀) :
    triPerim (fill N C) + V.card ≤ ∑ t ∈ C, ex R₀ t := by
  have h1 : triPerim (fill N C) = ∑ t ∈ C, ex (fill N C) t := by
    rw [triPerim_eq]
    refine (sum_subset (subset_fill hC) fun t ht htC => ex_eq_zero t fun u hu => ?_).symm
    by_contra h
    rw [mem_fill hC] at h ht
    exact htC (mem_coe.1 (mem_of_exposed ht hu h))
  have h2 : ((V.card : ℕ) : ℝ) = ∑ t ∈ C, if t ∈ V then (1 : ℝ) else 0 := by
    rw [sum_ite_mem, inter_eq_right.2 hV]
    simp
  rw [h1, h2, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  have hm : ∀ u, triGraph.Adj t u → u ∈ R₀ → u ∈ fill N C := fun u hu huR =>
    subset_fill hC (hcl t ht u huR hu)
  by_cases htV : t ∈ V
  · rw [ite_eq_left htV]
    exact ex_mono_add_one t hm (hV1 t htV) (hV2 t htV)
  · rw [ite_eq_right htV, add_zero]
    exact ex_mono t hm

open Classical in
/-- The component of `t` in `R₀`. -/
noncomputable def comp (R₀ : Finset Tri) (t : Tri) : Finset Tri :=
  R₀.filter fun u => Joined (R₀ : Set Tri) t u

theorem mem_comp {R₀ : Finset Tri} {t u : Tri} :
    u ∈ comp R₀ t ↔ Joined (R₀ : Set Tri) t u := by
  simp only [comp, mem_filter, and_iff_right_iff_imp]
  exact fun h => mem_coe.1 h.mem_right

theorem comp_eq {R₀ : Finset Tri} {t u : Tri} (h : u ∈ comp R₀ t) : comp R₀ u = comp R₀ t := by
  ext x
  rw [mem_comp] at h
  rw [mem_comp, mem_comp]
  exact ⟨h.trans, h.symm.trans⟩

/-- The rectangle is made of triangles of `R₀`. -/
def UnitRect.In (r : UnitRect) (R₀ : Finset Tri) : Prop :=
  ∀ i j, r.r.HasSquare i j → ∀ s, ((i, j, s) : Tri) ∈ R₀

theorem HasSquare.joined {r : LatRect} {S : Set Tri}
    (h : ∀ i j, r.HasSquare i j → ∀ s, ((i, j, s) : Tri) ∈ S) {i j i' j' : ℤ}
    (h1 : r.HasSquare i j) (h2 : r.HasSquare i' j') (s s' : Side) :
    Joined S (i, j, s) (i', j', s') := by
  obtain ⟨a1, a2, a3, a4⟩ := h1
  obtain ⟨b1, b2, b3, b4⟩ := h2
  have e1 : Joined S (i, j, s) (i', j, .S) := by
    rcases le_total i i' with hi | hi
    · exact joined_row hi (fun x h1 h2 => h x j ⟨by omega, by omega, a3, a4⟩) _ _
    · exact (joined_row hi (fun x h1 h2 => h x j ⟨by omega, by omega, a3, a4⟩) _ _).symm
  have e2 : Joined S (i', j, .S) (i', j', s') := by
    rcases le_total j j' with hi | hi
    · exact joined_col hi (fun x h1 h2 => h i' x ⟨b1, b2, by omega, by omega⟩) _ _
    · exact (joined_col hi (fun x h1 h2 => h i' x ⟨b1, b2, by omega, by omega⟩) _ _).symm
  exact e1.trans e2

theorem UnitRect.base_in {r : UnitRect} {R₀ : Finset Tri} (h : r.In R₀) : r.base ∈ R₀ :=
  h _ _ r.base_mem _

/-- One component, filled, with the rectangles in it. -/
theorem exists_piece {N : ℕ} {R₀ : Finset Tri} (hR : R₀ ⊆ box N) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (u : ι → UnitRect) (port : ι → Bool) (hin : ∀ a, (u a).In R₀)
    (hdis : ∀ a b, a ≠ b → ∀ i j, (u a).r.HasSquare i j → ¬ (u b).r.HasSquare i j)
    (C : Finset Tri) (o : Tri) (ho : o ∈ R₀) (hC : C = comp R₀ o)
    (A : Finset ι) (hA : ∀ a ∈ A, (u a).base ∈ C) :
    ∃ P : LatPacking A.card, P.area = ∑ a ∈ A, (u a).r.toMarked.area ∧
      P.cost ≤ 2 * (∑ t ∈ C, ex R₀ t) +
        (∑ a ∈ A, if port a = true ∧ (u a).base.across ∉ R₀ then (0 : ℝ) else 1) / 2 ∧
      P.R.card ≤ 16 * N ^ 2 := by
  classical
  have hCR : C ⊆ R₀ := by rw [hC]; exact filter_subset _ _
  have hCb : C ⊆ box N := hCR.trans hR
  have hcl : ∀ t ∈ C, ∀ v ∈ R₀, triGraph.Adj t v → v ∈ C := by
    intro t ht v hv htv
    rw [hC, mem_comp] at ht ⊢
    exact ht.step htv hv
  have hconn : ∀ a ∈ (C : Set Tri), ∀ b ∈ (C : Set Tri), Joined (C : Set Tri) a b := by
    intro a ha b hb
    have e : ((C : Finset Tri) : Set Tri) = {t | Joined (R₀ : Set Tri) o t} := by
      ext t
      rw [mem_coe, hC, mem_comp]
      rfl
    rw [e] at ha hb ⊢
    exact (Joined.self_class ha).symm.trans (Joined.self_class hb)
  have hne : (C : Set Tri).Nonempty := ⟨o, by rw [hC, mem_coe, mem_comp]; exact .refl ho⟩
  have hinj : ∀ a b, (u a).base = (u b).base → a = b := by
    intro a b hab
    by_contra h
    exact hdis a b h _ _ (u a).base_mem (by rw [hab]; exact (u b).base_mem)
  let fr : ι → Bool := fun a => port a && decide ((u a).base.across ∉ fill N C)
  let e : Fin A.card ≃ A := A.equivFin.symm
  have hrin : ∀ a ∈ A, ∀ i j, (u a).r.HasSquare i j → ∀ s, ((i, j, s) : Tri) ∈ C := by
    intro a ha i j hij s
    have h1 := hA a ha
    rw [hC, mem_comp] at h1 ⊢
    exact h1.trans (HasSquare.joined (hin a) (u a).base_mem hij _ _)
  let P : LatPacking A.card :=
    { R := fill N C
      rect := fun m => { (u (e m)).r with free := fr (e m) }
      conn := by rw [coe_fill hCb]; exact fillSet_connected hne hconn
      coconn := by
        rw [coe_fill hCb]
        exact fillSet_compl_connected fun t ht => (mem_box N t).1 (hCb ht)
      inside := fun m i j hij s => subset_fill hCb (hrin _ (e m).2 i j hij s)
      disjoint := fun m m' hm i j => hdis (e m) (e m')
        (fun h => hm (e.injective (Subtype.ext h))) i j
      freeEnd := fun m hm => by
        have h1 : fr (e m) = true := hm
        simp only [fr, Bool.and_eq_true, decide_eq_true_eq] at h1
        exact (u (e m)).freeEnd _ h1.2 }
  have hsum : ∀ f : ι → ℝ, ∑ m, f (e m) = ∑ a ∈ A, f a := by
    intro f
    rw [Equiv.sum_comp e (fun x : A => f x)]
    exact sum_coe_sort A f
  refine ⟨P, hsum fun a => (u a).r.toMarked.area, ?_, ?_⟩
  · have hcost : P.cost = 2 * triPerim (fill N C) + (∑ a ∈ A, if fr a then (0 : ℝ) else 1) / 2 := by
      rw [← hsum]
      unfold LatPacking.cost
      congr 2
      refine sum_congr rfl fun m _ => ?_
      show (if fr (e m) = true then (0 : ℝ) else _) = _
      split_ifs
      · rfl
      · exact (u (e m)).width_eq
    set V : Finset ι := A.filter fun a => (u a).base.across ∈ fill N C ∧ (u a).base.across ∉ R₀
    have hVcard : (V.image fun a => (u a).base).card = V.card :=
      card_image_of_injective _ fun a b h => hinj a b h
    have h1 := triPerim_fill_add_le hCb hcl (V.image fun a => (u a).base)
      (by
        intro t ht
        obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
        exact hA a (mem_filter.1 ha).1)
      (by
        intro t ht
        obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
        exact (mem_filter.1 ha).2.1)
      (by
        intro t ht
        obtain ⟨a, ha, rfl⟩ := mem_image.1 ht
        exact (mem_filter.1 ha).2.2)
    rw [hVcard] at h1
    have h2 : (V.card : ℝ) = ∑ a ∈ A,
        if (u a).base.across ∈ fill N C ∧ (u a).base.across ∉ R₀ then (1 : ℝ) else 0 := by
      rw [sum_boole]
    have h3 : (∑ a ∈ A, if fr a then (0 : ℝ) else 1) ≤
        (∑ a ∈ A, if port a = true ∧ (u a).base.across ∉ R₀ then (0 : ℝ) else 1) + V.card := by
      rw [h2, ← sum_add_distrib]
      refine sum_le_sum fun a _ => ?_
      by_cases h1 : port a = true <;> by_cases h2 : (u a).base.across ∈ fill N C <;>
        by_cases h3 : (u a).base.across ∈ R₀ <;> simp [fr, h1, h2, h3]
    rw [hcost]
    have h4 : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
    linarith
  · exact (card_filter_le _ _).trans (card_box N).le

/-- The whole assembly. -/
theorem exists_pieces {N : ℕ} {R₀ : Finset Tri} (hR : R₀ ⊆ box N) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (u : ι → UnitRect) (port : ι → Bool) (hin : ∀ a, (u a).In R₀)
    (hdis : ∀ a b, a ≠ b → ∀ i j, (u a).r.HasSquare i j → ¬ (u b).r.HasSquare i j) :
    ∃ (J : ℕ) (k : Fin J → ℕ) (P : ∀ j, LatPacking (k j)),
      ∑ j, (P j).area = ∑ a, (u a).r.toMarked.area ∧
      ∑ j, (P j).cost ≤ 2 * triPerim R₀ +
        (∑ a, if port a = true ∧ (u a).base.across ∉ R₀ then (0 : ℝ) else 1) / 2 ∧
      ∀ j, (P j).R.card ≤ 16 * N ^ 2 ∧ k j ≤ Fintype.card ι := by
  classical
  let cl : ι → Finset Tri := fun a => comp R₀ (u a).base
  let K : Finset (Finset Tri) := univ.image cl
  let A : Finset Tri → Finset ι := fun C => univ.filter fun a => cl a = C
  have hK : ∀ C ∈ K, ∃ o ∈ R₀, C = comp R₀ o := by
    intro C hC
    obtain ⟨a, -, rfl⟩ := mem_image.1 hC
    exact ⟨(u a).base, UnitRect.base_in (hin a), rfl⟩
  have hself : ∀ a, (u a).base ∈ cl a := fun a =>
    mem_comp.2 (Joined.refl (mem_coe.2 (UnitRect.base_in (hin a))))
  have hpiece : ∀ C ∈ K, ∃ P : LatPacking (A C).card,
      P.area = ∑ a ∈ A C, (u a).r.toMarked.area ∧
      P.cost ≤ 2 * (∑ t ∈ C, ex R₀ t) +
        (∑ a ∈ A C, if port a = true ∧ (u a).base.across ∉ R₀ then (0 : ℝ) else 1) / 2 ∧
      P.R.card ≤ 16 * N ^ 2 := by
    intro C hC
    obtain ⟨o, ho, h⟩ := hK C hC
    refine exists_piece hR u port hin hdis C o ho h (A C) fun a ha => ?_
    rw [← (mem_filter.1 ha).2]
    exact hself a
  let e : Fin K.card ≃ K := K.equivFin.symm
  choose P hP1 hP2 hP3 using hpiece
  have hsum : ∀ f : Finset Tri → ℝ, ∑ m, f (e m) = ∑ C ∈ K, f C := by
    intro f
    rw [Equiv.sum_comp e (fun x : K => f x)]
    exact sum_coe_sort K f
  have hfib : ∀ f : ι → ℝ, ∑ C ∈ K, ∑ a ∈ A C, f a = ∑ a, f a := fun f =>
    sum_fiberwise_of_maps_to (fun a _ => mem_image_of_mem cl (mem_univ a)) f
  refine ⟨K.card, fun m => (A (e m)).card, fun m => P (e m) (e m).2, ?_, ?_, ?_⟩
  · rw [← hfib, ← hsum]
    exact sum_congr rfl fun m _ => hP1 _ (e m).2
  · rw [← hfib]
    have h1 : ∑ C ∈ K, ∑ t ∈ C, ex R₀ t ≤ triPerim R₀ := by
      have hdisj : (K : Set (Finset Tri)).PairwiseDisjoint id := by
        intro C hC C' hC' hne
        rw [Function.onFun, id, id, Finset.disjoint_left]
        intro t ht ht'
        obtain ⟨o, -, rfl⟩ := hK C hC
        obtain ⟨o', -, rfl⟩ := hK C' hC'
        exact hne ((comp_eq ht).symm.trans (comp_eq ht'))
      have hb : ∑ t ∈ K.biUnion id, ex R₀ t = ∑ C ∈ K, ∑ t ∈ C, ex R₀ t := sum_biUnion hdisj
      rw [triPerim_eq, ← hb]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun t _ _ => ex_nonneg _ _
      intro t ht
      obtain ⟨C, hC, htC⟩ := mem_biUnion.1 ht
      obtain ⟨o, -, rfl⟩ := hK C hC
      exact (mem_filter.1 htC).1
    calc _ ≤ _ := sum_le_sum fun m _ => hP2 _ (e m).2
      _ = ∑ C ∈ K, (2 * (∑ t ∈ C, ex R₀ t) + (∑ a ∈ A C,
          if port a = true ∧ (u a).base.across ∉ R₀ then (0 : ℝ) else 1) / 2) :=
        hsum fun C => 2 * (∑ t ∈ C, ex R₀ t) + (∑ a ∈ A C,
          if port a = true ∧ (u a).base.across ∉ R₀ then (0 : ℝ) else 1) / 2
      _ = 2 * (∑ C ∈ K, ∑ t ∈ C, ex R₀ t) + (∑ C ∈ K, ∑ a ∈ A C,
          if port a = true ∧ (u a).base.across ∉ R₀ then (0 : ℝ) else 1) / 2 := by
        rw [sum_add_distrib, mul_sum, sum_div]
      _ ≤ _ := by linarith
  · intro m
    exact ⟨hP3 _ (e m).2, card_le_univ _⟩

end Round

end SquareRootLimitPolyominoSitePerimeter
