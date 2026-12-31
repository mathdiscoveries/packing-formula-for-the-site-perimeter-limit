/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Outline
public import Mathlib.Data.List.Chain

/-!
# Local cuts in an admissible set

A cut is made of crosses: a cell together with its four neighbours. Two moves are enough. The first
extends a cut by a cross that shares a tip with it and changes the excess `8 b - 3 p` by nothing. The
second starts a new cut whose first tip faces a cell outside, and costs two units. Both keep the set
admissible. The predicate `Cov` records that all even perimeters passed on the way are attained at the
same excess, up to a constant.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Finset

namespace Real

/-- The excess `8 b(P) - 3 p(P)`. -/
def exc (P : Finset (ℤ × ℤ)) : ℤ := 8 * (sitePerim P : ℤ) - 3 * (edgePerim P : ℤ)

/-- `P` is admissible with excess at most `B`, and every even perimeter from `lo` up to that of `P` occurs
with excess at most `B + 60`. -/
structure Cov (lo : ℕ) (B : ℤ) (P : Finset (ℤ × ℤ)) : Prop where
  adm : AdmissibleHoleFree P
  exc_le : exc P ≤ B
  cover : ∀ p : ℕ, Even p → lo ≤ p → p ≤ edgePerim P →
    ∃ P' : Finset (ℤ × ℤ), AdmissibleHoleFree P' ∧ edgePerim P' = p ∧ exc P' ≤ B + 60

theorem Cov.init {P : Finset (ℤ × ℤ)} (h : AdmissibleHoleFree P) : Cov (edgePerim P) (exc P) P :=
  ⟨h, le_rfl, fun p _ h1 h2 => ⟨P, h, le_antisymm h1 h2, by omega⟩⟩

theorem Cov.step {lo : ℕ} {B B' : ℤ} {P P' : Finset (ℤ × ℤ)} (h : Cov lo B P)
    (h' : AdmissibleHoleFree P') (hp : edgePerim P' ≤ edgePerim P + 10) (hB : B ≤ B')
    (he : exc P' ≤ B') : Cov lo B' P' := by
  refine ⟨h', he, fun p hpe hlo hle => ?_⟩
  by_cases hc : p ≤ edgePerim P
  · obtain ⟨P'', h1, h2, h3⟩ := h.cover p hpe hlo hc
    exact ⟨P'', h1, h2, by omega⟩
  · obtain ⟨r, hr⟩ := hpe
    obtain ⟨s, hs⟩ := edgePerim_even P
    obtain ⟨P'', h1, h2, h3⟩ := h.adm.exists_add (r - s)
    have h4 := h.exc_le
    refine ⟨P'', h1, by omega, ?_⟩
    unfold exc at h4 ⊢
    omega

theorem mem_nbrs_comm {c d : ℤ × ℤ} : c ∈ nbrs d ↔ d ∈ nbrs c := by
  rw [← cellGraph_adj, ← cellGraph_adj]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- One step inside a set of cells. -/
theorem reach_adj {s : Set (ℤ × ℤ)} {c d : ℤ × ℤ} (hc : c ∈ s) (hd : d ∈ s) (h : d ∈ nbrs c) :
    (cellGraph.induce s).Reachable ⟨c, hc⟩ ⟨d, hd⟩ :=
  SimpleGraph.Adj.reachable (show cellGraph.Adj c d from (cellGraph_adj _ _).2 h)

/-- A list of cells of `s`, each adjacent to the next, lies in one component of `s`. -/
theorem reach_list {s : Set (ℤ × ℤ)} : ∀ (l : List (ℤ × ℤ)) (_ : l.IsChain fun c d => d ∈ nbrs c)
    (hs : ∀ c ∈ l, c ∈ s) (c d : ℤ × ℤ) (hc : c ∈ l) (hd : d ∈ l),
    (cellGraph.induce s).Reachable ⟨c, hs c hc⟩ ⟨d, hs d hd⟩ := by
  intro l hl hs
  -- everything reaches the head
  have key : ∀ (l : List (ℤ × ℤ)) (a : ℤ × ℤ) (_ : (a :: l).IsChain fun c d => d ∈ nbrs c)
      (hs : ∀ c ∈ a :: l, c ∈ s) (c : ℤ × ℤ) (hc : c ∈ a :: l),
      (cellGraph.induce s).Reachable ⟨a, hs a List.mem_cons_self⟩ ⟨c, hs c hc⟩ := by
    intro l
    induction l with
    | nil =>
      intro a _ hs c hc
      exact reachable_of_eq (Subtype.ext (List.mem_singleton.1 hc).symm)
    | cons b l ih =>
      intro a hl hs c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact SimpleGraph.Reachable.refl _
      · rw [List.isChain_cons_cons] at hl
        exact (reach_adj _ (hs b (by simp)) hl.1).trans
          (ih b hl.2 (fun d hd => hs d (List.mem_cons_of_mem _ hd)) c hc)
  cases l with
  | nil => intro c _ hc; exact absurd hc List.not_mem_nil
  | cons a l =>
    intro c d hc hd
    exact (key l a hl hs c hc).symm.trans (key l a hl hs d hd)

/-- Cutting out `S`. The cells of `P` next to `S` are joined around it, and `S` is joined to the
outside. -/
theorem admissible_sdiff {P S : Finset (ℤ × ℤ)} (h : AdmissibleHoleFree P) (r v : ℤ × ℤ)
    (hr : r ∈ P \ S) (hv : v ∉ P)
    (hring : ∀ s ∈ S, ∀ c ∈ nbrs s, ∀ hc : c ∈ P \ S,
      (cellGraph.induce ((P \ S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Reachable ⟨c, hc⟩ ⟨r, hr⟩)
    (hout : ∀ s, ∀ hs : s ∈ ((P \ S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))ᶜ, s ∈ S →
      (cellGraph.induce (((P \ S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))ᶜ)).Reachable ⟨s, hs⟩
        ⟨v, fun hv' => hv (mem_sdiff.1 hv').1⟩) :
    AdmissibleHoleFree (P \ S) := by
  constructor
  · refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨r, hr⟩, ?_⟩
    have walk : ∀ (c d : (P : Set (ℤ × ℤ))) (_ : (cellGraph.induce (P : Set (ℤ × ℤ))).Walk c d)
        (_ : (d : ℤ × ℤ) = r) (hc : (c : ℤ × ℤ) ∈ P \ S),
        (cellGraph.induce ((P \ S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))).Reachable ⟨c, hc⟩ ⟨r, hr⟩ := by
      intro c d w
      induction w with
      | nil => intro hd hc; exact reachable_of_eq (Subtype.ext hd)
      | @cons a b _ hab _ ih =>
        intro hd hc
        have hab' : (b : ℤ × ℤ) ∈ nbrs a := (cellGraph_adj _ _).1 hab
        by_cases hb : (b : ℤ × ℤ) ∈ S
        · exact hring _ hb _ (mem_nbrs_comm.1 hab') hc
        · have hb' : (b : ℤ × ℤ) ∈ P \ S := mem_sdiff.2 ⟨b.2, hb⟩
          exact (reach_adj (s := ((P \ S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) hc hb' hab').trans
            (ih hd hb')
    rintro ⟨c, hc⟩
    obtain ⟨w⟩ := h.1.preconnected ⟨c, (mem_sdiff.1 hc).1⟩ ⟨r, (mem_sdiff.1 hr).1⟩
    exact (walk _ _ w rfl hc).symm
  · have hvs : v ∈ ((P \ S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))ᶜ := fun hv' => hv (mem_sdiff.1 hv').1
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨v, hvs⟩, ?_⟩
    have hsub : ((P : Set (ℤ × ℤ))ᶜ) ⊆ (((P \ S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))ᶜ) :=
      fun c hc hc' => hc (mem_sdiff.1 hc').1
    rintro ⟨c, hc⟩
    by_cases hcS : c ∈ S
    · exact (hout c hc hcS).symm
    · have hcP : c ∉ P := fun hcP => hc (mem_sdiff.2 ⟨hcP, hcS⟩)
      exact (h.2.preconnected ⟨v, hv⟩ ⟨c, hcP⟩).map (SimpleGraph.induceHomOfLE cellGraph hsub).toHom

theorem card_nbrs (c : ℤ × ℤ) : (nbrs c).card = 4 := by
  rw [nbrs, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  all_goals simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega

theorem self_notMem_nbrs (c : ℤ × ℤ) : c ∉ nbrs c := fun h =>
  ((cellGraph_adj c c).2 h).ne rfl

/-- The perimeter after one cell is removed. -/
theorem edgePerim_erase {P : Finset (ℤ × ℤ)} {q : ℤ × ℤ} (hq : q ∈ P) :
    edgePerim (P.erase q) + 2 * ((nbrs q).filter fun d => d ∉ P).card = edgePerim P + 4 := by
  have h1 : edgePerim P = ((nbrs q).filter fun d => d ∉ P).card +
      ∑ c ∈ P.erase q, ((nbrs c).filter fun d => d ∉ P).card :=
    (add_sum_erase P (fun c => ((nbrs c).filter fun d => d ∉ P).card) hq).symm
  have h2 : ∀ c ∈ P.erase q, ((nbrs c).filter fun d => d ∉ P.erase q).card =
      ((nbrs c).filter fun d => d ∉ P).card + if c ∈ nbrs q then 1 else 0 := by
    intro c _
    by_cases hc : c ∈ nbrs q
    · rw [ite_eq_left hc]
      have : (nbrs c).filter (fun d => d ∉ P.erase q) =
          insert q ((nbrs c).filter fun d => d ∉ P) := by
        ext d
        simp only [mem_filter, mem_insert, mem_erase, not_and]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hd : d = q
          · exact Or.inl hd
          · exact Or.inr ⟨h1, h2 hd⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨mem_nbrs_comm.1 hc, fun h => absurd rfl h⟩
          · exact ⟨h1, fun _ => h2⟩
      rw [this, card_insert_of_notMem (by simp [hq])]
    · rw [ite_eq_right hc, add_zero]
      congr 1
      refine filter_congr fun d hd => ?_
      rw [mem_erase, not_and]
      refine ⟨fun h => h ?_, fun h _ => h⟩
      rintro rfl
      exact hc (mem_nbrs_comm.1 hd)
  have h3 : edgePerim (P.erase q) = ∑ c ∈ P.erase q, ((nbrs c).filter fun d => d ∉ P).card +
      ((nbrs q).filter fun d => d ∈ P).card := by
    rw [edgePerim, sum_congr rfl h2, sum_add_distrib, ← card_filter]
    congr 2
    ext d
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h =>
      ⟨⟨fun hd => self_notMem_nbrs q (hd ▸ h.1), h.2⟩, h.1⟩⟩
  have h4 := card_filter_add_card_filter_not (s := nbrs q) (fun d => d ∈ P)
  rw [card_nbrs] at h4
  omega

/-- Only removed cells that still touch the set can become new sites. -/
theorem sitePerim_sdiff_le {P S A : Finset (ℤ × ℤ)}
    (hA : ∀ s ∈ S, ∀ c ∈ nbrs s, c ∈ P \ S → s ∈ A) :
    sitePerim (P \ S) ≤ sitePerim P + A.card := by
  unfold sitePerim
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro d hd
  rw [mem_sdiff, mem_biUnion] at hd
  obtain ⟨⟨c, hc, hdc⟩, hd'⟩ := hd
  rw [mem_union, mem_sdiff, mem_biUnion]
  by_cases hdP : d ∈ P
  · have hdS : d ∈ S := by
      by_contra h
      exact hd' (mem_sdiff.2 ⟨hdP, h⟩)
    exact Or.inr (hA d hdS c (mem_nbrs_comm.1 hdc) hc)
  · exact Or.inl ⟨⟨c, (mem_sdiff.1 hc).1, hdc⟩, hdP⟩

/-- The cells around the cross with centre `(x, y)`, in cyclic order, open towards the west. -/
def ring (x y : ℤ) : List (ℤ × ℤ) :=
  [(x - 1, y + 1), (x - 1, y + 2), (x, y + 2), (x + 1, y + 2), (x + 1, y + 1), (x + 2, y + 1),
    (x + 2, y), (x + 2, y - 1), (x + 1, y - 1), (x + 1, y - 2), (x, y - 2), (x - 1, y - 2),
    (x - 1, y - 1)]

theorem ring_isChain (x y : ℤ) : (ring x y).IsChain fun c d => d ∈ nbrs c := by
  simp only [ring, List.isChain_cons_cons, List.isChain_singleton, nbrs, mem_insert, mem_singleton,
    Prod.mk.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | omega | simp

/-- The cross without its western cell. -/
def cross4 (x y : ℤ) : Finset (ℤ × ℤ) := {(x, y), (x + 1, y), (x, y + 1), (x, y - 1)}

/-- The whole cross. -/
def cross5 (x y : ℤ) : Finset (ℤ × ℤ) := {(x, y), (x + 1, y), (x, y + 1), (x, y - 1), (x - 1, y)}

theorem mem_ring_iff {x y : ℤ} {c : ℤ × ℤ} : c ∈ ring x y ↔ (c.1 - x, c.2 - y) ∈ ring 0 0 := by
  simp only [ring, List.mem_cons, List.not_mem_nil, or_false, Prod.ext_iff]
  repeat' apply or_congr
  all_goals omega

theorem mem_cross4_iff {x y : ℤ} {c : ℤ × ℤ} :
    c ∈ cross4 x y ↔ (c.1 - x, c.2 - y) ∈ cross4 0 0 := by
  simp only [cross4, mem_insert, mem_singleton, Prod.ext_iff]
  repeat' apply or_congr
  all_goals omega

theorem mem_cross5_iff {x y : ℤ} {c : ℤ × ℤ} :
    c ∈ cross5 x y ↔ (c.1 - x, c.2 - y) ∈ cross5 0 0 := by
  simp only [cross5, mem_insert, mem_singleton, Prod.ext_iff]
  repeat' apply or_congr
  all_goals omega

theorem mem_nbrs_sub_iff {x y : ℤ} {s c : ℤ × ℤ} :
    c ∈ nbrs s ↔ (c.1 - x, c.2 - y) ∈ nbrs (s.1 - x, s.2 - y) := by
  simp only [nbrs, mem_insert, mem_singleton, Prod.ext_iff]
  repeat' apply or_congr
  all_goals omega

theorem ring_notMem_cross5 {x y : ℤ} {c : ℤ × ℤ} (hc : c ∈ ring x y) : c ∉ cross5 x y := by
  rw [mem_ring_iff] at hc
  rw [mem_cross5_iff]
  have key : ∀ c ∈ ring 0 0, c ∉ cross5 0 0 := by decide
  exact key _ hc

theorem cross4_subset (x y : ℤ) : cross4 x y ⊆ cross5 x y := by
  intro c
  simp only [cross4, cross5, mem_insert, mem_singleton]
  tauto

/-- A neighbour of the cross is in the cross, in the ring, or is the cell two steps west. -/
theorem nbrs_cross5 {x y : ℤ} {s c : ℤ × ℤ} (hs : s ∈ cross5 x y) (hc : c ∈ nbrs s) :
    c ∈ cross5 x y ∨ c ∈ ring x y ∨ c = (x - 2, y) := by
  rw [mem_cross5_iff] at hs ⊢
  rw [mem_nbrs_sub_iff (x := x) (y := y)] at hc
  have key : ∀ s ∈ cross5 0 0, ∀ c ∈ nbrs s, c ∈ cross5 0 0 ∨ c ∈ ring 0 0 ∨ c = (-2, 0) := by decide
  rw [mem_ring_iff]
  refine (key _ hs _ hc).imp_right (Or.imp_right fun h => ?_)
  rw [Prod.ext_iff] at h ⊢
  simp only at h ⊢
  omega

theorem nbrs_cross4 {x y : ℤ} {s c : ℤ × ℤ} (hs : s ∈ cross4 x y) (hc : c ∈ nbrs s) :
    c ∈ cross4 x y ∨ c ∈ ring x y ∨ c = (x - 1, y) := by
  rw [mem_cross4_iff] at hs ⊢
  rw [mem_nbrs_sub_iff (x := x) (y := y)] at hc
  have key : ∀ s ∈ cross4 0 0, ∀ c ∈ nbrs s, c ∈ cross4 0 0 ∨ c ∈ ring 0 0 ∨ c = (-1, 0) := by decide
  rw [mem_ring_iff]
  refine (key _ hs _ hc).imp_right (Or.imp_right fun h => ?_)
  rw [Prod.ext_iff] at h ⊢
  simp only at h ⊢
  omega

/-- The first move: a cross sharing its western cell with the outside. -/
theorem admissible_cross4 {P : Finset (ℤ × ℤ)} (h : AdmissibleHoleFree P) {x y : ℤ}
    (hv : (x - 1, y) ∉ P) (hr : ∀ c ∈ ring x y, c ∈ P) :
    AdmissibleHoleFree (P \ cross4 x y) := by
  have hr' : ∀ c ∈ ring x y, c ∈ P \ cross4 x y := fun c hc =>
    mem_sdiff.2 ⟨hr c hc, fun h' => ring_notMem_cross5 hc (cross4_subset _ _ h')⟩
  have h0 : (x + 2, y) ∈ ring x y := by simp [ring]
  refine admissible_sdiff h (x + 2, y) (x - 1, y) (hr' _ h0) hv ?_ ?_
  · intro s hs c hcs hc
    rcases nbrs_cross4 hs hcs with h1 | h1 | rfl
    · exact absurd h1 (mem_sdiff.1 hc).2
    · exact reach_list (s := ((P \ cross4 x y : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) _
        (ring_isChain x y) hr' c _ h1 h0
    · exact absurd (mem_sdiff.1 hc).1 hv
  · intro s hs hsS
    have hin : ∀ c : ℤ × ℤ, (c ∈ cross4 x y ∨ c = (x - 1, y)) →
        c ∈ ((P \ cross4 x y : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))ᶜ := by
      rintro c (hc | rfl) hc'
      · exact (mem_sdiff.1 hc').2 hc
      · exact hv (mem_sdiff.1 hc').1
    have hcen : (x, y) ∈ cross4 x y := by simp [cross4]
    have hlast := reach_adj (hin _ (Or.inl hcen)) (hin _ (Or.inr rfl)) (by simp [nbrs])
    by_cases hsc : s = (x, y)
    · subst hsc; exact hlast
    · refine (reach_adj (hin s (Or.inl hsS)) (hin _ (Or.inl hcen)) ?_).trans hlast
      simp only [cross4, mem_insert, mem_singleton] at hsS
      rcases hsS with rfl | rfl | rfl | rfl
      · exact absurd rfl hsc
      all_goals simp [nbrs]

/-- The second move: a whole cross facing a cell outside. -/
theorem admissible_cross5 {P : Finset (ℤ × ℤ)} (h : AdmissibleHoleFree P) {x y : ℤ}
    (hv : (x - 2, y) ∉ P) (hr : ∀ c ∈ ring x y, c ∈ P) :
    AdmissibleHoleFree (P \ cross5 x y) := by
  have hr' : ∀ c ∈ ring x y, c ∈ P \ cross5 x y := fun c hc =>
    mem_sdiff.2 ⟨hr c hc, ring_notMem_cross5 hc⟩
  have h0 : (x + 2, y) ∈ ring x y := by simp [ring]
  refine admissible_sdiff h (x + 2, y) (x - 2, y) (hr' _ h0) hv ?_ ?_
  · intro s hs c hcs hc
    rcases nbrs_cross5 hs hcs with h1 | h1 | rfl
    · exact absurd h1 (mem_sdiff.1 hc).2
    · exact reach_list (s := ((P \ cross5 x y : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) _
        (ring_isChain x y) hr' c _ h1 h0
    · exact absurd (mem_sdiff.1 hc).1 hv
  · intro s hs hsS
    have hin : ∀ c : ℤ × ℤ, (c ∈ cross5 x y ∨ c = (x - 2, y)) →
        c ∈ ((P \ cross5 x y : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))ᶜ := by
      rintro c (hc | rfl) hc'
      · exact (mem_sdiff.1 hc').2 hc
      · exact hv (mem_sdiff.1 hc').1
    have hcen : (x, y) ∈ cross5 x y := by simp [cross5]
    have harm : (x - 1, y) ∈ cross5 x y := by simp [cross5]
    have hlast := (reach_adj (hin _ (Or.inl hcen)) (hin _ (Or.inl harm)) (by simp [nbrs])).trans
      (reach_adj (hin _ (Or.inl harm)) (hin _ (Or.inr rfl)) (by
        simp only [nbrs, mem_insert, mem_singleton, Prod.mk.injEq]
        exact Or.inr (Or.inl ⟨by omega, trivial⟩)))
    by_cases hsc : s = (x, y)
    · subst hsc; exact hlast
    · refine (reach_adj (hin s (Or.inl hsS)) (hin _ (Or.inl hcen)) ?_).trans hlast
      simp only [cross5, mem_insert, mem_singleton] at hsS
      rcases hsS with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hsc
      all_goals simp [nbrs]

theorem card_filter_nbrs (P : Finset (ℤ × ℤ)) (x y : ℤ) :
    ((nbrs (x, y)).filter fun d => d ∉ P).card = (if (x + 1, y) ∈ P then 0 else 1) +
      (if (x - 1, y) ∈ P then 0 else 1) + (if (x, y + 1) ∈ P then 0 else 1) +
      (if (x, y - 1) ∈ P then 0 else 1) := by
  have h1 : (x + 1, y) ∉ ({(x - 1, y), (x, y + 1), (x, y - 1)} : Finset (ℤ × ℤ)) := by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega
  have h2 : (x - 1, y) ∉ ({(x, y + 1), (x, y - 1)} : Finset (ℤ × ℤ)) := by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega
  have h3 : (x, y + 1) ∉ ({(x, y - 1)} : Finset (ℤ × ℤ)) := by
    simp only [mem_singleton, Prod.mk.injEq]; omega
  rw [nbrs, card_filter, sum_insert h1, sum_insert h2, sum_insert h3, sum_singleton]
  simp only [ite_not]
  ring

theorem cross4_eq (P : Finset (ℤ × ℤ)) (x y : ℤ) :
    P \ cross4 x y = (((P.erase (x, y)).erase (x + 1, y)).erase (x, y + 1)).erase (x, y - 1) := by
  ext c
  simp only [cross4, mem_sdiff, mem_insert, mem_singleton, mem_erase]
  tauto

theorem cross5_eq (P : Finset (ℤ × ℤ)) (x y : ℤ) :
    P \ cross5 x y = (P \ cross4 x y).erase (x - 1, y) := by
  ext c
  simp only [cross4, cross5, mem_sdiff, mem_insert, mem_singleton, mem_erase]
  tauto

theorem edgePerim_cross4_aux {P : Finset (ℤ × ℤ)} {x y : ℤ} (hc : cross4 x y ⊆ P)
    (hr : ∀ c ∈ ring x y, c ∈ P) :
    edgePerim (P \ cross4 x y) + 2 * (if (x - 1, y) ∈ P then 0 else 1) = edgePerim P + 10 := by
  have m0 : (x, y) ∈ P := hc (by simp [cross4])
  have m1 : (x + 1, y) ∈ P := hc (by simp [cross4])
  have m2 : (x, y + 1) ∈ P := hc (by simp [cross4])
  have m3 : (x, y - 1) ∈ P := hc (by simp [cross4])
  have r1 : (x + 2, y) ∈ P := hr _ (by simp [ring])
  have r2 : (x + 1, y + 1) ∈ P := hr _ (by simp [ring])
  have r3 : (x + 1, y - 1) ∈ P := hr _ (by simp [ring])
  have r4 : (x, y + 2) ∈ P := hr _ (by simp [ring])
  have r5 : (x, y - 2) ∈ P := hr _ (by simp [ring])
  have r6 : (x - 1, y + 1) ∈ P := hr _ (by simp [ring])
  have r7 : (x - 1, y - 1) ∈ P := hr _ (by simp [ring])
  have e1 := edgePerim_erase m0
  have n1 : (x + 1, y) ∈ P.erase (x, y) := by simp [m1]
  have e2 := edgePerim_erase n1
  have n2 : (x, y + 1) ∈ (P.erase (x, y)).erase (x + 1, y) := by simp [m2]
  have e3 := edgePerim_erase n2
  have n3 : (x, y - 1) ∈ ((P.erase (x, y)).erase (x + 1, y)).erase (x, y + 1) := by
    simp only [mem_erase, ne_eq, Prod.mk.injEq, m3, and_true]; omega
  have e4 := edgePerim_erase n3
  rw [← cross4_eq] at e4
  rw [card_filter_nbrs] at e1 e2 e3 e4
  have a1 : x + 1 + 1 = x + 2 := by ring
  have a2 : y + 1 + 1 = y + 2 := by ring
  have a3 : y - 1 - 1 = y - 2 := by ring
  simp only [m1, m2, m3, ite_true] at e1
  simp only [mem_erase, ne_eq, Prod.mk.injEq, a1, r1, r2, r3, add_sub_cancel_right] at e2
  simp only [mem_erase, ne_eq, Prod.mk.injEq, a2, r2, r4, r6, add_sub_cancel_right] at e3
  simp only [mem_erase, ne_eq, Prod.mk.injEq, a3, r3, r5, r7, sub_add_cancel] at e4
  norm_num at e1 e2 e3 e4
  split_ifs at * <;> omega

theorem edgePerim_cross4 {P : Finset (ℤ × ℤ)} {x y : ℤ} (hc : cross4 x y ⊆ P)
    (hv : (x - 1, y) ∉ P) (hr : ∀ c ∈ ring x y, c ∈ P) :
    edgePerim (P \ cross4 x y) = edgePerim P + 8 := by
  have := edgePerim_cross4_aux hc hr
  rw [ite_eq_right hv] at this
  omega

theorem edgePerim_cross5 {P : Finset (ℤ × ℤ)} {x y : ℤ} (hc : cross5 x y ⊆ P)
    (hv : (x - 2, y) ∉ P) (hr : ∀ c ∈ ring x y, c ∈ P) :
    edgePerim (P \ cross5 x y) = edgePerim P + 10 := by
  have h1 := edgePerim_cross4_aux ((cross4_subset x y).trans hc) hr
  have hu : (x - 1, y) ∈ P := hc (by simp [cross5])
  have hu' : (x - 1, y) ∈ P \ cross4 x y := by
    rw [mem_sdiff]
    refine ⟨hu, ?_⟩
    simp only [cross4, mem_insert, mem_singleton, Prod.mk.injEq]; omega
  have h2 := edgePerim_erase hu'
  rw [← cross5_eq, card_filter_nbrs] at h2
  have b1 : (x - 1 + 1, y) ∉ P \ cross4 x y := by simp [cross4]
  have b2 : (x - 1 - 1, y) ∉ P \ cross4 x y := by
    rw [show x - 1 - 1 = x - 2 by ring]
    exact fun h => hv (mem_sdiff.1 h).1
  have b3 : (x - 1, y + 1) ∈ P \ cross4 x y := mem_sdiff.2
    ⟨hr _ (by simp [ring]), by simp only [cross4, mem_insert, mem_singleton, Prod.mk.injEq]; omega⟩
  have b4 : (x - 1, y - 1) ∈ P \ cross4 x y := mem_sdiff.2
    ⟨hr _ (by simp [ring]), by simp only [cross4, mem_insert, mem_singleton, Prod.mk.injEq]; omega⟩
  rw [ite_eq_right b1, ite_eq_right b2, ite_eq_left b3, ite_eq_left b4] at h2
  rw [ite_eq_left hu] at h1
  omega

theorem sitePerim_cross4 {P : Finset (ℤ × ℤ)} {x y : ℤ} (hv : (x - 1, y) ∉ P) :
    sitePerim (P \ cross4 x y) ≤ sitePerim P + 3 := by
  refine (sitePerim_sdiff_le (A := {(x + 1, y), (x, y + 1), (x, y - 1)}) ?_).trans
    (Nat.add_le_add_left card_le_three _)
  intro s hs c hcs hc
  simp only [cross4, mem_insert, mem_singleton] at hs ⊢
  rcases hs with rfl | h
  · exfalso
    rw [mem_sdiff] at hc
    simp only [nbrs, mem_insert, mem_singleton] at hcs
    rcases hcs with rfl | rfl | rfl | rfl
    · exact hc.2 (by simp [cross4])
    · exact hv hc.1
    · exact hc.2 (by simp [cross4])
    · exact hc.2 (by simp [cross4])
  · exact h

theorem sitePerim_cross5 {P : Finset (ℤ × ℤ)} {x y : ℤ} :
    sitePerim (P \ cross5 x y) ≤ sitePerim P + 4 := by
  refine (sitePerim_sdiff_le (A := {(x + 1, y), (x, y + 1), (x, y - 1), (x - 1, y)}) ?_).trans
    (Nat.add_le_add_left card_le_four _)
  intro s hs c hcs hc
  simp only [cross5, mem_insert, mem_singleton] at hs ⊢
  rcases hs with rfl | h
  · exfalso
    rw [mem_sdiff] at hc
    simp only [nbrs, mem_insert, mem_singleton] at hcs
    rcases hcs with rfl | rfl | rfl | rfl <;> exact hc.2 (by simp [cross5])
  · exact h

/-- The first move costs nothing. -/
theorem Cov.cross4 {lo : ℕ} {B : ℤ} {P : Finset (ℤ × ℤ)} (h : Cov lo B P) {x y : ℤ}
    (hc : Real.cross4 x y ⊆ P) (hv : (x - 1, y) ∉ P) (hr : ∀ c ∈ ring x y, c ∈ P) :
    Cov lo B (P \ Real.cross4 x y) ∧ edgePerim (P \ Real.cross4 x y) = edgePerim P + 8 := by
  have h1 := edgePerim_cross4 hc hv hr
  have h2 := sitePerim_cross4 (x := x) (y := y) hv
  have h3 := h.exc_le
  refine ⟨h.step (admissible_cross4 h.adm hv hr) (by omega) le_rfl ?_, h1⟩
  unfold exc at h3 ⊢
  omega

/-- The second move costs two. -/
theorem Cov.cross5 {lo : ℕ} {B : ℤ} {P : Finset (ℤ × ℤ)} (h : Cov lo B P) {x y : ℤ}
    (hc : Real.cross5 x y ⊆ P) (hv : (x - 2, y) ∉ P) (hr : ∀ c ∈ ring x y, c ∈ P) :
    Cov lo (B + 2) (P \ Real.cross5 x y) ∧ edgePerim (P \ Real.cross5 x y) = edgePerim P + 10 := by
  have h1 := edgePerim_cross5 hc hv hr
  have h2 := sitePerim_cross5 (P := P) (x := x) (y := y)
  have h3 := h.exc_le
  refine ⟨h.step (admissible_cross5 h.adm hv hr) (by omega) (by omega) ?_, h1⟩
  unfold exc at h3 ⊢
  omega

end Real

end SquareRootLimitPolyominoSitePerimeter
