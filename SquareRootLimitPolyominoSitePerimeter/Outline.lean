/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Cells and their neighbours

The elementary facts on admissible sets of cells: the edge perimeter is even and at least four, and a
row of cells is admissible, so every even perimeter from four on occurs.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Finset

theorem cellGraph_adj (c d : ℤ × ℤ) : cellGraph.Adj c d ↔ d ∈ nbrs c := by
  obtain ⟨a, b⟩ := c
  obtain ⟨x, y⟩ := d
  simp only [cellGraph, SimpleGraph.fromRel_adj, nbrs, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, ne_eq]
  omega

theorem reachable_of_eq {V : Type*} {G : SimpleGraph V} {a b : V} (h : a = b) :
    G.Reachable a b := h ▸ SimpleGraph.Reachable.refl _

theorem AdmissibleHoleFree.nonempty {P : Finset (ℤ × ℤ)} (h : AdmissibleHoleFree P) :
    P.Nonempty := by
  obtain ⟨⟨c, hc⟩⟩ := h.1.nonempty
  exact ⟨c, hc⟩

/-- The perimeter counted by direction. -/
theorem edgePerim_eq (P : Finset (ℤ × ℤ)) : edgePerim P =
    (P.filter fun c => (c.1 + 1, c.2) ∉ P).card + (P.filter fun c => (c.1 - 1, c.2) ∉ P).card +
    ((P.filter fun c => (c.1, c.2 + 1) ∉ P).card + (P.filter fun c => (c.1, c.2 - 1) ∉ P).card) := by
  simp only [card_filter, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  have h1 : (c.1 + 1, c.2) ∉ ({(c.1 - 1, c.2), (c.1, c.2 + 1), (c.1, c.2 - 1)} : Finset (ℤ × ℤ)) := by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega
  have h2 : (c.1 - 1, c.2) ∉ ({(c.1, c.2 + 1), (c.1, c.2 - 1)} : Finset (ℤ × ℤ)) := by
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega
  have h3 : (c.1, c.2 + 1) ∉ ({(c.1, c.2 - 1)} : Finset (ℤ × ℤ)) := by
    simp only [mem_singleton, Prod.mk.injEq]; omega
  rw [nbrs, card_filter, sum_insert h1, sum_insert h2, sum_insert h3, sum_singleton]
  ring

/-- As many cells are exposed to the east as to the west, and likewise in general for a shift. -/
theorem card_exposed_shift (P : Finset (ℤ × ℤ)) (u : ℤ × ℤ) :
    (P.filter fun c => c + u ∉ P).card = (P.filter fun c => c - u ∉ P).card := by
  have h1 := card_filter_add_card_filter_not (s := P) (fun c => c + u ∈ P)
  have h2 := card_filter_add_card_filter_not (s := P) (fun c => c - u ∈ P)
  have h3 : (P.filter fun c => c + u ∈ P).card = (P.filter fun c => c - u ∈ P).card := by
    refine card_bij (fun c _ => c + u) ?_ ?_ ?_
    · intro c hc
      rw [mem_filter] at hc ⊢
      exact ⟨hc.2, by rw [add_sub_cancel_right]; exact hc.1⟩
    · intro a _ b _ h
      exact add_right_cancel h
    · intro c hc
      rw [mem_filter] at hc
      exact ⟨c - u, mem_filter.2 ⟨hc.2, by rw [sub_add_cancel]; exact hc.1⟩, sub_add_cancel _ _⟩
  omega

theorem edgePerim_even (P : Finset (ℤ × ℤ)) : Even (edgePerim P) := by
  have h1 := card_exposed_shift P (1, 0)
  have h2 := card_exposed_shift P (0, 1)
  have e1 : ∀ c : ℤ × ℤ, c + (1, 0) = (c.1 + 1, c.2) := fun c => by ext <;> simp
  have e2 : ∀ c : ℤ × ℤ, c - (1, 0) = (c.1 - 1, c.2) := fun c => by ext <;> simp
  have e3 : ∀ c : ℤ × ℤ, c + (0, 1) = (c.1, c.2 + 1) := fun c => by ext <;> simp
  have e4 : ∀ c : ℤ × ℤ, c - (0, 1) = (c.1, c.2 - 1) := fun c => by ext <;> simp
  simp only [e1, e2] at h1
  simp only [e3, e4] at h2
  rw [edgePerim_eq, h1, h2]
  exact (Even.add_self _).add (Even.add_self _)

theorem four_le_edgePerim (P : Finset (ℤ × ℤ)) (hP : P.Nonempty) : 4 ≤ edgePerim P := by
  obtain ⟨e, he, hE⟩ := P.exists_max_image Prod.fst hP
  obtain ⟨w, hw, hW⟩ := P.exists_min_image Prod.fst hP
  obtain ⟨n, hn, hN⟩ := P.exists_max_image Prod.snd hP
  obtain ⟨s, hs, hS⟩ := P.exists_min_image Prod.snd hP
  rw [edgePerim_eq]
  have h1 : 0 < (P.filter fun c => (c.1 + 1, c.2) ∉ P).card :=
    card_pos.2 ⟨e, mem_filter.2 ⟨he, fun h => by have := hE _ h; simp at this⟩⟩
  have h2 : 0 < (P.filter fun c => (c.1 - 1, c.2) ∉ P).card :=
    card_pos.2 ⟨w, mem_filter.2 ⟨hw, fun h => by have := hW _ h; simp at this⟩⟩
  have h3 : 0 < (P.filter fun c => (c.1, c.2 + 1) ∉ P).card :=
    card_pos.2 ⟨n, mem_filter.2 ⟨hn, fun h => by have := hN _ h; simp at this⟩⟩
  have h4 : 0 < (P.filter fun c => (c.1, c.2 - 1) ∉ P).card :=
    card_pos.2 ⟨s, mem_filter.2 ⟨hs, fun h => by have := hS _ h; simp at this⟩⟩
  omega

/-- In a set of cells that contains the row `y`, any two cells of that row are joined. -/
theorem row_reachable (s : Set (ℤ × ℤ)) (y : ℤ) (hs : ∀ x : ℤ, (x, y) ∈ s) (a b : ℤ) :
    (cellGraph.induce s).Reachable ⟨(a, y), hs a⟩ ⟨(b, y), hs b⟩ := by
  have step : ∀ x : ℤ, (cellGraph.induce s).Reachable ⟨(x, y), hs x⟩ ⟨(x + 1, y), hs (x + 1)⟩ :=
    fun x => SimpleGraph.Adj.reachable (by
      show cellGraph.Adj _ _
      exact (cellGraph_adj _ _).2 (by simp [nbrs]))
  have key : ∀ (n : ℕ) (x : ℤ),
      (cellGraph.induce s).Reachable ⟨(x, y), hs x⟩ ⟨(x + n, y), hs _⟩ := by
    intro n x
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      have := step (x + n)
      simpa only [Nat.cast_succ, add_assoc] using this
  rcases le_total a b with h | h
  · have := key (b - a).toNat a
    simpa only [Int.toNat_of_nonneg (sub_nonneg.2 h), add_sub_cancel] using this
  · have := key (a - b).toNat b
    simpa only [Int.toNat_of_nonneg (sub_nonneg.2 h), add_sub_cancel] using this.symm

/-- In a set of cells that contains the column `x`, any two cells of that column are joined. -/
theorem col_reachable (s : Set (ℤ × ℤ)) (x : ℤ) (hs : ∀ y : ℤ, (x, y) ∈ s) (a b : ℤ) :
    (cellGraph.induce s).Reachable ⟨(x, a), hs a⟩ ⟨(x, b), hs b⟩ := by
  have step : ∀ y : ℤ, (cellGraph.induce s).Reachable ⟨(x, y), hs y⟩ ⟨(x, y + 1), hs (y + 1)⟩ :=
    fun y => SimpleGraph.Adj.reachable (by
      show cellGraph.Adj _ _
      exact (cellGraph_adj _ _).2 (by simp [nbrs]))
  have key : ∀ (n : ℕ) (y : ℤ),
      (cellGraph.induce s).Reachable ⟨(x, y), hs y⟩ ⟨(x, y + n), hs _⟩ := by
    intro n y
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      have := step (y + n)
      simpa only [Nat.cast_succ, add_assoc] using this
  rcases le_total a b with h | h
  · have := key (b - a).toNat a
    simpa only [Int.toNat_of_nonneg (sub_nonneg.2 h), add_sub_cancel] using this
  · have := key (a - b).toNat b
    simpa only [Int.toNat_of_nonneg (sub_nonneg.2 h), add_sub_cancel] using this.symm

/-- Adding a cell with exactly one neighbour in `P`, just above the top row, keeps `P` admissible. This
is the step by which every larger even perimeter is reached. -/
theorem AdmissibleHoleFree.insert_top {P : Finset (ℤ × ℤ)} (h : AdmissibleHoleFree P) {x y : ℤ}
    (hc : (x, y) ∈ P) (htop : ∀ c ∈ P, c.2 ≤ y) :
    AdmissibleHoleFree (insert (x, y + 1) P) := by
  have hout : ∀ c : ℤ × ℤ, y < c.2 → c ∉ P := fun c hy hcP => absurd (htop c hcP) (not_le.2 hy)
  constructor
  · -- the new cell hangs on `(x, y)`
    have hsub : (P : Set (ℤ × ℤ)) ⊆ (insert (x, y + 1) P : Finset (ℤ × ℤ)) := by simp
    refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨⟨(x, y), by simp [hc]⟩, ?_⟩
    rintro ⟨d, hd⟩
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hd) with rfl | hdP
    · refine SimpleGraph.Adj.reachable ?_
      show cellGraph.Adj _ _
      exact (cellGraph_adj _ _).2 (by simp [nbrs])
    · exact (h.1.preconnected ⟨(x, y), hc⟩ ⟨d, hdP⟩).map
        (SimpleGraph.induceHomOfLE cellGraph hsub).toHom
  · set s : Set (ℤ × ℤ) := ((insert (x, y + 1) P : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))ᶜ with hs
    have hms : ∀ c : ℤ × ℤ, c ∈ s ↔ c ≠ (x, y + 1) ∧ c ∉ P := by
      intro c; simp [hs]
    have hrow : ∀ a : ℤ, (a, y + 2) ∈ s := fun a =>
      (hms _).2 ⟨by simp, hout _ (by simp)⟩
    have adj : ∀ (c d : ℤ × ℤ) (hc : c ∈ s) (hd : d ∈ s), d ∈ nbrs c →
        (cellGraph.induce s).Reachable ⟨c, hc⟩ ⟨d, hd⟩ := fun c d hc hd hcd =>
      SimpleGraph.Adj.reachable (show cellGraph.Adj _ _ from (cellGraph_adj _ _).2 hcd)
    have hbase : ∀ a b : ℤ, (cellGraph.induce s).Reachable ⟨(a, y + 2), hrow a⟩ ⟨(b, y + 2), hrow b⟩ :=
      row_reachable s (y + 2) hrow
    -- a neighbour of the new cell reaches the row above
    have hnear : ∀ (d : ℤ × ℤ) (hd : d ∈ s), d ∈ nbrs (x, y + 1) →
        (cellGraph.induce s).Reachable ⟨d, hd⟩ ⟨(0, y + 2), hrow 0⟩ := by
      intro d hd hdn
      simp only [nbrs, Finset.mem_insert, Finset.mem_singleton] at hdn
      rcases hdn with rfl | rfl | rfl | rfl
      · exact (adj _ (x + 1, y + 2) hd (hrow _) (by simp [nbrs, add_assoc])).trans (hbase _ _)
      · exact (adj _ (x - 1, y + 2) hd (hrow _) (by simp [nbrs, add_assoc])).trans (hbase _ _)
      · have : ((x, y + 1 + 1) : ℤ × ℤ) = (x, y + 2) := by ext <;> simp [add_assoc]
        exact (reachable_of_eq (Subtype.ext this)).trans (hbase x 0)
      · exact absurd (by simpa using hc) ((hms _).1 hd).2
    refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨⟨(0, y + 2), hrow 0⟩, ?_⟩
    -- walk in the old complement towards the row above and stop next to the new cell
    have walk : ∀ (c d : ((P : Set (ℤ × ℤ))ᶜ : Set (ℤ × ℤ)))
        (w : (cellGraph.induce ((P : Set (ℤ × ℤ))ᶜ)).Walk c d) (_ : (d : ℤ × ℤ) = (0, y + 2))
        (hcs : (c : ℤ × ℤ) ∈ s),
        (cellGraph.induce s).Reachable ⟨c, hcs⟩ ⟨(0, y + 2), hrow 0⟩ := by
      intro c d w
      induction w with
      | nil =>
        intro hd hcs
        exact reachable_of_eq (Subtype.ext hd)
      | @cons u v w' huv _ ih =>
        intro hd hcs
        have huv' : (v : ℤ × ℤ) ∈ nbrs u := (cellGraph_adj _ _).1 huv
        by_cases hv : (v : ℤ × ℤ) = (x, y + 1)
        · refine hnear _ hcs ?_
          have : cellGraph.Adj (v : ℤ × ℤ) u := (SimpleGraph.Adj.symm huv)
          rw [hv] at this
          exact (cellGraph_adj _ _).1 this
        · have hvs : (v : ℤ × ℤ) ∈ s := (hms _).2 ⟨hv, v.2⟩
          exact (adj _ _ hcs hvs huv').trans (ih hd hvs)
    rintro ⟨c, hcs⟩
    have hcP : c ∉ P := ((hms _).1 hcs).2
    obtain ⟨w⟩ := h.2.preconnected ⟨c, hcP⟩ ⟨(0, y + 2), hout _ (by simp)⟩
    exact (walk _ _ w rfl hcs).symm

theorem edgePerim_insert_top {P : Finset (ℤ × ℤ)} {x y : ℤ}
    (hc : (x, y) ∈ P) (htop : ∀ c ∈ P, c.2 ≤ y) :
    edgePerim (insert (x, y + 1) P) = edgePerim P + 2 := by
  have hout : ∀ c : ℤ × ℤ, y < c.2 → c ∉ P := fun c hy hcP => absurd (htop c hcP) (not_le.2 hy)
  have hnew : (x, y + 1) ∉ P := hout _ (by simp)
  rw [edgePerim, sum_insert hnew]
  have hfirst : ((nbrs (x, y + 1)).filter fun d => d ∉ insert (x, y + 1) P).card = 3 := by
    have : (nbrs (x, y + 1)).filter (fun d => d ∉ insert (x, y + 1) P) =
        {(x + 1, y + 1), (x - 1, y + 1), (x, y + 2)} := by
      ext d
      simp only [nbrs, mem_filter, mem_insert, mem_singleton, not_or]
      constructor
      · rintro ⟨rfl | rfl | rfl | rfl, h1, h2⟩
        · simp
        · simp
        · simp [add_assoc]
        · exact absurd (by simpa using hc) h2
      · rintro (rfl | rfl | rfl)
        · exact ⟨by simp, by simp, hout _ (by simp)⟩
        · exact ⟨by simp, by simp, hout _ (by simp)⟩
        · exact ⟨by simp [add_assoc], by simp, hout _ (by simp)⟩
    rw [this, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp
    · simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega
  rw [hfirst]
  have hrest : ∑ c ∈ P, ((nbrs c).filter fun d => d ∉ insert (x, y + 1) P).card + 1 =
      ∑ c ∈ P, ((nbrs c).filter fun d => d ∉ P).card := by
    rw [← add_sum_erase P _ hc, ← add_sum_erase P (fun c => ((nbrs c).filter fun d => d ∉ P).card) hc]
    have h1 : ((nbrs (x, y)).filter fun d => d ∉ insert (x, y + 1) P).card + 1 =
        ((nbrs (x, y)).filter fun d => d ∉ P).card := by
      have : (nbrs (x, y)).filter (fun d => d ∉ P) =
          insert (x, y + 1) ((nbrs (x, y)).filter fun d => d ∉ insert (x, y + 1) P) := by
        ext d
        simp only [mem_filter, mem_insert, not_or]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases hd : d = (x, y + 1)
          · exact Or.inl hd
          · exact Or.inr ⟨h1, hd, h2⟩
        · rintro (rfl | ⟨h1, -, h2⟩)
          · exact ⟨by simp [nbrs], hnew⟩
          · exact ⟨h1, h2⟩
      rw [this, card_insert_of_notMem (by simp)]
    have h2 : ∑ c ∈ P.erase (x, y), ((nbrs c).filter fun d => d ∉ insert (x, y + 1) P).card =
        ∑ c ∈ P.erase (x, y), ((nbrs c).filter fun d => d ∉ P).card := by
      refine sum_congr rfl fun c hcP => ?_
      congr 1
      refine filter_congr fun d hd => ?_
      rw [mem_insert, not_or]
      refine and_iff_right ?_
      rintro rfl
      obtain ⟨hne, hcP'⟩ := mem_erase.1 hcP
      have hy := htop c hcP'
      obtain ⟨c1, c2⟩ := c
      simp only [nbrs, mem_insert, mem_singleton, Prod.mk.injEq] at hd
      exact hne (by ext <;> simp only <;> simp only at hy <;> omega)
    rw [h2]
    omega
  have e : edgePerim P = ∑ c ∈ P, ((nbrs c).filter fun d => d ∉ P).card := rfl
  omega

/-- The site perimeter grows by at most two when a cell is added on top. -/
theorem sitePerim_insert_top_le {P : Finset (ℤ × ℤ)} {x y : ℤ}
    (hc : (x, y) ∈ P) (htop : ∀ c ∈ P, c.2 ≤ y) :
    sitePerim (insert (x, y + 1) P) ≤ sitePerim P + 2 := by
  have hout : ∀ c : ℤ × ℤ, y < c.2 → c ∉ P := fun c hy hcP => absurd (htop c hcP) (not_le.2 hy)
  have hsub : (insert (x, y + 1) P).biUnion nbrs \ insert (x, y + 1) P ⊆
      (P.biUnion nbrs \ P).erase (x, y + 1) ∪ {(x + 1, y + 1), (x - 1, y + 1), (x, y + 2)} := by
    intro d hd
    rw [mem_sdiff, mem_biUnion, mem_insert, not_or] at hd
    obtain ⟨⟨c, hcP, hdc⟩, hne, hdP⟩ := hd
    rw [mem_union, mem_erase, mem_sdiff, mem_biUnion]
    rcases mem_insert.1 hcP with rfl | hcP
    · simp only [nbrs, mem_insert, mem_singleton] at hdc
      rcases hdc with rfl | rfl | rfl | rfl
      · right; simp
      · right; simp
      · right; simp [add_assoc]
      · exact absurd (by simpa using hc) hdP
    · exact Or.inl ⟨hne, ⟨c, hcP, hdc⟩, hdP⟩
  have hmem : (x, y + 1) ∈ P.biUnion nbrs \ P :=
    mem_sdiff.2 ⟨mem_biUnion.2 ⟨(x, y), hc, by simp [nbrs]⟩, hout _ (by simp)⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le ((P.biUnion nbrs \ P).erase (x, y + 1))
    ({(x + 1, y + 1), (x - 1, y + 1), (x, y + 2)} : Finset (ℤ × ℤ))
  have h3 := card_erase_of_mem hmem
  have h4 : ({(x + 1, y + 1), (x - 1, y + 1), (x, y + 2)} : Finset (ℤ × ℤ)).card ≤ 3 := card_le_three
  have h5 : 0 < (P.biUnion nbrs \ P).card := card_pos.2 ⟨_, hmem⟩
  unfold sitePerim
  omega

/-- From an admissible set one gets another whose perimeter is larger by two. -/
theorem AdmissibleHoleFree.exists_add_two {P : Finset (ℤ × ℤ)} (h : AdmissibleHoleFree P) :
    ∃ P' : Finset (ℤ × ℤ), AdmissibleHoleFree P' ∧ edgePerim P' = edgePerim P + 2 ∧
      sitePerim P' ≤ sitePerim P + 2 := by
  obtain ⟨⟨x, y⟩, hc, htop⟩ := P.exists_max_image Prod.snd h.nonempty
  exact ⟨_, h.insert_top hc htop, edgePerim_insert_top hc htop, sitePerim_insert_top_le hc htop⟩

theorem AdmissibleHoleFree.exists_add {P : Finset (ℤ × ℤ)} (h : AdmissibleHoleFree P) (j : ℕ) :
    ∃ P' : Finset (ℤ × ℤ), AdmissibleHoleFree P' ∧ edgePerim P' = edgePerim P + 2 * j ∧
      sitePerim P' ≤ sitePerim P + 2 * j := by
  induction j with
  | zero => exact ⟨P, h, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨P', h1, h2, h3⟩ := ih
    obtain ⟨P'', h4, h5, h6⟩ := h1.exists_add_two
    exact ⟨P'', h4, by omega, by omega⟩

/-- A single cell is admissible. -/
theorem admissible_singleton : AdmissibleHoleFree {(0, 0)} := by
  have hr : ∀ y : ℤ, y ≠ 0 → ∀ x : ℤ, (x, y) ∈ ((({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))ᶜ) := by
    intro y hy x; simp [hy]
  have hc : ∀ x : ℤ, x ≠ 0 → ∀ y : ℤ, (x, y) ∈ ((({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))ᶜ) := by
    intro x hx y; simp [hx]
  have main : ∀ c : ((({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))ᶜ : Set (ℤ × ℤ)),
      (cellGraph.induce ((({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))ᶜ)).Reachable c
        ⟨(1, 1), hr 1 one_ne_zero 1⟩ := by
    rintro ⟨⟨x, y⟩, h⟩
    by_cases hy : y = 0
    · have hx : x ≠ 0 := by rintro rfl; subst hy; simp at h
      exact (col_reachable _ x (hc x hx) y 1).trans (row_reachable _ 1 (hr 1 one_ne_zero) x 1)
    · exact (row_reachable _ y (hr y hy) x 1).trans (col_reachable _ 1 (hc 1 one_ne_zero) y 1)
  refine ⟨?_, ?_⟩
  · have : Subsingleton ((({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) := by
      rw [Finset.coe_singleton]; infer_instance
    have : Nonempty ((({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) := ⟨⟨(0, 0), by simp⟩⟩
    exact ⟨fun a b => by rw [Subsingleton.elim a b]⟩
  · have : Nonempty ((({(0, 0)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))ᶜ : Set (ℤ × ℤ)) :=
      ⟨⟨(1, 1), hr 1 one_ne_zero 1⟩⟩
    exact ⟨fun a b => (main a).trans (main b).symm⟩

theorem exists_admissible_of_even {p : ℕ} (he : Even p) (h4 : 4 ≤ p) :
    ∃ P : Finset (ℤ × ℤ), AdmissibleHoleFree P ∧ edgePerim P = p := by
  obtain ⟨P, h1, h2, -⟩ := admissible_singleton.exists_add ((p - 4) / 2)
  have h3 : edgePerim {(0, 0)} = 4 := by decide
  obtain ⟨r, rfl⟩ := he
  exact ⟨P, h1, by omega⟩

/-- `B(p)` is attained. -/
theorem minSitePerim_isLeast {p : ℕ} (he : Even p) (h4 : 4 ≤ p) :
    IsLeast {b : ℕ | ∃ P : Finset (ℤ × ℤ),
      AdmissibleHoleFree P ∧ edgePerim P = p ∧ sitePerim P = b} (minSitePerim p) := by
  obtain ⟨P, h1, h2⟩ := exists_admissible_of_even he h4
  exact ⟨Nat.sInf_mem ⟨sitePerim P, P, h1, h2, rfl⟩, fun b hb => Nat.sInf_le hb⟩

theorem minSitePerim_le {P : Finset (ℤ × ℤ)} (h : AdmissibleHoleFree P) :
    minSitePerim (edgePerim P) ≤ sitePerim P :=
  Nat.sInf_le ⟨P, h, rfl, rfl⟩

end SquareRootLimitPolyominoSitePerimeter
