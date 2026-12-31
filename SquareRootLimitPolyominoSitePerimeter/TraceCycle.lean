/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.TraceGrid
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Trails

/-!
# The boundary edges form one cycle

If a finite set of triangles and its complement are both connected across common edges, then the edges
between them are the edges of one simple cycle.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Trace

open Finset SimpleGraph

/-- No vertex is the end of only one boundary edge. -/
theorem exists_other (R : Finset Tri) {e : Edge} (he : e ∈ bdry R) {v : Vert} (hv : e ∈ incid v) :
    ∃ e' ∈ bdry R, e' ∈ incid v ∧ e' ≠ e := by
  by_contra! hcon
  have h1 := sum_incid_coboundary (fun t => if t ∈ R then 1 else 0) v
  have h2 : ∀ e : Edge, ((if lft e ∈ R then 1 else 0) + (if rgt e ∈ R then 1 else 0) : ZMod 2) =
      if e ∈ bdry R then 1 else 0 := by
    intro e
    simp only [mem_bdry]
    by_cases h : lft e ∈ R <;> by_cases h' : rgt e ∈ R <;> simp [h, h']
    rfl
  simp only [h2] at h1
  rw [sum_eq_single e (fun e' h h' => ite_eq_right fun hb => h' (hcon e' hb h)) (fun h => absurd hv h),
    ite_eq_left he] at h1
  exact one_ne_zero h1

/-- The graph of the boundary edges. -/
def bdryGraph (R : Finset Tri) : SimpleGraph Vert := fromEdgeSet (ends '' (bdry R : Set Edge))

theorem bdryGraph_adj (R : Finset Tri) (a b : Vert) :
    (bdryGraph R).Adj a b ↔ ∃ e ∈ bdry R, ends e = s(a, b) := by
  rw [bdryGraph, fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e, he, h⟩, -⟩
    exact ⟨e, he, h⟩
  · rintro ⟨e, he, h⟩
    refine ⟨⟨e, he, h⟩, ?_⟩
    rintro rfl
    rw [ends, Sym2.eq_iff] at h
    rcases h with h | h <;> exact src_ne_tgt e (h.1.trans h.2.symm)

theorem ends_mem_edgeSet (R : Finset Tri) (e : Edge) : ends e ∈ (bdryGraph R).edgeSet ↔ e ∈ bdry R := by
  rw [ends, mem_edgeSet, bdryGraph_adj]
  constructor
  · rintro ⟨e', he', h⟩
    rwa [← ends_injective h]
  · exact fun h => ⟨e, h, rfl⟩

theorem mem_ends (e : Edge) (v : Vert) : v ∈ ends e ↔ e ∈ incid v := by
  rw [ends, Sym2.mem_iff, mem_incid]

theorem exists_ends_eq (R : Finset Tri) {z : Sym2 Vert} (hz : z ∈ (bdryGraph R).edgeSet) :
    ∃ e ∈ bdry R, ends e = z := by
  induction z using Sym2.ind with
  | _ a b => exact (bdryGraph_adj R a b).1 hz

theorem exists_isCycle (R : Finset Tri) (hR : (bdry R).Nonempty) :
    ∃ (v : Vert) (c : (bdryGraph R).Walk v v), c.IsCycle := by
  by_contra! hcon
  have hac : (bdryGraph R).IsAcyclic := fun v c => hcon v c
  have : Finite (bdryGraph R).edgeSet := by
    refine Set.Finite.subset ((bdry R).finite_toSet.image ends) fun z hz => ?_
    obtain ⟨e, he, h⟩ := exists_ends_eq R hz
    exact ⟨e, he, h⟩
  have : Nonempty Vert := ⟨(0, 0, false)⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length (bdryGraph R)
  have hnil : ¬ p.Nil := by
    obtain ⟨e, he⟩ := hR
    have h := (ends_mem_edgeSet R e).2 he
    rw [ends, mem_edgeSet] at h
    have h1 := hmax _ _ (Walk.cons h Walk.nil) (by simp [src_ne_tgt])
    rw [Walk.not_nil_iff_lt_length]
    simp only [Walk.length_cons, Walk.length_nil] at h1
    omega
  obtain ⟨e, he, hes⟩ := (bdryGraph_adj R _ _).1 (p.adj_snd hnil)
  obtain ⟨e', he', hu, hne⟩ := exists_other R he
    ((mem_ends e u).1 (hes ▸ Sym2.mem_mk_left _ _))
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 ((mem_ends e' u).2 hu)
  have hadj : (bdryGraph R).Adj u w := (bdryGraph_adj R _ _).2 ⟨e', he', hw⟩
  have hsupp : w ∈ p.support := by
    by_contra hns
    have h1 := hmax _ _ (Walk.cons hadj.symm p) ((Walk.cons_isPath_iff _ _).2 ⟨hp, hns⟩)
    rw [Walk.length_cons] at h1
    omega
  have := hac.eq_snd_of_adj_start hp hadj hsupp
  exact hne (ends_injective (by rw [hw, hes, this]))

/-- A function on triangles that does not change along the steps inside a connected set is constant
there. -/
theorem const_of_connected {α : Type*} (w : Tri → α) (A : Set Tri) (hA : (triGraph.induce A).Connected)
    (h : ∀ e, lft e ∈ A → rgt e ∈ A → w (lft e) = w (rgt e)) {t u : Tri} (ht : t ∈ A) (hu : u ∈ A) :
    w t = w u := by
  have key : ∀ a b : A, (triGraph.induce A).Walk a b → w a = w b := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons a b c hab p ih =>
      refine Eq.trans ?_ ih
      obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_edge_of_adj (SimpleGraph.induce_adj.1 hab)
      · rw [← h1, ← h2]
        exact h e (h1 ▸ a.2) (h2 ▸ b.2)
      · rw [← h1, ← h2]
        exact (h e (h1 ▸ b.2) (h2 ▸ a.2)).symm
  obtain ⟨p⟩ := hA.preconnected ⟨t, ht⟩ ⟨u, hu⟩
  exact key _ _ p

/-- A triangle farthest to the west gives a boundary edge. -/
theorem bdry_nonempty {R : Finset Tri} (hR : R.Nonempty) : (bdry R).Nonempty := by
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  have h : ∀ e, lft e ∈ R ↔ rgt e ∈ R := by
    intro e
    have := (mem_bdry R e).not.1 (by rw [hcon]; exact notMem_empty e)
    tauto
  obtain ⟨⟨i, j, s⟩, ht, hmin⟩ := exists_min_image R (fun t => t.1) hR
  have hW : (i, j, Side.W) ∈ R := by
    cases s
    · exact (h (i, j, .sw)).2 ht
    · exact (h (i, j, .sw)).2 ((h (i, j, .se)).2 ht)
    · exact (h (i, j, .nw)).1 ht
    · exact ht
  have := hmin _ ((h (i, j, .v)).1 hW)
  simp only [rgt] at this
  omega

/-- A cycle has an even number of edges at each vertex. -/
theorem sum_incid_cycle {R : Finset Tri} {v₀ : Vert} {c : (bdryGraph R).Walk v₀ v₀} (hc : c.IsCycle)
    (v : Vert) : ∑ e ∈ incid v, (if ends e ∈ c.edges then 1 else 0 : ZMod 2) = 0 := by
  have h1 := (hc.isTrail.even_countP_edges_iff v).2 fun h => absurd rfl h
  rw [sum_boole, ZMod.natCast_eq_zero_iff_even]
  convert h1 using 1
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hc.isTrail.edges_nodup.filter _),
    ← card_image_of_injective _ ends_injective]
  congr 1
  ext z
  simp only [mem_image, mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨h2, h3⟩, rfl⟩
    exact ⟨h3, (mem_ends e v).2 h2⟩
  · rintro ⟨h2, h3⟩
    obtain ⟨e, -, rfl⟩ := exists_ends_eq R (c.edges_subset_edgeSet h2)
    exact ⟨e, ⟨(mem_ends e v).1 h3, h2⟩, rfl⟩

/-- The boundary edges are the edges of one cycle: any cycle of boundary edges separates two classes of
triangles, and these can only be the set and its complement. -/
theorem exists_cycle_eq_bdry (R : Finset Tri) (h1 : (triGraph.induce (R : Set Tri)).Connected)
    (h2 : (triGraph.induce ((R : Set Tri)ᶜ)).Connected) :
    ∃ (v : Vert) (c : (bdryGraph R).Walk v v), c.IsCycle ∧ ∀ e, ends e ∈ c.edges ↔ e ∈ bdry R := by
  obtain ⟨⟨t₀, ht₀⟩⟩ := h1.nonempty
  obtain ⟨⟨u₀, hu₀⟩⟩ := h2.nonempty
  obtain ⟨v, c, hc⟩ := exists_isCycle R (bdry_nonempty ⟨t₀, ht₀⟩)
  have hsub : ∀ e, ends e ∈ c.edges → e ∈ bdry R := fun e he =>
    (ends_mem_edgeSet R e).1 (c.edges_subset_edgeSet he)
  refine ⟨v, c, hc, fun e => ⟨hsub e, fun he => ?_⟩⟩
  obtain ⟨M, hM⟩ := ((bdry R).image Prod.fst).bddBelow
  obtain ⟨w, hw⟩ := exists_potential (fun e => if ends e ∈ c.edges then 1 else 0) (M - 1)
    (fun i j k hi => ite_eq_right fun h => by
      have := hM (mem_coe.2 (mem_image_of_mem Prod.fst (hsub _ h)))
      simp only at this
      omega) (sum_incid_cycle hc)
  have hin : ∀ e, e ∉ bdry R → w (lft e) = w (rgt e) := by
    intro e he
    have h := hw e
    rw [ite_eq_right fun h => he (hsub e h)] at h
    exact CharTwo.add_eq_zero.1 h
  have cR : ∀ {t}, t ∈ R → w t = w t₀ := fun ht => const_of_connected w _ h1
    (fun e h h' => hin e fun hb => by
      have := (mem_bdry R e).1 hb
      simp only [mem_coe] at h h'
      tauto) (mem_coe.2 ht) ht₀
  have cR' : ∀ {t}, t ∉ R → w t = w u₀ := fun ht => const_of_connected w _ h2
    (fun e h h' => hin e fun hb => by
      have := (mem_bdry R e).1 hb
      simp only [Set.mem_compl_iff, mem_coe] at h h'
      tauto) (by simpa using ht) hu₀
  have hb : ∀ e ∈ bdry R, w (lft e) + w (rgt e) = w t₀ + w u₀ := by
    intro e he
    rcases (mem_bdry R e).1 he with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [cR h, cR' h']
    · rw [cR h', cR' h, add_comm]
  obtain ⟨z, hz⟩ := List.exists_mem_of_length_pos (l := c.edges) (by
    rw [Walk.length_edges]; have := hc.three_le_length; omega)
  obtain ⟨e₀, he₀, rfl⟩ := exists_ends_eq R (c.edges_subset_edgeSet hz)
  have h3 := hw e₀
  rw [ite_eq_left hz, hb e₀ he₀, ← hb e he, hw e] at h3
  by_contra hcon
  rw [ite_eq_right hcon] at h3
  exact zero_ne_one h3

end Trace

end SquareRootLimitPolyominoSitePerimeter
