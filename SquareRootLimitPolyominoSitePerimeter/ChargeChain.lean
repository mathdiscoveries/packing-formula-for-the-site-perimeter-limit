/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ChargePerim

/-!
# Chains

A chain is a maximal straight sequence of links. Links at a common zero lie on one line, so a zero lies
on at most one chain. Every chain is paid: either one of its ends satisfies an end rule, or both diagonal
cells ahead of both ends are occupied, and then the way from the chain to a remote cell starts with an
exit through an opposite.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Charge

open Finset ENNReal

variable {P : Finset (ℤ × ℤ)}

/-! ## Links -/

theorem link_iff (g : Frame) : Link P g ↔ (Zero P (g.pt 0 0) ∧ Zero P (g.pt 0 (-2)) ∧
    g.pt 1 (-1) ∈ P ∧ g.pt (-1) (-1) ∈ P) := Iff.rfl

theorem link_flip {g : Frame} : Link P g.flip ↔ Link P g := by
  simp only [Link, Frame.pt_flip, neg_zero, neg_neg]
  tauto

theorem link_rev {g : Frame} : Link P (g.mv 0 (-2)).rv ↔ Link P g := by
  simp only [Link, Frame.pt_rv, Frame.pt_mv]
  norm_num
  tauto

/-- The cells one step further out at a link are occupied. -/
theorem link_far (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) {g : Frame} (h : Link P g) :
    g.pt 2 (-1) ∈ P := by
  obtain ⟨h0, h2, h1, h1'⟩ := h
  rw [zero_pt] at h0 h2
  have k := iso hP h3 g 1 (-1) h1
  norm_num at h0 h2 k
  tauto

/-- A link needs more than two cells. -/
theorem link_card (hP : AdmissibleHoleFree P) {g : Frame} (h : Link P g) : 3 ≤ P.card := by
  obtain ⟨h0, h2, h1, h1'⟩ := h
  rw [zero_pt] at h0
  by_contra hc
  have hne : g.pt 1 (-1) ≠ g.pt (-1) (-1) := fun e => by have := g.pt_inj e; omega
  have hsub : ({g.pt 1 (-1), g.pt (-1) (-1)} : Finset (ℤ × ℤ)) ⊆ P := by
    intro d hd
    rw [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl <;> assumption
  have heq := eq_of_subset_of_card_le hsub (by rw [card_pair hne]; omega)
  obtain ⟨c', hc', e, he, -, hec⟩ := exists_exit (A := {g.pt 1 (-1)}) hP.1 rfl h1 h1' (Ne.symm hne)
  rw [Set.mem_singleton_iff.1 hc', Frame.nbrs_pt] at hec
  have he' : e ∈ P := he
  rw [← heq] at he'
  simp only [mem_insert, mem_singleton] at hec he'
  rcases he' with rfl | rfl <;> rcases hec with e | e | e | e <;> have := g.pt_inj e <;> omega

/-- Links at a common zero lie on one line. -/
theorem links_collinear (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) {g : Frame} (h : Link P g)
    (h' : Link P g.turn) : False := by
  obtain ⟨h0, h2, h1, h1'⟩ := h
  obtain ⟨k0, k2, k1, k1'⟩ := h'
  simp only [Frame.pt_turn] at k0 k2 k1 k1'
  rw [zero_pt] at h0 h2 k2
  have k := iso hP h3 g (-1) (-1) h1'
  norm_num at h0 h2 k2 k
  tauto

/-- A link of either direction at the origin of `g`, along its second axis. -/
def Lat (P : Finset (ℤ × ℤ)) (g : Frame) : Prop := Link P g ∨ Link P (g.mv 0 2)

theorem lat_rv {g : Frame} (h : Lat P g) : ∃ k : Frame, (k = g ∨ k = g.rv) ∧ Link P k := by
  rcases h with h | h
  · exact ⟨g, Or.inl rfl, h⟩
  · refine ⟨g.rv, Or.inr rfl, ?_⟩
    have := link_rev.2 h
    rwa [show ((g.mv 0 2).mv 0 (-2)).rv = g.rv from by
        apply Frame.ext_pt <;> simp] at this

theorem lat_collinear (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) {g : Frame} (h : Lat P g)
    (h' : Lat P g.turn) : False := by
  obtain ⟨k, hk, h1⟩ := lat_rv h
  obtain ⟨k', hk', h2⟩ := lat_rv h'
  rcases hk with hk | hk <;> rcases hk' with hk' | hk' <;> rw [hk] at h1 <;> rw [hk'] at h2
  · exact links_collinear hP h3 h1 h2
  · refine links_collinear hP h3 (link_flip.2 h1) ?_
    rwa [show g.flip.turn = g.turn.rv from rfl]
  · refine links_collinear hP h3 h1 ?_
    rw [← link_flip]
    rwa [show g.rv.turn.flip = g.turn from by
        apply Frame.ext_pt <;> simp]
  · refine links_collinear hP h3 (link_flip.2 h1) ?_
    rw [← link_flip]
    rwa [show g.rv.flip.turn.flip = g.turn.rv from by
        apply Frame.ext_pt <;> simp]

/-! ## Chains -/

/-- A maximal straight sequence of `m` links going back from the zero at the origin of `g`. -/
def IsChain (P : Finset (ℤ × ℤ)) (g : Frame) (m : ℕ) : Prop :=
  0 < m ∧ (∀ i : ℕ, i < m → Link P (g.mv 0 (-2 * i))) ∧ ¬Link P (g.mv 0 2) ∧
    ¬Link P (g.mv 0 (-2 * m))

/-- The other end of a chain with `m` links. -/
def Frame.opp (g : Frame) (m : ℕ) : Frame := (g.mv 0 (-2 * m)).rv

theorem Frame.pt_opp (g : Frame) (m : ℕ) (a b : ℤ) : (g.opp m).pt a b = g.pt a (-2 * m - b) := by
  simp [Frame.opp, sub_eq_add_neg]

/-- Two frames with the same formulas for their cells are equal. -/
theorem Frame.ext_all {g h : Frame} (e : ∀ a b, g.pt a b = h.pt a b) : g = h :=
  Frame.ext_pt (e _ _) (e _ _) (e _ _)

theorem IsChain.opp {g : Frame} {m : ℕ} (h : IsChain P g m) : IsChain P (g.opp m) m := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, fun i hi => ?_, ?_, ?_⟩
  · have h4 := link_rev.2 (h1 (m - 1 - i) (by omega))
    convert h4 using 1
    refine Frame.ext_all fun a b => ?_
    simp only [Frame.pt_mv, Frame.pt_opp, Frame.pt_rv]
    congr 1 <;> omega
  · intro h4
    refine h3 ?_
    have h5 := link_rev.2 h4
    convert h5 using 1
    refine Frame.ext_all fun a b => ?_
    simp only [Frame.pt_mv, Frame.pt_opp, Frame.pt_rv]
    congr 1 <;> omega
  · intro h4
    refine h2 ?_
    have h5 := link_rev.2 h4
    convert h5 using 1
    refine Frame.ext_all fun a b => ?_
    simp only [Frame.pt_mv, Frame.pt_opp, Frame.pt_rv]
    congr 1 <;> omega

theorem IsChain.flip {g : Frame} {m : ℕ} (h : IsChain P g m) : IsChain P g.flip m := by
  have e : ∀ b, g.flip.mv 0 b = (g.mv 0 b).flip := fun b =>
    Frame.ext_all fun c d => by simp
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, fun i hi => ?_, ?_, ?_⟩
  · rw [e, link_flip]; exact h1 i hi
  · rw [e, link_flip]; exact h2
  · rw [e, link_flip]; exact h3

theorem IsChain.link {g : Frame} {m : ℕ} (h : IsChain P g m) : Link P g := by
  have := h.2.1 0 h.1
  simpa [Frame.mv_zero] using this

theorem IsChain.zero {g : Frame} {m : ℕ} (h : IsChain P g m) {i : ℕ} (hi : i ≤ m) :
    Zero P (g.pt 0 (-2 * i)) := by
  rcases Nat.lt_or_ge i m with h1 | h1
  · have := (h.2.1 i h1).1
    simpa using this
  · obtain rfl : i = m := by omega
    have := (h.2.1 (i - 1) (by have := h.1; omega)).2.1
    simp only [Frame.pt_mv, add_zero] at this
    convert this using 2
    have := h.1
    omega

theorem IsChain.lat {g : Frame} {m : ℕ} (h : IsChain P g m) {i : ℕ} (hi : i ≤ m) :
    Lat P (g.mv 0 (-2 * i)) := by
  rcases Nat.lt_or_ge i m with h1 | h1
  · exact Or.inl (h.2.1 i h1)
  · right
    have h2 := h.1
    have := h.2.1 (i - 1) (by omega)
    rw [Frame.mv_mv]
    convert this using 2 <;> omega

/-- Two chains with a common zero and the same local axes are equal. -/
theorem IsChain.unique {g g' : Frame} {m m' : ℕ} (h : IsChain P g m) (h' : IsChain P g' m')
    (e1 : g.sw = g'.sw) (e2 : g.rev = g'.rev) (e3 : g.mir = g'.mir) {i i' : ℕ} (hi : i ≤ m)
    (hi' : i' ≤ m') (e : g.pt 0 (-2 * i) = g'.pt 0 (-2 * i')) : g = g' ∧ m = m' := by
  have e4 : g.mv 0 (-2 * i) = g'.mv 0 (-2 * i') := by
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    ext <;> simp only [Frame.mv] <;> assumption
  have e5 : ∀ t : ℤ, g.mv 0 (-2 * i + t) = g'.mv 0 (-2 * i' + t) := by
    intro t
    have := congrArg (fun k => Frame.mv k 0 t) e4
    simpa only [Frame.mv_mv, add_zero] using this
  have hii : i = i' := by
    rcases lt_trichotomy i i' with hlt | heq | hlt
    · exfalso
      refine h.2.2.1 ?_
      have h1 := h'.2.1 (i' - i - 1) (by omega)
      have h2 := e5 (2 * i + 2)
      convert h1 using 1
      convert h2 using 2 <;> omega
    · exact heq
    · exfalso
      refine h'.2.2.1 ?_
      have h1 := h.2.1 (i - i' - 1) (by omega)
      have h2 := (e5 (2 * i' + 2)).symm
      convert h1 using 1
      convert h2 using 2 <;> omega
  subst hii
  have hg : g = g' := by
    have := e5 (2 * i)
    simpa [Frame.mv_zero] using this
  subst hg
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy m m' with hlt | heq | hlt
  · exact absurd (h'.2.1 m hlt) h.2.2.2
  · exact heq
  · exact absurd (h.2.1 m' hlt) h'.2.2.2

/-! ## The way out -/

/-- A distance to a remote outside cell: it goes down along some outside neighbour everywhere else. -/
theorem exists_descent (hP : AdmissibleHoleFree P) {r : ℤ × ℤ} (hr : r ∉ P) :
    ∃ δ : ℤ × ℤ → ℕ, ∀ c, c ∉ P → c ≠ r → ∃ d ∈ nbrs c, d ∉ P ∧ δ d < δ c := by
  classical
  let G := cellGraph.induce ((P : Set (ℤ × ℤ))ᶜ)
  refine ⟨fun c => if h : c ∉ P then G.dist ⟨c, h⟩ ⟨r, hr⟩ else 0, fun c hc hcr => ?_⟩
  obtain ⟨w, hw⟩ := (hP.2.preconnected ⟨c, hc⟩ ⟨r, hr⟩).exists_walk_length_eq_dist
  cases w with
  | nil => exact absurd rfl hcr
  | @cons _ v _ h w =>
    have hv : (v : ℤ × ℤ) ∉ P := v.2
    refine ⟨v, (cellGraph_adj _ _).1 h, hv, ?_⟩
    simp only [hc, hv, not_false_eq_true, dite_true]
    have h1 : G.dist v ⟨r, hr⟩ ≤ w.length := SimpleGraph.dist_le w
    have hw' : w.length + 1 = G.dist ⟨c, hc⟩ ⟨r, hr⟩ := by rw [← hw, SimpleGraph.Walk.length_cons]
    change G.dist v ⟨r, hr⟩ < G.dist ⟨c, hc⟩ ⟨r, hr⟩
    omega

/-- The exit at a zero in the direction of the chain, or past a link midpoint when this is impossible. -/
theorem exit_ahead {δ : ℤ × ℤ → ℕ} {r : ℤ × ℤ} (hr : Zero P r)
    (hδ : ∀ c, c ∉ P → c ≠ r → ∃ d ∈ nbrs c, d ∉ P ∧ δ d < δ c) {k : Frame}
    (hz : Zero P (k.pt 0 0)) (h1 : k.pt 1 1 ∈ P) (h2 : k.pt (-1) 1 ∈ P)
    (hd : δ (k.pt 0 1) < δ (k.pt 0 0))
    (hmin : Zero P (k.pt 0 2) → δ (k.pt 0 0) ≤ δ (k.pt 0 2)) : Ext P δ (k.mv 0 1) := by
  have hz' := (zero_pt _ _ _ _).1 hz
  norm_num at hz'
  have h01 : k.pt 0 1 ∉ P := hz'.2.2.2.1
  have hne : k.pt 0 1 ≠ r := by
    intro e
    rw [← e, zero_pt] at hr
    norm_num at hr
    exact hr.2.1 h1
  obtain ⟨d, hd1, hd2, hd3⟩ := hδ _ h01 hne
  rw [Frame.nbrs_pt] at hd1
  simp only [mem_insert, mem_singleton] at hd1
  norm_num at hd1
  rcases hd1 with rfl | rfl | rfl | rfl
  · exact absurd h1 hd2
  · exact absurd h2 hd2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Frame.pt_mv] <;> norm_num
    · exact hz
    · exact h1
    · exact h2
    · exact hd2
    · intro h
      have := hmin h
      omega
    · exact hd3
  · omega

/-- The exit through a side neighbour of a zero of the chain. -/
theorem exit_side {δ : ℤ × ℤ → ℕ} {r : ℤ × ℤ} (hr : Zero P r)
    (hδ : ∀ c, c ∉ P → c ≠ r → ∃ d ∈ nbrs c, d ∉ P ∧ δ d < δ c) {k : Frame}
    (hz : Zero P (k.pt 0 0)) (h1 : k.pt 1 1 ∈ P) (h2 : k.pt 1 (-1) ∈ P)
    (hd : δ (k.pt 1 0) < δ (k.pt 0 0)) (hfar : k.pt 2 1 ∈ P ∨ k.pt 2 (-1) ∈ P) :
    Ext P δ (k.turn.mv 0 1) := by
  refine exit_ahead hr hδ (k := k.turn) ?_ ?_ ?_ ?_ ?_ <;> simp only [Frame.pt_turn]
  · exact hz
  · exact h1
  · exact h2
  · exact hd
  · intro h
    rw [zero_pt] at h
    norm_num at h
    tauto

theorem ext_flip {δ : ℤ × ℤ → ℕ} {g : Frame} : Ext P δ g.flip ↔ Ext P δ g := by
  simp only [Ext, Frame.pt_flip, neg_zero, neg_neg]
  tauto

/-- A chain with all diagonal cells ahead of its ends occupied has an exit. -/
theorem IsChain.exists_ext (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) {δ : ℤ × ℤ → ℕ} {r : ℤ × ℤ}
    (hr : Zero P r) (hδ : ∀ c, c ∉ P → c ≠ r → ∃ d ∈ nbrs c, d ∉ P ∧ δ d < δ c)
    {g : Frame} {m : ℕ} (h : IsChain P g m) (hr' : ∀ i : ℕ, i ≤ m → g.pt 0 (-2 * i) ≠ r)
    (ht : g.pt 1 1 ∈ P ∧ g.pt (-1) 1 ∈ P) (hb : (g.opp m).pt 1 1 ∈ P ∧ (g.opp m).pt (-1) 1 ∈ P) :
    ∃ k : Frame, ∃ i : ℕ, i ≤ m ∧ k.pt 0 0 = g.pt 0 (-2 * i) ∧ Ext P δ (k.mv 0 1) := by
  obtain ⟨i, hi, hmin⟩ := exists_min_image (range (m + 1)) (fun i : ℕ => δ (g.pt 0 (-2 * i)))
    ⟨0, by simp⟩
  have hi' : i ≤ m := by rw [mem_range] at hi; omega
  have hmin' : ∀ j : ℕ, j ≤ m → δ (g.pt 0 (-2 * i)) ≤ δ (g.pt 0 (-2 * j)) := fun j hj =>
    hmin j (by rw [mem_range]; omega)
  -- the cells beside the chain
  have side : ∀ (g : Frame) (_ : IsChain P g m) (_ : g.pt 1 1 ∈ P ∧ g.pt (-1) 1 ∈ P) (i : ℕ), i ≤ m →
      g.pt 1 (-2 * i + 1) ∈ P ∧ g.pt (-1) (-2 * i + 1) ∈ P ∧ (0 < i →
        g.pt 2 (-2 * i + 1) ∈ P ∧ g.pt (-2) (-2 * i + 1) ∈ P) := by
    intro g h ht i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact ⟨by simpa using ht.1, by simpa using ht.2, fun h => absurd h (lt_irrefl _)⟩
    · have hl := h.2.1 (i - 1) (by omega)
      have f1 := link_far hP h3 hl
      have f2 := link_far hP h3 (link_flip.2 hl)
      obtain ⟨-, -, l1, l2⟩ := hl
      simp only [Frame.pt_mv, Frame.pt_flip, zero_add] at l1 l2 f1 f2
      have e : (-2 : ℤ) * ((i - 1 : ℕ) : ℤ) + -1 = -2 * i + 1 := by omega
      rw [e] at l1 l2 f1 f2
      exact ⟨l1, l2, fun _ => ⟨f1, f2⟩⟩
  have up := side g h ht i hi'
  have dn := side _ h.opp hb (m - i) (by omega)
  have e : -2 * (m : ℤ) - (-2 * ((m - i : ℕ) : ℤ) + 1) = -2 * i - 1 := by omega
  simp only [Frame.pt_opp, e] at dn
  have hz := h.zero hi'
  obtain ⟨d, hd1, hd2, hd3⟩ := hδ _ hz.1 (hr' i hi')
  rw [Frame.nbrs_pt] at hd1
  simp only [mem_insert, mem_singleton, zero_add, zero_sub] at hd1
  have hm := h.1
  rcases hd1 with rfl | rfl | rfl | rfl
  · refine ⟨(g.mv 0 (-2 * i)).turn, i, hi', by simp, exit_side hr hδ (k := g.mv 0 (-2 * i)) ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Frame.pt_mv, zero_add, add_zero, ← sub_eq_add_neg]
    · exact hz
    · exact up.1
    · exact dn.1
    · exact hd3
    · rcases Nat.eq_zero_or_pos i with h0 | hpos
      · exact Or.inr (dn.2.2 (by omega)).1
      · exact Or.inl (up.2.2 hpos).1
  · refine ⟨(g.mv 0 (-2 * i)).flip.turn, i, hi', by simp,
      exit_side hr hδ (k := (g.mv 0 (-2 * i)).flip) ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Frame.pt_mv, Frame.pt_flip, neg_zero, add_zero, ← sub_eq_add_neg]
    · exact hz
    · exact up.2.1
    · exact dn.2.1
    · exact hd3
    · rcases Nat.eq_zero_or_pos i with h0 | hpos
      · exact Or.inr (dn.2.2 (by omega)).2
      · exact Or.inl (up.2.2 hpos).2
  · refine ⟨g.mv 0 (-2 * i), i, hi', by simp, exit_ahead hr hδ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Frame.pt_mv, zero_add, add_zero]
    · exact hz
    · exact up.1
    · exact up.2.1
    · exact hd3
    · intro h2
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exfalso
        refine h.2.2.1 ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Frame.pt_mv] <;> norm_num
        · simpa using h2
        · simpa using hz
        · exact ht.1
        · exact ht.2
      · have := hmin' (i - 1) (by omega)
        convert this using 3
        omega
  · refine ⟨(g.mv 0 (-2 * i)).rv, i, hi', by simp, exit_ahead hr hδ ?_ ?_ ?_ ?_ ?_⟩ <;>
      simp only [Frame.pt_mv, Frame.pt_rv, neg_zero, zero_add, add_zero, ← sub_eq_add_neg]
    · exact hz
    · exact dn.1
    · exact dn.2.1
    · exact hd3
    · intro h2
      rcases Nat.lt_or_ge i m with hlt | hge
      · have := hmin' (i + 1) (by omega)
        convert this using 3
        push_cast; ring
      · exfalso
        obtain rfl : i = m := by omega
        refine h.2.2.2 ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Frame.pt_mv, add_zero, zero_add, ← sub_eq_add_neg]
        · exact hz
        · exact h2
        · exact dn.1
        · exact dn.2.1

end Charge

end SquareRootLimitPolyominoSitePerimeter
