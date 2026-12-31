/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RealBox
public import SquareRootLimitPolyominoSitePerimeter.RealCount
public import SquareRootLimitPolyominoSitePerimeter.RealRuns

/-!
# The network of corridors

The nodes are the points of the lattice refined by two. A node is good when every triangle that contains
it belongs to `R`. Corridors run between neighbouring nodes that are not strictly inside a rectangle, so
each cell of a rectangle that they contain is at distance at most one from one of its sides.
Growing the network from the boundary one node at a time costs a bounded amount for each node, never closes
a cycle, and reaches every good node outside the interiors of the rectangles.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Finset

namespace Real

variable {R : Finset Tri} {N : ℕ}

/-- The cells around a good node belong to the uncut shape. -/
theorem Good.mem (hN : 2 ≤ N) {n : ℤ × ℤ} (h : Good R n) {x y : ℤ} (h1 : x + y < 4 * N)
    (h2 : x - y < 4 * N) (h3 : y - x < 4 * N) (h4 : -x - y < 4 * N) :
    (4 * N * n.1 + x, 4 * N * n.2 + y) ∈ base N R := by
  rw [mem_base (by omega)]
  rintro ⟨t, ht, a, b, hab, he, -⟩
  exact ht (h t (InT.node (by omega) ⟨a, b, hab, he⟩ h1 h2 h3 h4))

/-- The position of a node that is not good is outside. -/
theorem notMem_of_not_good (hN : 2 ≤ N) {n : ℤ × ℤ} (h : ¬ Good R n) :
    (4 * (N : ℤ) * n.1, 4 * (N : ℤ) * n.2) ∉ base N R := by
  unfold Good at h
  push Not at h
  obtain ⟨t, ⟨a, b, ⟨h1, h2, h3⟩, rfl⟩, ht⟩ := h
  rw [mem_base (by omega), not_not]
  have e : loc (8 * N) t (4 * N * a, 4 * N * b) =
      (4 * (N : ℤ) * (loc 2 t (a, b)).1, 4 * (N : ℤ) * (loc 2 t (a, b)).2) := by
    obtain ⟨i, j, s⟩ := t
    cases s <;> refine Prod.ext ?_ ?_ <;> simp only [loc] <;> ring
  rw [← e]
  have ha : 0 ≤ a ∧ a ≤ 2 ∧ 0 ≤ b ∧ b ≤ 1 := by omega
  obtain ⟨a1, a2, b1, b2⟩ := ha
  have hz := zig_spec (8 * N) (4 * N * a)
  refine out_loc ht ?_ fun _ => ?_
  · unfold Tc
    interval_cases a <;> interval_cases b <;> omega
  · interval_cases a <;> interval_cases b <;> omega

/-- The frame of a corridor. -/
theorem orth_unit {d : ℤ × ℤ} (hd : IsUnit4 d) : Orth d (-d.2, d.1) := by
  rcases hd with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨Or.inl rfl, Or.inl rfl⟩
  · exact Or.inl ⟨Or.inr rfl, Or.inr rfl⟩
  · exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
  · exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩

theorem fr_unit (o d : ℤ × ℤ) (a b : ℤ) :
    fr o d (-d.2, d.1) (a, b) = (o.1 + a * d.1 - b * d.2, o.2 + a * d.2 + b * d.1) := by
  refine Prod.ext ?_ ?_
  · simp only [fr]; ring
  · simp only [fr]

theorem IsUnit4.neg {d : ℤ × ℤ} (hd : IsUnit4 d) : IsUnit4 (-d) := by
  rcases hd with rfl | rfl | rfl | rfl <;> simp [IsUnit4]

/-- The corridors of the network with node set `S`. -/
def Net (N : ℤ) (R : Finset Tri) (S : Finset (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {c | ∃ n ∈ S, ∃ d, IsUnit4 d ∧ (n + d ∈ S ∨ ¬ Good R (n + d)) ∧ c ∈ box N n d}

/-- A network has been cut out: every node of `S` carries a hub. -/
structure Stage (N lo : ℕ) (R : Finset Tri) (S P : Finset (ℤ × ℤ)) : Prop where
  good : ∀ n ∈ S, Good R n
  cut : Cut lo (base N R) P (Net N R S) (42 * S.card) 0
  hub : ∀ n ∈ S, ∀ c ∈ cross5 0 0, (4 * N * n.1 + c.1, 4 * N * n.2 + c.2) ∉ P

/-- The cells ahead of `v` belong to the uncut shape when the next node is good. -/
theorem ahead_mem (hN : 2 ≤ N) {v d : ℤ × ℤ} (hd : IsUnit4 d) (hg : Good R (v + d)) {a b : ℤ}
    (_h1 : 1 ≤ a) (h2 : a ≤ 4 * N + 2) (h3 : -2 ≤ b) (h4 : b ≤ 2) (h5 : b < a) (h6 : -a < b) :
    fr (4 * N * v.1, 4 * N * v.2) d (-d.2, d.1) (a, b) ∈ base N R := by
  rw [fr_unit]
  have key : ∀ x y : ℤ, x + y < 4 * N → x - y < 4 * N → y - x < 4 * N → -x - y < 4 * N →
      4 * N * v.1 + a * d.1 - b * d.2 = 4 * N * (v + d).1 + x →
      4 * N * v.2 + a * d.2 + b * d.1 = 4 * N * (v + d).2 + y →
      (4 * N * v.1 + a * d.1 - b * d.2, 4 * N * v.2 + a * d.2 + b * d.1) ∈ base N R := by
    intro x y q1 q2 q3 q4 q5 q6
    rw [q5, q6]
    exact hg.mem hN q1 q2 q3 q4
  rcases hd with rfl | rfl | rfl | rfl
  · exact key (a - 4 * N) b (by omega) (by omega) (by omega) (by omega)
      (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)
  · exact key (4 * N - a) (-b) (by omega) (by omega) (by omega) (by omega)
      (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)
  · exact key (-b) (a - 4 * N) (by omega) (by omega) (by omega) (by omega)
      (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)
  · exact key b (4 * N - a) (by omega) (by omega) (by omega) (by omega)
      (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)

/-- The frame of a corridor reaches the hub of the next node. -/
theorem hub_fr {N : ℤ} {v d : ℤ × ℤ} (hd : IsUnit4 d) {P : Finset (ℤ × ℤ)}
    (h : ∀ c ∈ cross5 (4 * N) 0, fr (4 * N * v.1, 4 * N * v.2) d (-d.2, d.1) c ∉ P) :
    ∀ c ∈ cross5 0 0, (4 * N * (v + d).1 + c.1, 4 * N * (v + d).2 + c.2) ∉ P := by
  rintro ⟨a, b⟩ hc
  rw [mk_mem_cross5] at hc
  have key : ∀ x y : ℤ, (4 * N + x, y) ∈ cross5 (4 * N) 0 → a = x * d.1 - y * d.2 →
      b = x * d.2 + y * d.1 → (4 * N * (v + d).1 + a, 4 * N * (v + d).2 + b) ∉ P := by
    intro x y h1 h2 h3
    have := h _ h1
    rw [fr_unit] at this
    convert this using 2
    rw [h2, h3]
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk.injEq]
    constructor <;> ring
  rcases hd with rfl | rfl | rfl | rfl
  · exact key a b (by rw [mk_mem_cross5]; omega) (by ring) (by ring)
  · exact key (-a) (-b) (by rw [mk_mem_cross5]; omega) (by ring) (by ring)
  · exact key b (-a) (by rw [mk_mem_cross5]; omega) (by ring) (by ring)
  · exact key (-b) a (by rw [mk_mem_cross5]; omega) (by ring) (by ring)

/-- The cells of a corridor in its frame. -/
theorem mem_box_of_fr {N : ℤ} {v d c : ℤ × ℤ} (hd : IsUnit4 d) {a b : ℤ}
    (hc : frInv (4 * N * v.1, 4 * N * v.2) d (-d.2, d.1) c = (a, b)) (hb : -1 ≤ b) (hb' : b ≤ 1) :
    (-1 ≤ a → a ≤ 4 * N - 1 → c ∈ box N v d) ∧
      (1 ≤ a → a ≤ 4 * N + 1 → c ∈ box N (v + d) (-d)) := by
  have hc' : c = fr (4 * N * v.1, 4 * N * v.2) d (-d.2, d.1) (a, b) := by
    rw [← hc, fr_frInv (orth_unit hd)]
  rw [fr_unit] at hc'
  refine ⟨fun h1 h2 => ⟨a, b, h1, h2, hb, hb', hc'⟩, fun h1 h2 =>
    ⟨4 * N - a, -b, by omega, by omega, by omega, by omega, ?_⟩⟩
  rw [hc']
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, Prod.mk.injEq]
  constructor <;> ring

/-- One more node. -/
theorem Stage.grow (hN : 4 ≤ N) {lo : ℕ} {S P : Finset (ℤ × ℤ)} (h : Stage N lo R S P)
    {v d : ℤ × ℤ} (hd : IsUnit4 d) (hg : Good R (v + d)) (hn : v + d ∉ S)
    (hv : v ∈ S ∨ ¬ Good R v) : ∃ P', Stage N lo R (insert (v + d) S) P' := by
  have hav : ∀ a b : ℤ, 1 ≤ a → a ≤ 4 * N + 2 → -2 ≤ b → b ≤ 2 → b < a → -a < b →
      (a = 1 → ¬ v ∈ S) → fr (4 * N * v.1, 4 * N * v.2) d (-d.2, d.1) (a, b) ∈ P := by
    intro a b h1 h2 h3 h4 h5 h6 h7
    refine h.cut.mem (ahead_mem (by omega) hd hg h1 h2 h3 h4 h5 h6) ?_
    rintro ⟨n, hnS, d', hd', hnd, hbox⟩
    rw [fr_unit] at hbox
    rcases box_ahead (by omega) hd hd' h1 h2 h3 h4 (by omega) hbox with rfl | h8 | ⟨rfl, h8⟩
    · exact hn hnS
    · rw [h8] at hnd
      exact hnd.elim hn fun h9 => h9 hg
    · exact h7 h8 hnS
  have hmono : Net N R S ⊆ Net N R (insert (v + d) S) := by
    rintro c ⟨n, hnS, d', hd', hnd, hbox⟩
    exact ⟨n, mem_insert_of_mem hnS, d', hd', hnd.imp_left fun h => mem_insert_of_mem h, hbox⟩
  have finish : ∀ P', Cut lo P P' {c | c ∈ Net N R (insert (v + d) S)} 42 0 →
      (∀ c ∈ cross5 (4 * N) 0, fr (4 * N * v.1, 4 * N * v.2) d (-d.2, d.1) c ∉ P') →
      Stage N lo R (insert (v + d) S) P' := by
    intro P' h1 h2
    refine ⟨fun n hnS => ?_, ?_, fun n hnS => ?_⟩
    · rcases mem_insert.1 hnS with rfl | hnS
      · exact hg
      · exact h.good n hnS
    · refine (h.cut.trans h1 hmono subset_rfl).mono subset_rfl ?_ le_rfl
      rw [card_insert_of_notMem hn]; push_cast; ring_nf; rfl
    · rcases mem_insert.1 hnS with rfl | hnS
      · exact hub_fr hd h2
      · exact fun c hc => h1.notMem (h.hub n hnS c hc)
  have hf := orth_unit hd
  have hs := isSym_frame hf (4 * (N : ℤ) * v.1, 4 * (N : ℤ) * v.2)
  set f := frame (4 * (N : ℤ) * v.1, 4 * (N : ℤ) * v.2) d (-d.2, d.1) hf with hfdef
  by_cases hvS : v ∈ S
  · obtain ⟨P', h1, h2⟩ := link_std lo (pull f P) (by
      rw [mem_pull]
      have := h.hub v hvS d (by
        rcases hd with rfl | rfl | rfl | rfl <;> rw [mk_mem_cross5] <;> omega)
      change fr (4 * (N : ℤ) * v.1, 4 * (N : ℤ) * v.2) d (-d.2, d.1) (1, 0) ∉ P
      rw [fr_unit]
      convert this using 3 <;> ring) (2 * N - 3) (by
      intro a b q1 q2 q3 q4
      rw [mem_pull]
      by_cases hq : b < a ∧ -a < b
      · exact hav a b (by omega) (by omega) q3 q4 hq.1 hq.2 (by omega)
      · -- the corners next to the old hub
        change fr (4 * (N : ℤ) * v.1, 4 * (N : ℤ) * v.2) d (-d.2, d.1) (a, b) ∈ P
        have ha : a = 2 := by omega
        subst ha
        refine h.cut.mem ?_ ?_
        · rw [fr_unit]
          have hgv := h.good v hvS
          have := hgv.mem (N := N) (by omega) (x := 2 * d.1 - b * d.2) (y := 2 * d.2 + b * d.1)
            (by rcases hd with rfl | rfl | rfl | rfl <;> simp only <;> omega)
            (by rcases hd with rfl | rfl | rfl | rfl <;> simp only <;> omega)
            (by rcases hd with rfl | rfl | rfl | rfl <;> simp only <;> omega)
            (by rcases hd with rfl | rfl | rfl | rfl <;> simp only <;> omega)
          refine (iff_of_eq (congrArg (· ∈ base N R) (Prod.ext ?_ ?_))).1 this <;> simp only <;> ring
        · rintro ⟨n, hnS, d', hd', hnd, hbox⟩
          rw [fr_unit] at hbox
          rcases box_ahead (by omega) hd hd' (by omega) (by omega) q3 q4 (by omega) hbox with
            rfl | h8 | ⟨rfl, h8⟩
          · exact hn hnS
          · rw [h8] at hnd
            exact hnd.elim hn fun h9 => h9 hg
          · omega)
    have e : (2 * ((2 * N - 3 : ℕ) : ℤ) + 6) = 4 * N := by omega
    have e' : (2 * ((2 * N - 3 : ℕ) : ℤ) + 7) = 4 * N + 1 := by omega
    rw [e] at h2
    rw [e'] at h1
    refine ⟨_, finish _ ((h1.push hs).mono ?_ (by omega) le_rfl) fun c hc =>
      (frame_symm_mem hf _ _).not.2 (h2 c hc)⟩
    intro c hc
    obtain ⟨⟨a, b⟩, hcc⟩ : ∃ x, frInv (4 * (N : ℤ) * v.1, 4 * (N : ℤ) * v.2) d (-d.2, d.1) c = x :=
      ⟨_, rfl⟩
    have hc : frInv (4 * (N : ℤ) * v.1, 4 * (N : ℤ) * v.2) d (-d.2, d.1) c ∈
      {c : ℤ × ℤ | 2 ≤ c.1 ∧ c.1 ≤ 4 * N + 1 ∧ -1 ≤ c.2 ∧ c.2 ≤ 1} := hc
    rw [hcc] at hc
    obtain ⟨q1, q2, q3, q4⟩ := hc
    have hb := mem_box_of_fr hd hcc q3 q4
    simp only at q1 q2
    exact ⟨v + d, mem_insert_self _ _, -d, hd.neg,
      Or.inl (by rw [add_neg_cancel_right]; exact mem_insert_of_mem hvS), hb.2 (by omega) q2⟩
  · have hvb := hv.resolve_left hvS
    obtain ⟨P', h1, h2⟩ := start_std lo (pull f P) (by
      rw [mem_pull]
      change fr (4 * (N : ℤ) * v.1, 4 * (N : ℤ) * v.2) d (-d.2, d.1) (0, 0) ∉ P
      rw [fr_zero]
      exact h.cut.notMem (notMem_of_not_good (by omega) hvb)) (2 * N - 2) (by
      intro a b q1 q2 q3 q4 q5 q6
      rw [mem_pull]
      exact hav a b q1 (by omega) q3 q4 q5 q6 fun _ => hvS)
    have e : (2 * ((2 * N - 2 : ℕ) : ℤ) + 4) = 4 * N := by omega
    have e' : (2 * ((2 * N - 2 : ℕ) : ℤ) + 5) = 4 * N + 1 := by omega
    rw [e] at h2
    rw [e'] at h1
    refine ⟨_, finish _ ((h1.push hs).mono ?_ le_rfl le_rfl) fun c hc =>
      (frame_symm_mem hf _ _).not.2 (h2 c hc)⟩
    intro c hc
    obtain ⟨⟨a, b⟩, hcc⟩ : ∃ x, frInv (4 * (N : ℤ) * v.1, 4 * (N : ℤ) * v.2) d (-d.2, d.1) c = x :=
      ⟨_, rfl⟩
    have hc : frInv (4 * (N : ℤ) * v.1, 4 * (N : ℤ) * v.2) d (-d.2, d.1) c ∈
      {c : ℤ × ℤ | 1 ≤ c.1 ∧ c.1 ≤ 4 * N + 1 ∧ -1 ≤ c.2 ∧ c.2 ≤ 1} := hc
    rw [hcc] at hc
    obtain ⟨q1, q2, q3, q4⟩ := hc
    exact ⟨v + d, mem_insert_self _ _, -d, hd.neg,
      Or.inr (by rwa [add_neg_cancel_right]), (mem_box_of_fr hd hcc q3 q4).2 q1 q2⟩

/-- A node strictly inside a rectangle. -/
def LatRect.Inner (r : LatRect) (n : ℤ × ℤ) : Prop :=
  2 * r.x₀ < n.1 ∧ n.1 < 2 * r.x₁ ∧ 2 * r.y₀ < n.2 ∧ n.2 < 2 * r.y₁

theorem good_finite (R : Finset Tri) : {n | Good R n}.Finite := by
  classical
  refine ((R ×ˢ (Icc (0 : ℤ) 2 ×ˢ Icc (0 : ℤ) 2)).image fun x => loc 2 x.1 x.2).finite_toSet.subset ?_
  intro n hn
  obtain ⟨t, a, b, h1, h2⟩ := exists_loc (M := 2) (by omega) n
  refine mem_coe.2 (mem_image.2 ⟨(t, a, b), mem_product.2 ⟨hn t ⟨a, b, h1, h2⟩, ?_⟩, h2⟩)
  obtain ⟨q1, q2, q3⟩ := h1
  exact mem_product.2 ⟨mem_Icc.2 ⟨by simp only; omega, by simp only; omega⟩,
    mem_Icc.2 ⟨by simp only; omega, by simp only; omega⟩⟩

/-- The good nodes that are not strictly inside a rectangle. -/
noncomputable def nodes {k : ℕ} (Q : LatPacking k) : Finset (ℤ × ℤ) := by
  classical
  exact (good_finite Q.R).toFinset.filter fun n => ∀ a, ¬ LatRect.Inner (Q.rect a) n

theorem mem_nodes {k : ℕ} {Q : LatPacking k} {n : ℤ × ℤ} :
    n ∈ nodes Q ↔ Good Q.R n ∧ ∀ a, ¬ LatRect.Inner (Q.rect a) n := by
  classical
  unfold nodes
  rw [mem_filter, Set.Finite.mem_toFinset]
  rfl

/-- A part of the nodes that cannot grow contains all of them. -/
theorem nodes_subset {k : ℕ} (Q : LatPacking k) (S : Finset (ℤ × ℤ))
    (h : ∀ v d, IsUnit4 d → v + d ∈ nodes Q → v + d ∉ S → v ∉ S ∧ Good Q.R v) : nodes Q ⊆ S := by
  classical
  by_contra hne
  have hne' : (nodes Q \ S).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]; exact hne
  obtain ⟨m, hm, hmax⟩ := exists_max_image (nodes Q \ S) (fun n => n.2) hne'
  -- a neighbour is missing too, unless it is strictly inside a rectangle
  have step : ∀ n d, IsUnit4 d → n ∈ nodes Q \ S → (∀ a, ¬ LatRect.Inner (Q.rect a) (n + d)) →
      n + d ∈ nodes Q \ S := by
    intro n d hd hn hi
    rw [mem_sdiff] at hn ⊢
    have h1 := h (n + d) (-d) hd.neg (by rw [add_neg_cancel_right]; exact hn.1)
      (by rw [add_neg_cancel_right]; exact hn.2)
    exact ⟨mem_nodes.2 ⟨h1.2, hi⟩, h1.1⟩
  have hup : ∃ a, LatRect.Inner (Q.rect a) (m + (0, 1)) := by
    by_contra hc
    push Not at hc
    have := hmax _ (step m (0, 1) (Or.inr (Or.inr (Or.inl rfl))) hm hc)
    simp only [Prod.snd_add] at this
    omega
  obtain ⟨a, ha⟩ := hup
  have hma := (mem_nodes.1 (mem_sdiff.1 hm).1).2 a
  obtain ⟨m1, m2⟩ := m
  simp only [LatRect.Inner, Prod.mk_add_mk, add_zero] at ha hma
  obtain ⟨a1, a2, a3, a4⟩ := ha
  have hm2 : m2 = 2 * (Q.rect a).y₀ := by omega
  subst hm2
  -- nodes on the bottom side and the lower part of the left side are not inside another rectangle
  have hside : ∀ i j : ℤ, 2 * (Q.rect a).x₀ ≤ i → i < 2 * (Q.rect a).x₁ → 2 * (Q.rect a).y₀ ≤ j →
      j < 2 * (Q.rect a).y₁ → (i = 2 * (Q.rect a).x₀ ∨ j = 2 * (Q.rect a).y₀) →
      ∀ b, ¬ LatRect.Inner (Q.rect b) (i, j) := by
    intro i j h1 h2 h3 h4 h5 b hb
    obtain ⟨b1, b2, b3, b4⟩ := hb
    simp only at b1 b2 b3 b4
    have hab : a ≠ b := by rintro rfl; omega
    exact Q.disjoint a b hab (i / 2) (j / 2) ⟨by omega, by omega, by omega, by omega⟩
      ⟨by omega, by omega, by omega, by omega⟩
  have hleft : ∀ n : ℕ, 2 * (Q.rect a).x₀ ≤ m1 - n → (m1 - n, 2 * (Q.rect a).y₀) ∈ nodes Q \ S := by
    intro n
    induction n with
    | zero => intro _; simpa using hm
    | succ n ih =>
      intro hn
      push_cast at hn ⊢
      have := step _ (-1, 0) (Or.inr (Or.inl rfl)) (ih (by omega)) (by
        simp only [Prod.mk_add_mk, add_zero]
        exact hside _ _ (by omega) (by omega) le_rfl (by omega) (Or.inr rfl))
      refine (iff_of_eq (congrArg (· ∈ nodes Q \ S) (Prod.ext ?_ ?_))).1 this
      · simp only [Prod.mk_add_mk]; ring
      · simp only [Prod.mk_add_mk, add_zero]
  have hcor := hleft (m1 - 2 * (Q.rect a).x₀).toNat (by omega)
  rw [show m1 - ((m1 - 2 * (Q.rect a).x₀).toNat : ℤ) = 2 * (Q.rect a).x₀ by omega] at hcor
  have hx := (Q.rect a).hx
  have := hmax _ (step _ (0, 1) (Or.inr (Or.inr (Or.inl rfl))) hcor (by
    simp only [Prod.mk_add_mk, add_zero]
    exact hside _ _ le_rfl (by omega) (by omega) (by omega) (Or.inl rfl)))
  simp only [Prod.mk_add_mk] at this
  omega

/-- The whole network can be cut out. -/
theorem exists_network (hN : 4 ≤ N) {k : ℕ} (Q : LatPacking k) (lo : ℕ) :
    ∃ P, Stage N lo Q.R (nodes Q) P := by
  classical
  have key : ∀ j : ℕ, ∃ S ⊆ nodes Q, (∃ P, Stage N lo Q.R S P) ∧ (S = nodes Q ∨ j ≤ S.card) := by
    intro j
    induction j with
    | zero =>
      refine ⟨∅, empty_subset _, ⟨base N Q.R, by simp, ?_, by simp⟩, Or.inr (Nat.zero_le _)⟩
      simpa using Cut.refl lo (base N Q.R) _
    | succ j ih =>
      obtain ⟨S, hS, ⟨P, hP⟩, h⟩ := ih
      by_cases hSe : S = nodes Q
      · exact ⟨S, hS, ⟨P, hP⟩, Or.inl hSe⟩
      · have hj := h.resolve_left hSe
        have : ¬ ∀ v d, IsUnit4 d → v + d ∈ nodes Q → v + d ∉ S → v ∉ S ∧ Good Q.R v :=
          fun hc => hSe (subset_antisymm hS (nodes_subset Q S hc))
        push Not at this
        obtain ⟨v, d, hd, h1, h2, h3⟩ := this
        obtain ⟨P', hP'⟩ := hP.grow hN hd (mem_nodes.1 h1).1 h2 (by tauto)
        refine ⟨insert (v + d) S, insert_subset h1 hS, ⟨P', hP'⟩, Or.inr ?_⟩
        rw [card_insert_of_notMem h2]
        omega
  obtain ⟨S, hS, hP, h⟩ := key ((nodes Q).card + 1)
  rcases h with rfl | h
  · exact hP
  · have := card_le_card hS
    omega

end Real

end SquareRootLimitPolyominoSitePerimeter
