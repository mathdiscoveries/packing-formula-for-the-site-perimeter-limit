/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RealTri

/-!
# The uncut shape

For a finite set `R` of triangles and a scale `8 N`, the uncut shape consists of the cells strictly inside
the scaled region, with every exposed base replaced by a zigzag of depth two that reaches outwards. When
`N ≥ 2` and both `R` and its complement are connected across common sides, the shape is admissible.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Finset

namespace Real

theorem mk_mem_nbrs {a b a' b' : ℤ} : (a', b') ∈ nbrs (a, b) ↔ (a' = a + 1 ∧ b' = b) ∨
    (a' = a - 1 ∧ b' = b) ∨ (a' = a ∧ b' = b + 1) ∨ (a' = a ∧ b' = b - 1) := by
  simp only [nbrs, mem_insert, mem_singleton, Prod.mk.injEq]

/-- Two cells of `s` in one component of `s`. -/
def Conn (s : Set (ℤ × ℤ)) (c d : ℤ × ℤ) : Prop :=
  ∃ (hc : c ∈ s) (hd : d ∈ s), (cellGraph.induce s).Reachable ⟨c, hc⟩ ⟨d, hd⟩

theorem Conn.refl {s : Set (ℤ × ℤ)} {c : ℤ × ℤ} (h : c ∈ s) : Conn s c c :=
  ⟨h, h, SimpleGraph.Reachable.refl _⟩

theorem Conn.symm {s : Set (ℤ × ℤ)} {c d : ℤ × ℤ} (h : Conn s c d) : Conn s d c :=
  let ⟨h1, h2, h3⟩ := h; ⟨h2, h1, h3.symm⟩

theorem Conn.trans {s : Set (ℤ × ℤ)} {c d e : ℤ × ℤ} (h : Conn s c d) (h' : Conn s d e) :
    Conn s c e :=
  let ⟨h1, _, h3⟩ := h; let ⟨_, k2, k3⟩ := h'; ⟨h1, k2, h3.trans k3⟩

theorem Conn.adj {s : Set (ℤ × ℤ)} {c d : ℤ × ℤ} (hc : c ∈ s) (hd : d ∈ s) (h : d ∈ nbrs c) :
    Conn s c d := ⟨hc, hd, reach_adj hc hd h⟩

theorem connected_of_conn {s : Set (ℤ × ℤ)} (r : ℤ × ℤ) (hr : r ∈ s) (h : ∀ c ∈ s, Conn s c r) :
    (cellGraph.induce s).Connected :=
  (SimpleGraph.connected_iff_exists_forall_reachable _).2
    ⟨⟨r, hr⟩, fun c => (h c.1 c.2).symm.2.2⟩

/-- Components of cells follow components of triangles. -/
theorem conn_lift {s : Set (ℤ × ℤ)} {S : Set Tri} (hS : (triGraph.induce S).Connected)
    (f : Tri → ℤ × ℤ) (h0 : ∀ t ∈ S, f t ∈ s)
    (h : ∀ t ∈ S, ∀ u ∈ S, u = t.across ∨ u = t.next ∨ u = t.prev → Conn s (f t) (f u)) :
    ∀ t ∈ S, ∀ u ∈ S, Conn s (f t) (f u) := by
  intro t ht u hu
  obtain ⟨w⟩ := hS.preconnected ⟨t, ht⟩ ⟨u, hu⟩
  have : ∀ (t u : S) (_ : (triGraph.induce S).Walk t u), Conn s (f t) (f u) := by
    intro t u w
    induction w with
    | nil => exact Conn.refl (h0 _ (Subtype.property _))
    | @cons a b _ hab _ ih =>
      refine Conn.trans ?_ ih
      rcases ((SimpleGraph.fromRel_adj _ _ _).1 (show triGraph.Adj a b from hab)).2 with h1 | h1
      · exact h a a.2 b b.2 h1
      · exact (h b b.2 a a.2 h1).symm
  exact this _ _ w

/-- The cell lies in a closed triangle outside `R`, below the zigzag if the base of that triangle is
exposed. -/
def Out (N : ℤ) (R : Finset Tri) (c : ℤ × ℤ) : Prop :=
  ∃ t ∉ R, ∃ a b, Tc (8 * N) a b ∧ loc (8 * N) t (a, b) = c ∧
    (t.across ∈ R → zig (8 * N) a ≤ b)

theorem out_loc {N : ℤ} {R : Finset Tri} {t : Tri} {a b : ℤ} (ht : t ∉ R) (h : Tc (8 * N) a b)
    (hz : t.across ∈ R → zig (8 * N) a ≤ b) : Out N R (loc (8 * N) t (a, b)) :=
  ⟨t, ht, a, b, h, rfl, hz⟩

/-- When a cell of a closed triangle is not outside. -/
theorem not_out {N : ℤ} (hN : 0 < N) {R : Finset Tri} {t : Tri} {a b : ℤ} (h : Tc (8 * N) a b)
    (hv : b = 0 → 0 < a ∧ a < 8 * N) (hc : 2 * b < 8 * N)
    (h0 : t ∈ R ∨ (t.across ∈ R ∧ b < zig (8 * N) a))
    (h1 : b = 0 → t.across ∈ R ∨ (t ∈ R ∧ 0 < zig (8 * N) a))
    (h2 : a + b = 8 * N → t.next ∈ R) (h3 : a = b → t.prev ∈ R) :
    ¬ Out N R (loc (8 * N) t (a, b)) := by
  rintro ⟨t', ht', a', b', h', he, hz⟩
  rcases loc_unique (by omega) h h' he hv hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, hb, rfl⟩ |
    ⟨rfl, hq, -⟩ | ⟨rfl, hq, -⟩
  · rcases h0 with h0 | ⟨h0, h4⟩
    · exact ht' h0
    · exact absurd (hz h0) (not_le.2 h4)
  · rcases h1 hb with h1 | ⟨h1, h4⟩
    · exact ht' h1
    · rw [across_across, zig_symm] at hz
      exact absurd (hz h1) (not_le.2 h4)
  · exact ht' (h2 hq)
  · exact ht' (h3 hq)

/-- Cells strictly inside a triangle of `R` are not outside. -/
theorem not_out_inner {N : ℤ} (hN : 0 < N) {R : Finset Tri} {t : Tri} (ht : t ∈ R) {a b : ℤ}
    (h1 : 0 < b) (h2 : b < a) (h3 : a + b < 8 * N) : ¬ Out N R (loc (8 * N) t (a, b)) :=
  not_out hN ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (Or.inl ht) (by omega) (by omega)
    (by omega)

open Classical in
/-- The uncut shape. -/
noncomputable def base (N : ℤ) (R : Finset Tri) : Finset (ℤ × ℤ) :=
  (R.biUnion fun t => ((Icc 0 (8 * N)) ×ˢ (Icc (-2) (8 * N))).image (loc (8 * N) t)).filter
    fun c => ¬ Out N R c

/-- A cell that is not outside lies in a closed triangle of `R`, or in a zigzag under an exposed base. -/
theorem exists_of_not_out {N : ℤ} (hN : 0 < N) {R : Finset Tri} {c : ℤ × ℤ} (h : ¬ Out N R c) :
    ∃ t ∈ R, ∃ a b, loc (8 * N) t (a, b) = c ∧ (Tc (8 * N) a b ∨
      (t.across ∉ R ∧ 0 < a ∧ a < 8 * N ∧ b < 0 ∧ -b < zig (8 * N) a)) := by
  obtain ⟨t, a, b, h1, h2⟩ := exists_loc (M := 8 * N) (by omega) c
  by_cases ht : t ∈ R
  · exact ⟨t, ht, a, b, h2, Or.inl h1⟩
  · have h3 : ¬ (t.across ∈ R → zig (8 * N) a ≤ b) := fun h3 => h ⟨t, ht, a, b, h1, h2, h3⟩
    rw [Classical.not_imp, not_le] at h3
    have hz := zig_spec (8 * N) a
    obtain ⟨q1, q2, q3⟩ := h1
    refine ⟨t.across, h3.1, 8 * N - a, -b, ?_, ?_⟩
    · rw [loc_across, ← h2]; congr 2 <;> ring
    · rcases eq_or_lt_of_le q1 with rfl | hb
      · exact Or.inl ⟨by omega, by omega, by omega⟩
      · refine Or.inr ⟨by rwa [across_across], by omega, by omega, by omega, ?_⟩
        rw [zig_symm, neg_neg]; exact h3.2

theorem mem_base {N : ℤ} (hN : 0 < N) {R : Finset Tri} {c : ℤ × ℤ} :
    c ∈ base N R ↔ ¬ Out N R c := by
  classical
  unfold base
  rw [mem_filter, and_iff_right_iff_imp]
  intro h
  obtain ⟨t, ht, a, b, h1, h2⟩ := exists_of_not_out hN h
  refine mem_biUnion.2 ⟨t, ht, mem_image.2 ⟨(a, b), mem_product.2 ?_, h1⟩⟩
  have hz := zig_spec (8 * N) a
  rcases h2 with ⟨q1, q2, q3⟩ | ⟨-, q1, q2, q3, q4⟩
  · exact ⟨mem_Icc.2 ⟨by simp only; omega, by simp only; omega⟩,
      mem_Icc.2 ⟨by simp only; omega, by simp only; omega⟩⟩
  · exact ⟨mem_Icc.2 ⟨by simp only; omega, by simp only; omega⟩,
      mem_Icc.2 ⟨by simp only; omega, by simp only; omega⟩⟩

/-- The outside is connected. -/
theorem base_coconn {N : ℤ} (hN : 2 ≤ N) {R : Finset Tri}
    (hR : (triGraph.induce ((R : Set Tri)ᶜ)).Connected) :
    (cellGraph.induce ((base N R : Set (ℤ × ℤ))ᶜ)).Connected := by
  set s : Set (ℤ × ℤ) := (base N R : Set (ℤ × ℤ))ᶜ with hs
  have hmem : ∀ c, c ∈ s ↔ Out N R c := fun c => by
    rw [hs, Set.mem_compl_iff, mem_coe, mem_base (by omega), not_not]
  have hapex : ∀ t ∉ R, loc (8 * N) t (4 * N, 4 * N) ∈ s := fun t ht => by
    have hz := zig_spec (8 * N) (4 * N)
    exact (hmem _).2 (out_loc ht ⟨by omega, by omega, by omega⟩ fun _ => by omega)
  have key : ∀ t ∉ R, ∀ n : ℕ, ∀ a b : ℤ, a - b ≤ n → 8 * N - a - b ≤ n → Tc (8 * N) a b →
      (t.across ∈ R → zig (8 * N) a ≤ b) →
      Conn s (loc (8 * N) t (a, b)) (loc (8 * N) t (4 * N, 4 * N)) := by
    intro t ht n
    induction n with
    | zero =>
      rintro a b h1 h2 ⟨q1, q2, q3⟩ hz
      obtain rfl : b = 4 * N := by push_cast at h1 h2; omega
      obtain rfl : a = 4 * N := by push_cast at h1 h2; omega
      exact Conn.refl (hapex t ht)
    | succ n ih =>
      rintro a b h1 h2 ⟨q1, q2, q3⟩ hz
      push_cast at h1 h2
      have hc := (hmem _).2 (out_loc ht ⟨q1, q2, q3⟩ hz)
      have step : ∀ a' b' : ℤ, (a', b') ∈ nbrs (a, b) → a' - b' ≤ n → 8 * N - a' - b' ≤ n →
          Tc (8 * N) a' b' → (t.across ∈ R → zig (8 * N) a' ≤ b') →
          Conn s (loc (8 * N) t (a, b)) (loc (8 * N) t (4 * N, 4 * N)) :=
        fun a' b' w1 w2 w3 w4 w5 => (Conn.adj hc ((hmem _).2 (out_loc ht w4 w5))
          (loc_nbrs w1)).trans (ih a' b' w2 w3 w4 w5)
      by_cases c1 : b + 1 ≤ a ∧ a + b + 1 ≤ 8 * N
      · exact step a (b + 1) (by rw [mk_mem_nbrs]; omega) (by omega) (by omega)
          ⟨by omega, by omega, by omega⟩ fun h => by have := hz h; omega
      · by_cases c2 : a < 4 * N
        · have hz' := zig_spec (8 * N) (a + 1)
          have hw : b = a := by omega
          exact step (a + 1) b (by rw [mk_mem_nbrs]; omega) (by omega) (by omega)
            ⟨by omega, by omega, by omega⟩ fun h => by omega
        · by_cases c3 : a = 4 * N
          · obtain rfl : b = 4 * N := by omega
            subst c3
            exact Conn.refl (hapex t ht)
          · have hz' := zig_spec (8 * N) (a - 1)
            have hw : b = 8 * N - a := by omega
            exact step (a - 1) b (by rw [mk_mem_nbrs]; omega) (by omega) (by omega)
              ⟨by omega, by omega, by omega⟩ fun h => by omega
  have key' : ∀ t ∉ R, ∀ a b : ℤ, Tc (8 * N) a b → (t.across ∈ R → zig (8 * N) a ≤ b) →
      Conn s (loc (8 * N) t (a, b)) (loc (8 * N) t (4 * N, 4 * N)) := fun t ht a b h hz =>
    key t ht ((a - b).toNat + (8 * N - a - b).toNat) a b (by push_cast; omega) (by push_cast; omega) h hz
  have hlift := conn_lift (s := s) hR (fun t => loc (8 * N) t (4 * N, 4 * N)) hapex (by
    intro t ht u hu htu
    have ht : t ∉ R := ht
    have hu : u ∉ R := hu
    rcases htu with rfl | rfl | rfl
    · have h1 := key' t ht (4 * N) 0 ⟨by omega, by omega, by omega⟩ fun h => absurd h hu
      have h2 := key' t.across hu (4 * N) 0 ⟨by omega, by omega, by omega⟩ fun h =>
        absurd h (by rwa [across_across])
      rw [loc_across (a := 4 * N) (b := 0), neg_zero, show 8 * N - 4 * N = 4 * N by ring] at h2
      exact h1.symm.trans h2
    · rw [loc_next, show 8 * N - 4 * N = 4 * N by ring]
      exact Conn.refl (hapex t ht)
    · rw [loc_prev, show 8 * N - 4 * N = 4 * N by ring]
      exact Conn.refl (hapex t ht))
  obtain ⟨⟨t₀, ht₀⟩⟩ := hR.nonempty
  refine connected_of_conn _ (hapex t₀ ht₀) fun c hc => ?_
  obtain ⟨t, ht, a, b, h1, rfl, h3⟩ := (hmem c).1 hc
  exact (key' t ht a b h1 h3).trans (hlift t ht t₀ ht₀)

/-- The shape is connected. -/
theorem base_conn {N : ℤ} (hN : 2 ≤ N) {R : Finset Tri}
    (hR : (triGraph.induce (R : Set Tri)).Connected) :
    (cellGraph.induce (base N R : Set (ℤ × ℤ))).Connected := by
  set s : Set (ℤ × ℤ) := (base N R : Set (ℤ × ℤ)) with hs
  have hN0 : 0 < N := by omega
  have hmem : ∀ c, c ∈ s ↔ ¬ Out N R c := fun c => by rw [hs, mem_coe, mem_base hN0]
  have hin : ∀ t ∈ R, ∀ a b : ℤ, 0 < b → b < a → a + b < 8 * N → loc (8 * N) t (a, b) ∈ s :=
    fun t ht a b h1 h2 h3 => (hmem _).2 (not_out_inner hN0 ht h1 h2 h3)
  -- strictly inside
  have key : ∀ t ∈ R, ∀ n : ℕ, ∀ a b : ℤ, a - 4 * N + b ≤ n → 4 * N - a + b ≤ n → 0 < b → b < a →
      a + b < 8 * N → Conn s (loc (8 * N) t (a, b)) (loc (8 * N) t (4 * N, 1)) := by
    intro t ht n
    induction n with
    | zero => intro a b h1 h2 h3 h4 h5; push_cast at h1 h2; omega
    | succ n ih =>
      intro a b h1 h2 h3 h4 h5
      push_cast at h1 h2
      have step : ∀ a' b' : ℤ, (a', b') ∈ nbrs (a, b) → a' - 4 * N + b' ≤ n → 4 * N - a' + b' ≤ n →
          0 < b' → b' < a' → a' + b' < 8 * N →
          Conn s (loc (8 * N) t (a, b)) (loc (8 * N) t (4 * N, 1)) :=
        fun a' b' w1 w2 w3 w4 w5 w6 => (Conn.adj (hin t ht a b h3 h4 h5) (hin t ht a' b' w4 w5 w6)
          (loc_nbrs w1)).trans (ih a' b' w2 w3 w4 w5 w6)
      by_cases c1 : 1 < b
      · exact step a (b - 1) (by rw [mk_mem_nbrs]; omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
      · obtain rfl : b = 1 := by omega
        rcases lt_trichotomy a (4 * N) with c2 | c2 | c2
        · exact step (a + 1) 1 (by rw [mk_mem_nbrs]; omega) (by omega) (by omega) (by omega)
            (by omega) (by omega)
        · subst c2
          exact Conn.refl (hin t ht _ _ h3 h4 h5)
        · exact step (a - 1) 1 (by rw [mk_mem_nbrs]; omega) (by omega) (by omega) (by omega)
            (by omega) (by omega)
  have key' : ∀ t ∈ R, ∀ a b : ℤ, 0 < b → b < a → a + b < 8 * N →
      Conn s (loc (8 * N) t (a, b)) (loc (8 * N) t (4 * N, 1)) := fun t ht a b h1 h2 h3 =>
    key t ht ((a - 4 * N + b).toNat + (4 * N - a + b).toNat) a b (by push_cast; omega)
      (by push_cast; omega) h1 h2 h3
  -- one step to the inside
  have one : ∀ t ∈ R, ∀ a b a' b' : ℤ, loc (8 * N) t (a, b) ∈ s → (a', b') ∈ nbrs (a, b) → 0 < b' →
      b' < a' → a' + b' < 8 * N → Conn s (loc (8 * N) t (a, b)) (loc (8 * N) t (4 * N, 1)) :=
    fun t ht a b a' b' h1 h2 h3 h4 h5 =>
      (Conn.adj h1 (hin t ht a' b' h3 h4 h5) (loc_nbrs h2)).trans (key' t ht a' b' h3 h4 h5)
  have hbase : ∀ t ∈ R, t.across ∈ R → ∀ a, 0 < a → a < 8 * N → loc (8 * N) t (a, 0) ∈ s :=
    fun t ht ht' a h1 h2 => (hmem _).2 (not_out hN0 ⟨by omega, by omega, by omega⟩ (by omega)
      (by omega) (Or.inl ht) (fun _ => Or.inl ht') (by omega) (by omega))
  have hvert : ∀ t ∈ R, ∀ a, a = 0 ∨ a = 8 * N → loc (8 * N) t (a, 0) ∈ s → t.across ∈ R := by
    intro t _ a ha hc
    by_contra h
    refine (hmem _).1 hc ?_
    have hz := zig_spec (8 * N) (8 * N - a)
    have := out_loc (N := N) (a := 8 * N - a) (b := 0) h ⟨by omega, by omega, by omega⟩
      fun _ => by omega
    rwa [loc_across, neg_zero, sub_sub_cancel] at this
  have hlow : ∀ t ∈ R, ∀ a, 0 ≤ a → a ≤ 8 * N → loc (8 * N) t (a, 0) ∈ s →
      Conn s (loc (8 * N) t (a, 0)) (loc (8 * N) t (4 * N, 1)) := by
    intro t ht a h1 h2 hc
    by_cases c0 : 2 ≤ a ∧ a ≤ 8 * N - 2
    · exact one t ht a 0 a 1 hc (by rw [mk_mem_nbrs]; omega) (by omega) (by omega) (by omega)
    · have hac : t.across ∈ R := by
        by_cases c1 : a = 0 ∨ a = 8 * N
        · exact hvert t ht a c1 hc
        · by_contra h
          refine (hmem _).1 hc ?_
          have hz := zig_spec (8 * N) (8 * N - a)
          have := out_loc (N := N) (a := 8 * N - a) (b := 0) h ⟨by omega, by omega, by omega⟩
            fun _ => by omega
          rwa [loc_across, neg_zero, sub_sub_cancel] at this
      have h2' : Conn s (loc (8 * N) t (2, 0)) (loc (8 * N) t (4 * N, 1)) :=
        one t ht 2 0 2 1 (hbase t ht hac 2 (by omega) (by omega)) (by rw [mk_mem_nbrs]; omega)
          (by omega) (by omega) (by omega)
      have h3' : Conn s (loc (8 * N) t (8 * N - 2, 0)) (loc (8 * N) t (4 * N, 1)) :=
        one t ht (8 * N - 2) 0 (8 * N - 2) 1 (hbase t ht hac _ (by omega) (by omega))
          (by rw [mk_mem_nbrs]; omega) (by omega) (by omega) (by omega)
      have h2'' := (Conn.adj (hbase t ht hac 1 (by omega) (by omega))
        (hbase t ht hac 2 (by omega) (by omega)) (loc_nbrs (by rw [mk_mem_nbrs]; omega))).trans h2'
      have h3'' := (Conn.adj (hbase t ht hac (8 * N - 1) (by omega) (by omega))
        (hbase t ht hac (8 * N - 2) (by omega) (by omega))
        (loc_nbrs (by rw [mk_mem_nbrs]; omega))).trans h3'
      have : a = 0 ∨ a = 1 ∨ a = 8 * N - 1 ∨ a = 8 * N := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact (Conn.adj hc (hbase t ht hac 1 (by omega) (by omega))
          (loc_nbrs (by rw [mk_mem_nbrs]; omega))).trans h2''
      · exact h2''
      · exact h3''
      · exact (Conn.adj hc (hbase t ht hac (8 * N - 1) (by omega) (by omega))
          (loc_nbrs (by rw [mk_mem_nbrs]; omega))).trans h3''
  have all : ∀ t ∈ R, ∀ a b, loc (8 * N) t (a, b) ∈ s → (Tc (8 * N) a b ∨
      (t.across ∉ R ∧ 0 < a ∧ a < 8 * N ∧ b < 0 ∧ -b < zig (8 * N) a)) →
      Conn s (loc (8 * N) t (a, b)) (loc (8 * N) t (4 * N, 1)) := by
    rintro t ht a b hc (⟨q1, q2, q3⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · rcases eq_or_lt_of_le q1 with rfl | hb
      · exact hlow t ht a (by omega) (by omega) hc
      · by_cases c1 : a = b
        · by_cases c2 : a = 4 * N
          · exact one t ht a b a (b - 1) hc (by rw [mk_mem_nbrs]; omega) (by omega) (by omega)
              (by omega)
          · exact one t ht a b (a + 1) b hc (by rw [mk_mem_nbrs]; omega) (by omega) (by omega)
              (by omega)
        · by_cases c2 : a + b = 8 * N
          · exact one t ht a b (a - 1) b hc (by rw [mk_mem_nbrs]; omega) (by omega) (by omega)
              (by omega)
          · exact key' t ht a b hb (by omega) (by omega)
    · have hz := zig_spec (8 * N) a
      have hc' : loc (8 * N) t (a, 0) ∈ s := (hmem _).2 (not_out hN0 ⟨by omega, by omega, by omega⟩
        (by omega) (by omega) (Or.inl ht) (fun _ => Or.inr ⟨ht, by omega⟩) (by omega) (by omega))
      exact (Conn.adj hc hc' (loc_nbrs (by rw [mk_mem_nbrs]; omega))).trans
        (hlow t ht a (by omega) (by omega) hc')
  have hcore : ∀ t ∈ R, loc (8 * N) t (4 * N, 1) ∈ s := fun t ht =>
    hin t ht _ _ (by omega) (by omega) (by omega)
  have hdiag : ∀ t ∈ R, t.next ∈ R →
      Conn s (loc (8 * N) t (4 * N, 1)) (loc (8 * N) t.next (4 * N, 1)) := by
    intro t ht hu
    have hp : loc (8 * N) t (6 * N, 2 * N) ∈ s := (hmem _).2 (not_out hN0
      ⟨by omega, by omega, by omega⟩ (by omega) (by omega) (Or.inl ht) (by omega) (fun _ => hu)
      (by omega))
    have h1 := all t ht (6 * N) (2 * N) hp (Or.inl ⟨by omega, by omega, by omega⟩)
    have e : loc (8 * N) t.next (2 * N, 2 * N) = loc (8 * N) t (6 * N, 2 * N) := by
      rw [loc_next]; congr 2; ring
    have h2 := all t.next hu (2 * N) (2 * N) (e ▸ hp) (Or.inl ⟨by omega, by omega, by omega⟩)
    rw [e] at h2
    exact h1.symm.trans h2
  have hlift := conn_lift (s := s) hR (fun t => loc (8 * N) t (4 * N, 1)) hcore (by
    intro t ht u hu htu
    have ht : t ∈ R := ht
    have hu : u ∈ R := hu
    rcases htu with rfl | rfl | rfl
    · have h1 := hlow t ht (4 * N) (by omega) (by omega) (hbase t ht hu _ (by omega) (by omega))
      have h2 := hlow t.across hu (4 * N) (by omega) (by omega)
        (hbase t.across hu (by rwa [across_across]) _ (by omega) (by omega))
      rw [loc_across (a := 4 * N) (b := 0), neg_zero, show 8 * N - 4 * N = 4 * N by ring] at h2
      exact h1.symm.trans h2
    · exact hdiag t ht hu
    · have := hdiag t.prev hu (by rwa [prev_next])
      rw [prev_next] at this
      exact this.symm)
  obtain ⟨⟨t₀, ht₀⟩⟩ := hR.nonempty
  refine connected_of_conn _ (hcore t₀ ht₀) fun c hc => ?_
  obtain ⟨t, ht, a, b, rfl, h1⟩ := exists_of_not_out hN0 ((hmem c).1 hc)
  exact (all t ht a b hc h1).trans (hlift t ht t₀ ht₀)

theorem base_admissible {N : ℤ} (hN : 2 ≤ N) {R : Finset Tri}
    (hR : (triGraph.induce (R : Set Tri)).Connected)
    (hR' : (triGraph.induce ((R : Set Tri)ᶜ)).Connected) : AdmissibleHoleFree (base N R) :=
  ⟨base_conn hN hR, base_coconn hN hR'⟩

end Real

end SquareRootLimitPolyominoSitePerimeter
