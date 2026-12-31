/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RealBase
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fintype.Sigma

/-!
# The excess of the uncut shape

Every outside site of the uncut shape lies on the outline of the scaled region, so the number of sites is
at most the length of the outline up to a constant. Away from the corners, the sites along a zigzag have at
least two contacts on average over four consecutive sites, and each site of a diagonal has at least two,
which bounds the perimeter from below. Together they bound
the excess by twice the scaled boundary length, up to a constant.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Finset

namespace Real

/-- The number of cells of `P` next to a cell. -/
def deg (P : Finset (ℤ × ℤ)) (d : ℤ × ℤ) : ℕ := ((nbrs d).filter fun c => c ∈ P).card

/-- Contacts counted from the outside. -/
theorem edgePerim_eq_sum_deg (P : Finset (ℤ × ℤ)) :
    edgePerim P = ∑ d ∈ P.biUnion nbrs \ P, deg P d := by
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := P) (t := P.biUnion nbrs \ P)
    (fun c d => d ∈ nbrs c)
  unfold edgePerim deg
  refine Eq.trans (sum_congr rfl fun c hc => ?_) (h.trans (sum_congr rfl fun d _ => ?_))
  · congr 1
    ext d
    simp only [bipartiteAbove, mem_filter, mem_sdiff, mem_biUnion]
    exact ⟨fun h => ⟨⟨⟨c, hc, h.1⟩, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  · congr 1
    ext c
    simp only [bipartiteBelow, mem_filter]
    rw [mem_nbrs_comm (c := c), and_comm]

theorem edgePerim_le_four_mul (P : Finset (ℤ × ℤ)) : edgePerim P ≤ 4 * sitePerim P := by
  rw [edgePerim_eq_sum_deg, sitePerim, mul_comm, ← smul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun d _ => ?_
  exact (card_filter_le _ _).trans (card_nbrs d).le

theorem sum_deg_le (P S : Finset (ℤ × ℤ)) (hS : Disjoint S P) :
    ∑ d ∈ S, deg P d ≤ edgePerim P := by
  rw [edgePerim_eq_sum_deg]
  refine sum_le_sum_of_ne_zero fun d hd h0 => ?_
  obtain ⟨c, hc⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
  rw [mem_filter] at hc
  exact mem_sdiff.2 ⟨mem_biUnion.2 ⟨c, hc.2, mem_nbrs_comm.1 hc.1⟩, disjoint_left.1 hS hd⟩

theorem loc_inj {M : ℤ} {t : Tri} {a b a' b' : ℤ} (h : loc M t (a, b) = loc M t (a', b')) :
    a = a' ∧ b = b' := by
  obtain ⟨i, j, s⟩ := t
  cases s <;> simp only [loc, Prod.mk.injEq] at h <;> omega

theorem deg_two {P : Finset (ℤ × ℤ)} {d c c' : ℤ × ℤ} (hc : c ∈ nbrs d) (hc' : c' ∈ nbrs d)
    (hne : c ≠ c') (h : c ∈ P) (h' : c' ∈ P) : 2 ≤ deg P d := by
  rw [← card_pair hne]
  refine card_le_card fun x hx => ?_
  rw [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact mem_filter.2 ⟨hc, h⟩
  · exact mem_filter.2 ⟨hc', h'⟩

theorem deg_three {P : Finset (ℤ × ℤ)} {d c c' c'' : ℤ × ℤ} (hc : c ∈ nbrs d) (hc' : c' ∈ nbrs d)
    (hc'' : c'' ∈ nbrs d) (h1 : c ≠ c') (h2 : c ≠ c'') (h3 : c' ≠ c'')
    (h : c ∈ P) (h' : c' ∈ P) (h'' : c'' ∈ P) : 3 ≤ deg P d := by
  rw [← card_eq_three.2 ⟨c, c', c'', h1, h2, h3, rfl⟩]
  refine card_le_card fun x hx => ?_
  rw [mem_insert, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact mem_filter.2 ⟨hc, h⟩
  · exact mem_filter.2 ⟨hc', h'⟩
  · exact mem_filter.2 ⟨hc'', h''⟩

variable {R : Finset Tri} {N : ℕ}

/-- A point of the zigzag under an exposed base is outside. -/
theorem out_zig (_hN : 2 ≤ N) {t : Tri} (hu : t.across ∉ R) {a : ℤ} (h1 : 0 ≤ a) (h2 : a ≤ 8 * N) :
    Out N R (loc (8 * N) t (a, -zig (8 * N) a)) := by
  have hz := zig_spec (8 * N) a
  have := out_loc (N := N) (a := 8 * N - a) (b := zig (8 * N) a) hu ⟨by omega, by omega, by omega⟩
    fun _ => (zig_symm N a).le
  rwa [loc_across, sub_sub_cancel] at this

theorem out_prev (_hN : 2 ≤ N) {t : Tri} (hu : t.prev ∉ R) {b : ℤ} (h1 : 0 ≤ b) (h2 : b ≤ 4 * N) :
    Out N R (loc (8 * N) t (b, b)) := by
  have hz := zig_spec (8 * N) (8 * N - b)
  have := out_loc (N := N) (a := 8 * N - b) (b := b) hu ⟨by omega, by omega, by omega⟩
    fun _ => by omega
  rwa [loc_prev, sub_sub_cancel] at this

theorem out_next (_hN : 2 ≤ N) {t : Tri} (hu : t.next ∉ R) {b : ℤ} (h1 : 0 ≤ b) (h2 : b ≤ 4 * N) :
    Out N R (loc (8 * N) t (8 * N - b, b)) := by
  have hz := zig_spec (8 * N) b
  have := out_loc (N := N) (a := b) (b := b) hu ⟨by omega, by omega, by omega⟩
    fun _ => by omega
  rwa [loc_next] at this

theorem mem_zig (hN : 2 ≤ N) {t : Tri} (ht : t ∈ R) {a b : ℤ}
    (h1 : 0 < a) (h2 : a < 8 * N) (h3 : 0 ≤ b) (h4 : b < zig (8 * N) a) :
    loc (8 * N) t (a, -b) ∈ base N R := by
  have hz := zig_spec (8 * N) a
  have := not_out (N := N) (R := R) (t := t.across) (a := 8 * N - a) (b := b) (by omega)
    ⟨by omega, by omega, by omega⟩ (by omega) (by omega)
    (Or.inr ⟨by rwa [across_across], by rwa [zig_symm]⟩) (fun _ => Or.inl (by rwa [across_across]))
    (by omega) (by omega)
  rw [loc_across, sub_sub_cancel] at this
  exact (mem_base (by omega)).2 this

theorem mem_inner (hN : 2 ≤ N) {t : Tri} (ht : t ∈ R) {a b : ℤ}
    (h1 : 0 < b) (h2 : b < a) (h3 : a + b < 8 * N) : loc (8 * N) t (a, b) ∈ base N R :=
  (mem_base (by omega)).2 (not_out_inner (by omega) ht h1 h2 h3)

/-- The number of contacts expected at depth `a` along a zigzag. -/
def zdeg (a : ℕ) : ℕ := if a % 4 = 0 then 3 else if a % 4 = 2 then 1 else 2

theorem sum_zdeg (k : ℕ) : ∑ i ∈ range (4 * k), zdeg (8 + i) = 8 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, sum_range_succ, ih]
    have e0 : zdeg (8 + 4 * k) = 3 := by unfold zdeg; rw [ite_eq_left (by omega)]
    have e1 : zdeg (8 + (4 * k + 1)) = 2 := by
      unfold zdeg; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have e2 : zdeg (8 + (4 * k + 1 + 1)) = 1 := by
      unfold zdeg; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
    have e3 : zdeg (8 + (4 * k + 1 + 1 + 1)) = 2 := by
      unfold zdeg; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [e0, e1, e2, e3]
    ring

theorem zdeg_le (hN : 2 ≤ N) {t : Tri} (ht : t ∈ R) (_hu : t.across ∉ R) {i : ℕ}
    (hi : i < 8 * N - 12) :
    zdeg (8 + i) ≤ deg (base N R) (loc (8 * N) t (8 + i, -zig (8 * N) (8 + i))) := by
  have z0 := zig_spec (8 * N) (8 + i)
  have z1 := zig_spec (8 * N) (8 + i + 1)
  have z2 := zig_spec (8 * N) (8 + i - 1)
  have hne : ∀ a b a' b' : ℤ, (a ≠ a' ∨ b ≠ b') → loc (8 * N) t (a, b) ≠ loc (8 * N) t (a', b') := by
    intro a b a' b' h h'
    have := loc_inj h'
    omega
  have hup : loc (8 * N) t (8 + i, -zig (8 * N) (8 + i) + 1) ∈ base N R := by
    by_cases hz : zig (8 * N) (8 + i) = 0
    · rw [hz]
      exact mem_inner hN ht (by omega) (by omega) (by omega)
    · rw [show -zig (8 * N) (8 + i) + 1 = -(zig (8 * N) (8 + i) - 1) by ring]
      exact mem_zig hN ht (by omega) (by omega) (by omega) (by omega)
  have hupn : loc (8 * N) t (8 + i, -zig (8 * N) (8 + i) + 1) ∈
      nbrs (loc (8 * N) t (8 + i, -zig (8 * N) (8 + i))) := loc_nbrs (by rw [mk_mem_nbrs]; omega)
  have hrn : loc (8 * N) t (8 + i + 1, -zig (8 * N) (8 + i)) ∈
      nbrs (loc (8 * N) t (8 + i, -zig (8 * N) (8 + i))) := loc_nbrs (by rw [mk_mem_nbrs]; omega)
  have hln : loc (8 * N) t (8 + i - 1, -zig (8 * N) (8 + i)) ∈
      nbrs (loc (8 * N) t (8 + i, -zig (8 * N) (8 + i))) := loc_nbrs (by rw [mk_mem_nbrs]; omega)
  have hr : zig (8 * N) (8 + i) < zig (8 * N) (8 + i + 1) →
      loc (8 * N) t (8 + i + 1, -zig (8 * N) (8 + i)) ∈ base N R := fun h =>
    mem_zig hN ht (by omega) (by omega) (by omega) h
  have hl : zig (8 * N) (8 + i) < zig (8 * N) (8 + i - 1) →
      loc (8 * N) t (8 + i - 1, -zig (8 * N) (8 + i)) ∈ base N R := fun h =>
    mem_zig hN ht (by omega) (by omega) (by omega) h
  unfold zdeg
  split_ifs with h0 h2
  · exact deg_three hupn hrn hln (hne _ _ _ _ (by omega)) (hne _ _ _ _ (by omega))
      (hne _ _ _ _ (by omega)) hup (hr (by omega)) (hl (by omega))
  · exact card_pos.2 ⟨_, mem_filter.2 ⟨hupn, hup⟩⟩
  · by_cases h1 : i % 4 = 1
    · exact deg_two hupn hrn (hne _ _ _ _ (by omega)) hup (hr (by omega))
    · exact deg_two hupn hln (hne _ _ _ _ (by omega)) hup (hl (by omega))

theorem deg_prev (hN : 2 ≤ N) {t : Tri} (ht : t ∈ R) {b : ℤ} (h1 : 2 ≤ b) (h2 : b < 4 * N) :
    2 ≤ deg (base N R) (loc (8 * N) t (b, b)) :=
  deg_two (c := loc (8 * N) t (b + 1, b)) (c' := loc (8 * N) t (b, b - 1))
    (loc_nbrs (by rw [mk_mem_nbrs]; omega)) (loc_nbrs (by rw [mk_mem_nbrs]; omega))
    (fun h => by have := loc_inj h; omega) (mem_inner hN ht (by omega) (by omega) (by omega))
    (mem_inner hN ht (by omega) (by omega) (by omega))

theorem deg_next (hN : 2 ≤ N) {t : Tri} (ht : t ∈ R) {b : ℤ} (h1 : 2 ≤ b) (h2 : b < 4 * N) :
    2 ≤ deg (base N R) (loc (8 * N) t (8 * N - b, b)) :=
  deg_two (c := loc (8 * N) t (8 * N - b - 1, b)) (c' := loc (8 * N) t (8 * N - b, b - 1))
    (loc_nbrs (by rw [mk_mem_nbrs]; omega)) (loc_nbrs (by rw [mk_mem_nbrs]; omega))
    (fun h => by have := loc_inj h; omega) (mem_inner hN ht (by omega) (by omega) (by omega))
    (mem_inner hN ht (by omega) (by omega) (by omega))

/-- The sites that are counted: `0` for an exposed base, `1` and `2` for the exposed half diagonals. -/
noncomputable def pt (N : ℕ) (t : Tri) (κ : Fin 3) (i : ℕ) : ℤ × ℤ :=
  if κ = 0 then loc (8 * N) t (8 + i, -zig (8 * N) (8 + i))
  else if κ = 1 then loc (8 * N) t (8 * N - (2 + i), 2 + i) else loc (8 * N) t (2 + i, 2 + i)

/-- The positions that are counted along each side. -/
def rng (N : ℕ) (R : Finset Tri) (t : Tri) (κ : Fin 3) : Finset ℕ :=
  if κ = 0 then (if t.across ∈ R then ∅ else range (4 * (2 * N - 3)))
  else if κ = 1 then (if t.next ∈ R then ∅ else range (4 * N - 2))
  else (if t.prev ∈ R then ∅ else range (4 * N - 2))

theorem across_ne {t t' : Tri} (h : t.across = t'.across) : t = t' := by
  rw [← across_across t, h, across_across]

/-- Different positions give different sites. -/
theorem pt_inj (hN : 2 ≤ N) {t t' : Tri} (ht : t ∈ R) (ht' : t' ∈ R) {κ κ' : Fin 3} {i i' : ℕ}
    (hi : i ∈ rng N R t κ) (hi' : i' ∈ rng N R t' κ') (h : pt N t κ i = pt N t' κ' i') :
    t = t' ∧ κ = κ' ∧ i = i' := by
  have hM : (0 : ℤ) < 8 * N := by omega
  -- the closed triangles that contain a site of each kind
  have k0 : ∀ {t : Tri} (_ : t ∈ R) {i : ℕ} (_ : i ∈ rng N R t 0), t.across ∉ R ∧ i < 8 * N - 12 ∧
      Tc (8 * N) (8 * N - (8 + i)) (zig (8 * N) (8 + i)) ∧
      loc (8 * N) t.across (8 * N - (8 + i), zig (8 * N) (8 + i)) = pt N t 0 i := by
    intro t _ i hi
    unfold rng at hi
    rw [ite_eq_left rfl] at hi
    split_ifs at hi with hu
    · exact absurd hi (notMem_empty _)
    rw [mem_range] at hi
    have hz := zig_spec (8 * N) (8 + i)
    refine ⟨hu, by omega, ⟨by omega, by omega, by omega⟩, ?_⟩
    rw [loc_across, sub_sub_cancel]; rfl
  have k1 : ∀ {t : Tri} (_ : t ∈ R) {i : ℕ} (_ : i ∈ rng N R t 1), t.next ∉ R ∧ i < 4 * N - 2 ∧
      Tc (8 * N) (8 * N - (2 + i)) (2 + i) ∧
      loc (8 * N) t (8 * N - (2 + i), 2 + i) = pt N t 1 i := by
    intro t _ i hi
    unfold rng at hi
    rw [ite_eq_right (by decide), ite_eq_left rfl] at hi
    split_ifs at hi with hu
    · exact absurd hi (notMem_empty _)
    rw [mem_range] at hi
    exact ⟨hu, by omega, ⟨by omega, by omega, by omega⟩, rfl⟩
  have k2 : ∀ {t : Tri} (_ : t ∈ R) {i : ℕ} (_ : i ∈ rng N R t 2), t.prev ∉ R ∧ i < 4 * N - 2 ∧
      Tc (8 * N) (2 + i) (2 + i) ∧ loc (8 * N) t (2 + i, 2 + i) = pt N t 2 i := by
    intro t _ i hi
    unfold rng at hi
    rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hi
    split_ifs at hi with hu
    · exact absurd hi (notMem_empty _)
    rw [mem_range] at hi
    exact ⟨hu, by omega, ⟨by omega, by omega, by omega⟩, rfl⟩
  have c01 : ∀ {t t' : Tri} (_ : t ∈ R) (_ : t' ∈ R) {i i' : ℕ} (_ : i ∈ rng N R t 0)
      (_ : i' ∈ rng N R t' 1), pt N t 0 i ≠ pt N t' 1 i' := by
    intro t t' ht ht' i i' hi hi' h
    obtain ⟨a1, a2, a3, a4⟩ := k0 ht hi
    obtain ⟨b1, b2, b3, b4⟩ := k1 ht' hi'
    have hz := zig_spec (8 * N) (8 + i)
    rcases loc_unique hM b3 a3 (a4.trans (h.trans b4.symm)) (by omega) (by omega) with
      ⟨q, -⟩ | ⟨-, -, q, -⟩ | ⟨-, -, q, q'⟩ | ⟨-, q, -⟩
    · exact a1 (q ▸ ht')
    all_goals omega
  have c02 : ∀ {t t' : Tri} (_ : t ∈ R) (_ : t' ∈ R) {i i' : ℕ} (_ : i ∈ rng N R t 0)
      (_ : i' ∈ rng N R t' 2), pt N t 0 i ≠ pt N t' 2 i' := by
    intro t t' ht ht' i i' hi hi' h
    obtain ⟨a1, a2, a3, a4⟩ := k0 ht hi
    obtain ⟨b1, b2, b3, b4⟩ := k2 ht' hi'
    have hz := zig_spec (8 * N) (8 + i)
    rcases loc_unique hM b3 a3 (a4.trans (h.trans b4.symm)) (by omega) (by omega) with
      ⟨q, -⟩ | ⟨-, -, q, -⟩ | ⟨-, q, -⟩ | ⟨-, -, q, q'⟩
    · exact a1 (q ▸ ht')
    all_goals omega
  have c12 : ∀ {t t' : Tri} (_ : t ∈ R) (_ : t' ∈ R) {i i' : ℕ} (_ : i ∈ rng N R t 1)
      (_ : i' ∈ rng N R t' 2), pt N t 1 i ≠ pt N t' 2 i' := by
    intro t t' ht ht' i i' hi hi' h
    obtain ⟨a1, a2, a3, a4⟩ := k1 ht hi
    obtain ⟨b1, b2, b3, b4⟩ := k2 ht' hi'
    rcases loc_unique hM b3 a3 (a4.trans (h.trans b4.symm)) (by omega) (by omega) with
      ⟨-, q, -⟩ | ⟨-, -, q, -⟩ | ⟨-, q, -⟩ | ⟨q, -⟩
    · omega
    · omega
    · omega
    · exact b1 (q ▸ ht)
  have hk : ∀ κ : Fin 3, κ = 0 ∨ κ = 1 ∨ κ = 2 := by decide
  rcases hk κ with rfl | rfl | rfl <;> rcases hk κ' with rfl | rfl | rfl
  · obtain ⟨a1, a2, a3, a4⟩ := k0 ht hi
    obtain ⟨b1, b2, b3, b4⟩ := k0 ht' hi'
    have hz := zig_spec (8 * N) (8 + i)
    have hz' := zig_spec (8 * N) (8 + i')
    rcases loc_unique hM a3 b3 (b4.trans (h.symm.trans a4.symm)) (by omega) (by omega) with
      ⟨q, q', -⟩ | ⟨q, -⟩ | ⟨-, q, -⟩ | ⟨-, q, -⟩
    · exact ⟨(across_ne q).symm, rfl, by omega⟩
    · rw [across_across] at q
      exact absurd (q ▸ ht) b1
    · omega
    · omega
  · exact absurd h (c01 ht ht' hi hi')
  · exact absurd h (c02 ht ht' hi hi')
  · exact absurd h.symm (c01 ht' ht hi' hi)
  · obtain ⟨a1, a2, a3, a4⟩ := k1 ht hi
    obtain ⟨b1, b2, b3, b4⟩ := k1 ht' hi'
    rcases loc_unique hM a3 b3 (b4.trans (h.symm.trans a4.symm)) (by omega) (by omega) with
      ⟨q, q', -⟩ | ⟨-, -, q, -⟩ | ⟨q, -⟩ | ⟨-, q, -⟩
    · exact ⟨q.symm, rfl, by omega⟩
    · omega
    · exact absurd (q ▸ ht') a1
    · omega
  · exact absurd h (c12 ht ht' hi hi')
  · exact absurd h.symm (c02 ht' ht hi' hi)
  · exact absurd h.symm (c12 ht' ht hi' hi)
  · obtain ⟨a1, a2, a3, a4⟩ := k2 ht hi
    obtain ⟨b1, b2, b3, b4⟩ := k2 ht' hi'
    rcases loc_unique hM a3 b3 (b4.trans (h.symm.trans a4.symm)) (by omega) (by omega) with
      ⟨q, q', -⟩ | ⟨-, -, q, -⟩ | ⟨-, q, -⟩ | ⟨q, -⟩
    · exact ⟨q.symm, rfl, by omega⟩
    · omega
    · omega
    · exact absurd (q ▸ ht') a1

/-- The scaled boundary length of one triangle. -/
def wt (N : ℕ) (R : Finset Tri) (t : Tri) : ℕ :=
  (if t.across ∈ R then 0 else 8 * N) + (if t.next ∈ R then 0 else 4 * N) +
    (if t.prev ∈ R then 0 else 4 * N)

theorem le_edgePerim_base (hN : 2 ≤ N) (R : Finset Tri) :
    2 * ∑ t ∈ R, wt N R t ≤ edgePerim (base N R) + 32 * R.card := by
  classical
  set I : Finset (Σ _ : Tri, Σ _ : Fin 3, ℕ) := R.sigma fun t => univ.sigma fun κ => rng N R t κ with hI
  set f : (Σ _ : Tri, Σ _ : Fin 3, ℕ) → ℤ × ℤ := fun x => pt N x.1 x.2.1 x.2.2 with hf
  have hinj : Set.InjOn f I := by
    rintro ⟨t, κ, i⟩ hx ⟨t', κ', i'⟩ hy hxy
    rw [mem_coe, hI, mem_sigma, mem_sigma] at hx hy
    obtain ⟨rfl, rfl, rfl⟩ := pt_inj hN hx.1 hy.1 hx.2.2 hy.2.2 hxy
    rfl
  have hdis : Disjoint (I.image f) (base N R) := by
    rw [disjoint_left]
    intro d hd hd'
    obtain ⟨⟨t, κ, i⟩, hx, rfl⟩ := mem_image.1 hd
    rw [hI, mem_sigma, mem_sigma] at hx
    refine (mem_base (by omega)).1 hd' ?_
    have hi := hx.2.2
    simp only [rng] at hi
    simp only [hf, pt]
    split_ifs at hi ⊢ <;> first
      | exact absurd hi (notMem_empty _)
      | (rw [mem_range] at hi
         first
          | exact out_zig hN ‹_› (by omega) (by omega)
          | exact out_next hN ‹_› (by omega) (by omega)
          | exact out_prev hN ‹_› (by omega) (by omega))
  have h1 := sum_deg_le _ _ hdis
  rw [sum_image hinj, hI, sum_sigma] at h1
  have h2 : ∀ t ∈ R, 2 * wt N R t ≤
      ∑ x ∈ univ.sigma (fun κ => rng N R t κ), deg (base N R) (f ⟨t, x⟩) + 32 := by
    intro t ht
    rw [sum_sigma, Fin.sum_univ_three]
    have a0 : 2 * (if t.across ∈ R then 0 else 8 * N) ≤
        ∑ i ∈ rng N R t 0, deg (base N R) (f ⟨t, 0, i⟩) + 24 := by
      unfold rng
      rw [ite_eq_left rfl]
      split_ifs with hu
      · omega
      · have : ∑ i ∈ range (4 * (2 * N - 3)), zdeg (8 + i) ≤
            ∑ i ∈ range (4 * (2 * N - 3)), deg (base N R) (f ⟨t, 0, i⟩) :=
          sum_le_sum fun i hi => zdeg_le hN ht hu (by rw [mem_range] at hi; omega)
        rw [sum_zdeg] at this
        omega
    have a1 : 2 * (if t.next ∈ R then 0 else 4 * N) ≤
        ∑ i ∈ rng N R t 1, deg (base N R) (f ⟨t, 1, i⟩) + 4 := by
      unfold rng
      rw [ite_eq_right (show ¬ (1 : Fin 3) = 0 by decide), ite_eq_left rfl]
      split_ifs with hu
      · omega
      · have := card_nsmul_le_sum (range (4 * N - 2)) (fun i => deg (base N R) (f ⟨t, 1, i⟩)) 2
          fun i hi => by
            rw [mem_range] at hi
            exact deg_next hN ht (b := 2 + i) (by omega) (by omega)
        rw [card_range, smul_eq_mul] at this
        omega
    have a2 : 2 * (if t.prev ∈ R then 0 else 4 * N) ≤
        ∑ i ∈ rng N R t 2, deg (base N R) (f ⟨t, 2, i⟩) + 4 := by
      unfold rng
      rw [ite_eq_right (show ¬ (2 : Fin 3) = 0 by decide), ite_eq_right (show ¬ (2 : Fin 3) = 1 by decide)]
      split_ifs with hu
      · omega
      · have := card_nsmul_le_sum (range (4 * N - 2)) (fun i => deg (base N R) (f ⟨t, 2, i⟩)) 2
          fun i hi => by
            rw [mem_range] at hi
            exact deg_prev hN ht (b := 2 + i) (by omega) (by omega)
        rw [card_range, smul_eq_mul] at this
        omega
    unfold wt
    omega
  have h3 := sum_le_sum h2
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at h3
  omega

open Classical in
/-- The places where a site can be: the outline of one triangle, and its three corners. -/
noncomputable def places (N : ℕ) (R : Finset Tri) (t : Tri) : Finset (ℤ × ℤ) :=
  (if t.across ∈ R then ∅ else
    (range (8 * N + 1)).image fun i : ℕ => loc (8 * N) t (i, -zig (8 * N) i)) ∪
  (if t.next ∈ R then ∅ else (range (4 * N + 1)).image fun i : ℕ => loc (8 * N) t (8 * N - i, i)) ∪
  (if t.prev ∈ R then ∅ else (range (4 * N + 1)).image fun i : ℕ => loc (8 * N) t (i, i)) ∪
  {loc (8 * N) t (0, 0), loc (8 * N) t (8 * N, 0), loc (8 * N) t (4 * N, 4 * N)}

theorem card_places (N : ℕ) (R : Finset Tri) (t : Tri) : (places N R t).card ≤ wt N R t + 6 := by
  classical
  have h0 : (if t.across ∈ R then ∅ else (range (8 * N + 1)).image fun i : ℕ =>
      loc (8 * N) t (i, -zig (8 * N) i)).card ≤ (if t.across ∈ R then 0 else 8 * N) + 1 := by
    split_ifs
    · simp
    · exact card_image_le.trans (by rw [card_range])
  have h1 : (if t.next ∈ R then ∅ else (range (4 * N + 1)).image fun i : ℕ =>
      loc (8 * N) t (8 * N - i, i)).card ≤ (if t.next ∈ R then 0 else 4 * N) + 1 := by
    split_ifs
    · simp
    · exact card_image_le.trans (by rw [card_range])
  have h2 : (if t.prev ∈ R then ∅ else (range (4 * N + 1)).image fun i : ℕ =>
      loc (8 * N) t (i, i)).card ≤ (if t.prev ∈ R then 0 else 4 * N) + 1 := by
    split_ifs
    · simp
    · exact card_image_le.trans (by rw [card_range])
  have h3 := card_le_three (a := loc (8 * N) t (0, 0)) (b := loc (8 * N) t (8 * N, 0))
    (c := loc (8 * N) t (4 * N, 4 * N))
  unfold places wt
  refine (card_union_le _ _).trans ((add_le_add ((card_union_le _ _).trans (add_le_add
    ((card_union_le _ _).trans (add_le_add h0 h1)) h2)) h3).trans (by omega))

/-- Every site is in one of the places. -/
theorem sites_subset (hN : 2 ≤ N) (R : Finset Tri) :
    (base N R).biUnion nbrs \ base N R ⊆ R.biUnion (places N R) := by
  classical
  intro s hs
  rw [mem_sdiff, mem_biUnion, mem_base (by omega), not_not] at hs
  obtain ⟨⟨c, hc, hcs⟩, t, ht, a, b, ⟨q1, q2, q3⟩, rfl, hz⟩ := hs
  have hcs := mem_nbrs_comm.1 hcs
  rw [mem_base (by omega)] at hc
  rw [mem_biUnion]
  -- the three kinds of places
  have pz : ∀ u ∈ R, u.across ∉ R → ∀ a : ℤ, 0 ≤ a → a ≤ 8 * N →
      ∃ v ∈ R, loc (8 * N) u (a, -zig (8 * N) a) ∈ places N R v := by
    intro u hu hu' a h1 h2
    refine ⟨u, hu, ?_⟩
    unfold places
    rw [ite_eq_right hu']
    refine mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image.2 ⟨a.toNat, ?_, ?_⟩)))
    · rw [mem_range]; omega
    · rw [Int.toNat_of_nonneg h1]
  have pn : ∀ u ∈ R, u.next ∉ R → ∀ b : ℤ, 0 ≤ b → b ≤ 4 * N →
      ∃ v ∈ R, loc (8 * N) u (8 * N - b, b) ∈ places N R v := by
    intro u hu hu' b h1 h2
    refine ⟨u, hu, ?_⟩
    unfold places
    rw [ite_eq_right hu']
    refine mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨b.toNat, ?_, ?_⟩)))
    · rw [mem_range]; omega
    · rw [Int.toNat_of_nonneg h1]
  have pp : ∀ u ∈ R, u.prev ∉ R → ∀ b : ℤ, 0 ≤ b → b ≤ 4 * N →
      ∃ v ∈ R, loc (8 * N) u (b, b) ∈ places N R v := by
    intro u hu hu' b h1 h2
    refine ⟨u, hu, ?_⟩
    unfold places
    rw [ite_eq_right hu']
    refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨b.toNat, ?_, ?_⟩))
    · rw [mem_range]; omega
    · rw [Int.toNat_of_nonneg h1]
  have p0 : ∀ u ∈ R, ∀ x y : ℤ, ((x = 0 ∧ y = 0) ∨ (x = 8 * N ∧ y = 0) ∨ (x = 4 * N ∧ y = 4 * N)) →
      ∃ v ∈ R, loc (8 * N) u (x, y) ∈ places N R v := by
    intro u hu x y h
    refine ⟨u, hu, mem_union_right _ ?_⟩
    rw [mem_insert, mem_insert, mem_singleton]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have z0 := zig_spec (8 * N) a
  have z1 := zig_spec (8 * N) (a + 1)
  have z2 := zig_spec (8 * N) (a - 1)
  -- the cell is not in a closed outside triangle, except in a zigzag
  have hno : ∀ u ∉ R, ∀ x y : ℤ, Tc (8 * N) x y → (u.across ∈ R → zig (8 * N) x ≤ y) →
      loc (8 * N) u (x, y) = c → False := fun u hu x y h1 h2 h3 => hc (h3 ▸ out_loc hu h1 h2)
  -- corners
  have corner : ∀ u : Tri, (∃ d ∈ nbrs (loc (8 * N) u (0, 0)), ¬ Out N R d) →
      ∃ v ∈ R, loc (8 * N) u (0, 0) ∈ places N R v := by
    rintro u ⟨d, hd, hdo⟩
    have side : ∀ w : Tri, d = loc (8 * N) w (1, 0) → loc (8 * N) w (0, 0) = loc (8 * N) u (0, 0) →
        ∃ v ∈ R, loc (8 * N) u (0, 0) ∈ places N R v := by
      intro w h1 h2
      have y1 := zig_spec (8 * N) 1
      have y2 := zig_spec (8 * N) (8 * N - 1)
      by_cases hw : w ∈ R
      · obtain ⟨v, hv, h⟩ := p0 w hw 0 0 (Or.inl ⟨rfl, rfl⟩)
        exact ⟨v, hv, h2 ▸ h⟩
      · by_cases hw' : w.across ∈ R
        · obtain ⟨v, hv, h⟩ := p0 w.across hw' (8 * N) 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))
          refine ⟨v, hv, ?_⟩
          rwa [loc_across, sub_self, neg_zero, h2] at h
        · exact absurd (h1 ▸ out_loc hw ⟨by omega, by omega, by omega⟩ fun h => absurd h hw') hdo
    have rot : ∀ (w : Tri) (x y : ℤ), loc (8 * N) w.prev.across (x, y) = loc (8 * N) w (-y, x) :=
      fun w x y => by rw [loc_across, loc_prev, sub_sub_cancel]
    have rot' : ∀ (w : Tri) (x y : ℤ), loc (8 * N) w.across.next (x, y) = loc (8 * N) w (y, -x) :=
      fun w x y => by rw [loc_next, loc_across, sub_sub_cancel]
    rcases nbrs_loc hd with h | h | h | h
    · exact side u (by rw [h, zero_add]) rfl
    · refine side u.prev.across.prev.across ?_ ?_
      · rw [h, rot, rot]; norm_num
      · rw [rot, rot]; norm_num
    · refine side u.prev.across ?_ ?_
      · rw [h, rot]; norm_num
      · rw [rot]; norm_num
    · refine side u.across.next ?_ ?_
      · rw [h, rot']; norm_num
      · rw [rot']; norm_num
  have ends := nbrs_loc hcs
  have onzig : t.across ∈ R → b = zig (8 * N) a →
      ∃ v ∈ R, loc (8 * N) t (a, b) ∈ places N R v := by
    intro hac hb
    obtain ⟨v, hv, h⟩ := pz t.across hac (by rwa [across_across]) (8 * N - a) (by omega) (by omega)
    refine ⟨v, hv, ?_⟩
    rwa [zig_symm, loc_across, sub_sub_cancel, neg_neg, ← hb] at h
  rcases eq_or_lt_of_le q1 with rfl | hb
  · -- on the base
    by_cases ha0 : a = 0
    · subst ha0
      exact corner t ⟨c, hcs, hc⟩
    by_cases ha1 : a = 8 * N
    · subst ha1
      have e : loc (8 * N) t.next (0, 0) = loc (8 * N) t (8 * N, 0) := by rw [loc_next, sub_zero]
      have := corner t.next ⟨c, by rwa [e], hc⟩
      rwa [e] at this
    by_cases hac : t.across ∈ R
    · exact onzig hac (by have := hz hac; omega)
    · exfalso
      rcases ends with h | h | h | h
      · exact hno t ht _ _ ⟨by omega, by omega, by omega⟩ (fun h => absurd h hac) h.symm
      · exact hno t ht _ _ ⟨by omega, by omega, by omega⟩ (fun h => absurd h hac) h.symm
      · exact hno t ht _ _ ⟨by omega, by omega, by omega⟩ (fun h => absurd h hac) h.symm
      · refine hno t.across hac (8 * N - a) 1 ⟨by omega, by omega, by omega⟩
          (fun h => absurd h (by rwa [across_across])) ?_
        rw [h, loc_across, sub_sub_cancel, zero_sub]
  by_cases c1 : a = b
  · subst c1
    by_cases c2 : a = 4 * N
    · -- the centre of a square
      subst c2
      have mid : ∀ w : Tri, loc (8 * N) w (4 * N, 4 * N) = loc (8 * N) t (4 * N, 4 * N) →
          loc (8 * N) w (4 * N, 4 * N - 1) = c →
          ∃ v ∈ R, loc (8 * N) t (4 * N, 4 * N) ∈ places N R v := by
        intro w h1 h2
        by_cases hw : w ∈ R
        · obtain ⟨v, hv, h⟩ := p0 w hw _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩))
          exact ⟨v, hv, h1 ▸ h⟩
        · exact (hno w hw _ _ ⟨by omega, by omega, by omega⟩ (fun _ => by omega) h2).elim
      have e8 : 8 * (N : ℤ) - 4 * N = 4 * N := by ring
      have e9 : 8 * (N : ℤ) - (4 * N - 1) = 4 * N + 1 := by ring
      rcases ends with h | h | h | h
      · exact mid t.next (by rw [loc_next, e8]) (by rw [loc_next, e9, h])
      · exact mid t.prev (by rw [loc_prev, e8]) (by rw [loc_prev, e8, h])
      · exact mid t.next.next (by rw [loc_next, loc_next, e8])
          (by rw [loc_next, loc_next, e8, e9, h])
      · exact mid t rfl h.symm
    · -- the diagonal through the left end
      by_cases hp : t.prev ∈ R
      · obtain ⟨v, hv, h⟩ := pn t.prev hp (by rwa [prev_next]) a (by omega) (by omega)
        refine ⟨v, hv, ?_⟩
        rwa [loc_prev, sub_sub_cancel] at h
      · exfalso
        have y1 := zig_spec (8 * N) (8 * N - a)
        have y2 := zig_spec (8 * N) (8 * N - a - 1)
        rcases ends with h | h | h | h
        · exact hno t ht _ _ ⟨by omega, by omega, by omega⟩ (fun _ => by omega) h.symm
        · refine hno t.prev hp (8 * N - a) (a - 1) ⟨by omega, by omega, by omega⟩
            (fun _ => by omega) ?_
          rw [h, loc_prev, sub_sub_cancel]
        · refine hno t.prev hp (8 * N - a - 1) a ⟨by omega, by omega, by omega⟩
            (fun _ => by omega) ?_
          rw [h, loc_prev]; congr 2; ring
        · exact hno t ht _ _ ⟨by omega, by omega, by omega⟩ (fun _ => by omega) h.symm
  by_cases c2 : a + b = 8 * N
  · -- the diagonal through the right end
    obtain rfl : a = 8 * N - b := by omega
    by_cases hp : t.next ∈ R
    · obtain ⟨v, hv, h⟩ := pp t.next hp (by rwa [next_prev]) b (by omega) (by omega)
      refine ⟨v, hv, ?_⟩
      rwa [loc_next] at h
    · exfalso
      have y1 := zig_spec (8 * N) b
      have y2 := zig_spec (8 * N) (b + 1)
      rcases ends with h | h | h | h
      · refine hno t.next hp b (b - 1) ⟨by omega, by omega, by omega⟩ (fun _ => by omega) ?_
        rw [h, loc_next]; congr 2; ring
      · exact hno t ht _ _ ⟨by omega, by omega, by omega⟩ (fun _ => by omega) h.symm
      · refine hno t.next hp (b + 1) b ⟨by omega, by omega, by omega⟩ (fun _ => by omega) ?_
        rw [h, loc_next]
      · exact hno t ht _ _ ⟨by omega, by omega, by omega⟩ (fun _ => by omega) h.symm
  -- strictly inside
  have hac : t.across ∈ R := by
    by_contra hac
    rcases ends with h | h | h | h <;>
      exact hno t ht _ _ ⟨by omega, by omega, by omega⟩ (fun h => absurd h hac) h.symm
  refine onzig hac ?_
  by_contra hne
  have := hz hac
  rcases ends with h | h | h | h <;>
    exact hno t ht _ _ ⟨by omega, by omega, by omega⟩ (fun _ => by omega) h.symm

theorem sitePerim_base_le (hN : 2 ≤ N) (R : Finset Tri) :
    sitePerim (base N R) ≤ ∑ t ∈ R, wt N R t + 6 * R.card := by
  refine (card_le_card (sites_subset hN R)).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum fun t _ => card_places N R t).trans ?_
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]

theorem exc_base_le (hN : 2 ≤ N) (R : Finset Tri) :
    exc (base N R) ≤ 2 * ∑ t ∈ R, (wt N R t : ℤ) + 144 * R.card := by
  have h1 := sitePerim_base_le hN R
  have h2 := le_edgePerim_base hN R
  unfold exc
  zify at h1 h2
  omega

theorem edgePerim_base_le (hN : 2 ≤ N) (R : Finset Tri) :
    edgePerim (base N R) ≤ 100 * N * R.card := by
  refine (edgePerim_le_four_mul _).trans ((Nat.mul_le_mul_left 4 (sitePerim_base_le hN R)).trans ?_)
  have h : ∑ t ∈ R, wt N R t ≤ R.card * (16 * N) := by
    rw [← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun t _ => ?_
    unfold wt
    split_ifs <;> omega
  nlinarith [Nat.zero_le R.card, Nat.mul_le_mul_left R.card hN]

theorem sum_wt (N : ℕ) (R : Finset Tri) : (∑ t ∈ R, (wt N R t : ℝ)) = 8 * N * triPerim R := by
  unfold triPerim
  rw [mul_sum]
  refine sum_congr rfl fun t _ => ?_
  unfold wt
  push_cast
  split_ifs <;> ring

end Real

end SquareRootLimitPolyominoSitePerimeter
