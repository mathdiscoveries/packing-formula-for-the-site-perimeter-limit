/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Outline
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The Euler relation for an admissible set of cells

For an admissible set `P` the number of cells minus the number of adjacent pairs plus the number of full
two-by-two blocks is one, and no two-by-two block has exactly one diagonal pair occupied. Both follow
from one count in a large box: a connected graph on `v` vertices has at least `v - 1` edges, and this is
applied to `P` and to the rest of the box after one redundant edge is deleted for every full block (and
one more in the rest of the box, which surrounds `P`).
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Charge

open Finset

/-! ## Edges coded by their left or lower end -/

/-- One step along a horizontal edge coded in `A` or a vertical edge coded in `B`. -/
def Step (A B : Finset (ℤ × ℤ)) (c d : ℤ × ℤ) : Prop :=
  (c ∈ A ∧ d = (c.1 + 1, c.2)) ∨ (d ∈ A ∧ c = (d.1 + 1, d.2)) ∨
    (c ∈ B ∧ d = (c.1, c.2 + 1)) ∨ (d ∈ B ∧ c = (d.1, d.2 + 1))

/-- Joined by a path of coded edges. -/
abbrev Joined (A B : Finset (ℤ × ℤ)) : ℤ × ℤ → ℤ × ℤ → Prop :=
  Relation.ReflTransGen (Step A B)

theorem Step.symm {A B : Finset (ℤ × ℤ)} {c d : ℤ × ℤ} (h : Step A B c d) : Step A B d c := by
  unfold Step at *
  tauto

theorem Joined.symm {A B : Finset (ℤ × ℤ)} {c d : ℤ × ℤ} (h : Joined A B c d) : Joined A B d c :=
  (@Relation.ReflTransGen.stdSymm _ (Step A B) ⟨fun _ _ h => h.symm⟩).symm _ _ h

theorem joined_right {A B : Finset (ℤ × ℤ)} {x y : ℤ} (h : (x, y) ∈ A) :
    Joined A B (x, y) (x + 1, y) :=
  Relation.ReflTransGen.single (Or.inl ⟨h, rfl⟩)

theorem joined_up {A B : Finset (ℤ × ℤ)} {x y : ℤ} (h : (x, y) ∈ B) :
    Joined A B (x, y) (x, y + 1) :=
  Relation.ReflTransGen.single (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))

theorem card_le_of_joined {X A B : Finset (ℤ × ℤ)}
    (hA : ∀ c ∈ A, c ∈ X ∧ (c.1 + 1, c.2) ∈ X) (hB : ∀ c ∈ B, c ∈ X ∧ (c.1, c.2 + 1) ∈ X)
    {r : ℤ × ℤ} (hr : r ∈ X) (h : ∀ c ∈ X, Joined A B r c) : X.card ≤ A.card + B.card + 1 := by
  let G : SimpleGraph X := SimpleGraph.fromRel (fun c d => Step A B c d)
  have hreach : ∀ c, Joined A B r c → ∃ hc : c ∈ X, G.Reachable ⟨r, hr⟩ ⟨c, hc⟩ := by
    intro c hc
    induction hc with
    | refl => exact ⟨hr, SimpleGraph.Reachable.refl _⟩
    | @tail b c _ hs ih =>
      obtain ⟨hb, hrb⟩ := ih
      have hc : c ∈ X := by
        rcases hs with ⟨h1, rfl⟩ | ⟨h1, -⟩ | ⟨h1, rfl⟩ | ⟨h1, -⟩
        · exact (hA _ h1).2
        · exact (hA _ h1).1
        · exact (hB _ h1).2
        · exact (hB _ h1).1
      refine ⟨hc, hrb.trans (SimpleGraph.Adj.reachable ?_)⟩
      refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, Or.inl hs⟩
      intro he
      have he' : b = c := congrArg Subtype.val he
      subst he'
      rcases hs with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩ <;>
      · have h3 := congrArg Prod.fst h2
        have h4 := congrArg Prod.snd h2
        simp at h3 h4
  have hconn : G.Connected := (SimpleGraph.connected_iff_exists_forall_reachable _).2
    ⟨⟨r, hr⟩, fun c => (hreach c (h c c.2)).2⟩
  let f : (A ⊕ B) → Sym2 X := Sum.elim
    (fun a => s(⟨a, (hA a a.2).1⟩, ⟨_, (hA a a.2).2⟩))
    (fun b => s(⟨b, (hB b b.2).1⟩, ⟨_, (hB b b.2).2⟩))
  have hsub : G.edgeSet ⊆ Set.range f := by
    intro e
    induction e using Sym2.ind with
    | _ c d =>
      intro he
      have he' := (SimpleGraph.fromRel_adj _ _ _).1 ((SimpleGraph.mem_edgeSet _).1 he)
      have key : ∀ c d : X, Step A B c d → s(c, d) ∈ Set.range f := by
        rintro ⟨c, hc⟩ ⟨d, hd⟩ hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only at h1 h2 <;> subst h2
        · exact ⟨Sum.inl ⟨_, h1⟩, rfl⟩
        · exact ⟨Sum.inl ⟨_, h1⟩, Sym2.eq_swap⟩
        · exact ⟨Sum.inr ⟨_, h1⟩, rfl⟩
        · exact ⟨Sum.inr ⟨_, h1⟩, Sym2.eq_swap⟩
      rcases he'.2 with h | h
      · exact key c d h
      · rw [Sym2.eq_swap]; exact key d c h
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  have h2 : Nat.card G.edgeSet ≤ Nat.card (Set.range f) := Nat.card_mono (Set.toFinite _) hsub
  have h3 := Finite.card_range_le f
  have h4 : Nat.card (A ⊕ B) = A.card + B.card := by
    rw [Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe,
      Fintype.card_coe]
  have h5 : Nat.card X = X.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  omega

/-! ## Horizontal and vertical pairs, and full blocks -/

/-- Horizontal pairs in `X`. -/
def hor (X : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := X.filter fun c => (c.1 + 1, c.2) ∈ X

/-- Vertical pairs in `X`. -/
def ver (X : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := X.filter fun c => (c.1, c.2 + 1) ∈ X

/-- Full blocks in `X`. -/
def blk (X : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  X.filter fun c => (c.1 + 1, c.2) ∈ X ∧ (c.1, c.2 + 1) ∈ X ∧ (c.1 + 1, c.2 + 1) ∈ X

/-- Horizontal pairs that are not the top of a full block. -/
def hor' (X : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := (hor X).filter fun c => (c.1, c.2 - 1) ∉ blk X

theorem mem_hor {X : Finset (ℤ × ℤ)} {x y : ℤ} : (x, y) ∈ hor X ↔ (x, y) ∈ X ∧ (x + 1, y) ∈ X := by
  simp [hor]

theorem mem_ver {X : Finset (ℤ × ℤ)} {x y : ℤ} : (x, y) ∈ ver X ↔ (x, y) ∈ X ∧ (x, y + 1) ∈ X := by
  simp [ver]

theorem mem_blk {X : Finset (ℤ × ℤ)} {x y : ℤ} : (x, y) ∈ blk X ↔
    (x, y) ∈ X ∧ (x + 1, y) ∈ X ∧ (x, y + 1) ∈ X ∧ (x + 1, y + 1) ∈ X := by
  simp [blk]

theorem mem_hor' {X : Finset (ℤ × ℤ)} {x y : ℤ} :
    (x, y) ∈ hor' X ↔ (x, y) ∈ hor X ∧ (x, y - 1) ∉ blk X := by
  simp [hor']

theorem card_hor'_add (X : Finset (ℤ × ℤ)) : (hor' X).card + (blk X).card = (hor X).card := by
  have h1 := card_filter_add_card_filter_not (s := hor X) (fun c => (c.1, c.2 - 1) ∈ blk X)
  have h2 : ((hor X).filter fun c => (c.1, c.2 - 1) ∈ blk X).card = (blk X).card := by
    refine card_bij (fun c _ => (c.1, c.2 - 1)) ?_ ?_ ?_
    · intro c hc
      exact (mem_filter.1 hc).2
    · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
      simp only [Prod.mk.injEq] at h
      ext <;> simp only <;> omega
    · rintro ⟨a, b⟩ hc
      have hc' := mem_blk.1 hc
      refine ⟨(a, b + 1), mem_filter.2 ⟨mem_hor.2 ⟨hc'.2.2.1, hc'.2.2.2⟩, ?_⟩, ?_⟩
      · simpa using hc
      · simp
  unfold hor'
  omega

/-- Going down through full blocks, a horizontal pair is joined by the remaining edges as soon as the
lowest one of its column is. -/
theorem joined_descend {X A : Finset (ℤ × ℤ)} {x y₀ : ℤ}
    (hA : ∀ y, y₀ < y → (x, y) ∈ hor' X → (x, y) ∈ A)
    (h0 : (x, y₀) ∈ hor X → Joined A (ver X) (x, y₀) (x + 1, y₀)) (k : ℕ) :
    (x, y₀ + k) ∈ hor X → Joined A (ver X) (x, y₀ + k) (x + 1, y₀ + k) := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    intro hk
    have e : y₀ + ((k + 1 : ℕ) : ℤ) = y₀ + k + 1 := by push_cast; ring
    rw [e] at hk ⊢
    by_cases hb : (x, y₀ + k) ∈ blk X
    · have hb' := mem_blk.1 hb
      have h1 := ih (mem_hor.2 ⟨hb'.1, hb'.2.1⟩)
      have h2 : Joined A (ver X) (x, y₀ + k) (x, y₀ + k + 1) :=
        joined_up (mem_ver.2 ⟨hb'.1, hb'.2.2.1⟩)
      have h3 : Joined A (ver X) (x + 1, y₀ + k) (x + 1, y₀ + k + 1) :=
        joined_up (mem_ver.2 ⟨hb'.2.1, hb'.2.2.2⟩)
      exact (h2.symm.trans h1).trans h3
    · refine joined_right (hA _ (by omega) (mem_hor'.2 ⟨hk, ?_⟩))
      simpa using hb

theorem joined_row {A B : Finset (ℤ × ℤ)} {a y : ℤ} {b : ℤ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x < b → Joined A B (x, y) (x + 1, y)) : Joined A B (a, y) (b, y) := by
  have key : ∀ k : ℕ, a + k ≤ b → Joined A B (a, y) (a + k, y) := by
    intro k
    induction k with
    | zero => intro _; simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      rw [← add_assoc]
      exact (ih (by omega)).trans (h _ (by omega) (by omega))
  have := key (b - a).toNat (by omega)
  rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this

theorem joined_col {A B : Finset (ℤ × ℤ)} {a x : ℤ} {b : ℤ} (hab : a ≤ b)
    (h : ∀ y, a ≤ y → y < b → (x, y) ∈ B) : Joined A B (x, a) (x, b) := by
  have key : ∀ k : ℕ, a + k ≤ b → Joined A B (x, a) (x, a + k) := by
    intro k
    induction k with
    | zero => intro _; simpa using Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      rw [← add_assoc]
      exact (ih (by omega)).trans (joined_up (h _ (by omega) (by omega)))
  have := key (b - a).toNat (by omega)
  rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this

/-! ## The box -/

/-- The box of side `2 n + 1`. -/
def box (n : ℤ) : Finset (ℤ × ℤ) := Icc (-n) n ×ˢ Icc (-n) n

theorem mem_box {n x y : ℤ} : (x, y) ∈ box n ↔ (-n ≤ x ∧ x ≤ n) ∧ (-n ≤ y ∧ y ≤ n) := by
  simp [box]

/-- `P` lies well inside the box. -/
def Inside (P : Finset (ℤ × ℤ)) (n : ℤ) : Prop :=
  ∀ x y, (x, y) ∈ P → (-n + 5 ≤ x ∧ x ≤ n - 5) ∧ (-n + 5 ≤ y ∧ y ≤ n - 5)

theorem exists_inside (P : Finset (ℤ × ℤ)) : ∃ n : ℤ, 5 ≤ n ∧ Inside P n := by
  refine ⟨5 + ∑ c ∈ P, (|c.1| + |c.2|), ?_, ?_⟩
  · have : 0 ≤ ∑ c ∈ P, (|c.1| + |c.2|) := sum_nonneg fun c _ => by positivity
    omega
  · intro x y h
    have h1 := single_le_sum (f := fun c : ℤ × ℤ => |c.1| + |c.2|) (fun c _ => by positivity) h
    simp only at h1
    have h2 := abs_nonneg x
    have h3 := abs_nonneg y
    have h4 := abs_le.1 (show |x| ≤ ∑ c ∈ P, (|c.1| + |c.2|) by omega)
    have h5 := abs_le.1 (show |y| ≤ ∑ c ∈ P, (|c.1| + |c.2|) by omega)
    omega

theorem card_le_cells {P : Finset (ℤ × ℤ)} (hP : AdmissibleHoleFree P) :
    P.card + (blk P).card ≤ (hor P).card + (ver P).card + 1 := by
  obtain ⟨n, -, hn⟩ := exists_inside P
  have hedge : ∀ x y, (x, y) ∈ hor P → Joined (hor' P) (ver P) (x, y) (x + 1, y) := by
    intro x y h
    have hy := (hn _ _ (mem_hor.1 h).1).2
    have := joined_descend (X := P) (A := hor' P) (x := x) (y₀ := -n) (fun _ _ h => h)
      (fun h => absurd (hn _ _ (mem_hor.1 h).1).2.1 (by omega)) (y + n).toNat
    rw [Int.toNat_of_nonneg (by omega), show -n + (y + n) = y by ring] at this
    exact this h
  obtain ⟨r, hr⟩ := hP.nonempty
  have hstep : ∀ c d : ℤ × ℤ, c ∈ P → d ∈ P → d ∈ nbrs c → Joined (hor' P) (ver P) c d := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hc hd hcd
    simp only [nbrs, mem_insert, mem_singleton, Prod.mk.injEq] at hcd
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hedge _ _ (mem_hor.2 ⟨hc, hd⟩)
    · have := hedge (x - 1) y' (mem_hor.2 ⟨hd, by simpa using hc⟩)
      rw [sub_add_cancel] at this
      exact this.symm
    · exact joined_up (mem_ver.2 ⟨hc, hd⟩)
    · have : Joined (hor' P) (ver P) (x', y - 1) (x', y - 1 + 1) :=
        joined_up (mem_ver.2 ⟨hd, by simpa using hc⟩)
      rw [sub_add_cancel] at this
      exact this.symm
  have hall : ∀ c ∈ P, Joined (hor' P) (ver P) r c := by
    intro c hc
    obtain ⟨w⟩ := hP.1.preconnected ⟨r, hr⟩ ⟨c, hc⟩
    have : ∀ (a b : (P : Set (ℤ × ℤ))) (_ : (cellGraph.induce (P : Set (ℤ × ℤ))).Walk a b),
        Joined (hor' P) (ver P) a b := by
      intro a b w
      induction w with
      | nil => exact Relation.ReflTransGen.refl
      | @cons u v _ h _ ih =>
        exact (hstep u v u.2 v.2 ((cellGraph_adj _ _).1 h)).trans ih
    exact this _ _ w
  have h1 := card_le_of_joined (X := P) (A := hor' P) (B := ver P)
    (fun c hc => mem_hor.1 (mem_filter.1 hc).1) (fun c hc => mem_ver.1 hc) hr hall
  have h2 := card_hor'_add P
  omega

/-- The coordinate moved into the range of the box. -/
def clampZ (n x : ℤ) : ℤ := max (-n) (min n x)

theorem clampZ_of_mem {n x : ℤ} (h : -n ≤ x ∧ x ≤ n) : clampZ n x = x := by
  unfold clampZ; omega

theorem clampZ_mem {n : ℤ} (hn : 0 ≤ n) (x : ℤ) : -n ≤ clampZ n x ∧ clampZ n x ≤ n := by
  unfold clampZ; omega

theorem clampZ_of_not {n : ℤ} (hn : 0 ≤ n) {x : ℤ} (h : ¬(-n ≤ x ∧ x ≤ n)) :
    clampZ n x = -n ∨ clampZ n x = n := by
  unfold clampZ; omega

theorem clampZ_add_one {n : ℤ} (hn : 0 ≤ n) (x : ℤ) :
    clampZ n (x + 1) = clampZ n x ∨ clampZ n (x + 1) = clampZ n x + 1 := by
  unfold clampZ; omega

/-- Paths in the complement of `P` are projected to the box. -/
theorem joined_rest {P : Finset (ℤ × ℤ)} (hP : AdmissibleHoleFree P) {n : ℤ} (hn : 0 ≤ n)
    {C A : Finset (ℤ × ℤ)}
    (hmem : ∀ x y, (x, y) ∈ C ↔ ((-n ≤ x ∧ x ≤ n) ∧ (-n ≤ y ∧ y ≤ n)) ∧ (x, y) ∉ P)
    (hrim : ∀ x y, (-n ≤ x ∧ x ≤ n) → (-n ≤ y ∧ y ≤ n) → (x < -n + 5 ∨ n - 5 < x ∨ y < -n + 5 ∨
      n - 5 < y) → (x, y) ∈ C)
    (hedge : ∀ x y, (x, y) ∈ hor C → Joined A (ver C) (x, y) (x + 1, y)) :
    ∀ c ∈ C, Joined A (ver C) (-n, -n) c := by
  let cl : ℤ × ℤ → ℤ × ℤ := fun c => (clampZ n c.1, clampZ n c.2)
  have hcl : ∀ x y, (x, y) ∉ P → (clampZ n x, clampZ n y) ∈ C := by
    intro x y hc
    by_cases h1 : -n ≤ x ∧ x ≤ n
    · by_cases h2 : -n ≤ y ∧ y ≤ n
      · rw [clampZ_of_mem h1, clampZ_of_mem h2]
        exact (hmem _ _).2 ⟨⟨h1, h2⟩, hc⟩
      · have := clampZ_of_not hn h2
        exact hrim _ _ (clampZ_mem hn _) (clampZ_mem hn _) (by omega)
    · have := clampZ_of_not hn h1
      exact hrim _ _ (clampZ_mem hn _) (clampZ_mem hn _) (by omega)
  have hH : ∀ x y, (x, y) ∉ P → (x + 1, y) ∉ P →
      Joined A (ver C) (cl (x, y)) (cl (x + 1, y)) := by
    intro x y h1 h2
    have h1 := hcl _ _ h1
    have h2 := hcl _ _ h2
    simp only [cl]
    rcases clampZ_add_one hn x with h | h <;> rw [h] at h2 ⊢
    exact hedge _ _ (mem_hor.2 ⟨h1, h2⟩)
  have hV : ∀ x y, (x, y) ∉ P → (x, y + 1) ∉ P →
      Joined A (ver C) (cl (x, y)) (cl (x, y + 1)) := by
    intro x y h1 h2
    have h1 := hcl _ _ h1
    have h2 := hcl _ _ h2
    simp only [cl]
    rcases clampZ_add_one hn y with h | h <;> rw [h] at h2 ⊢
    exact joined_up (mem_ver.2 ⟨h1, h2⟩)
  have hstep : ∀ c d : ℤ × ℤ, c ∉ P → d ∉ P → d ∈ nbrs c → Joined A (ver C) (cl c) (cl d) := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hc hd hcd
    simp only [nbrs, mem_insert, mem_singleton, Prod.mk.injEq] at hcd
    rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hH _ _ hc hd
    · have := hH (x - 1) y' hd (by simpa using hc)
      rw [sub_add_cancel] at this
      exact this.symm
    · exact hV _ _ hc hd
    · have := hV x' (y - 1) hd (by simpa using hc)
      rw [sub_add_cancel] at this
      exact this.symm
  have hr : (-n, -n) ∈ C := hrim _ _ (by omega) (by omega) (by omega)
  rintro ⟨x, y⟩ hc
  have hc' := (hmem _ _).1 hc
  have hr' := (hmem _ _).1 hr
  obtain ⟨w⟩ := hP.2.preconnected ⟨(-n, -n), hr'.2⟩ ⟨(x, y), hc'.2⟩
  have : ∀ (a b : ((P : Set (ℤ × ℤ))ᶜ : Set (ℤ × ℤ)))
      (_ : (cellGraph.induce ((P : Set (ℤ × ℤ))ᶜ)).Walk a b),
      Joined A (ver C) (cl a) (cl b) := by
    intro a b w
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | @cons u v _ h _ ih =>
      exact (hstep u v u.2 v.2 ((cellGraph_adj _ _).1 h)).trans ih
  have h1 := this _ _ w
  have e1 : cl (-n, -n) = (-n, -n) := by simp only [cl]; rw [clampZ_of_mem hr'.1.1]
  have e2 : cl (x, y) = (x, y) := by simp only [cl]; rw [clampZ_of_mem hc'.1.1, clampZ_of_mem hc'.1.2]
  rw [e1, e2] at h1
  exact h1

theorem card_le_rest {P : Finset (ℤ × ℤ)} (hP : AdmissibleHoleFree P) {n : ℤ} (hn5 : 5 ≤ n)
    (hn : Inside P n) :
    (box n \ P).card + (blk (box n \ P)).card + 1 ≤
      (hor (box n \ P)).card + (ver (box n \ P)).card + 1 := by
  set C := box n \ P with hC
  have hmem : ∀ x y, (x, y) ∈ C ↔ ((-n ≤ x ∧ x ≤ n) ∧ (-n ≤ y ∧ y ≤ n)) ∧ (x, y) ∉ P := by
    intro x y; rw [hC, mem_sdiff, mem_box]
  have hrim : ∀ x y, (-n ≤ x ∧ x ≤ n) → (-n ≤ y ∧ y ≤ n) → (x < -n + 5 ∨ n - 5 < x ∨ y < -n + 5 ∨
      n - 5 < y) → (x, y) ∈ C := by
    intro x y h1 h2 h3
    refine (hmem _ _).2 ⟨⟨h1, h2⟩, fun h => ?_⟩
    have := hn _ _ h
    omega
  obtain ⟨⟨x₀, ya⟩, ha⟩ := hP.nonempty
  have hx₀ := (hn _ _ ha).1
  -- the highest cell of `P` in the two columns `x₀`, `x₀ + 1`
  obtain ⟨⟨xm, ym⟩, hm, hmax⟩ := (P.filter fun c => c.1 = x₀ ∨ c.1 = x₀ + 1).exists_max_image
    Prod.snd ⟨_, mem_filter.2 ⟨ha, Or.inl rfl⟩⟩
  rw [mem_filter] at hm
  simp only at hm hmax
  have hym := (hn _ _ hm.1).2
  set A := (hor' C).erase (x₀, -n) with hA
  have hbot : ∀ x, -n ≤ x → x < n → (x, -n) ∈ hor' C := by
    intro x h1 h2
    refine mem_hor'.2 ⟨mem_hor.2 ⟨hrim _ _ (by omega) (by omega) (by omega),
      hrim _ _ (by omega) (by omega) (by omega)⟩, fun h => ?_⟩
    have := ((hmem _ _).1 (mem_blk.1 h).1).1
    omega
  have hcol : ∀ x y, x ≠ x₀ → (x, y) ∈ hor C → Joined A (ver C) (x, y) (x + 1, y) := by
    intro x y hx h
    have hy := ((hmem _ _).1 (mem_hor.1 h).1).1
    have hy' := ((hmem _ _).1 (mem_hor.1 h).2).1
    have := joined_descend (X := C) (A := A) (x := x) (y₀ := -n)
      (fun y _ h => mem_erase.2 ⟨fun e => hx (congrArg Prod.fst e), h⟩)
      (fun _ => joined_right (mem_erase.2 ⟨fun e => hx (congrArg Prod.fst e),
        hbot x (by omega) (by omega)⟩)) (y + n).toNat
    rw [Int.toNat_of_nonneg (by omega), show -n + (y + n) = y by ring] at this
    exact this h
  have hhigh : ∀ y, ym ≤ y → (x₀, y) ∈ hor C → Joined A (ver C) (x₀, y) (x₀ + 1, y) := by
    intro y hy h
    have := joined_descend (X := C) (A := A) (x := x₀) (y₀ := ym)
      (fun y hy h => mem_erase.2 ⟨fun e => by have := congrArg Prod.snd e; simp only at this; omega, h⟩)
      (fun h => by
        have h' := mem_hor.1 h
        rcases hm.2 with rfl | rfl
        · exact absurd hm.1 ((hmem _ _).1 h'.1).2
        · exact absurd hm.1 ((hmem _ _).1 h'.2).2) (y - ym).toNat
    rw [Int.toNat_of_nonneg (by omega), show ym + (y - ym) = y by ring] at this
    exact this h
  -- the way round the box replaces the deleted bottom edge
  have hring : Joined A (ver C) (x₀, -n) (x₀ + 1, -n) := by
    have r1 : Joined A (ver C) (-n, -n) (x₀, -n) := joined_row (by omega) fun x h1 h2 =>
      joined_right (mem_erase.2 ⟨fun e => by have := congrArg Prod.fst e; simp only at this; omega,
        hbot x h1 (by omega)⟩)
    have r2 : Joined A (ver C) (-n, -n) (-n, n) := joined_col (by omega) fun y h1 h2 =>
      mem_ver.2 ⟨hrim _ _ (by omega) (by omega) (by omega), hrim _ _ (by omega) (by omega) (by omega)⟩
    have r3 : Joined A (ver C) (-n, n) (n, n) := joined_row (by omega) fun x h1 h2 => by
      have hh : (x, n) ∈ hor C := mem_hor.2 ⟨hrim _ _ (by omega) (by omega) (by omega),
        hrim _ _ (by omega) (by omega) (by omega)⟩
      by_cases hx : x = x₀
      · subst hx; exact hhigh n (by omega) hh
      · exact hcol x n hx hh
    have r4 : Joined A (ver C) (n, -n) (n, n) := joined_col (by omega) fun y h1 h2 =>
      mem_ver.2 ⟨hrim _ _ (by omega) (by omega) (by omega), hrim _ _ (by omega) (by omega) (by omega)⟩
    have r5 : Joined A (ver C) (x₀ + 1, -n) (n, -n) := joined_row (by omega) fun x h1 h2 =>
      joined_right (mem_erase.2 ⟨fun e => by have := congrArg Prod.fst e; simp only at this; omega,
        hbot x (by omega) (by omega)⟩)
    exact (((r1.symm.trans r2).trans r3).trans r4.symm).trans r5.symm
  have hedge : ∀ x y, (x, y) ∈ hor C → Joined A (ver C) (x, y) (x + 1, y) := by
    intro x y h
    by_cases hx : x = x₀
    · subst hx
      have hy := ((hmem _ _).1 (mem_hor.1 h).1).1
      have := joined_descend (X := C) (A := A) (x := x) (y₀ := -n)
        (fun y hy h => mem_erase.2
          ⟨fun e => by have := congrArg Prod.snd e; simp only at this; omega, h⟩)
        (fun _ => hring) (y + n).toNat
      rw [Int.toNat_of_nonneg (by omega), show -n + (y + n) = y by ring] at this
      exact this h
    · exact hcol x y hx h
  have hr : (-n, -n) ∈ C := hrim _ _ (by omega) (by omega) (by omega)
  have hall := joined_rest hP (by omega : 0 ≤ n) hmem hrim hedge
  have h1 := card_le_of_joined (X := C) (A := A) (B := ver C)
    (fun c hc => mem_hor.1 (mem_filter.1 (mem_of_mem_erase hc)).1) (fun c hc => mem_ver.1 hc) hr hall
  have h2 := card_hor'_add C
  have h3 := card_erase_of_mem (hbot x₀ (by omega) (by omega))
  have h4 : 0 < (hor' C).card := card_pos.2 ⟨_, hbot x₀ (by omega) (by omega)⟩
  rw [← hA] at h3
  omega

end Charge

end SquareRootLimitPolyominoSitePerimeter
