/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.TraceGrid
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.LocallyFinite

/-!
# The triangles and edges as sets of points

Two edges meet only in common endpoints, a triangle of a set and a triangle outside it meet only on edges
between the set and its complement, and therefore the disk of a polygon that runs through all these edges
contains the triangles of the set.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Trace

open Set

/-- The position of a vertex. -/
noncomputable def pos : Vert → ℝ × ℝ
  | (i, j, false) => (i, j)
  | (i, j, true) => (i + 1 / 2, j + 1 / 2)

/-- The closed segment of an edge. -/
def seg (e : Edge) : Set (ℝ × ℝ) := segment ℝ (pos (src e)) (pos (tgt e))

/-- The segment in coordinates. -/
def OnSeg : Edge → ℝ × ℝ → Prop
  | (i, j, .h), x => x.2 = j ∧ i ≤ x.1 ∧ x.1 ≤ i + 1
  | (i, j, .v), x => x.1 = i ∧ j ≤ x.2 ∧ x.2 ≤ j + 1
  | (i, j, .sw), x => x.2 - j = x.1 - i ∧ i ≤ x.1 ∧ x.1 ≤ i + 1 / 2
  | (i, j, .se), x => x.2 - j = 1 - (x.1 - i) ∧ i + 1 / 2 ≤ x.1 ∧ x.1 ≤ i + 1
  | (i, j, .ne), x => x.2 - j = x.1 - i ∧ i + 1 / 2 ≤ x.1 ∧ x.1 ≤ i + 1
  | (i, j, .nw), x => x.2 - j = 1 - (x.1 - i) ∧ i ≤ x.1 ∧ x.1 ≤ i + 1 / 2

theorem mem_segment_of {a b x : ℝ × ℝ} (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hx : (1 - θ) * a.1 + θ * b.1 = x.1) (hy : (1 - θ) * a.2 + θ * b.2 = x.2) : x ∈ segment ℝ a b := by
  rw [segment_eq_image]
  exact ⟨θ, ⟨h0, h1⟩, Prod.ext hx hy⟩

theorem mem_seg (e : Edge) (x : ℝ × ℝ) : x ∈ seg e ↔ OnSeg e x := by
  obtain ⟨i, j, k⟩ := e
  constructor
  · intro h
    rw [seg, segment_eq_image] at h
    obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := h
    cases k <;>
      simp only [src, tgt, pos, OnSeg, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;>
      push_cast <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro h
    cases k <;> obtain ⟨h1, h2, h3⟩ := h
    · refine mem_segment_of (x.1 - i) ?_ ?_ ?_ ?_ <;> (try simp only [src, tgt, pos]) <;>
        push_cast <;> linarith
    · refine mem_segment_of (x.2 - j) ?_ ?_ ?_ ?_ <;> (try simp only [src, tgt, pos]) <;>
        push_cast <;> linarith
    · refine mem_segment_of (1 - 2 * (x.1 - i)) ?_ ?_ ?_ ?_ <;> (try simp only [src, tgt, pos]) <;>
        linarith
    · refine mem_segment_of (2 * (x.1 - i) - 1) ?_ ?_ ?_ ?_ <;> (try simp only [src, tgt, pos]) <;>
        push_cast <;> linarith
    · refine mem_segment_of (2 * (x.1 - i) - 1) ?_ ?_ ?_ ?_ <;> (try simp only [src, tgt, pos]) <;>
        push_cast <;> linarith
    · refine mem_segment_of (1 - 2 * (x.1 - i)) ?_ ?_ ?_ ?_ <;> (try simp only [src, tgt, pos]) <;>
        push_cast <;> linarith

/-- The open star of a vertex: the interior of the union of the triangles at it. -/
def Star : Vert → ℝ × ℝ → Prop
  | (i, j, false), x => (x.1 - i) + (x.2 - j) < 1 ∧ (x.1 - i) - (x.2 - j) < 1 ∧
      -(x.1 - i) + (x.2 - j) < 1 ∧ -(x.1 - i) - (x.2 - j) < 1
  | (i, j, true), x => i < x.1 ∧ x.1 < i + 1 ∧ j < x.2 ∧ x.2 < j + 1

theorem star_pos (v : Vert) : Star v (pos v) := by
  obtain ⟨i, j, b⟩ := v
  cases b <;> simp only [Star, pos] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- An edge meets the stars of its endpoints only. -/
theorem eq_of_star {e : Edge} {v : Vert} {x : ℝ × ℝ} (hx : OnSeg e x) (hv : Star v x) :
    v = src e ∨ v = tgt e := by
  obtain ⟨i, j, k⟩ := e
  obtain ⟨m, n, b⟩ := v
  have cast : ∀ a b c : ℤ, (a : ℝ) < b + c → a < b + c := fun a b c h => by exact_mod_cast h
  cases b <;> obtain ⟨s1, s2, s3, s4⟩ := hv
  · have hm : m = i ∨ m = i + 1 := by
      have h1 : m < i + 2 := cast _ _ _ (by
        cases k <;> obtain ⟨h1, h2, h3⟩ := hx <;> push_cast <;> linarith)
      have h2 : i < m + 1 := cast _ _ _ (by
        cases k <;> obtain ⟨h1, h2, h3⟩ := hx <;> push_cast <;> linarith)
      omega
    have hn : n = j ∨ n = j + 1 := by
      have h1 : n < j + 2 := cast _ _ _ (by
        cases k <;> obtain ⟨h1, h2, h3⟩ := hx <;> push_cast <;> linarith)
      have h2 : j < n + 1 := cast _ _ _ (by
        cases k <;> obtain ⟨h1, h2, h3⟩ := hx <;> push_cast <;> linarith)
      omega
    rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> cases k <;>
      simp only [src, tgt, true_or, or_true] <;> exfalso <;> obtain ⟨h1, h2, h3⟩ := hx <;>
      push_cast at * <;> linarith
  · have hm : m = i := by
      have h1 : m < i + 1 := cast _ _ _ (by
        cases k <;> obtain ⟨h1, h2, h3⟩ := hx <;> push_cast <;> linarith)
      have h2 : i < m + 1 := cast _ _ _ (by
        cases k <;> obtain ⟨h1, h2, h3⟩ := hx <;> push_cast <;> linarith)
      omega
    have hn : n = j := by
      have h1 : n < j + 1 := cast _ _ _ (by
        cases k <;> obtain ⟨h1, h2, h3⟩ := hx <;> push_cast <;> linarith)
      have h2 : j < n + 1 := cast _ _ _ (by
        cases k <;> obtain ⟨h1, h2, h3⟩ := hx <;> push_cast <;> linarith)
      omega
    subst hm hn
    cases k <;> simp only [src, tgt, true_or] <;> exfalso <;> obtain ⟨h1, h2, h3⟩ := hx <;> linarith

theorem pos_injective : Function.Injective pos := by
  rintro ⟨i, j, b⟩ ⟨m, n, b'⟩ h
  have h1 := star_pos (i, j, b)
  have h2 := star_pos (m, n, b')
  rw [← h] at h2
  have c1 : ∀ a b : ℤ, (a : ℝ) < b + 1 → a < b + 1 := fun a b h => by exact_mod_cast h
  cases b <;> cases b' <;> simp only [Star, pos] at h1 h2
  · have := c1 i m (by linarith)
    have := c1 m i (by linarith)
    have := c1 j n (by linarith)
    have := c1 n j (by linarith)
    simp only [Prod.mk.injEq, and_true]; omega
  · have h3 : (m : ℝ) < i := h2.1
    have h4 := c1 i m h2.2.1
    have h5 : m < i := by exact_mod_cast h3
    omega
  · have h' := congrArg Prod.fst h
    simp only [pos] at h'
    have h3 := c1 m i (by linarith)
    have h4 : (i : ℝ) < m := by linarith
    have h5 : i < m := by exact_mod_cast h4
    omega
  · have := c1 i m (by linarith)
    have := c1 m i (by linarith)
    have := c1 j n (by linarith)
    have := c1 n j (by linarith)
    simp only [Prod.mk.injEq, and_true]; omega

/-- A point of an edge is an endpoint or lies in both stars. -/
theorem endpoint_or_star {e : Edge} {x : ℝ × ℝ} (hx : OnSeg e x) :
    x = pos (src e) ∨ x = pos (tgt e) ∨ (Star (src e) x ∧ Star (tgt e) x) := by
  obtain ⟨i, j, k⟩ := e
  obtain ⟨a, b⟩ := x
  cases k <;> obtain ⟨h1, h2, h3⟩ := hx <;> simp only [src, tgt, pos, Star, Prod.mk.injEq] at * <;>
    push_cast <;> rcases h2.eq_or_lt with h2 | h2
  all_goals first
    | (left; constructor <;> linarith)
    | (right; left; constructor <;> linarith)
    | (rcases h3.eq_or_lt with h3 | h3
       all_goals first
        | (left; constructor <;> linarith)
        | (right; left; constructor <;> linarith)
        | (right; right; refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> linarith))

/-- Different edges meet only in common endpoints. -/
theorem inter_seg {e e' : Edge} (hne : e ≠ e') {x : ℝ × ℝ} (hx : x ∈ seg e) (hx' : x ∈ seg e') :
    ∃ v, x = pos v ∧ (v = src e ∨ v = tgt e) ∧ (v = src e' ∨ v = tgt e') := by
  rw [mem_seg] at hx hx'
  rcases endpoint_or_star hx with rfl | rfl | ⟨h1, h2⟩
  · exact ⟨_, rfl, Or.inl rfl, eq_of_star hx' (star_pos _)⟩
  · exact ⟨_, rfl, Or.inr rfl, eq_of_star hx' (star_pos _)⟩
  · exfalso
    apply hne
    apply ends_injective
    rw [ends, ends, Sym2.eq_iff]
    rcases eq_of_star hx' h1 with h3 | h3 <;> rcases eq_of_star hx' h2 with h4 | h4
    · exact absurd (h3.trans h4.symm) (src_ne_tgt e)
    · exact Or.inl ⟨h3, h4⟩
    · exact Or.inr ⟨h3, h4⟩
    · exact absurd (h3.trans h4.symm) (src_ne_tgt e)

/-- The closed triangle in coordinates. -/
def OnTri : Tri → ℝ × ℝ → Prop
  | (i, j, .S), x => j ≤ x.2 ∧ x.2 - j ≤ x.1 - i ∧ x.2 - j ≤ 1 - (x.1 - i)
  | (i, j, .E), x => x.1 ≤ i + 1 ∧ 1 - (x.1 - i) ≤ x.2 - j ∧ x.2 - j ≤ x.1 - i
  | (i, j, .N), x => x.2 ≤ j + 1 ∧ x.1 - i ≤ x.2 - j ∧ 1 - (x.1 - i) ≤ x.2 - j
  | (i, j, .W), x => i ≤ x.1 ∧ x.1 - i ≤ x.2 - j ∧ x.2 - j ≤ 1 - (x.1 - i)

/-- The closed unit square in coordinates. -/
def OnSq (i j : ℤ) (x : ℝ × ℝ) : Prop := (i ≤ x.1 ∧ x.1 ≤ i + 1) ∧ j ≤ x.2 ∧ x.2 ≤ j + 1

theorem OnTri.onSq {i j : ℤ} {s : Side} {x : ℝ × ℝ} (h : OnTri (i, j, s) x) : OnSq i j x := by
  cases s <;> obtain ⟨h1, h2, h3⟩ := h <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem OnSq.exists_onTri {i j : ℤ} {x : ℝ × ℝ} (h : OnSq i j x) : ∃ s, OnTri (i, j, s) x := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  rcases le_total (x.2 - j) (x.1 - i) with h5 | h5 <;>
    rcases le_total (x.2 - j) (1 - (x.1 - i)) with h6 | h6
  · exact ⟨.S, h3, h5, h6⟩
  · exact ⟨.E, h2, h6, h5⟩
  · exact ⟨.W, h1, h5, h6⟩
  · exact ⟨.N, h4, h5, h6⟩

theorem onSeg_of_onTri {e : Edge} {x : ℝ × ℝ} (h : OnTri (lft e) x) (h' : OnTri (rgt e) x) :
    OnSeg e x := by
  obtain ⟨i, j, k⟩ := e
  cases k <;> obtain ⟨h1, h2, h3⟩ := h <;> obtain ⟨h4, h5, h6⟩ := h' <;> push_cast at * <;>
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- If no edge at which the membership in `R` changes contains `x`, then all triangles at `x` agree. -/
theorem mem_iff_of_onTri {R : Set Tri} {x : ℝ × ℝ}
    (H : ∀ e, OnTri (lft e) x → OnTri (rgt e) x → (lft e ∈ R ↔ rgt e ∈ R)) {t u : Tri}
    (ht : OnTri t x) (hu : OnTri u x) : t ∈ R ↔ u ∈ R := by
  have same : ∀ i j s s', OnTri (i, j, s) x → OnTri (i, j, s') x →
      ((i, j, s) ∈ R ↔ (i, j, s') ∈ R) := by
    intro i j
    have hSE : OnTri (i, j, .S) x → OnTri (i, j, .E) x → ((i, j, .S) ∈ R ↔ (i, j, .E) ∈ R) :=
      H (i, j, .se)
    have hEN : OnTri (i, j, .E) x → OnTri (i, j, .N) x → ((i, j, .E) ∈ R ↔ (i, j, .N) ∈ R) :=
      H (i, j, .ne)
    have hNW : OnTri (i, j, .N) x → OnTri (i, j, .W) x → ((i, j, .N) ∈ R ↔ (i, j, .W) ∈ R) :=
      H (i, j, .nw)
    have hWS : OnTri (i, j, .W) x → OnTri (i, j, .S) x → ((i, j, .W) ∈ R ↔ (i, j, .S) ∈ R) :=
      H (i, j, .sw)
    have hSN : OnTri (i, j, .S) x → OnTri (i, j, .N) x → OnTri (i, j, .E) x := by
      rintro ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    have hEW : OnTri (i, j, .E) x → OnTri (i, j, .W) x → OnTri (i, j, .S) x := by
      rintro ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    intro s s' h h'
    cases s <;> cases s'
    · exact Iff.rfl
    · exact hSE h h'
    · exact (hSE h (hSN h h')).trans (hEN (hSN h h') h')
    · exact (hWS h' h).symm
    · exact (hSE h' h).symm
    · exact Iff.rfl
    · exact hEN h h'
    · exact (hSE (hEW h h') h).symm.trans (hWS h' (hEW h h')).symm
    · exact (hEN (hSN h' h) h).symm.trans (hSE h' (hSN h' h)).symm
    · exact (hEN h' h).symm
    · exact Iff.rfl
    · exact hNW h h'
    · exact hWS h h'
    · exact (hWS h (hEW h' h)).trans (hSE (hEW h' h) h')
    · exact (hNW h' h).symm
    · exact Iff.rfl
  have east : ∀ i j s s', OnTri (i, j, s) x → OnTri (i + 1, j, s') x →
      ((i, j, s) ∈ R ↔ (i + 1, j, s') ∈ R) := by
    intro i j s s' h h'
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h.onSq
    obtain ⟨⟨h5, h6⟩, h7, h8⟩ := h'.onSq
    push_cast at h5 h6
    have hE : OnTri (i, j, .E) x := by refine ⟨?_, ?_, ?_⟩ <;> linarith
    have hW : OnTri (i + 1, j, .W) x := by refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> linarith
    have := H (i + 1, j, .v)
    simp only [lft, rgt, add_sub_cancel_right] at this
    rw [same _ _ _ _ h hE, ← this hW hE, same _ _ _ _ hW h']
  have north : ∀ i j s s', OnTri (i, j, s) x → OnTri (i, j + 1, s') x →
      ((i, j, s) ∈ R ↔ (i, j + 1, s') ∈ R) := by
    intro i j s s' h h'
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h.onSq
    obtain ⟨⟨h5, h6⟩, h7, h8⟩ := h'.onSq
    push_cast at h7 h8
    have hN : OnTri (i, j, .N) x := by refine ⟨?_, ?_, ?_⟩ <;> linarith
    have hS : OnTri (i, j + 1, .S) x := by refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> linarith
    have := H (i, j + 1, .h)
    simp only [lft, rgt, add_sub_cancel_right] at this
    rw [same _ _ _ _ h hN, ← this hS hN, same _ _ _ _ hS h']
  have near : ∀ (a b : ℤ) (r : ℝ), a ≤ r → r ≤ a + 1 → b ≤ r → r ≤ b + 1 →
      a = b ∨ b = a + 1 ∨ a = b + 1 := by
    intro a b r h1 h2 h3 h4
    have h5 : (a : ℝ) ≤ b + 1 := by linarith
    have h6 : (b : ℝ) ≤ a + 1 := by linarith
    have h7 : a ≤ b + 1 := by exact_mod_cast h5
    have h8 : b ≤ a + 1 := by exact_mod_cast h6
    omega
  have row : ∀ i i' j s s', OnTri (i, j, s) x → OnTri (i', j, s') x →
      ((i, j, s) ∈ R ↔ (i', j, s') ∈ R) := by
    intro i i' j s s' h h'
    rcases near i i' x.1 h.onSq.1.1 h.onSq.1.2 h'.onSq.1.1 h'.onSq.1.2 with rfl | rfl | rfl
    · exact same _ _ _ _ h h'
    · exact east _ _ _ _ h h'
    · exact (east _ _ _ _ h' h).symm
  obtain ⟨i, j, s⟩ := t
  obtain ⟨i', j', s'⟩ := u
  obtain ⟨s₁, h₁⟩ := OnSq.exists_onTri (i := i') (j := j) ⟨hu.onSq.1, ht.onSq.2⟩
  rw [row _ _ _ _ _ ht h₁]
  rcases near j j' x.2 ht.onSq.2.1 ht.onSq.2.2 hu.onSq.2.1 hu.onSq.2.2 with rfl | rfl | rfl
  · exact same _ _ _ _ h₁ hu
  · exact north _ _ _ _ h₁ hu
  · exact (north _ _ _ _ hu h₁).symm

theorem isClosed_three {f g f' g' f'' g'' : ℝ × ℝ → ℝ} (h1 : Continuous f) (h2 : Continuous g)
    (h3 : Continuous f') (h4 : Continuous g') (h5 : Continuous f'') (h6 : Continuous g'') :
    IsClosed {x | f x ≤ g x ∧ f' x ≤ g' x ∧ f'' x ≤ g'' x} :=
  (isClosed_le h1 h2).inter ((isClosed_le h3 h4).inter (isClosed_le h5 h6))

theorem isClosed_onTri (t : Tri) : IsClosed {x | OnTri t x} := by
  obtain ⟨i, j, s⟩ := t
  cases s <;> refine isClosed_three ?_ ?_ ?_ ?_ ?_ ?_ <;> fun_prop

theorem locallyFinite_onTri : LocallyFinite fun t : Tri => {x | OnTri t x} := by
  intro x
  refine ⟨Ioo (x.1 - 1) (x.1 + 1) ×ˢ Ioo (x.2 - 1) (x.2 + 1),
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) (Ioo_mem_nhds (by linarith) (by linarith)),
    ?_⟩
  refine ((finite_Icc (⌊x.1⌋ - 2) (⌊x.1⌋ + 2)).prod
    ((finite_Icc (⌊x.2⌋ - 2) (⌊x.2⌋ + 2)).prod finite_univ)).subset ?_
  have key : ∀ (a : ℤ) (r y : ℝ), a ≤ y → y ≤ a + 1 → r - 1 < y → y < r + 1 →
      a ∈ Icc (⌊r⌋ - 2) (⌊r⌋ + 2) := by
    intro a r y h1 h2 h3 h4
    have h5 := Int.floor_le r
    have h6 := Int.lt_floor_add_one r
    have h7 : (a : ℝ) ≤ ⌊r⌋ + 2 := by linarith
    have h8 : (⌊r⌋ : ℝ) ≤ a + 2 := by linarith
    have h9 : a ≤ ⌊r⌋ + 2 := by exact_mod_cast h7
    have h10 : ⌊r⌋ ≤ a + 2 := by exact_mod_cast h8
    exact ⟨by omega, h9⟩
  rintro ⟨i, j, s⟩ ⟨y, hy, ⟨h1, h2⟩, h3, h4⟩
  obtain ⟨⟨h5, h6⟩, h7, h8⟩ := OnTri.onSq hy
  exact ⟨key i x.1 y.1 h5 h6 h1 h2, key j x.2 y.2 h7 h8 h3 h4, mem_univ _⟩

/-- The union of the closed triangles of a set. -/
def region (A : Set Tri) : Set (ℝ × ℝ) := ⋃ t : A, {x | OnTri t x}

theorem mem_region {A : Set Tri} {x : ℝ × ℝ} : x ∈ region A ↔ ∃ t ∈ A, OnTri t x := by
  simp only [region, mem_iUnion, mem_ofPred_eq, Subtype.exists, exists_prop]

theorem isClosed_region (A : Set Tri) : IsClosed (region A) :=
  (locallyFinite_onTri.comp_injective Subtype.val_injective).isClosed_iUnion fun t => isClosed_onTri t

theorem region_union_compl (A : Set Tri) (x : ℝ × ℝ) : x ∈ region A ∨ x ∈ region Aᶜ := by
  obtain ⟨s, hs⟩ := OnSq.exists_onTri (i := ⌊x.1⌋) (j := ⌊x.2⌋) (x := x)
    ⟨⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  by_cases h : (⌊x.1⌋, ⌊x.2⌋, s) ∈ A
  · exact Or.inl (mem_region.2 ⟨_, h, hs⟩)
  · exact Or.inr (mem_region.2 ⟨_, h, hs⟩)

theorem isBounded_region (R : Finset Tri) : Bornology.IsBounded (region (R : Set Tri)) := by
  rw [region, Bornology.isBounded_iUnion]
  rintro ⟨⟨i, j, s⟩, -⟩
  refine ((Metric.isBounded_Icc (i : ℝ) (i + 1)).prod (Metric.isBounded_Icc (j : ℝ) (j + 1))).subset ?_
  intro x hx
  exact OnTri.onSq hx

/-- The closed triangles of `R` lie in the disk of a polygon that runs through the edges between `R` and
its complement. -/
theorem region_subset_polygonDisk (R : Finset Tri) {n : ℕ} (K : Polygon (ℝ × ℝ) n)
    (hK : K.boundary ℝ = ⋃ e ∈ bdry R, seg e) : region (R : Set Tri) ⊆ polygonDisk K := by
  intro x hx
  by_cases hxB : x ∈ K.boundary ℝ
  · exact Or.inl hxB
  refine Or.inr ⟨hxB, (isBounded_region R).subset ?_⟩
  have hsep : ∀ y ∉ K.boundary ℝ, y ∈ region (R : Set Tri) → y ∉ region (R : Set Tri)ᶜ := by
    intro y hy h1 h2
    obtain ⟨t, ht, hty⟩ := mem_region.1 h1
    obtain ⟨u, hu, huy⟩ := mem_region.1 h2
    refine hu ((mem_iff_of_onTri (R := (R : Set Tri)) (fun e h h' => ?_) hty huy).1 ht)
    by_contra hcon
    apply hy
    rw [hK]
    refine mem_iUnion₂.2 ⟨e, (mem_bdry R e).2 ?_, (mem_seg e y).2 (onSeg_of_onTri h h')⟩
    simp only [Finset.mem_coe] at hcon
    tauto
  have hsub : connectedComponentIn (K.boundary ℝ)ᶜ x ⊆ (region (R : Set Tri)ᶜ)ᶜ := by
    refine IsPreconnected.subset_left_of_subset_union (v := (region (R : Set Tri))ᶜ)
      (isClosed_region _).isOpen_compl (isClosed_region _).isOpen_compl ?_ ?_ ?_
      isPreconnected_connectedComponentIn
    · rw [disjoint_left]
      intro y h1 h2
      exact (region_union_compl (R : Set Tri) y).elim h2 h1
    · intro y hy
      by_cases h : y ∈ region (R : Set Tri)
      · exact Or.inl (hsep y (connectedComponentIn_subset _ _ hy) h)
      · exact Or.inr h
    · exact ⟨x, mem_connectedComponentIn hxB, hsep x hxB hx⟩
  intro y hy
  exact (region_union_compl (R : Set Tri) y).resolve_right (hsub hy)

end Trace

end SquareRootLimitPolyominoSitePerimeter
