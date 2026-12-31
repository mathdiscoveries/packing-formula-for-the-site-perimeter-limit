/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ArcSeries

/-!
# Simultaneous replacements on disjoint original arcs

Each changed arc must have a trace by small vertical moves on its
original arc. Different changed arcs have disjoint traces. At any
intersection with an unchanged arc, clearance forces the old point
itself to be the intersection point. Thus the original cyclic
incidences suffice to certify simplicity.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Num Round Finset
variable {a m : ℕ} {K : Polygon (ℝ × ℝ) a} {d : ℝ}

/-- Allowed endpoint coincidences in a cyclic list indexed from 0 to m. -/
def AtJoint (P : ℕ → ℝ × ℝ) (m i j : ℕ) (p : ℝ × ℝ) : Prop :=
  (j = i+1 ∧ p = P j) ∨ (i = 0 ∧ j = m ∧ p = P 0)

theorem arc_cycle (v : ℕ → ℕ → ℝ × ℝ) (N : ℕ → ℕ) (P : ℕ → ℝ × ℝ)
    (hm : 0 < m) (hN : 3 ≤ ∑ i ∈ range (m+1), N i)
    (ha : ∀ i ≤ m, Arc (v i) (N i)) (he : P (m+1) = P 0)
    (h0 : ∀ i ≤ m, v i 0 = P i) (h1 : ∀ i ≤ m, v i (N i) = P (i+1))
    (hs : ∀ i j, i < j → j ≤ m → ∀ p, OnChain (v i) (N i) p → OnChain (v j) (N j) p →
      AtJoint P m i j p) :
    ∃ T : Polygon (ℝ × ℝ) (∑ i ∈ range (m+1), N i), IsSimplePolygon T ∧
      (∀ z, z ∈ T.boundary ℝ ↔ ∃ i ≤ m, OnChain (v i) (N i) z) ∧
      polygonLength T = ∑ i ∈ range (m+1), time (v i) (N i) ∧
      ∀ z, winding T z = ∑ i ∈ range (m+1), chainWind (v i) 0 (N i) z := by
  obtain ⟨g,hg,u,t,hc,ht,hw⟩ := arc_series v N P m hm
    (fun i hi => ha i hi.le) (fun i hi => h0 i hi.le) (fun i hi => h1 i hi.le)
    (fun i j hij hj p h₁ h₂ =>
      (hs i j hij hj.le p h₁ h₂).resolve_right (fun h => hj.ne h.2.1))
  let n := ∑ i ∈ range m, N i
  have hl : g n = v m 0 := t.trans (h0 m le_rfl).symm
  have hr : v m (N m) = g 0 := (h1 m le_rfl).trans (he.trans u.symm)
  rw [sum_range_succ] at hN ⊢
  have hcross : ∀ z, OnChain g n z → OnChain (v m) (N m) z → z = g 0 ∨ z = g n := by
    intro z hz h
    obtain ⟨i,hi,hi'⟩ := (hc z).mp hz
    rcases hs _ _ hi le_rfl z hi' h with h'|h'
    · exact Or.inr (h'.2.trans t.symm)
    exact Or.inl (h'.2.2.trans u.symm)
  refine ⟨_,splice_simple hg (ha m le_rfl) hN hl hr hcross,?_,?_,?_⟩
  · intro z
    rw [splice_boundary hl hr,hc]
    constructor
    · rintro (⟨i,hi,e⟩|e)
      · exact ⟨i,hi.le,e⟩
      exact ⟨m,le_rfl,e⟩
    rintro ⟨i,hi,e⟩
    rcases hi.eq_or_lt with rfl|hi
    · exact Or.inr e
    exact Or.inl ⟨i,hi,e⟩
  · rw [splice_length hl hr,ht,sum_range_succ]
  · intro z;rw [splice_wind hl hr,hw,sum_range_succ]

theorem Move.fixed {p z : ℝ × ℝ} (h : Move K d p z) (hz : z ∈ K.boundary ℝ) : z = p := by
  obtain ⟨_,he,hd,h⟩ := h
  rw [abs_le] at hd
  refine Prod.ext he.symm ?_
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · exact h.eq_or_lt.elim Eq.symm fun e => False.elim (h' _ e (by linarith) (by rwa [he]))
  exact h.eq_or_lt.elim id fun e => False.elim (h' _ (by linarith) e (by rwa [he]))

theorem simultaneous (v : ℕ → ℕ → ℝ × ℝ) (N : ℕ → ℕ) (P : ℕ → ℝ × ℝ)
    (old : ℕ → Set (ℝ × ℝ)) (changed : ℕ → Prop)
    (hm : 0 < m) (hN : 3 ≤ ∑ i ∈ range (m+1), N i)
    (ha : ∀ i ≤ m, Arc (v i) (N i)) (he : P (m+1) = P 0)
    (h0 : ∀ i ≤ m, v i 0 = P i) (h1 : ∀ i ≤ m, v i (N i) = P (i+1))
    (hb : ∀ i ≤ m, old i ⊆ K.boundary ℝ)
    (hs : ∀ i j, i < j → j ≤ m → ∀ p, p ∈ old i → p ∈ old j → AtJoint P m i j p)
    (hd : ∀ i j, i < j → j ≤ m → changed i → changed j → Disjoint (old i) (old j))
    (hf : ∀ i ≤ m, ¬changed i → ∀ z, OnChain (v i) (N i) z → z ∈ old i)
    (ht : ∀ i ≤ m, changed i → ∀ z, OnChain (v i) (N i) z → ∃ p ∈ old i, Move K d p z) :
    ∃ T : Polygon (ℝ × ℝ) (∑ i ∈ range (m+1), N i), IsSimplePolygon T ∧
      (∀ z, z ∈ T.boundary ℝ ↔ ∃ i ≤ m, OnChain (v i) (N i) z) ∧
      polygonLength T = ∑ i ∈ range (m+1), time (v i) (N i) ∧
      ∀ z, winding T z = ∑ i ∈ range (m+1), chainWind (v i) 0 (N i) z := by
  apply arc_cycle v N P hm hN ha he h0 h1
  intro i j hij hj z hz hz'
  have hi := hij.le.trans hj
  by_cases h : changed i
  · obtain ⟨p,hp,ep⟩ := ht i hi h z hz
    by_cases h' : changed j
    · obtain ⟨q,hq,eq⟩ := ht j hj h' z hz'
      exact False.elim (Set.disjoint_left.mp (hd i j hij hj h h') hp ((ep.unique eq).symm ▸ hq))
    have hq := hf j hj h' z hz'
    exact hs i j hij hj z ((ep.fixed (hb j hj hq)).symm ▸ hp) hq
  have hp := hf i hi h z hz
  by_cases h' : changed j
  · obtain ⟨q,hq,eq⟩ := ht j hj h' z hz'
    exact hs i j hij hj z hp ((eq.fixed (hb i hi hp)).symm ▸ hq)
  exact hs i j hij hj z hp (hf j hj h' z hz')

end SquareRootLimitPolyominoSitePerimeter.Regular
