/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.MakeGroup

/-!
# Choosing the extreme contacts

Use two short exceptional intervals around the infimum and
supremum, each of radius three times the minimum span. For upper
ends avoid the two intervals already used for lower ends. This
makes the abscissas of the two pairs of stems distinct.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num
variable {a k n p : ℕ} {Q : Packing a k} {γ : ℝ → ℝ × ℝ}

noncomputable section

abbrev Label (p : ℕ) := Fin p × Bool

/-- Abscissas of contacts of a given orientation in an open window. -/
def positions (Q : Packing a k) (γ : ℝ → ℝ × ℝ) (j : Fin p) (o : Bool) : Set ℝ :=
  {z | ∃ t, Contact Q γ j o t ∧ (γ t).1 = z}

/-- A point away from the two exceptional intervals for a set. -/
def away (r : ℝ) (S : Set ℝ) (z : ℝ) := 3*r < |z-sInf S| ∧ 3*r < |z-sSup S|

namespace WindowData
variable (W : WindowData Q γ n p)

/-- Eligible positions after exclusions for the other orientation. -/
def pool (_W : WindowData Q γ n p) (j : Label p) : Set ℝ :=
  {z ∈ positions Q γ j.1 j.2 | j.2 = true → away (margin n p) (positions Q γ j.1 false) z}

/-- Labels with enough span to justify a boundary change. -/
def live (j : Label p) := W.usable j.1 ∧ (W.pool j).Nonempty ∧
  3*margin n p ≤ sSup (W.pool j) - sInf (W.pool j)

/-- One representative pair in the window. -/
structure Selected (j : Label p) (G : PortGroup Q γ (1/n) (allowance n p) (pitch p)) : Prop where
  dir : G.o = j.2
  top : G.B = roof γ n j.1 j.2
  left : G.s ∈ window j.1
  right : G.t ∈ window j.1
  first : (γ G.s).1 ∈ W.pool j
  last : (γ G.t).1 ∈ W.pool j
  lo : (γ G.s).1 < sInf (W.pool j) + margin n p
  hi : sSup (W.pool j) - margin n p < (γ G.t).1

theorem bounded (j : Label p) : BddBelow (W.pool j) ∧ BddAbove (W.pool j) := by
  let y := (γ (start j.1)).1
  have h (z) (hz : z ∈ W.pool j) : |z-y| ≤ duration p := by
    obtain ⟨u,hu,rfl⟩ := hz.1
    exact (W.from_start hu.1).1
  exact ⟨⟨y-duration p,fun z hz => by linarith [(abs_le.mp (h z hz)).1]⟩,
    ⟨y+duration p,fun z hz => by linarith [(abs_le.mp (h z hz)).2]⟩⟩

theorem select (j : Label p) (hj : W.live j) :
    ∃ G, W.Selected j G := by
  have hpos := W.sc.mpos
  obtain ⟨l,hl,h1⟩ := exists_lt_of_csInf_lt hj.2.1
    (lt_add_of_pos_right (sInf (W.pool j)) hpos)
  obtain ⟨r,hr,h2⟩ := exists_lt_of_lt_csSup hj.2.1
    (sub_lt_self (sSup (W.pool j)) hpos)
  obtain ⟨s,hs,rfl⟩ := hl.1
  obtain ⟨t,ht,rfl⟩ := hr.1
  obtain ⟨G,gs,gt,go,gb⟩ := W.makeGroup hj.1 hs ht (by linarith [hj.2.2])
  exact ⟨G,go,gb,gs.symm ▸ hs.1,gt.symm ▸ ht.1,by rwa [gs],by rwa [gt],by rwa [gs],by rwa [gt]⟩

theorem live_of_away {j : Label p} (hu : W.usable j.1) {z : ℝ} (hz : z ∈ W.pool j)
    (he : away (margin n p) (W.pool j) z) : W.live j := by
  have hb := csInf_le (W.bounded j).1 hz
  have ha := le_csSup (W.bounded j).2 hz
  have h1 := he.1
  rw [abs_of_nonneg (sub_nonneg.mpr hb)] at h1
  exact ⟨hu,⟨z,hz⟩,by linarith⟩

variable {W} {G : PortGroup Q γ (1/n) (allowance n p) (pitch p)} {j : Label p}

theorem Selected.span (h : W.Selected j G) {z : ℝ} (hz : z ∈ W.pool j)
    (he : away (margin n p) (W.pool j) z) : z ∈ Ioo (γ G.s).1 (γ G.t).1 := by
  obtain ⟨h1,h2⟩ := he
  rw [abs_of_nonneg (sub_nonneg.mpr (csInf_le (W.bounded j).1 hz))] at h1
  rw [abs_of_nonpos (sub_nonpos.mpr (le_csSup (W.bounded j).2 hz))] at h2
  constructor <;> linarith [h.lo,h.hi,W.sc.mpos]

theorem Selected.close (h : W.Selected j G) {u : ℝ} (hu : u ∈ ({G.s,G.t} : Set ℝ)) :
    (γ u).1 ∈ W.pool j ∧ ¬ away (margin n p) (W.pool j) (γ u).1 := by
  simp only [mem_insert_iff,mem_singleton_iff] at hu
  rcases hu with rfl|rfl
  · exact ⟨h.first,fun he => (lt_irrefl _ (h.span h.first he).1)⟩
  exact ⟨h.last,fun he => (lt_irrefl _ (h.span h.last he).2)⟩

end WindowData
end
end SquareRootLimitPolyominoSitePerimeter.Regular
