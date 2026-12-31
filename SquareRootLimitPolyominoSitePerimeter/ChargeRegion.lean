/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ChargeTri

/-!
# The region of an admissible set

The cover of `P` is the union of the diamonds of radius two about its cells and of a triangle with base
of length four at every open end of a chain. In terms of unit triangles, a triangle lies in no diamond
when both ends of its base are zeros. The region is the complement of the unbounded component of the
complement of the cover; it is finite, connected and has connected complement, and all of its exposed
sides are exposed sides of the cover.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Charge

open Finset

variable (P : Finset (ℤ × ℤ))

/-- A link ends at the zero `(0, 0)`: behind it lie an opposite and another zero. -/
def Link (g : Frame) : Prop :=
  Zero P (g.pt 0 0) ∧ Zero P (g.pt 0 (-2)) ∧ g.pt 1 (-1) ∈ P ∧ g.pt (-1) (-1) ∈ P

/-- An open end: both cells ahead of the side neighbours are missing and both side neighbours are
elbows. -/
def Opn (g : Frame) : Prop :=
  Link P g ∧ g.pt 1 1 ∉ P ∧ g.pt (-1) 1 ∉ P ∧ g.pt 2 0 ∈ P ∧ g.pt (-2) 0 ∈ P

/-- The triangle lies in a diamond. -/
def Fil (g : Frame) : Prop := ¬(Zero P (g.pt 0 0) ∧ Zero P (g.pt 0 1))

variable {P}

/-- The eight unit triangles in one half of the triangle at an open end. -/
def ot (g : Frame) : List Frame :=
  [g, (g.mv 0 1).turn.flip, (g.mv 0 1).turn, g.mv 0 1, (g.mv 0 2).turn.flip, (g.mv 1 1).flip,
    g.mv 1 1, (g.mv 1 2).turn.flip]

/-- The triangle above the inner unit of the base at an open end. -/
def Frame.inn (g : Frame) : Frame := (g.mv 0 2).turn

/-- The triangle above the outer unit of the base at an open end. -/
def Frame.out (g : Frame) : Frame := (g.mv 1 2).turn

variable (P) in
/-- The cover. -/
def Cov (t : Tri) : Prop :=
  (∃ h, tri h = t ∧ Fil P h) ∨ ∃ g, Opn P g ∧ ∃ h ∈ ot g, tri h = t

theorem Opn.flip {g : Frame} (h : Opn P g) : Opn P g.flip := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simpa

theorem fil_other {h : Frame} : Fil P h.other ↔ Fil P h := by
  simp only [Fil, Frame.pt_other, sub_zero, sub_self]
  rw [and_comm]

theorem cov_of_fil {h : Frame} (hf : Fil P h) : Cov P (tri h) := Or.inl ⟨h, rfl, hf⟩

theorem cov_of_ot {g h : Frame} (hg : Opn P g) (hh : h ∈ ot g) : Cov P (tri h) :=
  Or.inr ⟨g, hg, h, hh, rfl⟩

theorem cov_cases {h : Frame} (hc : Cov P (tri h)) : Fil P h ∨ ∃ g, Opn P g ∧ ∃ k ∈ ot g, tri k = tri h := by
  rcases hc with ⟨k, e, hk⟩ | hc
  · left
    rcases eq_or_other_of_tri_eq e with rfl | rfl
    · exact hk
    · exact fil_other.1 hk
  · exact Or.inr hc

theorem zero_of_not_cov {h : Frame} (hc : ¬Cov P (tri h)) : Zero P (h.pt 0 0) ∧ Zero P (h.pt 0 1) := by
  by_contra hf
  exact hc (cov_of_fil hf)

theorem fil_of_contact {h : Frame} {b : ℤ} (hb : b = 0 ∨ b = 1) {c d : ℤ} (hc : h.pt c d ∈ P)
    (hd : (c = 1 ∧ d = b) ∨ (c = -1 ∧ d = b) ∨ (c = 0 ∧ d = b + 1) ∨ (c = 0 ∧ d = b - 1)) :
    Fil P h := by
  have h1 : ¬Zero P (h.pt 0 b) := by
    rw [zero_pt]
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hc]
  rintro ⟨h2, h3⟩
  rcases hb with rfl | rfl
  · exact h1 h2
  · exact h1 h3

/-- The neighbours of the triangles at an open end lie in the cover, except above the base. -/
theorem ot_nbr {g : Frame} (hg : Opn P g) {k : Frame} (hk : k ∈ ot g) {u : Tri}
    (hu : triGraph.Adj (tri k) u) :
    Cov P u ∨ u = tri g.inn ∧ k = g.inn.flip ∨ u = tri g.out ∧ k = g.out.flip := by
  have hg' := hg.flip
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := id hg
  have hot : ∀ {h k : Frame}, h ∈ ot g → k = h ∨ k = h.other → Cov P (tri k) := by
    rintro h k hh (rfl | rfl)
    · exact cov_of_ot hg hh
    · rw [tri_other]; exact cov_of_ot hg hh
  have hot' : ∀ {h k : Frame}, h ∈ ot g.flip → k = h ∨ k = h.other → Cov P (tri k) := by
    rintro h k hh (rfl | rfl)
    · exact cov_of_ot hg' hh
    · rw [tri_other]; exact cov_of_ot hg' hh
  simp only [ot, List.mem_cons, List.not_mem_nil, or_false] at hk
  have ho := adj_cases hu
  rcases hk with hk | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  on_goal 1 => replace hk := hk.symm; subst hk
  all_goals rcases ho with rfl | rfl | rfl
  · exact Or.inl (hot' (h := g.flip) (by simp [ot]) (.inl (by
      apply Frame.ext_pt <;> simp)))
  · exact Or.inl (cov_of_fil (fil_of_contact (b := 1) (c := -1) (d := 1) (by simp)
      (by simpa [Frame.pt_other] using h3) (by simp)))
  · exact Or.inl (hot (h := (g.mv 0 1).turn.flip) (by simp [ot]) (.inl (by
      apply Frame.ext_pt <;> simp [Frame.pt_other])))
  · exact Or.inl (hot (h := (g.mv 0 1).turn) (by simp [ot]) (.inl (by
      apply Frame.ext_pt <;> simp)))
  · exact Or.inl (hot (h := g) (by simp [ot]) (.inr (by
      apply Frame.ext_pt <;> simp [Frame.pt_other])))
  · exact Or.inl (cov_of_fil (fil_of_contact (b := 1) (c := -1) (d := 1) (by simp)
      (by simpa [Frame.pt_other] using h7) (by simp)))
  · exact Or.inl (hot (h := (g.mv 0 1).turn.flip) (by simp [ot]) (.inl (by
      apply Frame.ext_pt <;> simp)))
  · exact Or.inl (hot (h := g.mv 0 1) (by simp [ot]) (.inl (by
      apply Frame.ext_pt <;> simp)))
  · exact Or.inl (hot (h := (g.mv 1 1).flip) (by simp [ot]) (.inl (by
      apply Frame.ext_pt <;> simp [Frame.pt_other])))
  · exact Or.inl (hot' (h := g.flip.mv 0 1) (by simp [ot]) (.inl (by
      apply Frame.ext_pt <;> simp)))
  · exact Or.inl (hot (h := (g.mv 0 1).turn) (by simp [ot]) (.inl (by
      apply Frame.ext_pt <;> simp)))
  · exact Or.inl (hot (h := (g.mv 0 2).turn.flip) (by simp [ot]) (.inl (by
      apply Frame.ext_pt <;> simp [Frame.pt_other])))
  · exact Or.inr (Or.inl (by
      constructor
      · apply congrArg tri; apply Frame.ext_pt <;> simp [Frame.inn]
      · apply Frame.ext_pt <;> simp [Frame.inn]))
  · exact Or.inl (hot (h := g.mv 0 1) (by simp [ot]) (.inr (by
      apply Frame.ext_pt <;> simp [Frame.pt_other])))
  · exact Or.inl (hot (h := (g.mv 1 1).flip) (by simp [ot]) (.inr (by
      apply Frame.ext_pt <;> simp [Frame.pt_other])))
  · exact Or.inl (hot (h := g.mv 1 1) (by simp [ot]) (.inl (by
      apply Frame.ext_pt <;> simp)))
  · exact Or.inl (hot (h := (g.mv 0 1).turn) (by simp [ot]) (.inr (by
      apply Frame.ext_pt <;> simp [Frame.pt_other])))
  · exact Or.inl (hot (h := (g.mv 0 2).turn.flip) (by simp [ot]) (.inr (by
      apply Frame.ext_pt <;> simp [Frame.pt_other])))
  · exact Or.inl (hot (h := (g.mv 1 1).flip) (by simp [ot]) (.inl (by
      apply Frame.ext_pt <;> simp)))
  · exact Or.inl (cov_of_fil (fil_of_contact (b := 1) (c := -1) (d := 1) (by simp)
      (by simpa [Frame.pt_other] using h7) (by simp)))
  · exact Or.inl (hot (h := (g.mv 1 2).turn.flip) (by simp [ot]) (.inl (by
      apply Frame.ext_pt <;> simp [Frame.pt_other])))
  · exact Or.inr (Or.inr (by
      constructor
      · apply congrArg tri; apply Frame.ext_pt <;> simp [Frame.out]
      · apply Frame.ext_pt <;> simp [Frame.out]))
  · exact Or.inl (hot (h := g.mv 1 1) (by simp [ot]) (.inr (by
      apply Frame.ext_pt <;> simp [Frame.pt_other])))
  · exact Or.inl (cov_of_fil (fil_of_contact (b := 1) (c := 0) (d := 2) (by simp)
      (by simpa [Frame.pt_other] using h7) (by simp)))

end Charge

end SquareRootLimitPolyominoSitePerimeter
