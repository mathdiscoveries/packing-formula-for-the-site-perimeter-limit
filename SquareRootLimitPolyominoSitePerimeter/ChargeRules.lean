/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ChargeRegion
public import SquareRootLimitPolyominoSitePerimeter.ChargeOutline

/-!
# The charging rules

Each rule is a condition on a frame `g`, whose origin is a zero at which a chain arrives from `(0, -1)`
(for the exits: the opposite cell by which one leaves such a zero). It demands certain live frames or
straight vertices. The demanded frame determines `g`, so the condition is read here in the coordinates
of the demanded frame `h`; the `lit` lemmas list the occupied and empty cells it implies.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Charge

variable {P : Finset (ℤ × ℤ)} {R : Finset Tri} {δ : ℤ × ℤ → ℕ}

/-- An exposed half diagonal of the region at the zero `(0, 0)`. -/
def Exh (R : Finset Tri) (P : Finset (ℤ × ℤ)) (g : Frame) : Prop :=
  tri g ∉ R ∧ ¬Zero P (g.pt 1 0)

/-- An end with exactly one of the two diagonal cells ahead missing. -/
def Jag (P : Finset (ℤ × ℤ)) (g : Frame) : Prop :=
  Link P g ∧ g.pt 1 1 ∉ P ∧ g.pt (-1) 1 ∈ P

/-- An end with both diagonal cells missing and a single at `(1, 0)`, first case. -/
def SglA (P : Finset (ℤ × ℤ)) (g : Frame) : Prop :=
  Link P g ∧ g.pt 1 1 ∉ P ∧ g.pt (-1) 1 ∉ P ∧ g.pt 2 0 ∉ P ∧ g.pt 2 1 ∉ P

/-- An end with both diagonal cells missing and a single at `(1, 0)`, second case. -/
def SglB (P : Finset (ℤ × ℤ)) (g : Frame) : Prop :=
  Link P g ∧ g.pt 1 1 ∉ P ∧ g.pt (-1) 1 ∉ P ∧ g.pt 2 0 ∉ P ∧ g.pt 2 1 ∈ P

/-- An open end with an exposed unit in this half of its base. -/
def OpnL (R : Finset Tri) (P : Finset (ℤ × ℤ)) (g : Frame) : Prop :=
  Opn P g ∧ (tri g.inn ∉ R ∨ tri g.out ∉ R)

/-- `OpnL` with `(2, 1)` occupied. -/
def OpnA (R : Finset Tri) (P : Finset (ℤ × ℤ)) (g : Frame) : Prop := OpnL R P g ∧ g.pt 2 1 ∈ P

/-- `OpnL` with `(2, 1)` empty. -/
def OpnB (R : Finset Tri) (P : Finset (ℤ × ℤ)) (g : Frame) : Prop := OpnL R P g ∧ g.pt 2 1 ∉ P

/-- An open end with this half of its base exposed. -/
def OpnT (R : Finset Tri) (P : Finset (ℤ × ℤ)) (g : Frame) : Prop :=
  Opn P g ∧ tri g.inn ∉ R ∧ tri g.out ∉ R

/-- An exit through the opposite `(0, 0)` from the zero `(0, -1)`, going down in `δ`. -/
def Ext (P : Finset (ℤ × ℤ)) (δ : ℤ × ℤ → ℕ) (g : Frame) : Prop :=
  Zero P (g.pt 0 (-1)) ∧ g.pt 1 0 ∈ P ∧ g.pt (-1) 0 ∈ P ∧ g.pt 0 1 ∉ P ∧ ¬Zero P (g.pt 0 1) ∧
    δ (g.pt 0 1) < δ (g.pt 0 0)

/-- `Ext` with `(1, 1)` empty. -/
def ExtA (P : Finset (ℤ × ℤ)) (δ : ℤ × ℤ → ℕ) (g : Frame) : Prop := Ext P δ g ∧ g.pt 1 1 ∉ P

/-- `Ext` with `(1, 1)` occupied. -/
def ExtB (P : Finset (ℤ × ℤ)) (δ : ℤ × ℤ → ℕ) (g : Frame) : Prop := Ext P δ g ∧ g.pt 1 1 ∈ P

theorem zero_of_out (hR : ∀ t, Cov P t → t ∈ R) {g : Frame} (h : tri g ∉ R) :
    Zero P (g.pt 0 0) ∧ Zero P (g.pt 0 1) := zero_of_not_cov fun hc => h (hR _ hc)

theorem zero_of_inn (hR : ∀ t, Cov P t → t ∈ R) {g : Frame} (h : tri g.inn ∉ R) :
    Zero P (g.pt 0 2) ∧ Zero P (g.pt 1 2) := by
  simpa [Frame.inn] using zero_of_out hR h

theorem zero_of_top (hR : ∀ t, Cov P t → t ∈ R) {g : Frame} (h : tri g.out ∉ R) :
    Zero P (g.pt 1 2) ∧ Zero P (g.pt 2 2) := by
  simpa [Frame.out] using zero_of_out hR h

theorem Exh.unfoldR (hR : ∀ t, Cov P t → t ∈ R) {g : Frame} (h : Exh R P g) :
    Zero P (g.pt 0 0) ∧ Zero P (g.pt 0 1) ∧ ¬Zero P (g.pt 1 0) :=
  ⟨(zero_of_out hR h.1).1, (zero_of_out hR h.1).2, h.2⟩

theorem OpnL.unfoldR (hR : ∀ t, Cov P t → t ∈ R) {g : Frame} (h : OpnL R P g) :
    Opn P g ∧ Zero P (g.pt 1 2) ∧ (Zero P (g.pt 0 2) ∨ Zero P (g.pt 2 2)) := by
  rcases h.2 with h1 | h1
  · exact ⟨h.1, (zero_of_inn hR h1).2, Or.inl (zero_of_inn hR h1).1⟩
  · exact ⟨h.1, (zero_of_top hR h1).1, Or.inr (zero_of_top hR h1).2⟩

theorem OpnA.unfoldR (hR : ∀ t, Cov P t → t ∈ R) {g : Frame} (h : OpnA R P g) :
    (Opn P g ∧ Zero P (g.pt 1 2) ∧ (Zero P (g.pt 0 2) ∨ Zero P (g.pt 2 2))) ∧ g.pt 2 1 ∈ P :=
  ⟨h.1.unfoldR hR, h.2⟩

theorem OpnB.unfoldR (hR : ∀ t, Cov P t → t ∈ R) {g : Frame} (h : OpnB R P g) :
    (Opn P g ∧ Zero P (g.pt 1 2) ∧ (Zero P (g.pt 0 2) ∨ Zero P (g.pt 2 2))) ∧ g.pt 2 1 ∉ P :=
  ⟨h.1.unfoldR hR, h.2⟩

theorem OpnT.unfoldR (hR : ∀ t, Cov P t → t ∈ R) {g : Frame} (h : OpnT R P g) :
    Opn P g ∧ Zero P (g.pt 1 2) ∧ Zero P (g.pt 0 2) ∧ Zero P (g.pt 2 2) :=
  ⟨h.1, (zero_of_inn hR h.2.1).2, (zero_of_inn hR h.2.1).1, (zero_of_top hR h.2.2).2⟩

theorem litE (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (c : Exh R P (h.mv 0 1).turn.flip) :
    h.pt 0 1 ∉ P ∧ h.pt 0 0 ∉ P ∧ h.pt 0 2 ∉ P ∧ h.pt 1 1 ∉ P ∧ h.pt (-1) 1 ∉ P ∧ h.pt 1 0 ∉ P ∧
    h.pt 1 2 ∉ P ∧ h.pt 2 1 ∉ P ∧ (h.pt 0 (-1) ∈ P ∨ h.pt (-1) 0 ∈ P) := by
  have c := c.unfoldR hR
  simp only [zero_pt, Frame.pt_mv, Frame.pt_turn, Frame.pt_flip] at c
  norm_num at c ⊢
  grind

theorem litJ1z {h : Frame} (c : Jag P (h.mv 0 1).turn.flip) :
    h.pt 0 1 ∉ P ∧ h.pt 0 0 ∉ P ∧ h.pt 0 2 ∉ P ∧ h.pt 1 1 ∉ P ∧ h.pt (-1) 1 ∉ P ∧ h.pt (-2) 1 ∉ P ∧
    h.pt (-2) 0 ∉ P ∧ h.pt (-2) 2 ∉ P ∧ h.pt (-3) 1 ∉ P ∧ h.pt (-1) 0 ∈ P ∧ h.pt (-1) 2 ∈ P ∧
    h.pt 1 0 ∉ P ∧ h.pt 1 2 ∈ P := by
  simp only [Jag, Link, zero_pt, Frame.pt_mv, Frame.pt_turn, Frame.pt_flip] at c
  norm_num at c ⊢
  grind

theorem litJ1T {h : Frame} (c : Jag P (h.mv 0 1).rv) :
    h.pt 0 1 ∉ P ∧ h.pt 1 1 ∉ P ∧ h.pt (-1) 1 ∉ P ∧ h.pt 0 0 ∉ P ∧ h.pt 0 2 ∉ P ∧ h.pt 0 3 ∉ P ∧
    h.pt 1 3 ∉ P ∧ h.pt (-1) 3 ∉ P ∧ h.pt 0 4 ∉ P ∧ h.pt 1 2 ∈ P ∧ h.pt (-1) 2 ∈ P ∧ h.pt 1 0 ∉ P ∧
    h.pt (-1) 0 ∈ P := by
  simp only [Jag, Link, zero_pt, Frame.pt_mv, Frame.pt_rv] at c
  norm_num at c ⊢
  grind

theorem litS1 {h : Frame} (c : SglA P (h.mv 0 (-1)).turn) :
    h.pt 0 (-1) ∉ P ∧ h.pt 0 0 ∉ P ∧ h.pt 0 (-2) ∉ P ∧ h.pt 1 (-1) ∉ P ∧ h.pt (-1) (-1) ∉ P ∧
    h.pt (-2) (-1) ∉ P ∧ h.pt (-2) 0 ∉ P ∧ h.pt (-2) (-2) ∉ P ∧ h.pt (-3) (-1) ∉ P ∧
    h.pt (-1) 0 ∈ P ∧ h.pt (-1) (-2) ∈ P ∧ h.pt 1 0 ∉ P ∧ h.pt 1 (-2) ∉ P ∧ h.pt 0 1 ∉ P ∧
    h.pt 1 1 ∉ P := by
  simp only [SglA, Link, zero_pt, Frame.pt_mv, Frame.pt_turn] at c
  norm_num at c ⊢
  grind

theorem litS2a {h : Frame} (c : SglB P (h.mv 1 0).flip) :
    h.pt 1 0 ∉ P ∧ h.pt 0 0 ∉ P ∧ h.pt 2 0 ∉ P ∧ h.pt 1 1 ∉ P ∧ h.pt 1 (-1) ∉ P ∧ h.pt 1 (-2) ∉ P ∧
    h.pt 0 (-2) ∉ P ∧ h.pt 2 (-2) ∉ P ∧ h.pt 1 (-3) ∉ P ∧ h.pt 0 (-1) ∈ P ∧ h.pt 2 (-1) ∈ P ∧
    h.pt 0 1 ∉ P ∧ h.pt 2 1 ∉ P ∧ h.pt (-1) 0 ∉ P ∧ h.pt (-1) 1 ∈ P := by
  simp only [SglB, Link, zero_pt, Frame.pt_mv, Frame.pt_flip] at c
  norm_num at c ⊢
  grind

theorem litS2b {h : Frame} (c : SglB P (h.mv (-1) 0)) :
    h.pt (-1) 0 ∉ P ∧ h.pt 0 0 ∉ P ∧ h.pt (-2) 0 ∉ P ∧ h.pt (-1) 1 ∉ P ∧ h.pt (-1) (-1) ∉ P ∧
    h.pt (-1) (-2) ∉ P ∧ h.pt 0 (-2) ∉ P ∧ h.pt (-2) (-2) ∉ P ∧ h.pt (-1) (-3) ∉ P ∧
    h.pt 0 (-1) ∈ P ∧ h.pt (-2) (-1) ∈ P ∧ h.pt 0 1 ∉ P ∧ h.pt (-2) 1 ∉ P ∧ h.pt 1 0 ∉ P ∧
    h.pt 1 1 ∈ P := by
  simp only [SglB, Link, zero_pt, Frame.pt_mv] at c
  norm_num at c ⊢
  grind

theorem litO1 {h : Frame} (c : Opn P (h.mv 0 1).turn.flip) :
    h.pt 0 1 ∉ P ∧ h.pt 0 0 ∉ P ∧ h.pt 0 2 ∉ P ∧ h.pt 1 1 ∉ P ∧ h.pt (-1) 1 ∉ P ∧ h.pt (-2) 1 ∉ P ∧
    h.pt (-2) 0 ∉ P ∧ h.pt (-2) 2 ∉ P ∧ h.pt (-3) 1 ∉ P ∧ h.pt (-1) 0 ∈ P ∧ h.pt (-1) 2 ∈ P ∧
    h.pt 1 0 ∉ P ∧ h.pt 1 2 ∉ P ∧ h.pt 0 (-1) ∈ P ∧ h.pt 0 3 ∈ P := by
  simp only [Opn, Link, zero_pt, Frame.pt_mv, Frame.pt_turn, Frame.pt_flip] at c
  norm_num at c ⊢
  grind

theorem litO2 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (c : OpnL R P (h.mv 1 0).flip) :
    h.pt 1 0 ∉ P ∧ h.pt 0 0 ∉ P ∧ h.pt 2 0 ∉ P ∧ h.pt 1 1 ∉ P ∧ h.pt 1 (-1) ∉ P ∧ h.pt 1 (-2) ∉ P ∧
    h.pt 0 (-2) ∉ P ∧ h.pt 2 (-2) ∉ P ∧ h.pt 1 (-3) ∉ P ∧ h.pt 0 (-1) ∈ P ∧ h.pt 2 (-1) ∈ P ∧
    h.pt 0 1 ∉ P ∧ h.pt 2 1 ∉ P ∧ h.pt (-1) 0 ∈ P ∧ h.pt 3 0 ∈ P ∧ h.pt 0 2 ∉ P ∧ h.pt (-1) 2 ∉ P ∧
    h.pt 1 2 ∉ P ∧ h.pt 0 3 ∉ P ∧
    ((h.pt 1 2 ∉ P ∧ h.pt 2 2 ∉ P ∧ h.pt 1 3 ∉ P) ∨ (h.pt (-1) 2 ∉ P ∧ h.pt (-2) 2 ∉ P ∧ h.pt (-1) 3 ∉ P ∧ h.pt (-1) 1 ∉ P)) := by
  have c := c.unfoldR hR
  simp only [Opn, Link, zero_pt, Frame.pt_mv, Frame.pt_flip] at c
  norm_num at c ⊢
  grind

theorem litO3K (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (c : OpnA R P (h.mv 1 1).turn.rv.flip) :
    h.pt 1 1 ∉ P ∧ h.pt 1 0 ∉ P ∧ h.pt 1 2 ∉ P ∧ h.pt 0 1 ∉ P ∧ h.pt 2 1 ∉ P ∧ h.pt 3 1 ∉ P ∧
    h.pt 3 0 ∉ P ∧ h.pt 3 2 ∉ P ∧ h.pt 4 1 ∉ P ∧ h.pt 2 0 ∈ P ∧ h.pt 2 2 ∈ P ∧ h.pt 0 0 ∉ P ∧
    h.pt 0 2 ∉ P ∧ h.pt 1 (-1) ∈ P ∧ h.pt 1 3 ∈ P ∧ h.pt (-1) 0 ∉ P ∧ h.pt (-1) (-1) ∉ P ∧
    h.pt (-1) 1 ∉ P ∧ h.pt (-2) 0 ∉ P ∧
    ((h.pt (-1) 1 ∉ P ∧ h.pt (-1) 2 ∉ P ∧ h.pt (-2) 1 ∉ P) ∨ (h.pt (-1) (-1) ∉ P ∧ h.pt (-1) (-2) ∉ P ∧ h.pt (-2) (-1) ∉ P ∧ h.pt 0 (-1) ∉ P)) ∧
    h.pt 0 (-1) ∈ P := by
  have c := c.unfoldR hR
  simp only [Opn, Link, zero_pt, Frame.pt_mv, Frame.pt_turn, Frame.pt_rv, Frame.pt_flip] at c
  norm_num at c ⊢
  grind

theorem litO3 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (c : OpnB R P (h.mv (-1) 2).turn.flip) :
    h.pt (-1) 2 ∉ P ∧ h.pt (-1) 1 ∉ P ∧ h.pt (-1) 3 ∉ P ∧ h.pt 0 2 ∉ P ∧ h.pt (-2) 2 ∉ P ∧
    h.pt (-3) 2 ∉ P ∧ h.pt (-3) 1 ∉ P ∧ h.pt (-3) 3 ∉ P ∧ h.pt (-4) 2 ∉ P ∧ h.pt (-2) 1 ∈ P ∧
    h.pt (-2) 3 ∈ P ∧ h.pt 0 1 ∉ P ∧ h.pt 0 3 ∉ P ∧ h.pt (-1) 0 ∈ P ∧ h.pt (-1) 4 ∈ P ∧
    h.pt 1 1 ∉ P ∧ h.pt 1 0 ∉ P ∧ h.pt 1 2 ∉ P ∧ h.pt 2 1 ∉ P ∧
    ((h.pt 1 2 ∉ P ∧ h.pt 1 3 ∉ P ∧ h.pt 2 2 ∉ P) ∨ (h.pt 1 0 ∉ P ∧ h.pt 1 (-1) ∉ P ∧ h.pt 2 0 ∉ P ∧ h.pt 0 0 ∉ P)) ∧
    h.pt 0 0 ∉ P := by
  have c := c.unfoldR hR
  simp only [Opn, Link, zero_pt, Frame.pt_mv, Frame.pt_turn, Frame.pt_flip] at c
  norm_num at c ⊢
  grind

theorem litO4 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (c : OpnT R P (h.mv 2 (-1)).flip) :
    h.pt 2 (-1) ∉ P ∧ h.pt 1 (-1) ∉ P ∧ h.pt 3 (-1) ∉ P ∧ h.pt 2 0 ∉ P ∧ h.pt 2 (-2) ∉ P ∧
    h.pt 2 (-3) ∉ P ∧ h.pt 1 (-3) ∉ P ∧ h.pt 3 (-3) ∉ P ∧ h.pt 2 (-4) ∉ P ∧ h.pt 1 (-2) ∈ P ∧
    h.pt 3 (-2) ∈ P ∧ h.pt 1 0 ∉ P ∧ h.pt 3 0 ∉ P ∧ h.pt 0 (-1) ∈ P ∧ h.pt 4 (-1) ∈ P ∧
    h.pt 1 1 ∉ P ∧ h.pt 0 1 ∉ P ∧ h.pt 2 1 ∉ P ∧ h.pt 1 2 ∉ P ∧ h.pt 3 1 ∉ P ∧ h.pt 2 2 ∉ P ∧
    h.pt (-1) 1 ∉ P ∧ h.pt 0 2 ∉ P ∧ h.pt 0 0 ∉ P := by
  have c := c.unfoldR hR
  simp only [Opn, Link, zero_pt, Frame.pt_mv, Frame.pt_flip] at c
  norm_num at c ⊢
  grind

theorem litXh {h : Frame} (c : ExtA P δ (h.mv 0 1).rv) :
    h.pt 0 2 ∉ P ∧ h.pt 1 2 ∉ P ∧ h.pt (-1) 2 ∉ P ∧ h.pt 0 1 ∉ P ∧ h.pt 0 3 ∉ P ∧ h.pt 1 1 ∈ P ∧
    h.pt (-1) 1 ∈ P ∧ h.pt 0 0 ∉ P ∧ (h.pt 1 0 ∈ P ∨ h.pt (-1) 0 ∈ P ∨ h.pt 0 (-1) ∈ P) ∧
    h.pt 1 0 ∉ P := by
  simp only [ExtA, Ext, zero_pt, Frame.pt_mv, Frame.pt_rv] at c
  norm_num at c ⊢
  grind

theorem litS1v {h : Frame} (c : SglA P (h.mv 0 (-1)).turn.rv) :
    h.pt 0 (-1) ∉ P ∧ h.pt 0 0 ∉ P ∧ h.pt 0 (-2) ∉ P ∧ h.pt (-1) (-1) ∉ P ∧ h.pt 1 (-1) ∉ P ∧
    h.pt 2 (-1) ∉ P ∧ h.pt 2 0 ∉ P ∧ h.pt 2 (-2) ∉ P ∧ h.pt 3 (-1) ∉ P ∧ h.pt 1 0 ∈ P ∧
    h.pt 1 (-2) ∈ P ∧ h.pt (-1) 0 ∉ P ∧ h.pt (-1) (-2) ∉ P ∧ h.pt 0 1 ∉ P ∧ h.pt (-1) 1 ∉ P := by
  simp only [SglA, Link, zero_pt, Frame.pt_mv, Frame.pt_turn, Frame.pt_rv] at c
  norm_num at c ⊢
  grind

theorem litS1vo {h : Frame} (c : SglA P (h.mv 0 2).turn.rv.flip) :
    h.pt 0 2 ∉ P ∧ h.pt 0 1 ∉ P ∧ h.pt 0 3 ∉ P ∧ h.pt (-1) 2 ∉ P ∧ h.pt 1 2 ∉ P ∧ h.pt 2 2 ∉ P ∧
    h.pt 2 1 ∉ P ∧ h.pt 2 3 ∉ P ∧ h.pt 3 2 ∉ P ∧ h.pt 1 1 ∈ P ∧ h.pt 1 3 ∈ P ∧ h.pt (-1) 1 ∉ P ∧
    h.pt (-1) 3 ∉ P ∧ h.pt 0 0 ∉ P ∧ h.pt (-1) 0 ∉ P := by
  simp only [SglA, Link, zero_pt, Frame.pt_mv, Frame.pt_turn, Frame.pt_rv, Frame.pt_flip] at c
  norm_num at c ⊢
  grind

theorem litXv {h : Frame} (c : ExtB P δ h) :
    h.pt 0 (-1) ∉ P ∧ h.pt 1 (-1) ∉ P ∧ h.pt (-1) (-1) ∉ P ∧ h.pt 0 0 ∉ P ∧ h.pt 0 (-2) ∉ P ∧
    h.pt 1 0 ∈ P ∧ h.pt (-1) 0 ∈ P ∧ h.pt 0 1 ∉ P ∧
    (h.pt 1 1 ∈ P ∨ h.pt (-1) 1 ∈ P ∨ h.pt 0 2 ∈ P) ∧ h.pt 1 1 ∈ P := by
  simp only [ExtB, Ext, zero_pt] at c
  norm_num at c ⊢
  grind

theorem litXvo {h : Frame} (c : ExtB P δ (h.mv 0 1).rv) :
    h.pt 0 2 ∉ P ∧ h.pt 1 2 ∉ P ∧ h.pt (-1) 2 ∉ P ∧ h.pt 0 1 ∉ P ∧ h.pt 0 3 ∉ P ∧ h.pt 1 1 ∈ P ∧
    h.pt (-1) 1 ∈ P ∧ h.pt 0 0 ∉ P ∧ (h.pt 1 0 ∈ P ∨ h.pt (-1) 0 ∈ P ∨ h.pt 0 (-1) ∈ P) ∧
    h.pt 1 0 ∈ P := by
  simp only [ExtB, Ext, zero_pt, Frame.pt_mv, Frame.pt_rv] at c
  norm_num at c ⊢
  grind

end Charge

end SquareRootLimitPolyominoSitePerimeter
