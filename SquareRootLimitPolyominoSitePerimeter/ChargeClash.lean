/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ChargeRules

/-!
# No resource is demanded twice

For every live frame and every straight vertex at most one charging rule demands it, and what is
demanded exists. Each pair of rules is excluded by the cells the two conditions prescribe, in a few
cases with the exclusion of diagonal blocks and of small components.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Charge

variable {P : Finset (ℤ × ℤ)} {R : Finset Tri} {δ : ℤ × ℤ → ℕ}

theorem Opn.mem (hR : ∀ t, Cov P t → t ∈ R) {g k h : Frame} (hg : Opn P g) (hk : k ∈ ot g)
    (e : h = k ∨ h = k.other) : tri h ∈ R := by
  rcases e with rfl | rfl
  · exact hR _ (cov_of_ot hg hk)
  · rw [tri_other]; exact hR _ (cov_of_ot hg hk)

theorem cl_E_O1 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (a : Exh R P (h.mv 0 1).turn.flip)
    (b : Opn P (h.mv 0 1).turn.flip) : False :=
  a.1 (b.mem hR (k := (h.mv 0 1).turn.flip) (by simp [ot]) (.inl rfl))

theorem cl_E_O2 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (a : Exh R P (h.mv 0 1).turn.flip)
    (b : OpnL R P (h.mv 1 0).flip) : False :=
  a.1 (b.1.mem hR (k := ((h.mv 1 0).flip.mv 0 1).turn.flip) (by simp [ot]) (.inr (by
      apply Frame.ext_pt <;> simp [Frame.pt_other])))

theorem cl_E_O3K (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (a : Exh R P (h.mv 0 1).turn.flip)
    (b : OpnA R P (h.mv 1 1).turn.rv.flip) : False :=
  a.1 (b.1.1.mem hR (k := (h.mv 1 1).turn.rv.flip) (by simp [ot]) (.inr (by
      apply Frame.ext_pt <;> simp [Frame.pt_other])))

theorem cl_E_O3 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (a : Exh R P (h.mv 0 1).turn.flip)
    (b : OpnB R P (h.mv (-1) 2).turn.flip) : False :=
  a.1 (b.1.1.mem hR (k := (h.mv (-1) 2).turn.flip.mv 1 1) (by simp [ot]) (.inl (by
      apply Frame.ext_pt <;> simp)))

theorem cl_E_O4 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (a : Exh R P (h.mv 0 1).turn.flip)
    (b : OpnT R P (h.mv 2 (-1)).flip) : False :=
  a.1 (b.1.mem hR (k := ((h.mv 2 (-1)).flip.mv 1 2).turn.flip) (by simp [ot]) (.inr (by
      apply Frame.ext_pt <;> simp [Frame.pt_other])))

theorem cl_O2_O3 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (a : OpnL R P (h.mv 1 0).flip)
    (b : OpnB R P (h.mv (-1) 2).turn.flip) : False := by
  have a' := a.1.flip
  rcases b.1.2 with hb | hb
  · exact hb (a'.mem hR (k := (h.mv 1 0).flip.flip.mv 0 1) (by simp [ot]) (.inr (by
      apply Frame.ext_pt <;> simp [Frame.pt_other, Frame.inn])))
  · exact hb (a'.mem hR (k := (h.mv 1 0).flip.flip) (by simp [ot]) (.inr (by
      apply Frame.ext_pt <;> simp [Frame.pt_other, Frame.out])))

theorem cl_O1_O4 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (a : Opn P (h.mv 0 1).turn.flip)
    (b : OpnT R P (h.mv 2 (-1)).flip) : False :=
  b.2.1 (a.flip.mem hR (k := (h.mv 0 1).turn.flip.flip.mv 0 1) (by simp [ot]) (.inr (by
      apply Frame.ext_pt <;> simp [Frame.pt_other, Frame.inn])))

theorem cl_O3_O4 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (a : OpnB R P (h.mv (-1) 2).turn.flip)
    (b : OpnT R P (h.mv 2 (-1)).flip) : False :=
  b.2.2 (a.1.1.mem hR (k := ((h.mv (-1) 2).turn.flip.mv 1 1).flip) (by simp [ot])
    (.inr (by
        apply Frame.ext_pt <;> simp [Frame.pt_other, Frame.out])))

/-- Two exits do not use the same straight vertex in opposite directions. -/
theorem clv_Xv_Xvo {h : Frame} (a : ExtB P δ h) (b : ExtB P δ (h.mv 0 1).rv) : False := by
  have h1 := a.1.2.2.2.2.2
  have h2 := b.1.2.2.2.2.2
  simp only [Frame.pt_rv, Frame.pt_mv, add_zero, neg_zero, add_neg_cancel] at h2
  omega

theorem liveE (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (c : Exh R P (h.mv 0 1).turn.flip) : Live P h := by
  have c := litE hR c
  unfold Live
  grind

theorem liveJ1z {h : Frame} (c : Jag P (h.mv 0 1).turn.flip) : Live P h := by
  have c := litJ1z c
  unfold Live
  grind

theorem liveJ1T {h : Frame} (c : Jag P (h.mv 0 1).rv) : Live P h := by
  have c := litJ1T c
  unfold Live
  grind

theorem liveS1 {h : Frame} (c : SglA P (h.mv 0 (-1)).turn) : Live P h := by
  have c := litS1 c
  unfold Live
  grind

theorem liveS2a {h : Frame} (c : SglB P (h.mv 1 0).flip) : Live P h := by
  have c := litS2a c
  unfold Live
  grind

theorem liveS2b {h : Frame} (c : SglB P (h.mv (-1) 0)) : Live P h := by
  have c := litS2b c
  unfold Live
  grind

theorem liveO1 {h : Frame} (c : Opn P (h.mv 0 1).turn.flip) : Live P h := by
  have c := litO1 c
  unfold Live
  grind

theorem liveO2 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (c : OpnL R P (h.mv 1 0).flip) : Live P h := by
  have c := litO2 hR c
  unfold Live
  grind

theorem liveO3K (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (c : OpnA R P (h.mv 1 1).turn.rv.flip) : Live P h := by
  have c := litO3K hR c
  unfold Live
  grind

theorem liveO3 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (c : OpnB R P (h.mv (-1) 2).turn.flip) : Live P h := by
  have c := litO3 hR c
  unfold Live
  grind

theorem liveO4 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame} (c : OpnT R P (h.mv 2 (-1)).flip) : Live P h := by
  have c := litO4 hR c
  unfold Live
  grind

theorem liveXh {h : Frame} (c : ExtA P δ (h.mv 0 1).rv) : Live P h := by
  have c := litXh c
  unfold Live
  grind

theorem cl_E_J1z (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Exh R P (h.mv 0 1).turn.flip) (b : Jag P (h.mv 0 1).turn.flip) : False := by
  have a := litE hR a
  have b := litJ1z b
  grind

theorem cl_E_J1T (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Exh R P (h.mv 0 1).turn.flip) (b : Jag P (h.mv 0 1).rv) : False := by
  have a := litE hR a
  have b := litJ1T b
  grind

theorem cl_J1z_J1T (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) {h : Frame}
    (a : Jag P (h.mv 0 1).turn.flip) (b : Jag P (h.mv 0 1).rv) : False := by
  have a := litJ1z a
  have b := litJ1T b
  have k0 := iso hP h3 h (-1) 2
  norm_num at k0
  grind

theorem cl_E_S1 (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Exh R P (h.mv 0 1).turn.flip) (b : SglA P (h.mv 0 (-1)).turn) : False := by
  have a := litE hR a
  have b := litS1 b
  have k0 := iso hP h3 h (-1) 0
  norm_num at k0
  grind

theorem cl_J1z_S1 (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) {h : Frame}
    (a : Jag P (h.mv 0 1).turn.flip) (b : SglA P (h.mv 0 (-1)).turn) : False := by
  have a := litJ1z a
  have b := litS1 b
  have k0 := iso hP h3 h (-1) 0
  norm_num at k0
  grind

theorem cl_J1T_S1 (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) {h : Frame}
    (a : Jag P (h.mv 0 1).rv) (b : SglA P (h.mv 0 (-1)).turn) : False := by
  have a := litJ1T a
  have b := litS1 b
  have k0 := iso hP h3 h (-1) 0
  norm_num at k0
  grind

theorem cl_E_S2a (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Exh R P (h.mv 0 1).turn.flip) (b : SglB P (h.mv 1 0).flip) : False := by
  have a := litE hR a
  have b := litS2a b
  grind

theorem cl_J1z_S2a {h : Frame}
    (a : Jag P (h.mv 0 1).turn.flip) (b : SglB P (h.mv 1 0).flip) : False := by
  have a := litJ1z a
  have b := litS2a b
  grind

theorem cl_J1T_S2a {h : Frame}
    (a : Jag P (h.mv 0 1).rv) (b : SglB P (h.mv 1 0).flip) : False := by
  have a := litJ1T a
  have b := litS2a b
  grind

theorem cl_S1_S2a {h : Frame}
    (a : SglA P (h.mv 0 (-1)).turn) (b : SglB P (h.mv 1 0).flip) : False := by
  have a := litS1 a
  have b := litS2a b
  grind

theorem cl_E_S2b (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Exh R P (h.mv 0 1).turn.flip) (b : SglB P (h.mv (-1) 0)) : False := by
  have a := litE hR a
  have b := litS2b b
  grind

theorem cl_J1z_S2b {h : Frame}
    (a : Jag P (h.mv 0 1).turn.flip) (b : SglB P (h.mv (-1) 0)) : False := by
  have a := litJ1z a
  have b := litS2b b
  grind

theorem cl_J1T_S2b {h : Frame}
    (a : Jag P (h.mv 0 1).rv) (b : SglB P (h.mv (-1) 0)) : False := by
  have a := litJ1T a
  have b := litS2b b
  grind

theorem cl_S1_S2b {h : Frame}
    (a : SglA P (h.mv 0 (-1)).turn) (b : SglB P (h.mv (-1) 0)) : False := by
  have a := litS1 a
  have b := litS2b b
  grind

theorem cl_S2a_S2b {h : Frame}
    (a : SglB P (h.mv 1 0).flip) (b : SglB P (h.mv (-1) 0)) : False := by
  have a := litS2a a
  have b := litS2b b
  grind

theorem cl_J1z_O1 {h : Frame}
    (a : Jag P (h.mv 0 1).turn.flip) (b : Opn P (h.mv 0 1).turn.flip) : False := by
  have a := litJ1z a
  have b := litO1 b
  grind

theorem cl_J1T_O1 {h : Frame}
    (a : Jag P (h.mv 0 1).rv) (b : Opn P (h.mv 0 1).turn.flip) : False := by
  have a := litJ1T a
  have b := litO1 b
  grind

theorem cl_S1_O1 {h : Frame}
    (a : SglA P (h.mv 0 (-1)).turn) (b : Opn P (h.mv 0 1).turn.flip) : False := by
  have a := litS1 a
  have b := litO1 b
  grind

theorem cl_S2a_O1 {h : Frame}
    (a : SglB P (h.mv 1 0).flip) (b : Opn P (h.mv 0 1).turn.flip) : False := by
  have a := litS2a a
  have b := litO1 b
  grind

theorem cl_S2b_O1 {h : Frame}
    (a : SglB P (h.mv (-1) 0)) (b : Opn P (h.mv 0 1).turn.flip) : False := by
  have a := litS2b a
  have b := litO1 b
  grind

theorem cl_J1z_O2 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Jag P (h.mv 0 1).turn.flip) (b : OpnL R P (h.mv 1 0).flip) : False := by
  have a := litJ1z a
  have b := litO2 hR b
  grind

theorem cl_J1T_O2 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Jag P (h.mv 0 1).rv) (b : OpnL R P (h.mv 1 0).flip) : False := by
  have a := litJ1T a
  have b := litO2 hR b
  grind

theorem cl_S1_O2 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : SglA P (h.mv 0 (-1)).turn) (b : OpnL R P (h.mv 1 0).flip) : False := by
  have a := litS1 a
  have b := litO2 hR b
  grind

theorem cl_S2a_O2 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : SglB P (h.mv 1 0).flip) (b : OpnL R P (h.mv 1 0).flip) : False := by
  have a := litS2a a
  have b := litO2 hR b
  grind

theorem cl_S2b_O2 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : SglB P (h.mv (-1) 0)) (b : OpnL R P (h.mv 1 0).flip) : False := by
  have a := litS2b a
  have b := litO2 hR b
  grind

theorem cl_O1_O2 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Opn P (h.mv 0 1).turn.flip) (b : OpnL R P (h.mv 1 0).flip) : False := by
  have a := litO1 a
  have b := litO2 hR b
  grind

theorem cl_J1z_O3K (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Jag P (h.mv 0 1).turn.flip) (b : OpnA R P (h.mv 1 1).turn.rv.flip) : False := by
  have a := litJ1z a
  have b := litO3K hR b
  grind

theorem cl_J1T_O3K (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Jag P (h.mv 0 1).rv) (b : OpnA R P (h.mv 1 1).turn.rv.flip) : False := by
  have a := litJ1T a
  have b := litO3K hR b
  grind

theorem cl_S1_O3K (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : SglA P (h.mv 0 (-1)).turn) (b : OpnA R P (h.mv 1 1).turn.rv.flip) : False := by
  have a := litS1 a
  have b := litO3K hR b
  grind

theorem cl_S2a_O3K (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : SglB P (h.mv 1 0).flip) (b : OpnA R P (h.mv 1 1).turn.rv.flip) : False := by
  have a := litS2a a
  have b := litO3K hR b
  grind

theorem cl_S2b_O3K (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : SglB P (h.mv (-1) 0)) (b : OpnA R P (h.mv 1 1).turn.rv.flip) : False := by
  have a := litS2b a
  have b := litO3K hR b
  grind

theorem cl_O1_O3K (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Opn P (h.mv 0 1).turn.flip) (b : OpnA R P (h.mv 1 1).turn.rv.flip) : False := by
  have a := litO1 a
  have b := litO3K hR b
  grind

theorem cl_O2_O3K (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : OpnL R P (h.mv 1 0).flip) (b : OpnA R P (h.mv 1 1).turn.rv.flip) : False := by
  have a := litO2 hR a
  have b := litO3K hR b
  grind

theorem cl_J1z_O3 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Jag P (h.mv 0 1).turn.flip) (b : OpnB R P (h.mv (-1) 2).turn.flip) : False := by
  have a := litJ1z a
  have b := litO3 hR b
  grind

theorem cl_J1T_O3 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Jag P (h.mv 0 1).rv) (b : OpnB R P (h.mv (-1) 2).turn.flip) : False := by
  have a := litJ1T a
  have b := litO3 hR b
  grind

theorem cl_S1_O3 (hP : AdmissibleHoleFree P) (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : SglA P (h.mv 0 (-1)).turn) (b : OpnB R P (h.mv (-1) 2).turn.flip) : False := by
  have a := litS1 a
  have b := litO3 hR b
  have k0 := diag' hP h (-2) 0
  norm_num at k0
  grind

theorem cl_S2a_O3 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : SglB P (h.mv 1 0).flip) (b : OpnB R P (h.mv (-1) 2).turn.flip) : False := by
  have a := litS2a a
  have b := litO3 hR b
  grind

theorem cl_S2b_O3 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : SglB P (h.mv (-1) 0)) (b : OpnB R P (h.mv (-1) 2).turn.flip) : False := by
  have a := litS2b a
  have b := litO3 hR b
  grind

theorem cl_O1_O3 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Opn P (h.mv 0 1).turn.flip) (b : OpnB R P (h.mv (-1) 2).turn.flip) : False := by
  have a := litO1 a
  have b := litO3 hR b
  grind

theorem cl_O3K_O3 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : OpnA R P (h.mv 1 1).turn.rv.flip) (b : OpnB R P (h.mv (-1) 2).turn.flip) : False := by
  have a := litO3K hR a
  have b := litO3 hR b
  grind

theorem cl_J1z_O4 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Jag P (h.mv 0 1).turn.flip) (b : OpnT R P (h.mv 2 (-1)).flip) : False := by
  have a := litJ1z a
  have b := litO4 hR b
  grind

theorem cl_J1T_O4 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Jag P (h.mv 0 1).rv) (b : OpnT R P (h.mv 2 (-1)).flip) : False := by
  have a := litJ1T a
  have b := litO4 hR b
  grind

theorem cl_S1_O4 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : SglA P (h.mv 0 (-1)).turn) (b : OpnT R P (h.mv 2 (-1)).flip) : False := by
  have a := litS1 a
  have b := litO4 hR b
  grind

theorem cl_S2a_O4 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : SglB P (h.mv 1 0).flip) (b : OpnT R P (h.mv 2 (-1)).flip) : False := by
  have a := litS2a a
  have b := litO4 hR b
  grind

theorem cl_S2b_O4 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : SglB P (h.mv (-1) 0)) (b : OpnT R P (h.mv 2 (-1)).flip) : False := by
  have a := litS2b a
  have b := litO4 hR b
  grind

theorem cl_O2_O4 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : OpnL R P (h.mv 1 0).flip) (b : OpnT R P (h.mv 2 (-1)).flip) : False := by
  have a := litO2 hR a
  have b := litO4 hR b
  grind

theorem cl_O3K_O4 (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : OpnA R P (h.mv 1 1).turn.rv.flip) (b : OpnT R P (h.mv 2 (-1)).flip) : False := by
  have a := litO3K hR a
  have b := litO4 hR b
  grind

theorem cl_E_Xh (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : Exh R P (h.mv 0 1).turn.flip) (b : ExtA P δ (h.mv 0 1).rv) : False := by
  have a := litE hR a
  have b := litXh b
  grind

theorem cl_J1z_Xh {h : Frame}
    (a : Jag P (h.mv 0 1).turn.flip) (b : ExtA P δ (h.mv 0 1).rv) : False := by
  have a := litJ1z a
  have b := litXh b
  grind

theorem cl_J1T_Xh {h : Frame}
    (a : Jag P (h.mv 0 1).rv) (b : ExtA P δ (h.mv 0 1).rv) : False := by
  have a := litJ1T a
  have b := litXh b
  grind

theorem cl_S1_Xh {h : Frame}
    (a : SglA P (h.mv 0 (-1)).turn) (b : ExtA P δ (h.mv 0 1).rv) : False := by
  have a := litS1 a
  have b := litXh b
  grind

theorem cl_S2a_Xh {h : Frame}
    (a : SglB P (h.mv 1 0).flip) (b : ExtA P δ (h.mv 0 1).rv) : False := by
  have a := litS2a a
  have b := litXh b
  grind

theorem cl_S2b_Xh {h : Frame}
    (a : SglB P (h.mv (-1) 0)) (b : ExtA P δ (h.mv 0 1).rv) : False := by
  have a := litS2b a
  have b := litXh b
  grind

theorem cl_O1_Xh {h : Frame}
    (a : Opn P (h.mv 0 1).turn.flip) (b : ExtA P δ (h.mv 0 1).rv) : False := by
  have a := litO1 a
  have b := litXh b
  grind

theorem cl_O2_Xh (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : OpnL R P (h.mv 1 0).flip) (b : ExtA P δ (h.mv 0 1).rv) : False := by
  have a := litO2 hR a
  have b := litXh b
  grind

theorem cl_O3K_Xh (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : OpnA R P (h.mv 1 1).turn.rv.flip) (b : ExtA P δ (h.mv 0 1).rv) : False := by
  have a := litO3K hR a
  have b := litXh b
  grind

theorem cl_O3_Xh (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : OpnB R P (h.mv (-1) 2).turn.flip) (b : ExtA P δ (h.mv 0 1).rv) : False := by
  have a := litO3 hR a
  have b := litXh b
  grind

theorem cl_O4_Xh (hR : ∀ t, Cov P t → t ∈ R) {h : Frame}
    (a : OpnT R P (h.mv 2 (-1)).flip) (b : ExtA P δ (h.mv 0 1).rv) : False := by
  have a := litO4 hR a
  have b := litXh b
  grind

theorem strS1v (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) {h : Frame} (c : SglA P (h.mv 0 (-1)).turn.rv) : Str P h := by
  have c := litS1v c
  have k0 := iso hP h3 h 1 0
  norm_num at k0
  unfold Str
  grind

theorem strS1vo (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) {h : Frame} (c : SglA P (h.mv 0 2).turn.rv.flip) : Str P h := by
  have c := litS1vo c
  have k0 := iso hP h3 h 1 1
  norm_num at k0
  unfold Str
  grind

theorem strXv {h : Frame} (c : ExtB P δ h) : Str P h := by
  have c := litXv c
  unfold Str
  grind

theorem strXvo {h : Frame} (c : ExtB P δ (h.mv 0 1).rv) : Str P h := by
  have c := litXvo c
  unfold Str
  grind

theorem clv_S1v_S1vo (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) {h : Frame}
    (a : SglA P (h.mv 0 (-1)).turn.rv) (b : SglA P (h.mv 0 2).turn.rv.flip) : False := by
  have a := litS1v a
  have b := litS1vo b
  have k0 := dom hP h3 h 1 0
  norm_num at k0
  grind

theorem clv_S1v_Xv {h : Frame}
    (a : SglA P (h.mv 0 (-1)).turn.rv) (b : ExtB P δ h) : False := by
  have a := litS1v a
  have b := litXv b
  grind

theorem clv_S1vo_Xv {h : Frame}
    (a : SglA P (h.mv 0 2).turn.rv.flip) (b : ExtB P δ h) : False := by
  have a := litS1vo a
  have b := litXv b
  grind

theorem clv_S1v_Xvo {h : Frame}
    (a : SglA P (h.mv 0 (-1)).turn.rv) (b : ExtB P δ (h.mv 0 1).rv) : False := by
  have a := litS1v a
  have b := litXvo b
  grind

theorem clv_S1vo_Xvo {h : Frame}
    (a : SglA P (h.mv 0 2).turn.rv.flip) (b : ExtB P δ (h.mv 0 1).rv) : False := by
  have a := litS1vo a
  have b := litXvo b
  grind

end Charge

end SquareRootLimitPolyominoSitePerimeter
