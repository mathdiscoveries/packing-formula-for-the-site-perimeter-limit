/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.WindowPort

/-!
# Constructing one group from a pair of sufficiently separated ends
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num
variable {a k n p : ℕ} {Q : Packing a k} {γ : ℝ → ℝ × ℝ}
    {s t : ℝ} {j : Fin p} {o : Bool}

namespace WindowData
variable (W : WindowData Q γ n p)

theorem makeGroup (hj : W.usable j) (hs : Contact Q γ j o s) (ht : Contact Q γ j o t)
    (he : margin n p ≤ (γ t).1-(γ s).1) :
    ∃ G : PortGroup Q γ (1/n) (allowance n p) (pitch p), G.s = s ∧ G.t = t ∧
      G.o = o ∧ G.B = roof γ n j o := by
  let d := 1/(n:ℝ)
  let B := roof γ n j o
  let X := (γ (start j)).1 - d/8
  let φ := mirror o ∘ γ
  have hd : 0 < d := by have := W.sc.npos;unfold d;positivity
  have times (u) (hu : u ∈ uIcc s t) : u ∈ window j := window_part hs.1 ht.1 hu
  have low (u) (hu : u ∈ uIcc s t) : 0 < u := lt_of_le_of_lt
    (by unfold start;positivity : 0 ≤ start j) (times u hu).1
  have up (u) (hu : u ∈ uIcc s t) : u < polygonLength Q.polygon := by
    rcases mem_uIcc.mp hu with h|h
    · exact h.2.trans_lt ht.2.1
    exact h.2.trans_lt hs.2.1
  obtain ⟨hl,hl'⟩ := W.long_rise hs (Y := B+4*d) (by unfold B;linarith)
    (by change B+4*d ≤ B+5*d;linarith)
  obtain ⟨hr,hr'⟩ := W.long_rise ht (Y := B+4*d) (by unfold B;linarith)
    (by change B+4*d ≤ B+5*d;linarith)
  have fence : Fence (face o Q) φ s t d X B := by
    refine ⟨⟨(face o Q).simple,facing_timed o W.timed,?_,fun u hu => (W.band o (times u hu)).2,
      by linarith,sub_pos.mp (W.sc.mpos.trans_le he),hl,hr,
      fun i hi l hl x hx => W.seam hs hj (times i hi) (times l hl) x hx⟩,
      hd,W.upright o,?_,hl',hr'⟩
    · change uIcc s t ⊆ Ioo 0 (polygonLength (facing o Q.polygon))
      rw [facing_length];exact fun u hu => ⟨low u hu,up u hu⟩
    intro u hu
    refine ⟨?_,(W.band o (times u hu)).1⟩
    change (γ u).1 ∈ Icc X (X+d/4)
    have h1 : duration p ≤ d/1000 := W.sc.tiny
    have h2 := abs_le.mp (W.from_start (times u hu)).1
    unfold X;constructor <;> linarith
  obtain ⟨A,f,hf,ha⟩ := W.chord hj.1 hs.1 ht.1 he o
  refine ⟨⟨o,s,t,X,B,A,f,fence,W.sc.apos,W.sc.small,hf,ha,?_⟩,rfl,rfl,rfl,rfl⟩
  rintro _ (rfl|h)
  · exact hs.2.2
  rw [mem_singleton_iff] at h
  rw [h];exact ht.2.2

end WindowData
end SquareRootLimitPolyominoSitePerimeter.Regular
