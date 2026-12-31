/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.WindowData

/-!
# Usable windows and rising fibers

If the window projection avoids the controlling cuts, one long
fiber supplies an interior horizontal seam throughout that
projection. The other fibers of the same orientation reach it.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num
variable {a k n p : ℕ} {Q : Packing a k} {γ : ℝ → ℝ × ℝ}
    {s t u : ℝ} {j : Fin p} {o : Bool}

noncomputable section

/-- An end seen at an interior time of a window. -/
def Contact (Q : Packing a k) (γ : ℝ → ℝ × ℝ) (j : Fin p) (o : Bool) (t : ℝ) : Prop :=
  t ∈ window j ∧ t < polygonLength Q.polygon ∧
    ∃ i ∈ active Q (γ t).1, Port Q o i ∧ (γ t).2 = endOf o (Q.rect i)

/-- Top of the narrow band in the chosen coordinates. -/
def roof (γ : ℝ → ℝ × ℝ) (n : ℕ) (j : Fin p) (o : Bool) :=
  height o (γ (start j)).2 + (1/n)/8

theorem facing_controls {D : Finset ℝ} {d : ℝ} {K : Polygon (ℝ × ℝ) a}
    (o : Bool) (h : Controls K D d) : Controls (facing o K) D d := by
  intro x y z hp he
  obtain ⟨w,hw,h'⟩ := h x (height o y) z ((facing_boundary ..).mp hp) he
  refine ⟨height o w,(facing_boundary ..).mpr (by simpa [mirror] using hw),?_⟩
  cases o
  · exact h'
  simp only [height,ite_true] at h' ⊢
  rw [abs_le] at h' ⊢
  constructor <;> linarith

namespace WindowData
variable (W : WindowData Q γ n p)

/-- A regular window whose entire transverse projection avoids the cuts. -/
def usable (j : Fin p) := j.val ∉ W.bad ∧
  ∀ c ∈ W.cuts, duration p < |c-(γ (start j)).1|

include W

theorem band (o : Bool) (hu : u ∈ window j) :
    roof γ n j o - (1/n)/4 ≤ height o (γ u).2 ∧ height o (γ u).2 < roof γ n j o := by
  have e := abs_le.mp (W.from_start hu).2
  have h := W.sc.tiny
  have h' := W.sc.pos
  cases o <;> simp only [roof,height,ite_true,Bool.false_eq_true,ite_false] <;> constructor <;> linarith

theorem upright (o : Bool) (i) : 10*(1/(n:ℝ)) ≤ ((face o Q).rect i).long := by
  change _ ≤ (faceRect o (Q.rect i)).long
  rw [face_long,← mul_div_assoc,mul_one]
  exact W.long i

theorem long_rise (h : Contact Q γ j o s) {Y : ℝ}
    (hl : roof γ n j o ≤ Y) (hh : Y ≤ roof γ n j o + 5*(1/n)) :
    Rises (face o Q).polygon (mirror o (γ s)) Y ∧ Stem (face o Q) (mirror o (γ s)) Y := by
  obtain ⟨hs,_,i,hi,hp,he⟩ := h
  have hb : ((face o Q).rect i).y₀ = height o (γ s).2 := by rw [he];exact face_base ..
  have hv : ((face o Q).rect i).vertical = true := (face_vert ..).trans hp.1
  have hw := W.upright o i
  rw [MarkedRectangle.long,ite_eq_left hv,hb] at hw
  obtain ⟨h1,h2⟩ := W.band o hs
  have hd : (0:ℝ) < 1/n := by have := W.sc.npos;positivity
  have hy : Y ∈ Ioo ((face o Q).rect i).y₀ ((face o Q).rect i).y₁ := by
    rw [hb];constructor <;> linarith
  unfold mirror
  rw [← hb]
  exact hp.stem hi hy

theorem seam (h : Contact Q γ j o s) (hj : W.usable j)
    (hu : u ∈ window j) (ht : t ∈ window j) (x : ℝ) (hx : x ∈ uIcc (γ u).1 (γ t).1) :
    (x,roof γ n j o+4*(1/n)) ∈ polygonDisk (face o Q).polygon ∧
    (x,roof γ n j o+4*(1/n)) ∉ (face o Q).polygon.boundary ℝ := by
  let B := roof γ n j o
  let d := 1/(n:ℝ)
  let L := (γ (start j)).1
  let F := face o Q
  have hd : 0 < d := by have := W.sc.npos;unfold d;positivity
  have e := (W.long_rise h (Y := B+5*d) (by unfold B;linarith) le_rfl).1
  have hb : (mirror o (γ s)).2 < B := (W.band o h.1).2
  have up (w) (hw : |w-(B+4*d)| ≤ d) :
      ((γ s).1,w) ∈ polygonDisk F.polygon ∧ ((γ s).1,w) ∉ F.polygon.boundary ℝ := by
    rw [abs_le] at hw
    exact e.2.2 _ (by linarith) (by linarith)
  have hcut := facing_controls o W.controls
  have x1 := abs_le.mp (W.from_start hu).1
  have x2 := abs_le.mp (W.from_start ht).1
  let l := L-duration p-d
  let r := L+duration p+d
  have sub (z) (hz : |z-L| ≤ duration p) : z ∈ Ioo l r := by
    rw [abs_le] at hz;unfold l r;constructor <;> linarith
  have x3 : |x-L| ≤ duration p := by
    unfold L
    rw [mem_uIcc] at hx
    rw [abs_le];rcases hx with h|h <;> constructor <;> linarith
  obtain ⟨l',r',hc,hs',hx'⟩ : ∃ l' r', Clear W.cuts l' r' ∧ (γ s).1 ∈ Ioo l' r' ∧ x ∈ Ioo l' r' := by
    by_cases hD : W.cuts.Nonempty
    · obtain ⟨c,hc,hmin⟩ := W.cuts.exists_min_image (fun c => |c-L|) hD
      have hE : duration p < |c-L| := hj.2 _ hc
      refine ⟨L - |c-L|,L + |c-L|,?_,?_,?_⟩
      · intro b hb he
        exact (hmin _ hb).not_gt (abs_lt.mpr ⟨by linarith [he.1],by linarith [he.2]⟩)
      · have h0 := abs_le.mp (W.from_start h.1).1
        change -duration p ≤ (γ s).1-L ∧ (γ s).1-L ≤ duration p at h0
        constructor <;> linarith
      rw [abs_le] at x3;constructor <;> linarith
    exact ⟨l,r,fun c hc => False.elim (hD ⟨_,hc⟩),sub _ (W.from_start h.1).1,sub _ x3⟩
  exact hcut.move F.simple hc hs' (up _ (by simp [hd.le])).1 (fun w hw => (up w hw).2) hx'

end WindowData
end
end SquareRootLimitPolyominoSitePerimeter.Regular
