/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.PortOrder
public import SquareRootLimitPolyominoSitePerimeter.GraphCost

/-!
# Clearance for the graph in a pocket

Interpolation errors in a regular window control the vertical error
from the line through the chosen contacts. The shift toward the seam
then dominates both this error and the oscillation over one mesh cell.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Round

theorem deviation_between (f : ℝ → ℝ) {m i : ℕ} {e : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, |deviation f m i t| ≤ e)
    {a b t u : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hu : u ∈ Icc (0:ℝ) 1) (ht : t = a+u*(b-a)) :
    |(m:ℝ)*(f ((i+t)/m) - (f ((i+a)/m)+u*(f ((i+b)/m)-f ((i+a)/m))))| ≤ 2*e := by
  subst t
  have h1 : a+u*(b-a) ∈ Icc (0:ℝ) 1 := by
    constructor <;> nlinarith [ha.1,ha.2,hb.1,hb.2,hu.1,hu.2]
  have h2 := abs_le.mp (h _ h1)
  have h3 := abs_le.mp (h a ha)
  have h4 := abs_le.mp (h b hb)
  have h5 := sub_nonneg.mpr hu.2
  have h6 := mul_le_mul_of_nonneg_left h3.1 h5
  have h7 := mul_le_mul_of_nonneg_left h3.2 h5
  have h8 := mul_le_mul_of_nonneg_left h4.1 hu.1
  have h9 := mul_le_mul_of_nonneg_left h4.2 hu.1
  unfold deviation at *
  rw [abs_le]; constructor <;> linarith

theorem line_error {a b z : ℝ × ℝ} {u e k : ℝ}
    (hx : |z.1 - (a.1 + u*(b.1-a.1))| ≤ e)
    (hy : |z.2 - (a.2 + u*(b.2-a.2))| ≤ e)
    (hk : b.2-a.2 = k*(b.1-a.1)) :
    |z.2 - (a.2 + k*(z.1-a.1))| ≤ e + |k| * e := by
  calc
    _ = |(z.2 - (a.2 + u*(b.2-a.2))) - k*(z.1 - (a.1 + u*(b.1-a.1)))| := by
      rw [hk];congr 1;ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hy (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)))

theorem line_change {k A x z δ η : ℝ} (h : |x-z| ≤ δ) (h' : |k| * δ ≤ η) :
    |(A+k*x) - (A+k*z)| ≤ η := by
  rw [show (A+k*x) - (A+k*z) = k*(x-z) by ring,abs_mul]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans h'

theorem shifted_gap {a b x y z A k δ η : ℝ}
    (hx : x ∈ uIcc a b) (hmesh : |a-b| ≤ δ) (hs : |k| * δ ≤ η) (he : 0 < η)
    (h1 : |y-(A+k*x)| ≤ 6*η) {u v : ℝ}
    (hu : |u-(A+k*a)| ≤ 6*η) (hv : |v-(A+k*b)| ≤ 6*η)
    (hz : z ∈ uIcc (u+30*η) (v+30*η)) :
    y < z ∧ z ≤ y + 43*η := by
  have ha : |a-x| ≤ δ := by
    rw [mem_uIcc] at hx; rw [abs_le] at hmesh ⊢;grind
  have hb : |b-x| ≤ δ := by
    rw [mem_uIcc] at hx; rw [abs_le] at hmesh ⊢;grind
  have h2 := line_change (A := A) ha hs
  have h3 := line_change (A := A) hb hs
  rw [abs_le] at h1 hu hv h2 h3
  rw [mem_uIcc] at hz
  rcases hz with h|h <;> constructor <;> linarith

theorem graph_in_pocket {a n : ℕ} {K : Polygon (ℝ × ℝ) a} {v : ℕ → ℝ × ℝ}
    {Y B : ℝ} (h : ShortArc K v n Y) (hv : ∀ i ≤ n, (v i).2 < B) (hy : B < Y)
    (hl : Rises K (v 0) Y) (hr : Rises K (v n) Y)
    {x z A k δ η : ℝ} (hx : (v 0).1 < x) (hx' : x < (v n).1) (hz : z < Y)
    (hc : ∀ p, OnChain v n p → |p.2-(A+k*p.1)| ≤ 6*η)
    {l r u w : ℝ} (hs : x ∈ uIcc l r) (hmesh : |l-r| ≤ δ) (hk : |k| * δ ≤ η)
    (he : 0 < η) (hu : |u-(A+k*l)| ≤ 6*η) (hw : |w-(A+k*r)| ≤ 6*η)
    (hg : z ∈ uIcc (u+30*η) (w+30*η)) :
    (x,z) ∈ polygonDisk K ∧ (x,z) ∉ K.boundary ℝ := by
  refine pocket h.simple hv hy (fun p hp => Or.inl (h.follows p hp))
    (by rw [segment_symm]; exact hl.toSegment) hr.toSegment (h.seam n le_rfl 0 (by omega))
    hx hx' hz ?_
  exact fun y hy => (shifted_gap hs hmesh hk he (hc (x,y) hy) hu hw hg).1

end SquareRootLimitPolyominoSitePerimeter.Regular
