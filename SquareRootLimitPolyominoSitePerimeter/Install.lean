/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Run

/-!
# One replacement across adjacent strips

For any number of joined strips, insert just the two outside
connectors. Each requested slot supplies a free rectangle reaching
the common seam of the group.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round
variable {a k n m : ℕ} {K : Polygon (ℝ × ℝ) a} {v w g : ℕ → ℝ × ℝ}
  {Y B A s η : ℝ} {F : ℝ → ℝ → Prop}

theorem Run.install
    (h : Run (A+6*η) s Y ((v 0).1,(v 0).2+30*η) ((v n).1,(v n).2+30*η)
      k (time v n) F g)
    (hk : 0 < k) (hη : 0 < η)
    (ha : ShortArc K v n Y) (hb : ∀ i ≤ n, (v i).2 < B) (hy : B < Y)
    (hl : Rises K (v 0) Y) (hr : Rises K (v n) Y)
    (he : ∀ z, OnChain v n z → |z.2-(A+s*z.1)| ≤ 6*η)
    (harc : Arc w m) (h1 : v n = w 0) (h2 : w m = v 0)
    (hwK : ∀ z, OnChain w m z → z ∈ K.boundary ℝ)
    (hsum : ∀ z, winding K z = chainWind v 0 n z + chainWind w 0 m z)
    (hY : ∀ t ∈ Ioo (v 0).1 (v n).1, (t,Y) ∉ K.boundary ℝ) :
    ∃ P : Polygon (ℝ × ℝ) (k+2+m), IsSimplePolygon P ∧
      polygonLength P ≤ time v n + time w m + 60*η ∧
      (∀ z, z ∈ P.boundary ℝ ↔ OnChain (legs (v 0) (v n) g k) (k+2) z ∨ OnChain w m z) ∧
      (∀ z : ℝ × ℝ, Y ≤ z.2 → winding P z = winding K z) ∧
      ∀ l r, F l r →
        ∃ R : MarkedRectangle, R.vertical = true ∧ R.free = true ∧
          R.x₀ = l ∧ R.x₁ = r ∧ R.y₁ = Y ∧
          R.carrier ⊆ polygonDisk P ∧ R.HasEndIn (P.boundary ℝ) := by
  have h0 : (v 0).1 = (g 0).1 := by rw [h.first]
  have hn : (v n).1 = (g k).1 := by rw [h.last]
  have hp : (v 0).2 < (g 0).2 := by rw [h.first];dsimp;linarith
  have hq : (v n).2 < (g k).2 := by rw [h.last];dsimp;linarith
  have above (z) (hz : OnChain g k z) (u) (hu : OnChain v n (z.1,u)) : u < z.2 := by
    have e := (abs_le.mp (he _ hu)).2
    simp only at e
    linarith [h.clear z hz]
  obtain ⟨P,hP,hL,hbdy,hwind⟩ := rejoin_graph ha hb hy hl hr hk h.strict h0 hn hp hq h.below
    above harc h1 h2 hwK hsum
  refine ⟨P,hP,?_,hbdy,hwind,?_⟩
  · rw [hL,h.first,h.last];dsimp;linarith [h.cost]
  · intro l r hf
    obtain ⟨i,hi,hl',hr',hflat⟩ := h.flat _ _ hf
    have hR := new_port ha hb hy hl hr h.strict h0 hn h.below above hwK hP hbdy hwind hY hi hflat
    exact ⟨⟨_,_,_,_,h.strict _ hi,h.below i hi.le,true,true⟩,rfl,rfl,hl',hr',rfl,hR⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
