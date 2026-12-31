/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Discard

/-!
# Recording the representative lines of a strip

Keep the positions of all groups on one common layout. Its cost
certificate works in either vertical orientation, since it uses
only distances and equality of heights on the old chain.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset Num
variable {a k n g : ℕ} {Q : Packing a k} {l r c : ℝ}

noncomputable section

/-- Indicator for charging the width of a paid rectangle. -/
def charge (Q : Packing a k) (i : Fin k) : ℝ := if (Q.rect i).free then 0 else 1

/-- Lower estimate on length after shortening a representative. -/
def shortened (Q : Packing a k) (n : ℕ) (i : Fin k) := (Q.rect i).long - 4/n

/-- A single layout, independent of the old chain for each group. -/
structure Batch (Q : Packing a k) (n : ℕ) (mark : Fin g → ℝ → Bool) (l r c : ℝ) where
  m : ℕ
  x : ℕ → ℝ
  z : ℕ → ℝ
  count : m ≤ (n+1)*2^g
  first : x 0 = l
  last : x (m+1) = r
  inc : ∀ j < m+1, x j < x (j+1)
  source : ∀ j < m, z j ∈ Set.Ioo l r
  area : c * stripSum Q l r (shortened Q n) ≤
    ∑ j ∈ range m, (x (j+1)-x j) * ∑ i ∈ active Q (z j), shortened Q n i
  width : (∑ j ∈ range m, (x (j+1)-x j) * ∑ i ∈ active Q (z j), charge Q i) =
    c * stripSum Q l r (charge Q)
  graph : ∀ (j : Fin g) (A s η δ Y : ℝ) (v w : ℕ → ℝ × ℝ) (u : ℕ),
    (∃ (I : Finset (Fin k)) (y : Fin k → ℝ),
      (∀ i ∈ I, IsEnd (Q.rect i) (Q.polygon.boundary ℝ) (y i)) ∧
      (∀ i ∈ I, (Q.rect i).vertical = true) ∧
      (∀ i ∈ I, ∀ t ∈ Set.Ioo l r, t ∈ Set.Ioo (Q.rect i).x₀ (Q.rect i).x₁ → OnChain v u (t,y i)) ∧
      (∀ t ∈ Set.Ioo l r, mark j t = true → ∃ i ∈ I, i ∈ active Q t)) →
    (w 0).1 = l → (w u).1 = r → 0 < η → |l-r| ≤ δ → |s| * δ ≤ η →
    (∀ i ≤ u, |(w i).2-(A+s*(w i).1)| ≤ 6*η) →
    (∀ i ≤ u, (w i).2+30*η < Y) →
    (∀ i < u, dist (v i) (v (i+1)) = dist (w i) (w (i+1))) →
    (∀ i < u, (v i).2 = (v (i+1)).2 → (w i).2 = (w (i+1)).2) →
    ∃ f, Run (A+6*η) s Y (l,(w 0).2+30*η) (r,(w u).2+30*η)
      (m+1) (time w u) (slots x z m (mark j)) f

theorem batch (Q : Packing a k) (hn : 0 < n) (hQ : Q.cost ≤ 1)
    (hl : ∀ i, 10/(n:ℝ) ≤ (Q.rect i).long) (mark : Fin g → ℝ → Bool)
    (hlr : l < r) (hc : 0 < c) (hc' : c < 1) :
    Nonempty (Batch Q n mark l r c) := by
  classical
  obtain ⟨N,t,w,hN,ht,hw,he⟩ := sample_lines Q hlr ∅
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have h1 (i) : (paidAt Q (t i)).card ≤ n := by
    have h2 := card_filter_le (active Q (t i)) (fun j => (Q.rect j).free = false)
    have h3 := active_bound Q (t i) hQ hn hl
    unfold paidAt;omega
  let q : Fin N → Demand n g := fun i =>
    (⟨_,Nat.lt_succ_of_le (h1 i)⟩,univ.filter fun j => mark j (t i))
  obtain ⟨m,hm,x,j,b,h,hx,hb,ha⟩ := strict_profiles q w
    (fun i => ∑ u ∈ active Q (t i), shortened Q n u) hlr (fun i => (ht i).2.2) hw hc hc'
  rw [demand_card] at hm
  refine ⟨m,x,t ∘ j,hm,h.first,h.last,hx,fun i _ => (ht _).1,by rw [← he];exact ha,?_,?_⟩
  · have eq (i) : ∑ u ∈ active Q (t i), charge Q u = ((q i).1.val:ℝ) := by
      change _ = ((paidAt Q (t i)).card:ℝ)
      rw [paidAt,← sum_boole]
      exact sum_congr rfl fun u _ => by cases e : (Q.rect u).free <;> simp [charge,e]
    rw [← he]
    simp only [Function.comp_apply,eq]
    refine Eq.trans (sum_congr rfl fun i hi => ?_) (h.account fun u => (u.val.1.val:ℝ))
    rw [hb i (mem_range.mp hi)]
  intro j' A s η δ Y v V u H hl' hr hη hd hs hline hbelow heq hflat
  obtain ⟨I,y,hI,hv,hcover,hmark⟩ := H
  let f := fun b : Demand n g => decide (j' ∈ b.2)
  have hf (i) : f (q i) = mark j' (t i) := by simp [f,q]
  have hbgt := demand_budget Q I y hlr v hI hv hcover t w (n := u)
    (fun i => f (q i)) (fun i => (ht i).2.2.le) he
    (fun i hi => hmark _ (ht i).1 ((hf i).symm.trans hi)) hc'.le
  have hbg := hbgt.trans (show _ ≤ ∑ i ∈ range u, if (V i).2 = (V (i+1)).2 then
      dist (V i) (V (i+1)) else 0 by
    refine sum_le_sum fun i hi => ?_
    split
    · rename_i e
      rw [ite_eq_left (hflat i (mem_range.mp hi) e),heq i (mem_range.mp hi)]
    split <;> positivity)
  obtain ⟨F,hF⟩ := h.run (observed_onto q) (fun i => (ht i).2.2) hc
    (fun i => f i.val) (w := V)
    (show V 0 = (l,(V 0).2) by rw [← hl'])
    (show V u = (r,(V u).2) by rw [← hr]) hbg hη hd hs
    (by rw [← hl']; exact hline 0 (by omega))
    (by rw [← hr]; exact hline u le_rfl)
    (hbelow 0 (by omega)) (hbelow u le_rfl)
  refine ⟨F,hF.weaken le_rfl ?_⟩
  rintro _ _ ⟨i,hi,hi',rfl,rfl⟩
  exact ⟨i,hi,by change f (b i).val = true; rw [← hb _ hi,hf];exact hi',rfl,rfl⟩

end
end SquareRootLimitPolyominoSitePerimeter.Regular
