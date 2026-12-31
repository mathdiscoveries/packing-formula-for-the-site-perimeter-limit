/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Dock

/-!
# Reduction to free contacts on a prescribed transverse mesh

Use the same set of columns for all groups. Once a polygon supplies
a suitable terminal portion at every sampled free contact, the
horizontal trimming and the vertical middle portions complete the
packing.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {a b k n g m : ℕ} {Q : Packing a k} {P : Polygon (ℝ × ℝ) b}
  {D : Finset ℝ} {x : ℕ → ℝ} {l r : ℝ}

/-- Each sampled free end has been assigned a place on the new boundary. -/
def Survey.contacts (B : Survey Q n g m x) (P : Polygon (ℝ × ℝ) b) : Prop :=
  ∀ i : Fin m, B.good i → ∀ j < (B.data i).m, ∀ u ∈ active Q ((B.data i).z j),
    (Q.rect u).free → Dock Q P (1/n) ((B.data i).x j) ((B.data i).x (j+1)) u

theorem Survey.result (B : Survey Q n g m x)
    (hn : 1000 ≤ n) (hQ : Q.cost ≤ 1) (hl : ∀ i, 10/(n:ℝ) ≤ (Q.rect i).long)
    (hg : g ≤ 2^(n^24)) (hm : m ≤ 2^(n^24))
    (h : Mesh D l r m x) (hb : ∀ i, l ≤ (Q.rect i).x₀ ∧ (Q.rect i).x₁ ≤ r)
    (hc : Controls Q.polygon D (1/n)) (hd : ∀ i < m, x (i+1)-x i ≤ 1/(n:ℝ))
    (hloss : (∑ i : Fin m, if B.good i then 0 else x (i.val+1)-x i) ≤ 387/(n:ℝ))
    (hp : Revision Q P (1/n)) (hf : B.contacts P) :
    ∃ (j : ℕ) (R : Packing b j), R.cost ≤ 1 + 10 / (n:ℝ) ∧
      2 * R.countDir true ≤ rectLimit n ∧ R.countDir false ≤ Q.countDir false ∧
      Q.area ≤ R.area + 400 / (n:ℝ) := by
  have h₀ : (0:ℝ) < 1/n := by positivity
  have hl' (i) : 5*(1/(n:ℝ)) < (Q.rect i).long := by
    linarith [hl i,show 10/(n:ℝ) = 10*(1/n) by ring]
  obtain ⟨S,hS⟩ := hp.hold h₀.le (fun i => by linarith [hl' i])
  have hbnd := hp.cost
  rw [show 5*(1/(n:ℝ)) = 5/n by ring] at hbnd
  refine B.columns.estimate hn hQ hl hp.simple hbnd hS ?_ (B.capacity hn hg hm) (B.width h hb) (B.area h hb hQ hl hloss)
  intro i
  let j : B.Index := i.1
  obtain ⟨e1,e2⟩ := B.bounds j
  rw [show 4/(n:ℝ) = 4*(1/n) by ring]
  refine hp.copyAt hS h₀.le hc (h.clear _ j.1.isLt) (hd _ j.1.isLt) B.columns i
    ((B.data j.1).source _ j.2.isLt) e1 e2 (hl' _) ?_
  have he := i.2.property
  change i.2.val ∈ (if B.good j.1 then active Q ((B.data j.1).z j.2) else ∅) at he
  split at he
  · rename_i e
    exact hf j.1 e _ j.2.isLt _ he
  exact False.elim (notMem_empty _ he)

end SquareRootLimitPolyominoSitePerimeter.Regular
