/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Fence

/-!
# A local boundary change

A changed part is specified by its old time interval and its new
chain. The installation condition describes what can be assumed
about the final boundary near this part, allowing any number of
additional disjoint changes.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num
variable {a b k m n : ℕ} {Q : Packing a k} {P : Polygon (ℝ × ℝ) b}
    {γ : ℝ → ℝ × ℝ} {d e s t : ℝ} {v w : ℕ → ℝ × ℝ}

/-- Conditions on one directed replacement with extra time e. -/
structure Change (Q : Packing a k) (γ : ℝ → ℝ × ℝ) (s t d e : ℝ)
    (w : ℕ → ℝ × ℝ) (m : ℕ) : Prop where
  arc : Arc w m
  first : w 0 = γ s
  last : w m = γ t
  cost : time w m ≤ |t-s|+e
  moves : ∀ p, OnChain w m p → ∃ z ∈ γ '' uIcc s t, Move Q.polygon d z p
  box : ∃ l r u v : ℝ, max (r-l) (v-u) ≤ d ∧
    γ '' uIcc s t ⊆ Icc l r ×ˢ Icc u v ∧ ∀ p, OnChain w m p → p ∈ Icc l r ×ˢ Icc u v
  clear : ∀ i ∈ horizontal Q, ∀ p ∈ (Q.rect i).inner, ¬ OnChain w m p
  kept : ∀ i ∈ horizontal Q, ∀ p ∈ (Q.rect i).carrier, p ∈ γ '' uIcc s t → OnChain w m p

/-- The final polygon includes the changed chain, and any other new
point comes from outside the old part of the traversal. -/
structure Installed (K : Polygon (ℝ × ℝ) a) (P : Polygon (ℝ × ℝ) b)
    (d : ℝ) (U : Set (ℝ × ℝ)) (w : ℕ → ℝ × ℝ) (m : ℕ) : Prop where
  contains : ∀ p, OnChain w m p → p ∈ P.boundary ℝ
  other : ∀ p ∈ P.boundary ℝ, p ∈ K.boundary ℝ ∨ OnChain w m p ∨ ∃ z ∉ U, Move K d z p

theorem Change.back (h : Change Q γ s t d e w m) :
    ∃ f, Change Q γ t s d e f m ∧ ∀ p, OnChain f m p ↔ OnChain w m p := by
  obtain ⟨f,hf,h1,h2,h3,h4⟩ := h.arc.back
  refine ⟨f,⟨hf,h1.trans h.last,h2.trans h.first,by rw [h4,abs_sub_comm];exact h.cost,
    ?_,?_,fun i hi p hp he => h.clear i hi p hp ((h3 p).mp he),?_⟩,h3⟩
  · rw [uIcc_comm]; exact fun p hp => h.moves p ((h3 p).mp hp)
  · obtain ⟨l,r,u,v,hx,hy,hz⟩ := h.box
    rw [uIcc_comm]
    exact ⟨l,r,u,v,hx,hy,fun p hp => hz p ((h3 p).mp hp)⟩
  rw [uIcc_comm];exact fun i hi p hp he => (h3 p).mpr (h.kept i hi p hp he)

theorem Installed.congr {K : Polygon (ℝ × ℝ) a} {U : Set (ℝ × ℝ)}
    (h : Installed K P d U w m) (he : ∀ p, OnChain w m p ↔ OnChain v n p) :
    Installed K P d U v n :=
  ⟨fun p hp => h.contains p ((he p).mpr hp),fun p hp =>
    (h.other p hp).imp_right fun e => e.imp_left (he p).mp⟩

theorem Change.localChange (h : Change Q γ s t d e w m) (hv : Part γ s t v n)
    (hst : s ≤ t) : LocalChange d v n w m := by
  obtain ⟨l,r,u,z,hx,hy,hz⟩ := h.box
  rw [uIcc_of_le hst] at hy
  exact Or.inr ⟨hv.left.trans h.first.symm,hv.right.trans h.last.symm,
    l,r,u,z,hx,fun i hi => hy ((hv.image _).mp (hv.arc.vertex i hi)),
    fun i hi => hz _ (h.arc.vertex i hi)⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
