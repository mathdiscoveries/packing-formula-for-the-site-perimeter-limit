/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Exceptions

/-!
# Covering the surviving free ends

Every available end on a nonexceptional line lies in an open
regular window. Its group has sufficient span and the line lies
strictly between the selected extreme contacts.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular.WindowData
open Set
variable {a k n p : ℕ} {Q : Packing a k} {γ : ℝ → ℝ × ℝ}
    (W : WindowData Q γ n p) {z t : ℝ}

theorem locate_window (hz : W.outside z) (ht : t ∈ Icc 0 (polygonLength Q.polygon))
    (he : (γ t).1 = z) : ∃ j, W.usable j ∧ t ∈ window j ∧ t < polygonLength Q.polygon := by
  have hp : (0:ℝ) < p := by have := W.sc.ppos;positivity
  have hl : polygonLength Q.polygon < 1 := by
    have h := W.cost
    unfold Packing.cost at h
    linarith [Q.paidWidth_nonneg]
  have hne (j : Fin p) : z ≠ (γ (start j)).1 :=
    sub_ne_zero.mp (abs_pos.mp (hz (.inl j)))
  have hlt : t < polygonLength Q.polygon := by
    refine ht.2.lt_of_ne ?_
    intro e
    apply hne ⟨0,W.sc.ppos⟩
    rw [← he,e,W.timed.loop];simp [start]
  have hpos := mul_nonneg ht.1 hp.le
  have h1 : ⌊t*p⌋₊ < p := (Nat.floor_lt hpos).mpr
    (mul_lt_of_lt_one_left hp (ht.2.trans_lt hl))
  let j : Fin p := ⟨_,h1⟩
  have hstart : start j ≤ t := (div_le_iff₀ hp).mpr (Nat.floor_le hpos)
  have hw : t ∈ window j := by
    refine ⟨hstart.lt_of_ne (fun e => hne j (he.symm.trans (congrArg (fun u => (γ u).1) e.symm))),?_⟩
    unfold start duration
    rw [← add_div];exact (lt_div_iff₀ hp).mpr (Nat.lt_floor_add_one _)
  refine ⟨j,⟨?_,?_⟩,hw,hlt⟩
  · intro hb
    have h : duration p < |z-(γ (start j)).1| := hz (.inr (.inl ⟨_,hb⟩))
    rw [← he] at h
    exact h.not_ge (W.from_start hw).1
  intro c hc
  have h : 2*duration p < |z-c| := hz (.inr (.inr (.inl ⟨_,hc⟩)))
  have h2 := (W.from_start hw).1
  rw [he] at h2
  linarith [abs_sub_le z (γ (start j)).1 c,abs_sub_comm c (γ (start j)).1]

theorem cover (hz : W.outside z) (i : Fin k) (hi : i ∈ active Q z)
    (hf : (Q.rect i).free) :
    ∃ j, W.live j ∧ ∀ G, W.Selected j G → G.uses i z := by
  obtain ⟨hv,hx⟩ := (Finset.mem_filter.mp hi).2
  have hp := Q.freeEnd i hf
  rw [MarkedRectangle.HasEndIn,ite_eq_left hv] at hp
  obtain ⟨o,ho⟩ : ∃ o, Port Q o i := by
    rcases hp with e|e
    · exact ⟨false,hv,Or.inl rfl,e⟩
    exact ⟨true,hv,Or.inr rfl,e⟩
  have hb : (z,endOf o (Q.rect i)) ∈ Q.polygon.boundary ℝ :=
    ho.2.2 ⟨Ioo_subset_Icc_self hx,rfl⟩
  rw [← W.timed.image] at hb
  obtain ⟨t,ht,he⟩ := hb
  have ex : (γ t).1 = z := congrArg Prod.fst he
  have ey : (γ t).2 = endOf o (Q.rect i) := congrArg Prod.snd he
  obtain ⟨j,hj,hw,hlt⟩ := W.locate_window hz ht ex
  have hpool : z ∈ W.pool (j,o) := by
    refine ⟨⟨t,⟨hw,hlt,i,by rwa [ex],ho,ey⟩,ex⟩,fun _ => ?_⟩
    have hs : W.pool (j,false) = positions Q γ j false := by ext;simp [pool]
    rw [← hs]
    exact W.far hz _
  have hfar := W.far hz (j,o)
  exact ⟨_,W.live_of_away hj hpool hfar,fun _ h => h.use hpool hfar hi ho hw ey⟩

end SquareRootLimitPolyominoSitePerimeter.Regular.WindowData
