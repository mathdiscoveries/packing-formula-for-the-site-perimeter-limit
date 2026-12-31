/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.TimeCycle

/-!
# Simultaneous installation on a time mesh

For each marked step install one local change. Leave the original
chain on the other steps. The resulting polygon satisfies all
the local installation conditions, and its length budget uses
one allowance per mesh step.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round
variable {a k m : ℕ} {Q : Packing a k} {γ : ℝ → ℝ × ℝ}
    {x : ℕ → ℝ} {D : Finset ℝ} {d e : ℝ}

theorem assemble (h : Timed Q.polygon γ)
    (hx : Mesh D 0 (polygonLength Q.polygon) (m+1) x)
    (hm : 2 ≤ m) (he : 0 ≤ e) (hc : ((m:ℝ)+1)*e ≤ 5*d)
    (changed : ℕ → Prop)
    (hd : ∀ i j, i ≠ j → i ≤ m → j ≤ m → changed i → changed j →
      Disjoint (traceAt γ x i) (traceAt γ x j))
    (goal : ℕ → (b : ℕ) → Polygon (ℝ × ℝ) b → Prop)
    (ha : ∀ i ≤ m, changed i → ∃ M w, Change Q γ (x i) (x (i+1)) d e w M ∧
      ∀ b P, Installed Q.polygon P d (traceAt γ x i) w M → goal i b P) :
    ∃ b P, Revision Q P d ∧ ∀ i ≤ m, changed i → goal i b P := by
  classical
  obtain ⟨N,v,hv,K,hK,hbd,hb,hwind⟩ := original_parts h hx hm
  have chooseStep (i) (hi : i ≤ m) : ∃ M w, (¬changed i → M = N i ∧ w = v i) ∧
      (changed i → Change Q γ (x i) (x (i+1)) d e w M ∧
      ∀ b P, Installed Q.polygon P d (traceAt γ x i) w M → goal i b P) := by
    by_cases hh : changed i
    · obtain ⟨M,w,hs⟩ := ha i hi hh
      exact ⟨M,w,fun h => False.elim (h hh),fun _ => hs⟩
    exact ⟨N i,v i,fun _ => ⟨rfl,rfl⟩,fun h => False.elim (hh h)⟩
  choose! M w hw using chooseStep
  have inc (i) (hi : i ≤ m) := hx.inc _ _ i.lt_succ_self (Nat.succ_le_succ hi)
  have prop (i) (hi : i ≤ m) :
      Arc (w i) (M i) ∧ w i 0 = γ (x i) ∧ w i (M i) = γ (x (i+1)) ∧
      time (w i) (M i) ≤ x (i+1)-x i+e ∧ LocalChange d (v i) (N i) (w i) (M i) := by
    by_cases hh : changed i
    · have h' := ((hw i hi).2 hh).1
      exact ⟨h'.arc,h'.first,h'.last,by rw [← abs_of_pos (sub_pos.mpr (inc _ hi))];exact h'.cost,
        h'.localChange (hv i hi) (inc i hi).le⟩
    obtain ⟨h1,h2⟩ := (hw i hi).1 hh
    rw [h1,h2]
    have hv' := hv i hi
    exact ⟨hv'.arc,hv'.left,hv'.right,hv'.length.trans (le_add_of_nonneg_right he),Or.inl ⟨rfl,rfl⟩⟩
  have orig (i) (hi : i ≤ m) : traceAt γ x i ⊆ Q.polygon.boundary ℝ :=
    fun p hp => (trace_boundary h hx p).mpr ⟨i,hi,hp⟩
  have same (i) (hi : i ≤ m) (hh : ¬changed i) (p) :
      OnChain (w i) (M i) p ↔ p ∈ traceAt γ x i := by
    obtain ⟨h1,h2⟩ := (hw i hi).1 hh
    rw [h1,h2];exact (hv i hi).image _
  have move (i) (hi : i ≤ m) (hh : changed i) (p) (hp : OnChain (w i) (M i) p) :
      ∃ z ∈ traceAt γ x i, Move Q.polygon d z p := by
    have he := ((hw i hi).2 hh).1.moves _ hp
    rw [uIcc_of_lt (inc i hi)] at he
    exact he
  have harc := fun i hi => (prop i hi).1
  obtain ⟨P,hP,hb',hl,hw'⟩ := simultaneous w M (γ ∘ x) (traceAt γ x) changed (by omega : 0 < m)
    (steps_count hm harc) harc (by simp [hx.last,hx.first,h.loop]) (fun i hi => (prop i hi).2.1)
    (fun i hi => (prop i hi).2.2.1) orig (fun _ _ => trace_cycle h hx)
    (fun i j hij hj => hd i j hij.ne (hij.le.trans hj) hj)
    (fun i hi hh p => (same i hi hh p).mp) move
  have cost : polygonLength P ≤ polygonLength Q.polygon + 5*d := by
    rw [hl]
    refine (Finset.sum_le_sum fun i hi => (prop i (Nat.le_of_lt_succ
      (Finset.mem_range.mp hi))).2.2.2.1).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_range_sub,hx.first,hx.last,sub_zero,
      Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ]
    exact add_le_add le_rfl hc
  refine ⟨_,P,⟨hP,cost,?_,?_,?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨i,hi,he⟩ := (hb' p).mp hp
    by_cases hh : changed i
    · obtain ⟨z,_,hz⟩ := move i hi hh _ he
      exact Or.inr ⟨z,hz⟩
    exact Or.inl (orig i hi ((same i hi hh p).mp he))
  · intro R hR hin hoff
    apply retain v w N M hK hP hb hb' hwind hw' (fun i hi => (prop i hi).2.2.2.2) R hR _ hoff
    rw [polygonDisk,hbd];exact hin
  · intro j hj p hp he
    obtain ⟨i,hi,hi'⟩ := (hb' _).mp he
    by_cases hh : changed i
    · exact ((hw i hi).2 hh).1.clear _ hj _ hp hi'
    exact avoid_inner Q j (orig i hi ((same i hi hh p).mp hi')) hp
  · intro j hj p hp he
    obtain ⟨i,hi,hi'⟩ := (trace_boundary h hx p).mp he
    refine (hb' _).mpr ⟨i,hi,?_⟩
    by_cases hh : changed i
    · apply ((hw i hi).2 hh).1.kept _ hj _ hp
      rw [uIcc_of_lt (inc _ hi)];exact hi'
    exact (same i hi hh p).mpr hi'
  intro i hi hh
  apply ((hw i hi).2 hh).2
  refine ⟨fun p hp => (hb' p).mpr ⟨i,hi,hp⟩,?_⟩
  intro p hp
  obtain ⟨j,hj,hj'⟩ := (hb' _).mp hp
  by_cases hne : i = j
  · subst j;exact Or.inr (Or.inl hj')
  by_cases hc : changed j
  · obtain ⟨z,hz,he⟩ := move j hj hc _ hj'
    exact Or.inr (Or.inr ⟨z,fun e => disjoint_left.mp (hd i j hne hi hj hh hc) e hz,he⟩)
  exact Or.inl (orig j hj ((same j hj hc p).mp hj'))

end SquareRootLimitPolyominoSitePerimeter.Regular
