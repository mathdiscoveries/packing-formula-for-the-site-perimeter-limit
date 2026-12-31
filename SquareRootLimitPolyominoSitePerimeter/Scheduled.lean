/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Assemble

/-!
# Simultaneous changes indexed by groups

Each group has a local obligation on the final polygon. The
conditions for these obligations refer only to the original
arc and the new chain for that group.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num
variable {a g k : ℕ} {Q : Packing a k} {γ : ℝ → ℝ × ℝ}
    {s t : Fin g → ℝ} {d e : ℝ}

theorem scheduled (h : Timed Q.polygon γ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hs : Schedule (polygonLength Q.polygon) s t)
    (hc : (2*(g:ℝ)+1)*e ≤ 5*d)
    (goal : Fin g → (b : ℕ) → Polygon (ℝ × ℝ) b → Prop)
    (ha : ∀ j, ∃ M w, Change Q γ (s j) (t j) d e w M ∧
      ∀ b P, Installed Q.polygon P d (γ '' Icc (s j) (t j)) w M → goal j b P) :
    ∃ b P, Revision Q P d ∧ ∀ j, goal j b P := by
  rcases Nat.eq_zero_or_pos g with rfl|hg
  · exact ⟨_,Q.polygon,⟨Q.simple,by linarith,fun _ hp => Or.inl hp,
      fun _ _ hi _ => hi,fun i _ p hp h => Round.avoid_inner Q i h hp,
      fun _ _ _ _ hp => hp⟩,fun j => j.elim0⟩
  obtain ⟨_ | m,x,κ,D,hm,hu,hx,hκ⟩ := hs.mesh hg
  · omega
  have tr (i : Fin g) : traceAt γ x (κ i) = γ '' Icc (s i) (t i) := by
    rw [traceAt,(hκ i).2.1,(hκ i).2.2]
  have inj : Function.Injective κ := by
    intro i j he
    by_contra hne
    have e := (hκ i).2.1.symm.trans ((congrArg x he).trans (hκ j).2.1)
    exact disjoint_left.mp (hs.sep i j hne) (left_mem_Icc.mpr (hs.strict i).le)
      (by rw [e];exact left_mem_Icc.mpr (hs.strict j).le)
  have cost : ((m:ℝ)+1)*e ≤ 5*d :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hu : (m:ℝ)+1 ≤ 2*g+1) he).trans hc
  let G := fun i b (P : Polygon (ℝ × ℝ) b) => ∀ j, κ j = i → goal j b P
  have sep : ∀ i j, i ≠ j → i ≤ m → j ≤ m → i ∈ Set.range κ → j ∈ Set.range κ →
      Disjoint (traceAt γ x i) (traceAt γ x j) := by
    rintro _ _ hne _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    rw [tr,tr]
    apply disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,ev⟩
    have openTime (i) (t') (ht : t' ∈ Icc (s i) (t i)) :
        t' ∈ Ioo 0 (polygonLength Q.polygon) :=
      ⟨(hs.start i).trans_le ht.1,ht.2.trans_lt (hs.stop i)⟩
    have eu := h.inj (openTime j v hv) (openTime i u hu) ev
    exact disjoint_left.mp (hs.sep i j (fun e => hne (congrArg κ e))) hu (eu ▸ hv)
  have steps : ∀ i ≤ m, i ∈ Set.range κ → ∃ M w, Change Q γ (x i) (x (i+1)) d e w M ∧
      ∀ b P, Installed Q.polygon P d (traceAt γ x i) w M → G i b P := by
    rintro _ _ ⟨j,rfl⟩
    rw [(hκ j).2.1,(hκ j).2.2,tr]
    obtain ⟨M,w,hw,hg⟩ := ha j
    exact ⟨M,w,hw,fun b P hp i he => (inj he).symm ▸ hg b P hp⟩
  obtain ⟨b,P,hP,hg⟩ := assemble h hx (by omega) he cost (· ∈ Set.range κ) sep G steps
  exact ⟨b,P,hP,fun j => hg _ (Nat.le_of_lt_succ (hκ j).1) ⟨j,rfl⟩ j rfl⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
