/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.GroupSchedule

/-!
# The error estimate from a covering by contact groups

Use one transverse mesh for the entire family. A strip survives
when every active free end has a group at every interior abscissa.
Otherwise an exceptional interval meets that strip.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
variable {a k n p g : ℕ} {Q : Packing a k} {γ : ℝ → ℝ × ℝ} {η : ℝ}

theorem group_estimate {ι : Type} [Fintype ι] (hn : 1000 ≤ n)
    (hQ : Q.cost ≤ 1) (hl : ∀ i, 10/(n:ℝ) ≤ (Q.rect i).long)
    (h : Timed Q.polygon γ) (hp : n^10 ≤ p) (hp' : p ≤ 2^(n^20))
    (G : Fin g → PortGroup Q γ (1/n) η (pitch p)) (hg : g ≤ 2*p)
    (hs : ∀ i j, i ≠ j → Disjoint (Set.uIcc (G i).s (G i).t) (Set.uIcc (G j).s (G j).t))
    (he : 0 < η) (hc : (2*(g:ℝ)+1)*(60*η) ≤ 5*(1/n))
    (u v : ι → ℝ) (hu : ∀ j, u j ≤ v j)
    (hv : (∑ j, (v j-u j+2*pitch p)) ≤ 387/(n:ℝ))
    (hcover : ∀ z, ∀ i ∈ active Q z, (Q.rect i).free →
      (∃ j, (G j).uses i z) ∨ ∃ j, z ∈ Set.Icc (u j) (v j)) :
    ∃ (b j : ℕ) (R : Packing b j), R.cost ≤ 1 + 10 / (n:ℝ) ∧
      2 * R.countDir true ≤ rectLimit n ∧ R.countDir false ≤ Q.countDir false ∧
      Q.area ≤ R.area + 400 / (n:ℝ) := by
  classical
  have hn' : 0 < n := by omega
  have hnp : n ≤ p := (show n ≤ n^10 by simpa using Nat.pow_le_pow_right hn' (by decide : 1 ≤ 10)).trans hp
  have hpp : 0 < p := by omega
  have hdp : 0 < pitch p := by unfold pitch;positivity
  obtain ⟨E,hE,hcE⟩ := packing_cuts Q hQ hn'
  let A := univ.image fun i => (γ (G i).s).1
  let B := univ.image fun i => (γ (G i).t).1
  let F := E ∪ (A ∪ B)
  have hA : A.card ≤ g := card_image_le.trans (by simp)
  have hB : B.card ≤ g := card_image_le.trans (by simp)
  have hF : F.card ≤ 6*p := (card_union_le ..).trans
    ((Nat.add_le_add_left (card_union_le A B) _).trans (by omega))
  obtain ⟨D,l,r,m,x,hD,hb,hC,hm,hw,hsize⟩ :=
    survey_grid Q hQ hn hp hp' F hF (hcE.mono subset_union_left)
  let ok := fun i : Fin m => ∀ z ∈ Set.Ioo (x i) (x (i.val+1)), ∀ w ∈ active Q z,
    (Q.rect w).free → ∃ j, (G j).uses w z
  let good := fun i => decide (ok i)
  let mark := fun i j z => decide (good i ∧ ∃ w, (G j).uses w z)
  obtain ⟨T,ht,ht'⟩ := survey Q hn hQ hl (fun i hi => hm.inc _ _ i.lt_succ_self hi) good mark
  have loss : (∑ i : Fin m, if T.good i then 0 else x (i.val+1)-x i) ≤ 387/(n:ℝ) := by
    apply le_trans _ hv
    apply hm.skip hw hdp u v hu
    intro i hi
    rw [ht] at hi
    have hbad : ¬ ok i := fun hi' => by simp [good,hi'] at hi
    unfold ok at hbad
    push Not at hbad
    obtain ⟨z,hz,w,h1,h2,h3⟩ := hbad
    obtain ⟨j,hj⟩ := (hcover z w h1 h2).resolve_left (by simpa using h3)
    exact ⟨j,hz.1.trans_le hj.2,hj.1.trans_lt hz.2⟩
  have coords (j) : (γ (G j).s).1 ∈ D ∧ (γ (G j).t).1 ∈ D :=
    ⟨hD (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))),
      hD (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j))))⟩
  have records (j) : (G j).records T j := by
    intro i z _
    rw [ht,ht'];simp [mark]
  have serve : ∀ i : Fin m, T.good i → ok i := by
    intro i hi;rw [ht] at hi;exact of_decide_eq_true hi
  by_cases h0 : m = 0
  · subst m
    have hg' : g = 0 := by
      by_contra! hne
      let j : Fin g := ⟨0,by omega⟩
      obtain ⟨i,hi,_⟩ := (G j).ends _ (Set.mem_insert ..)
      have h1 := (mem_filter.mp hi).2.2
      linarith [hm.first,hm.last,h1.1,h1.2,(hb i).1,(hb i).2]
    subst g
    have hP : Revision Q Q.polygon (1/n) := ⟨Q.simple,le_add_of_nonneg_right (by positivity),
      fun _ hp => Or.inl hp,fun _ _ hi _ => hi,fun i _ p hp h => Round.avoid_inner Q i h hp,
      fun _ _ _ _ hp => hp⟩
    exact ⟨a,T.result hn hQ hl (Nat.zero_le _) hsize hm hb hC (fun i hi => by omega) loss
      hP (fun i => i.elim0)⟩
  have hlr := hm.first.ge.trans_lt ((hm.inc 0 m (by omega) le_rfl).trans_eq hm.last)
  obtain ⟨b,P,hP,hf⟩ := grouped h G T hm hw hlr hb hs he hc coords records serve
  have hh : g ≤ 2^(n^24) := (show g ≤ p^4 by
    have := Nat.pow_le_pow_right hpp (by decide : 2 ≤ 4)
    nlinarith).trans (scale_room hn hp')
  have hd : pitch p ≤ 1/(n:ℝ) := one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (show n ≤ p^2 by nlinarith))
  exact ⟨b,T.result hn hQ hl hh hsize hm hb hC (fun i hi => (hw i hi).trans hd) loss hP hf⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
