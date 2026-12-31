/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.PaidPass

/-!
# Reduction to controlling the free rectangles

First trim and run the vertical construction, then repeat in the
other direction. The count remaining after the two passes only
depends on n and the initial number of free rectangles.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter
open Finset Num Regular
variable {a k n : ℕ}

theorem Packing.tally_flip (Q : Packing a k) (v f : Bool) :
    (flipPacking Q).tally v f = Q.tally (!v) f := by
  cases v <;> simp [tally,flipPacking,flipRect]

theorem Packing.tally_total (Q : Packing a k) :
    Q.tally true true + Q.tally false true + Q.tally true false + Q.tally false false = k := by
  simp only [tally_sum,← sum_add_distrib]
  calc
    _ = ∑ _ : Fin k, (1:ℕ) := by
      refine sum_congr rfl fun i _ => ?_
      cases (Q.rect i).vertical <;> cases (Q.rect i).free <;> simp
    _ = _ := by simp

/-- The number of free rectangles, in either orientation combined. -/
def Packing.freeCount (Q : Packing a k) := Q.tally true true + Q.tally false true

/-- Bound for paid rectangles in one direction, given a bound g on the free count. -/
def paidLimit (n g : ℕ) := (3*n+2+2*g)*((n+1)*n)

theorem paidLimit_mono {u v : ℕ} (e : u ≤ v) : paidLimit n u ≤ paidLimit n v :=
  Nat.mul_le_mul_right _ (by omega)

theorem Packing.paid_one (Q : Packing a k) (hQ : Q.cost ≤ 1) (hn : 0 < n) :
    ∃ (m : ℕ) (R : Packing a m), R.cost ≤ 1 ∧ Q.area ≤ R.area + 24/(n:ℝ) ∧
      R.tally true false ≤ paidLimit n Q.freeCount ∧
      R.freeCount ≤ Q.freeCount ∧ R.tally false false ≤ Q.tally false false := by
  obtain ⟨_,S,hS,ha,_,hf,hl⟩ := Q.trim_dir hQ (show 0 ≤ 10/(n:ℝ) by positivity)
  obtain ⟨m,R,hc,hb,hp,hg,he⟩ := S.paid_pass hS hn hl
  refine ⟨m,R,hc.trans_le hS,?_,hp.trans (paidLimit_mono
    ((hf true true).trans (Nat.le_add_right ..))),?_,he.trans_le (hf false false)⟩
  · linarith [show 24/(n:ℝ) = 2*(10/n) + 4/n by ring]
  · rw [freeCount,freeCount,hg,hg]
    exact Nat.add_le_add (hf ..) (hf ..)

theorem Packing.freeCount_flip (Q : Packing a k) :
    (flipPacking Q).freeCount = Q.freeCount := by
  simp [freeCount,tally_flip,add_comm]

theorem Packing.paid_reduction (Q : Packing a k) (hQ : Q.cost ≤ 1) (hn : 0 < n) :
    ∃ (m : ℕ) (R : Packing a m), R.cost ≤ 1 ∧ Q.area ≤ R.area + 48/(n:ℝ) ∧
      m ≤ Q.freeCount + 2*paidLimit n Q.freeCount := by
  obtain ⟨_,S,hS,ha,hp,hg,_⟩ := Q.paid_one hQ hn
  obtain ⟨m,R,hR,hb,hq,hh,he⟩ := (flipPacking S).paid_one (by rwa [cost_flip]) hn
  rw [area_flip] at hb
  rw [freeCount_flip] at hq hh
  rw [tally_flip] at he
  have h1 := hq.trans (paidLimit_mono hg)
  have h2 : R.tally false false ≤ paidLimit n Q.freeCount := he.trans hp
  have h3 := hh.trans hg
  refine ⟨m,R,hR,by linarith [show 48/(n:ℝ) = 24/n + 24/n by ring],?_⟩
  have e : R.freeCount + R.tally true false + R.tally false false = m := R.tally_total
  omega

/-- Intermediate allowance for free rectangles. -/
def freeLimit (n : ℕ) := 2 ^ (2 ^ (n ^ 25))

theorem free_room (hn : 1000 ≤ n) {g : ℕ} (hg : g ≤ freeLimit n) :
    g + 2 * paidLimit n g ≤ rectLimit n := by
  have hp : 0 < n := by omega
  let F := freeLimit n
  have hnF : n ≤ F := le_trans (by simpa using Nat.pow_le_pow_right hp (by decide : 1 ≤ 25))
    (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le : n^25 ≤ F)
  have hgF : g ≤ F := hg
  have h1 : n^25 + 2 ≤ n^30 := by
    have e : n^25*2 ≤ n^26 := by rw [pow_succ];exact Nat.mul_le_mul_left _ (by omega)
    have h := Nat.pow_le_pow_right hp (by decide : 26 ≤ 30)
    have h' := Nat.pow_le_pow_right hp (by decide : 1 ≤ 25)
    rw [pow_one] at h'
    omega
  have h2 : F^4 ≤ rectLimit n := by
    unfold F freeLimit rectLimit
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    rw [show (4:ℕ) = 2^2 by rfl,← pow_add]
    exact Nat.pow_le_pow_right (by decide) h1
  have h3 : paidLimit n g ≤ 6*F*((2*F)*F) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hnF)
  have h4 : F ≤ F^3 := by simpa using Nat.pow_le_pow_right (show 0 < F by omega) (by decide : 1 ≤ 3)
  calc
    _ ≤ 25*F^3 := by nlinarith
    _ ≤ F*F^3 := Nat.mul_le_mul_right _ (by omega)
    _ = F^4 := by ring
    _ ≤ _ := h2

theorem Packing.few_free (Q : Packing a k) (hQ : Q.cost ≤ 1) (hn : 1000 ≤ n)
    (hg : Q.freeCount ≤ freeLimit n) :
    Q.area ≤ continuumPackingSupBounded (complexity n) + 84/(n:ℝ) := by
  obtain ⟨m,R,hR,ha,hm⟩ := Q.paid_reduction hQ (show 0 < n by omega)
  have hb := R.few_rectangles hR hn (hm.trans (free_room hn hg))
  linarith [show 84/(n:ℝ) = 48/n+36/n by ring]

theorem error_of_few_free (hn : 1000 ≤ n)
    (hr : ∀ (a k : ℕ) (Q : Packing a k), Q.cost ≤ 1 →
      ∃ (b m : ℕ) (R : Packing b m), R.cost ≤ 1 ∧ R.freeCount ≤ freeLimit n ∧
        Q.area ≤ R.area + 916/(n:ℝ)) :
    continuumPackingSup - continuumPackingSupBounded (complexity n) ≤ 1000/(n:ℝ) := by
  rw [sub_le_iff_le_add]
  refine csSup_le suprema_well_defined.1.1 ?_
  rintro _ ⟨a,k,Q,hQ,rfl⟩
  obtain ⟨_,_,R,hR,hg,ha⟩ := hr a k Q hQ
  have hb := R.few_free hR hn hg
  linarith [show 1000/(n:ℝ) = 916/n+84/n by ring]

end SquareRootLimitPolyominoSitePerimeter
