/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.EncRect
public import SquareRootLimitPolyominoSitePerimeter.Square

/-!
# Feasible areas in the language of ordered rings

A valuation satisfying the body determines a packing. Conversely, store the
actual lengths and paid widths in the auxiliary variables. Existentially
quantifying the blocks then leaves precisely the feasible areas.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Enc
open QE
variable {u : ℕ → ℝ} {n k m : ℕ}

theorem holds_bodyF : (bodyF m n k).Holds u ↔
    3 ≤ n ∧ (ndF n).Holds u ∧ (csF n).Holds u ∧ (dsF n).Holds u ∧ (posF k).Holds u ∧
    (insF n k).Holds u ∧ (djF k).Holds u ∧ (freeF n k).Holds u ∧ (lenF n).Holds u ∧
    (widF k).Holds u ∧ (costF n k).Holds u ∧ (areaF m k).Holds u := by
  by_cases h : 3 ≤ n <;> simp [bodyF,h]

theorem read_body (h : (bodyF m n k).Holds u) :
    ∃ Q : Packing n k, Q.cost ≤ 1 ∧ Q.area = u (10*m) := by
  obtain ⟨hn,nd,cs,ds,pos,ins,dj,fr,le,wi,co,ar⟩ := holds_bodyF.mp h
  have hs : IsSimplePolygon (plg n u) :=
    ⟨hn,holds_ndF.mp nd,holds_csF.mp cs,holds_dsF.mp ds⟩
  obtain ⟨r,hr⟩ := holds_posF.mp pos
  let Q : Packing n k := ⟨_,r,hs,(holds_insF hs hr).mp ins,(holds_djF hr).mp dj,
    (holds_freeF hr).mp fr⟩
  refine ⟨Q, ?_, (holds_areaF hr).mp ar⟩
  have hl : polygonLength Q.polygon ≤ ∑ i : Fin n, u (10*i+8) :=
    Finset.sum_le_sum fun i _ => holds_lenF.mp le i
  have hw : Q.paidWidth ≤ ∑ i : Fin k, u (10*i+9) :=
    Finset.sum_le_sum fun i _ => (holds_widF hr).mp wi i
  unfold Packing.cost
  linarith [holds_costF.mp co]

/-- Fill the ten slots of each block, using zeros for absent entries. -/
noncomputable def write (Q : Packing n k) (a : ℕ) : ℝ :=
  let i := a / 10
  let j := a % 10
  if j = 0 then (if h : i < n then (Q.polygon ⟨i,h⟩).1 else 0)
  else if j = 1 then (if h : i < n then (Q.polygon ⟨i,h⟩).2 else 0)
  else if j = 8 then (if h : i < n then len Q.polygon ⟨i,h⟩ else 0)
  else if h : i < k then
    let r := Q.rect ⟨i,h⟩
    if j = 2 then r.x₀ else if j = 3 then r.x₁ else if j = 4 then r.y₀
    else if j = 5 then r.y₁ else if j = 6 then (if r.vertical then 1 else 0)
    else if j = 7 then (if r.free then 1 else 0)
    else if r.free then 0 else r.width
  else 0

theorem slot (Q : Packing n k) {i j : ℕ} (hi : i < m) (hj : j < 10) :
    Fm.cnsN (10*m) (write Q) u (10*i+j) = write Q (10*i+j) := ite_eq_left (by omega)

theorem write_polygon (Q : Packing n k) (hn : n ≤ m) :
    plg n (Fm.cnsN (10*m) (write Q) u) = Q.polygon ∧
    ∀ i : Fin n, Fm.cnsN (10*m) (write Q) u (10*i+8) = len Q.polygon i := by
  constructor
  · have he : ∀ i : Fin n, V (Fm.cnsN (10*m) (write Q) u) i = Q.polygon i := by
      intro i
      have hi := i.isLt.trans_le hn
      have h0 := slot (u := u) Q hi (j := 0) (by decide)
      simp only [add_zero] at h0
      rw [V,h0,slot Q hi (by decide)]
      simp [write, Nat.mul_add_div (by decide : 0 < 10),i.isLt]
    exact congrArg (fun v : Fin n → ℝ × ℝ => (⟨v⟩ : Polygon (ℝ × ℝ) n)) (funext he)
  · intro i
    rw [slot Q (i.isLt.trans_le hn) (by decide)]
    simp [write,Nat.mul_add_div (by decide : 0 < 10),i.isLt]

theorem write_rect (Q : Packing n k) (hk : k ≤ m) (i : Fin k) :
    Reads (Fm.cnsN (10*m) (write Q) u) i (Q.rect i) ∧
    Fm.cnsN (10*m) (write Q) u (10*i+9) = if (Q.rect i).free then 0 else (Q.rect i).width := by
  have hi := i.isLt.trans_le hk
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
    rw [slot Q hi (by decide)] <;>
    simp [write,Nat.mul_add_div (by decide : 0 < 10),i.isLt]

theorem write_body (Q : Packing n k) (hn : n ≤ m) (hk : k ≤ m) (hc : Q.cost ≤ 1)
    (ha : Q.area = u 0) : (bodyF m n k).Holds (Fm.cnsN (10*m) (write Q) u) := by
  obtain ⟨he,hl⟩ := write_polygon (u := u) Q hn
  have hr := fun i => (write_rect (u := u) Q hk i).1
  have hw := fun i => (write_rect (u := u) Q hk i).2
  have hs : IsSimplePolygon (plg n (Fm.cnsN (10*m) (write Q) u)) := he.symm ▸ Q.simple
  apply holds_bodyF.mpr
  refine ⟨hs.1,holds_ndF.mpr hs.2.1,holds_csF.mpr hs.2.2.1,holds_dsF.mpr hs.2.2.2,
    holds_posF.mpr ⟨_,hr⟩,(holds_insF hs hr).mpr ?_, (holds_djF hr).mpr Q.disjoint,
    (holds_freeF hr).mpr ?_,holds_lenF.mpr ?_,(holds_widF hr).mpr ?_,holds_costF.mpr ?_,
    (holds_areaF hr).mpr ?_⟩
  · rw [he]; exact Q.inside
  · rw [he]; exact Q.freeEnd
  · intro i; rw [he,hl]
  · intro i; rw [hw]
  · simp only [hl,hw]
    change 4 * polygonLength Q.polygon + Q.paidWidth ≤ 2
    unfold Packing.cost at hc
    linarith
  · simpa [Fm.cnsN,Packing.area] using ha

theorem holds_feasF : (feasF m).Holds u ↔ u 0 ∈ feasibleAreasBounded m := by
  rw [feasF,Fm.holds_exN]
  simp only [Fm.holds_disj,List.mem_flatMap,List.mem_map,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨w,_,⟨n,hn,k,hk,rfl⟩,h⟩
    obtain ⟨Q,hq,ha⟩ := read_body h
    exact ⟨n,k,Q,hn,hk,hq,by simpa [Fm.cnsN] using ha⟩
  · rintro ⟨n,k,Q,hn,hk,hc,ha⟩
    exact ⟨write Q,_,⟨n,hn,k,hk,rfl⟩,write_body Q hn hk hc ha⟩

theorem holds_ubF (hm : 4 ≤ m) :
    (ubF m).Holds u ↔ continuumPackingSupBounded m ≤ u 0 := by
  rw [ubF,Fm.holds_all]
  simp only [Fm.holds_imp,holds_feasF,Fm.holds_le,ev_varM,cns]
  have h := (suprema_well_defined.2 m hm).2
  exact ⟨fun H => h.2 (fun _ ha => H _ ha),fun H _ ha => (h.1 ha).trans H⟩

end SquareRootLimitPolyominoSitePerimeter.Enc
