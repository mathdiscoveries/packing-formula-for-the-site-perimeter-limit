/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.SnapPort

/-!
# Unit strips in the sampled polygon

Trim two integer columns on each transverse side after taking ceilings.
Retain the entire longitudinal range, including the chosen free end.
When both original side lengths exceed six, this loses at most five
times their sum in area, and the paid widths cannot increase.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Round
open Num Set

/-- Width left for unit columns. -/
noncomputable def count (a b : ℝ) := (⌈b⌉ - ⌈a⌉ - 4).toNat

theorem count_bounds {a b : ℝ} (h : a + 6 < b) :
    b-a-5 ≤ (count a b : ℝ) ∧ (count a b : ℝ) ≤ b-a := by
  have he : (4 : ℤ) ≤ ⌈b⌉ - ⌈a⌉ := by
    have : (4 : ℝ) ≤ (↑⌈b⌉ : ℝ) - ↑⌈a⌉ := by linarith [Int.le_ceil b,Int.ceil_lt_add_one a]
    exact_mod_cast this
  unfold count
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  constructor <;> linarith [Int.le_ceil a,Int.le_ceil b,Int.ceil_lt_add_one a,Int.ceil_lt_add_one b]

/-- Transverse coordinate of a column. -/
noncomputable def pos (a b : ℝ) (t : Fin (count a b)) : ℤ := ⌈a⌉ + 2 + t

theorem pos_bounds {a b : ℝ} (t : Fin (count a b)) :
    a+1 < (pos a b t : ℝ) ∧ (pos a b t : ℝ)+1 < b := by
  have ht := t.isLt
  unfold count at ht
  have hi : pos a b t + 2 < ⌈b⌉ := by unfold pos; omega
  have hu := Int.lt_ceil.mp hi
  push_cast at hu
  refine ⟨?_,by linarith⟩
  unfold pos; push_cast
  linarith [Int.le_ceil a,Nat.cast_nonneg (α := ℝ) t.val]

theorem pos_inj {a b : ℝ} : Function.Injective (pos a b) := by
  intro t u h
  simp [pos] at h
  exact Fin.ext h

theorem safe_disjoint {r s : MarkedRectangle} (hd : Disjoint r.inner s.inner)
    {i j : ℤ} (hr : Safe r i j) (hs : Safe s i j) : False := by
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hr.2.1 hs.2.1)
  obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hr.2.2.2.1 hs.2.2.2.1)
  exact (show ∀ ⦃z : ℝ × ℝ⦄, z ∈ r.inner → z ∈ s.inner → False from Set.disjoint_left.mp hd) (z := (x,y))
    ⟨⟨hr.1.trans_lt hx,(lt_min_iff.mp hx').1⟩,⟨hr.2.2.1.trans_lt hy,(lt_min_iff.mp hy').1⟩⟩
    ⟨⟨hs.1.trans_lt hx,(lt_min_iff.mp hx').2⟩,⟨hs.2.2.1.trans_lt hy,(lt_min_iff.mp hy').2⟩⟩

theorem retained_area {a b c d : ℝ} (h : a + 6 < b) (g : c + 6 < d) :
    (b-a)*(d-c) - 5*((b-a)+(d-c)) ≤ (count a b : ℝ) * ((↑⌈d⌉ : ℝ) - ↑⌈c⌉) := by
  have hu : d-c-1 ≤ (↑⌈d⌉ : ℝ) - ↑⌈c⌉ := by linarith [Int.le_ceil d, Int.ceil_lt_add_one c]
  exact le_trans (by nlinarith : _ ≤ (b-a-5)*(d-c-1))
    (mul_le_mul (count_bounds h).1 hu (by linarith) (by positivity))

def unitV (i l u : ℤ) (h : l < u) (high : Bool) : UnitRect where
  r := ⟨i,i+1,l,u,by omega,h,true,false⟩
  base := if high then (i,u-1,.N) else (i,l,.S)
  width_eq := by simp [LatRect.toMarked,MarkedRectangle.width]
  base_mem := by cases high <;> simp [LatRect.HasSquare] <;> omega
  freeEnd := by
    intro R he
    cases high
    · left
      intro x hx hx'
      have : x = i := by change i ≤ x at hx; change x < i+1 at hx'; omega
      subst x
      exact he
    · right
      intro x hx hx'
      have : x = i := by change i ≤ x at hx; change x < i+1 at hx'; omega
      subst x
      simpa [Tri.across] using he

/-- Steps covering the inner part of each flat segment. -/
structure Ports {n : ℕ} (K : Polygon (ℝ × ℝ) n) (v : ℕ → ℝ × ℝ) (m : ℕ) : Prop where
  flatV : ∀ {i : ℤ} {y : ℝ}, (∀ x : ℝ, |x-i| ≤ 2 → (x,y) ∈ K.boundary ℝ) →
    ∃ j < m, snap (v j) + snap (v (j+1)) = (2*i+1,2*⌈y⌉)
  flatH : ∀ {i : ℤ} {y : ℝ}, (∀ x : ℝ, |x-i| ≤ 2 → (y,x) ∈ K.boundary ℝ) →
    ∃ j < m, snap (v j) + snap (v (j+1)) = (2*⌈y⌉,2*i+1)

theorem Samples.ports {n m : ℕ} {K : Polygon (ℝ × ℝ) n} {v : ℕ → ℝ × ℝ}
    (h : Samples K v m) : Ports K v m := by
  constructor
  · intro i y hb
    exact h.flatV (show (i:ℝ) < i+1 by linarith) fun x hx hx' => hb x (by rw [abs_le];constructor <;> linarith)
  · intro i y hb
    exact h.flatH (show (i:ℝ) < i+1 by linarith) fun x hx hx' => hb x (by rw [abs_le];constructor <;> linarith)

theorem pos_margin {a b : ℝ} (t : Fin (count a b)) {x : ℝ} (hx : |x-pos a b t| ≤ 2) :
    a ≤ x ∧ x ≤ b := by
  have ht := t.isLt
  unfold count at ht
  have hi : pos a b t + 2 < ⌈b⌉ := by unfold pos; omega
  have hu := Int.lt_ceil.mp hi
  push_cast at hu
  rw [abs_le] at hx
  refine ⟨?_,by linarith⟩
  unfold pos at hx; push_cast at hx
  linarith [Int.le_ceil a,Nat.cast_nonneg (α := ℝ) t.val]

theorem sliceV {n m : ℕ} {K : Polygon (ℝ × ℝ) n} {v : ℕ → ℝ × ℝ} (h : Ports K v m)
    (r : MarkedRectangle) (hx : r.x₀+6 < r.x₁) (hy : r.y₀+6 < r.y₁)
    (hf : r.free = true → r.HasEndIn (K.boundary ℝ)) (hv : r.vertical = true) :
    ∃ f : Fin (count r.x₀ r.x₁) → UnitRect,
      (∀ t i j, (f t).r.HasSquare i j → Safe r i j) ∧
      (∀ t u i j, (f t).r.HasSquare i j → (f u).r.HasSquare i j → t = u) ∧
      (∀ t, r.free = true → ∃ l < m, OnBase (snap (v l)) (snap (v (l+1))) (f t).base) ∧
      r.area - 5*((r.x₁-r.x₀)+(r.y₁-r.y₀)) ≤ ∑ t, (f t).r.toMarked.area := by
  classical
  have hl : ⌈r.y₀⌉ < ⌈r.y₁⌉ := Int.lt_ceil.mpr (by linarith [Int.ceil_lt_add_one r.y₀])
  let E := fun y => ∀ x, r.x₀ ≤ x → x ≤ r.x₁ → (x,y) ∈ K.boundary ℝ
  have he : r.free = true → E r.y₀ ∨ E r.y₁ := by
    intro e
    have := hf e
    simp only [MarkedRectangle.HasEndIn,hv,ite_true] at this
    exact this.imp (fun g x hx hx' => g ⟨⟨hx,hx'⟩,rfl⟩) (fun g x hx hx' => g ⟨⟨hx,hx'⟩,rfl⟩)
  let high := decide (¬ E r.y₀)
  let f := fun t => unitV (pos r.x₀ r.x₁ t) _ _ hl high
  have hs : ∀ t i j, (f t).r.HasSquare i j → i = pos r.x₀ r.x₁ t ∧ r.y₀ ≤ j ∧ (j : ℝ) < r.y₁ := by
    intro t i j hij
    simp only [f,unitV,LatRect.HasSquare] at hij
    exact ⟨by omega,Int.ceil_le.mp (by omega),Int.lt_ceil.mp (by omega)⟩
  refine ⟨f,?_,?_,?_,?_⟩
  · intro t i j hij
    obtain ⟨rfl,h1,h2⟩ := hs t i j hij
    obtain ⟨ht,ht'⟩ := pos_bounds t
    exact ⟨by linarith,by linarith,h1,h2,by linarith,by linarith,Or.inl ⟨ht,ht'⟩⟩
  · intro t u i j ht hu
    exact pos_inj ((hs _ _ _ ht).1.symm.trans (hs _ _ _ hu).1)
  · intro t ht
    have get := fun y (e : E y) => h.flatV (i := pos r.x₀ r.x₁ t) (y := y)
      (fun x hx => e x (pos_margin t hx).1 (pos_margin t hx).2)
    by_cases e : E r.y₀
    · obtain ⟨l,hl',e'⟩ := get _ e
      exact ⟨l,hl',by simpa [OnBase,f,unitV,high,e,baseSum] using e'⟩
    · obtain ⟨l,hl',e'⟩ := get _ ((he ht).resolve_left e)
      refine ⟨l,hl',?_⟩
      simp [OnBase,f,unitV,high,e,baseSum,e'];
      ring
  · simp only [f,unitV,LatRect.toMarked,MarkedRectangle.area,Int.cast_add,Int.cast_one,
      add_sub_cancel_left,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact retained_area hx hy

def unitH (i l u : ℤ) (h : l < u) (high : Bool) : UnitRect where
  r := ⟨l,u,i,i+1,h,by omega,false,false⟩
  base := if high then (u-1,i,.E) else (l,i,.W)
  width_eq := by simp [LatRect.toMarked,MarkedRectangle.width]
  base_mem := by cases high <;> simp [LatRect.HasSquare] <;> omega
  freeEnd := by
    intro R he
    cases high
    · left
      intro x hx hx'
      have : x = i := by change i ≤ x at hx; change x < i+1 at hx'; omega
      subst x
      exact he
    · right
      intro x hx hx'
      have : x = i := by change i ≤ x at hx; change x < i+1 at hx'; omega
      subst x
      simpa [Tri.across] using he

theorem sliceH {n m : ℕ} {K : Polygon (ℝ × ℝ) n} {v : ℕ → ℝ × ℝ} (h : Ports K v m)
    (r : MarkedRectangle) (hx : r.x₀+6 < r.x₁) (hy : r.y₀+6 < r.y₁)
    (hf : r.free = true → r.HasEndIn (K.boundary ℝ)) (hv : r.vertical = false) :
    ∃ f : Fin (count r.y₀ r.y₁) → UnitRect,
      (∀ t i j, (f t).r.HasSquare i j → Safe r i j) ∧
      (∀ t u i j, (f t).r.HasSquare i j → (f u).r.HasSquare i j → t = u) ∧
      (∀ t, r.free = true → ∃ l < m, OnBase (snap (v l)) (snap (v (l+1))) (f t).base) ∧
      r.area - 5*((r.x₁-r.x₀)+(r.y₁-r.y₀)) ≤ ∑ t, (f t).r.toMarked.area := by
  classical
  have hl : ⌈r.x₀⌉ < ⌈r.x₁⌉ := Int.lt_ceil.mpr (by linarith [Int.ceil_lt_add_one r.x₀])
  let E := fun y => ∀ x, r.y₀ ≤ x → x ≤ r.y₁ → (y,x) ∈ K.boundary ℝ
  have he : r.free = true → E r.x₀ ∨ E r.x₁ := by
    intro e
    have := hf e
    simp only [MarkedRectangle.HasEndIn,hv, Bool.false_eq_true,ite_false] at this
    exact this.imp (fun g x hx hx' => g ⟨rfl,⟨hx,hx'⟩⟩) (fun g x hx hx' => g ⟨rfl,⟨hx,hx'⟩⟩)
  let high := decide (¬ E r.x₀)
  let f := fun t => unitH (pos r.y₀ r.y₁ t) _ _ hl high
  have hs : ∀ t i j, (f t).r.HasSquare i j → j = pos r.y₀ r.y₁ t ∧ r.x₀ ≤ i ∧ (i : ℝ) < r.x₁ := by
    intro t i j hij
    simp only [f,unitH,LatRect.HasSquare] at hij
    exact ⟨by omega,Int.ceil_le.mp (by omega),Int.lt_ceil.mp (by omega)⟩
  refine ⟨f,?_,?_,?_,?_⟩
  · intro t i j hij
    obtain ⟨rfl,h1,h2⟩ := hs t i j hij
    obtain ⟨ht,ht'⟩ := pos_bounds t
    exact ⟨h1,h2,by linarith,by linarith,by linarith,by linarith,Or.inr ⟨ht,ht'⟩⟩
  · intro t u i j ht hu
    exact pos_inj ((hs _ _ _ ht).1.symm.trans (hs _ _ _ hu).1)
  · intro t ht
    have get := fun y (e : E y) => h.flatH (i := pos r.y₀ r.y₁ t) (y := y)
      (fun x hx => e x (pos_margin t hx).1 (pos_margin t hx).2)
    by_cases e : E r.x₀
    · obtain ⟨l,hl',e'⟩ := get _ e
      exact ⟨l,hl',by simpa [OnBase,f,unitH,high,e,baseSum] using e'⟩
    · obtain ⟨l,hl',e'⟩ := get _ ((he ht).resolve_left e)
      refine ⟨l,hl',?_⟩
      simp [OnBase,f,unitH,high,e,baseSum,e'];
      ring
  · simp only [f,unitH,LatRect.toMarked,MarkedRectangle.area,Int.cast_add,Int.cast_one,
      add_sub_cancel_left,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_comm (r.x₁-r.x₀),add_comm (r.x₁-r.x₀)]; exact retained_area hy hx

end SquareRootLimitPolyominoSitePerimeter.Round
