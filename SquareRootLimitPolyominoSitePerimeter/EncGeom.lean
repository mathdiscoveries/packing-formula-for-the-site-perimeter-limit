/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.EncSyntax
public import SquareRootLimitPolyominoSitePerimeter.NumDisk

/-!
# The meaning of the formulas for points

The formulas for a point on a side and on the boundary hold exactly when the point has that position for the
polygon whose vertices are read from the valuation. When that polygon is simple, the same holds for the
formula for the closed disk.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter.Enc

open QE Set

/-! ### Segments -/

theorem mem_segment_iff (a b p : ℝ × ℝ) : p ∈ segment ℝ a b ↔
    (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1) = 0 ∧
      (p.1 - a.1) * (p.1 - b.1) + (p.2 - a.2) * (p.2 - b.2) ≤ 0 := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul, Prod.snd_add, Prod.smul_snd,
      Prod.snd_sub]
    refine ⟨by ring, ?_⟩
    have h2 : 0 ≤ t * (1 - t) := mul_nonneg h0 (by linarith)
    have h3 := mul_nonneg h2 (add_nonneg (sq_nonneg (b.1 - a.1)) (sq_nonneg (b.2 - a.2)))
    linarith
  · rintro ⟨hc, hd⟩
    set e := b.1 - a.1 with he
    set f := b.2 - a.2 with hf
    set x := p.1 - a.1 with hx
    set y := p.2 - a.2 with hy
    have e1 : p.1 - b.1 = x - e := by rw [hx, he]; ring
    have e2 : p.2 - b.2 = y - f := by rw [hy, hf]; ring
    rw [e1, e2] at hd
    by_cases h0 : e ^ 2 + f ^ 2 = 0
    · have he0 : e = 0 := by nlinarith [sq_nonneg e, sq_nonneg f]
      have hf0 : f = 0 := by nlinarith [sq_nonneg e, sq_nonneg f]
      rw [he0, hf0] at hd
      have hx0 : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy0 : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, Prod.ext ?_ ?_⟩
      · simp only [zero_smul, add_zero]; linarith
      · simp only [zero_smul, add_zero]; linarith
    · have hD : 0 < e ^ 2 + f ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hs0 : x ^ 2 + y ^ 2 ≤ x * e + y * f := by linarith
      have hs1 : 0 ≤ x * e + y * f := le_trans (by positivity) hs0
      have hL : (x ^ 2 + y ^ 2) * (e ^ 2 + f ^ 2) = (x * e + y * f) ^ 2 := by
        linear_combination (e * y - f * x) * hc
      have hs2 : x * e + y * f ≤ e ^ 2 + f ^ 2 := by
        rcases hs1.eq_or_lt with h | h
        · rw [← h]; exact hD.le
        · have := mul_le_mul_of_nonneg_right hs0 hD.le
          rw [hL, pow_two] at this
          exact le_of_mul_le_mul_left this h
      refine ⟨(x * e + y * f) / (e ^ 2 + f ^ 2), ⟨div_nonneg hs1 hD.le, (div_le_one hD).2 hs2⟩,
        Prod.ext ?_ ?_⟩
      · have : (x * e + y * f) / (e ^ 2 + f ^ 2) * e = x := by
          rw [div_mul_eq_mul_div, div_eq_iff h0]; linear_combination f * hc
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
        rw [← he, this, hx]; ring
      · have : (x * e + y * f) / (e ^ 2 + f ^ 2) * f = y := by
          rw [div_mul_eq_mul_div, div_eq_iff h0]; linear_combination (-e) * hc
        simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
        rw [← hf, this, hy]; ring

/-! ### Reading the polygon -/

/-- The vertex `i` of the valuation. -/
def V (u : ℕ → ℝ) (i : ℕ) : ℝ × ℝ := (u (10 * i), u (10 * i + 1))
/-- The polygon of the valuation. -/
def plg (n : ℕ) (u : ℕ → ℝ) : Polygon (ℝ × ℝ) n := ⟨fun i => V u i⟩
/-- The valuation under a quantifier over points. -/
def pt (p : ℝ × ℝ) (u : ℕ → ℝ) : ℕ → ℝ := cns p.2 (cns p.1 u)

theorem plg_apply (n : ℕ) (u : ℕ → ℝ) (i : Fin n) : plg n u i = V u i := rfl

theorem val_finRotate {n : ℕ} (i : Fin n) : (finRotate n i : ℕ) = nx n i := by
  cases n with
  | zero => exact i.elim0
  | succ n => rw [finRotate_apply]; simp [Fin.val_add, nx]

theorem nx_lt {n i : ℕ} (h : i < n) : nx n i < n := Nat.mod_lt _ (by omega)

theorem plg_rotate (n : ℕ) (u : ℕ → ℝ) (i : Fin n) : plg n u (finRotate n i) = V u (nx n i) := by
  rw [plg_apply, val_finRotate]

theorem edgeSet_plg (n : ℕ) (u : ℕ → ℝ) (i : Fin n) :
    (plg n u).edgeSet ℝ i = segment ℝ (V u i) (V u (nx n i)) := by
  rw [Num.edgeSet_eq, plg_rotate, plg_apply]

theorem mem_boundary_plg {n : ℕ} {u : ℕ → ℝ} {p : ℝ × ℝ} :
    p ∈ (plg n u).boundary ℝ ↔ ∃ i < n, p ∈ segment ℝ (V u i) (V u (nx n i)) := by
  simp only [Polygon.boundary, mem_iUnion, edgeSet_plg]
  exact ⟨fun ⟨i, h⟩ => ⟨i, i.2, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩

/-! ### The formulas -/

section
variable {u : ℕ → ℝ} {p : ℝ × ℝ} {n : ℕ}

theorem holds_allP {φ : Fm} : (allP φ).Holds u ↔ ∀ p : ℝ × ℝ, φ.Holds (pt p u) := by
  simp only [allP, Fm.holds_all]
  exact ⟨fun h p => h p.1 p.2, fun h x y => h (x, y)⟩

@[simp] theorem ev_ptT1 : ev (pt p u) ptT.1 = p.1 := by rw [ptT, ev_varM]; rfl
@[simp] theorem ev_ptT2 : ev (pt p u) ptT.2 = p.2 := by rw [ptT, ev_varM]; rfl
@[simp] theorem ev_up (c : ℕ) : ev (pt p u) (up c) = u c := by rw [up, ev_varM]; rfl
@[simp] theorem ev_vtx1 (i : ℕ) : ev (pt p u) (vtx i).1 = (V u i).1 := ev_up _
@[simp] theorem ev_vtx2 (i : ℕ) : ev (pt p u) (vtx i).2 = (V u i).2 := ev_up _

theorem holds_onF (i : ℕ) :
    (onF n i).Holds (pt p u) ↔ p ∈ segment ℝ (V u i) (V u (nx n i)) := by
  rw [mem_segment_iff]
  simp only [onF, crossT, dotT, Fm.holds_and, Fm.holds_eq, Fm.holds_le, ev_append, ev_subM, ev_mulM,
    ev_nil, ev_ptT1, ev_ptT2, ev_vtx1, ev_vtx2]

theorem holds_list {l : List ℕ} {φ : ℕ → Fm} {v : ℕ → ℝ} :
    (Fm.conj (l.map φ)).Holds v ↔ ∀ i ∈ l, (φ i).Holds v := by simp

theorem holds_range {φ : ℕ → Fm} {v : ℕ → ℝ} :
    (Fm.conj ((List.range n).map φ)).Holds v ↔ ∀ i < n, (φ i).Holds v := by simp

theorem holds_bdF : (bdF n).Holds (pt p u) ↔ p ∈ (plg n u).boundary ℝ := by
  rw [mem_boundary_plg]
  simp [bdF, holds_onF]

theorem holds_crF (i : ℕ) : (crF n i).Holds (pt p u) ↔
    Odd (Num.edgeWind (V u i) (V u (nx n i)) p) := by
  simp only [crF, crossT, Fm.holds_or, Fm.holds_and, Fm.holds_lt, Fm.holds_le, ev_subM, ev_mulM,
    ev_nil, ev_ptT1, ev_ptT2, ev_vtx1, ev_vtx2, Num.edgeWind]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp only [Int.not_odd_zero, iff_false]
    tauto

theorem holds_xorL {l : List ℕ} {φ : ℕ → Fm} {e : ℕ → ℤ} {v : ℕ → ℝ}
    (h : ∀ i, (φ i).Holds v ↔ Odd (e i)) : (xorL (l.map φ)).Holds v ↔ Odd (l.map e).sum := by
  induction l with
  | nil => simp [xorL]
  | cons i l ih =>
    have : xorL ((i :: l).map φ) = xr (φ i) (xorL (l.map φ)) := rfl
    rw [this, List.map_cons, List.sum_cons, Int.odd_add, ← Int.not_odd_iff_even, ← ih, ← h]
    simp only [xr, Fm.holds_or, Fm.holds_and, Fm.holds_neg]
    tauto

theorem sum_range_map {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
                 simp

theorem holds_diskF (h : IsSimplePolygon (plg n u)) :
    (diskF n).Holds (pt p u) ↔ p ∈ polygonDisk (plg n u) := by
  rw [diskF, Fm.holds_or, holds_bdF, holds_xorL (fun i => holds_crF i), sum_range_map]
  by_cases hp : p ∈ (plg n u).boundary ℝ
  · exact iff_of_true (.inl hp) (.inl hp)
  · rw [Num.mem_polygonDisk_iff_odd h hp, Num.winding]
    simp only [hp, false_or, val_finRotate, plg_apply]

end

end SquareRootLimitPolyominoSitePerimeter.Enc
