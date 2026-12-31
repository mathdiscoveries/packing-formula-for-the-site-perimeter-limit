/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ChargeFrame

/-!
# The outline identity

The excess `8 b - 3 p` of an admissible set is four plus the number of live frames plus the number of
straight vertices of the outline. A live frame is an outside site with two perpendicular directions into
empty cells and a contact behind; a single gives four of them and an elbow two. A second identity
counts the outside cells with exactly two opposite contacts. The last theorem is the resulting bound for
sets without straight vertices.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Charge

open Finset

/-- An outside site at `(0, 0)` with `(0, 1)` and `(1, 0)` empty and a contact behind. It stands for the
half at `(0, 1)` of the segment from `(0, 1)` to `(1, 0)`. -/
def Live (P : Finset (ℤ × ℤ)) (h : Frame) : Prop :=
  h.pt 0 0 ∉ P ∧ h.pt 0 1 ∉ P ∧ h.pt 1 0 ∉ P ∧ (h.pt 0 (-1) ∈ P ∨ h.pt (-1) 0 ∈ P)

/-- A straight vertex of the outline: `(0, 0)`, `(0, 1)` are outside and `(1, 0)`, `(1, 1)` occupied. -/
def Str (P : Finset (ℤ × ℤ)) (h : Frame) : Prop :=
  h.pt 0 0 ∉ P ∧ h.pt 0 1 ∉ P ∧ h.pt 1 0 ∈ P ∧ h.pt 1 1 ∈ P

/-- An outside cell with exactly two contacts, `(1, 0)` and `(-1, 0)`. -/
def Oppo (P : Finset (ℤ × ℤ)) (h : Frame) : Prop :=
  h.pt 0 0 ∉ P ∧ h.pt 0 1 ∉ P ∧ h.pt 0 (-1) ∉ P ∧ h.pt 1 0 ∈ P ∧ h.pt (-1) 0 ∈ P

/-- The number of frames with the property `φ` at the cell `(x, y)`. -/
noncomputable def fr8 (φ : Frame → Prop) (x y : ℤ) : ℤ :=
  br (φ ⟨x, y, false, false, false⟩) + br (φ ⟨x, y, false, false, true⟩) +
  br (φ ⟨x, y, false, true, false⟩) + br (φ ⟨x, y, false, true, true⟩) +
  (br (φ ⟨x, y, true, false, false⟩) + br (φ ⟨x, y, true, false, true⟩) +
  br (φ ⟨x, y, true, true, false⟩) + br (φ ⟨x, y, true, true, true⟩))

/-- The number of frames with the property `φ` in the box. -/
noncomputable def fsum (n : ℤ) (φ : Frame → Prop) : ℤ := ∑ c ∈ box n, fr8 φ c.1 c.2

theorem br_mem (P : Finset (ℤ × ℤ)) (x y : ℤ) : br ((x, y) ∈ P) = occ P x y := rfl

theorem br_live (P : Finset (ℤ × ℤ)) (h : Frame) : br (Live P h) =
    (1 - br (h.pt 0 0 ∈ P)) * (1 - br (h.pt 0 1 ∈ P)) * (1 - br (h.pt 1 0 ∈ P)) *
      (br (h.pt 0 (-1) ∈ P) + br (h.pt (-1) 0 ∈ P) - br (h.pt 0 (-1) ∈ P) * br (h.pt (-1) 0 ∈ P)) := by
  unfold Live
  by_cases h1 : h.pt 0 0 ∈ P <;> by_cases h2 : h.pt 0 1 ∈ P <;> by_cases h3 : h.pt 1 0 ∈ P <;>
    by_cases h4 : h.pt 0 (-1) ∈ P <;> by_cases h5 : h.pt (-1) 0 ∈ P <;> simp [h1, h2, h3, h4, h5]

theorem br_str (P : Finset (ℤ × ℤ)) (h : Frame) : br (Str P h) =
    (1 - br (h.pt 0 0 ∈ P)) * (1 - br (h.pt 0 1 ∈ P)) * br (h.pt 1 0 ∈ P) * br (h.pt 1 1 ∈ P) := by
  unfold Str
  by_cases h1 : h.pt 0 0 ∈ P <;> by_cases h2 : h.pt 0 1 ∈ P <;> by_cases h3 : h.pt 1 0 ∈ P <;>
    by_cases h4 : h.pt 1 1 ∈ P <;> simp [h1, h2, h3, h4]

theorem br_oppo (P : Finset (ℤ × ℤ)) (h : Frame) : br (Oppo P h) =
    (1 - br (h.pt 0 0 ∈ P)) * (1 - br (h.pt 0 1 ∈ P)) * (1 - br (h.pt 0 (-1) ∈ P)) *
      br (h.pt 1 0 ∈ P) * br (h.pt (-1) 0 ∈ P) := by
  unfold Oppo
  by_cases h1 : h.pt 0 0 ∈ P <;> by_cases h2 : h.pt 0 1 ∈ P <;> by_cases h3 : h.pt 0 (-1) ∈ P <;>
    by_cases h4 : h.pt 1 0 ∈ P <;> by_cases h5 : h.pt (-1) 0 ∈ P <;> simp [h1, h2, h3, h4, h5]

section Sums

variable {P : Finset (ℤ × ℤ)} {n : ℤ}

/-- The shift lemma for functions that vanish off the neighbourhood of `P`. -/
theorem shift (hn : Inside P n) (F : ℤ → ℤ → ℤ)
    (hF : ∀ x y, F x y ≠ 0 → (x, y) ∈ P ∨ (x + 1, y) ∈ P ∨ (x, y + 1) ∈ P ∨ (x + 1, y + 1) ∈ P)
    (a b : ℤ) (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2) :
    ∑ c ∈ box n, F (c.1 + a) (c.2 + b) = ∑ c ∈ box n, F c.1 c.2 := by
  refine sum_shift F (fun x y h => ?_) a b ha hb
  rw [mem_box]
  rcases hF x y h with h | h | h | h <;> have := hn _ _ h <;> omega

theorem ne_occ {F u : ℤ} {x y : ℤ} (h : F * occ P x y * u ≠ 0) : (x, y) ∈ P :=
  occ_ne.1 (right_ne_zero_of_mul (left_ne_zero_of_mul h))

/-- The four kinds of exposed sides. -/
noncomputable def sideE (P : Finset (ℤ × ℤ)) (x y : ℤ) : ℤ := occ P x y * (1 - occ P (x + 1) y)
/-- See `sideE`. -/
noncomputable def sideW (P : Finset (ℤ × ℤ)) (x y : ℤ) : ℤ := (1 - occ P x y) * occ P (x + 1) y
/-- See `sideE`. -/
noncomputable def sideN (P : Finset (ℤ × ℤ)) (x y : ℤ) : ℤ := occ P x y * (1 - occ P x (y + 1))
/-- See `sideE`. -/
noncomputable def sideS (P : Finset (ℤ × ℤ)) (x y : ℤ) : ℤ := (1 - occ P x y) * occ P x (y + 1)

theorem supp_sideE (x y : ℤ) (h : sideE P x y ≠ 0) :
    (x, y) ∈ P ∨ (x + 1, y) ∈ P ∨ (x, y + 1) ∈ P ∨ (x + 1, y + 1) ∈ P :=
  Or.inl (occ_ne.1 (left_ne_zero_of_mul h))
theorem supp_sideW (x y : ℤ) (h : sideW P x y ≠ 0) :
    (x, y) ∈ P ∨ (x + 1, y) ∈ P ∨ (x, y + 1) ∈ P ∨ (x + 1, y + 1) ∈ P :=
  Or.inr (Or.inl (occ_ne.1 (right_ne_zero_of_mul h)))
theorem supp_sideN (x y : ℤ) (h : sideN P x y ≠ 0) :
    (x, y) ∈ P ∨ (x + 1, y) ∈ P ∨ (x, y + 1) ∈ P ∨ (x + 1, y + 1) ∈ P :=
  Or.inl (occ_ne.1 (left_ne_zero_of_mul h))
theorem supp_sideS (x y : ℤ) (h : sideS P x y ≠ 0) :
    (x, y) ∈ P ∨ (x + 1, y) ∈ P ∨ (x, y + 1) ∈ P ∨ (x + 1, y + 1) ∈ P :=
  Or.inr (Or.inr (Or.inl (occ_ne.1 (right_ne_zero_of_mul h))))

theorem inside_subset (hn : Inside P n) : P ⊆ box n := by
  rintro ⟨x, y⟩ h
  have := hn _ _ h
  rw [mem_box]; omega

theorem card_filter_occ (hn : Inside P n) (q : ℤ × ℤ → Prop) [DecidablePred q] :
    ((P.filter q).card : ℤ) = ∑ c ∈ box n, occ P c.1 c.2 * br (q c) := by
  rw [card_eq_sum_br ((filter_subset _ _).trans (inside_subset hn))]
  refine sum_congr rfl fun c _ => ?_
  by_cases h1 : c ∈ P <;> by_cases h2 : q c <;> simp [occ, h1, h2]

theorem br_not (p : Prop) : br (¬p) = 1 - br p := by by_cases h : p <;> simp [h]

theorem edgePerim_sum (hn : Inside P n) : (edgePerim P : ℤ) =
    ∑ c ∈ box n, (sideE P c.1 c.2 + sideW P c.1 c.2 + sideN P c.1 c.2 + sideS P c.1 c.2) := by
  rw [edgePerim_eq]
  push_cast
  rw [card_filter_occ hn, card_filter_occ hn, card_filter_occ hn, card_filter_occ hn]
  have hW : ∑ c ∈ box n, occ P c.1 c.2 * br ((c.1 - 1, c.2) ∉ P) = ∑ c ∈ box n, sideW P c.1 c.2 := by
    rw [← shift hn (sideW P) supp_sideW (-1) 0 (by omega) (by omega)]
    refine sum_congr rfl fun c _ => ?_
    simp only [sideW, occ, br_not, sub_add_cancel, add_zero, ← sub_eq_add_neg]; ring
  have hS : ∑ c ∈ box n, occ P c.1 c.2 * br ((c.1, c.2 - 1) ∉ P) = ∑ c ∈ box n, sideS P c.1 c.2 := by
    rw [← shift hn (sideS P) supp_sideS 0 (-1) (by omega) (by omega)]
    refine sum_congr rfl fun c _ => ?_
    simp only [sideS, occ, br_not, sub_add_cancel, add_zero, ← sub_eq_add_neg]; ring
  rw [hW, hS]
  simp only [sum_add_distrib, br_not, sideE, sideN, occ]
  ring

/-- The perimeter counted at the outside cells. -/
theorem edgePerim_sum' (hn : Inside P n) : (edgePerim P : ℤ) =
    ∑ c ∈ box n, (1 - occ P c.1 c.2) * (occ P (c.1 + 1) c.2 + occ P (c.1 + -1) c.2 +
      occ P c.1 (c.2 + 1) + occ P c.1 (c.2 + -1)) := by
  rw [edgePerim_sum hn, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← shift hn (sideE P) supp_sideE (-1) 0 (by omega) (by omega),
    ← shift hn (sideN P) supp_sideN 0 (-1) (by omega) (by omega),
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  simp only [sideE, sideW, sideN, sideS, neg_add_cancel_right, add_zero]; ring

/-- Blocks with one, with three, and with two adjacent occupied cells. -/
noncomputable def w1 (P : Finset (ℤ × ℤ)) (x y : ℤ) : ℤ :=
  occ P x y * (1 - occ P (x + 1) y) * (1 - occ P x (y + 1)) * (1 - occ P (x + 1) (y + 1)) +
  (1 - occ P x y) * occ P (x + 1) y * (1 - occ P x (y + 1)) * (1 - occ P (x + 1) (y + 1)) +
  (1 - occ P x y) * (1 - occ P (x + 1) y) * occ P x (y + 1) * (1 - occ P (x + 1) (y + 1)) +
  (1 - occ P x y) * (1 - occ P (x + 1) y) * (1 - occ P x (y + 1)) * occ P (x + 1) (y + 1)
/-- See `w1`. -/
noncomputable def w3 (P : Finset (ℤ × ℤ)) (x y : ℤ) : ℤ :=
  (1 - occ P x y) * occ P (x + 1) y * occ P x (y + 1) +
  (1 - occ P (x + 1) y) * occ P x y * occ P (x + 1) (y + 1) +
  (1 - occ P x (y + 1)) * occ P (x + 1) (y + 1) * occ P x y +
  (1 - occ P (x + 1) (y + 1)) * occ P x (y + 1) * occ P (x + 1) y
/-- Straight vertices, by the side of the occupied cells. -/
noncomputable def sR (P : Finset (ℤ × ℤ)) (x y : ℤ) : ℤ :=
  (1 - occ P x y) * (1 - occ P x (y + 1)) * occ P (x + 1) y * occ P (x + 1) (y + 1)
/-- See `sR`. -/
noncomputable def sL (P : Finset (ℤ × ℤ)) (x y : ℤ) : ℤ :=
  (1 - occ P (x + 1) y) * (1 - occ P (x + 1) (y + 1)) * occ P x y * occ P x (y + 1)
/-- See `sR`. -/
noncomputable def sU (P : Finset (ℤ × ℤ)) (x y : ℤ) : ℤ :=
  (1 - occ P x y) * (1 - occ P (x + 1) y) * occ P x (y + 1) * occ P (x + 1) (y + 1)
/-- See `sR`. -/
noncomputable def sD (P : Finset (ℤ × ℤ)) (x y : ℤ) : ℤ :=
  (1 - occ P x (y + 1)) * (1 - occ P (x + 1) (y + 1)) * occ P x y * occ P (x + 1) y

/-- `sR + sL + sU + sD`. -/
noncomputable def wS (P : Finset (ℤ × ℤ)) (x y : ℤ) : ℤ := sR P x y + sL P x y + sU P x y + sD P x y

theorem diag_occ (hP : AdmissibleHoleFree P) (x y : ℤ) :
    occ P x y * occ P (x + 1) (y + 1) * (1 - occ P (x + 1) y) * (1 - occ P x (y + 1)) = 0 ∧
    occ P (x + 1) y * occ P x (y + 1) * (1 - occ P x y) * (1 - occ P (x + 1) (y + 1)) = 0 := by
  have h := no_diag hP x y
  unfold occ
  by_cases h1 : (x, y) ∈ P <;> by_cases h2 : (x + 1, y) ∈ P <;> by_cases h3 : (x, y + 1) ∈ P <;>
    by_cases h4 : (x + 1, y + 1) ∈ P <;> simp_all

theorem two_edgePerim (hP : AdmissibleHoleFree P) (hn : Inside P n) : 2 * (edgePerim P : ℤ) =
    ∑ c ∈ box n, (2 * w1 P c.1 c.2 + 2 * w3 P c.1 c.2 + 2 * wS P c.1 c.2) := by
  have e : 2 * (edgePerim P : ℤ) = ∑ c ∈ box n,
      (sideE P c.1 c.2 + sideW P c.1 c.2 + sideN P c.1 c.2 + sideS P c.1 c.2 +
      (sideE P (c.1 + 0) (c.2 + 1) + sideW P (c.1 + 0) (c.2 + 1) + sideN P (c.1 + 1) (c.2 + 0) +
        sideS P (c.1 + 1) (c.2 + 0))) := by
    rw [sum_add_distrib, ← edgePerim_sum hn, sum_add_distrib, sum_add_distrib, sum_add_distrib,
      shift hn (sideE P) supp_sideE 0 1 (by omega) (by omega),
      shift hn (sideW P) supp_sideW 0 1 (by omega) (by omega),
      shift hn (sideN P) supp_sideN 1 0 (by omega) (by omega),
      shift hn (sideS P) supp_sideS 1 0 (by omega) (by omega),
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← edgePerim_sum hn]
    ring
  rw [e]
  refine sum_congr rfl fun c _ => ?_
  have hd := diag_occ hP c.1 c.2
  simp only [sideE, sideW, sideN, sideS, w1, w3, wS, sR, sL, sU, sD, add_zero]
  rcases occ_eq P c.1 c.2 with h1 | h1 <;> rcases occ_eq P (c.1 + 1) c.2 with h2 | h2 <;>
    rcases occ_eq P c.1 (c.2 + 1) with h3 | h3 <;>
    rcases occ_eq P (c.1 + 1) (c.2 + 1) with h4 | h4 <;> simp only [h1, h2, h3, h4] at hd ⊢ <;>
    norm_num

theorem sum_occ (hn : Inside P n) (a b : ℤ) (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2) :
    ∑ c ∈ box n, occ P (c.1 + a) (c.2 + b) = P.card := by
  rw [shift hn (occ P) (fun x y h => Or.inl (occ_ne.1 h)) a b ha hb,
    card_eq_sum_br (inside_subset hn)]
  rfl

theorem sum_hor (hn : Inside P n) (b : ℤ) (hb : -2 ≤ b ∧ b ≤ 2) :
    ∑ c ∈ box n, occ P c.1 (c.2 + b) * occ P (c.1 + 1) (c.2 + b) = (hor P).card := by
  have := shift hn (fun x y => occ P x y * occ P (x + 1) y)
    (fun x y h => Or.inl (occ_ne.1 (left_ne_zero_of_mul h))) 0 b (by omega) hb
  simp only [add_zero] at this
  rw [this, hor, card_filter_occ hn]
  rfl

theorem sum_ver (hn : Inside P n) (a : ℤ) (ha : -2 ≤ a ∧ a ≤ 2) :
    ∑ c ∈ box n, occ P (c.1 + a) c.2 * occ P (c.1 + a) (c.2 + 1) = (ver P).card := by
  have := shift hn (fun x y => occ P x y * occ P x (y + 1))
    (fun x y h => Or.inl (occ_ne.1 (left_ne_zero_of_mul h))) a 0 ha (by omega)
  simp only [add_zero] at this
  rw [this, ver, card_filter_occ hn]
  rfl

theorem sum_blk (hn : Inside P n) : ∑ c ∈ box n, occ P c.1 c.2 * (occ P (c.1 + 1) c.2 *
    (occ P c.1 (c.2 + 1) * occ P (c.1 + 1) (c.2 + 1))) = (blk P).card := by
  rw [blk, card_filter_occ hn]
  refine sum_congr rfl fun c _ => ?_
  congr 1
  unfold occ
  by_cases h2 : (c.1 + 1, c.2) ∈ P <;> by_cases h3 : (c.1, c.2 + 1) ∈ P <;>
    by_cases h4 : (c.1 + 1, c.2 + 1) ∈ P <;> simp [h2, h3, h4]

/-- The turning number of the outline is one. -/
theorem sum_turn (hP : AdmissibleHoleFree P) (hn : Inside P n) :
    ∑ c ∈ box n, (w1 P c.1 c.2 - w3 P c.1 c.2) = 4 := by
  have h1 := euler hP
  have a1 := sum_occ hn 0 0 (by omega) (by omega)
  have a2 := sum_occ hn 1 0 (by omega) (by omega)
  have a3 := sum_occ hn 0 1 (by omega) (by omega)
  have a4 := sum_occ hn 1 1 (by omega) (by omega)
  have b1 := sum_hor hn 0 (by omega)
  have b2 := sum_hor hn 1 (by omega)
  have c1 := sum_ver hn 0 (by omega)
  have c2 := sum_ver hn 1 (by omega)
  have d := sum_blk hn
  have e : ∑ c ∈ box n, (w1 P c.1 c.2 - w3 P c.1 c.2) = ∑ c ∈ box n,
      (occ P (c.1 + 0) (c.2 + 0) + occ P (c.1 + 1) (c.2 + 0) + occ P (c.1 + 0) (c.2 + 1) +
        occ P (c.1 + 1) (c.2 + 1) - (occ P c.1 (c.2 + 0) * occ P (c.1 + 1) (c.2 + 0) +
        occ P c.1 (c.2 + 0) * occ P (c.1 + 1) (c.2 + 0)) -
        (occ P c.1 (c.2 + 1) * occ P (c.1 + 1) (c.2 + 1) +
        occ P c.1 (c.2 + 1) * occ P (c.1 + 1) (c.2 + 1)) -
        (occ P (c.1 + 0) c.2 * occ P (c.1 + 0) (c.2 + 1) +
        occ P (c.1 + 0) c.2 * occ P (c.1 + 0) (c.2 + 1)) -
        (occ P (c.1 + 1) c.2 * occ P (c.1 + 1) (c.2 + 1) +
        occ P (c.1 + 1) c.2 * occ P (c.1 + 1) (c.2 + 1)) +
        (occ P c.1 c.2 * (occ P (c.1 + 1) c.2 * (occ P c.1 (c.2 + 1) * occ P (c.1 + 1) (c.2 + 1))) +
        occ P c.1 c.2 * (occ P (c.1 + 1) c.2 * (occ P c.1 (c.2 + 1) * occ P (c.1 + 1) (c.2 + 1))) +
        occ P c.1 c.2 * (occ P (c.1 + 1) c.2 * (occ P c.1 (c.2 + 1) * occ P (c.1 + 1) (c.2 + 1))) +
        occ P c.1 c.2 * (occ P (c.1 + 1) c.2 * (occ P c.1 (c.2 + 1) *
          occ P (c.1 + 1) (c.2 + 1))))) := by
    refine sum_congr rfl fun c _ => ?_
    have hd := diag_occ hP c.1 c.2
    simp only [w1, w3, add_zero]
    rcases occ_eq P c.1 c.2 with h1 | h1 <;> rcases occ_eq P (c.1 + 1) c.2 with h2 | h2 <;>
      rcases occ_eq P c.1 (c.2 + 1) with h3 | h3 <;>
      rcases occ_eq P (c.1 + 1) (c.2 + 1) with h4 | h4 <;> simp only [h1, h2, h3, h4] at hd ⊢ <;>
      first
      | (norm_num; done)
      | (exfalso; norm_num at hd)
  rw [e]
  simp only [sum_add_distrib, sum_sub_distrib, a1, a2, a3, a4, b1, b2, c1, c2, d]
  linarith

/-- The perpendicular pairs of contacts are the reflex corners. -/
theorem sum_perp (hn : Inside P n) : ∑ c ∈ box n, (1 - occ P c.1 c.2) *
    ((occ P (c.1 + 1) c.2 + occ P (c.1 + -1) c.2) * (occ P c.1 (c.2 + 1) + occ P c.1 (c.2 + -1))) =
    ∑ c ∈ box n, w3 P c.1 c.2 := by
  have s1 := shift hn (fun x y => (1 - occ P (x + 1) y) * occ P x y * occ P (x + 1) (y + 1))
    (fun x y h => Or.inl (ne_occ h)) (-1) 0 (by omega) (by omega)
  have s2 := shift hn (fun x y => (1 - occ P x (y + 1)) * occ P (x + 1) (y + 1) * occ P x y)
    (fun x y h => Or.inr (Or.inr (Or.inr (ne_occ h)))) 0 (-1) (by omega) (by omega)
  have s3 := shift hn (fun x y => (1 - occ P (x + 1) (y + 1)) * occ P x (y + 1) * occ P (x + 1) y)
    (fun x y h => Or.inr (Or.inr (Or.inl (ne_occ h)))) (-1) (-1) (by omega) (by omega)
  simp only [w3, sum_add_distrib]
  rw [← s1, ← s2, ← s3, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  simp only [neg_add_cancel_right, add_zero]; ring

theorem ne_occ4 {u v : ℤ} {x y x' y' : ℤ} (h : u * v * occ P x y * occ P x' y' ≠ 0) :
    (x, y) ∈ P ∧ (x', y') ∈ P :=
  ⟨occ_ne.1 (right_ne_zero_of_mul (left_ne_zero_of_mul h)), occ_ne.1 (right_ne_zero_of_mul h)⟩

theorem fsum_str (hn : Inside P n) : fsum n (Str P) = 2 * ∑ c ∈ box n, wS P c.1 c.2 := by
  have r := shift hn (sR P) (fun x y h => by have := ne_occ4 h; tauto)
  have l := shift hn (sL P) (fun x y h => by have := ne_occ4 h; tauto)
  have u := shift hn (sU P) (fun x y h => by have := ne_occ4 h; tauto)
  have d := shift hn (sD P) (fun x y h => by have := ne_occ4 h; tauto)
  have e : fsum n (Str P) = ∑ c ∈ box n, (sR P (c.1 + 0) (c.2 + 0) + sL P (c.1 + -1) (c.2 + 0) +
      sR P (c.1 + 0) (c.2 + -1) + sL P (c.1 + -1) (c.2 + -1) + (sU P (c.1 + 0) (c.2 + 0) +
      sD P (c.1 + 0) (c.2 + -1) + sU P (c.1 + -1) (c.2 + 0) + sD P (c.1 + -1) (c.2 + -1))) := by
    refine sum_congr rfl fun c _ => ?_
    simp only [fr8, br_str, Frame.pt, sg, sR, sL, sU, sD, occ, Bool.false_eq_true, ite_true, ite_false,
      mul_zero, mul_one, add_zero, neg_add_cancel_right]
    ring
  rw [e]
  simp only [sum_add_distrib, wS]
  rw [r 0 0 (by omega) (by omega), r 0 (-1) (by omega) (by omega), l (-1) 0 (by omega) (by omega),
    l (-1) (-1) (by omega) (by omega), u 0 0 (by omega) (by omega), u (-1) 0 (by omega) (by omega),
    d 0 (-1) (by omega) (by omega), d (-1) (-1) (by omega) (by omega)]
  ring

theorem sitePerim_sum (hn : Inside P n) : (sitePerim P : ℤ) =
    ∑ c ∈ box n, (1 - occ P c.1 c.2) * (1 - (1 - occ P (c.1 + 1) c.2) * (1 - occ P (c.1 + -1) c.2) *
      (1 - occ P c.1 (c.2 + 1)) * (1 - occ P c.1 (c.2 + -1))) := by
  have hmem : ∀ x y, (x, y) ∈ P.biUnion nbrs \ P ↔ ((x + 1, y) ∈ P ∨ (x + -1, y) ∈ P ∨
      (x, y + 1) ∈ P ∨ (x, y + -1) ∈ P) ∧ (x, y) ∉ P := by
    intro x y
    rw [mem_sdiff, mem_biUnion]
    refine and_congr_left fun _ => ?_
    constructor
    · rintro ⟨⟨u, v⟩, h, h'⟩
      simp only [nbrs, mem_insert, mem_singleton, Prod.mk.injEq] at h'
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h]
    · rintro (h | h | h | h)
      · exact ⟨_, h, by simp [nbrs]⟩
      · exact ⟨_, h, by simp [nbrs]⟩
      · exact ⟨_, h, by simp [nbrs]⟩
      · exact ⟨_, h, by simp [nbrs]⟩
  rw [sitePerim, card_eq_sum_br (n := n)]
  · refine sum_congr rfl ?_
    rintro ⟨x, y⟩ -
    simp only [hmem, occ]
    by_cases h1 : (x + 1, y) ∈ P <;> by_cases h2 : (x + -1, y) ∈ P <;>
      by_cases h3 : (x, y + 1) ∈ P <;> by_cases h4 : (x, y + -1) ∈ P <;>
      by_cases h5 : (x, y) ∈ P <;> simp [h1, h2, h3, h4, h5]
  · rintro ⟨x, y⟩ h
    rw [mem_box]
    rcases ((hmem _ _).1 h).1 with h | h | h | h <;> have := hn _ _ h <;> omega

/-- The outline identity. -/
theorem outline (hP : AdmissibleHoleFree P) (hn : Inside P n) :
    16 * (sitePerim P : ℤ) = 6 * edgePerim P + 2 * fsum n (Live P) + fsum n (Str P) + 8 := by
  have h1 := two_edgePerim hP hn
  have h2 := sum_turn hP hn
  have h3 := sum_perp hn
  have h4 := fsum_str hn
  have key : 8 * (sitePerim P : ℤ) - 4 * edgePerim P = fsum n (Live P) -
      2 * ∑ c ∈ box n, w3 P c.1 c.2 := by
    rw [sitePerim_sum hn, edgePerim_sum' hn, ← h3, fsum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    simp only [fr8, br_live, Frame.pt, sg, Bool.false_eq_true, ite_true, ite_false, mul_zero, mul_one,
      add_zero, mul_neg, neg_neg]
    simp only [br_mem]
    rcases occ_eq P c.1 c.2 with h1 | h1 <;> rcases occ_eq P (c.1 + 1) c.2 with h2 | h2 <;>
      rcases occ_eq P c.1 (c.2 + 1) with h3 | h3 <;> rcases occ_eq P (c.1 + -1) c.2 with h4 | h4 <;>
      rcases occ_eq P c.1 (c.2 + -1) with h5 | h5 <;> simp only [h1, h2, h3, h4, h5] <;> norm_num
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h1 h2
  linarith

/-- The number of cells with two opposite contacts; each of them is seen from four frames. -/
theorem outline_oppo (hP : AdmissibleHoleFree P) (hn : Inside P n) :
    2 * (edgePerim P : ℤ) + 24 + 3 * fsum n (Str P) = 4 * fsum n (Oppo P) + 2 * fsum n (Live P) := by
  have h1 := two_edgePerim hP hn
  have h2 := sum_turn hP hn
  have h3 := sum_perp hn
  have h4 := fsum_str hn
  have key : 4 * (edgePerim P : ℤ) = fsum n (Live P) +
      6 * ∑ c ∈ box n, w3 P c.1 c.2 + 2 * fsum n (Oppo P) := by
    rw [edgePerim_sum' hn, ← h3, fsum, fsum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    have hfour : occ P c.1 c.2 = 1 ∨ occ P (c.1 + 1) c.2 = 0 ∨ occ P (c.1 + -1) c.2 = 0 ∨
        occ P c.1 (c.2 + 1) = 0 ∨ occ P c.1 (c.2 + -1) = 0 := by
      by_cases h : c ∈ P
      · exact Or.inl (br_pos h)
      · obtain ⟨d, hd, hdP⟩ := exists_outside_nbr hP h
        simp only [nbrs, mem_insert, mem_singleton] at hd
        rcases hd with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl (br_neg hdP))
        · exact Or.inr (Or.inr (Or.inl (br_neg hdP)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (br_neg hdP))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (br_neg hdP))))
    simp only [fr8, br_live, br_oppo, Frame.pt, sg, Bool.false_eq_true, ite_true, ite_false, mul_zero,
      mul_one, add_zero, mul_neg, neg_neg]
    simp only [br_mem]
    rcases occ_eq P c.1 c.2 with h1 | h1 <;> rcases occ_eq P (c.1 + 1) c.2 with h2 | h2 <;>
      rcases occ_eq P c.1 (c.2 + 1) with h3 | h3 <;> rcases occ_eq P (c.1 + -1) c.2 with h4 | h4 <;>
      rcases occ_eq P c.1 (c.2 + -1) with h5 | h5 <;>
      simp only [h1, h2, h3, h4, h5] at hfour ⊢ <;> first
      | (norm_num; done)
      | (exfalso; norm_num at hfour)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at h1 h2
  linarith

theorem fsum_nonneg (n : ℤ) (φ : Frame → Prop) : 0 ≤ fsum n φ :=
  sum_nonneg fun c _ => by
    have h := fun a b d => br_nonneg (φ ⟨c.1, c.2, a, b, d⟩)
    have h1 := h false false false
    have h2 := h false false true
    have h3 := h false true false
    have h4 := h false true true
    have h5 := h true false false
    have h6 := h true false true
    have h7 := h true true false
    have h8 := h true true true
    unfold fr8
    omega

end Sums

end Charge

open Charge Finset in
/-- Without straight vertices the excess is at most twice the site perimeter plus twelve. -/
theorem excess_le_of_no_straight (P : Finset (ℤ × ℤ)) (hP : AdmissibleHoleFree P)
    (hF : ∀ z ∈ P.biUnion nbrs \ P, ∀ z' ∈ P.biUnion nbrs \ P, z' ∉ nbrs z) :
    8 * (sitePerim P : ℤ) - 3 * edgePerim P ≤ 2 * sitePerim P + 12 := by
  obtain ⟨n, -, hn⟩ := exists_inside P
  have h1 := outline hP hn
  have h2 := outline_oppo hP hn
  have h3 : fsum n (Str P) = 0 := by
    have : ∀ g : Frame, br (Str P g) = 0 := by
      intro g
      refine br_neg ?_
      rintro ⟨h0, h1, h2, h3⟩
      refine hF (g.pt 0 0) ?_ (g.pt 0 1) ?_ ?_
      · refine mem_sdiff.2 ⟨mem_biUnion.2 ⟨_, h2, ?_⟩, h0⟩
        rw [Frame.nbrs_pt]; simp
      · refine mem_sdiff.2 ⟨mem_biUnion.2 ⟨_, h3, ?_⟩, h1⟩
        rw [Frame.nbrs_pt]; simp
      · rw [Frame.nbrs_pt]; simp
    simp [fsum, fr8, this]
  have h4 := fsum_nonneg n (Oppo P)
  linarith

end SquareRootLimitPolyominoSitePerimeter
