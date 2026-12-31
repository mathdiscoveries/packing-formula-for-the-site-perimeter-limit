/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ChargeEuler

/-!
# Local coordinates and the Euler count in local form

A frame is a cell with one of the eight positions of a coordinate cross at it. All later local
arguments are written once, in the coordinates of a frame. The file also evaluates the Euler relation
on the box, which excludes blocks with one diagonal pair, and records that small sets of cells do not
occur as components.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Charge

open Finset

/-! ## Frames -/

/-- A cell with a coordinate cross: `sw` exchanges the axes, `rev` reverses the second local axis and
`mir` the first one. -/
@[ext]
structure Frame where
  /-- first coordinate of the cell -/
  x : ℤ
  /-- second coordinate of the cell -/
  y : ℤ
  /-- axes exchanged -/
  sw : Bool
  /-- second local axis reversed -/
  rev : Bool
  /-- first local axis reversed -/
  mir : Bool
  deriving DecidableEq

/-- The sign of a flag. -/
def sg (b : Bool) : ℤ := if b then -1 else 1

@[simp] theorem sg_true : sg true = -1 := rfl
@[simp] theorem sg_false : sg false = 1 := rfl
@[simp] theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> rfl

namespace Frame

/-- The cell with local coordinates `(a, b)`. -/
def pt (g : Frame) (a b : ℤ) : ℤ × ℤ :=
  if g.sw then (g.x + sg g.rev * b, g.y + sg g.mir * a) else (g.x + sg g.mir * a, g.y + sg g.rev * b)

/-- Exchange the local axes. -/
def turn (g : Frame) : Frame := ⟨g.x, g.y, !g.sw, g.mir, g.rev⟩

/-- Reverse the first local axis. -/
def flip (g : Frame) : Frame := ⟨g.x, g.y, g.sw, g.rev, !g.mir⟩

/-- Reverse the second local axis. -/
def rv (g : Frame) : Frame := ⟨g.x, g.y, g.sw, !g.rev, g.mir⟩

/-- Move the origin to `(a, b)`. -/
def mv (g : Frame) (a b : ℤ) : Frame := ⟨(g.pt a b).1, (g.pt a b).2, g.sw, g.rev, g.mir⟩

@[simp] theorem pt_turn (g : Frame) (a b : ℤ) : g.turn.pt a b = g.pt b a := by
  rcases g with ⟨x, y, sw, r, m⟩
  cases sw <;> simp [pt, turn]

@[simp] theorem pt_flip (g : Frame) (a b : ℤ) : g.flip.pt a b = g.pt (-a) b := by
  rcases g with ⟨x, y, sw, r, m⟩
  cases sw <;> simp [pt, flip]

@[simp] theorem pt_rv (g : Frame) (a b : ℤ) : g.rv.pt a b = g.pt a (-b) := by
  rcases g with ⟨x, y, sw, r, m⟩
  cases sw <;> simp [pt, rv]

@[simp] theorem pt_mv (g : Frame) (a b c d : ℤ) : (g.mv a b).pt c d = g.pt (a + c) (b + d) := by
  rcases g with ⟨x, y, sw, r, m⟩
  cases sw <;> simp only [pt, mv, Bool.false_eq_true, ite_true, ite_false, Prod.mk.injEq] <;>
    constructor <;> ring

theorem pt_zero (g : Frame) : g.pt 0 0 = (g.x, g.y) := by
  rcases g with ⟨x, y, sw, r, m⟩
  cases sw <;> simp [pt]

theorem pt_inj (g : Frame) {a b c d : ℤ} (h : g.pt a b = g.pt c d) : a = c ∧ b = d := by
  rcases g with ⟨x, y, sw, r, m⟩
  cases sw <;> cases r <;> cases m <;> simp [pt] at h <;> omega

theorem turn_turn (g : Frame) : g.turn.turn = g := by simp [turn]
theorem flip_flip (g : Frame) : g.flip.flip = g := by simp [flip]
theorem rv_rv (g : Frame) : g.rv.rv = g := by simp [rv]

theorem mv_mv (g : Frame) (a b c d : ℤ) : (g.mv a b).mv c d = g.mv (a + c) (b + d) := by
  have h := pt_mv g a b c d
  ext <;> simp only [mv] at h ⊢ <;> rw [h]

theorem mv_zero (g : Frame) : g.mv 0 0 = g := by
  have h := g.pt_zero
  ext <;> simp [mv, h]

/-- `turn` as a permutation. -/
def turnE : Equiv.Perm Frame := ⟨turn, turn, turn_turn, turn_turn⟩
/-- `flip` as a permutation. -/
def flipE : Equiv.Perm Frame := ⟨flip, flip, flip_flip, flip_flip⟩
/-- `rv` as a permutation. -/
def rvE : Equiv.Perm Frame := ⟨rv, rv, rv_rv, rv_rv⟩
/-- `mv` as a permutation. -/
def mvE (a b : ℤ) : Equiv.Perm Frame :=
  ⟨fun g => g.mv a b, fun g => g.mv (-a) (-b), fun g => by simp [mv_mv, mv_zero],
    fun g => by simp [mv_mv, mv_zero]⟩

theorem nbrs_pt (g : Frame) (a b : ℤ) :
    nbrs (g.pt a b) = {g.pt (a + 1) b, g.pt (a - 1) b, g.pt a (b + 1), g.pt a (b - 1)} := by
  rcases g with ⟨x, y, sw, r, m⟩
  ext ⟨u, v⟩
  cases sw <;> cases r <;> cases m <;>
    simp only [nbrs, pt, sg, mem_insert, mem_singleton, Prod.mk.injEq, Bool.false_eq_true, ite_true,
      ite_false] <;> omega

/-- Every ordered pair of adjacent cells is `(0, 0)`, `(0, 1)` in a frame. -/
theorem exists_of_nbr {c d : ℤ × ℤ} (h : d ∈ nbrs c) (m : Bool) :
    ∃ g : Frame, g.mir = m ∧ g.pt 0 0 = c ∧ g.pt 0 1 = d := by
  obtain ⟨x, y⟩ := c
  simp only [nbrs, mem_insert, mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨⟨x, y, true, false, m⟩, by simp [pt]⟩
  · exact ⟨⟨x, y, true, true, m⟩, by simp [pt, sub_eq_add_neg]⟩
  · exact ⟨⟨x, y, false, false, m⟩, by simp [pt]⟩
  · exact ⟨⟨x, y, false, true, m⟩, by simp [pt, sub_eq_add_neg]⟩

end Frame

/-- An outside cell without contacts. -/
def Zero (P : Finset (ℤ × ℤ)) (c : ℤ × ℤ) : Prop := c ∉ P ∧ ∀ d ∈ nbrs c, d ∉ P

theorem zero_pt (P : Finset (ℤ × ℤ)) (g : Frame) (a b : ℤ) : Zero P (g.pt a b) ↔
    g.pt a b ∉ P ∧ g.pt (a + 1) b ∉ P ∧ g.pt (a - 1) b ∉ P ∧ g.pt a (b + 1) ∉ P ∧
      g.pt a (b - 1) ∉ P := by
  simp [Zero, Frame.nbrs_pt]

/-! ## Leaving a set of cells -/

/-- In a connected set of cells one can leave every nonempty proper part. -/
theorem exists_exit {s A : Set (ℤ × ℤ)} (hs : (cellGraph.induce s).Connected) {a b : ℤ × ℤ}
    (ha : a ∈ A) (has : a ∈ s) (hb : b ∈ s) (hbA : b ∉ A) :
    ∃ c ∈ A, ∃ d ∈ s, d ∉ A ∧ d ∈ nbrs c := by
  obtain ⟨w⟩ := hs.preconnected ⟨a, has⟩ ⟨b, hb⟩
  have : ∀ (u v : s) (_ : (cellGraph.induce s).Walk u v), (u : ℤ × ℤ) ∈ A → (v : ℤ × ℤ) ∉ A →
      ∃ c ∈ A, ∃ d ∈ s, d ∉ A ∧ d ∈ nbrs c := by
    intro u v w
    induction w with
    | nil => exact fun h1 h2 => absurd h1 h2
    | @cons u v _ h _ ih =>
      intro hu hw
      by_cases hv : (v : ℤ × ℤ) ∈ A
      · exact ih hv hw
      · exact ⟨u, hu, v, v.2, hv, (cellGraph_adj _ _).1 h⟩
  exact this _ _ w ha hbA

theorem exists_ne_outside (P : Finset (ℤ × ℤ)) (c : ℤ × ℤ) : ∃ d, d ∉ P ∧ d ≠ c := by
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset (insert c P)
  rw [mem_insert, not_or] at hd
  exact ⟨d, hd.2, hd.1⟩

/-- An outside cell has an outside neighbour. -/
theorem exists_outside_nbr {P : Finset (ℤ × ℤ)} (hP : AdmissibleHoleFree P) {c : ℤ × ℤ} (hc : c ∉ P) :
    ∃ d ∈ nbrs c, d ∉ P := by
  obtain ⟨d, hd, hdc⟩ := exists_ne_outside P c
  obtain ⟨c', hc', e, he, -, hec⟩ := exists_exit (A := {c}) hP.2 rfl hc hd hdc
  rw [Set.mem_singleton_iff.1 hc'] at hec
  exact ⟨e, hec, he⟩

/-- An occupied cell that is not the whole of `P` has an occupied neighbour. -/
theorem iso {P : Finset (ℤ × ℤ)} (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) (g : Frame) (a b : ℤ) :
    g.pt a b ∈ P → g.pt (a + 1) b ∈ P ∨ g.pt (a - 1) b ∈ P ∨ g.pt a (b + 1) ∈ P ∨
      g.pt a (b - 1) ∈ P := by
  intro h
  obtain ⟨d, hd, hdc⟩ := exists_mem_ne (by omega : 1 < P.card) (g.pt a b)
  obtain ⟨c', hc', e, he, -, hec⟩ := exists_exit (A := {g.pt a b}) hP.1 rfl h hd hdc
  rw [Set.mem_singleton_iff.1 hc', Frame.nbrs_pt] at hec
  simp only [mem_insert, mem_singleton] at hec
  have he' : e ∈ P := he
  rcases hec with rfl | rfl | rfl | rfl <;> simp [he']

/-- An occupied pair that is not the whole of `P` has another occupied neighbour. -/
theorem dom {P : Finset (ℤ × ℤ)} (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) (g : Frame) (a b : ℤ) :
    g.pt a b ∈ P → g.pt a (b + 1) ∈ P → g.pt a (b - 1) ∈ P ∨ g.pt a (b + 2) ∈ P ∨
      g.pt (a + 1) b ∈ P ∨ g.pt (a - 1) b ∈ P ∨ g.pt (a + 1) (b + 1) ∈ P ∨
      g.pt (a - 1) (b + 1) ∈ P := by
  intro h h'
  obtain ⟨d, hd, hdc⟩ : ∃ d ∈ P, d ∉ ({g.pt a b, g.pt a (b + 1)} : Finset (ℤ × ℤ)) := by
    by_contra hcon
    push Not at hcon
    have := card_le_card (show P ⊆ {g.pt a b, g.pt a (b + 1)} from fun d hd => hcon d hd)
    have := card_le_two (a := g.pt a b) (b := g.pt a (b + 1))
    omega
  obtain ⟨c', hc', e, he, heA, hec⟩ :=
    exists_exit (A := (({g.pt a b, g.pt a (b + 1)} : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) hP.1
      (a := g.pt a b) (by simp) h hd hdc
  have he' : e ∈ P := he
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc' heA
  rcases hc' with rfl | rfl <;> rw [Frame.nbrs_pt] at hec <;>
    simp only [mem_insert, mem_singleton, add_sub_cancel_right, add_assoc, Int.reduceAdd] at hec <;>
    rcases hec with rfl | rfl | rfl | rfl <;> simp_all

/-! ## Sums over the box -/

/-- The indicator of a proposition as an integer. -/
noncomputable def br (p : Prop) : ℤ := by classical exact if p then 1 else 0

theorem br_pos {p : Prop} (h : p) : br p = 1 := by simp [br, h]
theorem br_neg {p : Prop} (h : ¬p) : br p = 0 := by simp [br, h]
@[simp] theorem br_true : br True = 1 := br_pos trivial
@[simp] theorem br_false : br False = 0 := br_neg not_false
theorem br_nonneg (p : Prop) : 0 ≤ br p := by unfold br; split_ifs <;> simp

theorem sum_br {ι : Type*} (s : Finset ι) (p : ι → Prop) [DecidablePred p] :
    ∑ c ∈ s, br (p c) = ((s.filter p).card : ℤ) := by
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun c _ => ?_
  by_cases h : p c
  · rw [br_pos h, ite_eq_left h]
  · rw [br_neg h, ite_eq_right h]

theorem card_eq_sum_br {X : Finset (ℤ × ℤ)} {n : ℤ} (h : X ⊆ box n) :
    (X.card : ℤ) = ∑ c ∈ box n, br (c ∈ X) := by
  rw [sum_br, filter_mem_eq_inter, inter_eq_right.2 h]

theorem hor_subset (X : Finset (ℤ × ℤ)) : hor X ⊆ X := filter_subset _ _
theorem ver_subset (X : Finset (ℤ × ℤ)) : ver X ⊆ X := filter_subset _ _
theorem blk_subset (X : Finset (ℤ × ℤ)) : blk X ⊆ X := filter_subset _ _

/-- A sum over the box does not change under a small shift of a function that vanishes near the rim. -/
theorem sum_shift {n : ℤ} (F : ℤ → ℤ → ℤ) (hF : ∀ x y, F x y ≠ 0 → (x, y) ∈ box (n - 2)) (a b : ℤ)
    (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2) :
    ∑ c ∈ box n, F (c.1 + a) (c.2 + b) = ∑ c ∈ box n, F c.1 c.2 := by
  have h1 : ∑ c ∈ box (n - 2), F c.1 c.2 = ∑ c ∈ box n, F c.1 c.2 := by
    refine sum_subset ?_ ?_
    · rintro ⟨x, y⟩ h
      rw [mem_box] at h ⊢
      omega
    · rintro ⟨x, y⟩ _ h
      by_contra hne
      exact h (hF _ _ hne)
  rw [← h1]
  symm
  refine sum_subset_zero_on_sdiff_of_shift F hF a b ha hb
where
  sum_subset_zero_on_sdiff_of_shift {n : ℤ} (F : ℤ → ℤ → ℤ)
      (hF : ∀ x y, F x y ≠ 0 → (x, y) ∈ box (n - 2)) (a b : ℤ)
      (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2) :
      ∑ c ∈ box (n - 2), F c.1 c.2 = ∑ c ∈ box n, F (c.1 + a) (c.2 + b) := by
    refine sum_bij_ne_zero (fun c _ _ => (c.1 - a, c.2 - b)) ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ h _
      rw [mem_box] at h ⊢
      omega
    · rintro ⟨x, y⟩ _ _ ⟨x', y'⟩ _ _ h
      simp only [Prod.mk.injEq] at h
      ext <;> simp only <;> omega
    · rintro ⟨x, y⟩ _ h
      exact ⟨(x + a, y + b), hF _ _ h, h, by simp⟩
    · rintro ⟨x, y⟩ _ _
      simp

/-! ## The Euler relation -/

/-- The indicator of `P` in coordinates. -/
noncomputable def occ (P : Finset (ℤ × ℤ)) (x y : ℤ) : ℤ := br ((x, y) ∈ P)

theorem occ_eq (P : Finset (ℤ × ℤ)) (x y : ℤ) : occ P x y = 0 ∨ occ P x y = 1 := by
  by_cases h : (x, y) ∈ P
  · exact Or.inr (br_pos h)
  · exact Or.inl (br_neg h)

theorem occ_ne {P : Finset (ℤ × ℤ)} {x y : ℤ} : occ P x y ≠ 0 ↔ (x, y) ∈ P := by
  by_cases h : (x, y) ∈ P
  · rw [occ, br_pos h]; simp [h]
  · rw [occ, br_neg h]; simp [h]

/-- The three counts of the box in terms of `P`, and with them the Euler relation. The last summand
counts the blocks with exactly one diagonal pair occupied. -/
theorem euler_box {P : Finset (ℤ × ℤ)} (hP : AdmissibleHoleFree P) {n : ℤ} (hn5 : 5 ≤ n)
    (hn : Inside P n) :
    (P.card : ℤ) + (blk P).card = (hor P).card + (ver P).card + 1 ∧
    ∑ c ∈ box n, (occ P c.1 c.2 * occ P (c.1 + 1) (c.2 + 1) * (1 - occ P (c.1 + 1) c.2) *
        (1 - occ P c.1 (c.2 + 1)) +
      occ P (c.1 + 1) c.2 * occ P c.1 (c.2 + 1) * (1 - occ P c.1 c.2) *
        (1 - occ P (c.1 + 1) (c.2 + 1))) = 0 := by
  have hPb : P ⊆ box n := by
    rintro ⟨x, y⟩ h
    have := hn _ _ h
    rw [mem_box]; omega
  have hsupp : ∀ (G : ℤ → ℤ → ℤ) x y, occ P x y * G x y ≠ 0 → (x, y) ∈ box (n - 2) := by
    intro G x y h
    have := hn _ _ (occ_ne.1 (left_ne_zero_of_mul h))
    rw [mem_box]; omega
  have cP : (P.card : ℤ) = ∑ c ∈ box n, occ P c.1 c.2 := card_eq_sum_br hPb
  have cPh : (P.card : ℤ) = ∑ c ∈ box n, occ P (c.1 + 1) c.2 := by
    have := sum_shift (n := n) (fun x y => occ P x y * 1) (hsupp _) 1 0 (by omega) (by omega)
    simp only [mul_one, add_zero] at this
    rw [this, cP]
  have cPv : (P.card : ℤ) = ∑ c ∈ box n, occ P c.1 (c.2 + 1) := by
    have := sum_shift (n := n) (fun x y => occ P x y * 1) (hsupp _) 0 1 (by omega) (by omega)
    simp only [mul_one, add_zero] at this
    rw [this, cP]
  have cPd : (P.card : ℤ) = ∑ c ∈ box n, occ P (c.1 + 1) (c.2 + 1) := by
    have := sum_shift (n := n) (fun x y => occ P x y * 1) (hsupp _) 1 1 (by omega) (by omega)
    simp only [mul_one] at this
    rw [this, cP]
  have hval : ∀ x y : ℤ, ((x, y) ∈ P ∧ occ P x y = 1) ∨ ((x, y) ∉ P ∧ occ P x y = 0) := by
    intro x y
    by_cases h : (x, y) ∈ P
    · exact Or.inl ⟨h, br_pos h⟩
    · exact Or.inr ⟨h, br_neg h⟩
  have cH : ((hor P).card : ℤ) = ∑ c ∈ box n, occ P c.1 c.2 * occ P (c.1 + 1) c.2 := by
    rw [card_eq_sum_br ((hor_subset _).trans hPb)]
    refine sum_congr rfl ?_
    rintro ⟨x, y⟩ -
    rcases hval x y with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases hval (x + 1) y with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
      simp only [e1, e2] <;> simp [mem_hor, h1, h2]
  have cV : ((ver P).card : ℤ) = ∑ c ∈ box n, occ P c.1 c.2 * occ P c.1 (c.2 + 1) := by
    rw [card_eq_sum_br ((ver_subset _).trans hPb)]
    refine sum_congr rfl ?_
    rintro ⟨x, y⟩ -
    rcases hval x y with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases hval x (y + 1) with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
      simp only [e1, e2] <;> simp [mem_ver, h1, h2]
  have cQ : ((blk P).card : ℤ) = ∑ c ∈ box n, occ P c.1 c.2 * occ P (c.1 + 1) c.2 *
      occ P c.1 (c.2 + 1) * occ P (c.1 + 1) (c.2 + 1) := by
    rw [card_eq_sum_br ((blk_subset _).trans hPb)]
    refine sum_congr rfl ?_
    rintro ⟨x, y⟩ -
    rcases hval x y with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases hval x (y + 1) with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
      rcases hval (x + 1) y with ⟨h3, e3⟩ | ⟨h3, e3⟩ <;>
      rcases hval (x + 1) (y + 1) with ⟨h4, e4⟩ | ⟨h4, e4⟩ <;>
      simp only [e1, e2, e3, e4] <;> simp [mem_blk, h1, h2, h3, h4]
  have cH' : ((hor P).card : ℤ) = ∑ c ∈ box n, occ P c.1 (c.2 + 1) * occ P (c.1 + 1) (c.2 + 1) := by
    have := sum_shift (n := n) (fun x y => occ P x y * occ P (x + 1) y) (hsupp _) 0 1 (by omega)
      (by omega)
    simp only [add_zero] at this
    rw [this, cH]
  have cV' : ((ver P).card : ℤ) = ∑ c ∈ box n, occ P (c.1 + 1) c.2 * occ P (c.1 + 1) (c.2 + 1) := by
    have := sum_shift (n := n) (fun x y => occ P x y * occ P x (y + 1)) (hsupp _) 1 0 (by omega)
      (by omega)
    simp only [add_zero] at this
    rw [this, cV]
  set C := box n \ P with hC
  have hCb : C ⊆ box n := sdiff_subset
  have hmemC : ∀ x y, (x, y) ∈ C ↔ ((-n ≤ x ∧ x ≤ n) ∧ (-n ≤ y ∧ y ≤ n)) ∧ (x, y) ∉ P := by
    intro x y; rw [hC, mem_sdiff, mem_box]
  -- the counts for the full box
  have b0 : ((box n).card : ℤ) = (2 * n + 1) * (2 * n + 1) := by
    rw [box, card_product, Int.card_Icc]
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  have bH : ∑ c ∈ box n, br (c.1 + 1 ≤ n) = 2 * n * (2 * n + 1) := by
    have : ((box n).filter fun c => c.1 + 1 ≤ n) = Icc (-n) (n - 1) ×ˢ Icc (-n) n := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_box, mem_product, mem_Icc]
      omega
    rw [sum_br, this, card_product, Int.card_Icc, Int.card_Icc]
    push_cast
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    ring
  have bV : ∑ c ∈ box n, br (c.2 + 1 ≤ n) = 2 * n * (2 * n + 1) := by
    have : ((box n).filter fun c => c.2 + 1 ≤ n) = Icc (-n) n ×ˢ Icc (-n) (n - 1) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_box, mem_product, mem_Icc]
      omega
    rw [sum_br, this, card_product, Int.card_Icc, Int.card_Icc]
    push_cast
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
    ring
  have bQ : ∑ c ∈ box n, br (c.1 + 1 ≤ n ∧ c.2 + 1 ≤ n) = 2 * n * (2 * n) := by
    have : ((box n).filter fun c => c.1 + 1 ≤ n ∧ c.2 + 1 ≤ n) =
        Icc (-n) (n - 1) ×ˢ Icc (-n) (n - 1) := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_box, mem_product, mem_Icc]
      omega
    rw [sum_br, this, card_product, Int.card_Icc]
    push_cast
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  have hval' : ∀ x y : ℤ, ((x, y) ∈ P ∧ occ P x y = 1 ∧ (-n + 5 ≤ x ∧ x ≤ n - 5) ∧
      (-n + 5 ≤ y ∧ y ≤ n - 5)) ∨ ((x, y) ∉ P ∧ occ P x y = 0) := by
    intro x y
    rcases hval x y with ⟨h, e⟩ | h
    · exact Or.inl ⟨h, e, hn _ _ h⟩
    · exact Or.inr h
  have dC : (C.card : ℤ) = ∑ c ∈ box n, (1 - occ P c.1 c.2) := by
    rw [card_eq_sum_br hCb]
    refine sum_congr rfl ?_
    rintro ⟨x, y⟩ hb
    rw [mem_box] at hb
    rcases hval x y with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> simp only [e1]
    · rw [br_neg (by rw [hmemC]; tauto)]; rfl
    · rw [br_pos (by rw [hmemC]; tauto)]; rfl
  have dH : ((hor C).card : ℤ) = ∑ c ∈ box n, (br (c.1 + 1 ≤ n) - occ P c.1 c.2 - occ P (c.1 + 1) c.2 +
      occ P c.1 c.2 * occ P (c.1 + 1) c.2) := by
    rw [card_eq_sum_br ((hor_subset _).trans hCb)]
    refine sum_congr rfl ?_
    rintro ⟨x, y⟩ hb
    rw [mem_box] at hb
    rcases hval' x y with ⟨h1, e1, i1⟩ | ⟨h1, e1⟩ <;>
      rcases hval' (x + 1) y with ⟨h2, e2, i2⟩ | ⟨h2, e2⟩ <;> simp only [e1, e2]
    · rw [br_neg (by rw [mem_hor, hmemC]; tauto), br_pos (by omega)]; rfl
    · rw [br_neg (by rw [mem_hor, hmemC]; tauto), br_pos (by omega)]; rfl
    · rw [br_neg (by rw [mem_hor, hmemC, hmemC]; tauto), br_pos (by omega)]; rfl
    · by_cases h : x + 1 ≤ n
      · rw [br_pos (by rw [mem_hor, hmemC, hmemC]; refine ⟨⟨by omega, h1⟩, ⟨by omega, h2⟩⟩), br_pos h]
        rfl
      · rw [br_neg (by rw [mem_hor, hmemC, hmemC]; omega), br_neg h]; rfl
  have dV : ((ver C).card : ℤ) = ∑ c ∈ box n, (br (c.2 + 1 ≤ n) - occ P c.1 c.2 - occ P c.1 (c.2 + 1) +
      occ P c.1 c.2 * occ P c.1 (c.2 + 1)) := by
    rw [card_eq_sum_br ((ver_subset _).trans hCb)]
    refine sum_congr rfl ?_
    rintro ⟨x, y⟩ hb
    rw [mem_box] at hb
    rcases hval' x y with ⟨h1, e1, i1⟩ | ⟨h1, e1⟩ <;>
      rcases hval' x (y + 1) with ⟨h2, e2, i2⟩ | ⟨h2, e2⟩ <;> simp only [e1, e2]
    · rw [br_neg (by rw [mem_ver, hmemC]; tauto), br_pos (by omega)]; rfl
    · rw [br_neg (by rw [mem_ver, hmemC]; tauto), br_pos (by omega)]; rfl
    · rw [br_neg (by rw [mem_ver, hmemC, hmemC]; tauto), br_pos (by omega)]; rfl
    · by_cases h : y + 1 ≤ n
      · rw [br_pos (by rw [mem_ver, hmemC, hmemC]; refine ⟨⟨by omega, h1⟩, ⟨by omega, h2⟩⟩), br_pos h]
        rfl
      · rw [br_neg (by rw [mem_ver, hmemC, hmemC]; omega), br_neg h]; rfl
  have dQ : ((blk C).card : ℤ) = ∑ c ∈ box n, (br (c.1 + 1 ≤ n ∧ c.2 + 1 ≤ n) -
      1 + (1 - occ P c.1 c.2) * (1 - occ P (c.1 + 1) c.2) * (1 - occ P c.1 (c.2 + 1)) *
        (1 - occ P (c.1 + 1) (c.2 + 1))) := by
    rw [card_eq_sum_br ((blk_subset _).trans hCb)]
    refine sum_congr rfl ?_
    rintro ⟨x, y⟩ hb
    rw [mem_box] at hb
    by_cases h : x + 1 ≤ n ∧ y + 1 ≤ n
    · rw [br_pos (p := x + 1 ≤ n ∧ y + 1 ≤ n) h]
      have hm : (x, y) ∈ blk C ↔
          (x, y) ∉ P ∧ (x + 1, y) ∉ P ∧ (x, y + 1) ∉ P ∧ (x + 1, y + 1) ∉ P := by
        rw [mem_blk, hmemC, hmemC, hmemC, hmemC]
        refine ⟨fun h => ⟨h.1.2, h.2.1.2, h.2.2.1.2, h.2.2.2.2⟩, fun h' => ?_⟩
        exact ⟨⟨by omega, h'.1⟩, ⟨by omega, h'.2.1⟩, ⟨by omega, h'.2.2.1⟩, ⟨by omega, h'.2.2.2⟩⟩
      rcases hval x y with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;> rcases hval x (y + 1) with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
        rcases hval (x + 1) y with ⟨h3, e3⟩ | ⟨h3, e3⟩ <;>
        rcases hval (x + 1) (y + 1) with ⟨h4, e4⟩ | ⟨h4, e4⟩ <;>
        simp only [e1, e2, e3, e4] <;> simp [hm, h1, h2, h3, h4]
    · rw [br_neg (p := x + 1 ≤ n ∧ y + 1 ≤ n) h, br_neg (by
        rw [mem_blk, hmemC, hmemC, hmemC, hmemC]; omega)]
      rcases hval' x y with ⟨h1, e1, i1⟩ | ⟨h1, e1⟩
      · omega
      rcases hval' (x + 1) y with ⟨h2, e2, i2⟩ | ⟨h2, e2⟩
      · omega
      rcases hval' x (y + 1) with ⟨h3, e3, i3⟩ | ⟨h3, e3⟩
      · omega
      rcases hval' (x + 1) (y + 1) with ⟨h4, e4, i4⟩ | ⟨h4, e4⟩
      · omega
      simp only [e1, e2, e3, e4]
      norm_num
  have k1 := card_le_cells hP
  have k2 := card_le_rest hP hn5 hn
  rw [← hC] at k2
  -- the deficit is exactly the number of diagonal blocks
  have hD : ∑ c ∈ box n, (occ P c.1 c.2 * occ P (c.1 + 1) (c.2 + 1) * (1 - occ P (c.1 + 1) c.2) *
        (1 - occ P c.1 (c.2 + 1)) +
      occ P (c.1 + 1) c.2 * occ P c.1 (c.2 + 1) * (1 - occ P c.1 c.2) *
        (1 - occ P (c.1 + 1) (c.2 + 1))) =
      (blk C).card - 2 * n * (2 * n) + 4 * P.card - 2 * (hor P).card - 2 * (ver P).card +
        (blk P).card := by
    have e : (4 : ℤ) * P.card = ∑ c ∈ box n, (occ P c.1 c.2 + occ P (c.1 + 1) c.2 +
        occ P c.1 (c.2 + 1) + occ P (c.1 + 1) (c.2 + 1)) := by
      simp only [sum_add_distrib, ← cP, ← cPh, ← cPv, ← cPd]; ring
    have e' : (2 : ℤ) * (hor P).card = ∑ c ∈ box n, (occ P c.1 c.2 * occ P (c.1 + 1) c.2 +
        occ P c.1 (c.2 + 1) * occ P (c.1 + 1) (c.2 + 1)) := by
      simp only [sum_add_distrib, ← cH, ← cH']; ring
    have e'' : (2 : ℤ) * (ver P).card = ∑ c ∈ box n, (occ P c.1 c.2 * occ P c.1 (c.2 + 1) +
        occ P (c.1 + 1) c.2 * occ P (c.1 + 1) (c.2 + 1)) := by
      simp only [sum_add_distrib, ← cV, ← cV']; ring
    rw [e, e', e'', dQ, cQ, ← bQ, ← sum_sub_distrib, ← sum_add_distrib, ← sum_sub_distrib,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rcases occ_eq P c.1 c.2 with h1 | h1 <;> rcases occ_eq P (c.1 + 1) c.2 with h2 | h2 <;>
      rcases occ_eq P c.1 (c.2 + 1) with h3 | h3 <;>
      rcases occ_eq P (c.1 + 1) (c.2 + 1) with h4 | h4 <;> rw [h1, h2, h3, h4] <;> ring
  have hD0 := sum_nonneg (s := box n) (f := fun c => occ P c.1 c.2 * occ P (c.1 + 1) (c.2 + 1) *
      (1 - occ P (c.1 + 1) c.2) * (1 - occ P c.1 (c.2 + 1)) +
      occ P (c.1 + 1) c.2 * occ P c.1 (c.2 + 1) * (1 - occ P c.1 c.2) *
        (1 - occ P (c.1 + 1) (c.2 + 1))) (fun c _ => by
    rcases occ_eq P c.1 c.2 with h1 | h1 <;> rcases occ_eq P (c.1 + 1) c.2 with h2 | h2 <;>
      rcases occ_eq P c.1 (c.2 + 1) with h3 | h3 <;>
      rcases occ_eq P (c.1 + 1) (c.2 + 1) with h4 | h4 <;> simp [h1, h2, h3, h4])
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, b0, ← cP] at dC
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, bH, ← cP, ← cPh, ← cH] at dH
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, bV, ← cP, ← cPv, ← cV] at dV
  have k1' : (P.card : ℤ) + (blk P).card ≤ (hor P).card + (ver P).card + 1 := by exact_mod_cast k1
  have k2' : (C.card : ℤ) + (blk C).card + 1 ≤ (hor C).card + (ver C).card + 1 := by exact_mod_cast k2
  rw [hD] at hD0 ⊢
  rw [dC, dH, dV] at k2'
  ring_nf at k2' hD0 ⊢
  constructor <;> linarith

/-- The Euler relation. -/
theorem euler {P : Finset (ℤ × ℤ)} (hP : AdmissibleHoleFree P) :
    (P.card : ℤ) + (blk P).card = (hor P).card + (ver P).card + 1 := by
  obtain ⟨n, hn5, hn⟩ := exists_inside P
  exact (euler_box hP hn5 hn).1

theorem no_diag {P : Finset (ℤ × ℤ)} (hP : AdmissibleHoleFree P) (x y : ℤ) :
    ¬((x, y) ∈ P ∧ (x + 1, y + 1) ∈ P ∧ (x + 1, y) ∉ P ∧ (x, y + 1) ∉ P) ∧
      ¬((x + 1, y) ∈ P ∧ (x, y + 1) ∈ P ∧ (x, y) ∉ P ∧ (x + 1, y + 1) ∉ P) := by
  obtain ⟨n, hn5, hn⟩ := exists_inside P
  have h := (euler_box hP hn5 hn).2
  rw [sum_eq_zero_iff_of_nonneg (fun c _ => by
    rcases occ_eq P c.1 c.2 with h1 | h1 <;> rcases occ_eq P (c.1 + 1) c.2 with h2 | h2 <;>
      rcases occ_eq P c.1 (c.2 + 1) with h3 | h3 <;>
      rcases occ_eq P (c.1 + 1) (c.2 + 1) with h4 | h4 <;> simp [h1, h2, h3, h4])] at h
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have hb : (x, y) ∈ box n := by have := hn _ _ h1; rw [mem_box]; omega
    have := h _ hb
    simp [occ, br_pos h1, br_pos h2, br_neg h3, br_neg h4] at this
  · rintro ⟨h1, h2, h3, h4⟩
    have hb : (x, y) ∈ box n := by have := hn _ _ h1; rw [mem_box]; omega
    have := h _ hb
    simp [occ, br_pos h1, br_pos h2, br_neg h3, br_neg h4] at this

/-- No block has exactly one diagonal pair occupied, in local coordinates. -/
theorem diag {P : Finset (ℤ × ℤ)} (hP : AdmissibleHoleFree P) (g : Frame) (a b : ℤ) :
    ¬(g.pt a b ∈ P ∧ g.pt (a + 1) (b + 1) ∈ P ∧ g.pt (a + 1) b ∉ P ∧ g.pt a (b + 1) ∉ P) := by
  have key : ∀ g : Frame, ¬(g.pt 0 0 ∈ P ∧ g.pt 1 1 ∈ P ∧ g.pt 1 0 ∉ P ∧ g.pt 0 1 ∉ P) := by
    rintro ⟨x, y, sw, r, m⟩
    have h1 := no_diag hP x y
    have h2 := no_diag hP (x - 1) y
    have h3 := no_diag hP x (y - 1)
    have h4 := no_diag hP (x - 1) (y - 1)
    rw [sub_add_cancel] at h2 h3 h4
    rw [sub_add_cancel] at h4
    cases sw <;> cases r <;> cases m <;>
      simp only [Frame.pt, sg, Bool.false_eq_true, ite_true, ite_false, mul_zero, mul_one, add_zero,
        ← sub_eq_add_neg] <;>
      first
      | (clear h2 h3 h4; tauto)
      | (clear h1 h3 h4; tauto)
      | (clear h1 h2 h4; tauto)
      | (clear h1 h2 h3; tauto)
  simpa using key (g.mv a b)

theorem diag' {P : Finset (ℤ × ℤ)} (hP : AdmissibleHoleFree P) (g : Frame) (a b : ℤ) :
    ¬(g.pt (a + 1) b ∈ P ∧ g.pt a (b + 1) ∈ P ∧ g.pt a b ∉ P ∧ g.pt (a + 1) (b + 1) ∉ P) := by
  have := diag hP (g.mv (a + 1) b).flip 0 0
  simp only [Frame.pt_flip, Frame.pt_mv] at this
  norm_num at this
  tauto

end Charge

end SquareRootLimitPolyominoSitePerimeter
