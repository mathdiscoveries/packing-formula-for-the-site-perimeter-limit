/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.QEFormula

/-!
# Writing formulas

Further connectives, comparisons of polynomials, finite conjunctions and disjunctions, and blocks of
quantifiers, each with its meaning and a closure rule for primitive recursive families of formulas.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter.QE

/-- The difference of two polynomials. -/
def subM (p q : MP) : MP := p ++ negM q
/-- The sum of a list of polynomials. -/
def sumM (l : List MP) : MP := l.foldr (fun p q => p ++ q) []

@[simp] theorem ev_subM (v : ℕ → ℝ) (p q : MP) : ev v (subM p q) = ev v p - ev v q := by
  simp [subM, sub_eq_add_neg]
@[simp] theorem ev_sumM (v : ℕ → ℝ) (l : List MP) : ev v (sumM l) = (l.map (ev v)).sum := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [List.map_cons, List.sum_cons, ← ih, ← ev_append]; rfl

namespace Fm

/-- Disjunction. -/
def or (φ ψ : Fm) : Fm := neg (and (neg φ) (neg ψ))
/-- Implication. -/
def imp (φ ψ : Fm) : Fm := neg (and φ (neg ψ))
/-- The universal quantifier. -/
def all (φ : Fm) : Fm := neg (ex (neg φ))
/-- Equality of two polynomials. -/
def eq (p q : MP) : Fm := atom (subM p q) 0
/-- Strict comparison of two polynomials. -/
def lt (p q : MP) : Fm := atom (subM p q) (-1)
/-- Comparison of two polynomials. -/
def le (p q : MP) : Fm := neg (lt q p)
/-- The true formula. -/
def tt : Fm := atom [] 0
/-- The conjunction of a list. -/
def conj (l : List Fm) : Fm := l.foldr (fun φ ψ => and φ ψ) tt
/-- The disjunction of a list. -/
def disj (l : List Fm) : Fm := l.foldr (fun φ ψ => or φ ψ) (neg tt)
/-- A block of `n` existential quantifiers. -/
def exN (n : ℕ) (φ : Fm) : Fm := (fun ψ => ex ψ)^[n] φ
/-- A block of `n` universal quantifiers. -/
def allN (n : ℕ) (φ : Fm) : Fm := (fun ψ => all ψ)^[n] φ

variable (φ ψ : Fm) (v : ℕ → ℝ)

@[simp] theorem holds_atom (p : MP) (s : SignType) :
    (atom p s).Holds v ↔ SignType.sign (ev v p) = s := .rfl
@[simp] theorem holds_neg : (neg φ).Holds v ↔ ¬ φ.Holds v := .rfl
@[simp] theorem holds_and : (and φ ψ).Holds v ↔ φ.Holds v ∧ ψ.Holds v := .rfl
@[simp] theorem holds_ex : (ex φ).Holds v ↔ ∃ x : ℝ, φ.Holds (cns x v) := .rfl
@[simp] theorem holds_or : (or φ ψ).Holds v ↔ φ.Holds v ∨ ψ.Holds v := by simp [or]; tauto
@[simp] theorem holds_imp : (imp φ ψ).Holds v ↔ (φ.Holds v → ψ.Holds v) := by simp [imp]
@[simp] theorem holds_all : (all φ).Holds v ↔ ∀ x : ℝ, φ.Holds (cns x v) := by simp [all]
@[simp] theorem holds_eq (p q : MP) : (eq p q).Holds v ↔ ev v p = ev v q := by
  simp [eq, sub_eq_zero]
@[simp] theorem holds_lt (p q : MP) : (lt p q).Holds v ↔ ev v p < ev v q := by
  simp [lt, sign_eq_neg_one_iff]
@[simp] theorem holds_le (p q : MP) : (le p q).Holds v ↔ ev v p ≤ ev v q := by simp [le]
@[simp] theorem holds_tt : tt.Holds v := by simp [tt]
@[simp] theorem holds_conj (l : List Fm) : (conj l).Holds v ↔ ∀ φ ∈ l, φ.Holds v := by
  induction l with
  | nil => simp [conj]
  | cons φ l ih => rw [List.forall_mem_cons, ← ih]; rfl
@[simp] theorem holds_disj (l : List Fm) : (disj l).Holds v ↔ ∃ φ ∈ l, φ.Holds v := by
  induction l with
  | nil => simp [disj]
  | cons φ l ih => rw [List.exists_mem_cons_iff, ← ih, ← holds_or]; rfl

/-- The valuation with `w` for the variables below `n` and the others moved up by `n`. -/
def cnsN (n : ℕ) (w v : ℕ → ℝ) : ℕ → ℝ := fun i => if i < n then w i else v (i - n)

theorem cnsN_zero (w : ℕ → ℝ) : cnsN 0 w v = v := by funext i; simp [cnsN]

theorem cnsN_succ (n : ℕ) (w : ℕ → ℝ) :
    cnsN (n + 1) w v = cnsN n w (cns (w n) v) := by
  funext i
  unfold cnsN
  rcases lt_trichotomy i n with h | rfl | h
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), show i - n = (i - (n + 1)) + 1 by omega,
      cns_succ]

theorem cnsN_cns (n : ℕ) (w : ℕ → ℝ) (x : ℝ) :
    cnsN n w (cns x v) = cnsN (n + 1) (fun i => if i = n then x else w i) v := by
  rw [cnsN_succ]
  simp only [ite_true]
  funext i
  unfold cnsN
  by_cases h : i < n
  · simp [h, h.ne]
  · simp [h]

theorem holds_exN (n : ℕ) : (exN n φ).Holds v ↔ ∃ w : ℕ → ℝ, φ.Holds (cnsN n w v) := by
  induction n generalizing v with
  | zero => simp [exN, cnsN_zero]
  | succ n ih =>
    have : exN (n + 1) φ = ex (exN n φ) := Function.iterate_succ_apply' _ _ _
    rw [this, holds_ex]
    simp only [ih]
    exact ⟨fun ⟨x, w, h⟩ => ⟨_, cnsN_cns v n w x ▸ h⟩, fun ⟨w, h⟩ => ⟨w n, w, cnsN_succ v n w ▸ h⟩⟩

theorem holds_allN (n : ℕ) : (allN n φ).Holds v ↔ ∀ w : ℕ → ℝ, φ.Holds (cnsN n w v) := by
  induction n generalizing v with
  | zero => simp [allN, cnsN_zero]
  | succ n ih =>
    have : allN (n + 1) φ = all (allN n φ) := Function.iterate_succ_apply' _ _ _
    rw [this, holds_all]
    simp only [ih]
    exact ⟨fun h w => cnsN_succ v n w ▸ h (w n) w, fun h x w => cnsN_cns v n w x ▸ h _⟩

end Fm

/-! ### Primitive recursion for formula constructors -/

section
variable {α : Type*} [Primcodable α]

theorem pr_subM {f g : α → MP} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => subM (f a) (g a) := by
      unfold subM
      exact pr_append hf (pr_negM hg)
theorem pr_sumM {f : α → List MP} (hf : Primrec f) : Primrec fun a => sumM (f a) := by
  unfold sumM
  exact pr_foldr hf (Primrec.const _) (pr_append (pr_fst Primrec.snd) (pr_snd Primrec.snd))

namespace Fm

theorem pr_or {f g : α → Fm} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => or (f a) (g a) := by
  unfold or
  exact pr_neg (pr_and (pr_neg hf) (pr_neg hg))
theorem pr_imp {f g : α → Fm} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => imp (f a) (g a) := by
      unfold imp
      exact pr_neg (pr_and hf (pr_neg hg))
theorem pr_all {f : α → Fm} (hf : Primrec f) : Primrec fun a => all (f a) := by
  unfold all
  exact pr_neg (pr_ex (pr_neg hf))
theorem pr_eq {f g : α → MP} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => eq (f a) (g a) := by
  unfold eq
  exact pr_atom (pr_subM hf hg) (Primrec.const _)
theorem pr_lt {f g : α → MP} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => lt (f a) (g a) := by
  unfold lt
  exact pr_atom (pr_subM hf hg) (Primrec.const _)
theorem pr_le {f g : α → MP} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => le (f a) (g a) := by
  unfold le lt
  exact pr_neg (pr_atom (pr_subM hg hf) (Primrec.const _))
theorem pr_conj {f : α → List Fm} (hf : Primrec f) : Primrec fun a => conj (f a) := by
  unfold conj
  exact pr_foldr hf (Primrec.const _) (pr_and (pr_fst Primrec.snd) (pr_snd Primrec.snd))
theorem pr_disj {f : α → List Fm} (hf : Primrec f) : Primrec fun a => disj (f a) := by
  unfold disj
  exact pr_foldr hf (Primrec.const _) (pr_or (pr_fst Primrec.snd) (pr_snd Primrec.snd))
theorem pr_exN {n : α → ℕ} {f : α → Fm} (hn : Primrec n) (hf : Primrec f) :
    Primrec fun a => exN (n a) (f a) := by
      unfold exN
      exact pr_iterate hn hf (pr_ex Primrec.snd)
theorem pr_allN {n : α → ℕ} {f : α → Fm} (hn : Primrec n) (hf : Primrec f) :
    Primrec fun a => allN (n a) (f a) := by
      unfold allN
      exact pr_iterate hn hf (pr_all Primrec.snd)

end Fm
end

/-- An example of a family: whether the polynomial with the given integer coefficients (as differences
of natural numbers) has a real root is decidable. -/
example : ComputablePred fun l : List (ℕ × ℕ) =>
    ∃ x : ℝ, (l.foldr (fun c r => ((c.1 : ℝ) - c.2) + r * x) 0) = 0 := by
  have h : Primrec fun l : List (ℕ × ℕ) =>
      Fm.ex (Fm.eq (l.foldr (fun c r => subM (natM c.1) (natM c.2) ++ mulM r (varM 0)) []) []) := by
    exact Fm.pr_ex
      (Fm.pr_eq
        (pr_foldr pr_id (Primrec.const _)
          (pr_append (pr_subM (pr_natM (pr_fst (pr_fst Primrec.snd))) (pr_natM (pr_snd (pr_fst Primrec.snd))))
            (pr_mulM (pr_snd Primrec.snd) (Primrec.const _))))
        (Primrec.const _))
  refine (Fm.decidable_family h.to_comp).of_eq fun l => ?_
  simp only [Fm.holds_ex, Fm.holds_eq, ev_nil]
  refine exists_congr fun x => ?_
  have : ev (cns x fun _ => 0)
      (l.foldr (fun c r => subM (natM c.1) (natM c.2) ++ mulM r (varM 0)) []) =
      l.foldr (fun c r => ((c.1 : ℝ) - c.2) + r * x) 0 := by
    induction l with
    | nil => rfl
    | cons c l ih => simp only [List.foldr_cons, ev_append, ev_mulM, ih]; simp
  rw [this]

end SquareRootLimitPolyominoSitePerimeter.QE
