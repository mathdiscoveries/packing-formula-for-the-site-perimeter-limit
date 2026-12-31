/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.QEElim
public import Mathlib.Computability.RE
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Tarski's theorem

First-order formulas over the ordered field of the real numbers with integer coefficients, with
quantifier elimination. Truth of a formula is a computable predicate, and a real number that is
definable without parameters is algebraic. The constructors of formulas are primitive recursive.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter.QE

/-- Formulas; `ex` binds the variable `0` and moves the others up by one. -/
inductive Fm
  /-- The polynomial has the given sign. -/
  | atom (p : MP) (s : SignType)
  /-- Negation. -/
  | neg (φ : Fm)
  /-- Conjunction. -/
  | and (φ ψ : Fm)
  /-- Existence. -/
  | ex (φ : Fm)

namespace Fm

/-- Truth of a formula over the real numbers. -/
def Holds : Fm → (ℕ → ℝ) → Prop
  | atom p s, v => SignType.sign (ev v p) = s
  | neg φ, v => ¬ φ.Holds v
  | and φ ψ, v => φ.Holds v ∧ ψ.Holds v
  | ex φ, v => ∃ x : ℝ, φ.Holds (cns x v)

/-- The quantifier-free form. -/
def qe : Fm → DNF
  | atom p s => [[(p, s)]]
  | neg φ => negD φ.qe
  | and φ ψ => andD φ.qe ψ.qe
  | ex φ => elimD φ.qe

/-- Quantifier elimination. -/
theorem holds_iff_qe (φ : Fm) (v : ℕ → ℝ) : φ.Holds v ↔ HD v φ.qe := by
  induction φ generalizing v with
  | atom p s => simp [Holds, qe, HD, HC]
  | neg φ ih => rw [Holds, qe, HD_negD, ih]
  | and φ ψ ih1 ih2 => rw [Holds, qe, HD_andD, ih1, ih2]
  | ex φ ih => simp only [Holds, qe, HD_elimD, ih]

/-! ### Codes -/

/-- An instruction of the postfix notation: negation, conjunction, existence, or an atom. -/
abbrev Ins := Option (Option (Option (MP × SignType)))

instance : DecidableEq (MP × SignType) := inferInstance

/-- The formula in postfix notation. -/
def code : Fm → List Ins
  | atom p s => [some (some (some (p, s)))]
  | neg φ => φ.code ++ [none]
  | and φ ψ => φ.code ++ (ψ.code ++ [some none])
  | ex φ => φ.code ++ [some (some none)]

/-- One step of reading a formula, with a stack. -/
def pstep : Option (List Fm) → Ins → Option (List Fm)
  | some (φ :: T), none => some (neg φ :: T)
  | some (ψ :: φ :: T), some none => some (and φ ψ :: T)
  | some (φ :: T), some (some none) => some (ex φ :: T)
  | some T, some (some (some a)) => some (atom a.1 a.2 :: T)
  | _, _ => none

/-- The formula with the given code. -/
def parse (l : List Ins) : Option Fm :=
  match l.foldl pstep (some []) with
  | some [φ] => some φ
  | _ => none

theorem foldl_code (φ : Fm) (T : List Fm) : φ.code.foldl pstep (some T) = some (φ :: T) := by
  induction φ generalizing T with
  | atom p s => rw [code]; rcases T with _ | ⟨φ, _ | ⟨ψ, T⟩⟩ <;> rfl
  | neg φ ih => rw [code, List.foldl_append, ih]; rfl
  | and φ ψ ih1 ih2 => rw [code, List.foldl_append, ih1, List.foldl_append, ih2]; rfl
  | ex φ ih => rw [code, List.foldl_append, ih]; rfl

theorem parse_code (φ : Fm) : parse φ.code = some φ := by rw [parse, foldl_code]

/-- The height of the stack plus one, or `0` after a failure. -/
def ht (o : Option (List Fm)) : ℕ := (o.map fun T => T.length + 1).getD 0
/-- One step of the computation of the height. -/
def hstep (h : ℕ) (i : Ins) : ℕ :=
  if i = none ∨ i = some (some none) then (if h ≤ 1 then 0 else h)
  else if i = some none then (if h ≤ 2 then 0 else h - 1)
  else if h = 0 then 0 else h + 1

theorem ht_pstep (o : Option (List Fm)) (i : Ins) : ht (pstep o i) = hstep (ht o) i := by
  rcases o with _ | _ | ⟨φ, _ | ⟨ψ, T⟩⟩ <;> rcases i with _ | _ | _ | a <;>
    simp [pstep, ht, hstep]

theorem ht_foldl (l : List Ins) (o : Option (List Fm)) :
    ht (l.foldl pstep o) = l.foldl hstep (ht o) := by
  induction l generalizing o with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, ih, ht_pstep, List.foldl_cons]

theorem code_foldl (l : List Ins) (T : List Fm) (h : l.foldl pstep (some []) = some T) :
    T.reverse.flatMap code = l := by
  induction l using List.reverseRecOn generalizing T with
  | nil => simp at h; subst h; rfl
  | append_singleton l i ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
    generalize l.foldl pstep (some []) = o at h ih
    rcases o with _ | _ | ⟨φ, _ | ⟨ψ, U⟩⟩ <;> rcases i with _ | _ | _ | a <;>
      simp only [pstep, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
      rw [← ih _ rfl] <;> simp [code]

theorem parse_eq (l : List Ins) :
    (parse l).map code = if l.foldl hstep 1 = 2 then some l else none := by
  have h1 := ht_foldl l (some [])
  have h2 := code_foldl l
  have h3 : ht (some []) = 1 := rfl
  rw [h3] at h1
  rw [← h1, parse]
  rcases h4 : l.foldl pstep (some []) with _ | _ | ⟨φ, _ | ⟨ψ, U⟩⟩
  · simp [ht]
  · simp [ht]
  · simp [ht, ← h2 [φ] h4]
  · simp [ht]

instance : Encodable Fm := Encodable.ofLeftInjection code parse parse_code

theorem encode_eq (φ : Fm) : Encodable.encode φ = Encodable.encode φ.code := rfl

instance : Primcodable Fm where
  prim := by
    have h : Primrec fun n : ℕ => Encodable.encode ((Encodable.decode (α := List Ins) n).bind
        fun l => if l.foldl hstep 1 = 2 then some l else none) := by
      refine Primrec.encode.comp (Primrec.option_bind Primrec.decode ?_)
      show Primrec fun x : ℕ × List Ins => if x.2.foldl hstep 1 = 2 then some x.2 else none
      unfold hstep
      exact pr_ite
        (pr_decide_eq
          (pr_foldl Primrec.snd (Primrec.const _)
            (pr_ite
              (pr_decide_or (pr_decide_eq (pr_snd Primrec.snd) (Primrec.const _))
                (pr_decide_eq (pr_snd Primrec.snd) (Primrec.const _)))
              (pr_ite (pr_decide_le (pr_fst Primrec.snd) (Primrec.const _)) (Primrec.const _) (pr_fst Primrec.snd))
              (pr_ite (pr_decide_eq (pr_snd Primrec.snd) (Primrec.const _))
                (pr_ite (pr_decide_le (pr_fst Primrec.snd) (Primrec.const _)) (Primrec.const _)
                  (pr_sub (pr_fst Primrec.snd) (Primrec.const _)))
                (pr_ite (pr_decide_eq (pr_fst Primrec.snd) (Primrec.const _)) (Primrec.const _)
                  (pr_add (pr_fst Primrec.snd) (Primrec.const _))))))
          (Primrec.const _))
        (pr_some Primrec.snd) (Primrec.const _)
    refine (Primrec.nat_iff.1 h).of_eq fun n => ?_
    show _ = Encodable.encode ((Encodable.decode (α := List Ins) n).bind parse)
    rcases Encodable.decode (α := List Ins) n with _ | l
    · rfl
    · rw [Option.bind_some, Option.bind_some, ← parse_eq]
      cases parse l <;> rfl

section
variable {α : Type*} [Primcodable α]

theorem pr_code {f : α → Fm} (hf : Primrec f) : Primrec fun a => (f a).code :=
  Primrec.encode_iff.1 (Primrec.encode_iff.2 hf :)

theorem pr_of_code {f : α → Fm} (hf : Primrec fun a => (f a).code) : Primrec f :=
  Primrec.encode_iff.1 (Primrec.encode_iff.2 hf :)

theorem pr_atom {f : α → MP} {g : α → SignType} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => atom (f a) (g a) := pr_of_code (by
        unfold code
        exact pr_cons (pr_some (pr_some (pr_some (pr_pair hf hg)))) (Primrec.const _))
theorem pr_neg {f : α → Fm} (hf : Primrec f) : Primrec fun a => neg (f a) :=
  pr_of_code (by
      simp only [code]
      exact pr_append (pr_code hf) (Primrec.const _))
theorem pr_and {f g : α → Fm} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => and (f a) (g a) :=
  pr_of_code (by
      simp only [code]
      exact pr_append (pr_code hf) (pr_append (pr_code hg) (Primrec.const _)))
theorem pr_ex {f : α → Fm} (hf : Primrec f) : Primrec fun a => ex (f a) :=
  pr_of_code (by
      simp only [code]
      exact pr_append (pr_code hf) (Primrec.const _))

/-- One step of the computation of the quantifier-free form from the code. -/
def qstep (T : List DNF) (i : Ins) : List DNF :=
  if i = none then negD T.headI :: T.tail
  else if i = some none then andD T.tail.headI T.headI :: T.tail.tail
  else if i = some (some none) then elimD T.headI :: T.tail
  else [[((i.getD none).getD none).getD ([], 0)]] :: T

theorem foldl_qstep (φ : Fm) (T : List DNF) : φ.code.foldl qstep T = φ.qe :: T := by
  induction φ generalizing T with
  | atom p s => rw [code, qe]; rfl
  | neg φ ih => rw [code, List.foldl_append, ih]; rfl
  | and φ ψ ih1 ih2 => rw [code, List.foldl_append, ih1, List.foldl_append, ih2]; rfl
  | ex φ ih => rw [code, List.foldl_append, ih]; rfl

theorem pr_qe {f : α → Fm} (hf : Primrec f) : Primrec fun a => (f a).qe := by
  have h : Primrec fun a => ((f a).code.foldl qstep []).headI := by
    unfold qstep
    exact pr_headI
      (pr_foldl (pr_code hf) (Primrec.const _)
        (pr_ite (pr_decide_eq (pr_snd Primrec.snd) (Primrec.const _))
          (pr_cons (pr_negD (pr_headI (pr_fst Primrec.snd))) (pr_tail (pr_fst Primrec.snd)))
          (pr_ite (pr_decide_eq (pr_snd Primrec.snd) (Primrec.const _))
            (pr_cons (pr_andD (pr_headI (pr_tail (pr_fst Primrec.snd))) (pr_headI (pr_fst Primrec.snd)))
              (pr_tail (pr_tail (pr_fst Primrec.snd))))
            (pr_ite (pr_decide_eq (pr_snd Primrec.snd) (Primrec.const _))
              (pr_cons (pr_elimD (pr_headI (pr_fst Primrec.snd))) (pr_tail (pr_fst Primrec.snd)))
              (pr_cons
                (pr_cons
                  (pr_cons
                    (pr_getD (pr_getD (pr_getD (pr_snd Primrec.snd) (Primrec.const _)) (Primrec.const _))
                      (Primrec.const _))
                    (Primrec.const _))
                  (Primrec.const _))
                (pr_fst Primrec.snd))))))
  exact h.of_eq fun a => by rw [foldl_qstep]; rfl

end

/-- Truth where all free variables are `0` is a primitive recursive predicate. -/
theorem primrecPred_holds : PrimrecPred fun φ : Fm => φ.Holds fun _ => 0 := by
  have h : PrimrecPred fun φ : Fm => Closed φ.qe :=
    Primrec.primrecPred (pr_closed.comp (pr_qe Primrec.id))
  exact h.of_eq fun φ => by rw [closed_iff, holds_iff_qe]

/-- **Tarski's theorem.** -/
theorem decidable : ComputablePred fun φ : Fm => φ.Holds fun _ => 0 :=
  primrecPred_holds.computablePred

/-- The form for a computable family of formulas. -/
theorem decidable_family {α : Type*} [Primcodable α] {f : α → Fm} (hf : Computable f) :
    ComputablePred fun a => (f a).Holds fun _ => 0 := by
  classical
  exact Computable.computablePred (decidable.decide.comp hf)

/-! ### Definable numbers -/

/-- The polynomial in the variable `0` where the other variables are `0`. -/
noncomputable def poly (p : MP) : Polynomial ℤ :=
  (p.map fun m => (if m.1 then -1 else 1) *
    (m.2.map fun i => if i = 0 then Polynomial.X else 0).prod).sum

theorem aeval_poly (p : MP) (y : ℝ) : Polynomial.aeval y (poly p) = ev (cns y fun _ => 0) p := by
  have h : ∀ l : List ℕ,
      Polynomial.aeval y (l.map fun i => if i = 0 then (Polynomial.X : Polynomial ℤ) else 0).prod =
        (l.map (cns y fun _ => 0)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih => rw [List.map_cons, List.prod_cons, map_mul, ih]; cases i <;> simp
  induction p with
  | nil => simp [poly]
  | cons m p ih =>
    have e : poly (m :: p) = (if m.1 then -1 else 1) *
      (m.2.map fun i => if i = 0 then Polynomial.X else 0).prod + poly p := by simp [poly]
    rw [e, map_add, ih, map_mul, h, ev_cons, mval]
    rcases m with ⟨_ | _, m⟩ <;> simp

open Filter Topology in
/-- Near a number that is not algebraic, a formula does not change its truth value. -/
theorem eventually_holds_iff {x : ℝ} (hx : ¬ IsAlgebraic ℚ x) (φ : Fm) :
    ∀ᶠ y in 𝓝 x, (φ.Holds (cns y fun _ => 0) ↔ φ.Holds (cns x fun _ => 0)) := by
  have h1 : ∀ p : MP, ∀ᶠ y in 𝓝 x, SignType.sign (ev (cns y fun _ => 0) p) =
      SignType.sign (ev (cns x fun _ => 0) p) := by
    intro p
    simp only [← aeval_poly]
    by_cases h0 : poly p = 0
    · simp [h0]
    have hc : ContinuousAt (fun y : ℝ => Polynomial.aeval y (poly p)) x :=
      ((poly p).continuous_aeval).continuousAt
    have hne : Polynomial.aeval x (poly p) ≠ 0 := fun h =>
      hx ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).1 ⟨poly p, h0, h⟩)
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
      rw [sign_neg h, sign_neg hy]
    · filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
      rw [sign_pos h, sign_pos hy]
  have h2 : ∀ c : Conj, ∀ᶠ y in 𝓝 x, (HC (cns y fun _ => 0) c ↔ HC (cns x fun _ => 0) c) := by
    intro c
    induction c with
    | nil => simp [HC]
    | cons e c ih =>
      filter_upwards [h1 e.1, ih] with y h3 h4
      simp only [HC, List.forall_mem_cons, h3] at *
      rw [h4]
  simp only [holds_iff_qe]
  induction φ.qe with
  | nil => simp [HD]
  | cons c D ih =>
    filter_upwards [h2 c, ih] with y h3 h4
    simp only [HD, List.exists_mem_cons_iff] at *
    rw [h3, h4]

open Filter Topology in
/-- A real number that is definable without parameters is algebraic. -/
theorem algebraic (φ : Fm) (x : ℝ) (h : ∀ y, φ.Holds (cns y fun _ => 0) ↔ y = x) :
    IsAlgebraic ℚ x := by
  by_contra hx
  have h1 := (eventually_holds_iff hx φ).filter_mono (nhdsWithin_le_nhds (s := {x}ᶜ))
  obtain ⟨y, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact h3 ((h y).1 (h2.2 ((h x).2 rfl)))

open Filter Topology in
/-- The end of a definable half-line is algebraic. -/
theorem algebraic_of_le (φ : Fm) (x : ℝ) (h : ∀ y, φ.Holds (cns y fun _ => 0) ↔ y ≤ x) :
    IsAlgebraic ℚ x := by
  by_contra hx
  have h1 := (eventually_holds_iff hx φ).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi x))
  obtain ⟨y, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact absurd ((h y).1 (h2.2 ((h x).2 le_rfl))) (not_le.2 h3)

open Filter Topology in
/-- The end of a definable open half-line is algebraic. -/
theorem algebraic_of_lt (φ : Fm) (x : ℝ) (h : ∀ y, φ.Holds (cns y fun _ => 0) ↔ y < x) :
    IsAlgebraic ℚ x := by
  by_contra hx
  have h1 := (eventually_holds_iff hx φ).filter_mono (nhdsWithin_le_nhds (s := Set.Iio x))
  obtain ⟨y, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact lt_irrefl x ((h x).1 (h2.1 ((h y).2 h3)))

end Fm

end SquareRootLimitPolyominoSitePerimeter.QE
