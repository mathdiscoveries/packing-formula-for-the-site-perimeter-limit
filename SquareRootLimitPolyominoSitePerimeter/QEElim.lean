/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.QETable

/-!
# Elimination of one quantifier

Quantifier-free formulas are disjunctions of conjunctions of sign conditions. For a conjunction, all
possible signs of the leading coefficients of its closed chain are tried; those for which the sign
table has a column with the required signs form the eliminated formula.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter.QE

/-- A conjunction of sign conditions. -/
abbrev Conj := List (MP × SignType)
/-- A disjunction of conjunctions of sign conditions. -/
abbrev DNF := List Conj

/-- Truth of a conjunction. -/
def HC (v : ℕ → ℝ) (c : Conj) : Prop := ∀ e ∈ c, SignType.sign (ev v e.1) = e.2
/-- Truth of a disjunction. -/
def HD (v : ℕ → ℝ) (D : DNF) : Prop := ∃ c ∈ D, HC v c

/-! ### Conjunction and negation -/

/-- The conjunction of two disjunctions. -/
def andD (D E : DNF) : DNF := D.flatMap fun c => E.map fun d => c ++ d
/-- The negation of a conjunction. -/
def negC (c : Conj) : DNF :=
  c.flatMap fun e => ([-1, 0, 1] : List SignType).flatMap fun s =>
    if s = e.2 then [] else [[(e.1, s)]]
/-- The negation of a disjunction. -/
def negD (D : DNF) : DNF := D.foldr (fun c E => andD (negC c) E) [[]]

theorem HD_andD (v : ℕ → ℝ) (D E : DNF) : HD v (andD D E) ↔ HD v D ∧ HD v E := by
  simp only [HD, andD, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, d, hd, rfl⟩, h⟩
    exact ⟨⟨c, hc, fun e he => h e (by simp [he])⟩, ⟨d, hd, fun e he => h e (by simp [he])⟩⟩
  · rintro ⟨⟨c, hc, h1⟩, ⟨d, hd, h2⟩⟩
    exact ⟨_, ⟨c, hc, d, hd, rfl⟩, fun e he => (List.mem_append.1 he).elim (h1 e) (h2 e)⟩

theorem HD_negC (v : ℕ → ℝ) (c : Conj) : HD v (negC c) ↔ ¬ HC v c := by
  have h3 : ∀ s : SignType, s ∈ ([-1, 0, 1] : List SignType) := by decide
  simp only [HD, HC, negC, List.mem_flatMap, not_forall]
  constructor
  · rintro ⟨d, ⟨e, he, s, -, hd⟩, h⟩
    split_ifs at hd with h1
    · simp at hd
    · rw [List.mem_singleton.1 hd] at h
      exact ⟨e, he, fun h2 => h1 ((h (e.1, s) (by simp)).symm.trans h2)⟩
  · rintro ⟨e, he, h⟩
    refine ⟨[(e.1, SignType.sign (ev v e.1))], ⟨e, he, SignType.sign (ev v e.1), h3 _, ?_⟩, by simp⟩
    rw [ite_eq_right h]; simp

theorem HD_negD (v : ℕ → ℝ) (D : DNF) : HD v (negD D) ↔ ¬ HD v D := by
  induction D with
  | nil => simp [HD, HC, negD]
  | cons c D ih =>
    have : negD (c :: D) = andD (negC c) (negD D) := rfl
    rw [this, HD_andD, ih, HD_negC, ← not_or]
    simp [HD]

/-! ### The quantifier -/

/-- All ways to give signs to the members of a list. -/
def assigns (B : List MP) : List Conj :=
  B.foldr (fun b T => T.flatMap fun l => [(b, -1) :: l, (b, 0) :: l, (b, 1) :: l]) [[]]
/-- The closed chain of the polynomials in a conjunction. -/
def chainC (c : Conj) : List UP := chain (c.map fun e => coefs e.1)
/-- Whether the conjunction holds somewhere on the line, for given signs of the coefficients. -/
def Good (c : Conj) (σ : Conj) : Prop :=
  ∃ d ∈ splice none (table σ (chainC c)), ∀ e ∈ c, look d.2 (coefs e.1) = e.2
instance (c σ : Conj) : Decidable (Good c σ) := by unfold Good; infer_instance
/-- Elimination of a quantifier before a conjunction. -/
def elimC (c : Conj) : DNF :=
  (assigns ((chainC c).map fun p => p.headI)).flatMap fun σ => if Good c σ then [σ] else []
/-- Elimination of a quantifier before a disjunction. -/
def elimD (D : DNF) : DNF := D.flatMap elimC

theorem mem_assigns {B : List MP} {σ : Conj} : σ ∈ assigns B ↔ σ.map Prod.fst = B := by
  induction B generalizing σ with
  | nil => simp [assigns]
  | cons b B ih =>
    have : assigns (b :: B) =
        (assigns B).flatMap fun l => [(b, -1) :: l, (b, 0) :: l, (b, 1) :: l] := rfl
    rw [this, List.mem_flatMap]
    constructor
    · rintro ⟨l, hl, h⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp [ih.1 hl]
    · intro h
      cases σ with
      | nil => simp at h
      | cons e σ =>
        obtain ⟨a, s⟩ := e
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        refine ⟨σ, ih.2 h, ?_⟩
        cases s <;> simp

theorem lc_of_HC {v : ℕ → ℝ} {σ : Conj} (h : HC v σ) {p : UP} (hp : p.headI ∈ σ.map Prod.fst) :
    lc σ p = SignType.sign (ev v p.headI) := by
  unfold lc
  generalize p.headI = a at hp
  induction σ with
  | nil => simp at hp
  | cons e σ ih =>
    simp only [look, List.foldr_cons] at *
    split_ifs with h1
    · rw [← h1, h e (by simp)]
    · refine ih (fun e he => h e (by simp [he])) ?_
      rw [List.map_cons, List.mem_cons] at hp
      exact hp.resolve_left fun h => h1 h.symm

theorem HD_elimC (v : ℕ → ℝ) (c : Conj) : HD v (elimC c) ↔ ∃ x : ℝ, HC (cns x v) c := by
  have hsub : ∀ e ∈ c, coefs e.1 ∈ chainC c := fun e he =>
    subset_chain (List.mem_map.2 ⟨e, he, rfl⟩)
  have key : ∀ σ ∈ assigns ((chainC c).map fun p => p.headI), HC v σ →
      (Good c σ ↔ ∃ x : ℝ, HC (cns x v) c) := by
    intro σ hσ h
    have h1 := cols_spec (v := v) (σ := σ) (chainC c) (down_chain _)
      (fun q hq => lc_of_HC h (by rw [mem_assigns.1 hσ]; exact List.mem_map.2 ⟨q, hq, rfl⟩))
      (fun q t => ∀ e ∈ c, coefs e.1 = q → t = e.2)
    constructor
    · rintro ⟨d, hd, h2⟩
      obtain ⟨x, hx⟩ := h1.1 ⟨d, hd, fun q _ e he hq => hq ▸ h2 e he⟩
      exact ⟨x, fun e he => by rw [← pv_coefs]; exact hx _ (hsub e he) e he rfl⟩
    · rintro ⟨x, hx⟩
      obtain ⟨d, hd, h2⟩ := h1.2 ⟨x, fun q _ e he hq => by
        rw [← hq, pv_coefs]; exact hx e he⟩
      exact ⟨d, hd, fun e he => h2 _ (hsub e he) e he rfl⟩
  constructor
  · rintro ⟨σ, hσ, h⟩
    obtain ⟨σ', h1, h2⟩ := List.mem_flatMap.1 hσ
    split_ifs at h2 with h3
    · rw [List.mem_singleton.1 h2] at h
      exact (key σ' h1 h).1 h3
    · simp at h2
  · intro h
    set B := (chainC c).map fun p => p.headI with hB
    have h1 : B.map (fun b => (b, SignType.sign (ev v b))) ∈ assigns B :=
      mem_assigns.2 (by simp [Function.comp_def])
    have h2 : HC v (B.map fun b => (b, SignType.sign (ev v b))) := by
      intro e he
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 he
      rfl
    refine ⟨_, List.mem_flatMap.2 ⟨_, h1, ?_⟩, h2⟩
    rw [ite_eq_left ((key _ h1 h2).2 h)]
    simp

theorem HD_elimD (v : ℕ → ℝ) (D : DNF) : HD v (elimD D) ↔ ∃ x : ℝ, HD (cns x v) D := by
  have : HD v (elimD D) ↔ ∃ c ∈ D, HD v (elimC c) := by
    simp only [HD, elimD, List.mem_flatMap]
    exact ⟨fun ⟨d, ⟨c, hc, hd⟩, h⟩ => ⟨c, hc, d, hd, h⟩, fun ⟨c, hc, d, hd, h⟩ => ⟨d, ⟨c, hc, hd⟩, h⟩⟩
  rw [this]
  simp only [HD_elimC]
  exact ⟨fun ⟨c, hc, x, h⟩ => ⟨x, c, hc, h⟩, fun ⟨x, c, hc, h⟩ => ⟨c, hc, x, h⟩⟩

/-! ### Closed formulas -/

/-- The number of constants with the given sign. -/
def cnt (b : Bool) (p : MP) : ℕ := (p.flatMap fun m => if m = (b, []) then [0] else []).length
/-- The sign of a polynomial where all variables are `0`. -/
def sgn0 (p : MP) : SignType :=
  if cnt true p < cnt false p then 1 else if cnt false p < cnt true p then -1 else 0
/-- Truth of a disjunction where all variables are `0`. -/
def Closed (D : DNF) : Prop := ∃ c ∈ D, ∀ e ∈ c, sgn0 e.1 = e.2
instance (D : DNF) : Decidable (Closed D) := by unfold Closed; infer_instance

theorem sgn0_eq (p : MP) : sgn0 p = SignType.sign (ev (fun _ => 0) p) := by
  have h : ev (fun _ => 0) p = (cnt false p : ℝ) - cnt true p := by
    induction p with
    | nil => simp [cnt]
    | cons m p ih =>
      have e : ∀ b, cnt b (m :: p) = (if m = (b, []) then 1 else 0) + cnt b p := by
        intro b
        simp only [cnt, List.flatMap_cons, List.length_append]
        split_ifs <;> simp
      rw [ev_cons, ih, e, e]
      obtain ⟨b, m⟩ := m
      cases m <;> cases b <;> simp [mval] <;> ring
  rw [h, sgn0]
  split_ifs with h1 h2
  · rw [sign_pos (sub_pos.2 (by exact_mod_cast h1))]
  · rw [sign_neg (sub_neg.2 (by exact_mod_cast h2))]
  · rw [show cnt false p = cnt true p by omega]; simp

theorem closed_iff (D : DNF) : Closed D ↔ HD (fun _ => 0) D := by
  simp only [Closed, HD, HC, sgn0_eq]

/-! ### These functions are primitive recursive -/

section
variable {α : Type*} [Primcodable α]

theorem pr_andD {f g : α → DNF} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => andD (f a) (g a) :=
  Primrec.comp (f := fun x : DNF × DNF => andD x.1 x.2) (by
      unfold andD
      exact pr_flatMap Primrec.fst
        (pr_map (pr_snd Primrec.fst) (pr_append (pr_snd Primrec.fst) Primrec.snd))) (hf.pair hg)

theorem pr_negD {f : α → DNF} (hf : Primrec f) : Primrec fun a => negD (f a) :=
  Primrec.comp (f := negD) (by
      unfold negD negC
      exact pr_foldr pr_id (Primrec.const _)
        (pr_andD
          (pr_flatMap (pr_fst Primrec.snd)
            (pr_flatMap (Primrec.const _)
              (pr_ite (pr_decide_eq Primrec.snd (pr_snd (pr_snd Primrec.fst))) (Primrec.const _)
                (pr_cons (pr_cons (pr_pair (pr_fst (pr_snd Primrec.fst)) Primrec.snd) (Primrec.const _))
                  (Primrec.const _)))))
          (pr_snd Primrec.snd))) hf

theorem pr_chainC {f : α → Conj} (hf : Primrec f) : Primrec fun a => chainC (f a) :=
  Primrec.comp (f := chainC) (by
      unfold chainC
      exact pr_chain (pr_map pr_id (pr_coefs (pr_fst Primrec.snd)))) hf

theorem pr_good : Primrec fun x : Conj × Conj => decide (Good x.1 x.2) := by
  have h : Primrec fun x : Conj × Conj => splice none (table x.2 (chainC x.1)) :=
    pr_cols (pr_snd pr_id) (pr_chainC Primrec.fst)
  exact pr_decide_exists (p := fun (x : Conj × Conj) d => ∀ e ∈ x.1, look d.2 (coefs e.1) = e.2)
    h (
      pr_decide_all (pr_fst Primrec.fst)
        (pr_decide_eq (pr_look (pr_snd (pr_snd Primrec.fst)) (pr_coefs (pr_fst Primrec.snd))) (pr_snd Primrec.snd)))

theorem pr_elimC : Primrec elimC := by
  have h : Primrec fun c : Conj => assigns ((chainC c).map fun p => p.headI) := by
    unfold assigns
    exact pr_foldr (pr_map (pr_chainC pr_id) (pr_headI Primrec.snd)) (Primrec.const _)
      (pr_flatMap (pr_snd Primrec.snd)
        (pr_cons (pr_cons (pr_pair (pr_fst (pr_snd Primrec.fst)) (Primrec.const _)) Primrec.snd)
          (pr_cons (pr_cons (pr_pair (pr_fst (pr_snd Primrec.fst)) (Primrec.const _)) Primrec.snd)
            (pr_cons (pr_cons (pr_pair (pr_fst (pr_snd Primrec.fst)) (Primrec.const _)) Primrec.snd)
              (Primrec.const _)))))
  exact pr_flatMap (g := fun c σ => if Good c σ then [σ] else []) h
    (pr_ite pr_good (pr_cons Primrec.snd (Primrec.const _)) (Primrec.const _))

theorem pr_elimD {f : α → DNF} (hf : Primrec f) : Primrec fun a => elimD (f a) :=
  pr_flatMap (g := fun _ c => elimC c) hf (pr_elimC.comp Primrec.snd)

theorem pr_sgn0 {f : α → MP} (hf : Primrec f) : Primrec fun a => sgn0 (f a) :=
  Primrec.comp (f := sgn0) (by
      unfold sgn0 cnt
      exact pr_ite
        (pr_decide_lt
          (pr_length
            (pr_flatMap pr_id
              (pr_ite (pr_decide_eq Primrec.snd (Primrec.const _)) (Primrec.const _) (Primrec.const _))))
          (pr_length
            (pr_flatMap pr_id
              (pr_ite (pr_decide_eq Primrec.snd (Primrec.const _)) (Primrec.const _) (Primrec.const _)))))
        (Primrec.const _)
        (pr_ite
          (pr_decide_lt
            (pr_length
              (pr_flatMap pr_id
                (pr_ite (pr_decide_eq Primrec.snd (Primrec.const _)) (Primrec.const _) (Primrec.const _))))
            (pr_length
              (pr_flatMap pr_id
                (pr_ite (pr_decide_eq Primrec.snd (Primrec.const _)) (Primrec.const _) (Primrec.const _)))))
          (Primrec.const _) (Primrec.const _))) hf

theorem pr_closed : Primrec fun D : DNF => decide (Closed D) :=
  pr_decide_exists (p := fun (_ : DNF) (c : Conj) => ∀ e ∈ c, sgn0 e.1 = e.2) (pr_id) (
      pr_decide_all Primrec.snd (pr_decide_eq (pr_sgn0 (pr_fst Primrec.snd)) (pr_snd Primrec.snd)))
end

end SquareRootLimitPolyominoSitePerimeter.QE
