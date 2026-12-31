/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.QEPoly

/-!
# The closed chain of polynomials

A finite list of polynomials is closed under removal of the leading term, derivative and
pseudo-remainder in as many rounds as the sum of the lengths, since each operation shortens. Ordered by
length, the closure is a list in which these operations lead to later members.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter.QE

/-- One round of the closure. -/
def clStep (S : List UP) : List UP :=
  S ++ (S.map (fun p => p.tail) ++ (S.map (fun p => der p) ++ S.flatMap fun p => S.map fun q => rem p q))
/-- A bound for the lengths. -/
def lvl (S : List UP) : ℕ := S.foldr (fun p n => p.length + n) 0
/-- The closure. -/
def cl (S : List UP) : List UP := clStep^[lvl S] S
/-- The closure, ordered by decreasing length. -/
def chain (S : List UP) : List UP :=
  (List.range (lvl S + 1)).reverse.flatMap fun k =>
    (cl S).flatMap fun p => if p.length = k then [p] else []

theorem mem_clStep {S : List UP} {r : UP} : r ∈ clStep S ↔ r ∈ S ∨ (∃ p ∈ S, p.tail = r) ∨
    (∃ p ∈ S, der p = r) ∨ ∃ p ∈ S, ∃ q ∈ S, rem p q = r := by
  simp [clStep]

theorem length_le_lvl {S : List UP} {p : UP} (h : p ∈ S) : p.length ≤ lvl S := by
  induction S with
  | nil => simp at h
  | cons q S ih =>
    simp only [lvl, List.foldr_cons] at *
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

theorem subset_iter (S : List UP) (n : ℕ) {p : UP} (h : p ∈ S) : p ∈ clStep^[n] S := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact mem_clStep.2 (.inl ih)

theorem length_iter {S : List UP} {d : ℕ} (hd : ∀ p ∈ S, p.length ≤ d) (n : ℕ) :
    ∀ p ∈ clStep^[n] S, p.length ≤ d := by
  induction n with
  | zero => exact hd
  | succ n ih =>
    intro r hr
    rw [Function.iterate_succ_apply'] at hr
    rcases mem_clStep.1 hr with h | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
    · exact ih _ h
    · have := ih _ hp
      rw [List.length_tail]; omega
    · have := ih _ hp
      rw [length_der]; omega
    · have := ih _ hq
      have := length_rem_le p q
      omega

/-- Long members of the closure appear early. -/
theorem mem_iter_of_length {S : List UP} {d : ℕ} (hd : ∀ p ∈ S, p.length ≤ d) (n : ℕ) :
    ∀ (m : ℕ) (r : UP), r ∈ clStep^[m] S → d ≤ r.length + n → r ∈ clStep^[n] S := by
  induction n with
  | zero =>
    intro m
    induction m with
    | zero => intro r h _; exact h
    | succ m ih =>
      intro r hr hl
      have key : ∀ p ∈ clStep^[m] S, r.length ≤ p.length - 1 → r ∈ clStep^[0] S := by
        intro p hp h1
        have h2 := length_iter hd m p hp
        have h3 : p = [] := List.length_eq_zero_iff.1 (by omega)
        have h4 : r = [] := List.length_eq_zero_iff.1 (by omega)
        exact ih r (h4 ▸ h3 ▸ hp) hl
      rw [Function.iterate_succ_apply'] at hr
      rcases mem_clStep.1 hr with h | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
      · exact ih _ h hl
      · exact key p hp (by rw [List.length_tail])
      · exact key p hp (by rw [length_der])
      · exact key q hq (length_rem_le p q)
  | succ n ihn =>
    intro m
    induction m with
    | zero => intro r h _; exact subset_iter S _ h
    | succ m ih =>
      intro r hr hl
      have key : ∀ p ∈ clStep^[m] S, r.length ≤ p.length - 1 →
          (p ∈ clStep^[n] S → r ∈ clStep^[n + 1] S) → r ∈ clStep^[n + 1] S := by
        intro p hp h1 h
        by_cases h3 : p = []
        · have h4 : r = [] := List.length_eq_zero_iff.1 (by simpa [h3] using h1)
          exact ih r (h4 ▸ h3 ▸ hp) hl
        · have := List.length_pos_iff.2 h3
          exact h (ihn m p hp (by omega))
      rw [Function.iterate_succ_apply'] at hr
      rcases mem_clStep.1 hr with h | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ | ⟨p, hp, q, hq, rfl⟩
      · exact ih _ h hl
      · refine key p hp (by rw [List.length_tail]) fun h => ?_
        rw [Function.iterate_succ_apply']
        exact mem_clStep.2 (.inr (.inl ⟨p, h, rfl⟩))
      · refine key p hp (by rw [length_der]) fun h => ?_
        rw [Function.iterate_succ_apply']
        exact mem_clStep.2 (.inr (.inr (.inl ⟨p, h, rfl⟩)))
      · have h1 := length_rem_le p q
        refine key q hq h1 fun h => ?_
        by_cases h2 : p.length < q.length
        · rw [rem_of_lt h2] at hl ⊢
          exact ih p hp hl
        · by_cases h3 : q = []
          · have h4 : rem p q = [] := List.length_eq_zero_iff.1 (by simpa [h3] using h1)
            rw [h4, ← h3]
            exact ih q hq (by rw [h3, ← h4]; exact hl)
          · have := List.length_pos_iff.2 h3
            rw [Function.iterate_succ_apply']
            exact mem_clStep.2 (.inr (.inr (.inr ⟨p, ihn m p hp (by omega), q, h, rfl⟩)))

theorem cl_closed {S : List UP} {r : UP} (h : r ∈ clStep (cl S)) : r ∈ cl S := by
  refine mem_iter_of_length (fun p hp => length_le_lvl hp) (lvl S) (lvl S + 1) r ?_ (by omega)
  rw [Function.iterate_succ_apply']
  exact h

theorem mem_chain {S : List UP} {p : UP} : p ∈ chain S ↔ p ∈ cl S := by
  simp only [chain, List.mem_flatMap, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨k, -, q, hq, h⟩
    split_ifs at h
    · rwa [List.mem_singleton.1 h]
    · simp at h
  · intro h
    have := length_iter (fun p hp => length_le_lvl hp) (lvl S) p h
    exact ⟨p.length, by omega, p, h, by simp⟩

theorem subset_chain {S : List UP} {p : UP} (h : p ∈ S) : p ∈ chain S :=
  mem_chain.2 (subset_iter S _ h)

theorem pairwise_chain (S : List UP) : (chain S).Pairwise fun p q => q.length ≤ p.length := by
  have h1 : ∀ (k : ℕ) (p : UP), (p ∈ (cl S).flatMap fun p => if p.length = k then [p] else []) →
      p.length = k := by
    intro k p h
    obtain ⟨q, -, h⟩ := List.mem_flatMap.1 h
    split_ifs at h with h2
    · rwa [List.mem_singleton.1 h]
    · simp at h
  rw [chain, List.pairwise_flatMap]
  constructor
  · intro k _
    exact List.pairwise_of_forall_mem_list fun p hp q hq => by rw [h1 k p hp, h1 k q hq]
  · rw [List.pairwise_reverse]
    refine List.pairwise_lt_range.imp fun {a b} hab p hp q hq => ?_
    rw [h1 _ p hp, h1 _ q hq]
    exact hab.le

/-- The operations applied to the first member lead to later members, and so on down the list. -/
def Down : List UP → Prop
  | [] => True
  | p :: L => (∀ q ∈ L, q.length ≤ p.length) ∧ (p ≠ [] → p.tail ∈ L ∧ der p ∈ L) ∧
      (∀ q ∈ L, q ≠ [] → rem p q ∈ L) ∧ Down L

theorem Down.der_mem {L : List UP} (h : Down L) {q : UP} (hq : q ∈ L) (h0 : q ≠ []) : der q ∈ L := by
  induction L with
  | nil => simp at hq
  | cons p L ih =>
    rcases List.mem_cons.1 hq with rfl | hq
    · exact List.mem_cons_of_mem _ (h.2.1 h0).2
    · exact List.mem_cons_of_mem _ (ih h.2.2.2 hq)

theorem down_chain (S : List UP) : Down (chain S) := by
  have key : ∀ L pre : List UP, chain S = pre ++ L → Down L := by
    intro L
    induction L with
    | nil => intros; trivial
    | cons p L ih =>
      intro pre h
      have h1 := pairwise_chain S
      rw [h, List.pairwise_append, List.pairwise_cons] at h1
      have hp : p ∈ cl S := mem_chain.1 (h ▸ by simp)
      have h2 : ∀ r ∈ clStep (cl S), r.length < p.length → r ∈ L := by
        intro r hr hl
        have h3 := mem_chain.2 (cl_closed hr)
        rw [h, List.mem_append, List.mem_cons] at h3
        rcases h3 with h3 | rfl | h3
        · have := h1.2.2 r h3 p (by simp)
          omega
        · omega
        · exact h3
      refine ⟨h1.2.1.1, fun h0 => ?_, fun q hq h0 => ?_, ih (pre ++ [p]) (by simp [h])⟩
      · have := List.length_pos_iff.2 h0
        exact ⟨h2 _ (mem_clStep.2 (.inr (.inl ⟨p, hp, rfl⟩))) (by rw [List.length_tail]; omega),
          h2 _ (mem_clStep.2 (.inr (.inr (.inl ⟨p, hp, rfl⟩)))) (by rw [length_der]; omega)⟩
      · have hq' : q ∈ cl S := mem_chain.1 (h ▸ by simp [hq])
        have h3 := List.length_pos_iff.2 h0
        have h4 := h1.2.1.1 q hq
        have h5 := length_rem_le p q
        exact h2 _ (mem_clStep.2 (.inr (.inr (.inr ⟨p, hp, q, hq', rfl⟩)))) (by omega)
  exact key _ [] rfl

section
variable {α : Type*} [Primcodable α]

theorem pr_clStep {f : α → List UP} (hf : Primrec f) : Primrec fun a => clStep (f a) :=
  Primrec.comp (f := clStep) (by
      unfold clStep
      exact pr_append pr_id
        (pr_append (pr_map pr_id (pr_tail Primrec.snd))
          (pr_append (pr_map pr_id (pr_der Primrec.snd))
            (pr_flatMap pr_id (pr_map Primrec.fst (pr_rem (pr_snd Primrec.fst) Primrec.snd)))))) hf

theorem pr_chain {f : α → List UP} (hf : Primrec f) : Primrec fun a => chain (f a) :=
  Primrec.comp (f := chain) (by
      unfold chain cl lvl
      exact pr_flatMap
        (pr_reverse
          (pr_range
            (pr_add (pr_foldr pr_id (Primrec.const _) (pr_add (pr_length (pr_fst Primrec.snd)) (pr_snd Primrec.snd)))
              (Primrec.const _))))
        (pr_flatMap
          (pr_iterate
            (pr_foldr Primrec.fst (Primrec.const _) (pr_add (pr_length (pr_fst Primrec.snd)) (pr_snd Primrec.snd)))
            Primrec.fst (pr_clStep Primrec.snd))
          (pr_ite (pr_decide_eq (pr_length Primrec.snd) (pr_snd Primrec.fst))
            (pr_cons Primrec.snd (Primrec.const _)) (Primrec.const _)))) hf

end

end SquareRootLimitPolyominoSitePerimeter.QE
