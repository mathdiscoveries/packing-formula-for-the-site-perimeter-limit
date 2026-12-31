/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Lattice
public import Mathlib.Tactic.Linarith

/-!
# Filling a finite set of triangles

A finite set of lattice triangles that is connected across common sides is enlarged by the bounded
components of its complement. The result has a connected complement and no new exposed side.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Round

theorem across_across (t : Tri) : t.across.across = t := by
  obtain ⟨i, j, s⟩ := t
  cases s <;> simp [Tri.across]

theorem next_prev (t : Tri) : t.prev.next = t := by
  obtain ⟨i, j, s⟩ := t
  cases s <;> rfl

theorem prev_next (t : Tri) : t.next.prev = t := by
  obtain ⟨i, j, s⟩ := t
  cases s <;> rfl

theorem across_ne (t : Tri) : t.across ≠ t := by
  obtain ⟨i, j, s⟩ := t
  cases s <;> simp [Tri.across]

theorem next_ne (t : Tri) : t.next ≠ t := by
  obtain ⟨i, j, s⟩ := t
  cases s <;> simp [Tri.next]

theorem prev_ne (t : Tri) : t.prev ≠ t := by
  obtain ⟨i, j, s⟩ := t
  cases s <;> simp [Tri.prev]

theorem adj_across (t : Tri) : triGraph.Adj t t.across := by
  rw [triGraph, SimpleGraph.fromRel_adj]
  exact ⟨(across_ne t).symm, Or.inl (Or.inl rfl)⟩

theorem adj_next (t : Tri) : triGraph.Adj t t.next := by
  rw [triGraph, SimpleGraph.fromRel_adj]
  exact ⟨(next_ne t).symm, Or.inl (Or.inr (Or.inl rfl))⟩

theorem adj_prev (t : Tri) : triGraph.Adj t t.prev := by
  rw [triGraph, SimpleGraph.fromRel_adj]
  exact ⟨(prev_ne t).symm, Or.inl (Or.inr (Or.inr rfl))⟩

theorem adj_iff (t u : Tri) : triGraph.Adj t u ↔ u = t.across ∨ u = t.next ∨ u = t.prev := by
  constructor
  · intro h
    rw [triGraph, SimpleGraph.fromRel_adj] at h
    rcases h.2 with h | h | h | h
    · exact h
    · exact Or.inl (by rw [h, across_across])
    · exact Or.inr (Or.inr (by rw [h, prev_next]))
    · exact Or.inr (Or.inl (by rw [h, next_prev]))
  · rintro (rfl | rfl | rfl)
    · exact adj_across t
    · exact adj_next t
    · exact adj_prev t

/-- Joined by a chain of neighbours inside `S`. -/
def Joined (S : Set Tri) (a b : Tri) : Prop :=
  a ∈ S ∧ Relation.ReflTransGen (fun t u => triGraph.Adj t u ∧ u ∈ S) a b

namespace Joined

variable {S S' : Set Tri} {a b c : Tri}

theorem refl (h : a ∈ S) : Joined S a a := ⟨h, .refl⟩

theorem mem_right (h : Joined S a b) : b ∈ S := by
  rcases Relation.ReflTransGen.cases_tail h.2 with h' | ⟨c, -, h'⟩
  · exact h' ▸ h.1
  · exact h'.2

theorem step (h : Joined S a b) (hbc : triGraph.Adj b c) (hc : c ∈ S) : Joined S a c :=
  ⟨h.1, h.2.tail ⟨hbc, hc⟩⟩

theorem trans (h : Joined S a b) (h' : Joined S b c) : Joined S a c := ⟨h.1, h.2.trans h'.2⟩

theorem symm (h : Joined S a b) : Joined S b a := by
  obtain ⟨ha, h⟩ := h
  induction h with
  | refl => exact refl ha
  | @tail b c hab hbc ih =>
    have hb : b ∈ S := mem_right ⟨ha, hab⟩
    exact (((refl hbc.2).step hbc.1.symm hb)).trans ih

theorem mono (h : Joined S a b) (hS : S ⊆ S') : Joined S' a b :=
  ⟨hS h.1, Relation.ReflTransGen.mono (fun _ _ h => ⟨h.1, hS h.2⟩) _ _ h.2⟩

theorem reachable (h : Joined S a b) :
    (triGraph.induce S).Reachable ⟨a, h.1⟩ ⟨b, h.mem_right⟩ := by
  obtain ⟨ha, h⟩ := h
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail b c hab hbc ih =>
    refine ih.trans (SimpleGraph.Adj.reachable ?_)
    exact hbc.1

theorem connected {S : Set Tri} (o : Tri) (ho : o ∈ S) (h : ∀ a ∈ S, Joined S a o) :
    (triGraph.induce S).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨⟨o, ho⟩, fun a => ((h a.1 a.2).reachable).symm⟩

/-- The chain stays in the set of points joined to its start. -/
theorem self_class (h : Joined S a b) : Joined {t | Joined S a t} a b := by
  obtain ⟨ha, h⟩ := h
  induction h with
  | refl => exact refl (refl ha)
  | @tail b c hab hbc ih =>
    exact ih.step hbc.1 (step ⟨ha, hab⟩ hbc.1 hbc.2)

end Joined

/-- The triangles of one unit square are joined. -/
theorem joined_square {S : Set Tri} {i j : ℤ} (h : ∀ s, ((i, j, s) : Tri) ∈ S) (s s' : Side) :
    Joined S (i, j, s) (i, j, s') := by
  have h1 : Joined S (i, j, .S) (i, j, .E) := (Joined.refl (h _)).step (adj_next (i, j, .S)) (h _)
  have h2 : Joined S (i, j, .E) (i, j, .N) := (Joined.refl (h _)).step (adj_next (i, j, .E)) (h _)
  have h3 : Joined S (i, j, .N) (i, j, .W) := (Joined.refl (h _)).step (adj_next (i, j, .N)) (h _)
  have key : ∀ s, Joined S (i, j, .S) (i, j, s) := by
    intro s
    cases s
    · exact Joined.refl (h _)
    · exact h1
    · exact h1.trans h2
    · exact (h1.trans h2).trans h3
  exact (key s).symm.trans (key s')

theorem joined_right {S : Set Tri} {i j : ℤ} (h : ∀ s, ((i, j, s) : Tri) ∈ S)
    (h' : ∀ s, ((i + 1, j, s) : Tri) ∈ S) (s s' : Side) : Joined S (i, j, s) (i + 1, j, s') :=
  ((joined_square h s .E).step (adj_across (i, j, .E)) (h' .W)).trans (joined_square h' .W s')

theorem joined_up {S : Set Tri} {i j : ℤ} (h : ∀ s, ((i, j, s) : Tri) ∈ S)
    (h' : ∀ s, ((i, j + 1, s) : Tri) ∈ S) (s s' : Side) : Joined S (i, j, s) (i, j + 1, s') :=
  ((joined_square h s .N).step (adj_across (i, j, .N)) (h' .S)).trans (joined_square h' .S s')

theorem joined_row_nat {S : Set Tri} {i j : ℤ} (m : ℕ)
    (h : ∀ x, i ≤ x → x ≤ i + m → ∀ s, ((x, j, s) : Tri) ∈ S) (s s' : Side) :
    Joined S (i, j, s) (i + m, j, s') := by
  induction m generalizing s' with
  | zero => simpa using joined_square (h i le_rfl (by simp)) s s'
  | succ m ih =>
    have h1 := ih (fun x h1 h2 => h x h1 (by push_cast; omega)) .S
    have h2 := joined_right (h (i + m) (by omega) (by push_cast; omega))
      (h (i + m + 1) (by omega) (by push_cast; omega)) .S s'
    simpa [add_assoc] using h1.trans h2

theorem joined_col_nat {S : Set Tri} {i j : ℤ} (m : ℕ)
    (h : ∀ y, j ≤ y → y ≤ j + m → ∀ s, ((i, y, s) : Tri) ∈ S) (s s' : Side) :
    Joined S (i, j, s) (i, j + m, s') := by
  induction m generalizing s' with
  | zero => simpa using joined_square (h j le_rfl (by simp)) s s'
  | succ m ih =>
    have h1 := ih (fun x h1 h2 => h x h1 (by push_cast; omega)) .S
    have h2 := joined_up (h (j + m) (by omega) (by push_cast; omega))
      (h (j + m + 1) (by omega) (by push_cast; omega)) .S s'
    simpa [add_assoc] using h1.trans h2

theorem joined_row {S : Set Tri} {i i' j : ℤ} (hi : i ≤ i')
    (h : ∀ x, i ≤ x → x ≤ i' → ∀ s, ((x, j, s) : Tri) ∈ S) (s s' : Side) :
    Joined S (i, j, s) (i', j, s') := by
  obtain ⟨m, rfl⟩ := Int.le.dest hi
  exact joined_row_nat m h s s'

theorem joined_col {S : Set Tri} {i j j' : ℤ} (hj : j ≤ j')
    (h : ∀ y, j ≤ y → y ≤ j' → ∀ s, ((i, y, s) : Tri) ∈ S) (s s' : Side) :
    Joined S (i, j, s) (i, j', s') := by
  obtain ⟨m, rfl⟩ := Int.le.dest hj
  exact joined_col_nat m h s s'

theorem joined_row' {S : Set Tri} (i i' j : ℤ) (h : ∀ x s, ((x, j, s) : Tri) ∈ S) (s s' : Side) :
    Joined S (i, j, s) (i', j, s') := by
  rcases le_total i i' with hi | hi
  · exact joined_row hi (fun x _ _ => h x) s s'
  · exact (joined_row hi (fun x _ _ => h x) s' s).symm

theorem joined_col' {S : Set Tri} (i j j' : ℤ) (h : ∀ y s, ((i, y, s) : Tri) ∈ S) (s s' : Side) :
    Joined S (i, j, s) (i, j', s') := by
  rcases le_total j j' with hi | hi
  · exact joined_col hi (fun x _ _ => h x) s s'
  · exact (joined_col hi (fun x _ _ => h x) s' s).symm

/-- The triangles in the squares `[-N, N)²`. -/
def InBox (N : ℕ) (t : Tri) : Prop := -(N : ℤ) ≤ t.1 ∧ t.1 < N ∧ -(N : ℤ) ≤ t.2.1 ∧ t.2.1 < N

/-- The outside of a box is connected. -/
theorem joined_outside (N : ℕ) (t : Tri) (ht : ¬ InBox N t) :
    Joined {t | ¬ InBox N t} t ((N : ℤ), (N : ℤ), Side.S) := by
  obtain ⟨i, j, s⟩ := t
  have hrow : ∀ y : ℤ, (y < -N ∨ (N : ℤ) ≤ y) → ∀ x s, ((x, y, s) : Tri) ∈ {t | ¬ InBox N t} := by
    intro y hy x s
    simp only [Set.mem_ofPred_eq, InBox]
    omega
  have hcol : ∀ x : ℤ, (x < -N ∨ (N : ℤ) ≤ x) → ∀ y s, ((x, y, s) : Tri) ∈ {t | ¬ InBox N t} := by
    intro x hx y s
    simp only [Set.mem_ofPred_eq, InBox]
    omega
  by_cases hj : j < -N ∨ (N : ℤ) ≤ j
  · exact (joined_row' i N j (hrow j hj) s .S).trans (joined_col' N j N (hcol N (Or.inr le_rfl)) _ _)
  · have hi : i < -N ∨ (N : ℤ) ≤ i := by
      simp only [InBox] at ht
      omega
    exact (joined_col' i j N (hcol i hi) s .S).trans (joined_row' i N N (hrow N (Or.inr le_rfl)) _ _)

theorem joined_univ (t u : Tri) : Joined Set.univ t u :=
  (joined_row' t.1 u.1 t.2.1 (fun _ _ => Set.mem_univ _) t.2.2 .S).trans
    (joined_col' u.1 t.2.1 u.2.1 (fun _ _ => Set.mem_univ _) _ u.2.2)

/-- `C` with the bounded components of its complement, for `C` inside the box. -/
def fillSet (N : ℕ) (C : Set Tri) : Set Tri := {t | ¬ Joined Cᶜ t ((N : ℤ), (N : ℤ), Side.S)}

variable {N : ℕ} {C : Set Tri}

theorem subset_fillSet : C ⊆ fillSet N C := fun _ ht h => h.1 ht

theorem fillSet_subset_box (hC : ∀ t ∈ C, InBox N t) {t : Tri} (ht : t ∈ fillSet N C) :
    InBox N t := by
  by_contra h
  exact ht ((joined_outside N t h).mono fun u hu huC => hu (hC u huC))

/-- A side of the filled set is a side of `C`. -/
theorem mem_of_exposed {t u : Tri} (ht : t ∈ fillSet N C) (htu : triGraph.Adj t u)
    (hu : u ∉ fillSet N C) : t ∈ C := by
  by_contra h
  have hu' : Joined Cᶜ u ((N : ℤ), (N : ℤ), Side.S) := not_not.1 hu
  exact ht (((Joined.refl h).step htu hu'.1).trans hu')

theorem fillSet_compl_connected (hC : ∀ t ∈ C, InBox N t) :
    (triGraph.induce (fillSet N C)ᶜ).Connected := by
  have ho : ((N : ℤ), (N : ℤ), Side.S) ∈ Cᶜ := fun h => by
    have := hC _ h
    simp only [InBox] at this
    omega
  refine Joined.connected ((N : ℤ), (N : ℤ), Side.S) (not_not.2 (Joined.refl ho)) fun a ha => ?_
  have ha' : Joined Cᶜ a ((N : ℤ), (N : ℤ), Side.S) := not_not.1 ha
  refine (ha'.symm.self_class.mono fun u hu => ?_).symm
  exact not_not.2 (Joined.symm hu)

theorem fillSet_connected (hne : C.Nonempty) (hconn : ∀ a ∈ C, ∀ b ∈ C, Joined C a b) :
    (triGraph.induce (fillSet N C)).Connected := by
  obtain ⟨o, ho⟩ := hne
  refine Joined.connected o (subset_fillSet ho) fun a ha => ?_
  -- walk towards `o` until `C` is met
  have key : ∀ b, Relation.ReflTransGen (fun t u => triGraph.Adj t u ∧ u ∈ Set.univ) a b →
      (Joined (fillSet N C) a b ∧ Joined Cᶜ a b) ∨ Joined (fillSet N C) a o := by
    intro b hb
    by_cases haC : a ∈ C
    · exact Or.inr ((hconn a haC o ho).mono subset_fillSet)
    induction hb with
    | refl => exact Or.inl ⟨Joined.refl ha, Joined.refl haC⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨h1, h2⟩ | h
      · by_cases hc : c ∈ C
        · exact Or.inr ((h1.step hbc.1 (subset_fillSet hc)).trans
            ((hconn c hc o ho).mono subset_fillSet))
        · have h3 := h2.step hbc.1 hc
          exact Or.inl ⟨h1.step hbc.1 fun h => ha (h3.trans h), h3⟩
      · exact Or.inr h
  rcases key o (joined_univ a o).2 with h | h
  · exact h.1
  · exact h

end Round

end SquareRootLimitPolyominoSitePerimeter
