/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ChargeRegion

/-!
# Filling the cover

The region is the set of triangles that cannot be reached from far away outside the cover. It is
finite and contains the cover, it is connected with connected complement, and an exposed side of the
region belongs to a triangle of the cover.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Charge

open Finset

variable {P : Finset (ℤ × ℤ)} {n : ℤ}

/-! ## The cover is bounded -/

theorem pt_near (hn : Inside P n) (g : Frame) {a b c d : ℤ} (hc : g.pt c d ∈ P)
    (ha : -3 ≤ a - c ∧ a - c ≤ 3) (hb : -3 ≤ b - d ∧ b - d ≤ 3) :
    (-n + 2 ≤ (g.pt a b).1 ∧ (g.pt a b).1 ≤ n - 2) ∧ (-n + 2 ≤ (g.pt a b).2 ∧ (g.pt a b).2 ≤ n - 2) := by
  have := hn (g.pt c d).1 (g.pt c d).2 hc
  rcases g with ⟨x, y, sw, r, m⟩
  cases sw <;> cases r <;> cases m <;>
    simp only [Frame.pt, sg, Bool.false_eq_true, ite_true, ite_false] at this ⊢ <;> omega

theorem tri_near (g : Frame) {i j : ℤ} {s : Side} (h : tri g = (i, j, s)) :
    ((g.pt 0 0).1 - 1 ≤ i ∧ i ≤ (g.pt 0 0).1) ∧ ((g.pt 0 0).2 - 1 ≤ j ∧ j ≤ (g.pt 0 0).2) := by
  rcases g with ⟨x, y, sw, r, m⟩
  cases sw <;> cases r <;> cases m <;>
    simp only [Frame.pt, sg, tri, Bool.false_eq_true, ite_true, ite_false, Prod.mk.injEq] at h ⊢ <;>
    omega

theorem cov_bound (hn : Inside P n) {i j : ℤ} {s : Side} (h : Cov P (i, j, s)) :
    (-n ≤ i ∧ i < n) ∧ (-n ≤ j ∧ j < n) := by
  have key : ∀ (k g : Frame) (a b c d : ℤ), tri k = (i, j, s) → k.pt 0 0 = g.pt a b → g.pt c d ∈ P →
      (-3 ≤ a - c ∧ a - c ≤ 3) → (-3 ≤ b - d ∧ b - d ≤ 3) → (-n ≤ i ∧ i < n) ∧ (-n ≤ j ∧ j < n) := by
    intro k g a b c d h1 h2 h3 h4 h5
    have h6 := pt_near hn g h3 h4 h5
    have h7 := tri_near k h1
    rw [h2] at h7
    omega
  rcases h with ⟨k, e, hk⟩ | ⟨g, hg, k, hk, e⟩
  · have hk' : ∃ c d : ℤ, k.pt c d ∈ P ∧ (-3 ≤ 0 - c ∧ 0 - c ≤ 3) ∧ (-3 ≤ 0 - d ∧ 0 - d ≤ 3) := by
      by_contra hcon
      push Not at hcon
      refine hk ⟨(zero_pt _ _ _ _).2 ⟨?_, ?_, ?_, ?_, ?_⟩, (zero_pt _ _ _ _).2 ⟨?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      · intro hin
        exact absurd (hcon _ _ hin (by omega)) (by omega)
    obtain ⟨c, d, h1, h2, h3⟩ := hk'
    exact key k k 0 0 c d e rfl h1 h2 h3
  · have h1 : g.pt 1 (-1) ∈ P := hg.1.2.2.1
    simp only [ot, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h | h | h | h | h | h
    · exact key k g 0 0 1 (-1) e (by rw [h]) h1 (by omega) (by omega)
    · exact key k g 0 1 1 (-1) e (by rw [h]; simp) h1 (by omega) (by omega)
    · exact key k g 0 1 1 (-1) e (by rw [h]; simp) h1 (by omega) (by omega)
    · exact key k g 0 1 1 (-1) e (by rw [h]; simp) h1 (by omega) (by omega)
    · exact key k g 0 2 1 (-1) e (by rw [h]; simp) h1 (by omega) (by omega)
    · exact key k g 1 1 1 (-1) e (by rw [h]; simp) h1 (by omega) (by omega)
    · exact key k g 1 1 1 (-1) e (by rw [h]; simp) h1 (by omega) (by omega)
    · exact key k g 1 2 1 (-1) e (by rw [h]; simp) h1 (by omega) (by omega)

/-! ## Moving over the squares -/

theorem int_all (p : ℤ → Prop) (h : ∀ i, p i ↔ p (i + 1)) (a b : ℤ) (ha : p a) : p b := by
  have h1 : ∀ k : ℕ, p (a + k) ∧ p (a - k) := by
    intro k
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      refine ⟨?_, ?_⟩
      · have := (h (a + k)).1 ih.1
        push_cast
        rwa [← add_assoc]
      · refine (h _).2 ?_
        push_cast
        rw [show a - ((k : ℤ) + 1) + 1 = a - k by ring]
        exact ih.2
  rcases le_total a b with hab | hab
  · have := (h1 (b - a).toNat).1
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
  · have := (h1 (a - b).toNat).2
    rwa [Int.toNat_of_nonneg (by omega), sub_sub_cancel] at this

/-- A property that passes to neighbours as long as the squares satisfy `f` spreads inside a square and
over its sides. -/
theorem spread_square {p : Tri → Prop} {i j : ℤ}
    (hp : ∀ s s', triGraph.Adj (i, j, s) (i, j, s') → p (i, j, s) → p (i, j, s')) (s₀ : Side)
    (h : p (i, j, s₀)) (s : Side) : p (i, j, s) := by
  have a1 : triGraph.Adj (i, j, .S) (i, j, .E) := (triGraph_adj _ _).2 (Or.inr (Or.inl rfl))
  have a2 : triGraph.Adj (i, j, .E) (i, j, .N) := (triGraph_adj _ _).2 (Or.inr (Or.inl rfl))
  have a3 : triGraph.Adj (i, j, .N) (i, j, .W) := (triGraph_adj _ _).2 (Or.inr (Or.inl rfl))
  have a4 : triGraph.Adj (i, j, .W) (i, j, .S) := (triGraph_adj _ _).2 (Or.inr (Or.inl rfl))
  have b1 := hp _ _ a1
  have b2 := hp _ _ a2
  have b3 := hp _ _ a3
  have b4 := hp _ _ a4
  cases s₀ <;> cases s <;> tauto

theorem adj_right (i j : ℤ) : triGraph.Adj (i, j, .E) (i + 1, j, .W) :=
  (triGraph_adj _ _).2 (Or.inl rfl)

theorem adj_up (i j : ℤ) : triGraph.Adj (i, j, .N) (i, j + 1, .S) :=
  (triGraph_adj _ _).2 (Or.inl rfl)

/-- A property that passes to all neighbours holds everywhere. -/
theorem all_tri (p : Tri → Prop) (hp : ∀ t u, triGraph.Adj t u → p t → p u) (t₀ : Tri) (h₀ : p t₀)
    (t : Tri) : p t := by
  obtain ⟨i₀, j₀, s₀⟩ := t₀
  obtain ⟨i, j, s⟩ := t
  have sq : ∀ i j s, p (i, j, s) → ∀ s', p (i, j, s') := fun i j s h =>
    spread_square (fun s s' => hp _ _) s h
  have h1 : ∀ s, p (i, j₀, s) := int_all (fun i => ∀ s, p (i, j₀, s))
    (fun i => ⟨fun h => sq _ _ .W (hp _ _ (adj_right i j₀) (h _)),
      fun h => sq _ _ .E (hp _ _ (adj_right i j₀).symm (h _))⟩) i₀ i (sq _ _ _ h₀)
  exact int_all (fun j => ∀ s, p (i, j, s))
    (fun j => ⟨fun h => sq _ _ .S (hp _ _ (adj_up i j) (h _)),
      fun h => sq _ _ .N (hp _ _ (adj_up i j).symm (h _))⟩) j₀ j h1 s

/-! ## The region -/

/-- Reached from far away without entering the cover. -/
def Esc (P : Finset (ℤ × ℤ)) (n : ℤ) : Tri → Prop :=
  Relation.ReflTransGen (fun t u => triGraph.Adj t u ∧ ¬Cov P u) (n + 1, n + 1, Side.S)

theorem not_cov_of_free (hn : Inside P n) {i j : ℤ} (h : ¬((-n ≤ i ∧ i < n) ∧ (-n ≤ j ∧ j < n)))
    (s : Side) : ¬Cov P (i, j, s) := fun hc => h (cov_bound hn hc)

theorem Esc.not_cov (hn : Inside P n) {t : Tri} (h : Esc P n t) : ¬Cov P t := by
  rcases Relation.ReflTransGen.cases_tail h with h | ⟨_, _, h⟩
  · rw [h]; exact not_cov_of_free hn (by omega) _
  · exact h.2

theorem Esc.step {t u : Tri} (h : Esc P n t) (ha : triGraph.Adj t u) (hu : ¬Cov P u) : Esc P n u :=
  Relation.ReflTransGen.tail h ⟨ha, hu⟩

theorem esc_of_free (hn : Inside P n) {i j : ℤ} (h : ¬((-n ≤ i ∧ i < n) ∧ (-n ≤ j ∧ j < n)))
    (s : Side) : Esc P n (i, j, s) := by
  have nc := fun {i j : ℤ} (h : ¬((-n ≤ i ∧ i < n) ∧ (-n ≤ j ∧ j < n))) s =>
    not_cov_of_free (P := P) hn h s
  have sq : ∀ i j s, ¬((-n ≤ i ∧ i < n) ∧ (-n ≤ j ∧ j < n)) → Esc P n (i, j, s) →
      ∀ s', Esc P n (i, j, s') := fun i j s hf h =>
    spread_square (fun s s' ha h => h.step ha (nc hf _)) s h
  have row : ∀ j, ¬(-n ≤ j ∧ j < n) → ∀ i i', (∀ s, Esc P n (i, j, s)) → ∀ s, Esc P n (i', j, s) :=
    fun j hj => int_all (fun i => ∀ s, Esc P n (i, j, s)) (fun i =>
      ⟨fun h => sq _ _ .W (by omega) ((h _).step (adj_right i j) (nc (by omega) _)),
        fun h => sq _ _ .E (by omega) ((h _).step (adj_right i j).symm (nc (by omega) _))⟩)
  have col : ∀ i, ¬(-n ≤ i ∧ i < n) → ∀ j j', (∀ s, Esc P n (i, j, s)) → ∀ s, Esc P n (i, j', s) :=
    fun i hi => int_all (fun j => ∀ s, Esc P n (i, j, s)) (fun j =>
      ⟨fun h => sq _ _ .S (by omega) ((h _).step (adj_up i j) (nc (by omega) _)),
        fun h => sq _ _ .N (by omega) ((h _).step (adj_up i j).symm (nc (by omega) _))⟩)
  have h0 : ∀ s, Esc P n (n + 1, n + 1, s) := sq _ _ .S (by omega) Relation.ReflTransGen.refl
  by_cases hj : -n ≤ j ∧ j < n
  · exact col i (by omega) _ j (row (n + 1) (by omega) _ i h0) s
  · exact row j hj _ i (col (n + 1) (by omega) _ j h0) s

open Classical in
/-- The region: everything that cannot be reached from far away. -/
noncomputable def region (P : Finset (ℤ × ℤ)) (n : ℤ) : Finset Tri :=
  (Icc (-n) (n - 1) ×ˢ (Icc (-n) (n - 1) ×ˢ univ)).filter fun t => ¬Esc P n t

theorem mem_region (hn : Inside P n) {t : Tri} : t ∈ region P n ↔ ¬Esc P n t := by
  classical
  obtain ⟨i, j, s⟩ := t
  rw [region, mem_filter, and_iff_right_iff_imp]
  intro h
  have : (-n ≤ i ∧ i < n) ∧ (-n ≤ j ∧ j < n) := by
    by_contra hf
    exact h (esc_of_free hn hf s)
  simp only [mem_product, mem_Icc, mem_univ, and_true]
  omega

theorem region_of_cov (hn : Inside P n) {t : Tri} (h : Cov P t) : t ∈ region P n :=
  (mem_region hn).2 fun he => he.not_cov hn h

theorem not_cov_of_not_region (hn : Inside P n) {t : Tri} (h : t ∉ region P n) : ¬Cov P t :=
  fun hc => h (region_of_cov hn hc)

/-- An exposed side of the region belongs to the cover. -/
theorem cov_of_exposed (hn : Inside P n) {t u : Tri} (ht : t ∈ region P n) (ha : triGraph.Adj t u)
    (hu : u ∉ region P n) : Cov P t := by
  by_contra hc
  rw [mem_region hn, not_not] at hu
  exact (mem_region hn).1 ht (hu.step ha.symm hc)

theorem region_coconn (hn : Inside P n) :
    (triGraph.induce ((region P n : Set Tri)ᶜ)).Connected := by
  have hm : ∀ t, t ∈ ((region P n : Set Tri)ᶜ) ↔ Esc P n t := by
    intro t
    rw [Set.mem_compl_iff, mem_coe, mem_region hn, not_not]
  have h0 : Esc P n (n + 1, n + 1, Side.S) := Relation.ReflTransGen.refl
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨_, (hm _).2 h0⟩, ?_⟩
  rintro ⟨t, ht⟩
  have ht' := (hm t).1 ht
  induction ht' with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail b c h1 h2 ih =>
    exact (ih ((hm b).2 h1)).trans (SimpleGraph.Adj.reachable h2.1)

/-! ## The region is connected -/

/-- Joined inside the region. -/
def Rc (P : Finset (ℤ × ℤ)) (n : ℤ) (t u : Tri) : Prop :=
  ∃ (ht : t ∈ (region P n : Set Tri)) (hu : u ∈ (region P n : Set Tri)),
    (triGraph.induce (region P n : Set Tri)).Reachable ⟨t, ht⟩ ⟨u, hu⟩

theorem Rc.symm {t u : Tri} (h : Rc P n t u) : Rc P n u t := ⟨h.2.1, h.1, h.2.2.symm⟩

theorem Rc.trans {t u v : Tri} (h : Rc P n t u) (h' : Rc P n u v) : Rc P n t v :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

theorem rc_adj (hn : Inside P n) {t u : Tri} (ht : Cov P t) (hu : Cov P u) (h : triGraph.Adj t u) :
    Rc P n t u :=
  ⟨region_of_cov hn ht, region_of_cov hn hu, SimpleGraph.Adj.reachable h⟩

/-- The eight frames at a cell come from one of them by turns and flips. -/
theorem same_cell {g h : Frame} (e : g.pt 0 0 = h.pt 0 0) : g = h ∨ g = h.flip ∨ g = h.turn ∨
    g = h.turn.flip ∨ g = h.flip.turn ∨ g = h.flip.turn.flip ∨ g = h.turn.flip.turn ∨
    g = h.turn.flip.turn.flip := by
  rcases g with ⟨x, y, sw, r, m⟩
  rcases h with ⟨x', y', sw', r', m'⟩
  rw [Frame.pt_zero, Frame.pt_zero, Prod.mk.injEq] at e
  obtain ⟨h1, h2⟩ := e
  simp only at h1 h2
  subst h1 h2
  cases sw <;> cases r <;> cases m <;> cases sw' <;> cases r' <;> cases m' <;>
    simp [Frame.flip, Frame.turn]

theorem fil_of_ne {h : Frame} (hz : ¬Zero P (h.pt 0 0)) : Fil P h := fun hh => hz hh.1

theorem rc_flip (hn : Inside P n) {h : Frame} (hz : ¬Zero P (h.pt 0 0)) :
    Rc P n (tri h) (tri h.flip) :=
  rc_adj hn (cov_of_fil (fil_of_ne hz)) (cov_of_fil (fil_of_ne (by simpa using hz))) (adj_flip h)

theorem rc_turn (hn : Inside P n) {h : Frame} (hz : ¬Zero P (h.pt 0 0)) :
    Rc P n (tri h) (tri h.turn) :=
  rc_adj hn (cov_of_fil (fil_of_ne hz)) (cov_of_fil (fil_of_ne (by simpa using hz))) (adj_turn h)

/-- All triangles around a cell that is not a zero are joined. -/
theorem rc_same (hn : Inside P n) {g h : Frame} (e : g.pt 0 0 = h.pt 0 0) (hz : ¬Zero P (h.pt 0 0)) :
    Rc P n (tri h) (tri g) := by
  have f : ∀ k : Frame, k.pt 0 0 = h.pt 0 0 → Rc P n (tri k) (tri k.flip) :=
    fun k hk => rc_flip hn (by rwa [hk])
  have t : ∀ k : Frame, k.pt 0 0 = h.pt 0 0 → Rc P n (tri k) (tri k.turn) :=
    fun k hk => rc_turn hn (by rwa [hk])
  have h1 := f h rfl
  have h2 := t h rfl
  have h3 := h2.trans (f h.turn (by simp))
  have h4 := h1.trans (t h.flip (by simp))
  rcases same_cell e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1.trans h1.symm
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h4.trans (f _ (by simp))
  · exact h3.trans (t _ (by simp))
  · exact (h3.trans (t _ (by simp))).trans (f _ (by simp))

theorem rc_nbr (hn : Inside P n) {g h : Frame} (hd : h.pt 0 0 ∈ nbrs (g.pt 0 0))
    (hg : ¬Zero P (g.pt 0 0)) (hh : ¬Zero P (h.pt 0 0)) : Rc P n (tri g) (tri h) := by
  obtain ⟨k, -, h1, h2⟩ := Frame.exists_of_nbr hd false
  have a1 := rc_same hn (g := k) h1 hg
  have a2 := rc_same hn (g := k.other) (h := h) (by rw [Frame.pt_other]; simpa using h2) hh
  rw [tri_other] at a2
  exact a1.trans a2.symm

theorem region_conn (hP : AdmissibleHoleFree P) (hn : Inside P n) :
    (triGraph.induce (region P n : Set Tri)).Connected := by
  obtain ⟨c₀, hc₀⟩ := hP.nonempty
  let hub : ℤ × ℤ → Frame := fun c => ⟨c.1, c.2, false, false, false⟩
  have hub_pt : ∀ c, (hub c).pt 0 0 = c := fun c => Frame.pt_zero _
  have nz : ∀ c ∈ P, ¬Zero P c := fun c hc hz => hz.1 hc
  have cells : ∀ (a b : (P : Set (ℤ × ℤ))) (_ : (cellGraph.induce (P : Set (ℤ × ℤ))).Walk a b),
      Rc P n (tri (hub a)) (tri (hub b)) := by
    intro a b w
    induction w with
    | @nil u => exact rc_same hn rfl (by rw [hub_pt]; exact nz _ u.2)
    | @cons u v _ h _ ih =>
      refine (rc_nbr hn ?_ ?_ ?_).trans ih
      · rw [hub_pt, hub_pt]; exact (cellGraph_adj _ _).1 h
      · rw [hub_pt]; exact nz _ u.2
      · rw [hub_pt]; exact nz _ v.2
  have cell : ∀ c ∈ P, Rc P n (tri (hub c)) (tri (hub c₀)) := by
    intro c hc
    obtain ⟨w⟩ := hP.1.preconnected ⟨c, hc⟩ ⟨c₀, hc₀⟩
    exact cells _ _ w
  -- a triangle at a cell that is not a zero
  have ne : ∀ h : Frame, ¬Zero P (h.pt 0 0) → Rc P n (tri h) (tri (hub c₀)) := by
    intro h hz
    by_cases hc : h.pt 0 0 ∈ P
    · exact (rc_same hn (g := hub (h.pt 0 0)) (hub_pt _) hz).trans (cell _ hc)
    · have : ∃ d ∈ nbrs (h.pt 0 0), d ∈ P := by
        by_contra hcon
        push Not at hcon
        exact hz ⟨hc, hcon⟩
      obtain ⟨d, hd, hdP⟩ := this
      refine (rc_nbr hn (h := hub d) ?_ hz ?_).trans (cell _ hdP)
      · rwa [hub_pt]
      · rw [hub_pt]; exact nz _ hdP
  have fil : ∀ h : Frame, Fil P h → Rc P n (tri h) (tri (hub c₀)) := by
    intro h hf
    by_cases hz : Zero P (h.pt 0 0)
    · have : ¬Zero P (h.other.pt 0 0) := by
        rw [Frame.pt_other]
        intro h1
        exact hf ⟨hz, by simpa using h1⟩
      rw [← tri_other]
      exact ne _ this
    · exact ne h hz
  have opn : ∀ g, Opn P g → ∀ k ∈ ot g, Rc P n (tri k) (tri (hub c₀)) := by
    intro g hg k hk
    have cv : ∀ {h : Frame}, h ∈ ot g → Cov P (tri h) := fun hh => cov_of_ot hg hh
    have c0 : Cov P (tri g) := cv (by simp [ot])
    have c1 : Cov P (tri (g.mv 0 1).turn.flip) := cv (by simp [ot])
    have c2 : Cov P (tri (g.mv 0 1).turn) := cv (by simp [ot])
    have c3 : Cov P (tri (g.mv 0 1)) := cv (by simp [ot])
    have c4 : Cov P (tri (g.mv 0 2).turn.flip) := cv (by simp [ot])
    have c5 : Cov P (tri (g.mv 1 1).flip) := cv (by simp [ot])
    have c6 : Cov P (tri (g.mv 1 1)) := cv (by simp [ot])
    have c7 : Cov P (tri (g.mv 1 2).turn.flip) := cv (by simp [ot])
    obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := hg
    have f0 : Fil P g.turn :=
      fil_of_contact (b := 1) (c := -1) (d := 1) (by simp) (by simpa using h3) (by simp)
    have r0 : Rc P n (tri g) (tri (hub c₀)) :=
      (rc_adj hn c0 (cov_of_fil f0) (adj_turn g)).trans (fil _ f0)
    have r1 : Rc P n (tri (g.mv 0 1).turn.flip) (tri (hub c₀)) := by
      refine (rc_adj hn c1 c0 ?_).trans r0
      have := adj_turn (g.mv 0 1).turn.flip
      rwa [show (g.mv 0 1).turn.flip.turn = g.other from by
          apply Frame.ext_pt <;> simp [Frame.pt_other], tri_other] at this
    have r2 : Rc P n (tri (g.mv 0 1).turn) (tri (hub c₀)) :=
      (rc_adj hn c2 c1 (adj_flip _)).trans r1
    have r3 : Rc P n (tri (g.mv 0 1)) (tri (hub c₀)) := (rc_adj hn c3 c2 (adj_turn _)).trans r2
    have r4 : Rc P n (tri (g.mv 0 2).turn.flip) (tri (hub c₀)) := by
      refine (rc_adj hn c4 c3 ?_).trans r3
      have := adj_turn (g.mv 0 2).turn.flip
      rwa [show (g.mv 0 2).turn.flip.turn = (g.mv 0 1).other from by
          apply Frame.ext_pt <;> simp [Frame.pt_other], tri_other] at this
    have r5 : Rc P n (tri (g.mv 1 1).flip) (tri (hub c₀)) := by
      refine (rc_adj hn c5 c2 ?_).trans r2
      have := adj_turn (g.mv 1 1).flip
      rwa [show (g.mv 1 1).flip.turn = (g.mv 0 1).turn.other from by
          apply Frame.ext_pt <;> simp [Frame.pt_other], tri_other] at this
    have r6 : Rc P n (tri (g.mv 1 1)) (tri (hub c₀)) := by
      refine (rc_adj hn c6 c5 (adj_flip _)).trans r5
    have r7 : Rc P n (tri (g.mv 1 2).turn.flip) (tri (hub c₀)) := by
      refine (rc_adj hn c7 c6 ?_).trans r6
      have := adj_turn (g.mv 1 2).turn.flip
      rwa [show (g.mv 1 2).turn.flip.turn = (g.mv 1 1).other from by
          apply Frame.ext_pt <;> simp [Frame.pt_other], tri_other] at this
    simp only [ot, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with h | h | h | h | h | h | h | h <;> rw [h] <;> assumption
  have cov : ∀ t, Cov P t → Rc P n t (tri (hub c₀)) := by
    rintro t (⟨h, rfl, hf⟩ | ⟨g, hg, k, hk, rfl⟩)
    · exact fil h hf
    · exact opn g hg k hk
  -- from any triangle of the region go straight towards the cover
  have hall : ∀ t, t ∈ region P n → Rc P n t (tri (hub c₀)) := by
    refine all_tri (fun t => t ∈ region P n → Rc P n t (tri (hub c₀))) ?_ (tri (hub c₀)) ?_
    · intro t u ha ht hu
      by_cases hc : Cov P u
      · exact cov u hc
      · have htR : t ∈ region P n := by
          by_contra h
          exact hc (cov_of_exposed hn hu ha.symm h)
        have h1 : Rc P n u t := ⟨hu, htR, SimpleGraph.Adj.reachable ha.symm⟩
        exact h1.trans (ht htR)
    · intro _
      exact fil _ (fil_of_ne (by rw [hub_pt]; exact nz _ hc₀))
  have h0 : tri (hub c₀) ∈ (region P n : Set Tri) :=
    region_of_cov hn (cov_of_fil (fil_of_ne (by rw [hub_pt]; exact nz _ hc₀)))
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨⟨_, h0⟩, ?_⟩
  rintro ⟨t, ht⟩
  exact (hall t ht).2.2.symm

end Charge

end SquareRootLimitPolyominoSitePerimeter
