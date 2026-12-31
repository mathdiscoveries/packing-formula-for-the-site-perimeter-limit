/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ChargeChain

/-!
# The chains and their payments

All chains form a finite set. Each of them receives, at its own zeros, the payment for the width that is
not exposed at its chosen end, and at least four units of demand in any case; both sums stay within the
budget. The number of links is at least an eighth of the perimeter up to a multiple of the budget.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Charge

open Finset ENNReal

variable {P : Finset (ℤ × ℤ)}

/-! ## The payment of one chain -/

open Classical in
/-- The end of a chain that is used: an open one if there is any. -/
noncomputable def chosen (P : Finset (ℤ × ℤ)) (t : Frame) (m : ℕ) : Frame :=
  if Opn P t then t else if Opn P (t.opp m) then t.opp m else t

theorem chosen_cases (P : Finset (ℤ × ℤ)) (t : Frame) (m : ℕ) :
    (chosen P t m = t ∨ chosen P t m = t.opp m) ∧
      (Opn P (chosen P t m) ∨ ¬Opn P t ∧ ¬Opn P (t.opp m)) := by
  unfold chosen
  split_ifs with h1 h2
  · exact ⟨Or.inl rfl, Or.inl h1⟩
  · exact ⟨Or.inr rfl, Or.inl h2⟩
  · exact ⟨Or.inl rfl, Or.inr ⟨h1, h2⟩⟩

theorem chosen_isChain {t : Frame} {m : ℕ} (h : IsChain P t m) : IsChain P (chosen P t m) m := by
  rcases (chosen_cases P t m).1 with e | e <;> rw [e]
  · exact h
  · exact h.opp

/-- The frame sits at a zero of the chain. -/
def On (t : Frame) (m : ℕ) (g : Frame) : Prop := ∃ i : ℕ, i ≤ m ∧ g.pt 0 0 = t.pt 0 (-2 * i)

theorem on_self (t : Frame) (m : ℕ) : On t m t := ⟨0, Nat.zero_le _, by simp⟩

theorem on_opp (t : Frame) (m : ℕ) : On t m (t.opp m) := ⟨m, le_rfl, by simp [Frame.pt_opp]⟩

theorem On.flip {t : Frame} {m : ℕ} {g : Frame} (h : On t m g) : On t m g.flip := by
  obtain ⟨i, hi, e⟩ := h
  exact ⟨i, hi, by simpa using e⟩

theorem on_chosen (P : Finset (ℤ × ℤ)) (t : Frame) (m : ℕ) : On t m (chosen P t m) := by
  rcases (chosen_cases P t m).1 with e | e <;> rw [e]
  · exact on_self t m
  · exact on_opp t m

theorem flip_ne (g : Frame) : g ≠ g.flip := by
  intro h
  have := congrArg Frame.mir h
  simp [Frame.flip] at this

/-- The sum of a function over the frames at a chain. -/
noncomputable def onSum (t : Frame) (m : ℕ) (f : Frame → ℝ≥0∞) : ℝ≥0∞ := ∑' g, ind (On t m g) * f g

theorem le_onSum {t : Frame} {m : ℕ} {g : Frame} (h : On t m g) (f : Frame → ℝ≥0∞) :
    f g ≤ onSum t m f := by
  have := ENNReal.le_tsum (f := fun g => ind (On t m g) * f g) g
  rwa [ind_pos h, one_mul] at this

theorem two_le_onSum {t : Frame} {m : ℕ} {g : Frame} (h : On t m g) (f : Frame → ℝ≥0∞) :
    f g + f g.flip ≤ onSum t m f := by
  have := ENNReal.sum_le_tsum (f := fun g => ind (On t m g) * f g) {g, g.flip}
  rwa [sum_pair (flip_ne g), ind_pos h, ind_pos h.flip, one_mul, one_mul] at this

/-- An end rule that pays the whole width at once. -/
def Whole (P : Finset (ℤ × ℤ)) (g : Frame) : Prop := Jag P g ∨ SglA P g ∨ SglB P g

/-- An end that is not open satisfies an end rule or is closed. -/
theorem end_cases {g : Frame} (h : Link P g) (ho : ¬Opn P g) :
    Whole P g ∨ Whole P g.flip ∨ (g.pt 1 1 ∈ P ∧ g.pt (-1) 1 ∈ P) := by
  have h' := link_flip.2 h
  unfold Opn at ho
  simp only [Whole, Jag, SglA, SglB, Frame.pt_flip, neg_neg, h, h', true_and] at ho ⊢
  tauto

/-- How a chain is paid. -/
theorem IsChain.kinds (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) {δ : ℤ × ℤ → ℕ} {r : ℤ × ℤ}
    (hr : Zero P r) (hδ : ∀ c, c ∉ P → c ≠ r → ∃ d ∈ nbrs c, d ∉ P ∧ δ d < δ c)
    {t : Frame} {m : ℕ} (h : IsChain P t m) (hr' : ∀ i : ℕ, i ≤ m → t.pt 0 (-2 * i) ≠ r) :
    Opn P (chosen P t m) ∨ (∃ g, On t m g ∧ Whole P g) ∨
      ∃ g, On t m g ∧ Ext P δ (g.mv 0 1) := by
  rcases (chosen_cases P t m).2 with ho | ⟨h1, h2⟩
  · exact Or.inl ho
  right
  rcases end_cases h.link h1 with hw | hw | ht
  · exact Or.inl ⟨_, on_self t m, hw⟩
  · exact Or.inl ⟨_, (on_self t m).flip, hw⟩
  rcases end_cases h.opp.link h2 with hw | hw | hb
  · exact Or.inl ⟨_, on_opp t m, hw⟩
  · exact Or.inl ⟨_, (on_opp t m).flip, hw⟩
  obtain ⟨k, i, hi, e, hk⟩ := h.exists_ext hP h3 hr hδ hr' ht hb
  exact Or.inr ⟨k, ⟨i, hi, e⟩, hk⟩

/-- The triangle above one of the four units of the base at the end `w`. -/
def above (w : Frame) (f o : Bool) : Tri :=
  tri (if o then (if f then w.flip else w).out else (if f then w.flip else w).inn)

/-- The unit is free. -/
def Fre (R : Finset Tri) (P : Finset (ℤ × ℤ)) (w : Frame) (f o : Bool) : Prop :=
  Opn P w ∧ above w f o ∉ R

open Classical in
/-- The number of units of width of a chain that are not free. -/
noncomputable def width (R : Finset Tri) (P : Finset (ℤ × ℤ)) (w : Frame) : ℕ :=
  ∑ q : Bool × Bool, if Fre R P w q.1 q.2 then 0 else 1

theorem width_le (R : Finset Tri) (w : Frame) : width R P w ≤ 4 := by
  classical
  unfold width
  refine (sum_le_sum (g := fun _ => 1) fun q _ => ?_).trans (by simp)
  split_ifs <;> simp

theorem width_open {R : Finset Tri} {w : Frame} (h : Opn P w) (δ : ℤ × ℤ → ℕ) :
    (width R P w : ℝ≥0∞) ≤ pay R P δ w + pay R P δ w.flip := by
  classical
  have h' := h.flip
  have e : ∀ T : Tri, (((if T ∉ R then 0 else 1 : ℕ)) : ℝ≥0∞) = ind (T ∈ R) := by
    intro T
    by_cases hT : T ∈ R <;> simp [ind, hT]
  have h1 : (width R P w : ℝ≥0∞) = (ind (tri w.inn ∈ R) + ind (tri w.out ∈ R)) +
      (ind (tri w.flip.inn ∈ R) + ind (tri w.flip.out ∈ R)) := by
    unfold width
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fre, h, true_and, above, ite_true,
      Bool.false_eq_true, ite_false]
    push_cast
    simp only [← e]
    push_cast
    ring
  rw [h1]
  simp only [pay, h, h', true_and]
  exact add_le_add le_add_self le_add_self

theorem whole_pay {R : Finset Tri} {g : Frame} (h : Whole P g) (δ : ℤ × ℤ → ℕ) :
    4 ≤ pay R P δ g := by
  unfold pay
  rcases h with h | h | h
  · rw [ind_pos h, mul_one]
    exact le_add_right (le_add_right (le_add_right (le_add_right le_rfl)))
  · rw [ind_pos h, mul_one]
    exact le_add_right (le_add_right (le_add_right le_add_self))
  · rw [ind_pos h, mul_one]
    exact le_add_right (le_add_right le_add_self)

theorem ext_pay {R : Finset Tri} {g : Frame} {δ : ℤ × ℤ → ℕ} (h : Ext P δ (g.mv 0 1)) :
    2 ≤ pay R P δ g := by
  unfold pay
  rw [ind_pos h, mul_one]
  exact le_add_right le_add_self

theorem ext_flip' {g : Frame} {δ : ℤ × ℤ → ℕ} (h : Ext P δ (g.mv 0 1)) :
    Ext P δ (g.flip.mv 0 1) := by
  rw [show g.flip.mv 0 1 = (g.mv 0 1).flip from by
      apply Frame.ext_pt <;> simp, ext_flip]
  exact h

/-- The demand at a frame without regard to exposure. -/
noncomputable def least (P : Finset (ℤ × ℤ)) (δ : ℤ × ℤ → ℕ) (g : Frame) : ℝ≥0∞ :=
  4 * ind (Jag P g) + 4 * ind (SglA P g) + 4 * ind (SglB P g) + 2 * ind (Ext P δ (g.mv 0 1)) +
    2 * ind (Opn P g)

theorem pay_le_least {R : Finset Tri} {g : Frame} {δ : ℤ × ℤ → ℕ} : pay R P δ g ≤ least P δ g := by
  unfold pay least
  refine add_le_add le_rfl ?_
  rw [two_mul]
  exact add_le_add (ind_mono fun h => h.1) (ind_mono fun h => h.1)

theorem IsChain.paid (hP : AdmissibleHoleFree P) (h3 : 3 ≤ P.card) {δ : ℤ × ℤ → ℕ} {r : ℤ × ℤ}
    (hr : Zero P r) (hδ : ∀ c, c ∉ P → c ≠ r → ∃ d ∈ nbrs c, d ∉ P ∧ δ d < δ c)
    {t : Frame} {m : ℕ} (h : IsChain P t m) (hr' : ∀ i : ℕ, i ≤ m → t.pt 0 (-2 * i) ≠ r)
    (R : Finset Tri) :
    (width R P (chosen P t m) : ℝ≥0∞) ≤ onSum t m (pay R P δ) ∧
      4 ≤ onSum t m (least P δ) := by
  have e4 : (4 : ℝ≥0∞) = 2 + 2 := by norm_num
  have hw : (width R P (chosen P t m) : ℝ≥0∞) ≤ 4 := by
    have := (Nat.cast_le (α := ℝ≥0∞)).2 (width_le (P := P) R (chosen P t m))
    rwa [Nat.cast_ofNat] at this
  rcases h.kinds hP h3 hr hδ hr' with ho | ⟨g, hg, hk⟩ | ⟨g, hg, hk⟩
  · refine ⟨(width_open ho δ).trans (two_le_onSum (on_chosen P t m) _), ?_⟩
    refine le_trans ?_ (two_le_onSum (on_chosen P t m) _)
    rw [e4]
    refine add_le_add ?_ ?_ <;> unfold least
    · rw [ind_pos ho, mul_one]; exact le_add_self
    · rw [ind_pos ho.flip, mul_one]; exact le_add_self
  · have h1 := (whole_pay (R := R) hk δ).trans (le_onSum hg _)
    exact ⟨hw.trans h1, (whole_pay (R := R) hk δ).trans (pay_le_least.trans (le_onSum hg _))⟩
  · have a1 := ext_pay (R := R) hk
    have a2 := ext_pay (R := R) (ext_flip' hk)
    refine ⟨hw.trans (e4 ▸ (add_le_add a1 a2).trans (two_le_onSum hg _)), ?_⟩
    rw [e4]
    exact (add_le_add (a1.trans pay_le_least) (a2.trans pay_le_least)).trans (two_le_onSum hg _)

/-! ## The set of chains -/

/-- The upper or right end of a chain. -/
def top (c : (ℤ × ℤ) × Bool × ℕ) : Frame := ⟨c.1.1, c.1.2, c.2.1, false, false⟩

open Classical in
/-- All chains, each given by its upper or right end, its direction and its number of links. -/
noncomputable def chains (P : Finset (ℤ × ℤ)) (n : ℤ) : Finset ((ℤ × ℤ) × Bool × ℕ) :=
  (box n ×ˢ (univ ×ˢ range (n.toNat + 2))).filter fun c => IsChain P (top c) c.2.2

variable {n : ℤ}

theorem link_near (hn : Inside P n) {g : Frame} (h : Link P g) :
    (-n + 2 ≤ (g.pt 0 0).1 ∧ (g.pt 0 0).1 ≤ n - 2) ∧ (-n + 2 ≤ (g.pt 0 0).2 ∧ (g.pt 0 0).2 ≤ n - 2) :=
  pt_near hn g h.2.2.1 (by omega) (by omega)

theorem links_near (hn : Inside P n) {g : Frame} {b : ℤ} (h : Link P g) (h' : Link P (g.mv 0 b)) :
    b ≤ 2 * n - 4 ∧ -b ≤ 2 * n - 4 := by
  have h1 := link_near hn h
  have h2 := link_near hn h'
  simp only [Frame.pt_mv, add_zero] at h2
  rcases g with ⟨x, y, sw, r, f⟩
  cases sw <;> cases r <;> simp [Frame.pt] at h1 h2 <;> omega

theorem mem_chains (hn : Inside P n) {c : (ℤ × ℤ) × Bool × ℕ} :
    c ∈ chains P n ↔ IsChain P (top c) c.2.2 := by
  classical
  rw [chains, mem_filter, and_iff_right_iff_imp]
  intro h
  have h1 := link_near hn h.link
  rw [Frame.pt_zero] at h1
  have h2 := links_near hn h.link (h.2.1 (c.2.2 - 1) (by have := h.1; omega))
  refine mem_product.2 ⟨?_, mem_product.2 ⟨mem_univ _, mem_range.2 ?_⟩⟩
  · obtain ⟨⟨x, y⟩, s, m⟩ := c
    rw [mem_box]
    simp only [top] at h1
    omega
  · have := h.1
    omega

/-- A zero lies on at most one chain. -/
theorem chains_disjoint (hP : AdmissibleHoleFree P) {c c' : (ℤ × ℤ) × Bool × ℕ}
    (h : IsChain P (top c) c.2.2) (h' : IsChain P (top c') c'.2.2) {g : Frame}
    (hg : On (top c) c.2.2 g) (hg' : On (top c') c'.2.2 g) : c = c' := by
  obtain ⟨i, hi, e⟩ := hg
  obtain ⟨i', hi', e'⟩ := hg'
  rw [e] at e'
  have h3 := link_card hP h.link
  obtain ⟨⟨x, y⟩, s, m⟩ := c
  obtain ⟨⟨x', y'⟩, s', m'⟩ := c'
  by_cases hs : s = s'
  · subst hs
    obtain ⟨h1, h2⟩ := h.unique h' rfl rfl rfl hi hi' e'
    simp only [top, Frame.mk.injEq, and_true] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    rw [h2]
  · exfalso
    have a := h.lat hi
    have a' := h'.lat hi'
    refine lat_collinear hP h3 a ?_
    convert a' using 1
    have e1 := congrArg Prod.fst e'
    have e2 := congrArg Prod.snd e'
    have hs' : s' = !s := by cases s <;> cases s' <;> simp_all
    subst hs'
    ext <;> simp only [Frame.turn, Frame.mv, top] at e1 e2 ⊢ <;> assumption

theorem sum_onSum_le (hP : AdmissibleHoleFree P) (hn : Inside P n) (f : Frame → ℝ≥0∞) :
    ∑ c ∈ chains P n, onSum (top c) c.2.2 f ≤ ∑' g, f g := by
  unfold onSum
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun g => ?_
  by_cases h : ∃ c ∈ chains P n, On (top c) c.2.2 g
  · obtain ⟨c, hc, hg⟩ := h
    rw [sum_eq_single_of_mem c hc, ind_pos hg, one_mul]
    intro c' hc' hne
    rw [ind_neg, zero_mul]
    exact fun hg' => hne (chains_disjoint hP ((mem_chains hn).1 hc') ((mem_chains hn).1 hc) hg' hg)
  · push Not at h
    rw [sum_eq_zero fun c hc => by rw [ind_neg (h c hc), zero_mul]]
    exact zero_le

/-! ## The two estimates -/

theorem remote (hn : Inside P n) : Zero P (n + 5, n + 5) ∧
    ∀ c ∈ chains P n, ∀ i : ℕ, i ≤ c.2.2 → (top c).pt 0 (-2 * i) ≠ (n + 5, n + 5) := by
  constructor
  · refine ⟨fun h => ?_, fun d hd hdP => ?_⟩
    · have := hn _ _ h; omega
    · have := hn d.1 d.2 hdP
      simp only [nbrs, mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> simp only at this <;> omega
  · intro c hc i hi e
    have h := (mem_chains hn).1 hc
    have h1 : (-n + 2 ≤ ((top c).pt 0 (-2 * i)).1 ∧ ((top c).pt 0 (-2 * i)).1 ≤ n - 2) := by
      rcases h.lat hi with hl | hl
      · have := (link_near hn hl).1
        simpa using this
      · obtain ⟨-, hz, h1, -⟩ := hl
        have := (pt_near hn _ (a := 0) (b := -2) h1 (by omega) (by omega)).1
        simpa using this
    rw [e] at h1
    simp only at h1
    omega

theorem tsum_shift_ext (δ : ℤ × ℤ → ℕ) : ∑' g : Frame, ind (Ext P δ (g.mv 0 1)) = tot (Ext P δ) :=
  (Frame.mvE 0 1).tsum_eq fun g => ind (Ext P δ g)

theorem tsum_least_le (R : Finset Tri) (δ : ℤ × ℤ → ℕ) :
    ∑' g, least P δ g ≤ 2 * ∑' g, dem R P δ g := by
  rw [tsum_dem]
  simp only [least, ENNReal.tsum_add, ENNReal.tsum_mul_left, tsum_shift_ext]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right
    (le_add_right (le_add_right le_rfl) : 2 * tot (Jag P) + 2 * tot (SglA P) + 2 * tot (SglB P) +
      tot (Ext P δ) + tot (Opn P) ≤ _) 2)
  simp only [tot]
  ring

/-- The perimeter of the region and the widths that are not free, within the budget; and the number of
chains. -/
theorem chains_paid (hP : AdmissibleHoleFree P) (hn : Inside P n) {M : ℕ}
    (hM : 2 * tot (Live P) + tot (Str P) = M) :
    4 * bases (region P n) + 2 * halves (region P n) +
      ∑ c ∈ chains P n, width (region P n) P (chosen P (top c) c.2.2) ≤ M ∧
    4 * (chains P n).card ≤ M := by
  set R := region P n with hR
  have hcov : ∀ t, Cov P t → t ∈ R := fun t => region_of_cov hn
  by_cases h3 : 3 ≤ P.card
  · obtain ⟨hz, hr'⟩ := remote hn
    obtain ⟨δ, hδ⟩ := exists_descent hP hz.1
    have hp := fun c (hc : c ∈ chains P n) =>
      ((mem_chains hn).1 hc).paid hP h3 hz hδ (hr' c hc) R
    constructor
    · have h1 := perim_pay hP h3 hn δ
      rw [hM, ← hR] at h1
      have h2 := (sum_le_sum fun c hc => (hp c hc).1).trans (sum_onSum_le hP hn (pay R P δ))
      have h4 := (add_le_add (le_refl (4 * (bases R : ℝ≥0∞) + 2 * halves R)) h2).trans h1
      exact_mod_cast h4
    · have h1 := charge hP h3 hcov δ
      rw [hM] at h1
      have h2 := (sum_le_sum fun c hc => (hp c hc).2).trans (sum_onSum_le hP hn (least P δ))
      have h4 := h2.trans ((tsum_least_le R δ).trans (le_add_self.trans h1))
      rw [sum_const, nsmul_eq_mul, mul_comm] at h4
      exact_mod_cast h4
  · have h0 : chains P n = ∅ := by
      refine eq_empty_of_forall_notMem fun c hc => h3 ?_
      exact link_card hP ((mem_chains hn).1 hc).link
    have hb : bases R = 0 := by
      have h1 := bases_le (P := P) hn
      have h2 : ∀ q : Frame → Prop, tot (fun g => Opn P g ∧ q g) = 0 := by
        intro q
        refine ENNReal.tsum_eq_zero.2 fun g => ind_neg fun h => h3 (link_card hP h.1.1)
      rw [h2, h2, add_zero, ← hR] at h1
      exact_mod_cast nonpos_iff_eq_zero.1 h1
    rw [h0, hb]
    refine ⟨?_, by simp⟩
    have h1 := (mul_le_mul_right (halves_le (P := P) hn) 2).trans (charge_exh (R := R) hcov)
    rw [hM, ← hR] at h1
    simp only [mul_zero, zero_add, sum_empty, add_zero]
    exact_mod_cast h1

end Charge

end SquareRootLimitPolyominoSitePerimeter
