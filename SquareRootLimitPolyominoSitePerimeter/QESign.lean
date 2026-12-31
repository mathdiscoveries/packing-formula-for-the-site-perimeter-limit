/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.QEPoly
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Signs of polynomials between neighbouring points

The parts of real analysis in Muchnik's elimination: the sign of a polynomial near infinity, and its
signs between two points that have no root of the polynomial or of its derivative between them.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter.QE

open Set Filter

/-! ### Neighbouring points -/

/-- `u < w` are neighbours in the list. -/
def Adj (pts : List ℝ) (u w : ℝ) : Prop :=
  u ∈ pts ∧ w ∈ pts ∧ u < w ∧ ∀ x ∈ pts, ¬ (u < x ∧ x < w)

theorem exists_adj {pts : List ℝ} {a b x : ℝ} (ha : a ∈ pts) (hb : b ∈ pts) (hax : a < x)
    (hxb : x < b) (hx : x ∉ pts) : ∃ u w, Adj pts u w ∧ u < x ∧ x < w := by
  obtain ⟨u, hu, hu'⟩ := (pts.toFinset.filter (· < x)).exists_max_image id ⟨a, by simp [ha, hax]⟩
  obtain ⟨w, hw, hw'⟩ := (pts.toFinset.filter (x < ·)).exists_min_image id ⟨b, by simp [hb, hxb]⟩
  simp only [Finset.mem_filter, List.mem_toFinset, id] at hu hu' hw hw'
  refine ⟨u, w, ⟨hu.1, hw.1, hu.2.trans hw.2, fun y hy h => ?_⟩, hu.2, hw.2⟩
  rcases lt_trichotomy y x with h1 | rfl | h1
  · exact absurd (hu' y ⟨hy, h1⟩) (not_le.2 h.1)
  · exact hx hy
  · exact absurd (hw' y ⟨hy, h1⟩) (not_le.2 h.2)

/-! ### Signs -/

theorem sign_const {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → f x ≠ 0) : SignType.sign (f a) = SignType.sign (f b) := by
  rcases lt_or_gt_of_ne (h a le_rfl hab) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (h b hab le_rfl) with h2 | h2
  · rw [sign_neg h1, sign_neg h2]
  · obtain ⟨c, hc, h0⟩ := intermediate_value_Icc hab hf.continuousOn ⟨h1.le, h2.le⟩
    exact absurd h0 (h c hc.1 hc.2)
  · obtain ⟨c, hc, h0⟩ := intermediate_value_Icc' hab hf.continuousOn ⟨h2.le, h1.le⟩
    exact absurd h0 (h c hc.1 hc.2)
  · rw [sign_pos h1, sign_pos h2]

theorem exists_root_of_sign {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (h : SignType.sign (f a) * SignType.sign (f b) = -1) : ∃ z, a < z ∧ z < b ∧ f z = 0 := by
  rw [← sign_mul, sign_eq_neg_one_iff, mul_neg_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨c, hc, h0⟩ := intermediate_value_Ioo' hab.le hf.continuousOn ⟨h2, h1⟩
    exact ⟨c, hc.1, hc.2, h0⟩
  · obtain ⟨c, hc, h0⟩ := intermediate_value_Ioo hab.le hf.continuousOn ⟨h1, h2⟩
    exact ⟨c, hc.1, hc.2, h0⟩

variable {v : ℕ → ℝ}

theorem exists_der_root {p : UP} {a b : ℝ} (hab : a < b) (h : pv v p a = pv v p b) :
    ∃ c, a < c ∧ c < b ∧ pv v (der p) c = 0 := by
  obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero hab (continuous_pv v p).continuousOn h
    fun x _ => hasDerivAt_pv v p x
  exact ⟨c, hc.1, hc.2, h0⟩

theorem pv_const_of_der {p : UP} (h : ∀ x, pv v (der p) x = 0) (x y : ℝ) : pv v p x = pv v p y :=
  is_const_of_deriv_eq_zero (fun x => (hasDerivAt_pv v p x).differentiableAt)
    (fun x => (hasDerivAt_pv v p x).deriv.trans (h x)) x y

/-- Every root of `p` is in the list, unless `p` vanishes everywhere. -/
def Roots (v : ℕ → ℝ) (pts : List ℝ) (p : UP) : Prop :=
  (∀ x, pv v p x = 0) ∨ ∀ x, pv v p x = 0 → x ∈ pts

/-- Between neighbours `p` takes no value twice, or it is constant. -/
theorem inj_of_adj {pts : List ℝ} {p : UP} (hd : Roots v pts (der p)) {u w a b : ℝ}
    (h : Adj pts u w) (ha : u ≤ a) (hab : a < b) (hb : b ≤ w) (he : pv v p a = pv v p b) (x : ℝ) :
    pv v p x = pv v p a := by
  obtain ⟨c, h1, h2, h3⟩ := exists_der_root hab he
  rcases hd with hd | hd
  · exact pv_const_of_der hd _ _
  · exact absurd ⟨ha.trans_lt h1, h2.trans_le hb⟩ (h.2.2.2 c (hd c h3))

theorem sign_between {pts : List ℝ} {q : UP} (hr : Roots v pts q) (hd : Roots v pts (der q))
    {u w z : ℝ} (h : Adj pts u w) (h1 : u < z) (h2 : z < w) :
    SignType.sign (pv v q z) = if SignType.sign (pv v q u) = 0 then SignType.sign (pv v q w)
      else SignType.sign (pv v q u) := by
  rcases hr with hr | hr
  · simp [hr]
  have h0 : ∀ x, u < x → x < w → pv v q x ≠ 0 := fun x h3 h4 h5 => h.2.2.2 x (hr x h5) ⟨h3, h4⟩
  have hc := continuous_pv v q
  simp only [sign_eq_zero_iff]
  split_ifs with hu
  · by_cases hw : pv v q w = 0
    · exact absurd ((inj_of_adj hd h le_rfl h.2.2.1 le_rfl (hu.trans hw.symm) z).trans hu)
        (h0 z h1 h2)
    · refine sign_const hc h2.le fun x h3 h4 => ?_
      rcases h4.lt_or_eq with h4 | rfl
      · exact h0 x (h1.trans_le h3) h4
      · exact hw
  · refine (sign_const hc h1.le fun x h3 h4 => ?_).symm
    rcases h3.lt_or_eq with h3 | rfl
    · exact h0 x h3 (h4.trans_lt h2)
    · exact hu

/-- A root between neighbours forces opposite signs there, and it is the only one. -/
theorem opposite_of_root {pts : List ℝ} {p : UP} (hd : Roots v pts (der p)) (hp : ∃ x, pv v p x ≠ 0)
    {u w z : ℝ} (h : Adj pts u w) (h1 : u < z) (h2 : z < w) (hz : pv v p z = 0) :
    SignType.sign (pv v p u) * SignType.sign (pv v p w) = -1 ∧
      ∀ y, u < y → y < w → pv v p y = 0 → y = z := by
  obtain ⟨x, hx⟩ := hp
  have key : ∀ a b, u ≤ a → a < b → b ≤ w → pv v p a ≠ pv v p b := by
    intro a b ha hab hb he
    have h3 := inj_of_adj hd h ha hab hb he
    exact hx ((h3 x).trans ((h3 z).symm.trans hz))
  have hi : InjOn (pv v p) (Icc u w) := by
    intro a ha b hb he
    rcases lt_trichotomy a b with h3 | h3 | h3
    · exact absurd he (key a b ha.1 h3 hb.2)
    · exact h3
    · exact absurd he.symm (key b a hb.1 h3 ha.2)
  have hu : u ∈ Icc u w := ⟨le_rfl, h.2.2.1.le⟩
  have hw : w ∈ Icc u w := ⟨h.2.2.1.le, le_rfl⟩
  have hz' : z ∈ Icc u w := ⟨h1.le, h2.le⟩
  refine ⟨?_, fun y h3 h4 h5 => hi ⟨h3.le, h4.le⟩ hz' (h5.trans hz.symm)⟩
  rcases (continuous_pv v p).continuousOn.strictMonoOn_of_injOn_Icc' h.2.2.1.le hi with hm | hm
  · have h3 := hm hu hz' h1
    have h4 := hm hz' hw h2
    rw [hz] at h3 h4
    rw [sign_neg h3, sign_pos h4]; rfl
  · have h3 := hm hu hz' h1
    have h4 := hm hz' hw h2
    rw [hz] at h3 h4
    rw [sign_pos h3, sign_neg h4]; rfl

/-! ### Signs near infinity -/

/-- Outside `(-M, M)` the leading term decides the sign, and there are no roots. -/
def Far (v : ℕ → ℝ) (M : ℝ) (p : UP) : Prop :=
  (ev v p.headI ≠ 0 → ∀ x, M ≤ |x| → SignType.sign (pv v p x) =
    SignType.sign (ev v p.headI) * SignType.sign x ^ p.tail.length) ∧
  ((∀ x, pv v p x = 0) ∨ ∀ x, M ≤ |x| → pv v p x ≠ 0)

theorem pv_bound (v : ℕ → ℝ) (p : UP) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 1 ≤ |x| → |pv v p x| * |x| ≤ A * |x| ^ p.length := by
  induction p with
  | nil => exact ⟨0, le_rfl, fun x _ => by simp [pv]⟩
  | cons c p ih =>
    obtain ⟨A, hA, h⟩ := ih
    refine ⟨|ev v c| + A, by positivity, fun x hx => ?_⟩
    have h1 : |pv v (c :: p) x| ≤ |ev v c| * |x| ^ p.length + |pv v p x| := by
      rw [pv, ← abs_pow, ← abs_mul]; exact abs_add_le _ _
    have h2 : |x| ^ p.length ≤ |x| ^ (p.length + 1) := pow_le_pow_right₀ hx (Nat.le_succ _)
    calc |pv v (c :: p) x| * |x| ≤ (|ev v c| * |x| ^ p.length + |pv v p x|) * |x| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg x)
      _ = |ev v c| * |x| ^ (p.length + 1) + |pv v p x| * |x| := by ring
      _ ≤ |ev v c| * |x| ^ (p.length + 1) + A * |x| ^ (p.length + 1) := by
          have := h x hx
          have := mul_le_mul_of_nonneg_left h2 hA
          linarith
      _ = _ := by rw [List.length_cons]; ring

theorem sign_add_of_lt {a r : ℝ} (h : |r| < |a|) : SignType.sign (a + r) = SignType.sign a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [abs_of_neg ha, abs_lt] at h
    rw [sign_neg ha, sign_neg (by linarith)]
  · simp only [abs_zero] at h
    exact absurd h (not_lt.2 (abs_nonneg r))
  · rw [abs_of_pos ha, abs_lt] at h
    rw [sign_pos ha, sign_pos (by linarith)]

theorem eventually_far (v : ℕ → ℝ) (p : UP) : ∀ᶠ M in atTop, Far v M p := by
  induction p with
  | nil => exact .of_forall fun M => ⟨fun h => absurd rfl h, .inl fun x => rfl⟩
  | cons c p ih =>
    by_cases hc : ev v c = 0
    · refine ih.mono fun M hM => ⟨fun h => absurd hc h, ?_⟩
      have : pv v (c :: p) = pv v p := by funext x; simp [pv, hc]
      rw [this]
      exact hM.2
    · obtain ⟨A, hA, h⟩ := pv_bound v p
      have hc' : 0 < |ev v c| := abs_pos.2 hc
      filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (A / |ev v c|)] with M h1 h2
      have key : ∀ x, M ≤ |x| → SignType.sign (pv v (c :: p) x) =
          SignType.sign (ev v c) * SignType.sign x ^ p.length := by
        intro x hx
        have hx1 : 1 ≤ |x| := h1.trans hx
        have hx0 : 0 < |x| := one_pos.trans_le hx1
        have h3 : A < |x| * |ev v c| := (div_lt_iff₀ hc').1 (h2.trans_le hx)
        rw [pv, sign_add_of_lt, sign_mul, sign_pow]
        refine lt_of_mul_lt_mul_right ((h x hx1).trans_lt ?_) hx0.le
        rw [abs_mul, abs_pow]
        have := mul_lt_mul_of_pos_right h3 (pow_pos hx0 p.length)
        linarith
      refine ⟨fun _ => key, .inr fun x hx h0 => ?_⟩
      have h4 := key x hx
      have hx0 : x ≠ 0 := abs_pos.1 (one_pos.trans_le (h1.trans hx))
      rw [h0, sign_zero] at h4
      exact mul_ne_zero (sign_ne_zero.2 hc) (pow_ne_zero _ (sign_ne_zero.2 hx0)) h4.symm

theorem exists_far (v : ℕ → ℝ) (L : List UP) : ∃ M : ℝ, 0 < M ∧ ∀ p ∈ L, Far v M p := by
  have : ∀ᶠ M in atTop, ∀ p ∈ L, Far v M p := by
    induction L with
    | nil => simp
    | cons p L ih => simpa using (eventually_far v p).and ih
  exact ((eventually_gt_atTop 0).and this).exists

/-- Outside `(-M, M)` the signs are those at the end. -/
theorem Far.sign_eq {M : ℝ} {p : UP} (h : Far v M p) {x : ℝ} (hx : M ≤ |x|) :
    SignType.sign (pv v p x) = SignType.sign (pv v p (if 0 < x then M else -M)) := by
  rcases h.2 with h | h
  · simp [h]
  split_ifs with h0
  · rw [abs_of_pos h0] at hx
    exact (sign_const (continuous_pv v p) hx fun y h1 _ => h y (h1.trans (le_abs_self y))).symm
  · rw [abs_of_nonpos (not_lt.1 h0)] at hx
    exact sign_const (continuous_pv v p) (by linarith) fun y _ h1 =>
      h y (by have := neg_le_abs y; linarith)

end SquareRootLimitPolyominoSitePerimeter.QE
