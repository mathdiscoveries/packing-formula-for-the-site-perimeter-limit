/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.QEPrim
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Integer polynomials as lists of monomials

A polynomial in the variables `0, 1, 2, ...` is a list of signed monomials, a monomial is the list of its
variables, and nothing is ever cancelled. A polynomial in the variable `0` is a list of coefficients,
the formally leading one first. The derivative and the pseudo-remainder are defined on such lists.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter.QE

/-- A signed monomial: whether the sign is negative, and the variables with repetition. -/
abbrev Mon := Bool × List ℕ
/-- A polynomial with integer coefficients, as a sum of signed monomials. -/
abbrev MP := List Mon
/-- A polynomial in one more variable: its coefficients, the formally leading one first. -/
abbrev UP := List MP

/-- The value of a monomial. -/
noncomputable def mval (v : ℕ → ℝ) (m : Mon) : ℝ := (if m.1 then -1 else 1) * (m.2.map v).prod
/-- The value of a polynomial. -/
noncomputable def ev (v : ℕ → ℝ) (p : MP) : ℝ := (p.map (mval v)).sum
/-- The value of a polynomial in one more variable. -/
noncomputable def pv (v : ℕ → ℝ) : UP → ℝ → ℝ
  | [], _ => 0
  | c :: p, x => ev v c * x ^ p.length + pv v p x
/-- The valuation with `x` for the variable `0` and the others moved up by one. -/
def cns (x : ℝ) (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => x
  | n + 1 => v n

@[simp] theorem cns_zero (x : ℝ) (v : ℕ → ℝ) : cns x v 0 = x := rfl
@[simp] theorem cns_succ (x : ℝ) (v : ℕ → ℝ) (n : ℕ) : cns x v (n + 1) = v n := rfl

/-! ### Ring operations -/

/-- The negative of a polynomial. -/
def negM (p : MP) : MP := p.map fun m => (!m.1, m.2)
/-- The product of two polynomials. -/
def mulM (p q : MP) : MP := p.flatMap fun m => q.map fun n => (m.1 ^^ n.1, m.2 ++ n.2)
/-- A natural number as a polynomial. -/
def natM (n : ℕ) : MP := (List.range n).map fun _ => (false, [])
/-- A variable as a polynomial. -/
def varM (i : ℕ) : MP := [(false, [i])]

@[simp] theorem ev_nil (v : ℕ → ℝ) : ev v [] = 0 := rfl
@[simp] theorem ev_cons (v : ℕ → ℝ) (m : Mon) (p : MP) : ev v (m :: p) = mval v m + ev v p := by
  simp [ev]
@[simp] theorem ev_append (v : ℕ → ℝ) (p q : MP) : ev v (p ++ q) = ev v p + ev v q := by simp [ev]
@[simp] theorem ev_negM (v : ℕ → ℝ) (p : MP) : ev v (negM p) = - ev v p := by
  induction p with
  | nil => simp [negM]
  | cons m p ih =>
    have : ev v (negM (m :: p)) = mval v (!m.1, m.2) + ev v (negM p) := by simp [negM]
    rw [this, ih, ev_cons]
    rcases m with ⟨_ | _, m⟩ <;> simp [mval] <;> ring
theorem ev_map_mul (v : ℕ → ℝ) (m : Mon) (q : MP) :
    ev v (q.map fun n => (m.1 ^^ n.1, m.2 ++ n.2)) = mval v m * ev v q := by
  induction q with
  | nil => simp
  | cons n q ih =>
    rw [List.map_cons, ev_cons, ev_cons, ih, mul_add]
    congr 1
    rcases m with ⟨_ | _, m⟩ <;> rcases n with ⟨_ | _, n⟩ <;> simp [mval]
@[simp] theorem ev_mulM (v : ℕ → ℝ) (p q : MP) : ev v (mulM p q) = ev v p * ev v q := by
  induction p with
  | nil => simp [mulM]
  | cons m p ih =>
    have h2 : mulM (m :: p) q = (q.map fun n => (m.1 ^^ n.1, m.2 ++ n.2)) ++ mulM p q := by
      simp [mulM]
    rw [h2, ev_append, ev_map_mul, ih, ev_cons]
    ring
@[simp] theorem ev_natM (v : ℕ → ℝ) (n : ℕ) : ev v (natM n) = n := by
  induction n with
  | zero => simp [natM]
  | succ n ih =>
    have : natM (n + 1) = natM n ++ [(false, [])] := by simp [natM, List.range_succ]
    rw [this, ev_append, ih]
    simp [mval]
@[simp] theorem ev_varM (v : ℕ → ℝ) (i : ℕ) : ev v (varM i) = v i := by simp [varM, mval]

/-! ### Coefficients with respect to the variable `0` -/

/-- The exponent of the variable `0`. -/
def deg0 (m : List ℕ) : ℕ := (m.flatMap fun i => if i = 0 then [0] else []).length
/-- The other variables, moved down by one. -/
def low (m : List ℕ) : List ℕ := m.flatMap fun i => if i = 0 then [] else [i - 1]
/-- The coefficient of the `j`-th power of the variable `0`. -/
def coef (p : MP) (j : ℕ) : MP := p.flatMap fun m => if deg0 m.2 = j then [(m.1, low m.2)] else []
/-- A strict bound for the exponents of the variable `0`. -/
def bound (p : MP) : ℕ := p.foldr (fun m n => m.2.length + n) 1
/-- The coefficients with respect to the variable `0`. -/
def coefs (p : MP) : UP := (List.range (bound p)).foldr (fun j q => q ++ [coef p j]) []

theorem mval_cns (x : ℝ) (v : ℕ → ℝ) (m : Mon) :
    mval (cns x v) m = mval v (m.1, low m.2) * x ^ deg0 m.2 := by
  obtain ⟨b, m⟩ := m
  suffices h : (m.map (cns x v)).prod = ((low m).map v).prod * x ^ deg0 m by
    simp only [mval, h]; ring
  induction m with
  | nil => simp [low, deg0]
  | cons i m ih =>
    rw [List.map_cons, List.prod_cons, ih]
    cases i <;> simp [low, deg0, pow_succ] <;> ring

theorem deg0_le (m : List ℕ) : deg0 m ≤ m.length := by
  induction m with
  | nil => simp [deg0]
  | cons i m ih =>
    have : deg0 (i :: m) = (if i = 0 then [0] else []).length + deg0 m := by simp [deg0]
    rw [this, List.length_cons]
    split_ifs <;> simp <;> omega

theorem deg0_lt_bound {p : MP} {m : Mon} (h : m ∈ p) : deg0 m.2 < bound p := by
  induction p with
  | nil => simp at h
  | cons n p ih =>
    simp only [bound, List.foldr_cons] at *
    rcases List.mem_cons.1 h with rfl | h
    · have h1 := deg0_le m.2
      have h2 : ∀ q : MP, 1 ≤ q.foldr (fun m n => m.2.length + n) 1 := by
        intro q
        induction q with
        | nil => simp
        | cons _ _ ih => simp only [List.foldr_cons]; omega
      have := h2 p
      omega
    · have := ih h
      omega

theorem ev_coef (v : ℕ → ℝ) (x : ℝ) (p : MP) (j : ℕ) : ev v (coef p j) * x ^ j =
    (p.map fun m => if deg0 m.2 = j then mval (cns x v) m else 0).sum := by
  induction p with
  | nil => simp [coef]
  | cons m p ih =>
    have : coef (m :: p) j = (if deg0 m.2 = j then [(m.1, low m.2)] else []) ++ coef p j := by
      simp [coef]
    rw [this, ev_append, add_mul, ih, List.map_cons, List.sum_cons]
    congr 1
    split_ifs with h
    · rw [mval_cns, h]; simp
    · simp

theorem pv_append (v : ℕ → ℝ) (p q : UP) (x : ℝ) :
    pv v (p ++ q) x = pv v p x * x ^ q.length + pv v q x := by
  induction p with
  | nil => simp [pv]
  | cons c p ih => simp only [List.cons_append, pv, ih, List.length_append]; ring

theorem pv_coefs (v : ℕ → ℝ) (p : MP) (x : ℝ) : pv v (coefs p) x = ev (cns x v) p := by
  have key : ∀ (n k : ℕ), pv v (((List.range n).map (· + k)).foldr (fun j q => q ++ [coef p j]) []) x
      * x ^ k = (p.map fun m => if k ≤ deg0 m.2 ∧ deg0 m.2 < n + k then mval (cns x v) m else 0).sum := by
    intro n
    induction n with
    | zero =>
      intro k
      rw [List.map_congr_left (g := fun _ => (0 : ℝ)) (fun m _ => ite_eq_right (by omega))]
      simp [pv]
    | succ n ih =>
      intro k
      rw [List.range_succ_eq_map, List.map_cons, List.foldr_cons, pv_append, List.map_map]
      have e : ((· + k) ∘ Nat.succ) = (· + (k + 1)) := by funext i; simp; omega
      rw [e]
      simp only [pv, List.length_singleton, List.length_nil, pow_zero, mul_one, add_zero, pow_one,
        zero_add]
      rw [add_mul, mul_assoc, ← pow_succ', ih, ev_coef, ← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun m _ => ?_
      by_cases h1 : deg0 m.2 = k
      · rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right h1, add_zero]
        exact if_congr (by omega) rfl rfl
  have h := key (bound p) 0
  simp only [add_zero, List.map_id', pow_zero, mul_one] at h
  rw [coefs, h, ev]
  congr 1
  exact List.map_congr_left fun m hm => ite_eq_left ⟨Nat.zero_le _, deg0_lt_bound hm⟩

/-! ### Derivative -/

/-- The `n`-fold of a polynomial. -/
def scal (n : ℕ) (c : MP) : MP := (List.range n).flatMap fun _ => c
/-- The formal derivative. -/
def der : UP → UP
  | [] => []
  | c :: p => if p = [] then [] else scal p.length c :: der p

theorem ev_scal (v : ℕ → ℝ) (n : ℕ) (c : MP) : ev v (scal n c) = n * ev v c := by
  induction n with
  | zero => simp [scal]
  | succ n ih =>
    have : scal (n + 1) c = scal n c ++ c := by simp [scal, List.range_succ]
    rw [this, ev_append, ih]; push_cast; ring

theorem length_der (p : UP) : (der p).length = p.length - 1 := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    rw [der]
    split_ifs with h
    · simp [h]
    · have := List.length_pos_iff.2 h
      simp only [List.length_cons, ih]; omega

theorem hasDerivAt_pv (v : ℕ → ℝ) (p : UP) (x : ℝ) : HasDerivAt (pv v p) (pv v (der p) x) x := by
  induction p with
  | nil => exact hasDerivAt_const x 0
  | cons c p ih =>
    have h1 := ((hasDerivAt_pow p.length x).const_mul (ev v c)).add ih
    have h2 : pv v (der (c :: p)) x = ev v c * (p.length * x ^ (p.length - 1)) + pv v (der p) x := by
      rw [der]
      split_ifs with h
      · simp [h, der, pv]
      · rw [pv, length_der, ev_scal]; ring
    rw [h2]
    exact h1

theorem continuous_pv (v : ℕ → ℝ) (p : UP) : Continuous (pv v p) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_pv v p x).continuousAt

/-! ### Pseudo-remainder -/

/-- A coefficient of the reduced polynomial. -/
def cmb (a b u w : MP) : MP := mulM (mulM b b) u ++ negM (mulM (mulM b a) w)
/-- `b ^ 2 * p - a * b * X ^ k * q`, with `k` the difference of the lengths. -/
def red (a b : MP) : UP → UP → UP
  | [], _ => []
  | u :: p, q => cmb a b u q.headI :: red a b p q.tail
/-- One step of the division by `q`. -/
def remStep (q p : UP) : UP :=
  if p.length < q.length then p else red p.headI q.headI p.tail q.tail
/-- The pseudo-remainder, up to a positive factor. -/
def rem (p q : UP) : UP := (remStep q)^[p.length] p

@[simp] theorem ev_cmb (v : ℕ → ℝ) (a b u w : MP) :
    ev v (cmb a b u w) = ev v b ^ 2 * ev v u - ev v b * ev v a * ev v w := by
  simp [cmb]; ring

@[simp] theorem length_red (a b : MP) (p q : UP) : (red a b p q).length = p.length := by
  induction p generalizing q with
  | nil => rfl
  | cons u p ih => simp [red, ih]

theorem pv_red (v : ℕ → ℝ) (a b : MP) (p q : UP) (h : q.length ≤ p.length) (x : ℝ) :
    pv v (red a b p q) x =
      ev v b ^ 2 * pv v p x - ev v b * ev v a * x ^ (p.length - q.length) * pv v q x := by
  induction p generalizing q with
  | nil =>
    have : q = [] := List.length_eq_zero_iff.1 (by simpa using h)
    simp [this, red, pv]
  | cons u p ih =>
    cases q with
    | nil =>
      simp only [red, pv, ih [] (Nat.zero_le _), length_red, List.tail_nil, List.headI_nil, ev_cmb]
      have : ev v (default : MP) = 0 := rfl
      rw [this]; ring
    | cons w q =>
      have h' : q.length ≤ p.length := by simpa using h
      simp only [red, pv, ih q h', length_red, List.tail_cons, List.headI_cons, ev_cmb,
        List.length_cons, Nat.add_sub_add_right]
      have : x ^ p.length = x ^ (p.length - q.length) * x ^ q.length := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring

theorem length_remStep_le (q p : UP) (n : ℕ) (h : p.length ≤ max (q.length - 1) (n + 1)) :
    (remStep q p).length ≤ max (q.length - 1) n := by
  rw [remStep]
  split_ifs with h1
  · omega
  · simp only [length_red, List.length_tail]; omega

theorem length_rem_le (p q : UP) : (rem p q).length ≤ q.length - 1 := by
  have : ∀ (n : ℕ) (r : UP), r.length ≤ max (q.length - 1) n →
      ((remStep q)^[n] r).length ≤ q.length - 1 := by
    intro n
    induction n with
    | zero => intro r h; simpa using h
    | succ n ih =>
      intro r h
      rw [Function.iterate_succ_apply]
      exact ih _ (length_remStep_le q r n h)
  exact this _ p (le_max_right _ _)

theorem rem_of_lt {p q : UP} (h : p.length < q.length) : rem p q = p :=
  Function.iterate_fixed (by rw [remStep, ite_eq_left h]) _

theorem sign_pv_rem (v : ℕ → ℝ) (p q : UP) (x : ℝ) (hq : ev v q.headI ≠ 0) (h0 : pv v q x = 0) :
    SignType.sign (pv v (rem p q) x) = SignType.sign (pv v p x) := by
  have step : ∀ r : UP, SignType.sign (pv v (remStep q r) x) = SignType.sign (pv v r x) := by
    intro r
    rw [remStep]
    split_ifs with h1
    · rfl
    · cases q with
      | nil => exact absurd rfl hq
      | cons b q =>
        cases r with
        | nil => simp at h1
        | cons a r =>
          simp only [List.length_cons, not_lt, Nat.add_le_add_iff_right] at h1
          simp only [List.headI_cons, List.tail_cons, pv] at *
          rw [pv_red v a b r q h1]
          have e : x ^ r.length = x ^ (r.length - q.length) * x ^ q.length := by
            rw [← pow_add]; congr 1; omega
          have e2 : pv v q x = - (ev v b * x ^ q.length) := by linarith
          have e3 : ev v b ^ 2 * pv v r x - ev v b * ev v a * x ^ (r.length - q.length) * pv v q x =
              ev v b ^ 2 * (ev v a * x ^ r.length + pv v r x) := by rw [e, e2]; ring
          rw [e3, sign_mul, sign_pos (by positivity), one_mul]
  have : ∀ (n : ℕ) (r : UP),
      SignType.sign (pv v ((remStep q)^[n] r) x) = SignType.sign (pv v r x) := by
    intro n
    induction n with
    | zero => intro r; rfl
    | succ n ih => intro r; rw [Function.iterate_succ_apply, ih, step]
  exact this _ p

/-! ### These functions are primitive recursive -/

section
variable {α : Type*} [Primcodable α]

theorem pr_negM {f : α → MP} (hf : Primrec f) : Primrec fun a => negM (f a) := by
  unfold negM
  exact pr_map hf (pr_pair (pr_not (pr_fst Primrec.snd)) (pr_snd Primrec.snd))
theorem pr_mulM {f g : α → MP} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => mulM (f a) (g a) :=
  Primrec.comp (f := fun x : MP × MP => mulM x.1 x.2) (by
      unfold mulM
      exact pr_flatMap Primrec.fst
        (pr_map (pr_snd Primrec.fst)
          (pr_pair (pr_xor (pr_fst (pr_snd Primrec.fst)) (pr_fst Primrec.snd))
            (pr_append (pr_snd (pr_snd Primrec.fst)) (pr_snd Primrec.snd))))) (hf.pair hg)
theorem pr_natM {f : α → ℕ} (hf : Primrec f) : Primrec fun a => natM (f a) := by
  unfold natM
  exact pr_map (pr_range hf) (Primrec.const _)
theorem pr_varM {f : α → ℕ} (hf : Primrec f) : Primrec fun a => varM (f a) := by
  unfold varM
  exact pr_cons (pr_pair (Primrec.const _) (pr_cons hf (Primrec.const _))) (Primrec.const _)
theorem pr_coefs {f : α → MP} (hf : Primrec f) : Primrec fun a => coefs (f a) :=
  Primrec.comp (f := coefs) (by
      unfold coefs bound coef deg0 low
      exact pr_foldr
        (pr_range
          (pr_foldr pr_id (Primrec.const _) (pr_add (pr_length (pr_snd (pr_fst Primrec.snd))) (pr_snd Primrec.snd))))
        (Primrec.const _)
        (pr_append (pr_snd Primrec.snd)
          (pr_cons
            (pr_flatMap Primrec.fst
              (pr_ite
                (pr_decide_eq
                  (pr_length
                    (pr_flatMap (pr_snd Primrec.snd)
                      (pr_ite (pr_decide_eq Primrec.snd (Primrec.const _)) (Primrec.const _) (Primrec.const _))))
                  (pr_fst (pr_snd Primrec.fst)))
                (pr_cons
                  (pr_pair (pr_fst Primrec.snd)
                    (pr_flatMap (pr_snd Primrec.snd)
                      (pr_ite (pr_decide_eq Primrec.snd (Primrec.const _)) (Primrec.const _)
                        (pr_cons (pr_sub Primrec.snd (Primrec.const _)) (Primrec.const _)))))
                  (Primrec.const _))
                (Primrec.const _)))
            (Primrec.const _)))) hf

theorem der_eq (p : UP) : der p =
    (p.foldr (fun c s => (c :: s.1, if s.1 = [] then [] else scal s.1.length c :: s.2))
      (([], []) : UP × UP)).2 := by
  have : (p.foldr (fun c s => (c :: s.1, if s.1 = [] then [] else scal s.1.length c :: s.2))
      (([], []) : UP × UP)) = (p, der p) := by
    induction p with
    | nil => rfl
    | cons c p ih => rw [List.foldr_cons, ih, der]
  rw [this]

theorem pr_der {f : α → UP} (hf : Primrec f) : Primrec fun a => der (f a) := by
  refine Primrec.comp (f := der) ?_ hf
  refine Primrec.of_eq ?_ fun p => (der_eq p).symm
  unfold scal
  exact pr_snd
    (pr_foldr pr_id (Primrec.const _)
      (pr_pair (pr_cons (pr_fst Primrec.snd) (pr_fst (pr_snd Primrec.snd)))
        (pr_ite (pr_decide_eq (pr_fst (pr_snd Primrec.snd)) (Primrec.const _)) (Primrec.const _)
          (pr_cons (pr_flatMap (pr_range (pr_length (pr_fst (pr_snd Primrec.snd)))) (pr_fst (pr_snd Primrec.fst)))
            (pr_snd (pr_snd Primrec.snd))))))

theorem red_eq (a b : MP) (p q : UP) :
    red a b p q = (List.range p.length).map fun i => cmb a b (p.getI i) (q.getI i) := by
  induction p generalizing q with
  | nil => rfl
  | cons u p ih =>
    rw [red, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · cases q <;> rfl
    · refine List.map_congr_left fun i _ => ?_
      cases q <;> rfl

theorem pr_remStep {f g : α → UP} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => remStep (f a) (g a) :=
  Primrec.comp (f := fun x : UP × UP => remStep x.1 x.2)
    (by
        simp only [remStep, red_eq, cmb]
        exact pr_ite (pr_decide_lt (pr_length Primrec.snd) (pr_length Primrec.fst)) Primrec.snd
          (pr_map (pr_range (pr_length (pr_tail Primrec.snd)))
            (pr_append
              (pr_mulM (pr_mulM (pr_headI (pr_fst Primrec.fst)) (pr_headI (pr_fst Primrec.fst)))
                (pr_getI (pr_tail (pr_snd Primrec.fst)) Primrec.snd))
              (pr_negM
                (pr_mulM (pr_mulM (pr_headI (pr_fst Primrec.fst)) (pr_headI (pr_snd Primrec.fst)))
                  (pr_getI (pr_tail (pr_fst Primrec.fst)) Primrec.snd)))))) (hf.pair hg)

theorem pr_rem {f g : α → UP} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => rem (f a) (g a) :=
  Primrec.comp (f := fun x : UP × UP => rem x.1 x.2)
    (by
        unfold rem
        exact pr_iterate (pr_length Primrec.fst) Primrec.fst (pr_remStep (pr_snd Primrec.fst) Primrec.snd)) (hf.pair hg)

end

end SquareRootLimitPolyominoSitePerimeter.QE
