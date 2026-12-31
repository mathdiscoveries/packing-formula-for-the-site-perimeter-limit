/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.QEChain
public import SquareRootLimitPolyominoSitePerimeter.QESign

/-!
# The sign table of a closed chain

From the signs of the leading coefficients of a closed chain the columns of signs at all roots and
between them are computed, by adding the members of the chain one by one, the shortest first.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter.QE

/-! ### The computation -/

/-- A column: the position (`-1` and `1` at the two ends, `0` inside) and the signs there. -/
abbrev Col := SignType × List (UP × SignType)

/-- The sign recorded for `a`, and `0` if there is none. -/
def look {α : Type*} [DecidableEq α] (l : List (α × SignType)) (a : α) : SignType :=
  l.foldr (fun e r => if e.1 = a then e.2 else r) 0
/-- The sign of the leading coefficient of `p`. -/
def lc (σ : List (MP × SignType)) (p : UP) : SignType := look σ p.headI
/-- A polynomial that vanishes in a column and whose leading coefficient does not. -/
def findRoot (σ : List (MP × SignType)) (l : List (UP × SignType)) : UP :=
  l.foldr (fun e r => if e.2 = 0 ∧ ¬ lc σ e.1 = 0 then e.1 else r) []
/-- The sign of a new polynomial in a column. -/
def psgn (σ : List (MP × SignType)) (p : UP) (c : Col) : SignType :=
  if lc σ p = 0 then look c.2 p.tail
  else if c.1 = 0 then look c.2 (rem p (findRoot σ c.2))
  else p.tail.foldr (fun _ r => r * c.1) (lc σ p)
/-- The column between two neighbouring columns; the polynomial `o` is `0` there. -/
def midc (o : Option UP) (a b : Col) : Col :=
  (0, a.2.map fun e => (e.1, if some e.1 = o then 0 else if e.2 = 0 then look b.2 e.1 else e.2))
/-- Whether a column is needed between two neighbours. -/
def chk (o : Option UP) (a b : Col) : Prop :=
  o = none ∨ look a.2 (o.getD []) * look b.2 (o.getD []) = -1
instance (o : Option UP) (a b : Col) : Decidable (chk o a b) := by unfold chk; infer_instance
/-- Puts a column in front of a table. -/
def ins (o : Option UP) (a : Col) (T : List Col) : List Col :=
  if ¬ T = [] ∧ chk o a T.headI then a :: midc o a T.headI :: T else a :: T
/-- Adds the columns that are needed between neighbours. -/
def splice (o : Option UP) (T : List Col) : List Col := T.foldr (ins o) []
/-- Adds a polynomial to a table. -/
def addp (σ : List (MP × SignType)) (p : UP) (T : List Col) : List Col :=
  splice (some p) (T.map fun c => (c.1, (p, psgn σ p c) :: c.2))
/-- The table of a chain. -/
def table (σ : List (MP × SignType)) (L : List UP) : List Col :=
  L.foldr (addp σ) [(-1, []), (1, [])]

section
variable {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]

theorem pr_look {f : α → List (β × SignType)} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => look (f a) (g a) :=
  Primrec.comp (f := fun x : List (β × SignType) × β => look x.1 x.2) (by
      unfold look
      exact pr_foldr Primrec.fst (Primrec.const _)
        (pr_ite (pr_decide_eq (pr_fst (pr_fst Primrec.snd)) (pr_snd Primrec.fst)) (pr_snd (pr_fst Primrec.snd))
          (pr_snd Primrec.snd)))
    (hf.pair hg)

theorem pr_addp {f : α → List (MP × SignType)} {g : α → UP} {h : α → List Col} (hf : Primrec f)
    (hg : Primrec g) (hh : Primrec h) : Primrec fun a => addp (f a) (g a) (h a) :=
  Primrec.comp (f := fun x : List (MP × SignType) × UP × List Col => addp x.1 x.2.1 x.2.2)
    (by
        unfold addp splice ins midc chk psgn findRoot lc
        exact pr_foldr
          (pr_map (pr_snd Primrec.snd)
            (pr_pair (pr_fst Primrec.snd)
              (pr_cons
                (pr_pair (pr_fst (pr_snd Primrec.fst))
                  (pr_ite
                    (pr_decide_eq (pr_look (pr_fst Primrec.fst) (pr_headI (pr_fst (pr_snd Primrec.fst))))
                      (Primrec.const _))
                    (pr_look (pr_snd Primrec.snd) (pr_tail (pr_fst (pr_snd Primrec.fst))))
                    (pr_ite (pr_decide_eq (pr_fst Primrec.snd) (Primrec.const _))
                      (pr_look (pr_snd Primrec.snd)
                        (pr_rem (pr_fst (pr_snd Primrec.fst))
                          (pr_foldr (pr_snd Primrec.snd) (Primrec.const _)
                            (pr_ite
                              (pr_decide_and (pr_decide_eq (pr_snd (pr_fst Primrec.snd)) (Primrec.const _))
                                (pr_decide_not
                                  (pr_decide_eq
                                    (pr_look (pr_fst (pr_fst Primrec.fst)) (pr_headI (pr_fst (pr_fst Primrec.snd))))
                                    (Primrec.const _))))
                              (pr_fst (pr_fst Primrec.snd)) (pr_snd Primrec.snd)))))
                      (pr_foldr (pr_tail (pr_fst (pr_snd Primrec.fst)))
                        (pr_look (pr_fst Primrec.fst) (pr_headI (pr_fst (pr_snd Primrec.fst))))
                        (pr_signMul (pr_snd Primrec.snd) (pr_fst (pr_snd Primrec.fst)))))))
                (pr_snd Primrec.snd))))
          (Primrec.const _)
          (pr_ite
            (pr_decide_and (pr_decide_not (pr_decide_eq (pr_snd Primrec.snd) (Primrec.const _)))
              (pr_decide_or (pr_decide_eq (pr_some (pr_fst (pr_snd Primrec.fst))) (Primrec.const _))
                (pr_decide_eq
                  (pr_signMul
                    (pr_look (pr_snd (pr_fst Primrec.snd))
                      (pr_getD (pr_some (pr_fst (pr_snd Primrec.fst))) (Primrec.const _)))
                    (pr_look (pr_snd (pr_headI (pr_snd Primrec.snd)))
                      (pr_getD (pr_some (pr_fst (pr_snd Primrec.fst))) (Primrec.const _))))
                  (Primrec.const _))))
            (pr_cons (pr_fst Primrec.snd)
              (pr_cons
                (pr_pair (Primrec.const _)
                  (pr_map (pr_snd (pr_fst Primrec.snd))
                    (pr_pair (pr_fst Primrec.snd)
                      (pr_ite
                        (pr_decide_eq (pr_some (pr_fst Primrec.snd)) (pr_some (pr_fst (pr_snd (pr_fst Primrec.fst)))))
                        (Primrec.const _)
                        (pr_ite (pr_decide_eq (pr_snd Primrec.snd) (Primrec.const _))
                          (pr_look (pr_snd (pr_headI (pr_snd (pr_snd Primrec.fst)))) (pr_fst Primrec.snd))
                          (pr_snd Primrec.snd))))))
                (pr_snd Primrec.snd)))
            (pr_cons (pr_fst Primrec.snd) (pr_snd Primrec.snd)))) (hf.pair (hg.pair hh))

theorem pr_cols {f : α → List (MP × SignType)} {g : α → List UP} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => splice none (table (f a) (g a)) :=
  Primrec.comp (f := fun x : List (MP × SignType) × List UP => splice none (table x.1 x.2))
    (by
        unfold table splice ins midc chk
        exact pr_foldr
          (pr_foldr Primrec.snd (Primrec.const _)
            (pr_addp (pr_fst Primrec.fst) (pr_fst Primrec.snd) (pr_snd Primrec.snd)))
          (Primrec.const _)
          (pr_ite
            (pr_decide_and (pr_decide_not (pr_decide_eq (pr_snd Primrec.snd) (Primrec.const _)))
              (pr_decide_or (Primrec.const _)
                (pr_decide_eq
                  (pr_signMul (pr_look (pr_snd (pr_fst Primrec.snd)) (Primrec.const _))
                    (pr_look (pr_snd (pr_headI (pr_snd Primrec.snd))) (Primrec.const _)))
                  (Primrec.const _))))
            (pr_cons (pr_fst Primrec.snd)
              (pr_cons
                (pr_pair (Primrec.const _)
                  (pr_map (pr_snd (pr_fst Primrec.snd))
                    (pr_pair (pr_fst Primrec.snd)
                      (pr_ite (pr_decide_eq (pr_some (pr_fst Primrec.snd)) (Primrec.const _)) (Primrec.const _)
                        (pr_ite (pr_decide_eq (pr_snd Primrec.snd) (Primrec.const _))
                          (pr_look (pr_snd (pr_headI (pr_snd (pr_snd Primrec.fst)))) (pr_fst Primrec.snd))
                          (pr_snd Primrec.snd))))))
                (pr_snd Primrec.snd)))
            (pr_cons (pr_fst Primrec.snd) (pr_snd Primrec.snd)))) (hf.pair hg)
end

/-! ### Its meaning -/

theorem look_map {α : Type*} [DecidableEq α] (L : List α) (f : α → SignType) {a : α} (h : a ∈ L) :
    look (L.map fun q => (q, f q)) a = f a := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    simp only [look, List.map_cons, List.foldr_cons] at *
    split_ifs with hb
    · rw [hb]
    · exact ih ((List.mem_cons.1 h).resolve_left fun h => hb h.symm)

theorem findRoot_spec (σ : List (MP × SignType)) (L : List UP) (f : UP → SignType)
    (h : ∃ q ∈ L, f q = 0 ∧ ¬ lc σ q = 0) :
    let q := findRoot σ (L.map fun q => (q, f q)); q ∈ L ∧ f q = 0 ∧ ¬ lc σ q = 0 := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    simp only [findRoot, List.map_cons, List.foldr_cons] at *
    split_ifs with hb
    · exact ⟨by simp, hb⟩
    · obtain ⟨q, hq, h⟩ := h
      have hq' : q ∈ L := (List.mem_cons.1 hq).resolve_left fun h' => hb (h' ▸ h)
      have := ih ⟨q, hq', h⟩
      exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

/-- The column at the point `x`. -/
noncomputable def colOf (v : ℕ → ℝ) (M : ℝ) (L : List UP) (x : ℝ) : Col :=
  (if M ≤ |x| then SignType.sign x else 0, L.map fun q => (q, SignType.sign (pv v q x)))

theorem splice_spec (g : ℝ → Col) (o : Option UP) (P : ℝ → Prop) (r : List ℝ) :
    ∀ u : ℝ, (u :: r).Pairwise (· < ·) →
    (∀ a b, Adj (u :: r) a b → chk o (g a) (g b) → ∃ z, a < z ∧ z < b ∧ midc o (g a) (g b) = g z ∧ P z) →
    ∃ r' : List ℝ, (u :: r').Pairwise (· < ·) ∧ splice o ((u :: r).map g) = (u :: r').map g ∧
      (∀ x ∈ u :: r, x ∈ u :: r') ∧ (∀ z ∈ u :: r', z ∈ u :: r ∨ P z) ∧
      ∀ a b, Adj (u :: r) a b → chk o (g a) (g b) → ∃ z ∈ u :: r', a < z ∧ z < b ∧ P z := by
  induction r with
  | nil =>
    intro u _ _
    refine ⟨[], by simp, by simp [splice, ins], fun x h => h, fun z h => .inl h, ?_⟩
    rintro a b ⟨ha, hb, hab, -⟩
    simp only [List.mem_singleton] at ha hb
    exact absurd hab (by rw [ha, hb]; exact lt_irrefl _)
  | cons w r ih =>
    intro u hs h
    obtain ⟨hu, hs'⟩ := List.pairwise_cons.1 hs
    have huw : u < w := hu w (by simp)
    have hle : ∀ x ∈ w :: r, w ≤ x := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_rfl
      · exact ((List.pairwise_cons.1 hs').1 x hx).le
    have h1 : Adj (u :: w :: r) u w := ⟨by simp, by simp, huw, fun x hx h => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact lt_irrefl _ h.1
      · exact absurd h.2 (not_lt.2 (hle x hx))⟩
    have h2 : ∀ a b, Adj (w :: r) a b → Adj (u :: w :: r) a b := by
      rintro a b ⟨ha, hb, hab, h⟩
      refine ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, hab, fun x hx h' => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd h'.1 (not_lt.2 (hu a ha).le)
      · exact h x hx h'
    have h3 : ∀ a b, Adj (u :: w :: r) a b → (a = u ∧ b = w) ∨ Adj (w :: r) a b := by
      rintro a b ⟨ha, hb, hab, h⟩
      have hb' : b ∈ w :: r := by
        rcases List.mem_cons.1 hb with rfl | hb
        · rcases List.mem_cons.1 ha with rfl | ha
          · exact absurd hab (lt_irrefl _)
          · exact absurd hab (not_lt.2 (hu a ha).le)
        · exact hb
      rcases List.mem_cons.1 ha with rfl | ha
      · left
        refine ⟨rfl, ?_⟩
        rcases (hle b hb').lt_or_eq with h4 | h4
        · exact absurd ⟨huw, h4⟩ (h w (by simp))
        · exact h4.symm
      · exact .inr ⟨ha, hb', hab, fun x hx => h x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨r', e1, e2, e3, e4, e5⟩ := ih w hs' fun a b hab => h a b (h2 a b hab)
    have hle' : ∀ x ∈ w :: r', w ≤ x := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_rfl
      · exact ((List.pairwise_cons.1 e1).1 x hx).le
    have e6 : splice o ((u :: w :: r).map g) = ins o (g u) ((w :: r').map g) := by
      rw [← e2]; rfl
    by_cases hc : chk o (g u) (g w)
    · obtain ⟨z, hz1, hz2, hz3, hz4⟩ := h u w h1 hc
      refine ⟨z :: w :: r', ?_, ?_, ?_, ?_, ?_⟩
      · refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, e1⟩⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact hz1
          · exact huw.trans_le (hle' x hx)
        · exact fun x hx => hz2.trans_le (hle' x hx)
      · rw [e6, ins, ite_eq_left ⟨by simp, by simpa using hc⟩]
        simp [hz3]
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (e3 x hx))
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact .inl (by simp)
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact .inr hz4
          · exact (e4 x hx).imp_left (List.mem_cons_of_mem _)
      · intro a b hab hc'
        rcases h3 a b hab with ⟨rfl, rfl⟩ | hab
        · exact ⟨z, by simp, hz1, hz2, hz4⟩
        · obtain ⟨y, hy, h⟩ := e5 a b hab hc'
          exact ⟨y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy), h⟩
    · refine ⟨w :: r', ?_, ?_, ?_, ?_, ?_⟩
      · exact List.pairwise_cons.2 ⟨fun x hx => huw.trans_le (hle' x hx), e1⟩
      · rw [e6, ins, ite_eq_right fun h => hc (by simpa using h.2)]
        simp
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · exact List.mem_cons_of_mem _ (e3 x hx)
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact .inl (by simp)
        · exact (e4 x hx).imp_left (List.mem_cons_of_mem _)
      · intro a b hab hc'
        rcases h3 a b hab with ⟨rfl, rfl⟩ | hab
        · exact absurd hc' hc
        · obtain ⟨y, hy, h⟩ := e5 a b hab hc'
          exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

/-- The points of the table: the ends `-M` and `M` and the roots. -/
structure Inv (v : ℕ → ℝ) (M : ℝ) (L : List UP) (pts : List ℝ) : Prop where
  sorted : pts.Pairwise (· < ·)
  lo : -M ∈ pts
  hi : M ∈ pts
  bd : ∀ x ∈ pts, |x| ≤ M
  roots : ∀ q ∈ L, Roots v pts q
  why : ∀ x ∈ pts, |x| < M → ∃ q ∈ L, ev v q.headI ≠ 0 ∧ pv v q x = 0

variable {v : ℕ → ℝ} {M : ℝ} {L : List UP} {pts : List ℝ} {σ : List (MP × SignType)}

theorem Inv.between (h : Inv v M L pts) (hL : Down L) {q : UP} (hq : q ∈ L) {u w z : ℝ}
    (ha : Adj pts u w) (h1 : u < z) (h2 : z < w) : SignType.sign (pv v q z) =
      if SignType.sign (pv v q u) = 0 then SignType.sign (pv v q w)
      else SignType.sign (pv v q u) := by
  by_cases h0 : q = []
  · subst h0; simp [pv]
  · exact sign_between (h.roots q hq) (h.roots _ (hL.der_mem hq h0)) ha h1 h2

theorem Inv.abs_lt_of_adj (h : Inv v M L pts) {u w z : ℝ} (ha : Adj pts u w) (h1 : u < z)
    (h2 : z < w) : |z| < M := by
  have h3 := abs_le.1 (h.bd u ha.1)
  have h4 := abs_le.1 (h.bd w ha.2.1)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem pv_tail {p : UP} (h : ev v p.headI = 0) : pv v p = pv v p.tail := by
  cases p with
  | nil => rfl
  | cons c p => funext x; simp only [List.headI_cons] at h; simp [pv, h]

theorem psgn_spec {p : UP} (h : Inv v M L pts) (hL : Down (p :: L)) (hM : 0 < M) (hF : Far v M p)
    (hσ : ∀ q ∈ p :: L, lc σ q = SignType.sign (ev v q.headI)) {x : ℝ} (hx : x ∈ pts) :
    psgn σ p (colOf v M L x) = SignType.sign (pv v p x) := by
  have hp := hσ p (by simp)
  rw [psgn]
  split_ifs with h1 h2
  · rw [hp, sign_eq_zero_iff] at h1
    rw [pv_tail h1]
    by_cases h0 : p = []
    · subst h0
      by_cases h3 : [] ∈ L
      · exact look_map L (fun q => SignType.sign (pv v q x)) h3
      · have : ∀ L' : List UP, [] ∉ L' →
            look (L'.map fun q => (q, SignType.sign (pv v q x))) [] = 0 := by
          intro L' h'
          induction L' with
          | nil => rfl
          | cons b L' ih =>
            rw [List.mem_cons, not_or] at h'
            simp only [look, List.map_cons, List.foldr_cons] at *
            rw [ite_eq_right fun h => h'.1 h.symm]
            exact ih h'.2
        exact (this L h3).trans (by simp [pv])
    · exact look_map L (fun q => SignType.sign (pv v q x)) (hL.2.1 h0).1
  · have hx' : |x| < M := by
      by_contra h3
      rw [colOf, ite_eq_left (not_lt.1 h3)] at h2
      rw [sign_eq_zero_iff.1 h2, abs_zero] at h3
      exact h3 hM
    obtain ⟨q, hq, h3, h4⟩ := h.why x hx hx'
    obtain ⟨h5, h6, h7⟩ := findRoot_spec σ L (fun q => SignType.sign (pv v q x))
      ⟨q, hq, by simp [h4], by rw [hσ q (by simp [hq]), sign_eq_zero_iff]; exact h3⟩
    rw [colOf]
    set r := findRoot σ (L.map fun q => (q, SignType.sign (pv v q x)))
    rw [hσ r (by simp [h5]), sign_eq_zero_iff] at h7
    have h8 : r ≠ [] := fun h => h7 (by rw [h]; rfl)
    exact (look_map L (fun q => SignType.sign (pv v q x)) (hL.2.2.1 r h5 h8)).trans
      (sign_pv_rem v p r x h7 (sign_eq_zero_iff.1 h6))
  · have hx' : M ≤ |x| := by
      by_contra h3
      exact h2 (by rw [colOf, ite_eq_right h3])
    rw [hp, sign_eq_zero_iff] at h1
    rw [hF.1 h1 x hx', hp, colOf, ite_eq_left hx']
    generalize p.tail = t
    induction t with
    | nil => simp
    | cons c t ih => rw [List.foldr_cons, ih, List.length_cons, pow_succ, mul_assoc]

theorem Inv.exists_splice (h : Inv v M L pts) (g : ℝ → Col) (o : Option UP) (P : ℝ → Prop)
    (hP : ∀ a b, Adj pts a b → chk o (g a) (g b) →
      ∃ z, a < z ∧ z < b ∧ midc o (g a) (g b) = g z ∧ P z) :
    ∃ pts' : List ℝ, pts'.Pairwise (· < ·) ∧ splice o (pts.map g) = pts'.map g ∧
      (∀ x ∈ pts, x ∈ pts') ∧ (∀ z ∈ pts', z ∈ pts ∨ P z) ∧
      ∀ a b, Adj pts a b → chk o (g a) (g b) → ∃ z ∈ pts', a < z ∧ z < b ∧ P z := by
  cases pts with
  | nil => exact absurd h.lo (by simp)
  | cons u r =>
    obtain ⟨r', h'⟩ := splice_spec g o P r u h.sorted hP
    exact ⟨u :: r', h'⟩

theorem addp_spec {p : UP} (h : Inv v M L pts) (hL : Down (p :: L)) (hM : 0 < M) (hF : Far v M p)
    (hσ : ∀ q ∈ p :: L, lc σ q = SignType.sign (ev v q.headI)) :
    ∃ pts', Inv v M (p :: L) pts' ∧
      addp σ p (pts.map (colOf v M L)) = pts'.map (colOf v M (p :: L)) := by
  have hlook : ∀ x, ∀ q ∈ p :: L, look (colOf v M (p :: L) x).2 q = SignType.sign (pv v q x) :=
    fun x q hq => look_map (p :: L) (fun q => SignType.sign (pv v q x)) hq
  have hchk : ∀ a b, chk (some p) (colOf v M (p :: L) a) (colOf v M (p :: L) b) ↔
      SignType.sign (pv v p a) * SignType.sign (pv v p b) = -1 := by
    intro a b
    rw [chk, Option.getD_some, hlook a p (by simp), hlook b p (by simp)]
    simp
  have e1 : ((pts.map (colOf v M L)).map fun c => (c.1, (p, psgn σ p c) :: c.2)) =
      pts.map (colOf v M (p :: L)) := by
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    rw [Function.comp_apply, psgn_spec h hL hM hF hσ hx]
    rfl
  obtain ⟨pts', c1, c2, c3, c4, c5⟩ := h.exists_splice (colOf v M (p :: L)) (some p)
    (fun z => |z| < M ∧ ev v p.headI ≠ 0 ∧ pv v p z = 0) (by
      intro a b hab hc
      rw [hchk] at hc
      obtain ⟨z, h1, h2, h3⟩ := exists_root_of_sign (continuous_pv v p) hab.2.2.1 hc
      have hz := h.abs_lt_of_adj hab h1 h2
      refine ⟨z, h1, h2, ?_, hz, fun h0 => ?_, h3⟩
      · refine Prod.ext (ite_eq_right (not_le.2 hz)).symm ?_
        simp only [midc, colOf, List.map_map]
        refine List.map_congr_left fun q hq => ?_
        simp only [Function.comp_apply, Option.some.injEq, Prod.mk.injEq, true_and]
        split_ifs with h4 h5
        · rw [h4, h3, sign_zero]
        · have hq' := (List.mem_cons.1 hq).resolve_left h4
          rw [h.between hL.2.2.2 hq' hab h1 h2, ite_eq_left h5]
          exact hlook b q hq
        · have hq' := (List.mem_cons.1 hq).resolve_left h4
          rw [h.between hL.2.2.2 hq' hab h1 h2, ite_eq_right h5]
      · by_cases hp : p = []
        · subst hp; simp [pv] at hc
        · rcases h.roots _ (hL.2.1 hp).1 with h4 | h4
          · rw [pv_tail h0, h4 a] at hc; simp at hc
          · exact hab.2.2.2 z (h4 z (by rw [← pv_tail h0]; exact h3)) ⟨h1, h2⟩)
  refine ⟨pts', ⟨c1, c3 _ h.lo, c3 _ h.hi, fun x hx => ?_, fun q hq => ?_, fun x hx hxM => ?_⟩, ?_⟩
  · exact (c4 x hx).elim (h.bd x) fun h => h.1.le
  · rcases List.mem_cons.1 hq with rfl | hq
    · by_cases h0 : ∀ x, pv v q x = 0
      · exact .inl h0
      push Not at h0
      refine .inr fun x hx => ?_
      by_cases hxp : x ∈ pts
      · exact c3 x hxp
      have hx1 : |x| < M := by
        by_contra h1
        rcases hF.2 with h2 | h2
        · obtain ⟨y, hy⟩ := h0
          exact hy (h2 y)
        · exact h2 x (not_lt.1 h1) hx
      obtain ⟨u, w, hab, h1, h2⟩ := exists_adj h.lo h.hi (abs_lt.1 hx1).1 (abs_lt.1 hx1).2 hxp
      have hq0 : q ≠ [] := by
        rintro rfl
        obtain ⟨y, hy⟩ := h0
        exact hy rfl
      obtain ⟨h3, h4⟩ := opposite_of_root (h.roots _ (hL.2.1 hq0).2) h0 hab h1 h2 hx
      obtain ⟨z, hz, h5, h6, -, -, h7⟩ := c5 u w hab ((hchk u w).2 h3)
      exact h4 z h5 h6 h7 ▸ hz
    · exact (h.roots q hq).imp_right fun h1 x hx => c3 x (h1 x hx)
  · rcases c4 x hx with h1 | h1
    · obtain ⟨q, hq, h2⟩ := h.why x h1 hxM
      exact ⟨q, List.mem_cons_of_mem _ hq, h2⟩
    · exact ⟨p, by simp, h1.2⟩
  · rw [addp, e1, c2]

theorem table_spec (hM : 0 < M) (L : List UP) (hL : Down L) (hF : ∀ q ∈ L, Far v M q)
    (hσ : ∀ q ∈ L, lc σ q = SignType.sign (ev v q.headI)) :
    ∃ pts, Inv v M L pts ∧ table σ L = pts.map (colOf v M L) := by
  induction L with
  | nil =>
    refine ⟨[-M, M], ⟨by simpa using hM, by simp, by simp, ?_, by simp, ?_⟩, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [abs_of_pos hM]
    · intro x hx h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp [abs_of_pos hM] at h
    · simp [table, colOf, abs_of_pos hM, sign_pos hM, sign_neg (neg_lt_zero.2 hM)]
  | cons p L ih =>
    obtain ⟨pts, h1, h2⟩ := ih hL.2.2.2 (fun q hq => hF q (by simp [hq]))
      fun q hq => hσ q (by simp [hq])
    obtain ⟨pts', h3, h4⟩ := addp_spec h1 hL hM (hF p (by simp)) hσ
    refine ⟨pts', h3, ?_⟩
    rw [← h4, ← h2]; rfl

/-- The columns of the table, with those between neighbours, are the signs that occur. -/
theorem cols_spec (L : List UP) (hL : Down L)
    (hσ : ∀ q ∈ L, lc σ q = SignType.sign (ev v q.headI)) (s : UP → SignType → Prop) :
    (∃ c ∈ splice none (table σ L), ∀ q ∈ L, s q (look c.2 q)) ↔
      ∃ x : ℝ, ∀ q ∈ L, s q (SignType.sign (pv v q x)) := by
  obtain ⟨M, hM, hF⟩ := exists_far v L
  obtain ⟨pts, h1, h2⟩ := table_spec hM L hL hF hσ
  have hlook : ∀ x, ∀ q ∈ L, look (colOf v M L x).2 q = SignType.sign (pv v q x) :=
    fun x q hq => look_map L (fun q => SignType.sign (pv v q x)) hq
  obtain ⟨pts', c1, c2, c3, c4, c5⟩ := h1.exists_splice (colOf v M L) none (fun _ => True) (by
    intro a b hab _
    have h3 : a < (a + b) / 2 := by linarith [hab.2.2.1]
    have h4 : (a + b) / 2 < b := by linarith [hab.2.2.1]
    refine ⟨(a + b) / 2, h3, h4, ?_, trivial⟩
    refine Prod.ext (ite_eq_right (not_le.2 (h1.abs_lt_of_adj hab h3 h4))).symm ?_
    simp only [midc, colOf, List.map_map]
    refine List.map_congr_left fun q hq => ?_
    simp only [Function.comp_apply, reduceCtorEq, ite_false]
    rw [h1.between hL hq hab h3 h4]
    congr 2
    exact hlook b q hq)
  rw [h2, c2]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hc
    exact ⟨x, fun q hq => hlook x q hq ▸ h q hq⟩
  · rintro ⟨x, h⟩
    suffices ∃ z ∈ pts', ∀ q ∈ L, SignType.sign (pv v q x) = SignType.sign (pv v q z) by
      obtain ⟨z, hz, h3⟩ := this
      refine ⟨_, List.mem_map_of_mem hz, fun q hq => ?_⟩
      rw [hlook z q hq, ← h3 q hq]
      exact h q hq
    by_cases hx : M ≤ |x|
    · refine ⟨if 0 < x then M else -M, ?_, fun q hq => (hF q hq).sign_eq hx⟩
      split_ifs
      · exact c3 _ h1.hi
      · exact c3 _ h1.lo
    · by_cases hxp : x ∈ pts
      · exact ⟨x, c3 x hxp, fun q _ => rfl⟩
      · have hx1 := abs_lt.1 (not_le.1 hx)
        obtain ⟨u, w, hab, h3, h4⟩ := exists_adj h1.lo h1.hi hx1.1 hx1.2 hxp
        obtain ⟨z, hz, h5, h6, -⟩ := c5 u w hab (.inl rfl)
        exact ⟨z, hz, fun q hq => by
          rw [h1.between hL hq hab h3 h4, h1.between hL hq hab h5 h6]⟩

end SquareRootLimitPolyominoSitePerimeter.QE
