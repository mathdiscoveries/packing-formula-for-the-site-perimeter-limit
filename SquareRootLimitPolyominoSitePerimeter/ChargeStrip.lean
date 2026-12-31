/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ChargePay

/-!
# The strips of the chains

The strip of width four along a chain lies in the cover, and at an open end it lies in the cover up to
the base two units further out. Unit columns of strips, trimmed by twenty at both ends or running up to
an exposed unit of the base, have no common square when they belong to different chains.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Charge

open Finset

variable {P : Finset (ℤ × ℤ)}

/-! ## Squares in local coordinates -/

/-- The unit square with the local coordinates `[a, a + 1] × [b, b + 1]`, given by its lower left
corner. -/
def sqr (g : Frame) (a b : ℤ) : ℤ × ℤ :=
  if g.sw then (if g.rev then g.x - b - 1 else g.x + b, if g.mir then g.y - a - 1 else g.y + a)
  else (if g.mir then g.x - a - 1 else g.x + a, if g.rev then g.y - b - 1 else g.y + b)

/-- The side of a square that is the lower one in local coordinates. -/
def low (g : Frame) : Side :=
  if g.sw then (if g.rev then .E else .W) else (if g.rev then .N else .S)

/-- The triangle of a square at a side. -/
def tsq (q : ℤ × ℤ) (s : Side) : Tri := (q.1, q.2, s)

theorem tri_low (g : Frame) (a b : ℤ) : tri (g.mv a b).turn = tsq (sqr g a b) (low g) := by
  rcases g with ⟨x, y, sw, r, m⟩
  cases sw <;> cases r <;> cases m <;>
    simp [tri, Frame.turn, Frame.mv, Frame.pt, sqr, low, tsq, sub_eq_add_neg]

/-- The four triangles of a square by frames. -/
theorem tsq_cases (g : Frame) (a b : ℤ) (s : Side) : tsq (sqr g a b) s = tri (g.mv a b).turn ∨
    tsq (sqr g a b) s = tri (g.mv a (b + 1)).turn.flip ∨ tsq (sqr g a b) s = tri (g.mv a b) ∨
    tsq (sqr g a b) s = tri (g.mv (a + 1) b).flip := by
  rcases g with ⟨x, y, sw, r, m⟩
  cases sw <;> cases r <;> cases m <;> cases s <;>
    simp [tri, Frame.turn, Frame.flip, Frame.mv, Frame.pt, sqr, tsq] <;> omega

theorem sqr_inj {g : Frame} {a b c d : ℤ} (h : sqr g a b = sqr g c d) : a = c ∧ b = d := by
  rcases g with ⟨x, y, sw, r, m⟩
  cases sw <;> cases r <;> cases m <;> simp [sqr] at h <;> omega

theorem sqr_flip (g : Frame) (a b : ℤ) : sqr g.flip a b = sqr g (-a - 1) b := by
  rcases g with ⟨x, y, sw, r, m⟩
  cases sw <;> cases m <;> simp [sqr, Frame.flip] <;> ring

/-- Two frames in relative position: the axes agree or are exchanged. -/
theorem rel (g h : Frame) : ∃ u v ε η : ℤ, (ε = 1 ∨ ε = -1) ∧ (η = 1 ∨ η = -1) ∧
    ((g.sw = h.sw ∧ (∀ a b, h.pt a b = g.pt (u + ε * a) (v + η * b)) ∧
      ∀ a b c d, 2 * c + 1 = 2 * u + ε * (2 * a + 1) → 2 * d + 1 = 2 * v + η * (2 * b + 1) →
        sqr h a b = sqr g c d) ∨
     (h.sw = !g.sw ∧ (∀ a b, h.pt a b = g.pt (u + ε * b) (v + η * a)) ∧
      ∀ a b c d, 2 * c + 1 = 2 * u + ε * (2 * b + 1) → 2 * d + 1 = 2 * v + η * (2 * a + 1) →
        sqr h a b = sqr g c d)) := by
  rcases g with ⟨x, y, sw, r, m⟩
  rcases h with ⟨x', y', sw', r', m'⟩
  have sgc : ∀ b : Bool, sg b = 1 ∨ sg b = -1 := fun b => by cases b <;> simp
  cases sw <;> cases sw'
  · refine ⟨sg m * (x' - x), sg r * (y' - y), sg m * sg m', sg r * sg r', ?_, ?_, Or.inl ⟨rfl, ?_, ?_⟩⟩
    · cases m <;> cases m' <;> simp
    · cases r <;> cases r' <;> simp
    · intro a b
      cases r <;> cases m <;> cases r' <;> cases m' <;> simp [Frame.pt] <;> omega
    · intro a b c d h1 h2
      cases r <;> cases m <;> cases r' <;> cases m' <;> simp [sqr] at h1 h2 ⊢ <;> omega
  · refine ⟨sg m * (x' - x), sg r * (y' - y), sg m * sg r', sg r * sg m', ?_, ?_, Or.inr ⟨rfl, ?_, ?_⟩⟩
    · cases m <;> cases r' <;> simp
    · cases r <;> cases m' <;> simp
    · intro a b
      cases r <;> cases m <;> cases r' <;> cases m' <;> simp [Frame.pt] <;> omega
    · intro a b c d h1 h2
      cases r <;> cases m <;> cases r' <;> cases m' <;> simp [sqr] at h1 h2 ⊢ <;> omega
  · refine ⟨sg m * (y' - y), sg r * (x' - x), sg m * sg r', sg r * sg m', ?_, ?_, Or.inr ⟨rfl, ?_, ?_⟩⟩
    · cases m <;> cases r' <;> simp
    · cases r <;> cases m' <;> simp
    · intro a b
      cases r <;> cases m <;> cases r' <;> cases m' <;> simp [Frame.pt] <;> omega
    · intro a b c d h1 h2
      cases r <;> cases m <;> cases r' <;> cases m' <;> simp [sqr] at h1 h2 ⊢ <;> omega
  · refine ⟨sg m * (y' - y), sg r * (x' - x), sg m * sg m', sg r * sg r', ?_, ?_, Or.inl ⟨rfl, ?_, ?_⟩⟩
    · cases m <;> cases m' <;> simp
    · cases r <;> cases r' <;> simp
    · intro a b
      cases r <;> cases m <;> cases r' <;> cases m' <;> simp [Frame.pt] <;> omega
    · intro a b c d h1 h2
      cases r <;> cases m <;> cases r' <;> cases m' <;> simp [sqr] at h1 h2 ⊢ <;> omega

/-! ## The cells along a chain -/

/-- The occupied cells in the row of a link midpoint. -/
theorem IsChain.odd (hP : AdmissibleHoleFree P) {g : Frame} {m : ℕ} (h : IsChain P g m) {b : ℤ}
    (hb : b % 2 = 1) (h1 : -2 * m < b) (h2 : b < 0) :
    g.pt 1 b ∈ P ∧ g.pt (-1) b ∈ P ∧ g.pt 2 b ∈ P ∧ g.pt (-2) b ∈ P := by
  have hl := h.2.1 ((-b - 1) / 2).toNat (by omega)
  have h3 := link_card hP hl
  have f1 := link_far hP h3 hl
  have f2 := link_far hP h3 (link_flip.2 hl)
  obtain ⟨-, -, l1, l2⟩ := hl
  simp only [Frame.pt_mv, Frame.pt_flip, zero_add] at l1 l2 f1 f2
  have e : (-2 : ℤ) * (((-b - 1) / 2).toNat : ℤ) + -1 = b := by omega
  rw [e] at l1 l2 f1 f2
  exact ⟨l1, l2, f1, f2⟩

theorem IsChain.even {g : Frame} {m : ℕ} (h : IsChain P g m) {b : ℤ} (hb : b % 2 = 0)
    (h1 : -2 * m ≤ b) (h2 : b ≤ 0) : Zero P (g.pt 0 b) ∧ On g m (g.mv 0 b) ∧ Lat P (g.mv 0 b) := by
  have e : (-2 : ℤ) * ((-b / 2).toNat : ℤ) = b := by omega
  have hz := h.zero (i := (-b / 2).toNat) (by omega)
  have hl := h.lat (i := (-b / 2).toNat) (by omega)
  rw [e] at hz hl
  exact ⟨hz, ⟨(-b / 2).toNat, by omega, by rw [e, Frame.pt_mv, add_zero, add_zero]⟩, hl⟩

theorem IsChain.axis {g : Frame} {m : ℕ} (h : IsChain P g m) {b : ℤ}
    (h1 : -2 * m ≤ b) (h2 : b ≤ 0) : g.pt 0 b ∉ P := by
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · exact (h.even hb h1 h2).1.1
  · have := (h.even (b := b + 1) (by omega) (by omega) (by omega)).1
    rw [zero_pt] at this
    simpa using this.2.2.2.2

theorem nonzero_of {g : Frame} {a b c d : ℤ} (h : g.pt c d ∈ P)
    (hd : (c = a ∧ d = b) ∨ (c = a + 1 ∧ d = b) ∨ (c = a - 1 ∧ d = b) ∨ (c = a ∧ d = b + 1) ∨
      (c = a ∧ d = b - 1)) : ¬Zero P (g.pt a b) := by
  rw [zero_pt]
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h]

theorem IsChain.nonzero (hP : AdmissibleHoleFree P) {g : Frame} {m : ℕ} (h : IsChain P g m) {a b : ℤ}
    (h1 : -2 * m ≤ b) (h2 : b ≤ 0) (ha : -2 ≤ a ∧ a ≤ 2) (hab : b % 2 = 1 ∨ a ≠ 0) :
    ¬Zero P (g.pt a b) := by
  have hm := h.1
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · have ha0 : a ≠ 0 := by omega
    -- a link midpoint row next to the row `b`
    obtain ⟨d, hd, hd1, hd2, hd3⟩ : ∃ d, (d = b + 1 ∨ d = b - 1) ∧ d % 2 = 1 ∧ -2 * (m : ℤ) < d ∧ d < 0 := by
      by_cases h0 : b = 0
      · exact ⟨b - 1, Or.inr rfl, by omega, by omega, by omega⟩
      · exact ⟨b + 1, Or.inl rfl, by omega, by omega, by omega⟩
    obtain ⟨o1, o2, o3, o4⟩ := h.odd hP hd1 hd2 hd3
    have : a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact nonzero_of o1 (by omega)
    · exact nonzero_of o2 (by omega)
    · exact nonzero_of o3 (by omega)
    · exact nonzero_of o4 (by omega)
  · obtain ⟨o1, o2, o3, o4⟩ := h.odd hP hb (by omega) (by omega)
    have : a = 0 ∨ a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact nonzero_of o1 (by omega)
    · exact nonzero_of o1 (by omega)
    · exact nonzero_of o2 (by omega)
    · exact nonzero_of o3 (by omega)
    · exact nonzero_of o4 (by omega)

theorem cov_of_ends {h : Frame} (hz : ¬Zero P (h.pt 0 0) ∨ ¬Zero P (h.pt 0 1)) : Cov P (tri h) :=
  cov_of_fil fun hh => hz.elim (fun k => k hh.1) fun k => k hh.2

/-- The strip lies in the cover. -/
theorem IsChain.strip (hP : AdmissibleHoleFree P) {g : Frame} {m : ℕ} (h : IsChain P g m) {a b : ℤ}
    (h1 : -2 * m ≤ b) (h2 : b < 0) (ha : -2 ≤ a ∧ a ≤ 1) (s : Side) : Cov P (tsq (sqr g a b) s) := by
  rcases tsq_cases g a b s with e | e | e | e <;> rw [e] <;> refine cov_of_ends ?_ <;>
    simp only [Frame.pt_turn, Frame.pt_flip, Frame.pt_mv, neg_zero, add_zero]
  · by_cases h0 : a = 0
    · exact Or.inr (h.nonzero hP h1 (by omega) (by omega) (by omega))
    · exact Or.inl (h.nonzero hP h1 (by omega) (by omega) (by omega))
  · by_cases h0 : a = 0
    · exact Or.inr (h.nonzero hP (by omega) (by omega) (by omega) (by omega))
    · exact Or.inl (h.nonzero hP (by omega) (by omega) (by omega) (by omega))
  · by_cases h0 : b % 2 = 1
    · exact Or.inl (h.nonzero hP h1 (by omega) (by omega) (by omega))
    · exact Or.inr (h.nonzero hP (by omega) (by omega) (by omega) (by omega))
  · by_cases h0 : b % 2 = 1
    · exact Or.inl (h.nonzero hP h1 (by omega) (by omega) (by omega))
    · exact Or.inr (h.nonzero hP (by omega) (by omega) (by omega) (by omega))

/-- One half of the triangle at an open end with the squares beside it. -/
theorem Opn.half {g : Frame} (h : Opn P g) {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (s : Side) : Cov P (tsq (sqr g a b) s) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8⟩ := id h
  have z1 : ¬Zero P (g.pt 1 0) := nonzero_of h3 (by omega)
  have z2 : ¬Zero P (g.pt 2 0) := nonzero_of h7 (by omega)
  have z3 : ¬Zero P (g.pt 2 1) := nonzero_of h7 (by omega)
  have mem : ∀ {k : Frame}, k ∈ ot g → Cov P (tri k) := fun hk => cov_of_ot h hk
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases tsq_cases g _ _ s with e | e | e | e <;> rw [e]
  · exact cov_of_ends (Or.inr (by simpa using z1))
  · exact mem (by simp [ot])
  · rw [Frame.mv_zero]; exact mem (by simp [ot])
  · exact cov_of_ends (Or.inl (by simpa using z1))
  · exact mem (by simp [ot])
  · exact mem (by simp [ot])
  · exact mem (by simp [ot])
  · exact mem (by simp [ot])
  · exact cov_of_ends (Or.inl (by simpa using z1))
  · exact cov_of_ends (Or.inr (by simpa using z3))
  · exact cov_of_ends (Or.inl (by simpa using z1))
  · exact cov_of_ends (Or.inl (by simpa using z2))
  · exact cov_of_ends (Or.inr (by simpa using z3))
  · exact mem (by simp [ot])
  · exact mem (by simp [ot])
  · exact cov_of_ends (Or.inl (by simpa using z3))

theorem IsChain.strip' (hP : AdmissibleHoleFree P) {g : Frame} {m : ℕ} (h : IsChain P g m) {a b : ℤ}
    (h1 : -2 * m ≤ b) (h2 : b < 0 ∨ b < 2 ∧ Opn P g) (ha : -2 ≤ a ∧ a ≤ 1) (s : Side) :
    Cov P (tsq (sqr g a b) s) := by
  by_cases h0 : b < 0
  · exact h.strip hP h1 h0 ha s
  · obtain ⟨h3, ho⟩ := h2.resolve_left h0
    by_cases ha0 : 0 ≤ a
    · exact ho.half (by omega) (by omega) s
    · have := ho.flip.half (a := -a - 1) (b := b) (by omega) (by omega) s
      rwa [sqr_flip, show -(-a - 1) - 1 = a by ring] at this

/-! ## Different chains have disjoint columns -/

/-- The square `(a, b)` belongs to the column `a` of the strip. -/
def Sq (R : Finset Tri) (P : Finset (ℤ × ℤ)) (w : Frame) (m : ℕ) (a b : ℤ) : Prop :=
  -2 * (m : ℤ) + 20 ≤ b ∧ (b < -20 ∨ b < 2 ∧ Opn P w ∧ tsq (sqr w a 2) (low w) ∉ R)

/-- Two parallel chains side by side at close distance over at least two rows are the same. -/
theorem parallel (hP : AdmissibleHoleFree P) {w w' : Frame} {m m' : ℕ} (h : IsChain P w m)
    (h' : IsChain P w' m') {u v ε η : ℤ} (hε : ε = 1 ∨ ε = -1) (hη : η = 1 ∨ η = -1)
    (hpt : ∀ a b, w'.pt a b = w.pt (u + ε * a) (v + η * b)) (hu : -3 ≤ u ∧ u ≤ 3) {y : ℤ}
    (h1 : -2 * m + 1 < y) (h2 : y < 0) (h1' : -2 * m' + 1 < η * (y - v)) (h2' : η * (y - v) < 0)
    (h3 : -2 * m' + 1 < η * (y - 1 - v)) (h3' : η * (y - 1 - v) < 0) :
    ∃ g, On w m g ∧ On w' m' g := by
  -- the row of a link midpoint of the first chain
  obtain ⟨z, hz, hz1, hz2, hz3, hz4⟩ : ∃ z, z % 2 = 1 ∧ -2 * (m : ℤ) < z ∧ z < 0 ∧
      -2 * (m' : ℤ) + 1 < η * (z - v) ∧ η * (z - v) < 0 := by
    rcases Int.emod_two_eq_zero_or_one y with hy | hy
    · exact ⟨y - 1, by omega, by omega, by omega, h3, h3'⟩
    · exact ⟨y, hy, by omega, h2, h1', h2'⟩
  have hηη : v + η * (η * (z - v)) = z := by rcases hη with rfl | rfl <;> ring
  obtain ⟨o1, o2, o3, o4⟩ := h.odd hP hz hz1 hz2
  have ax := h'.axis (b := η * (z - v)) (by omega) (by omega)
  rw [hpt, hηη, mul_zero, add_zero] at ax
  rcases Int.emod_two_eq_zero_or_one (η * (z - v)) with hy | hy
  · -- opposite phases
    exfalso
    have z0 := (h'.even hy (by omega) (by omega)).1
    rw [hpt, hηη, mul_zero, add_zero, zero_pt] at z0
    have : u = 0 ∨ u = 1 ∨ u = -1 ∨ u = 2 ∨ u = -2 ∨ u = 3 ∨ u = -3 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at z0 <;> tauto
  · obtain ⟨q1, q2, q3, q4⟩ := h'.odd hP hy (by omega) (by omega)
    rw [hpt, hηη] at q1 q2 q3 q4
    have zu := (h.even (b := z + 1) (by omega) (by omega) (by omega)).1
    have zd := (h.even (b := z - 1) (by omega) (by omega) (by omega)).1
    have zu' := (h'.even (b := η * (z - v) + 1) (by omega) (by omega) (by omega)).1
    have zd' := (h'.even (b := η * (z - v) - 1) (by omega) (by omega) (by omega)).1
    rw [hpt, mul_zero, add_zero] at zu' zd'
    have zz : Zero P (w.pt u (z + 1)) ∧ Zero P (w.pt u (z - 1)) := by
      rcases hη with rfl | rfl
      · rw [show v + 1 * (1 * (z - v) + 1) = z + 1 by ring] at zu'
        rw [show v + 1 * (1 * (z - v) - 1) = z - 1 by ring] at zd'
        exact ⟨zu', zd'⟩
      · rw [show v + -1 * (-1 * (z - v) + 1) = z - 1 by ring] at zu'
        rw [show v + -1 * (-1 * (z - v) - 1) = z + 1 by ring] at zd'
        exact ⟨zd', zu'⟩
    have hc := link_card hP h.link
    by_cases hu0 : u = 0
    · refine ⟨w.mv 0 (z + 1), (h.even (b := z + 1) (by omega) (by omega) (by omega)).2.1, ?_⟩
      have key : ∀ t : ℤ, t % 2 = 0 → -2 * (m' : ℤ) ≤ t → t ≤ 0 → v + η * t = z + 1 →
          On w' m' (w.mv 0 (z + 1)) := by
        intro t t1 t2 t3 t4
        obtain ⟨i, hi, e⟩ := (h'.even t1 t2 t3).2.1
        refine ⟨i, hi, ?_⟩
        rw [← e]
        simp only [Frame.pt_mv, add_zero, hpt, mul_zero, hu0, t4]
      rcases hη with rfl | rfl
      · exact key (1 * (z - v) + 1) (by omega) (by omega) (by omega) (by ring)
      · exact key (-1 * (z - v) - 1) (by omega) (by omega) (by omega) (by ring)
    · exfalso
      rw [zero_pt] at zu zd
      obtain ⟨zz1, zz2⟩ := zz
      rw [zero_pt] at zz1 zz2
      have : u = 1 ∨ u = -1 ∨ u = 2 ∨ u = -2 ∨ u = 3 ∨ u = -3 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ax o1
      · exact ax o2
      · exact ax o3
      · exact ax o4
      · have hd := dom hP hc w.turn z 1 (by simpa using o1) (by simpa using o3)
        have ax0 := h.axis (b := z) (by omega) (by omega)
        norm_num at hd zu zd zz1 zz2
        tauto
      · have hd := dom hP hc w.turn z (-2) (by simpa using o4) (by simpa using o2)
        have ax0 := h.axis (b := z) (by omega) (by omega)
        norm_num at hd zu zd zz1 zz2
        tauto

/-- Perpendicular chains do not cross. -/
theorem crossing (hP : AdmissibleHoleFree P) {w w' : Frame} {m m' : ℕ} (h : IsChain P w m)
    (h' : IsChain P w' m') {u v ε η : ℤ} (hε : ε = 1 ∨ ε = -1) (hη : η = 1 ∨ η = -1)
    (hpt : ∀ a b, w'.pt a b = w.pt (u + ε * b) (v + η * a))
    (h1 : -2 * m ≤ v) (h2 : v ≤ 0) (h1' : -2 * m' ≤ -(ε * u)) (h2' : -(ε * u) ≤ 0) : False := by
  have hεε : u + ε * (-(ε * u)) = 0 := by rcases hε with rfl | rfl <;> ring
  have hc := link_card hP h.link
  rcases Int.emod_two_eq_zero_or_one v with hv | hv <;>
    rcases Int.emod_two_eq_zero_or_one (-(ε * u)) with ht | ht
  · obtain ⟨-, -, l⟩ := h.even hv h1 h2
    obtain ⟨-, -, l'⟩ := h'.even ht h1' h2'
    have e1 : ∀ a b, (w'.mv 0 (-(ε * u))).pt a b = w.pt (ε * b) (v + η * a) := by
      intro a b
      rw [Frame.pt_mv, hpt, show u + ε * (-(ε * u) + b) = u + ε * (-(ε * u)) + ε * b by ring, hεε,
        zero_add, zero_add]
    rw [lat_all] at l'
    refine lat_collinear hP hc l ?_
    rw [lat_all]
    simp only [Frame.pt_turn, Frame.pt_mv, zero_add, e1] at l' ⊢
    rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> norm_num [add_comm, add_left_comm] at l' ⊢ <;>
      tauto
  · have hz := (h.even hv h1 h2).1
    obtain ⟨q1, -, -, -⟩ := h'.odd hP ht (by omega) (by omega)
    rw [hpt, hεε] at q1
    rw [zero_pt] at hz
    rcases hη with rfl | rfl <;> norm_num [← sub_eq_add_neg] at q1 hz <;> tauto
  · have hz := (h'.even ht h1' h2').1
    obtain ⟨o1, o2, -, -⟩ := h.odd hP hv (by omega) (by omega)
    rw [hpt, hεε, mul_zero, add_zero, zero_pt] at hz
    norm_num at hz
    tauto
  · have hz := h'.axis (b := -(ε * u) + 1) (by omega) (by omega)
    obtain ⟨o1, o2, -, -⟩ := h.odd hP hv (by omega) (by omega)
    rw [hpt, show u + ε * (-(ε * u) + 1) = u + ε * (-(ε * u)) + ε by ring, hεε] at hz
    rcases hε with rfl | rfl <;> norm_num at hz <;> tauto
where
  /-- Both links at the origin, written out. -/
  lat_all {g : Frame} : Lat P g ↔
      (Zero P (g.pt 0 0) ∧ Zero P (g.pt 0 (-2)) ∧ g.pt 1 (-1) ∈ P ∧ g.pt (-1) (-1) ∈ P) ∨
      (Zero P (g.pt 0 0) ∧ Zero P (g.pt 0 2) ∧ g.pt 1 1 ∈ P ∧ g.pt (-1) 1 ∈ P) := by
    unfold Lat Link
    simp only [Frame.pt_mv]
    norm_num
    tauto

/-- Two parallel chains with more than twenty links each whose columns have a common square have a common
zero. -/
theorem parallel_free (hP : AdmissibleHoleFree P) {R : Finset Tri} (hR : ∀ t, Cov P t → t ∈ R)
    {w w' : Frame} {m m' : ℕ} (h : IsChain P w m) (h' : IsChain P w' m') (hm : 20 < m) (hm' : 20 < m')
    {u v ε η : ℤ} (hε : ε = 1 ∨ ε = -1) (hη : η = 1 ∨ η = -1)
    (hpt : ∀ a b, w'.pt a b = w.pt (u + ε * a) (v + η * b))
    (hsq : ∀ a b c d, 2 * c + 1 = 2 * u + ε * (2 * a + 1) → 2 * d + 1 = 2 * v + η * (2 * b + 1) →
        sqr w' a b = sqr w c d)
    {a b a' b' : ℤ} (ha : -2 ≤ a ∧ a ≤ 1) (ha' : -2 ≤ a' ∧ a' ≤ 1) (hs : Sq R P w m a b)
    (hs' : Sq R P w' m' a' b') (e1 : 2 * a + 1 = 2 * u + ε * (2 * a' + 1))
    (e2 : 2 * b + 1 = 2 * v + η * (2 * b' + 1)) : ∃ g, On w m g ∧ On w' m' g := by
  have hu : -3 ≤ u ∧ u ≤ 3 := by rcases hε with rfl | rfl <;> omega
  obtain ⟨s1, s2⟩ := hs
  obtain ⟨t1, t2⟩ := hs'
  have t3 : b' < 2 := by omega
  have s3 : b < 2 := by omega
  by_cases hb : b < -2
  · by_cases hb' : b' < -2
    · refine parallel hP h h' hε hη hpt hu (y := b + 1) ?_ ?_ ?_ ?_ ?_ ?_ <;>
        rcases hη with rfl | rfl <;> omega
    · -- the second column ends at an exposed unit next to the first strip
      obtain ⟨-, -, t4⟩ := t2.resolve_left (by omega)
      by_cases hc : 2 * v + η * 5 < 0
      · exfalso
        refine t4 (hR _ ?_)
        rw [hsq a' 2 a ((2 * v + η * 5 - 1) / 2) e1 (by rcases hη with rfl | rfl <;> omega)]
        exact h.strip hP (by rcases hη with rfl | rfl <;> omega)
          (by rcases hη with rfl | rfl <;> omega) ha _
      · refine parallel hP h h' hε hη hpt hu (y := -8) ?_ ?_ ?_ ?_ ?_ ?_ <;>
          rcases hη with rfl | rfl <;> omega
  · obtain ⟨-, -, s4⟩ := s2.resolve_left (by omega)
    -- the unit above the first column in the coordinates of the second chain
    by_cases hc : b' + η * (2 - b) < 0 ∨ b' + η * (2 - b) < b' ∧ Opn P w'
    · exfalso
      refine s4 (hR _ ?_)
      rw [← hsq a' (b' + η * (2 - b)) a 2 e1 (by rcases hη with rfl | rfl <;> omega)]
      refine h'.strip' hP (by rcases hη with rfl | rfl <;> omega) ?_ ha' _
      exact hc.imp id fun k => ⟨by omega, k.2⟩
    · have hη1 : η = 1 ∨ b' < -20 := by
        rcases hη with hη | hη
        · exact Or.inl hη
        · refine Or.inr (by_contra fun k => hc (Or.inr ⟨?_, (t2.resolve_left k).2.1⟩))
          rw [hη]; omega
      push Not at hc
      refine parallel hP h h' hε hη hpt hu (y := -8) ?_ ?_ ?_ ?_ ?_ ?_ <;>
        rcases hη with rfl | rfl <;> omega

/-- Columns with a common square belong to chains with a common zero. -/
theorem columns (hP : AdmissibleHoleFree P) {R : Finset Tri} (hR : ∀ t, Cov P t → t ∈ R)
    {w w' : Frame} {m m' : ℕ} (h : IsChain P w m) (h' : IsChain P w' m') (hm : 20 < m) (hm' : 20 < m')
    {a b a' b' : ℤ} (ha : -2 ≤ a ∧ a ≤ 1) (ha' : -2 ≤ a' ∧ a' ≤ 1) (hs : Sq R P w m a b)
    (hs' : Sq R P w' m' a' b') (e : sqr w a b = sqr w' a' b') : ∃ g, On w m g ∧ On w' m' g := by
  obtain ⟨u, v, ε, η, hε, hη, ⟨-, hpt, hsq⟩ | ⟨-, hpt, hsq⟩⟩ := rel w w'
  · rw [hsq a' b' ((2 * u + ε * (2 * a' + 1) - 1) / 2) ((2 * v + η * (2 * b' + 1) - 1) / 2)
      (by rcases hε with rfl | rfl <;> omega) (by rcases hη with rfl | rfl <;> omega)] at e
    obtain ⟨e1, e2⟩ := sqr_inj e
    exact parallel_free hP hR h h' hm hm' hε hη hpt hsq ha ha' hs hs'
      (by rcases hε with rfl | rfl <;> omega) (by rcases hη with rfl | rfl <;> omega)
  · exfalso
    rw [hsq a' b' ((2 * u + ε * (2 * b' + 1) - 1) / 2) ((2 * v + η * (2 * a' + 1) - 1) / 2)
      (by rcases hε with rfl | rfl <;> omega) (by rcases hη with rfl | rfl <;> omega)] at e
    obtain ⟨e1, e2⟩ := sqr_inj e
    have e1 : 2 * a + 1 = 2 * u + ε * (2 * b' + 1) := by rcases hε with rfl | rfl <;> omega
    have e2 : 2 * b + 1 = 2 * v + η * (2 * a' + 1) := by rcases hη with rfl | rfl <;> omega
    obtain ⟨s1, s2⟩ := hs
    obtain ⟨t1, t2⟩ := hs'
    have cv : b < 0 ∨ b < 2 ∧ Opn P w := by
      rcases s2 with k | k
      · exact Or.inl (by omega)
      · exact Or.inr ⟨k.1, k.2.1⟩
    have cv' : b' < 0 ∨ b' < 2 ∧ Opn P w' := by
      rcases t2 with k | k
      · exact Or.inl (by omega)
      · exact Or.inr ⟨k.1, k.2.1⟩
    by_cases hv : v ≤ 0
    · by_cases ht : -(ε * u) ≤ 0
      · exact crossing hP h h' hε hη hpt (by rcases hη with rfl | rfl <;> omega) hv
          (by rcases hε with rfl | rfl <;> omega) ht
      · -- the end of the second chain is exposed inside the first strip
        obtain ⟨t3, -, t4⟩ := t2.resolve_left (by rcases hε with rfl | rfl <;> omega)
        refine t4 (hR _ ?_)
        rw [hsq a' 2 ((2 * u + ε * 5 - 1) / 2) b (by rcases hε with rfl | rfl <;> omega) e2]
        exact h.strip' hP (by omega) cv (by rcases hε with rfl | rfl <;> omega) _
    · obtain ⟨s3, -, s4⟩ := s2.resolve_left (by rcases hη with rfl | rfl <;> omega)
      refine s4 (hR _ ?_)
      rw [← hsq ((η * (5 - 2 * v) - 1) / 2) b' a 2 e1 (by rcases hη with rfl | rfl <;> omega)]
      exact h'.strip' hP (by omega) cv' (by rcases hη with rfl | rfl <;> omega) _

end Charge

end SquareRootLimitPolyominoSitePerimeter
