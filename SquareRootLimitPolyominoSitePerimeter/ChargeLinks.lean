/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ChargePay

/-!
# The number of links

Every link lies on a chain, and an opposite that is no link leads to a straight vertex or to a live
frame. With the second outline identity this bounds the perimeter by the total length of the chains.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

namespace Charge

open Finset ENNReal

variable {P : Finset (ℤ × ℤ)} {n : ℤ}

/-- Every link lies on a chain, `u` links behind its front end. -/
theorem exists_chain (hn : Inside P n) {g : Frame} (h : Link P g) :
    ∃ u m : ℕ, u < m ∧ IsChain P (g.mv 0 (2 * u)) m := by
  classical
  have hu : ∃ j : ℕ, ¬Link P (g.mv 0 (2 * (j + 1))) := by
    refine ⟨n.toNat, fun h' => ?_⟩
    have := links_near hn h h'
    omega
  have hd : ∃ j : ℕ, ¬Link P (g.mv 0 (-2 * (j + 1))) := by
    refine ⟨n.toNat, fun h' => ?_⟩
    have := links_near hn h h'
    omega
  have u1 := Nat.find_spec hu
  have u2 : ∀ j, j < Nat.find hu → Link P (g.mv 0 (2 * (j + 1))) := fun j hj =>
    not_not.1 (Nat.find_min hu hj)
  have d1 := Nat.find_spec hd
  have d2 : ∀ j, j < Nat.find hd → Link P (g.mv 0 (-2 * (j + 1))) := fun j hj =>
    not_not.1 (Nat.find_min hd hj)
  set u := Nat.find hu
  set d := Nat.find hd
  refine ⟨u, u + d + 1, by omega, by omega, fun i hi => ?_, ?_, ?_⟩
  · rw [Frame.mv_mv]
    rcases lt_trichotomy i u with hlt | heq | hlt
    · have := u2 (u - i - 1) (by omega)
      convert this using 2 <;> omega
    · rw [heq, show (0 : ℤ) + 0 = 0 from rfl, show 2 * (u : ℤ) + -2 * u = 0 by ring, Frame.mv_zero]
      exact h
    · have := d2 (i - u - 1) (by omega)
      convert this using 2 <;> omega
  · rw [Frame.mv_mv]
    convert u1 using 3 <;> omega
  · rw [Frame.mv_mv]
    convert d1 using 3 <;> omega

/-- The four frames of a link that go with the frame `k`. -/
def four (k : Frame) (r f : Bool) : Frame :=
  let k' := if r then (k.mv 0 (-2)).rv else k
  if f then k'.flip else k'

theorem four_sw (g : Frame) : four (four g g.rev g.mir) g.rev g.mir = g := by
  have e : ((((g.mv 0 (-2)).rv.flip.mv 0 (-2)).rv.flip : Frame)) = g :=
    Frame.ext_all fun a b => by simp
  have e' : ((((g.mv 0 (-2)).rv.mv 0 (-2)).rv : Frame)) = g :=
    Frame.ext_all fun a b => by simp
  unfold four
  cases g.rev <;> cases g.mir <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · exact Frame.flip_flip g
  · exact e'
  · exact e

theorem link_four {g : Frame} {r f : Bool} (h : Link P g) : Link P (four g r f) := by
  unfold four
  cases r <;> cases f <;> simp only [Bool.false_eq_true, ite_true, ite_false, link_flip, link_rev] <;>
    exact h

theorem four_plain (g : Frame) : (four g g.rev g.mir).rev = false ∧ (four g g.rev g.mir).mir = false := by
  rcases g with ⟨x, y, s, r, f⟩
  cases r <;> cases f <;> simp [four, Frame.flip, Frame.rv, Frame.mv]

theorem tot_link_le (hn : Inside P n) :
    tot (Link P) ≤ ((4 * ∑ c ∈ chains P n, c.2.2 : ℕ) : ℝ≥0∞) := by
  classical
  let F : Finset Frame := (chains P n).biUnion fun c =>
    (range c.2.2 ×ˢ (univ : Finset (Bool × Bool))).image fun q =>
      four ((top c).mv 0 (-2 * (q.1 : ℕ))) q.2.1 q.2.2
  have hF : ∀ g, Link P g → g ∈ F := by
    intro g hg
    have h1 := link_four (r := g.rev) (f := g.mir) hg
    obtain ⟨h2, h3⟩ := four_plain g
    set k := four g g.rev g.mir with hk
    obtain ⟨u, m, hum, hc⟩ := exists_chain hn h1
    let c : (ℤ × ℤ) × Bool × ℕ := (((k.mv 0 (2 * u)).x, (k.mv 0 (2 * u)).y), k.sw, m)
    have htop : top c = k.mv 0 (2 * u) := by
      ext <;> simp [top, c, Frame.mv, h2, h3]
    refine mem_biUnion.2 ⟨c, (mem_chains hn).2 (by rw [htop]; exact hc), ?_⟩
    refine mem_image.2 ⟨(u, g.rev, g.mir), mem_product.2 ⟨mem_range.2 hum, mem_univ _⟩, ?_⟩
    simp only [htop, Frame.mv_mv]
    rw [show (0 : ℤ) + 0 = 0 from rfl, show 2 * (u : ℤ) + -2 * u = 0 by ring, Frame.mv_zero, hk]
    exact four_sw g
  have h1 : tot (Link P) ≤ (F.card : ℝ≥0∞) := by
    unfold tot
    rw [tsum_eq_sum (s := F) fun g hg => ind_neg fun h => hg (hF g h)]
    refine (sum_le_sum (g := fun _ => (1 : ℝ≥0∞)) fun g _ => ?_).trans (by simp)
    exact (ind_mono fun _ => trivial).trans (ind_pos trivial).le
  refine h1.trans ?_
  have h2 : F.card ≤ 4 * ∑ c ∈ chains P n, c.2.2 := by
    refine card_biUnion_le.trans ?_
    rw [mul_sum]
    refine sum_le_sum fun c _ => card_image_le.trans ?_
    rw [card_product, card_range]
    simp [mul_comm]
  exact_mod_cast h2

/-- An opposite whose neighbour `(0, 1)` has a contact demands a straight vertex or a live frame. -/
theorem onz_le (h : Frame) : ind (Oppo P h ∧ ¬Zero P (h.pt 0 1)) ≤
    ind (Str P h) + ind (Live P (h.mv 0 1).rv) := by
  by_cases hp : Oppo P h ∧ ¬Zero P (h.pt 0 1)
  · obtain ⟨⟨h0, h1, h2, h3, h4⟩, h5⟩ := hp
    by_cases h6 : h.pt 1 1 ∈ P
    · rw [ind_pos (p := Str P h) ⟨h0, h1, h3, h6⟩]
      exact (ind_mono fun _ => trivial).trans ((ind_pos trivial).le.trans le_self_add)
    · rw [ind_pos (p := Live P (h.mv 0 1).rv)]
      · exact (ind_mono fun _ => trivial).trans ((ind_pos trivial).le.trans le_add_self)
      · unfold Live
        rw [zero_pt] at h5
        norm_num at h5 ⊢
        tauto
  · rw [ind_neg hp]; exact zero_le

theorem oppo_le (h : Frame) : ind (Oppo P h) ≤ ind (Link P (h.mv 0 1)) +
    (ind (Oppo P h ∧ ¬Zero P (h.pt 0 1)) + ind (Oppo P h.rv ∧ ¬Zero P (h.rv.pt 0 1))) := by
  by_cases hp : Oppo P h
  · have hp' : Oppo P h.rv := by
      obtain ⟨h0, h1, h2, h3, h4⟩ := hp
      exact ⟨by simpa, by simpa, by simpa, by simpa, by simpa⟩
    rw [ind_pos hp]
    by_cases h1 : Zero P (h.pt 0 1)
    · by_cases h2 : Zero P (h.pt 0 (-1))
      · rw [ind_pos (p := Link P (h.mv 0 1))]
        · exact le_self_add
        · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Frame.pt_mv] <;> norm_num
          · exact h1
          · exact h2
          · exact hp.2.2.2.1
          · exact hp.2.2.2.2
      · rw [ind_pos (p := Oppo P h.rv ∧ ¬Zero P (h.rv.pt 0 1)) ⟨hp', by simpa using h2⟩]
        exact le_add_self.trans le_add_self
    · rw [ind_pos (p := Oppo P h ∧ ¬Zero P (h.pt 0 1)) ⟨hp, h1⟩]
      exact le_self_add.trans le_add_self
  · rw [ind_neg hp]; exact zero_le

theorem tot_oppo_le : tot (Oppo P) ≤ tot (Link P) + 2 * (tot (Str P) + tot (Live P)) := by
  have h1 := ENNReal.tsum_le_tsum (oppo_le (P := P))
  have h2 := ENNReal.tsum_le_tsum (onz_le (P := P))
  rw [ENNReal.tsum_add, ENNReal.tsum_add] at h1
  rw [ENNReal.tsum_add] at h2
  have e1 : ∑' h : Frame, ind (Link P (h.mv 0 1)) = tot (Link P) :=
    (Frame.mvE 0 1).tsum_eq fun g => ind (Link P g)
  have e2 : ∑' h : Frame, ind (Live P (h.mv 0 1).rv) = tot (Live P) :=
    ((Frame.mvE 0 1).trans Frame.rvE).tsum_eq fun g => ind (Live P g)
  have e3 : ∑' h : Frame, ind (Oppo P h.rv ∧ ¬Zero P (h.rv.pt 0 1)) =
      ∑' h : Frame, ind (Oppo P h ∧ ¬Zero P (h.pt 0 1)) :=
    Frame.rvE.tsum_eq fun g => ind (Oppo P g ∧ ¬Zero P (g.pt 0 1))
  rw [e2] at h2
  rw [e1, e3, ← two_mul] at h1
  exact h1.trans (add_le_add le_rfl (mul_le_mul_right h2 2))

theorem bounded_oppo (hn : Inside P n) (g : Frame) (h : Oppo P g) : (g.x, g.y) ∈ box n := by
  rw [← g.pt_zero]
  have : (g.pt 0 0) = ((g.pt 0 0).1, (g.pt 0 0).2) := rfl
  rw [this, mem_box]
  have := pt_near hn g (a := 0) (b := 0) h.2.2.2.1 (by omega) (by omega)
  omega

/-- The perimeter is at most eight times the number of links, up to five times the excess. -/
theorem edgePerim_le (hP : AdmissibleHoleFree P) (hn : Inside P n) :
    (edgePerim P : ℤ) ≤ 8 * ∑ c ∈ chains P n, (c.2.2 : ℤ) +
      5 * (8 * (sitePerim P : ℤ) - 3 * edgePerim P) := by
  obtain ⟨N, a1, a2⟩ := tot_eq_fsum (n := n) (Live P) (bounded_live hn)
  obtain ⟨M, b1, b2⟩ := tot_eq_fsum (n := n) (Str P) (bounded_str hn)
  obtain ⟨K, c1, c2⟩ := tot_eq_fsum (n := n) (Oppo P) (bounded_oppo hn)
  have h1 := outline hP hn
  have h2 := outline_oppo hP hn
  have h3 := tot_oppo_le (P := P)
  have h4 := h3.trans (add_le_add (tot_link_le hn) le_rfl)
  rw [a2, b2, c2] at h4
  have h5 : K ≤ 4 * ∑ c ∈ chains P n, c.2.2 + 2 * (M + N) := by exact_mod_cast h4
  have h6 : (K : ℤ) ≤ 4 * ∑ c ∈ chains P n, (c.2.2 : ℤ) + 2 * (M + N) := by exact_mod_cast h5
  rw [← a1, ← b1] at h1
  rw [← a1, ← b1, ← c1] at h2
  linarith

end Charge

end SquareRootLimitPolyominoSitePerimeter
