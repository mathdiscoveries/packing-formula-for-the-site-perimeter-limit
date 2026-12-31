/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ChargeColumn
public import SquareRootLimitPolyominoSitePerimeter.TraceMain
public import SquareRootLimitPolyominoSitePerimeter.Square

/-!
# The finite inequality

Each chain longer than twenty links contributes four unit-width columns.
The area discarded is at most 160 per chain, including the short chains.
The payment estimate controls their number and the total cost.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter

open Finset Charge

/-- Extract the lattice packing used in Part I of `sources/proof.md`. -/
theorem exists_latPacking_of_admissible (P : Finset (ℤ × ℤ)) (hP : AdmissibleHoleFree P) :
    ∃ (k : ℕ) (Q : LatPacking k), Q.cost ≤ 8 * (sitePerim P : ℝ) - 3 * (edgePerim P : ℝ) ∧
      (edgePerim P : ℝ) - 200 * (8 * (sitePerim P : ℝ) - 3 * (edgePerim P : ℝ)) ≤ Q.area := by
  classical
  obtain ⟨n, -, hn⟩ := exists_inside P
  let R := region P n
  have hc : ∀ t, Cov P t → t ∈ R := fun _ => region_of_cov hn
  let S := chains P n
  let A := S.filter fun c => 20 < c.2.2
  let w := fun c : (ℤ × ℤ) × Bool × ℕ => chosen P (top c) c.2.2
  have hl : ∀ c : A, 20 < c.val.2.2 := fun c => (mem_filter.mp c.property).2
  have ht : ∀ c : A, IsChain P (top c.val) c.val.2.2 :=
    fun c => (mem_chains hn).mp (mem_filter.mp c.property).1
  have hw : ∀ c : A, IsChain P (w c.val) c.val.2.2 := fun c => chosen_isChain (ht c)
  let I := ↥A × (Bool × Bool)
  choose r hr ha hf hs using fun a : I => column R P (w a.1.val) (hl a.1) a.2
  let e := (Fintype.equivFin I).symm
  have hinside : ∀ a : I, ∀ i j, (r a).HasSquare i j → ∀ s, (i,j,s) ∈ R := by
    intro a i j hij s
    obtain ⟨b, ⟨h1,h2⟩, he⟩ := hs a i j hij
    have h := (hw a.1).strip' hP (b := b) (by omega)
      (h2.imp (by omega) fun k => ⟨k.1,k.2.1⟩) (offset_bounds a.2) s
    rw [he] at h
    exact hc _ h
  have hd : ∀ a b : I, a ≠ b → ∀ i j, (r a).HasSquare i j → ¬(r b).HasSquare i j := by
    rintro ⟨c,q⟩ ⟨d,z⟩ hne i j h1 h2
    obtain ⟨u,hu,eu⟩ := hs (c,q) i j h1
    obtain ⟨v,hv,ev⟩ := hs (d,z) i j h2
    obtain ⟨g,hg,hg'⟩ := columns hP hc (hw c) (hw d) (hl c) (hl d)
      (offset_bounds q) (offset_bounds z) hu hv (eu.trans ev.symm)
    have he : c = d := Subtype.ext (chains_disjoint hP (ht c) (ht d)
      (on_of_chosen hg) (on_of_chosen hg'))
    subst d
    exact hne (Prod.ext rfl (offset_inj (sqr_inj (eu.trans ev.symm)).1))
  let Q : LatPacking (Fintype.card I) := {
    R := R
    rect := fun j => r (e j)
    conn := region_conn hP hn
    coconn := region_coconn hn
    inside := fun j => hinside (e j)
    disjoint := fun i j hij => hd _ _ (e.injective.ne hij)
    freeEnd := fun j => hf (e j) }
  obtain ⟨M,hM,hM'⟩ := budget hP
  obtain ⟨hp,hk⟩ := chains_paid hP hn hM'
  have hM₁ : (M : ℝ) = 2 * (8 * (sitePerim P : ℝ) - 3 * edgePerim P) - 8 := by exact_mod_cast hM
  refine ⟨_, Q, ?_, ?_⟩
  · have hp' : 4 * (bases R : ℝ) + 2 * halves R +
        ∑ c ∈ S, (width R P (w c) : ℝ) ≤ M := by exact_mod_cast hp
    have he : Q.cost = 2 * triPerim R + (∑ c ∈ A, (width R P (w c) : ℝ)) / 2 := by
      change 2 * triPerim R + (∑ j, if (r (e j)).free then (0 : ℝ) else (r (e j)).toMarked.width) / 2 = _
      rw [Equiv.sum_comp e (fun a => if (r a).free then (0 : ℝ) else (r a).toMarked.width),
        Fintype.sum_prod_type, ← sum_coe_sort A]
      congr 2
      refine sum_congr rfl fun c _ => ?_
      unfold width
      rw [Nat.cast_sum]
      exact sum_congr rfl fun q _ => hr (c,q)
    rw [he, triPerim_eq]
    have hsub := sum_le_sum_of_subset_of_nonneg (filter_subset (fun c => 20 < c.2.2) S)
      (f := fun c => (width R P (w c) : ℝ)) fun _ _ _ => Nat.cast_nonneg _
    change (∑ c ∈ A, (width R P (w c) : ℝ)) ≤ _ at hsub
    linarith
  · have hk' : 4 * (S.card : ℝ) ≤ M := by exact_mod_cast hk
    have he : (edgePerim P : ℝ) ≤ 8 * ∑ c ∈ S, (c.2.2 : ℝ) +
        5 * (8 * (sitePerim P : ℝ) - 3 * edgePerim P) := by exact_mod_cast edgePerim_le hP hn
    have hlow : (∑ c ∈ S, (8 * (c.2.2 : ℝ) - 160)) ≤ Q.area := by
      change _ ≤ ∑ j, (r (e j)).toMarked.area
      rw [Equiv.sum_comp e (fun a => (r a).toMarked.area), Fintype.sum_prod_type]
      calc
        _ ≤ ∑ c ∈ A, (8 * (c.2.2 : ℝ) - 160) := by
          unfold A
          rw [sum_filter]
          refine sum_le_sum fun c _ => ?_
          split
          · exact le_rfl
          · have ht' : (c.2.2 : ℝ) ≤ 20 := by exact_mod_cast (show c.2.2 ≤ 20 by omega)
            linarith
        _ ≤ _ := by
          rw [← sum_coe_sort A]
          refine sum_le_sum fun c _ => ?_
          calc
            _ = ∑ _q : Bool × Bool, (2 * (c.val.2.2 : ℝ) - 40) := by simp; ring
            _ ≤ _ := sum_le_sum fun q _ => ha (c,q)
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hlow
    linarith [Nat.cast_nonneg (α := ℝ) M]

/-- finite lower estimate -/
theorem finite_estimate (P : Finset (ℤ × ℤ)) (hP : AdmissibleHoleFree P) :
    0 ≤ 8 * (sitePerim P : ℝ) - 3 * (edgePerim P : ℝ) ∧ (edgePerim P : ℝ) ≤
      continuumPackingSup * (8 * (sitePerim P : ℝ) - 3 * (edgePerim P : ℝ)) ^ 2 +
        200 * (8 * (sitePerim P : ℝ) - 3 * (edgePerim P : ℝ)) := by
  obtain ⟨k, Q, hc, ha⟩ := exists_latPacking_of_admissible P hP
  obtain ⟨n, Q', -, h1, h2⟩ := Q.exists_packing
  have h3 := Q'.area_le_sup_mul_sq
  have h4 := Q'.cost_pos
  rw [h1, h2] at h3
  rw [h2] at h4
  have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h4.le hc 2) continuumPackingSup_pos.le
  exact ⟨h4.le.trans hc, by linarith⟩


end SquareRootLimitPolyominoSitePerimeter
