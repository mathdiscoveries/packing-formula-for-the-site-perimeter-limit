/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RealComb

/-!
# Free rectangles

After the network of corridors has been cut, every free rectangle still has all the cells that its comb needs.
The four positions of the exposed end are treated in turn.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Finset

namespace Real

/-- Nodes on an exposed base are not good. -/
theorem bad_base {R : Finset Tri} {t : Tri} (hu : t.across ∉ R) {a : ℤ} (h1 : 0 ≤ a) (h2 : a ≤ 2) :
    ¬ Good R (loc 2 t (a, 0)) := by
  intro h
  refine hu (h t.across ⟨2 - a, 0, ⟨by omega, by omega, by omega⟩, ?_⟩)
  rw [loc_across, sub_sub_cancel, neg_zero]

/-- The middle of the base of a triangle of `R` is good unless the base is exposed. -/
theorem good_mid {R : Finset Tri} {t : Tri} (ht : t ∈ R) (hu : t.across ∈ R) :
    Good R (loc 2 t (1, 0)) := by
  rintro u ⟨a, b, hab, he⟩
  rcases loc_unique (by omega) ⟨by omega, by omega, by omega⟩ hab he (by omega) (by omega) with
    ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, q, -⟩ | ⟨-, q, -⟩
  · exact ht
  · exact hu
  · omega
  · omega

variable {k : ℕ}

/-- The width of a rectangle across its axis, in lattice units. -/
def wid (r : LatRect) : ℕ := if r.vertical then (r.x₁ - r.x₀).toNat else (r.y₁ - r.y₀).toNat

/-- The number of unit squares of a rectangle. -/
def cells (r : LatRect) : ℕ := (r.x₁ - r.x₀).toNat * (r.y₁ - r.y₀).toNat

theorem free_gain {N h w : ℕ} (hN : 4 ≤ N) (hh : 1 ≤ h) :
    64 * N ^ 2 * (w * h) - 224 * N * (w * h) ≤ w * (8 * (4 * N * h - 2) * (2 * N - 3)) := by
  have h1 : 4 ≤ N * h := le_trans hN (Nat.le_mul_of_pos_right N hh)
  obtain ⟨u, hu⟩ : ∃ u, 4 * N * h = u + 2 := ⟨4 * N * h - 2, by rw [mul_assoc]; omega⟩
  obtain ⟨v, hv⟩ : ∃ v, 2 * N = v + 3 := ⟨2 * N - 3, by omega⟩
  rw [hu, hv, Nat.add_sub_cancel, Nat.add_sub_cancel, tsub_le_iff_right]
  have e : 64 * N ^ 2 * (w * h) = w * (8 * (4 * N * h) * (2 * N)) := by ring
  rw [e, hu, hv]
  have h2 : 2 * v ≤ 4 * (N * h) := by nlinarith
  have h3 : u ≤ 4 * (N * h) := by rw [mul_assoc] at hu; omega
  have : w * (8 * (u + 2) * (v + 3)) = w * (8 * u * v) + w * (24 * u + 16 * v + 48) := by ring
  rw [this]
  have h4 : w * (24 * u + 16 * v + 48) ≤ w * (224 * (N * h)) := Nat.mul_le_mul_left w (by omega)
  calc w * (8 * u * v) + w * (24 * u + 16 * v + 48) ≤ w * (8 * u * v) + w * (224 * (N * h)) := by omega
    _ = w * (8 * u * v) + 224 * N * (w * h) := by ring

theorem paid_gain {N h w : ℕ} (hN : 4 ≤ N) (hh : 1 ≤ h) (hw : 1 ≤ w) :
    64 * N ^ 2 * (w * h) - 224 * N * (w * h) ≤ 8 * (4 * N * h - 6) * (2 * N * w - 4) := by
  have h1 : 4 ≤ N * h := le_trans hN (Nat.le_mul_of_pos_right N hh)
  have h1' : 4 ≤ N * w := le_trans hN (Nat.le_mul_of_pos_right N hw)
  obtain ⟨u, hu⟩ : ∃ u, 4 * N * h = u + 6 := ⟨4 * N * h - 6, by rw [mul_assoc]; omega⟩
  obtain ⟨v, hv⟩ : ∃ v, 2 * N * w = v + 4 := ⟨2 * N * w - 4, by rw [mul_assoc]; omega⟩
  rw [hu, hv, Nat.add_sub_cancel, Nat.add_sub_cancel, tsub_le_iff_right]
  have e : 64 * N ^ 2 * (w * h) = 8 * (4 * N * h) * (2 * N * w) := by ring
  rw [e, hu, hv]
  have h2 : N * h ≤ N * (w * h) := Nat.mul_le_mul_left N (Nat.le_mul_of_pos_left h hw)
  have h3 : N * w ≤ N * (w * h) := Nat.mul_le_mul_left N (Nat.le_mul_of_pos_right w hh)
  have h4 : u + 6 = 4 * (N * h) := by rw [← hu, mul_assoc]
  have h5 : v + 4 = 2 * (N * w) := by rw [← hv, mul_assoc]
  have : 8 * (u + 6) * (v + 4) = 8 * u * v + (32 * u + 48 * v + 192) := by ring
  rw [this, mul_assoc 224]
  omega

/-- Cells of a free rectangle that the comb needs are still there after the network has been cut. -/
theorem free_op {N lo : ℕ} (hN : 4 ≤ N) (Q : LatPacking k) {P₀ P : Finset (ℤ × ℤ)}
    (hst : Stage N lo Q.R (nodes Q) P₀) (a : Fin k) (hP : P ⊆ P₀)
    (hcl : ∀ c ∈ clR N (Q.rect a), c ∈ P₀ → c ∈ P) (hf : (Q.rect a).free = true) :
    ∃ P', Cut lo P P' (opR N (Q.rect a)) 0
      (64 * N ^ 2 * cells (Q.rect a) - 224 * N * cells (Q.rect a)) := by
  have hend := Q.freeEnd a hf
  have hinside := Q.inside a
  have hPb : P ⊆ base N Q.R := hP.trans hst.cut.sub
  have key : ∀ (t : ℕ → Tri) (w h : ℕ), 1 ≤ h → w * h = cells (Q.rect a) → (∀ i < w, t i ∈ Q.R) →
      (∀ i < w, (t i).across ∉ Q.R) →
      (∀ i < w, ∀ x y : ℤ, 0 ≤ x → x ≤ 8 * N * h - 2 → 2 ≤ y → y ≤ 8 * N - 2 →
        loc (8 * N) (t i) (y, x) ∈ clR N (Q.rect a) ∧
        loc (8 * N) (t i) (y, x) ∉ Net N Q.R (nodes Q) ∧
        (1 ≤ x → loc (8 * N) (t i) (y, x) ∈ opR N (Q.rect a))) →
      (∀ i < w, ∀ i' < w, i ≠ i' → ∀ a b a' b' : ℤ, 2 ≤ b → b ≤ 8 * N - 2 → 2 ≤ b' →
        b' ≤ 8 * N - 2 → loc (8 * N) (t i) (b, a) ≠ loc (8 * N) (t i') (b', a')) →
      ∃ P', Cut lo P P' (opR N (Q.rect a)) 0
        (64 * N ^ 2 * cells (Q.rect a) - 224 * N * cells (Q.rect a)) := by
    intro t w h hh hwh h1 h2 h3 h4
    obtain ⟨P', h5⟩ := free_cut lo hN hh t h1 h2 hPb (Q.rect a)
      (fun i hi x y q1 q2 q3 q4 q5 => hcl _ (h3 i hi x y q1 q2 q3 q4).1
        (hst.cut.mem q5 (h3 i hi x y q1 q2 q3 q4).2.1))
      (fun i hi x y q1 q2 q3 q4 => ⟨opR_subset (by omega) hinside
        ((h3 i hi x y (by omega) q2 q3 q4).2.2 q1), (h3 i hi x y (by omega) q2 q3 q4).2.2 q1⟩) h4
    exact ⟨P', h5.mono subset_rfl le_rfl (hwh ▸ free_gain hN hh)⟩
  have hx := (Q.rect a).hx
  have hy := (Q.rect a).hy
  have hNZ : (4 : ℤ) ≤ N := by exact_mod_cast hN
  have havoid := fun c => net_avoid (N := N) (c := c) (by omega) Q a
  obtain ⟨w, hw⟩ : ∃ w : ℕ, (Q.rect a).x₁ = (Q.rect a).x₀ + w :=
    ⟨((Q.rect a).x₁ - (Q.rect a).x₀).toNat, by omega⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ, (Q.rect a).y₁ = (Q.rect a).y₀ + h :=
    ⟨((Q.rect a).y₁ - (Q.rect a).y₀).toNat, by omega⟩
  have hcells : cells (Q.rect a) = w * h := by unfold cells; rw [hw, hh]; congr 1 <;> omega
  have ew : ((Q.rect a).x₀ + (w : ℤ)) * (8 * N) = (Q.rect a).x₀ * (8 * N) + 8 * N * w := by ring
  have eh : ((Q.rect a).y₀ + (h : ℤ)) * (8 * N) = (Q.rect a).y₀ * (8 * N) + 8 * N * h := by ring
  have hw1 : 1 ≤ w := by omega
  have hh1 : 1 ≤ h := by omega
  have hNw : 8 * (N : ℤ) ≤ 8 * N * w := by
    have : (1 : ℤ) ≤ w := by exact_mod_cast hw1
    nlinarith
  have hNh : 8 * (N : ℤ) ≤ 8 * N * h := by
    have : (1 : ℤ) ≤ h := by exact_mod_cast hh1
    nlinarith
  -- unit strips
  have strip : ∀ (n i : ℕ) (_ : i < n), 0 ≤ (i : ℤ) * (8 * N) ∧ (i : ℤ) * (8 * N) + 8 * N ≤ 8 * N * n := by
    intro n i hi
    have : (i : ℤ) + 1 ≤ n := by exact_mod_cast hi
    constructor
    · positivity
    · nlinarith
  have strip' : ∀ (z : ℤ) (i i' : ℕ) (b b' : ℤ), i ≠ i' → 2 ≤ b → b ≤ 8 * N - 2 → 2 ≤ b' →
      b' ≤ 8 * N - 2 → (z + i) * (8 * N) + b ≠ (z + i') * (8 * N) + b' := by
    intro z i i' b b' hii h1 h2 h3 h4 h5
    have e1 : (z + i) * (8 * N) = z * (8 * N) + i * (8 * N) := by ring
    have e2 : (z + i') * (8 * N) = z * (8 * N) + i' * (8 * N) := by ring
    rcases Nat.lt_or_gt_of_ne hii with h6 | h6
    · have : (i : ℤ) + 1 ≤ i' := by exact_mod_cast h6
      nlinarith
    · have : (i' : ℤ) + 1 ≤ i := by exact_mod_cast h6
      nlinarith
  unfold LatRect.HasFreeEnd at hend
  rw [hw, hh] at havoid
  rw [hw, hh] at hend
  have hsq : ∀ i j : ℤ, (Q.rect a).HasSquare i j ↔ (Q.rect a).x₀ ≤ i ∧ i < (Q.rect a).x₀ + w ∧
      (Q.rect a).y₀ ≤ j ∧ j < (Q.rect a).y₀ + h := by
    intro i j; unfold LatRect.HasSquare; rw [hw, hh]
  have hclR : ∀ c, c ∈ clR N (Q.rect a) ↔ (Q.rect a).x₀ * (8 * N) ≤ c.1 ∧
      c.1 ≤ ((Q.rect a).x₀ + w) * (8 * N) ∧ (Q.rect a).y₀ * (8 * N) ≤ c.2 ∧
      c.2 ≤ ((Q.rect a).y₀ + h) * (8 * N) := by
    intro c; unfold clR; rw [hw, hh]; rfl
  have hopR : ∀ c, c ∈ opR N (Q.rect a) ↔ (Q.rect a).x₀ * (8 * N) < c.1 ∧
      c.1 < ((Q.rect a).x₀ + w) * (8 * N) ∧ (Q.rect a).y₀ * (8 * N) < c.2 ∧
      c.2 < ((Q.rect a).y₀ + h) * (8 * N) := by
    intro c; unfold opR; rw [hw, hh]; rfl
  simp only [ew, eh] at havoid hclR hopR
  clear hcl hst hf hw hh hx hy
  generalize (Q.rect a).x₀ = X at *
  generalize (Q.rect a).y₀ = Y at *
  have ej : ∀ (z : ℤ) (i : ℕ), (z + i) * (8 * N) = z * (8 * N) + i * (8 * N) := fun z i => by ring
  have ej' : ∀ (z : ℤ) (i : ℕ), (z + i + 1) * (8 * N) = z * (8 * N) + i * (8 * N) + 8 * N :=
    fun z i => by ring
  split_ifs at hend with hv
  · rcases hend with he | he
    · -- vertical, the lower end is exposed
      have hbad : ∀ i, 2 * X ≤ i → i ≤ 2 * (X + w) → ¬ Good Q.R (i, 2 * Y) := by
        intro i h1 h2
        obtain ⟨z, z1, z2, z3, z4⟩ := exists_unit (M := 2) (x₀ := X) (x₁ := X + w) (x := i) (by omega)
          (by omega) (by omega) (by omega)
        have := bad_base (t := (z, Y, .S)) (he z z1 z2) (a := i - 2 * z) (by omega) (by omega)
        convert this using 2
        simp only [loc]; exact Prod.ext (by simp only; ring) (by simp only; ring)
      refine key (fun i => (X + i, Y, .S)) w h hh1 hcells.symm
        (fun i hi => hinside _ _ ((hsq _ _).2 ⟨by omega, by omega, by omega, by omega⟩) _)
        (fun i hi => he _ (by omega) (by omega)) ?_ ?_
      · intro i hi x y q1 q2 q3 q4
        obtain ⟨s1, s2⟩ := strip w i hi
        rw [hclR, hopR]
        simp only [loc, ej]
        refine ⟨⟨by omega, by omega, by omega, by omega⟩, fun hc => ?_,
          fun _ => ⟨by omega, by omega, by omega, by omega⟩⟩
        exact havoid _ hc (Or.inl (by simp only; omega)) (Or.inl (by simp only; omega))
          (Or.inr ⟨by simp only; omega, hbad⟩) (Or.inl (by simp only; omega))
      · intro i _ i' _ hii x b x' b' h1 h2 h3 h4 h5
        exact strip' X i i' b b' hii h1 h2 h3 h4 (congrArg Prod.fst h5)
    · -- vertical, the upper end is exposed
      have hbad : ∀ i, 2 * X ≤ i → i ≤ 2 * (X + w) → ¬ Good Q.R (i, 2 * (Y + h)) := by
        intro i h1 h2
        obtain ⟨z, z1, z2, z3, z4⟩ := exists_unit (M := 2) (x₀ := X) (x₁ := X + w) (x := i) (by omega)
          (by omega) (by omega) (by omega)
        have := bad_base (R := Q.R) (t := (z, Y + h - 1, .N)) (by
          simpa only [Tri.across, sub_add_cancel] using he z z1 z2) (a := 2 * z + 2 - i) (by omega)
          (by omega)
        convert this using 2
        simp only [loc]; exact Prod.ext (by simp only; ring) (by simp only; ring)
      refine key (fun i => (X + i, Y + h - 1, .N)) w h hh1 hcells.symm
        (fun i hi => hinside _ _ ((hsq _ _).2 ⟨by omega, by omega, by omega, by omega⟩) _)
        (fun i hi => by
          simpa only [Tri.across, sub_add_cancel] using he (X + i) (by omega) (by omega)) ?_ ?_
      · intro i hi x y q1 q2 q3 q4
        obtain ⟨s1, s2⟩ := strip w i hi
        rw [hclR, hopR]
        simp only [loc, ej', sub_add_cancel, eh]
        refine ⟨⟨by omega, by omega, by omega, by omega⟩, fun hc => ?_,
          fun _ => ⟨by omega, by omega, by omega, by omega⟩⟩
        exact havoid _ hc (Or.inl (by simp only; omega)) (Or.inl (by simp only; omega))
          (Or.inl (by simp only; omega)) (Or.inr ⟨by simp only; omega, hbad⟩)
      · intro i _ i' _ hii x b x' b' h1 h2 h3 h4 h5
        have h6 := congrArg Prod.fst h5
        simp only [loc, ej'] at h6
        exact strip' X i i' (8 * N - b) (8 * N - b') hii (by omega) (by omega) (by omega) (by omega)
          (by rw [ej, ej]; omega)
  · rcases hend with he | he
    · -- horizontal, the left end is exposed
      have hbad : ∀ j, 2 * Y ≤ j → j ≤ 2 * (Y + h) → ¬ Good Q.R (2 * X, j) := by
        intro i h1 h2
        obtain ⟨z, z1, z2, z3, z4⟩ := exists_unit (M := 2) (x₀ := Y) (x₁ := Y + h) (x := i) (by omega)
          (by omega) (by omega) (by omega)
        have := bad_base (t := (X, z, .W)) (he z z1 z2) (a := 2 * z + 2 - i) (by omega) (by omega)
        convert this using 2
        simp only [loc]; exact Prod.ext (by simp only; ring) (by simp only; ring)
      refine key (fun i => (X, Y + i, .W)) h w hw1 (by rw [hcells, mul_comm])
        (fun i hi => hinside _ _ ((hsq _ _).2 ⟨by omega, by omega, by omega, by omega⟩) _)
        (fun i hi => he _ (by omega) (by omega)) ?_ ?_
      · intro i hi x y q1 q2 q3 q4
        obtain ⟨s1, s2⟩ := strip h i hi
        rw [hclR, hopR]
        simp only [loc, ej']
        refine ⟨⟨by omega, by omega, by omega, by omega⟩, fun hc => ?_,
          fun _ => ⟨by omega, by omega, by omega, by omega⟩⟩
        exact havoid _ hc (Or.inr ⟨by simp only; omega, hbad⟩) (Or.inl (by simp only; omega))
          (Or.inl (by simp only; omega)) (Or.inl (by simp only; omega))
      · intro i _ i' _ hii x b x' b' h1 h2 h3 h4 h5
        have h6 := congrArg Prod.snd h5
        simp only [loc, ej'] at h6
        exact strip' Y i i' (8 * N - b) (8 * N - b') hii (by omega) (by omega) (by omega) (by omega)
          (by rw [ej, ej]; omega)
    · -- horizontal, the right end is exposed
      have hbad : ∀ j, 2 * Y ≤ j → j ≤ 2 * (Y + h) → ¬ Good Q.R (2 * (X + w), j) := by
        intro i h1 h2
        obtain ⟨z, z1, z2, z3, z4⟩ := exists_unit (M := 2) (x₀ := Y) (x₁ := Y + h) (x := i) (by omega)
          (by omega) (by omega) (by omega)
        have := bad_base (R := Q.R) (t := (X + w - 1, z, .E)) (by
          simpa only [Tri.across, sub_add_cancel] using he z z1 z2) (a := i - 2 * z) (by omega)
          (by omega)
        convert this using 2
        simp only [loc]; exact Prod.ext (by simp only; ring) (by simp only; ring)
      refine key (fun i => (X + w - 1, Y + i, .E)) h w hw1 (by rw [hcells, mul_comm])
        (fun i hi => hinside _ _ ((hsq _ _).2 ⟨by omega, by omega, by omega, by omega⟩) _)
        (fun i hi => by
          simpa only [Tri.across, sub_add_cancel] using he (Y + i) (by omega) (by omega)) ?_ ?_
      · intro i hi x y q1 q2 q3 q4
        obtain ⟨s1, s2⟩ := strip h i hi
        have ew3 : (w : ℤ) * (8 * N) = 8 * N * w := by ring
        rw [hclR, hopR]
        simp only [loc, ej, sub_add_cancel, ew3]
        refine ⟨⟨by omega, by omega, by omega, by omega⟩, fun hc => ?_,
          fun _ => ⟨by omega, by omega, by omega, by omega⟩⟩
        exact havoid _ hc (Or.inl (by simp only; omega)) (Or.inr ⟨by simp only; omega, hbad⟩)
          (Or.inl (by simp only; omega)) (Or.inl (by simp only; omega))
      · intro i _ i' _ hii x b x' b' h1 h2 h3 h4 h5
        exact strip' Y i i' b b' hii h1 h2 h3 h4 (congrArg Prod.snd h5)

end Real

end SquareRootLimitPolyominoSitePerimeter
