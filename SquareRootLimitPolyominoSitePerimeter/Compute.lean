/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.EncMain

/-!
# Evaluating the supremum from the error bound

For denominator k + 1, take the ceiling of (k + 1) times the bounded
supremum at n = 1000(k + 1). The ceiling error and truncation error
occur with opposite signs, so the larger of the two bounds suffices.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter

/-- The complexity bound from Part IV of `sources/proof.md`. -/
def complexity (n : ℕ) : ℕ := 2 ^ (2 ^ (n ^ 40))

theorem complexity_ge {n : ℕ} (hn : 1000 ≤ n) : 4 ≤ complexity n := by
  have h1 : 2 ≤ 2 ^ (n ^ 40) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (n ^ 40) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ (by omega))
  calc 4 = 2 ^ 2 := rfl
    _ ≤ complexity n := Nat.pow_le_pow_right (by norm_num) h1

theorem complexity_primrec : Primrec complexity := by
  have hp : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  exact hp.comp (Primrec.const 2) (hp.comp (Primrec.const 2) (hp.comp Primrec.id (Primrec.const 40)))

theorem bound_range {m : ℕ} (hm : 4 ≤ m) :
    0 < continuumPackingSupBounded m ∧ continuumPackingSupBounded m ≤ 1 := by
  have h := (suprema_well_defined.2 m hm).2
  refine ⟨lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/64) (h.1 (one_div_64_mem_bounded hm)),h.2 ?_⟩
  rintro _ ⟨_,_,Q,_,_,hc,rfl⟩
  exact Q.area_le_one hc

/-- Numerators for evaluating bounded suprema at a primitive recursive sequence of sizes. -/
theorem ceil_primrec {f : ℕ → ℕ} (hf : Primrec f) (h : ∀ k, 4 ≤ f k) :
    Primrec fun k : ℕ => ⌈((k+1 : ℕ) : ℝ) * continuumPackingSupBounded (f k)⌉₊ := by
  classical
  let x := fun k : ℕ => ((k+1 : ℕ) : ℝ) * continuumPackingSupBounded (f k)
  have hx : ∀ k, 0 < x k := fun k => mul_pos (by positivity) (bound_range (h k)).1
  have htop : ∀ k, ⌈x k⌉₊ ≤ k+1 := by
    intro k
    rw [Nat.ceil_le]
    exact mul_le_of_le_one_right (by positivity) (bound_range (h k)).2
  refine Primrec.of_graph ⟨_,Primrec.succ,htop⟩ ?_
  have h₁ : Primrec (fun p : ℕ × ℕ => (f p.1, p.2, p.1+1)) :=
    (hf.comp Primrec.fst).pair (Primrec.snd.pair (Primrec.succ.comp Primrec.fst))
  have h₂ : Primrec (fun p : ℕ × ℕ => (f p.1, p.2-1, p.1+1)) :=
    (hf.comp Primrec.fst).pair ((Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)).pair
      (Primrec.succ.comp Primrec.fst))
  apply PrimrecPred.of_eq ((upper_comparison.comp h₁).and (upper_comparison.comp h₂).not)
  rintro ⟨k,b⟩
  change (4 ≤ f k ∧ x k ≤ (b : ℝ)) ∧ ¬ (4 ≤ f k ∧ x k ≤ ((b-1 : ℕ) : ℝ)) ↔ ⌈x k⌉₊ = b
  rw [and_iff_right (h k),and_iff_right (h k),not_le]
  by_cases hb : b = 0
  · subst b; simp [(hx k).not_ge]
  rw [Nat.ceil_eq_iff hb,and_comm]

theorem computable_of_error (herr : ∀ n : ℕ, 1000 ≤ n →
    continuumPackingSup - continuumPackingSupBounded (complexity n) ≤ 1000 / (n : ℝ)) :
    IsComputableReal continuumPackingSup := by
  let f := fun k : ℕ => complexity (1000*(k+1))
  have hf : Primrec f := complexity_primrec.comp (Primrec.nat_mul.comp (Primrec.const 1000) Primrec.succ)
  have hm : ∀ k, 4 ≤ f k := fun _ => complexity_ge (by omega)
  refine ⟨_,fun _ => 0,(ceil_primrec hf hm).to_comp,Computable.const 0,fun k => ?_⟩
  let a := continuumPackingSupBounded (f k)
  have ha : 0 < a := (bound_range (hm k)).1
  have hu : a ≤ continuumPackingSup := supBounded_le_sup (hm k)
  have hd : 0 < (k : ℝ) + 1 := by positivity
  have h₁ : continuumPackingSup - a ≤ 1 / ((k : ℝ)+1) := by
    refine (herr (1000*(k+1)) (by omega)).trans ?_
    push_cast
    field_simp
    exact le_rfl
  have h₂ := Nat.le_ceil (((k:ℝ)+1)*a)
  have h₃ := Nat.ceil_lt_add_one (mul_pos hd ha).le
  rw [Nat.cast_zero,sub_zero,Nat.cast_add,Nat.cast_one,abs_le]
  change -(1 / _) ≤ _ - (↑⌈((k:ℝ)+1)*a⌉₊ : ℝ) / _ ∧ _ - (↑⌈((k:ℝ)+1)*a⌉₊ : ℝ) / _ ≤ _
  constructor
  · field_simp
    nlinarith [mul_le_mul_of_nonneg_left hu hd.le]
  · have h₄ := (le_div_iff₀ hd).2 (by rw [mul_comm]; exact h₂ :
      a * ((k:ℝ)+1) ≤ (↑⌈((k:ℝ)+1)*a⌉₊ : ℝ))
    linarith

end SquareRootLimitPolyominoSitePerimeter
