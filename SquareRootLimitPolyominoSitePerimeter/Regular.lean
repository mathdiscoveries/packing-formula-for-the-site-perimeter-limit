/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Energy

/-!
# Quantitative near-linearity on most parameter intervals

For two coordinates of speed at most one we find a dyadic mesh with
at most a fraction 1/n exceptional intervals. On all other intervals
the error in either coordinate is at most the mesh divided by n⁴.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Finset
noncomputable section

/-- Error in units of the mesh, at relative time t. -/
def deviation (f : ℝ → ℝ) (m i : ℕ) (t : ℝ) :=
  (m:ℝ)*(f (((i:ℝ)+t)/m) - f (i/m)) - t * vel f m i

variable {f g : ℝ → ℝ} {m r n : ℕ}

theorem deviation_le (hf : ∀ x y, |f x - f y| ≤ |x-y|) (hm : 0 < m) (hr : 0 < r)
    (i : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    {ε : ℝ} (he : 0 ≤ ε) (h : gap f m r i ≤ ε^2) :
    |deviation f m i t| ≤ ε + 2/r := by
  have hp : (0:ℝ) < r := by positivity
  have hq : (0:ℝ) < m := by positivity
  let j := ⌊t*r⌋₊
  have hj : j ≤ r := Nat.floor_le_of_le (mul_le_of_le_one_left hp.le ht.2)
  let u := (j:ℝ)/r
  have hu : u ≤ t := (div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg ht.1 hp.le))
  have hu' : t - u ≤ 1/r := by
    have ht' : t*r < j + (1:ℝ) := Nat.lt_floor_add_one _
    unfold u; rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hp]; linarith
  have h1 : |deviation f m i u| ≤ ε := by
    apply le_of_sq_le_sq _ he
    rw [sq_abs]
    exact (prefix_error f hm hr i j hj).trans h
  have h2 : |(m:ℝ)*(f ((i+t)/m) - f ((i+u)/m))| ≤ 1/r := by
    rw [abs_mul,Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left (hf _ _) hq.le).trans ?_
    rw [← sub_div,show (i:ℝ)+t-(i+u) = t-u by ring,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hu) hq.le),
      mul_div_cancel₀ _ hq.ne']
    exact hu'
  have h3 : |(t-u)*vel f m i| ≤ 1/r := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hu) (vel_le hf hm i)).trans hu'
  rw [abs_le] at h1 h2 h3 ⊢
  rw [show (2:ℝ)/r = 1/r+1/r by ring]
  unfold deviation at *
  constructor <;> linarith

/-- The sum of both coordinate energies. -/
def total (f g : ℝ → ℝ) (m : ℕ) := energy f m + energy g m

theorem small_step (hf : ∀ x y, |f x - f y| ≤ |x-y|) (hg : ∀ x y, |g x - g y| ≤ |x-y|)
    (hm : 0 < m) (hr : 0 < r) {K : ℕ} {a : ℝ} (hK : 2 < K*a) :
    ∃ j < K, total f g (m*r^j*r) - total f g (m*r^j) ≤ a := by
  by_contra! h
  have h' : ∀ k ≤ K, k*a ≤ total f g (m*r^k) := by
    intro k
    induction k with
    | zero =>
      intro; rw [Nat.cast_zero,zero_mul]
      exact add_nonneg (energy_nonneg _ _) (energy_nonneg _ _)
    | succ k ih =>
      intro hk
      rw [pow_succ,← mul_assoc,Nat.cast_succ]
      linarith [ih (by omega),h k hk]
  have ht := h' K le_rfl
  unfold total at ht
  linarith [energy_le hf (show 0 < m*r^K by positivity),
    energy_le hg (show 0 < m*r^K by positivity)]

theorem few_exceptions (f g : ℝ → ℝ) (hm : 0 < m) (hr : 0 < r) (hn : 0 < n)
    {ε : ℝ} (he : 0 < ε) (h : total f g (m*r) - total f g m ≤ ε^2/n) :
    ∃ D ⊆ range m, D.card * n ≤ m ∧ ∀ i ∈ range m, i ∉ D →
      gap f m r i ≤ ε^2 ∧ gap g m r i ≤ ε^2 := by
  classical
  let d := fun i => gap f m r i + gap g m r i
  let D := (range m).filter fun i => ε^2 < d i
  have hd : ∀ i, 0 ≤ d i := fun i => add_nonneg (gap_nonneg ..) (gap_nonneg ..)
  have hD : D ⊆ range m := filter_subset _ _
  refine ⟨D,hD,?_,?_⟩
  · have h1 : D.card * ε^2 ≤ (m:ℝ) * (ε^2/n) := by
      calc
        _ = ∑ _ ∈ D, ε^2 := by simp
        _ ≤ ∑ i ∈ D, d i := sum_le_sum fun _ hi => (mem_filter.mp hi).2.le
        _ ≤ ∑ i ∈ range m, d i := sum_le_sum_of_subset_of_nonneg hD (fun i _ _ => hd i)
        _ = m * (total f g (m*r) - total f g m) := by
          unfold d total
          rw [sum_add_distrib,← energy_add f hm hr,← energy_add g hm hr]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
    have h2 : (D.card : ℝ) * n ≤ m := by
      field_simp at h1
      linarith
    exact_mod_cast h2
  · intro i hi hi'
    have h1 : d i ≤ ε^2 := le_of_not_gt fun h => hi' (mem_filter.mpr ⟨hi,h⟩)
    unfold d at h1
    constructor <;> linarith [gap_nonneg f m r i,gap_nonneg g m r i]

/-- The regular scale of Part IV.1 of `sources/proof.md`, with mesh 1/m. -/
theorem scale (hf : ∀ x y, |f x - f y| ≤ |x-y|) (hg : ∀ x y, |g x - g y| ≤ |x-y|)
    (hn : 1000 ≤ n) :
    ∃ b : ℕ, b ≤ n^20 ∧ n^10 ≤ 2^b ∧
      ∃ D ⊆ range (2^b), D.card * n ≤ 2^b ∧
        ∀ i ∈ range (2^b), i ∉ D → ∀ t ∈ Set.Icc (0:ℝ) 1,
          |deviation f (2^b) i t| ≤ 1/(n:ℝ)^4 ∧ |deviation g (2^b) i t| ≤ 1/(n:ℝ)^4 := by
  have hn0 : 0 < n := by omega
  have hn1 : (1000:ℝ) ≤ n := by exact_mod_cast hn
  let ε : ℝ := 1 / (2*n^4)
  let r : ℕ := 2^(n^6)
  have hr : 0 < r := by unfold r; positivity
  have he : 0 < ε := by unfold ε; positivity
  have hK : (2:ℝ) < ((n^10 : ℕ):ℝ) * (ε^2/n) := by
    push_cast
    unfold ε
    field_simp
    linarith
  obtain ⟨j,hj,h⟩ := small_step hf hg (show 0 < 2^(n^10) by positivity) hr hK
  let b := n^10 + n^6*j
  have hb : b ≤ n^20 := by
    calc
      _ ≤ n^16 + n^6*n^10 := Nat.add_le_add (Nat.pow_le_pow_right hn0 (by decide))
        (Nat.mul_le_mul_left _ hj.le)
      _ = 2*n^16 := by ring
      _ ≤ n*n^16 := Nat.mul_le_mul_right _ (by omega)
      _ = n^17 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hn0 (by decide)
  have hm : 2^(n^10)*r^j = 2^b := by unfold b r; rw [pow_add,pow_mul]
  rw [hm] at h
  obtain ⟨D,hD,hc,hi⟩ := few_exceptions f g (by positivity) hr hn0 he h
  have hr' : 4*(n:ℝ)^4 ≤ r := by
    have h1 : 4*n^4 ≤ r := by
      calc
        _ ≤ n^2*n^4 := Nat.mul_le_mul_right _ (by nlinarith)
        _ = n^6 := by ring
        _ ≤ _ := Nat.lt_two_pow_self.le
    exact_mod_cast h1
  have hu : ε + 2/r ≤ 1/(n:ℝ)^4 := by
    unfold ε
    field_simp
    linarith
  refine ⟨b,hb,Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by unfold b; omega)),
    D,hD,hc,?_⟩
  intro i hi₁ hi₂ t ht
  exact ⟨(deviation_le hf (by positivity) hr i ht he.le (hi i hi₁ hi₂).1).trans hu,
    (deviation_le hg (by positivity) hr i ht he.le (hi i hi₁ hi₂).2).trans hu⟩

end
end SquareRootLimitPolyominoSitePerimeter.Regular
