/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.PaidStrip

/-!
# A mesh protecting the free rectangles

Add both transverse endpoints of each free vertical rectangle to
the projected window cuts and a grid of step 1/n. This bounds the
number of strips independently of the number of paid rectangles.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter
open Finset
variable {a k n : ℕ}

namespace Regular

theorem Controls.mono {K : Polygon (ℝ × ℝ) a} {D E : Finset ℝ} {d : ℝ}
    (h : Controls K D d) (he : D ⊆ E) : Controls K E d :=
  fun x y z hxy hc => h x y z hxy (fun c hD => hc c (he hD))

theorem grid_gap {l u v : ℝ} (hn : 0 < n) (hu : l ≤ u) (hv : v ≤ l+1)
    (h : ∀ j < n+1, l+(j:ℕ)/(n:ℝ) ∉ Set.Ioo u v) : v-u ≤ 1/(n:ℝ) := by
  have hp : (0:ℝ) < n := by positivity
  by_contra! he
  let j := ⌊(u-l)*n⌋₊
  have h1 : (j:ℝ) ≤ (u-l)*n := Nat.floor_le (mul_nonneg (by linarith) hp.le)
  have h2 : (u-l)*n < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have h3 : j < n := by
    exact_mod_cast h1.trans_lt (mul_lt_of_lt_one_left hp (by linarith [one_div_pos.mpr hp]))
  apply h (j+1) (by omega)
  push_cast
  constructor
  · rw [← sub_lt_iff_lt_add',lt_div_iff₀ hp];exact h2
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ hp]
  linarith [(div_lt_iff₀ hp).mp he]

theorem paid_grid (Q : Packing a k) (hQ : Q.cost ≤ 1) (hn : 0 < n) :
    ∃ (D : Finset ℝ) (l r : ℝ) (m : ℕ) (x : ℕ → ℝ),
      (∀ i, l ≤ (Q.rect i).x₀ ∧ (Q.rect i).x₁ ≤ r) ∧
      Controls Q.polygon D (1/n) ∧ Guards Q D ∧ Mesh D l r m x ∧
      (∀ i < m, x (i+1)-x i ≤ 1/(n:ℝ)) ∧ m ≤ 3*n+2+2*Q.tally true true := by
  obtain ⟨a,rfl⟩ : ∃ b, a = b+1 := ⟨a-1,by have := Q.simple.1;omega⟩
  let l := (Q.polygon 0).1 - 1/2
  let G := (range (n+1)).image (fun j : ℕ => l+(j:ℝ)/n)
  let I := univ.filter fun i => (Q.rect i).vertical = true ∧ (Q.rect i).free = true
  let L := I.image fun i => (Q.rect i).x₀
  let R := I.image fun i => (Q.rect i).x₁
  obtain ⟨E,hE,he⟩ := packing_cuts Q hQ hn
  let D := (E ∪ G) ∪ (L ∪ R)
  have hd : D.card ≤ 3*n+1+2*Q.tally true true := by
    have h1 : G.card ≤ n+1 := card_image_le.trans (card_range _).le
    have h2 : L.card ≤ Q.tally true true := card_image_le
    have h3 : R.card ≤ Q.tally true true := card_image_le
    exact (card_union_le ..).trans ((add_le_add (card_union_le E G) (card_union_le L R)).trans
      (by omega))
  obtain ⟨m,hm,x,hx⟩ := mesh D (show l < l+1 by linarith)
  refine ⟨D,l,l+1,m,x,?_,he.mono (by unfold D;grind),?_,hx,?_,by omega⟩
  · intro i
    let b := Q.rect i
    have hxy (t) (ht : t ∈ Set.Icc b.x₀ b.x₁) : l ≤ t ∧ t ≤ l+1 := by
      have h := Metric.mem_closedBall.mp (polygonDisk_subset_length _
        (Q.inside i (show (t,b.y₀) ∈ b.carrier from ⟨ht,le_rfl,b.hy.le⟩)))
      rw [Prod.dist_eq,max_le_iff,Real.dist_eq,abs_le] at h
      have := Q.paidWidth_nonneg
      unfold Packing.cost at hQ
      unfold l
      simp only at h
      constructor <;> linarith
    exact ⟨(hxy _ ⟨le_rfl,b.hx.le⟩).1,(hxy _ ⟨b.hx.le,le_rfl⟩).2⟩
  · intro i hv hf
    have hi : i ∈ I := mem_filter.mpr ⟨mem_univ _,hv,hf⟩
    exact ⟨mem_union_right _ (mem_union_left _ (mem_image_of_mem _ hi)),
      mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hi))⟩
  · intro i hi
    apply grid_gap hn (l := l)
    · rw [← hx.first]
      rcases Nat.eq_zero_or_pos i with rfl|h
      · exact le_rfl
      exact (hx.inc _ _ h hi.le).le
    · rw [← hx.last]
      rcases (show i+1 ≤ m from hi).eq_or_lt with h|h
      · rw [h]
      exact (hx.inc _ _ h le_rfl).le
    exact fun j hj => hx.clear i hi _ (mem_union_left _
      (mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hj))))

end Regular
end SquareRootLimitPolyominoSitePerimeter
