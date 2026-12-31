/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Estimates
public import SquareRootLimitPolyominoSitePerimeter.RoundFill

/-!
# Attainment, suprema and a direct refutation

A lattice square with a single free rectangle already shows that `3/(2√2)`,
the limit this project had conjectured, is too large. This argument does not require the limit formula.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter
open Filter Topology Round

/-- **`B(p)` is a true minimum.** Every admissible `P` has an even edge perimeter of at least four, and
for every even `p ≥ 4` some admissible `P` with `p(P) = p` has `b(P) = B(p)`, while no such `P` has a
smaller site perimeter. -/
theorem min_site_perimeter_attained :
    (∀ P : Finset (ℤ × ℤ), AdmissibleHoleFree P → Even (edgePerim P) ∧ 4 ≤ edgePerim P) ∧
    ∀ p : ℕ, Even p → 4 ≤ p →
      IsLeast {b : ℕ | ∃ P : Finset (ℤ × ℤ),
        AdmissibleHoleFree P ∧ edgePerim P = p ∧ sitePerim P = b} (minSitePerim p) := by
  exact ⟨fun P h => ⟨edgePerim_even P, four_le_edgePerim P h.nonempty⟩,
    fun _ he h4 => minSitePerim_isLeast he h4⟩

/-- **`S` and `S_m` are true suprema.** The real number `S` is the least upper bound of the total areas
of all packings of cost at most one. For every `m ≥ 4`, `S_m` is the least upper bound of those with at
most `m` polygon sides and at most `m` rectangles. All these sets of areas are nonempty. -/
theorem packing_suprema_well_defined :
    (feasibleAreas.Nonempty ∧ IsLUB feasibleAreas continuumPackingSup) ∧
    ∀ m : ℕ, 4 ≤ m → (feasibleAreasBounded m).Nonempty ∧
      IsLUB (feasibleAreasBounded m) (continuumPackingSupBounded m) := by
  exact suprema_well_defined


/-- The four triangles in a single square. -/
def tile : Finset Tri := {(0,0,.S),(0,0,.E),(0,0,.N),(0,0,.W)}

theorem mem_tile (i j : ℤ) (s : Side) : (i,j,s) ∈ tile ↔ i = 0 ∧ j = 0 := by
  cases s <;> simp [tile]

theorem tile_out : (triGraph.induce ((tile : Set Tri)ᶜ)).Connected := by
  apply Joined.connected (1,1,.S) (by simp [mem_tile])
  rintro ⟨i,j,s⟩ ht
  simp only [Set.mem_compl_iff,Finset.mem_coe,mem_tile] at ht
  by_cases h : i = 0
  · have hj : j ≠ 0 := fun e => ht ⟨h,e⟩
    exact (joined_row' i 1 j (by simp [mem_tile,hj]) s .S).trans
      (joined_col' 1 j 1 (by simp [mem_tile]) .S .S)
  · exact (joined_col' i j 1 (by simp [mem_tile,h]) s .S).trans
      (joined_row' i 1 1 (by simp [mem_tile]) .S .S)

/-- The free unit square in lattice coordinates. -/
def unitPlan : LatPacking 1 where
  R := tile
  rect := fun _ => ⟨0,1,0,1,by decide,by decide,true,true⟩
  conn := by
    apply Joined.connected (0,0,.S) (by simp [mem_tile])
    rintro ⟨i,j,s⟩ ht
    obtain ⟨rfl,rfl⟩ := (mem_tile i j s).mp ht
    exact joined_square (by simp [mem_tile]) _ _
  coconn := tile_out
  inside := by
    intro _ i j h s
    change 0 ≤ i ∧ i < 1 ∧ 0 ≤ j ∧ j < 1 at h
    rw [mem_tile]; omega
  disjoint := fun a b h => (h (Subsingleton.elim a b)).elim
  freeEnd := by
    intro _ _
    left
    intro i _ _
    change (i, (0:ℤ)-1, Side.N) ∉ tile; rw [mem_tile]; omega

theorem unitPlan_area : unitPlan.area = 1 := by
  simp [LatPacking.area,unitPlan,LatRect.toMarked,MarkedRectangle.area]

theorem unitPlan_cost : unitPlan.cost = 8 := by
  have h : triPerim tile = 4 := by
    norm_num [triPerim,tile,Tri.across,Tri.next,Tri.prev]
  simp [LatPacking.cost,unitPlan,h];
  norm_num

/-- **The conjectured constant `3/(2√2)` is false, and too large.** The quotients `(B(p) - 3p/8)/√p` do
not converge to `3/(2√2)` as `p → ∞` through the even integers, and `B(p) < 3p/8 + (3/(2√2)) √p` for all
large even `p`. The value was this project's own conjecture, not one taken from a published source. -/
theorem conjectured_constant_refuted :
    ¬ Tendsto (fun p : ℕ => ((minSitePerim p : ℝ) - 3 * (p : ℝ) / 8) / √(p : ℝ))
        (atTop ⊓ 𝓟 {p : ℕ | Even p}) (𝓝 (3 / (2 * √2))) ∧
      ∀ᶠ p : ℕ in atTop ⊓ 𝓟 {p : ℕ | Even p},
        (minSitePerim p : ℝ) < 3 * (p : ℝ) / 8 + 3 / (2 * √2) * √(p : ℝ) := by
  let c := 3 / (2 * √2)
  have hc : (1 : ℝ) < c := by
    unfold c
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h := unitPlan.upper (by rw [unitPlan_area]; norm_num) (4 * (c - 1)) (by linarith)
  rw [unitPlan_area,unitPlan_cost,Real.sqrt_one,div_one] at h
  have hu : ∀ᶠ p : ℕ in evenTop,
      ((minSitePerim p : ℝ) - 3 * p / 8) / √(p : ℝ) ≤ (1+c)/2 := by
    filter_upwards [h] with p hp
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    have e : ((minSitePerim p : ℝ) - 3 * p / 8) / √(p : ℝ) * 2 =
        ((8 * (minSitePerim p : ℝ) - 3 * p) / √(p : ℝ)) / 4 := by ring
    rw [e]; linarith
  constructor
  · intro ht
    have h' : c ≤ (1+c)/2 := le_of_tendsto ht hu
    linarith
  · filter_upwards [hu,tendsto_sqrt_evenTop.eventually_gt_atTop 0] with p hp hpos
    have := (div_lt_iff₀ hpos).mp (hp.trans_lt (show (1+c)/2 < c by linarith))
    change _ < _ + c * _
    linarith

end SquareRootLimitPolyominoSitePerimeter
