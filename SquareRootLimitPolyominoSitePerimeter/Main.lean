/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Rate

/-!
# The limit and the bounded problems

The converse estimate applies at any cost to each packing of positive
area. The limit theorem uses the unrestricted supremum. The algebraicity
and decision results apply to each bounded problem.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter
open Filter Topology

/-- The upper estimate for the normalized excess through even perimeters,
both as a limsup and as an eventual bound with arbitrary positive slack. -/
theorem packing_converse (n k : ℕ) (Q : Packing n k) (hA : 0 < Q.area) :
    limsup (fun p : ℕ => (8 * (minSitePerim p : ℝ) - 3 * (p : ℝ)) / √(p : ℝ))
      (atTop ⊓ 𝓟 {p : ℕ | Even p}) ≤ Q.cost / √Q.area ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop ⊓ 𝓟 {p : ℕ | Even p},
      (8 * (minSitePerim p : ℝ) - 3 * (p : ℝ)) / √(p : ℝ) ≤ Q.cost / √Q.area + ε :=
  limsup_le_packing excess_limit n k Q hA

/-- **The main theorem.** Write `p(P)`, `b(P)` for the edge and site perimeter, `D = 8 b(P) - 3 p(P)`,
`B(p)` for the minimum of `b` at edge perimeter `p`, and `S`, `S_m` for the two suprema of packings.
The parts are, in order:

* `1/39 ≤ S ≤ 15/512`;
* `p(P) ≤ S D² + 200 D` for every admissible `P`;
* `(B(p) - 3p/8)/√p → 1/(8√S)` as `p → ∞` through the even integers;
* for every packing with total area `A > 0` and cost `C`, not only for cost at most one, the upper limit
  of `(8 B(p) - 3 p)/√p` through even `p` is at most `C/√A`. This is stated for `Filter.limsup`, and also
  without it: for every `ε > 0` the quotient is at most `C/√A + ε` for all large even `p`;
* `0 ≤ S - S_{M(n)} ≤ 1000/n` for every integer `n ≥ 1000`, with `M(n) = 2^(2^(n^40))`;
* for every `m ≥ 4` the number `S_m` is algebraic over `ℚ`;
* one algorithm decides, for all natural numbers `m ≥ 4`, `a` and `q`, whether `a ≤ q S_m`, and another
  one whether `q S_m ≤ a`. For `q > 0` the two answers compare `S_m` with the rational number `a/q`;
* `S` is a computable real number. -/
theorem polyomino_min_site_perimeter_limit_and_bounds :
    ((1 / 39 : ℝ) ≤ continuumPackingSup ∧ continuumPackingSup ≤ 15 / 512) ∧
    (∀ P : Finset (ℤ × ℤ), AdmissibleHoleFree P →
      (edgePerim P : ℝ) ≤
        continuumPackingSup * (8 * (sitePerim P : ℝ) - 3 * (edgePerim P : ℝ)) ^ 2 +
          200 * (8 * (sitePerim P : ℝ) - 3 * (edgePerim P : ℝ))) ∧
    Tendsto (fun p : ℕ => ((minSitePerim p : ℝ) - 3 * (p : ℝ) / 8) / √(p : ℝ))
      (atTop ⊓ 𝓟 {p : ℕ | Even p}) (𝓝 (1 / (8 * √continuumPackingSup))) ∧
    (∀ (n k : ℕ) (Q : Packing n k), 0 < Q.area →
      limsup (fun p : ℕ => (8 * (minSitePerim p : ℝ) - 3 * (p : ℝ)) / √(p : ℝ))
          (atTop ⊓ 𝓟 {p : ℕ | Even p}) ≤ Q.cost / √Q.area ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ p : ℕ in atTop ⊓ 𝓟 {p : ℕ | Even p},
        (8 * (minSitePerim p : ℝ) - 3 * (p : ℝ)) / √(p : ℝ) ≤ Q.cost / √Q.area + ε) ∧
    (∀ n : ℕ, 1000 ≤ n →
      0 ≤ continuumPackingSup - continuumPackingSupBounded (2 ^ (2 ^ (n ^ 40))) ∧
      continuumPackingSup - continuumPackingSupBounded (2 ^ (2 ^ (n ^ 40))) ≤ 1000 / (n : ℝ)) ∧
    (∀ m : ℕ, 4 ≤ m → IsAlgebraic ℚ (continuumPackingSupBounded m)) ∧
    ComputablePred (fun x : ℕ × ℕ × ℕ =>
      4 ≤ x.1 ∧ (x.2.1 : ℝ) ≤ (x.2.2 : ℝ) * continuumPackingSupBounded x.1) ∧
    ComputablePred (fun x : ℕ × ℕ × ℕ =>
      4 ≤ x.1 ∧ (x.2.2 : ℝ) * continuumPackingSupBounded x.1 ≤ (x.2.1 : ℝ)) ∧
    IsComputableReal continuumPackingSup := by
  exact ⟨⟨one_div_39_le_sup,sup_le⟩,fun P hP => (finite_estimate P hP).2,site_limit,
    packing_converse,fun n hn => ⟨error_nonneg hn,sup_sub_bounded_le n hn⟩,
    bounded_algebraic,lower_comparison.computablePred,upper_comparison.computablePred,computable_sup⟩

end SquareRootLimitPolyominoSitePerimeter
