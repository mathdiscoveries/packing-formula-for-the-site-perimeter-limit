/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Simultaneous

/-!
# Preserving winding on a connected test region

The difference of the crossing sums of two chains with matching
endpoints is locally constant off both chains. For a rectangle
longer than their common box there is a point beyond the box.
The chains then contribute equally throughout its open interior,
provided both avoid it.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round Filter Topology Finset
variable {v w : ℕ → ℝ × ℝ} {n m : ℕ} {p : ℝ × ℝ}

theorem chain_near (hp : ¬ OnChain v n p) :
    ∀ᶠ z in 𝓝 p, chainWind v 0 n z =
      chainWind v 0 n p + endJump (v 0) p z - endJump (v n) p z := by
  induction n with
  | zero => exact Eventually.of_forall fun _ => by simp [chainWind]
  | succ n ih =>
    have he : p ∉ segment ℝ (v n) (v (n+1)) := fun h => hp ⟨n,by omega,h⟩
    have h : ¬OnChain v n p := by rintro ⟨i,hi,e⟩;exact hp ⟨i,by omega,e⟩
    filter_upwards [ih h,edgeWind_near he] with z hz h'
    simp only [chainWind,Nat.Ico_zero_eq_range,sum_range_succ] at hz ⊢
    linarith

theorem wind_diff {T : Set (ℝ × ℝ)} (hT : IsPreconnected T)
    (h0 : v 0 = w 0) (h1 : v n = w m)
    (hv : ∀ z ∈ T, ¬OnChain v n z) (hw : ∀ z ∈ T, ¬OnChain w m z)
    {z t : ℝ × ℝ} (hz : z ∈ T) (ht : t ∈ T) :
    chainWind v 0 n z - chainWind w 0 m z = chainWind v 0 n t - chainWind w 0 m t := by
  refine hT.constant (f := fun q => chainWind v 0 n q - chainWind w 0 m q) (fun q hq => ?_) hz ht
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt,nhds_discrete ℤ,tendsto_pure]
  filter_upwards [chain_near (hv q hq),chain_near (hw q hq)] with x hx hy
  rw [hx,hy,h0,h1];ring

theorem wind_box {l r b t : ℝ} (h0 : v 0 = w 0) (h1 : v n = w m)
    (hv : ∀ i ≤ n, v i ∈ Set.Icc l r ×ˢ Set.Icc b t)
    (hw : ∀ i ≤ m, w i ∈ Set.Icc l r ×ˢ Set.Icc b t)
    (hp : p ∉ Set.Icc l r ×ˢ Set.Icc b t) :
    chainWind v 0 n p = chainWind w 0 m p := by
  have sub {f : ℕ → ℝ × ℝ} {a : ℕ} (h : ∀ i ≤ a, f i ∈ Set.Icc l r ×ˢ Set.Icc b t)
      (i) (hi : i < a) (x) (hx : (x,p.2) ∈ segment ℝ (f i) (f (i+1))) :
      (x,p.2) ∈ Set.Icc l r ×ˢ Set.Icc b t :=
    ((convex_Icc l r).prod (convex_Icc b t)).segment_subset (h i hi.le) (h _ hi) hx
  by_cases h : p.1 < l
  · rw [chainWind_right (Nat.zero_le n) (fun i _ hi x hx => h.trans_le (sub hv i hi x hx).1.1),
      chainWind_right (Nat.zero_le m) (fun i _ hi x hx => h.trans_le (sub hw i hi x hx).1.1),
      h0,h1]
  have H (x) (he : (x,p.2) ∈ Set.Icc l r ×ˢ Set.Icc b t) : x ≤ p.1 := by
    by_contra! e
    exact hp ⟨⟨le_of_not_gt h,e.le.trans he.1.2⟩,he.2⟩
  rw [chainWind_left (fun i _ hi x hx => H x (sub hv i hi x hx)),
    chainWind_left (fun i _ hi x hx => H x (sub hw i hi x hx))]

theorem inner_connected (R : MarkedRectangle) : IsPreconnected R.inner :=
  isPreconnected_Ioo.prod isPreconnected_Ioo

theorem long_agree (R : MarkedRectangle) (h0 : v 0 = w 0) (h1 : v n = w m)
    {l r b t : ℝ} (hv : ∀ i ≤ n, v i ∈ Set.Icc l r ×ˢ Set.Icc b t)
    (hw : ∀ i ≤ m, w i ∈ Set.Icc l r ×ˢ Set.Icc b t)
    (hL : max (r-l) (t-b) < R.long)
    (ho : ∀ z ∈ R.inner, ¬OnChain v n z) (he : ∀ z ∈ R.inner, ¬OnChain w m z)
    {z : ℝ × ℝ} (hz : z ∈ R.inner) : chainWind v 0 n z = chainWind w 0 m z := by
  obtain ⟨p,hp,hp'⟩ : ∃ p ∈ R.inner, p ∉ Set.Icc l r ×ˢ Set.Icc b t := by
    by_contra! h
    have h' := (carrier_subset_closure_inner R).trans (closure_minimal h (isClosed_Icc.prod isClosed_Icc))
    have u := h' (show (R.x₀,R.y₀) ∈ R.carrier from ⟨⟨le_rfl,R.hx.le⟩,le_rfl,R.hy.le⟩)
    have v := h' (show (R.x₁,R.y₁) ∈ R.carrier from ⟨⟨R.hx.le,le_rfl⟩,R.hy.le,le_rfl⟩)
    rw [max_lt_iff,MarkedRectangle.long] at hL
    simp only [Set.mem_prod,Set.mem_Icc] at u v
    split at hL <;> linarith
  apply sub_eq_zero.mp
  rw [wind_diff (inner_connected R) h0 h1 ho he hz hp,wind_box h0 h1 hv hw hp',sub_self]

end SquareRootLimitPolyominoSitePerimeter.Regular
