/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.TimeMesh

/-!
# Cutting a traversal at all scheduled times

Neighboring parts can meet only at their joint. The closing
identification is the only other possible meeting.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round
variable {a m : ℕ} {K : Polygon (ℝ × ℝ) a} {γ : ℝ → ℝ × ℝ}
    {x : ℕ → ℝ} {D : Finset ℝ}

/-- Original set for one time step. -/
def traceAt (γ : ℝ → ℝ × ℝ) (x : ℕ → ℝ) (i : ℕ) := γ '' Icc (x i) (x (i+1))

theorem Mesh.weak {l r : ℝ} (h : Mesh D l r m x) {i j : ℕ} (hi : i ≤ j) (hj : j ≤ m) :
    x i ≤ x j := hi.eq_or_lt.elim (fun e => by rw [e]) (fun e => (h.inc _ _ e hj).le)

theorem Mesh.index_unique {l r : ℝ} (h : Mesh D l r m x) {i j : ℕ}
    (hi : i ≤ m) (hj : j ≤ m) (he : x i = x j) : i = j :=
  le_antisymm (le_of_not_gt fun e => (h.inc _ _ e hi).ne he.symm)
    (le_of_not_gt fun e => (h.inc _ _ e hj).ne he)

theorem trace_cycle (h : Timed K γ) (hx : Mesh D 0 (polygonLength K) (m+1) x)
    {i j} (hij : i < j) (hj : j ≤ m)
    (p) (hi : p ∈ traceAt γ x i) (hj' : p ∈ traceAt γ x j) :
    AtJoint (γ ∘ x) m i j p := by
  obtain ⟨s,hs,rfl⟩ := hi
  obtain ⟨t,ht,he⟩ := hj'
  have ordered := hx.weak (show i+1 ≤ j from hij) (by omega)
  rcases (hs.2.trans (ordered.trans ht.1)).eq_or_lt with e|e
  · have e1 : x (i+1) = x j := by linarith [hs.2,ht.1]
    exact Or.inl ⟨hx.index_unique (by omega) (by omega) e1.symm,
      congrArg γ (by linarith [hs.2,ht.1] : s = x j)⟩
  have h1 := hx.weak (i := 0) (j := i) (by omega) (by omega)
  have h2 := hx.weak (i := j+1) (j := m+1) (by omega) le_rfl
  obtain ⟨hs',ht'⟩ := h.unique _ _ (hx.first.ge.trans (h1.trans hs.1)) e
    ((ht.2.trans h2).trans_eq hx.last) he.symm
  have e1 : x i = x 0 := by linarith [hx.first,hs.1]
  have e2 : x (j+1) = x (m+1) := by linarith [hx.last,ht.2]
  exact Or.inr ⟨hx.index_unique (by omega) (by omega) e1,
    Nat.succ.inj (hx.index_unique (by omega) le_rfl e2),congrArg γ (hs'.trans hx.first.symm)⟩

theorem trace_boundary (h : Timed K γ) (hx : Mesh D 0 (polygonLength K) (m+1) x)
    (p) : p ∈ K.boundary ℝ ↔ ∃ i ≤ m, p ∈ traceAt γ x i := by
  rw [← h.image]
  constructor
  · rintro ⟨t,ht,rfl⟩
    have hl : 0 < polygonLength K := hx.first.ge.trans_lt
      ((hx.inc 0 _ (Nat.succ_pos _) le_rfl).trans_eq hx.last)
    obtain ⟨i,hi,hi'⟩ := mesh_hit hx hl ht
    exact ⟨i,by omega,_,hi',rfl⟩
  rintro ⟨i,hi,t,ht,rfl⟩
  exact ⟨t,⟨hx.first.ge.trans ((hx.weak (Nat.zero_le _) (by omega)).trans ht.1),
    (ht.2.trans (hx.weak (by omega) le_rfl)).trans_eq hx.last⟩,rfl⟩

theorem steps_count {v : ℕ → ℕ → ℝ × ℝ} {N : ℕ → ℕ}
    (hm : 2 ≤ m) (ha : ∀ i ≤ m, Arc (v i) (N i)) :
    3 ≤ ∑ i ∈ Finset.range (m+1), N i := by
  have h : (∑ _i ∈ Finset.range (m+1), (1:ℕ)) ≤ ∑ i ∈ Finset.range (m+1), N i :=
    Finset.sum_le_sum fun i hi => (ha _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).pos
  simp at h;omega

theorem original_parts (h : Timed K γ) (hx : Mesh D 0 (polygonLength K) (m+1) x)
    (hm : 2 ≤ m) :
    ∃ (N : ℕ → ℕ) (v : ℕ → ℕ → ℝ × ℝ), (∀ i ≤ m, Part γ (x i) (x (i+1)) (v i) (N i)) ∧
      ∃ K' : Polygon (ℝ × ℝ) (∑ i ∈ Finset.range (m+1), N i), IsSimplePolygon K' ∧
        K'.boundary ℝ = K.boundary ℝ ∧
        (∀ p, p ∈ K'.boundary ℝ ↔ ∃ i ≤ m, OnChain (v i) (N i) p) ∧
        ∀ p, winding K' p = ∑ i ∈ Finset.range (m+1), chainWind (v i) 0 (N i) p := by
  have part (i) (hi : i ≤ m) : ∃ n v, Part γ (x i) (x (i+1)) v n := by
    apply h.part (hx.first.ge.trans (hx.weak (Nat.zero_le _) (by omega)))
      (hx.inc _ _ i.lt_succ_self (by omega)) ((hx.weak (by omega) le_rfl).trans_eq hx.last)
    rcases Nat.eq_zero_or_pos i with rfl|e
    · exact Or.inr ((hx.inc 1 _ (by omega) le_rfl).trans_eq hx.last).ne
    exact Or.inl (hx.first.ge.trans_lt (hx.inc _ _ e (by omega))).ne'
  choose! N v hv using part
  have ha := fun i hi => (hv i hi).arc
  have e : (γ ∘ x) (m+1) = (γ ∘ x) 0 := by simp [hx.last,hx.first,h.loop]
  obtain ⟨K',hK,hb,_,hw⟩ := arc_cycle v N (γ ∘ x) (by omega : 0 < m) (steps_count hm ha)
    ha e (fun i hi => (hv i hi).left) (fun i hi => (hv i hi).right)
    (fun i j he hj p h1 h2 => trace_cycle h hx he hj p
      (((hv _ (he.le.trans hj)).image _).mp h1) (((hv _ hj).image _).mp h2))
  refine ⟨N,v,hv,K',hK,?_,hb,hw⟩
  ext p
  rw [hb,trace_boundary h hx]
  exact exists_congr fun i => and_congr_right fun hi => (hv i hi).image p

end SquareRootLimitPolyominoSitePerimeter.Regular
