/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.LocalGroup

/-!
# Joining the graphs of successive strips before inserting the connectors

A run records a common clearance above an affine function, a cost
budget, and the slots requiring horizontal segments. Two runs that
agree at their common endpoint can share that vertex. In particular
joining runs adds no connector length.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Round Set Finset
variable {A s Y u v : ℝ} {p q r : ℝ × ℝ} {m n : ℕ} {F G : ℝ → ℝ → Prop}

/-- A graph between p and q lying above the affine function A+s*x
and below the seam Y, taking time at most u. Every interval requested
by F occurs as a horizontal edge of the graph. -/
structure Run (A s Y : ℝ) (p q : ℝ × ℝ) (n : ℕ) (u : ℝ) (F : ℝ → ℝ → Prop)
    (g : ℕ → ℝ × ℝ) : Prop where
  first : g 0 = p
  last : g n = q
  strict : ∀ i < n, (g i).1 < (g (i+1)).1
  below : ∀ i ≤ n, (g i).2 < Y
  clear : ∀ z, OnChain g n z → A+s*z.1 < z.2
  cost : time g n ≤ u
  flat : ∀ l r, F l r → ∃ i < n, (g i).1 = l ∧ (g (i+1)).1 = r ∧ (g i).2 = (g (i+1)).2

theorem Run.append {g f : ℕ → ℝ × ℝ} (h : Run A s Y p q n u F g) (e : Run A s Y q r m v G f) :
    Run A s Y p r (n+m) (u+v) (fun l t => F l t ∨ G l t) (splice g f n) := by
  have he := h.last.trans e.first.symm
  refine ⟨(splice_left he (Nat.zero_le _)).trans h.first,(splice_right ..).trans e.last,
    ?_,?_,?_,?_,?_⟩
  · intro i hi
    by_cases h1 : i < n
    · rw [splice_left he h1.le,splice_left he h1];exact h.strict i h1
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h1)
    rw [add_assoc,splice_right,splice_right];exact e.strict _ (by omega)
  · intro i hi
    rcases le_total i n with h1|h1
    · rw [splice_left he h1];exact h.below i h1
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [splice_right];exact e.below _ (by omega)
  · rintro z ⟨i,hi,hz⟩
    by_cases h1 : i < n
    · exact h.clear z ⟨i,h1,by rwa [splice_left he h1.le,splice_left he h1] at hz⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h1)
    exact e.clear z ⟨i,by omega,by rwa [add_assoc,splice_right,splice_right] at hz⟩
  · exact (splice_sum he m dist).trans_le (add_le_add h.cost e.cost)
  · rintro l t (ht|ht)
    · obtain ⟨i,hi,hg⟩ := h.flat l t ht
      exact ⟨i,by omega,by rwa [splice_left he hi.le,splice_left he hi]⟩
    obtain ⟨i,hi,hg⟩ := e.flat l t ht
    exact ⟨n+i,by omega,by rwa [add_assoc,splice_right,splice_right]⟩

theorem Run.weaken {g : ℕ → ℝ × ℝ} (h : Run A s Y p q n u F g)
    (hc : u ≤ v) (hf : ∀ l r, G l r → F l r) :
    Run A s Y p q n v G g :=
  ⟨h.first,h.last,h.strict,h.below,h.clear,h.cost.trans hc,fun l r he => h.flat l r (hf l r he)⟩

variable {ι β : Type} [Fintype ι] {pat : ι → β} {wt : ι → ℝ} {x : ℕ → ℝ}
  {label : ℕ → β} {η δ : ℝ}

/-- The requested intervals of a marked mesh. -/
def slots (x : ℕ → ℝ) (label : ℕ → β) (n : ℕ) (f : β → Bool) (l r : ℝ) : Prop :=
  ∃ i < n, f (label i) = true ∧ x i = l ∧ x (i+1) = r

theorem Layout.run {a b l r : ℝ} {w : ℕ → ℝ × ℝ} {c : ℝ}
    (h : Layout pat wt l r c n x label) (hs : Function.Surjective pat) (hw : ∀ i, 0 < wt i)
    (hc : 0 < c) (f : β → Bool) (hl : w 0 = (l,a)) (hr : w m = (r,b))
    (hbudget : c * (∑ j, if f (pat j) then wt j else 0) ≤
       ∑ i ∈ range m, if (w i).2 = (w (i+1)).2 then dist (w i) (w (i+1)) else 0)
    (hη : 0 < η) (hd : |l-r| ≤ δ) (hslope : |s| * δ ≤ η)
    (ha : |a-(A+s*l)| ≤ 6*η) (hb : |b-(A+s*r)| ≤ 6*η)
    (hY : a+30*η < Y) (hY' : b+30*η < Y) :
    ∃ g, Run (A+6*η) s Y (l,a+30*η) (r,b+30*η) (n+1) (time w m) (slots x label n f) g := by
  obtain ⟨g,h0,hN,hx,hg,hf,ht⟩ := h.flat_graph (δ := 30*η) hs hw hc f hl hr hbudget
  refine ⟨g,h0,hN,hx,?_,?_,ht,?_⟩
  · intro i hi
    rcases mem_uIcc.mp (hg i hi).2 with h|h <;> linarith
  · intro z hz
    have hu : z.1 ∈ uIcc l r := by
      have h1 := graph_strict hx (show 0 < n+1 by omega) le_rfl
      rw [h0,hN] at h1
      rw [uIcc_of_le h1.le,Set.mem_Icc]
      rcases graph_section (by omega) hx hz with rfl|rfl|h'
      · rw [h0];exact ⟨le_rfl,h1.le⟩
      · rw [hN];exact ⟨h1.le,le_rfl⟩
      rw [h0,hN] at h';exact ⟨h'.1.le,h'.2.le⟩
    have hv : z.2 ∈ uIcc (a+30*η) (b+30*η) := by
      obtain ⟨i,hi,hz⟩ := hz
      exact (convex_uIcc _ _).segment_subset (hg _ hi.le).2 (hg _ hi).2
        ((Prod.segment_subset _ _ hz).2)
    have he : |A+6*η+s*z.1-(A+s*z.1)| ≤ 6*η := by rw [abs_le];constructor <;> linarith
    exact (shifted_gap hu hd hslope hη he ha hb hv).1
  · rintro _ _ ⟨i,hi,e,rfl,rfl⟩
    exact ⟨i,by omega,(hg i (by omega)).1,(hg _ (by omega)).1,hf i hi e⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
