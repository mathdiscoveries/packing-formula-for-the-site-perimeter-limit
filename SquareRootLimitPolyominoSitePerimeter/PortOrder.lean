/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Pocket

/-!
# Order of long parallel fibers on a short boundary arc

The two outer fibers and the intervening arc cut out a pocket.
A third long fiber over a coordinate strictly between theirs has
its boundary end on that arc. Thus the order of the ends along
the arc cannot double back.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num Round
variable {a : ℕ} {K : Polygon (ℝ × ℝ) a}

/-- The open segment above p up to a common height Y is inside the disk. -/
def Rises (K : Polygon (ℝ × ℝ) a) (p : ℝ × ℝ) (Y : ℝ) : Prop :=
  p ∈ K.boundary ℝ ∧ p.2 < Y ∧ ∀ y : ℝ, p.2 < y → y ≤ Y →
    (p.1,y) ∈ polygonDisk K ∧ (p.1,y) ∉ K.boundary ℝ

theorem Rises.toSegment {p : ℝ × ℝ} {Y : ℝ} (h : Rises K p Y) :
    segment ℝ p (p.1,Y) ⊆ polygonDisk K := by
  rintro ⟨x,y⟩ hz
  have hx : x = p.1 := by have := segment_x hz;grind
  subst x
  have hy : p.2 ≤ y ∧ y ≤ Y := by have := segment_y hz; have := h.2.1;grind
  rcases hy.1.eq_or_lt with rfl|h1
  · exact Or.inl h.1
  exact (h.2.2 _ h1 hy.2).1

theorem Controls.seam {D : Finset ℝ} {d l r : ℝ} {p q : ℝ × ℝ} {Y : ℝ}
    (h : Controls K D d) (hs : IsSimplePolygon K) (hd : 0 ≤ d) (hc : Clear D l r)
    (hp : p.1 ∈ Ioo l r) (hq : q.1 ∈ Ioo l r)
    (hr : Rises K p (Y+d)) (hb : p.2+d < Y) :
    segment ℝ (q.1,Y) (p.1,Y) ⊆ polygonDisk K := by
  rintro ⟨x,y⟩ hz
  have hy : y = Y := by have := segment_y hz;grind
  subst y
  have hx : x ∈ Ioo l r := by
    have := segment_x hz
    rw [mem_Ioo] at hp hq ⊢
    grind
  exact (h.move hs hc hp (hr.2.2 Y (by linarith) (by linarith)).1
    (fun w h => (hr.2.2 w (by rw [abs_le] at h;linarith)
      (by rw [abs_le] at h;linarith)).2) hx).1

theorem Rises.trapped {v : ℕ → ℝ × ℝ} {n : ℕ} {Y B : ℝ} {p : ℝ × ℝ}
    (h : Rises K p Y) (hs : IsSimplePolygon K)
    (hv : ∀ i ≤ n, (v i).2 < B) (hy : B < Y)
    (hγ : ∀ z, OnChain v n z → z ∈ K.boundary ℝ)
    (hl : Rises K (v 0) Y) (hr : Rises K (v n) Y)
    (ht : segment ℝ ((v n).1,Y) ((v 0).1,Y) ⊆ polygonDisk K)
    (hx : (v 0).1 < p.1) (hx' : p.1 < (v n).1) :
    OnChain v n p := by
  by_contra hc
  refine (pocket hs hv hy (fun z hz => Or.inl (hγ z hz))
    (by rw [segment_symm]; exact hl.toSegment) hr.toSegment ht hx hx' h.2.1 ?_).2 h.1
  intro w hw
  rcases lt_trichotomy w p.2 with h1|h1|h1
  · exact h1
  · subst w;exact False.elim (hc hw)
  have hwY : w ≤ Y := by
    obtain ⟨i,hi,hp⟩ := hw
    have := hv i hi.le
    have := hv _ hi
    have := segment_y hp
    grind
  exact False.elim ((h.2.2 _ h1 hwY).2 (hγ _ hw))

/-- A finite simple arc with access to a seam above its vertices. -/
structure ShortArc (K : Polygon (ℝ × ℝ) a) (v : ℕ → ℝ × ℝ) (n : ℕ) (Y : ℝ) : Prop where
  simple : IsSimplePolygon K
  below : ∀ i ≤ n, (v i).2 < Y
  follows : ∀ z, OnChain v n z → z ∈ K.boundary ℝ
  unique : ∀ i ≤ n, ∀ j < n, v i ∈ segment ℝ (v j) (v (j+1)) → i = j ∨ i = j+1
  seam : ∀ i ≤ n, ∀ j ≤ n, segment ℝ ((v i).1,Y) ((v j).1,Y) ⊆ polygonDisk K

theorem ShortArc.between {v : ℕ → ℝ × ℝ} {n : ℕ} {Y : ℝ} (h : ShortArc K v n Y)
    {i j k : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hk : k ≤ n)
    (hr : Rises K (v i) Y) (hs : Rises K (v j) Y) (ht : Rises K (v k) Y)
    (hx : (v j).1 < (v i).1) (hx' : (v i).1 < (v k).1) : i ∈ uIcc j k := by
  obtain ⟨a,ha,hm⟩ := (Finset.range (n+1)).exists_max_image (fun i => (v i).2)
    ⟨0,by simp⟩
  obtain ⟨B,hB,hy⟩ := exists_between (h.below a (by simpa using ha))
  have hd (l) (hl : l ≤ n) : (v l).2 < B := (hm l (by simpa using hl)).trans_lt hB
  rcases le_total j k with he|he
  · let w := fun l => v (j+l)
    have hw : w 0 = v j := by simp [w]
    have hw' : w (k-j) = v k := by simp [w,Nat.add_sub_of_le he]
    have e := hr.trapped (v := w) (n := k-j) h.simple (fun l hl => hd _ (by omega)) hy
      (by rintro z ⟨l,hl,hz⟩; exact h.follows z ⟨j+l,by omega,by simpa [w,add_assoc] using hz⟩)
      (by rwa [hw]) (by rwa [hw']) (by rw [hw,hw'];exact h.seam k hk j hj)
      (by rwa [hw]) (by rwa [hw'])
    obtain ⟨l,hl,hz⟩ := e
    have := h.unique i hi (j+l) (by omega) (by simpa [w,add_assoc] using hz)
    rw [mem_uIcc];omega
  · let w := fun l => v (j-l)
    have hw : w 0 = v j := by simp [w]
    have hw' : w (j-k) = v k := by unfold w;congr 1;omega
    have seg (l) (hl : l < j-k) :
        segment ℝ (w l) (w (l+1)) = segment ℝ (v (j-(l+1))) (v (j-(l+1)+1)) := by
      unfold w
      rw [segment_symm,show j-(l+1)+1 = j-l by omega]
    have e := hr.trapped (v := w) (n := j-k) h.simple (fun l hl => hd _ (by omega)) hy
      (by rintro z ⟨l,hl,hz⟩;exact h.follows z ⟨j-(l+1),by omega,by rwa [seg l hl] at hz⟩)
      (by rwa [hw]) (by rwa [hw']) (by rw [hw,hw'];exact h.seam k hk j hj)
      (by rwa [hw]) (by rwa [hw'])
    obtain ⟨l,hl,hz⟩ := e
    have := h.unique i hi (j-(l+1)) (by omega) (by rwa [seg l hl] at hz)
    rw [mem_uIcc];omega

end SquareRootLimitPolyominoSitePerimeter.Regular
