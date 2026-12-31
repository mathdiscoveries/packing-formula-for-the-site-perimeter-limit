/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.PortGroup

/-!
# Serving all the sampled ends in one group

One graph, reflected back if necessary, supplies terminal portions
at all the slots assigned to this group. Its time overhead is
independent of the number of requested slots.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular.PortGroup
open Set Num
variable {a k n m g : ℕ} {Q : Packing a k} {γ : ℝ → ℝ × ℝ}
  {d η δ l r : ℝ} {D : Finset ℝ} {x : ℕ → ℝ}
  (G : PortGroup Q γ d η δ) (T : Survey Q n g m x) (j : Fin g)

/-- The sampling layout marks exactly the uses in non-discarded strips. -/
def records : Prop :=
  ∀ i : Fin m, ∀ z ∈ Ioo (x i) (x (i.val+1)), T.mark i j z ↔ T.good i ∧ ∃ u, G.uses u z

/-- Contact requirement for all slots served by this group. -/
def serves {b : ℕ} (P : Polygon (ℝ × ℝ) b) : Prop :=
  ∀ i : Fin m, T.good i → ∀ z < (T.data i).m, ∀ u, G.uses u ((T.data i).z z) →
    Dock Q P d ((T.data i).x z) ((T.data i).x (z+1)) u

theorem service (hm : Mesh D l r m x) (hw : ∀ i < m, x (i+1)-x i ≤ δ)
    (hl : (γ G.s).1 ∈ coordinates x m) (hr : (γ G.t).1 ∈ coordinates x m)
    (hd : G.records T j) (hs : (γ G.s).1 ∈ D) (ht : (γ G.t).1 ∈ D) :
    ∃ M w, Change Q γ G.s G.t d (60*η) w M ∧
      ∀ (b : ℕ) (P : Polygon (ℝ × ℝ) b),
        Installed Q.polygon P d (γ '' uIcc G.s G.t) w M → G.serves T P := by
  classical
  let φ := mirror G.o ∘ γ
  let I := Finset.univ.filter G.member
  have hI (u) : u ∈ I ↔ G.member u := by simp [I]
  have ha (u) (hu : u ∈ uIcc G.s G.t) :
      |(φ u).2-(G.A+3*η+G.f*(φ u).1)| ≤ 6*η := by
    have e : |(φ u).2-(G.A+G.f*(φ u).1)| ≤ 3*η := G.line u hu
    rw [abs_le] at e ⊢;constructor <;> linarith [G.pos]
  have hb (u) (hu : u ∈ uIcc G.s G.t) : (φ u).2+30*η < G.B+d/12 :=
    add_lt_add_of_lt_of_le (G.fence.below u hu) G.small
  have hreq (i : Fin m) (z) (hz : z ∈ Ioo (x i) (x (i.val+1))) (he : T.mark i j z) :
      ∃ u ∈ I, u ∈ active Q z := by
    obtain ⟨_,u,hu,_,hz⟩ := (hd i z hz).mp he
    exact ⟨u,(hI u).mpr hu,hz⟩
  obtain ⟨N,f,hf⟩ := G.fence.toRail.draw T hm hw hl hr G.pos G.slope ha hb G.o j I
    (fun u => endOf G.o (Q.rect u)) (fun u hu => ((hI u).mp hu).1.2)
    (fun u hu => ((hI u).mp hu).1.1) (fun u hu _ => G.rises u ((hI u).mp hu)) hreq
  obtain ⟨M,v,hv⟩ := G.fence.toRail.part
  let F := withinSpan (T.wants j) (γ G.s).1 (γ G.t).1
  have h : Raised (face G.o Q) φ G.s G.t d G.X G.B η G.A G.f v M F f N := by
    refine ⟨G.fence,hv,G.pos,?_,?_⟩
    · intro p hp
      obtain ⟨u,hu,rfl⟩ := (hv.image _).mp hp
      exact G.line u hu
    rw [hv.left,hv.right];exact hf
  refine ⟨_,_,facing_change h.change,?_⟩
  intro b P hp i hi z hz u hu
  have h0 := (T.data i).source z hz
  have h1 := (hd _ _ h0).mpr ⟨hi,u,hu⟩
  have hslot : slots (T.data i).x (T.data i).z (T.data i).m (T.mark i j)
      ((T.data i).x z) ((T.data i).x (z+1)) := ⟨z,hz,h1,rfl,rfl⟩
  obtain ⟨e1,e2,e3⟩ := T.slot_range hslot
  obtain ⟨hu',⟨h2,h3⟩,h4⟩ := hu
  have h5 := hm.clear _ i.isLt _ hs
  have h6 := hm.clear _ i.isLt _ ht
  rw [mem_Ioo] at h5 h6 h0
  have hF : F ((T.data i).x z) ((T.data i).x (z+1)) :=
    ⟨by linarith [show (γ G.s).1 ≤ x i by grind],
      by linarith [show x (i.val+1) ≤ (γ G.t).1 by grind],i,hslot⟩
  have he := G.rises u hu' (Finset.mem_filter.mp h4).2.2
  apply facing_dock (o := G.o)
  apply h.dock hp.facing hF (z := (T.data i).z z) _ _ G.slope
  · apply (hv.image _).mpr
    rw [show (face G.o Q).rect u = faceRect G.o (Q.rect u) from rfl,face_base]
    exact G.fence.toRail.trapped he h2 h3
  rw [abs_le];constructor <;> linarith [hw _ i.isLt]

end SquareRootLimitPolyominoSitePerimeter.Regular.PortGroup
