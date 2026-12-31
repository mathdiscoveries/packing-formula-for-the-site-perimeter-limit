/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.Mirror

/-!
# Constructing the replacement graph of a group

Every request comes from a rectangle with a rising end in the
selected orientation. Trapping assigns the entire clipped end
to the correct old subarc for the horizontal length estimate.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set Num
variable {a b k m n g : ℕ} {K : Polygon (ℝ × ℝ) b} {γ : ℝ → ℝ × ℝ}
    {s t Y B A f U η δ l r : ℝ} {x : ℕ → ℝ} {D : Finset ℝ} {Q : Packing a k}

theorem Rail.draw (h : Rail K γ s t B Y) (T : Survey Q n g m x)
    (hm : Mesh D l r m x) (hw : ∀ i < m, x (i+1)-x i ≤ δ)
    (hl : (γ s).1 ∈ coordinates x m) (hr : (γ t).1 ∈ coordinates x m)
    (he : 0 < η) (hs : |f| * δ ≤ η)
    (ha : ∀ u ∈ uIcc s t, |(γ u).2-(A+f*(γ u).1)| ≤ 6*η)
    (hb : ∀ u ∈ uIcc s t, (γ u).2+30*η < U)
    (o : Bool) (j : Fin g) (I : Finset (Fin k)) (y : Fin k → ℝ)
    (hp : ∀ i ∈ I, IsEnd (Q.rect i) (Q.polygon.boundary ℝ) (y i))
    (hv : ∀ i ∈ I, (Q.rect i).vertical = true)
    (hy : ∀ i ∈ I, ∀ z ∈ Ioo (Q.rect i).x₀ (Q.rect i).x₁, Rises K (z,height o (y i)) Y)
    (hd : ∀ i : Fin m, ∀ z ∈ Ioo (x i) (x (i.val+1)), T.mark i j z → ∃ u ∈ I, u ∈ active Q z) :
    Draw γ (A+6*η) f U η (T.wants j) s t := by
  apply h.weave _ (coordinates x m) _ (Subset.rfl) hl hr
    (fun _ _ => T.wants_clear)
  intro u hu w hw' h' _ _ hu' hw'' hc
  obtain ⟨i,h1,h2⟩ := hm.single hu' hw'' h'.order hc
  obtain ⟨M,v,hv'⟩ := h'.part
  have sub := uIcc_subset_uIcc hu hw'
  have mem (d) (hd : d ≤ M) : v d ∈ γ '' uIcc s t :=
    image_mono sub ((hv'.image _).mp (hv'.arc.vertex d hd))
  have low (d) (hd : d ≤ M) : |(v d).2-(A+f*(v d).1)| ≤ 6*η := by
    obtain ⟨z,hz,ez⟩ := mem d hd
    rw [← ez];exact ha z hz
  have high (d) (hd : d ≤ M) : (v d).2+30*η < U := by
    obtain ⟨z,hz,ez⟩ := mem d hd
    rw [← ez];exact hb z hz
  have cover (a) (hi : a ∈ I) (z) (hz : z ∈ Ioo (x i) (x (i.val+1)))
      (hz' : z ∈ Ioo (Q.rect a).x₀ (Q.rect a).x₁) :
      OnChain (mirror o ∘ v) M (z,y a) := by
    have e := (hv'.image _).mpr (h'.trapped (hy a hi z hz') (h1.symm.trans_lt hz.1)
      (hz.2.trans_eq h2))
    simpa [mirror] using (mirror_chain o).mpr e
  have l' : (v 0).1 = x i := (congrArg Prod.fst hv'.left).trans h1.symm
  have r' : (v M).1 = x (i.val+1) := (congrArg Prod.fst hv'.right).trans h2.symm
  obtain ⟨G,hG⟩ := (T.data i).graph j A f η δ U (mirror o ∘ v) v M
    ⟨I,y,hp,hv,cover,hd i⟩ l' r' he
    (by rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (T.inc _ i.isLt))];exact hw i i.isLt)
    hs low high (fun _ _ => mirror_dist ..)
    (fun d _ e => by simpa [mirror] using congrArg (height o) e)
  rw [hv'.left,hv'.right] at hG
  unfold Draw
  rw [← h1,← h2]
  exact ⟨_,_,hG.weaken hv'.length (fun _ _ => T.slot_at)⟩

end SquareRootLimitPolyominoSitePerimeter.Regular
