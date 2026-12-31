/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.RealOps

/-!
# Symmetries of the grid

A frame is an origin with two orthogonal unit vectors along the axes. Reading a set in a frame changes
neither admissibility nor either perimeter, so every local construction is written once, in the standard
frame, and used in all eight positions.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter

open Finset

namespace Real

/-- `d` and `e` are orthogonal unit vectors along the axes. -/
def Orth (d e : ℤ × ℤ) : Prop :=
  ((d = (1, 0) ∨ d = (-1, 0)) ∧ (e = (0, 1) ∨ e = (0, -1))) ∨
    ((d = (0, 1) ∨ d = (0, -1)) ∧ (e = (1, 0) ∨ e = (-1, 0)))

/-- The point with coordinates `a, b` in the frame with origin `o` and axes `d, e`. -/
def fr (o d e : ℤ × ℤ) (c : ℤ × ℤ) : ℤ × ℤ :=
  (o.1 + c.1 * d.1 + c.2 * e.1, o.2 + c.1 * d.2 + c.2 * e.2)

/-- The coordinates of a point in that frame. -/
def frInv (o d e : ℤ × ℤ) (c : ℤ × ℤ) : ℤ × ℤ :=
  ((c.1 - o.1) * d.1 + (c.2 - o.2) * d.2, (c.1 - o.1) * e.1 + (c.2 - o.2) * e.2)

theorem frInv_fr {d e : ℤ × ℤ} (h : Orth d e) (o c : ℤ × ℤ) : frInv o d e (fr o d e c) = c := by
  obtain ⟨c1, c2⟩ := c
  rcases h with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    simp only [fr, frInv, Prod.mk.injEq] <;> constructor <;> ring

theorem fr_frInv {d e : ℤ × ℤ} (h : Orth d e) (o c : ℤ × ℤ) : fr o d e (frInv o d e c) = c := by
  obtain ⟨c1, c2⟩ := c
  rcases h with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    simp only [fr, frInv, Prod.mk.injEq] <;> constructor <;> ring

/-- A frame as a bijection of the grid. -/
def frame (o d e : ℤ × ℤ) (h : Orth d e) : ℤ × ℤ ≃ ℤ × ℤ :=
  ⟨fr o d e, frInv o d e, frInv_fr h o, fr_frInv h o⟩

theorem fr_mem_nbrs {d e : ℤ × ℤ} (h : Orth d e) (o : ℤ × ℤ) {b c : ℤ × ℤ} (hc : c ∈ nbrs b) :
    fr o d e c ∈ nbrs (fr o d e b) := by
  obtain ⟨b1, b2⟩ := b
  simp only [nbrs, mem_insert, mem_singleton] at hc
  rcases h with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [fr, nbrs, mem_insert, mem_singleton, Prod.mk.injEq] <;> omega

theorem frInv_mem_nbrs {d e : ℤ × ℤ} (h : Orth d e) (o : ℤ × ℤ) {b c : ℤ × ℤ} (hc : c ∈ nbrs b) :
    frInv o d e c ∈ nbrs (frInv o d e b) := by
  obtain ⟨b1, b2⟩ := b
  simp only [nbrs, mem_insert, mem_singleton] at hc
  rcases h with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;>
    rcases hc with rfl | rfl | rfl | rfl <;>
    simp only [frInv, nbrs, mem_insert, mem_singleton, Prod.mk.injEq] <;> omega

/-- A bijection of the grid that keeps adjacency. -/
def IsSym (f : ℤ × ℤ ≃ ℤ × ℤ) : Prop := ∀ b c, f c ∈ nbrs (f b) ↔ c ∈ nbrs b

theorem isSym_frame {d e : ℤ × ℤ} (h : Orth d e) (o : ℤ × ℤ) : IsSym (frame o d e h) := by
  intro b c
  refine ⟨fun hc => ?_, fr_mem_nbrs h o⟩
  have := frInv_mem_nbrs h o hc
  rwa [show frInv o d e (frame o d e h c) = c from frInv_fr h o c,
    show frInv o d e (frame o d e h b) = b from frInv_fr h o b] at this

theorem IsSym.symm {f : ℤ × ℤ ≃ ℤ × ℤ} (h : IsSym f) : IsSym f.symm := fun b c => by
  have := h (f.symm b) (f.symm c)
  rw [f.apply_symm_apply, f.apply_symm_apply] at this
  exact this.symm

theorem IsSym.nbrs {f : ℤ × ℤ ≃ ℤ × ℤ} (h : IsSym f) (b : ℤ × ℤ) :
    nbrs (f b) = (nbrs b).map f.toEmbedding := by
  ext c
  rw [mem_map_equiv, ← h b (f.symm c), f.apply_symm_apply]

/-- The set read through a bijection. -/
def pull (f : ℤ × ℤ ≃ ℤ × ℤ) (P : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := P.map f.symm.toEmbedding

theorem mem_pull {f : ℤ × ℤ ≃ ℤ × ℤ} {P : Finset (ℤ × ℤ)} {c : ℤ × ℤ} : c ∈ pull f P ↔ f c ∈ P := by
  rw [pull, mem_map_equiv, Equiv.symm_symm]

theorem pull_symm_pull (f : ℤ × ℤ ≃ ℤ × ℤ) (P : Finset (ℤ × ℤ)) : pull f.symm (pull f P) = P := by
  ext c; rw [mem_pull, mem_pull, f.apply_symm_apply]

theorem edgePerim_pull {f : ℤ × ℤ ≃ ℤ × ℤ} (h : IsSym f) (P : Finset (ℤ × ℤ)) :
    edgePerim (pull f P) = edgePerim P := by
  unfold edgePerim pull
  rw [sum_map]
  refine sum_congr rfl fun c _ => ?_
  rw [Equiv.coe_toEmbedding, h.symm.nbrs, filter_map, card_map]
  congr 1
  refine filter_congr fun d _ => ?_
  rw [Function.comp_apply, Equiv.coe_toEmbedding, mem_map_equiv, Equiv.symm_symm,
    f.apply_symm_apply]

theorem sitePerim_pull {f : ℤ × ℤ ≃ ℤ × ℤ} (h : IsSym f) (P : Finset (ℤ × ℤ)) :
    sitePerim (pull f P) = sitePerim P := by
  unfold sitePerim
  refine Eq.trans ?_ (card_map f.symm.toEmbedding)
  congr 1
  ext d
  simp only [mem_sdiff, mem_biUnion, mem_map_equiv, Equiv.symm_symm, mem_pull]
  refine and_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨c, hc, hd⟩
    exact ⟨f c, hc, (h c d).2 hd⟩
  · rintro ⟨c, hc, hd⟩
    refine ⟨f.symm c, by rwa [f.apply_symm_apply], ?_⟩
    rw [← h, f.apply_symm_apply]
    exact hd

theorem connected_pull {f : ℤ × ℤ ≃ ℤ × ℤ} (h : IsSym f) {s t : Set (ℤ × ℤ)}
    (hst : ∀ c, c ∈ t ↔ f c ∈ s) (hs : (cellGraph.induce s).Connected) :
    (cellGraph.induce t).Connected := by
  let g : cellGraph.induce s →g cellGraph.induce t :=
    ⟨fun c => ⟨f.symm c, (hst _).2 (by rw [f.apply_symm_apply]; exact c.2)⟩, by
      rintro ⟨c, hc⟩ ⟨d, hd⟩ hcd
      have : d ∈ nbrs c := (cellGraph_adj _ _).1 hcd
      exact (cellGraph_adj _ _).2 ((h.symm c d).2 this)⟩
  refine hs.map g ?_
  rintro ⟨c, hc⟩
  exact ⟨⟨f c, (hst c).1 hc⟩, Subtype.ext (f.symm_apply_apply c)⟩

theorem admissible_pull {f : ℤ × ℤ ≃ ℤ × ℤ} (h : IsSym f) {P : Finset (ℤ × ℤ)}
    (hP : AdmissibleHoleFree P) : AdmissibleHoleFree (pull f P) :=
  ⟨connected_pull h (fun _ => mem_pull) hP.1,
    connected_pull h (s := (P : Set (ℤ × ℤ))ᶜ) (fun _ => not_congr mem_pull) hP.2⟩

theorem Cov.pull {lo : ℕ} {B : ℤ} {P : Finset (ℤ × ℤ)} (h : Cov lo B P) {f : ℤ × ℤ ≃ ℤ × ℤ}
    (hf : IsSym f) : Cov lo B (pull f P) := by
  refine ⟨admissible_pull hf h.adm, ?_, fun p h1 h2 h3 => ?_⟩
  · have := h.exc_le
    unfold exc at this ⊢
    rwa [edgePerim_pull hf, sitePerim_pull hf]
  · rw [edgePerim_pull hf] at h3
    exact h.cover p h1 h2 h3

theorem Cov.of_pull {lo : ℕ} {B : ℤ} {P : Finset (ℤ × ℤ)} {f : ℤ × ℤ ≃ ℤ × ℤ}
    (hf : IsSym f) (h : Cov lo B (Real.pull f P)) : Cov lo B P := by
  have := h.pull hf.symm
  rwa [pull_symm_pull] at this

/-- A cut made in one step or many: `P'` arises from `P` by removing cells of `Z`, the bound on the excess
grows by `j` and the perimeter by at least `g`. -/
structure Cut (lo : ℕ) (P P' : Finset (ℤ × ℤ)) (Z : Set (ℤ × ℤ)) (j : ℤ) (g : ℕ) : Prop where
  sub : P' ⊆ P
  zone : ∀ c ∈ P, c ∉ P' → c ∈ Z
  cov : ∀ B, Cov lo B P → Cov lo (B + j) P'
  gain : edgePerim P + g ≤ edgePerim P'

theorem Cut.refl (lo : ℕ) (P : Finset (ℤ × ℤ)) (Z : Set (ℤ × ℤ)) : Cut lo P P Z 0 0 :=
  ⟨subset_rfl, fun _ h h' => absurd h h', fun B h => by rwa [add_zero], le_rfl⟩

theorem Cut.trans {lo : ℕ} {P P' P'' : Finset (ℤ × ℤ)} {Z Z' W : Set (ℤ × ℤ)} {j j' : ℤ} {g g' : ℕ}
    (h : Cut lo P P' Z j g) (h' : Cut lo P' P'' Z' j' g') (hZ : Z ⊆ W) (hZ' : Z' ⊆ W) :
    Cut lo P P'' W (j + j') (g + g') := by
  refine ⟨h'.sub.trans h.sub, fun c hc hc' => ?_, fun B hB => ?_, ?_⟩
  · by_cases h1 : c ∈ P'
    · exact hZ' (h'.zone c h1 hc')
    · exact hZ (h.zone c hc h1)
  · have := h'.cov _ (h.cov B hB)
    rwa [add_assoc] at this
  · have := h.gain
    have := h'.gain
    omega

theorem Cut.mono {lo : ℕ} {P P' : Finset (ℤ × ℤ)} {Z W : Set (ℤ × ℤ)} {j j' : ℤ} {g g' : ℕ}
    (h : Cut lo P P' Z j g) (hZ : Z ⊆ W) (hj : j ≤ j') (hg : g' ≤ g) : Cut lo P P' W j' g' := by
  refine ⟨h.sub, fun c hc hc' => hZ (h.zone c hc hc'), fun B hB => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.cov B hB
    refine ⟨h1, by omega, fun p a b c => ?_⟩
    obtain ⟨P1, q1, q2, q3⟩ := h3 p a b c
    exact ⟨P1, q1, q2, by omega⟩
  · have := h.gain
    omega

/-- A cell of `P` outside the zone survives. -/
theorem Cut.mem {lo : ℕ} {P P' : Finset (ℤ × ℤ)} {Z : Set (ℤ × ℤ)} {j : ℤ} {g : ℕ}
    (h : Cut lo P P' Z j g) {c : ℤ × ℤ} (hc : c ∈ P) (hZ : c ∉ Z) : c ∈ P' := by
  by_contra h'
  exact hZ (h.zone c hc h')

theorem Cut.notMem {lo : ℕ} {P P' : Finset (ℤ × ℤ)} {Z : Set (ℤ × ℤ)} {j : ℤ} {g : ℕ}
    (h : Cut lo P P' Z j g) {c : ℤ × ℤ} (hc : c ∉ P) : c ∉ P' := fun h' => hc (h.sub h')

/-- A cut made in a frame is a cut. -/
theorem Cut.push {lo : ℕ} {P P' : Finset (ℤ × ℤ)} {Z : Set (ℤ × ℤ)} {j : ℤ} {g : ℕ}
    {f : ℤ × ℤ ≃ ℤ × ℤ} (hf : IsSym f) (h : Cut lo (pull f P) P' Z j g) :
    Cut lo P (pull f.symm P') (f.symm ⁻¹' Z) j g := by
  have e : pull f (pull f.symm P') = P' := by
    ext c; rw [mem_pull, mem_pull, f.symm_apply_apply]
  refine ⟨fun c hc => ?_, fun c hc hc' => ?_, fun B hB => ?_, ?_⟩
  · have := h.sub (mem_pull.1 hc)
    rwa [mem_pull, f.apply_symm_apply] at this
  · refine h.zone _ (by rwa [mem_pull, f.apply_symm_apply]) fun h' => hc' (mem_pull.2 h')
  · refine Cov.of_pull hf ?_
    rw [e]
    exact h.cov B (hB.pull hf)
  · have := h.gain
    rwa [edgePerim_pull hf, ← e, edgePerim_pull hf] at this

/-- The first move as a cut: a cross at `(x, y)` sharing its western cell with the outside. -/
theorem cut_cross4 (lo : ℕ) {P : Finset (ℤ × ℤ)} {x y : ℤ} (hv : (x - 1, y) ∉ P)
    (hP : ∀ a b, x - 1 ≤ a → a ≤ x + 2 → y - 2 ≤ b → b ≤ y + 2 → (a, b) ≠ (x - 1, y) → (a, b) ∈ P) :
    Cut lo P (P \ cross4 x y) (cross4 x y) 0 8 := by
  have hr : ∀ c ∈ ring x y, c ∈ P := by
    intro c hc
    simp only [ring, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hP _ _ (by omega) (by omega) (by omega) (by omega) (by rw [Ne, Prod.mk.injEq]; omega)
  have hc : cross4 x y ⊆ P := by
    intro c hc
    simp only [cross4, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      exact hP _ _ (by omega) (by omega) (by omega) (by omega) (by rw [Ne, Prod.mk.injEq]; omega)
  refine ⟨sdiff_subset, fun c h1 h2 => ?_, fun B hB => ?_, (edgePerim_cross4 hc hv hr).ge⟩
  · by_contra h
    exact h2 (mem_sdiff.2 ⟨h1, h⟩)
  · rw [add_zero]
    exact (hB.cross4 hc hv hr).1

/-- The second move as a cut: a whole cross at `(x, y)` facing a cell outside. -/
theorem cut_cross5 (lo : ℕ) {P : Finset (ℤ × ℤ)} {x y : ℤ} (hv : (x - 2, y) ∉ P)
    (hP : ∀ a b, x - 1 ≤ a → a ≤ x + 2 → y - 2 ≤ b → b ≤ y + 2 → (a, b) ∈ P) :
    Cut lo P (P \ cross5 x y) (cross5 x y) 2 10 := by
  have hr : ∀ c ∈ ring x y, c ∈ P := by
    intro c hc
    simp only [ring, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hP _ _ (by omega) (by omega) (by omega) (by omega)
  have hc : cross5 x y ⊆ P := by
    intro c hc
    simp only [cross5, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      exact hP _ _ (by omega) (by omega) (by omega) (by omega)
  refine ⟨sdiff_subset, fun c h1 h2 => ?_, fun B hB => (hB.cross5 hc hv hr).1,
    (edgePerim_cross5 hc hv hr).ge⟩
  by_contra h
  exact h2 (mem_sdiff.2 ⟨h1, h⟩)

end Real

end SquareRootLimitPolyominoSitePerimeter
