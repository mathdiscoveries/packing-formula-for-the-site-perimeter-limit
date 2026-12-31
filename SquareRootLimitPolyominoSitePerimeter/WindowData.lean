/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.ScaleData

/-!
# Regular windows and the line through two contacts

On a nonexceptional window every point between the selected
times is close to the secant in both coordinates. The minimum
transverse span converts this to vertical error.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Regular
open Set
variable {a k n p : ℕ} {Q : Packing a k} {γ : ℝ → ℝ × ℝ}

noncomputable section
/-- Time of the start of a window. -/
def start (j : Fin p) : ℝ := (j.val:ℝ)/p

/-- Times strictly within the window. -/
def window (j : Fin p) := Ioo (start j) (start j + duration p)

/-- Choice of scale and of controlling cuts. -/
structure WindowData (Q : Packing a k) (γ : ℝ → ℝ × ℝ) (n p : ℕ) where
  sc : ScaleData n p
  timed : Timed Q.polygon γ
  cost : Q.cost ≤ 1
  long : ∀ i, 10/(n:ℝ) ≤ (Q.rect i).long
  cuts : Finset ℝ
  count : cuts.card ≤ 2*n
  controls : Controls Q.polygon cuts (1/n)
  bad : Finset ℕ
  few : bad.card * n ≤ p
  approx : ∀ j : Fin p, j.val ∉ bad → ∀ t ∈ Icc (0:ℝ) 1,
    |deviation (fun s => (γ s).1) p j t| ≤ 1/(n:ℝ)^4 ∧
    |deviation (fun s => (γ s).2) p j t| ≤ 1/(n:ℝ)^4

theorem window_data (hn : 1000 ≤ n) (hQ : Q.cost ≤ 1)
    (hl : ∀ i, 10/(n:ℝ) ≤ (Q.rect i).long) :
    ∃ p γ, Nonempty (WindowData Q γ n p) := by
  obtain ⟨γ,hγ⟩ := timed Q.simple
  have h := hγ.lip
  simp only [Prod.dist_eq,Real.dist_eq,max_le_iff] at h
  obtain ⟨b,hb,hp,B,_,hf,he⟩ := scale (fun u v => (h u v).1) (fun u v => (h u v).2) hn
  obtain ⟨D,hD,hc⟩ := packing_cuts Q hQ (show 0 < n by omega)
  exact ⟨2^b,γ,⟨⟨hn,hp,Nat.pow_le_pow_right (by decide) hb⟩,hγ,hQ,hl,D,hD,hc,B,hf,
    fun j => he _ (Finset.mem_range.mpr j.isLt)⟩⟩

theorem window_part {j : Fin p} {u v t : ℝ} (hu : u ∈ window j) (hv : v ∈ window j)
    (ht : t ∈ uIcc u v) : t ∈ window j := by
  simp only [mem_uIcc,window,mem_Ioo] at *;grind

theorem window_sep {j i : Fin p} {t : ℝ} (hj : t ∈ window j) (hi : t ∈ window i) : j = i := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Nat.zero_le j.val).trans_lt j.isLt
  have aux (i j : Fin p) (hi : t ∈ window i) (hj : t ∈ window j) : j ≤ i := by
    by_contra! he
    have h : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from he)
    apply (hj.1.trans hi.2).not_ge
    unfold start duration
    rw [← add_div];exact div_le_div_of_nonneg_right h hp.le
  exact le_antisymm (aux i j hi hj) (aux j i hj hi)

namespace WindowData
variable (W : WindowData Q γ n p) {j : Fin p} {s t u : ℝ}
include W

theorem near (hs : s ∈ window j) (ht : t ∈ window j) :
    |(γ s).1-(γ t).1| ≤ duration p ∧ |(γ s).2-(γ t).2| ≤ duration p := by
  have he := (W.timed.lip s t).trans (show |s-t| ≤ duration p by
    rw [abs_le];constructor <;> linarith [hs.1,hs.2,ht.1,ht.2])
  rwa [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at he

theorem from_start (hs : s ∈ window j) :
    |(γ s).1-(γ (start j)).1| ≤ duration p ∧ |(γ s).2-(γ (start j)).2| ≤ duration p := by
  have he := (W.timed.lip s (start j)).trans (show |s-start j| ≤ duration p by
    rw [abs_le];constructor <;> linarith [hs.1,hs.2])
  rwa [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at he

theorem chord (hj : j.val ∉ W.bad) (hs : s ∈ window j) (ht : t ∈ window j)
    (hm : margin n p ≤ (γ t).1-(γ s).1) (o : Bool) :
    ∃ A f : ℝ, |f| * pitch p ≤ allowance n p ∧
      ∀ u ∈ uIcc s t, |height o (γ u).2-(A+f*(γ u).1)| ≤ 3*allowance n p := by
  let f := ((γ t).2-(γ s).2)/((γ t).1-(γ s).1)
  let A := (γ s).2 - f*(γ s).1
  obtain ⟨hf,hp⟩ := W.sc.slope hm (W.near ht hs).2
  have he : f*((γ t).1-(γ s).1) = (γ t).2-(γ s).2 :=
    div_mul_cancel₀ _ (W.sc.mpos.trans_le hm).ne'
  have hn : (0:ℝ) < p := by have := W.sc.ppos;positivity
  have param (z) (hz : z ∈ window j) : ∃ r ∈ Icc (0:ℝ) 1, (j.val+r)/p = z := by
    simp only [window,start,duration,mem_Ioo] at hz
    rw [← add_div] at hz
    have h1 := (div_lt_iff₀ hn).mp hz.1
    have h2 := (lt_div_iff₀ hn).mp hz.2
    exact ⟨z*p-j.val,⟨by linarith,by linarith⟩,(div_eq_iff hn.ne').mpr (by ring)⟩
  obtain ⟨a,ha,ea⟩ := param s hs
  obtain ⟨b,hb,eb⟩ := param t ht
  have err (u) (hu : u ∈ uIcc s t) :
      |(γ u).2 - (A+f*(γ u).1)| ≤ 3*allowance n p := by
    rw [← segment_eq_uIcc,segment_eq_image'] at hu
    obtain ⟨z,hz,ez⟩ := hu
    simp only [smul_eq_mul] at ez
    have eq : (j.val+(a+z*(b-a)))/p = u := by
      rw [← ez,← ea,← eb];ring
    have ex := deviation_between _ (fun t ht => (W.approx j hj t ht).1) ha hb hz rfl
    have ey := deviation_between _ (fun t ht => (W.approx j hj t ht).2) ha hb hz rfl
    rw [eq,ea,eb] at ex ey
    have h := W.sc.error ex ey hf
    change |_ - f * _| ≤ _ at h
    convert h using 2
    unfold A
    linear_combination (-z) * he
  refine ⟨height o A,height o f,?_,?_⟩
  · cases o <;> simpa [height,f] using hp
  intro u hu
  cases o
  · exact err u hu
  simp only [height,ite_true]
  rw [show -(γ u).2 - (-A + -f*(γ u).1) = -((γ u).2-(A+f*(γ u).1)) by ring,abs_neg]
  exact err u hu

end WindowData
end
end SquareRootLimitPolyominoSitePerimeter.Regular
