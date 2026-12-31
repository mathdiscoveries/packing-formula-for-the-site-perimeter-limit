/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Computability.Primrec.List
public import Mathlib.Basic.Sign.Basic

/-!
# Primitive recursive functions

Closure rules for `Primrec` in which the arguments are functions of a common parameter.
-/

@[expose] public section

namespace SquareRootLimitPolyominoSitePerimeter.QE

instance : Primcodable SignType := Primcodable.ofEquiv (Fin 3) SignType.fin3Equiv.toEquiv

section
variable {α β γ σ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

theorem pr_id : Primrec fun a : α => a := Primrec.id
theorem pr_fst {f : α → β × γ} (hf : Primrec f) : Primrec fun a => (f a).1 := Primrec.fst.comp hf
theorem pr_snd {f : α → β × γ} (hf : Primrec f) : Primrec fun a => (f a).2 := Primrec.snd.comp hf
theorem pr_pair {f : α → β} {g : α → γ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a, g a) := hf.pair hg
theorem pr_some {f : α → β} (hf : Primrec f) : Primrec fun a => some (f a) :=
  Primrec.option_some.comp hf
theorem pr_isSome {f : α → Option β} (hf : Primrec f) : Primrec fun a => (f a).isSome :=
  Primrec.option_isSome.comp hf
theorem pr_getD {f : α → Option β} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).getD (g a) := Primrec.option_getD.comp hf hg
theorem pr_cons {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a :: g a := Primrec.list_cons.comp hf hg
theorem pr_append {f g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a ++ g a := Primrec.list_append.comp hf hg
theorem pr_length {f : α → List β} (hf : Primrec f) : Primrec fun a => (f a).length :=
  Primrec.list_length.comp hf
theorem pr_tail {f : α → List β} (hf : Primrec f) : Primrec fun a => (f a).tail :=
  Primrec.list_tail.comp hf
theorem pr_headI [Inhabited β] {f : α → List β} (hf : Primrec f) : Primrec fun a => (f a).headI :=
  Primrec.list_headI.comp hf
theorem pr_reverse {f : α → List β} (hf : Primrec f) : Primrec fun a => (f a).reverse :=
  Primrec.list_reverse.comp hf
theorem pr_range {f : α → ℕ} (hf : Primrec f) : Primrec fun a => List.range (f a) :=
  Primrec.list_range.comp hf
theorem pr_getI [Inhabited β] {f : α → List β} {g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).getI (g a) := Primrec.list_getI.comp hf hg
theorem pr_map {f : α → List β} {g : α → β → σ} (hf : Primrec f)
    (hg : Primrec fun x : α × β => g x.1 x.2) : Primrec fun a => (f a).map (g a) :=
  Primrec.list_map hf hg
theorem pr_flatMap {f : α → List β} {g : α → β → List σ} (hf : Primrec f)
    (hg : Primrec fun x : α × β => g x.1 x.2) : Primrec fun a => (f a).flatMap (g a) :=
  Primrec.list_flatMap hf hg
theorem pr_foldr {f : α → List β} {g : α → σ} {h : α → β → σ → σ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec fun x : α × β × σ => h x.1 x.2.1 x.2.2) :
    Primrec fun a => (f a).foldr (h a) (g a) :=
  Primrec.list_foldr (h := fun a x => h a x.1 x.2) hf hg hh
theorem pr_foldl {f : α → List β} {g : α → σ} {h : α → σ → β → σ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec fun x : α × σ × β => h x.1 x.2.1 x.2.2) :
    Primrec fun a => (f a).foldl (h a) (g a) :=
  Primrec.list_foldl (h := fun a x => h a x.1 x.2) hf hg hh
theorem pr_iterate {n : α → ℕ} {g : α → β} {h : α → β → β} (hn : Primrec n) (hg : Primrec g)
    (hh : Primrec fun x : α × β => h x.1 x.2) : Primrec fun a => (h a)^[n a] (g a) :=
  Primrec.nat_iterate hn hg hh
theorem pr_add {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg
theorem pr_sub {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a - g a :=
  Primrec.nat_sub.comp hf hg
theorem pr_mul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg
theorem pr_signMul {f g : α → SignType} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a * g a :=
  (Primrec.dom_finite fun x : SignType × SignType => x.1 * x.2).comp (hf.pair hg)
theorem pr_not {f : α → Bool} (hf : Primrec f) : Primrec fun a => !(f a) := Primrec.not.comp hf
theorem pr_xor {f g : α → Bool} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => (f a ^^ g a) :=
  (Primrec.dom_bool₂ fun x y => (x ^^ y)).comp hf hg
theorem pr_ite {c : α → Prop} [∀ a, Decidable (c a)] {f g : α → σ}
    (hc : Primrec fun a => decide (c a)) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => if c a then f a else g a :=
  Primrec.ite (Primrec.primrecPred hc) hf hg
theorem pr_decide_eq {f g : α → β} [∀ a, Decidable (f a = g a)] (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a = g a) := (Primrec.eq.comp hf hg).decide
theorem pr_decide_lt {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a < g a) := (Primrec.nat_lt.comp hf hg).decide
theorem pr_decide_le {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => decide (f a ≤ g a) := (Primrec.nat_le.comp hf hg).decide
theorem pr_decide_not {p : α → Prop} [∀ a, Decidable (p a)] [∀ a, Decidable (¬ p a)]
    (hp : Primrec fun a => decide (p a)) : Primrec fun a => decide (¬ p a) :=
  (PrimrecPred.not (Primrec.primrecPred hp)).decide
theorem pr_decide_and {p q : α → Prop} [∀ a, Decidable (p a)] [∀ a, Decidable (q a)]
    [∀ a, Decidable (p a ∧ q a)] (hp : Primrec fun a => decide (p a))
    (hq : Primrec fun a => decide (q a)) : Primrec fun a => decide (p a ∧ q a) :=
  (PrimrecPred.and (Primrec.primrecPred hp) (Primrec.primrecPred hq)).decide
theorem pr_decide_or {p q : α → Prop} [∀ a, Decidable (p a)] [∀ a, Decidable (q a)]
    [∀ a, Decidable (p a ∨ q a)] (hp : Primrec fun a => decide (p a))
    (hq : Primrec fun a => decide (q a)) : Primrec fun a => decide (p a ∨ q a) :=
  (PrimrecPred.or (Primrec.primrecPred hp) (Primrec.primrecPred hq)).decide
theorem pr_decide_all {f : α → List β} {p : α → β → Prop} [∀ a b, Decidable (p a b)]
    [∀ a, Decidable (∀ b ∈ f a, p a b)] (hf : Primrec f)
    (hp : Primrec fun x : α × β => decide (p x.1 x.2)) :
    Primrec fun a => decide (∀ b ∈ f a, p a b) := by
  have h : PrimrecRel fun (b : β) (a : α) => p a b :=
    Primrec.primrecPred (hp.comp (Primrec.snd.pair Primrec.fst))
  have h' : PrimrecPred fun a => ∀ b ∈ f a, p a b := h.forall_mem_list.comp hf Primrec.id
  exact h'.decide
theorem pr_decide_exists {f : α → List β} {p : α → β → Prop} [∀ a b, Decidable (p a b)]
    [∀ a, Decidable (∃ b ∈ f a, p a b)] (hf : Primrec f)
    (hp : Primrec fun x : α × β => decide (p x.1 x.2)) :
    Primrec fun a => decide (∃ b ∈ f a, p a b) := by
  have h : PrimrecRel fun (b : β) (a : α) => p a b :=
    Primrec.primrecPred (hp.comp (Primrec.snd.pair Primrec.fst))
  have h' : PrimrecPred fun a => ∃ b ∈ f a, p a b := h.exists_mem_list.comp hf Primrec.id
  exact h'.decide
end

end SquareRootLimitPolyominoSitePerimeter.QE
