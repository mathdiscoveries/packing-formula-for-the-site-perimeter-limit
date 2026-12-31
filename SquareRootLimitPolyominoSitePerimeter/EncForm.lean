/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SquareRootLimitPolyominoSitePerimeter.EncSyntax

/-!
# Computing the packing formulas

The construction of the formula for an upper bound is primitive recursive in the size limit.
-/

@[expose] public section
namespace SquareRootLimitPolyominoSitePerimeter.Enc
open QE

/-! ### The family is primitive recursive -/

section
variable {α : Type*} [Primcodable α]

theorem pr_mod {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a % g a :=
  Primrec.nat_mod.comp hf hg

theorem pr_nx {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => nx (f a) (g a) := by
  unfold nx
  exact pr_mod (pr_add hg (Primrec.const _)) hf

theorem pr_up {f : α → ℕ} (hf : Primrec f) : Primrec fun a => up (f a) := by
  unfold up
  exact pr_varM (pr_add hf (Primrec.const _))

theorem pr_allP {f : α → Fm} (hf : Primrec f) : Primrec fun a => allP (f a) := by
  unfold allP
  exact Fm.pr_all (Fm.pr_all hf)

theorem pr_zeroF {f : α → ℕ} (hf : Primrec f) : Primrec fun a => zeroF (f a) := by
  unfold zeroF
  exact Fm.pr_eq (pr_varM hf) (Primrec.const _)

theorem pr_btw {c : α → MP} {f g : α → ℕ} (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => btw (c a) (f a) (g a) := by
      unfold btw
      exact Fm.pr_and (Fm.pr_le (pr_up hf) hc) (Fm.pr_le hc (pr_up hg))

theorem pr_sbtw {c : α → MP} {f g : α → ℕ} (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => sbtw (c a) (f a) (g a) := by
      unfold sbtw
      exact Fm.pr_and (Fm.pr_lt (pr_up hf) hc) (Fm.pr_lt hc (pr_up hg))

theorem pr_onF {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => onF (f a) (g a) := by
  unfold onF crossT dotT vtx ptT
  exact Fm.pr_and
    (Fm.pr_eq
      (pr_subM
        (pr_mulM
          (pr_subM
            (pr_fst
              (pr_pair (pr_up (pr_mul (Primrec.const _) (pr_nx hf hg)))
                (pr_up (pr_add (pr_mul (Primrec.const _) (pr_nx hf hg)) (Primrec.const _)))))
            (pr_fst
              (pr_pair (pr_up (pr_mul (Primrec.const _) hg))
                (pr_up (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _))))))
          (pr_subM (Primrec.const _)
            (pr_snd
              (pr_pair (pr_up (pr_mul (Primrec.const _) hg))
                (pr_up (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _)))))))
        (pr_mulM
          (pr_subM
            (pr_snd
              (pr_pair (pr_up (pr_mul (Primrec.const _) (pr_nx hf hg)))
                (pr_up (pr_add (pr_mul (Primrec.const _) (pr_nx hf hg)) (Primrec.const _)))))
            (pr_snd
              (pr_pair (pr_up (pr_mul (Primrec.const _) hg))
                (pr_up (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _))))))
          (pr_subM (Primrec.const _)
            (pr_fst
              (pr_pair (pr_up (pr_mul (Primrec.const _) hg))
                (pr_up (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _))))))))
      (Primrec.const _))
    (Fm.pr_le
      (pr_append
        (pr_mulM
          (pr_subM (Primrec.const _)
            (pr_fst
              (pr_pair (pr_up (pr_mul (Primrec.const _) hg))
                (pr_up (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _))))))
          (pr_subM (Primrec.const _)
            (pr_fst
              (pr_pair (pr_up (pr_mul (Primrec.const _) (pr_nx hf hg)))
                (pr_up (pr_add (pr_mul (Primrec.const _) (pr_nx hf hg)) (Primrec.const _)))))))
        (pr_mulM
          (pr_subM (Primrec.const _)
            (pr_snd
              (pr_pair (pr_up (pr_mul (Primrec.const _) hg))
                (pr_up (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _))))))
          (pr_subM (Primrec.const _)
            (pr_snd
              (pr_pair (pr_up (pr_mul (Primrec.const _) (pr_nx hf hg)))
                (pr_up (pr_add (pr_mul (Primrec.const _) (pr_nx hf hg)) (Primrec.const _))))))))
      (Primrec.const _))

theorem pr_crF {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => crF (f a) (g a) := by
  unfold crF crossT vtx ptT
  exact Fm.pr_or
    (Fm.pr_and
      (Fm.pr_le
        (pr_snd
          (pr_pair (pr_up (pr_mul (Primrec.const _) hg))
            (pr_up (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _)))))
        (Primrec.const _))
      (Fm.pr_and
        (Fm.pr_lt (Primrec.const _)
          (pr_snd
            (pr_pair (pr_up (pr_mul (Primrec.const _) (pr_nx hf hg)))
              (pr_up (pr_add (pr_mul (Primrec.const _) (pr_nx hf hg)) (Primrec.const _))))))
        (Fm.pr_lt (Primrec.const _)
          (pr_subM
            (pr_mulM
              (pr_subM
                (pr_fst
                  (pr_pair (pr_up (pr_mul (Primrec.const _) (pr_nx hf hg)))
                    (pr_up (pr_add (pr_mul (Primrec.const _) (pr_nx hf hg)) (Primrec.const _)))))
                (pr_fst
                  (pr_pair (pr_up (pr_mul (Primrec.const _) hg))
                    (pr_up (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _))))))
              (pr_subM (Primrec.const _)
                (pr_snd
                  (pr_pair (pr_up (pr_mul (Primrec.const _) hg))
                    (pr_up (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _)))))))
            (pr_mulM
              (pr_subM
                (pr_snd
                  (pr_pair (pr_up (pr_mul (Primrec.const _) (pr_nx hf hg)))
                    (pr_up (pr_add (pr_mul (Primrec.const _) (pr_nx hf hg)) (Primrec.const _)))))
                (pr_snd
                  (pr_pair (pr_up (pr_mul (Primrec.const _) hg))
                    (pr_up (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _))))))
              (pr_subM (Primrec.const _)
                (pr_fst
                  (pr_pair (pr_up (pr_mul (Primrec.const _) hg))
                    (pr_up (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _)))))))))))
    (Fm.pr_and
      (Fm.pr_le
        (pr_snd
          (pr_pair (pr_up (pr_mul (Primrec.const _) (pr_nx hf hg)))
            (pr_up (pr_add (pr_mul (Primrec.const _) (pr_nx hf hg)) (Primrec.const _)))))
        (Primrec.const _))
      (Fm.pr_and
        (Fm.pr_lt (Primrec.const _)
          (pr_snd
            (pr_pair (pr_up (pr_mul (Primrec.const _) hg))
              (pr_up (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _))))))
        (Fm.pr_lt
          (pr_subM
            (pr_mulM
              (pr_subM
                (pr_fst
                  (pr_pair (pr_up (pr_mul (Primrec.const _) (pr_nx hf hg)))
                    (pr_up (pr_add (pr_mul (Primrec.const _) (pr_nx hf hg)) (Primrec.const _)))))
                (pr_fst
                  (pr_pair (pr_up (pr_mul (Primrec.const _) hg))
                    (pr_up (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _))))))
              (pr_subM (Primrec.const _)
                (pr_snd
                  (pr_pair (pr_up (pr_mul (Primrec.const _) hg))
                    (pr_up (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _)))))))
            (pr_mulM
              (pr_subM
                (pr_snd
                  (pr_pair (pr_up (pr_mul (Primrec.const _) (pr_nx hf hg)))
                    (pr_up (pr_add (pr_mul (Primrec.const _) (pr_nx hf hg)) (Primrec.const _)))))
                (pr_snd
                  (pr_pair (pr_up (pr_mul (Primrec.const _) hg))
                    (pr_up (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _))))))
              (pr_subM (Primrec.const _)
                (pr_fst
                  (pr_pair (pr_up (pr_mul (Primrec.const _) hg))
                    (pr_up (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _))))))))
          (Primrec.const _))))

theorem pr_bdF {f : α → ℕ} (hf : Primrec f) : Primrec fun a => bdF (f a) :=
  Primrec.comp (f := bdF) (by
      unfold bdF
      exact Fm.pr_disj (pr_map (pr_range pr_id) (pr_onF Primrec.fst Primrec.snd))) hf

theorem pr_diskF {f : α → ℕ} (hf : Primrec f) : Primrec fun a => diskF (f a) :=
  Primrec.comp (f := diskF) (by
      unfold diskF xorL xr
      exact Fm.pr_or (pr_bdF pr_id)
        (pr_foldr (pr_map (pr_range pr_id) (pr_crF Primrec.fst Primrec.snd)) (Primrec.const _)
          (Fm.pr_or (Fm.pr_and (pr_fst Primrec.snd) (Fm.pr_neg (pr_snd Primrec.snd)))
            (Fm.pr_and (Fm.pr_neg (pr_fst Primrec.snd)) (pr_snd Primrec.snd))))) hf

theorem pr_innF {f : α → ℕ} (hf : Primrec f) : Primrec fun a => innF (f a) := by
  unfold innF ptT
  exact Fm.pr_and
    (pr_sbtw (Primrec.const _) (pr_add (pr_mul (Primrec.const _) hf) (Primrec.const _))
      (pr_add (pr_mul (Primrec.const _) hf) (Primrec.const _)))
    (pr_sbtw (Primrec.const _) (pr_add (pr_mul (Primrec.const _) hf) (Primrec.const _))
      (pr_add (pr_mul (Primrec.const _) hf) (Primrec.const _)))

theorem pr_endV {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => endV (f a) (g a) (h a) := by
      unfold endV ptT
      exact pr_allP
        (Fm.pr_imp
          (Fm.pr_and
            (pr_btw (Primrec.const _) (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _))
              (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _)))
            (Fm.pr_eq (Primrec.const _) (pr_up hh)))
          (pr_bdF hf))

theorem pr_endH {f g h : α → ℕ} (hf : Primrec f) (hg : Primrec g) (hh : Primrec h) :
    Primrec fun a => endH (f a) (g a) (h a) := by
      unfold endH ptT
      exact pr_allP
        (Fm.pr_imp
          (Fm.pr_and (Fm.pr_eq (Primrec.const _) (pr_up hh))
            (pr_btw (Primrec.const _) (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _))
              (pr_add (pr_mul (Primrec.const _) hg) (Primrec.const _))))
          (pr_bdF hf))

theorem pr_ndF {f : α → ℕ} (hf : Primrec f) : Primrec fun a => ndF (f a) :=
  Primrec.comp (f := ndF) (by
      unfold ndF
      exact Fm.pr_conj
        (pr_map (pr_range pr_id)
          (Fm.pr_neg
            (Fm.pr_and
              (Fm.pr_eq (pr_varM (pr_mul (Primrec.const _) Primrec.snd))
                (pr_varM (pr_mul (Primrec.const _) (pr_nx Primrec.fst Primrec.snd))))
              (Fm.pr_eq (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))
                (pr_varM (pr_add (pr_mul (Primrec.const _) (pr_nx Primrec.fst Primrec.snd)) (Primrec.const _)))))))) hf
theorem pr_csF {f : α → ℕ} (hf : Primrec f) : Primrec fun a => csF (f a) :=
  Primrec.comp (f := csF) (by
      unfold csF vtx ptT
      exact Fm.pr_conj
        (pr_map (pr_range pr_id)
          (pr_allP
            (Fm.pr_imp
              (Fm.pr_and (pr_onF Primrec.fst Primrec.snd)
                (pr_onF Primrec.fst (pr_nx Primrec.fst Primrec.snd)))
              (Fm.pr_and
                (Fm.pr_eq (Primrec.const _)
                  (pr_fst
                    (pr_pair (pr_up (pr_mul (Primrec.const _) (pr_nx Primrec.fst Primrec.snd)))
                      (pr_up
                        (pr_add (pr_mul (Primrec.const _) (pr_nx Primrec.fst Primrec.snd)) (Primrec.const _))))))
                (Fm.pr_eq (Primrec.const _)
                  (pr_snd
                    (pr_pair (pr_up (pr_mul (Primrec.const _) (pr_nx Primrec.fst Primrec.snd)))
                      (pr_up
                        (pr_add (pr_mul (Primrec.const _) (pr_nx Primrec.fst Primrec.snd)) (Primrec.const _))))))))))) hf
theorem pr_dsF {f : α → ℕ} (hf : Primrec f) : Primrec fun a => dsF (f a) :=
  Primrec.comp (f := dsF) (by
      unfold dsF
      exact Fm.pr_conj
        (pr_map (pr_range pr_id)
          (Fm.pr_conj
            (pr_map (pr_range Primrec.fst)
              (pr_ite
                (pr_decide_and (pr_decide_not (pr_decide_eq Primrec.snd (pr_snd Primrec.fst)))
                  (pr_decide_and
                    (pr_decide_not (pr_decide_eq Primrec.snd (pr_nx (pr_fst Primrec.fst) (pr_snd Primrec.fst))))
                    (pr_decide_not (pr_decide_eq (pr_snd Primrec.fst) (pr_nx (pr_fst Primrec.fst) Primrec.snd)))))
                (pr_allP
                  (Fm.pr_neg
                    (Fm.pr_and (pr_onF (pr_fst Primrec.fst) (pr_snd Primrec.fst))
                      (pr_onF (pr_fst Primrec.fst) Primrec.snd))))
                (Primrec.const _)))))) hf
theorem pr_posF {f : α → ℕ} (hf : Primrec f) : Primrec fun a => posF (f a) :=
  Primrec.comp (f := posF) (by
      unfold posF
      exact Fm.pr_conj
        (pr_map (pr_range pr_id)
          (Fm.pr_and
            (Fm.pr_lt (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))
              (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))
            (Fm.pr_lt (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))
              (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))))) hf
theorem pr_djF {f : α → ℕ} (hf : Primrec f) : Primrec fun a => djF (f a) :=
  Primrec.comp (f := djF) (by
      unfold djF
      exact Fm.pr_conj
        (pr_map (pr_range pr_id)
          (Fm.pr_conj
            (pr_map (pr_range Primrec.fst)
              (pr_ite (pr_decide_eq (pr_snd Primrec.fst) Primrec.snd) (Primrec.const _)
                (pr_allP (Fm.pr_neg (Fm.pr_and (pr_innF (pr_snd Primrec.fst)) (pr_innF Primrec.snd))))))))) hf
theorem pr_lenF {f : α → ℕ} (hf : Primrec f) : Primrec fun a => lenF (f a) :=
  Primrec.comp (f := lenF) (by
      unfold lenF
      exact Fm.pr_conj
        (pr_map (pr_range pr_id)
          (Fm.pr_conj
            (pr_cons
              (Fm.pr_le
                (pr_subM (pr_varM (pr_mul (Primrec.const _) (pr_nx Primrec.fst Primrec.snd)))
                  (pr_varM (pr_mul (Primrec.const _) Primrec.snd)))
                (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))
              (pr_cons
                (Fm.pr_le
                  (pr_subM (pr_varM (pr_mul (Primrec.const _) Primrec.snd))
                    (pr_varM (pr_mul (Primrec.const _) (pr_nx Primrec.fst Primrec.snd))))
                  (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))
                (pr_cons
                  (Fm.pr_le
                    (pr_subM
                      (pr_varM (pr_add (pr_mul (Primrec.const _) (pr_nx Primrec.fst Primrec.snd)) (Primrec.const _)))
                      (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))
                    (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))
                  (pr_cons
                    (Fm.pr_le
                      (pr_subM (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))
                        (pr_varM
                          (pr_add (pr_mul (Primrec.const _) (pr_nx Primrec.fst Primrec.snd)) (Primrec.const _))))
                      (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))
                    (Primrec.const _)))))))) hf
theorem pr_widF {f : α → ℕ} (hf : Primrec f) : Primrec fun a => widF (f a) :=
  Primrec.comp (f := widF) (by
      unfold widF
      exact Fm.pr_conj
        (pr_map (pr_range pr_id)
          (Fm.pr_conj
            (pr_cons
              (Fm.pr_imp (Fm.pr_neg (pr_zeroF (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))
                (Fm.pr_le (Primrec.const _)
                  (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))))
              (pr_cons
                (Fm.pr_imp (pr_zeroF (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))
                  (Fm.pr_imp (Fm.pr_neg (pr_zeroF (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))
                    (Fm.pr_le
                      (pr_subM (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))
                        (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))
                      (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))))
                (pr_cons
                  (Fm.pr_imp (pr_zeroF (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))
                    (Fm.pr_imp (pr_zeroF (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))
                      (Fm.pr_le
                        (pr_subM (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))
                          (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))
                        (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))))
                  (Primrec.const _))))))) hf

theorem pr_binary (F : ℕ → ℕ → Fm) (h : Primrec (fun x : ℕ × ℕ => F x.1 x.2))
    {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => F (f a) (g a) := h.comp (hf.pair hg)

theorem pr_insF {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => insF (f a) (g a) :=
  by
    have h : Primrec (fun x : ℕ × ℕ => insF x.1 x.2) := by
      unfold insF ptT
      exact Fm.pr_conj
        (pr_map (pr_range Primrec.snd)
          (pr_allP
            (Fm.pr_imp
              (Fm.pr_and
                (pr_btw (Primrec.const _)
                  (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))
                  (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))
                (pr_btw (Primrec.const _)
                  (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))
                  (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))
              (pr_diskF (pr_fst Primrec.fst)))))
    exact pr_binary insF h hf hg
set_option maxHeartbeats 1000000 in
theorem pr_freeF {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => freeF (f a) (g a) :=
  by
    have h : Primrec (fun x : ℕ × ℕ => freeF x.1 x.2) := by
      unfold freeF
      exact Fm.pr_conj
        (pr_map (pr_range Primrec.snd)
          (Fm.pr_or (pr_zeroF (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))
            (Fm.pr_and
              (Fm.pr_or (pr_zeroF (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))
                (Fm.pr_or
                  (pr_endV (pr_fst Primrec.fst) Primrec.snd
                    (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))
                  (pr_endV (pr_fst Primrec.fst) Primrec.snd
                    (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))))
              (Fm.pr_or (Fm.pr_neg (pr_zeroF (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))
                (Fm.pr_or
                  (pr_endH (pr_fst Primrec.fst) Primrec.snd
                    (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))
                  (pr_endH (pr_fst Primrec.fst) Primrec.snd
                    (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))))))
    exact pr_binary freeF h hf hg
set_option maxHeartbeats 1000000 in
theorem pr_costF {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => costF (f a) (g a) :=
  by
    have h : Primrec (fun x : ℕ × ℕ => costF x.1 x.2) := by
      unfold costF
      exact Fm.pr_le
        (pr_append
          (pr_mulM (Primrec.const _)
            (pr_sumM
              (pr_map (pr_range Primrec.fst)
                (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))))
          (pr_sumM
            (pr_map (pr_range Primrec.snd)
              (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))))
        (Primrec.const _)
    exact pr_binary costF h hf hg
set_option maxHeartbeats 1000000 in
theorem pr_areaF {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => areaF (f a) (g a) :=
  by
    have h : Primrec (fun x : ℕ × ℕ => areaF x.1 x.2) := by
      unfold areaF
      exact Fm.pr_eq
        (pr_sumM
          (pr_map (pr_range Primrec.snd)
            (pr_mulM
              (pr_subM (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))
                (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _))))
              (pr_subM (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))
                (pr_varM (pr_add (pr_mul (Primrec.const _) Primrec.snd) (Primrec.const _)))))))
        (pr_varM (pr_mul (Primrec.const _) Primrec.fst))
    exact pr_binary areaF h hf hg

set_option maxHeartbeats 1000000 in
theorem pr_bodyF {e f g : α → ℕ} (he : Primrec e) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => bodyF (e a) (f a) (g a) := by
      unfold bodyF
      exact pr_ite (pr_decide_le (Primrec.const _) hf)
        (Fm.pr_conj
          (pr_cons (pr_ndF hf)
            (pr_cons (pr_csF hf)
              (pr_cons (pr_dsF hf)
                (pr_cons (pr_posF hg)
                  (pr_cons (pr_insF hf hg)
                    (pr_cons (pr_djF hg)
                      (pr_cons (pr_freeF hf hg)
                        (pr_cons (pr_lenF hf)
                          (pr_cons (pr_widF hg)
                            (pr_cons (pr_costF hf hg) (pr_cons (pr_areaF he hg) (Primrec.const _)))))))))))))
        (Primrec.const _)

theorem pr_feasF {f : α → ℕ} (hf : Primrec f) : Primrec fun a => feasF (f a) :=
  Primrec.comp (f := feasF) (by
      unfold feasF
      exact Fm.pr_exN (pr_mul (Primrec.const _) pr_id)
        (Fm.pr_disj
          (pr_flatMap (pr_range (pr_add pr_id (Primrec.const _)))
            (pr_map (pr_range (pr_add Primrec.fst (Primrec.const _)))
              (pr_bodyF (pr_fst Primrec.fst) (pr_snd Primrec.fst) Primrec.snd))))) hf

theorem pr_ubF {f : α → ℕ} (hf : Primrec f) : Primrec fun a => ubF (f a) := by
  unfold ubF
  exact Fm.pr_all (Fm.pr_imp (pr_feasF hf) (Primrec.const _))
end

end SquareRootLimitPolyominoSitePerimeter.Enc
