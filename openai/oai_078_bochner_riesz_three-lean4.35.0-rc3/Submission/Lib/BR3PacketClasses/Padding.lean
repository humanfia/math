/-
Adapted from: here:o016

Shared prepared class alphabets developed by session x0179.
Source: Submission/Obl/br3_measurable_oscillatory_of_ren_wang/ClassPartition/Padding.lean.
-/

import Submission.Lib.BR3PacketClasses.MenuPrecision

namespace Submission.Lib.BR3PacketClasses.Prepared

open Finset
open scoped BigOperators Classical

/-- A common numerical alphabet for all geometric localizers. -/
abbrev CommonIndex (N : ℕ) (Q Mark : Type*) :=
  Q × Mark × Fin (Nat.log 2 N+1) × Fin (Nat.log 2 N+1)

def padIndex {I Q Mark : Type*} {pop : Finset I} {N : ℕ} (hpop : pop.card ≤ N)
    (j : Index pop Q Mark) : CommonIndex N Q Mark :=
  (j.1,j.2.1,Fin.castLE (Nat.succ_le_succ (Nat.log_mono_right hpop)) j.2.2.1,
    Fin.castLE (Nat.succ_le_succ (Nat.log_mono_right hpop)) j.2.2.2)

theorem padIndex_injective {I Q Mark : Type*} {pop : Finset I} {N : ℕ} (hpop : pop.card ≤ N) :
    Function.Injective (padIndex (Q:=Q) (Mark:=Mark) hpop) := by
  intro j k h
  have hq : j.1=k.1 := congrArg (fun t : CommonIndex N Q Mark => t.1) h
  have hm : j.2.1=k.2.1 := congrArg (fun t : CommonIndex N Q Mark => t.2.1) h
  apply Prod.ext hq
  apply Prod.ext hm
  apply Prod.ext
  · apply Fin.ext
    exact congrArg (fun t : CommonIndex N Q Mark => t.2.2.1.val) h
  · apply Fin.ext
    exact congrArg (fun t : CommonIndex N Q Mark => t.2.2.2.val) h

variable {I Q Mark P W : Type*} [DecidableEq I] [DecidableEq Q]
  [DecidableEq Mark] [DecidableEq P] [DecidableEq W]

noncomputable def commonFamily {N : ℕ} (pop : Finset I) (hpop : pop.card ≤ N)
    (parent : I → Q) (mark : Q → I → Mark) (coarse : Q → Mark → I → P)
    (fine : Q → Mark → I → W) (j : CommonIndex N Q Mark) : Finset I :=
  pop.filter (fun i => padIndex hpop (tag pop parent mark coarse fine i)=j)

/-- Padding leaves every actual prepared source set unchanged. -/
theorem commonFamily_pad {N : ℕ} (pop : Finset I) (hpop : pop.card ≤ N)
    (parent : I → Q) (mark : Q → I → Mark) (coarse : Q → Mark → I → P)
    (fine : Q → Mark → I → W) (j : Index pop Q Mark) :
    commonFamily pop hpop parent mark coarse fine (padIndex hpop j)=
      family pop parent mark coarse fine j := by
  ext i
  rw [family_eq_filter]
  simp only [commonFamily,mem_filter,(padIndex_injective hpop).eq_iff]

/-- Every occupied padded label is still the LITERAL accepted subclass
with those same numerical values. No new atom subdivision is performed. -/
theorem commonFamily_is_subclass {N : ℕ} (pop : Finset I) (hpop : pop.card ≤ N)
    (parent : I → Q) (mark : Q → I → Mark) (coarse : Q → Mark → I → P)
    (fine : Q → Mark → I → W) (j : CommonIndex N Q Mark)
    (hne : (commonFamily pop hpop parent mark coarse fine j).Nonempty) :
    commonFamily pop hpop parent mark coarse fine j =
      Submission.Lib.BR3PacketPreparation.FiberSubdivision.subclass 2
        (marked pop parent mark j.1 j.2.1) (coarse j.1 j.2.1) (fine j.1 j.2.1)
        j.2.2.1.val j.2.2.2.val := by
  obtain ⟨i,hi⟩ := hne
  have hj := (mem_filter.mp hi).2
  rw [← hj,commonFamily_pad]
  rfl

theorem sum_commonFamily [Fintype Q] [Fintype Mark] {M : Type*} [AddCommMonoid M]
    {N : ℕ} (pop : Finset I) (hpop : pop.card ≤ N)
    (parent : I → Q) (mark : Q → I → Mark) (coarse : Q → Mark → I → P)
    (fine : Q → Mark → I → W) (f : I → M) :
    (∑ j, ∑ i ∈ commonFamily pop hpop parent mark coarse fine j, f i)=∑ i ∈ pop, f i :=
  Finset.sum_fiberwise pop (fun i => padIndex hpop (tag pop parent mark coarse fine i)) f

/-- The common population cap is chosen from the precision, before ANY
localizer's population is known. -/
noncomputable def commonPopulation (C B e : ℝ) : ℕ := ⌈C*e^(-B)⌉₊

theorem card_le_commonPopulation {I : Type*} (pop : Finset I) {C B e : ℝ}
    (hpop : (pop.card : ℝ) ≤ C*e^(-B)) : pop.card ≤ commonPopulation C B e := by
  exact_mod_cast hpop.trans (Nat.le_ceil (C*e^(-B)))

theorem commonPopulation_bound {C B e : ℝ} (he : 0 < e) (he1 : e < 1)
    (hC : 1 ≤ C) (hB : 0 ≤ B) :
    (commonPopulation C B e : ℝ) ≤ (C+1)*e^(-B) := by
  have hpow : 1 ≤ e^(-B) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos he he1.le (by linarith)
  have hceil := Nat.ceil_lt_add_one (mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg he.le (-B)))
  dsimp only [commonPopulation]
  nlinarith

/-- One shared tag alphabet works for EVERY localizer of polynomial
population size, with negligible full alphabet cost before all datasets. -/
theorem exists_common_menu_precision {Q Mark : Type*} [Fintype Q] [Fintype Mark]
    [Nonempty Q] [Nonempty Mark] {C B delta : ℝ}
    (hC : 1 ≤ C) (hB : 0 ≤ B) (hdelta : 0 < delta) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ e : ℝ, 0 < e → e < min e0 1 →
      Real.log (Fintype.card (CommonIndex (commonPopulation C B e) Q Mark) : ℝ) ≤
        delta*Real.log (1/e) := by
  obtain ⟨e0,he0,hbound⟩ := exists_menu_precision (Q:=Q) (Mark:=Mark)
    (C:=C+1) (by linarith) hB hdelta
  refine ⟨e0,he0,?_⟩
  intro e he hes
  have he1 : e < 1 := hes.trans_le (min_le_right _ _)
  have hc := commonPopulation_bound he he1 hC hB
  have hh := hbound e he hes (range (commonPopulation C B e)) (by simpa only [card_range] using hc)
  simpa only [Index,CommonIndex,card_range] using hh

end Submission.Lib.BR3PacketClasses.Prepared
