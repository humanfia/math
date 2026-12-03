/-
Adapted from: here:o016
Actual current winners, literal prepared source classes and the same earlier source law.
Written in this workspace using accepted winner and finite-entropy APIs.
-/

import Submission.Lib.BR3PacketClasses.AssignedAmbiguity
import Submission.Lib.BR3PacketClasses.CommonWinner
import Submission.Lib.BR3PacketClasses.PreparedCaps

namespace Submission.Lib.BR3PacketClasses.NumericalClasses

open Finset
open scoped BigOperators Classical
open Submission.Lib.BR3PacketFinite.Information

variable {I K Mark P Wf : Type*} [Fintype I] [DecidableEq I] [DecidableEq K]
  [DecidableEq Mark] [DecidableEq P] [DecidableEq Wf]
  {e E F B W xi : ℝ} {pop : Finset I} {a : I → ℝ}
  {menu : MassIndex F xi → Finset K} {cap : MassIndex F xi → K → Finset I}
  {wt : MassIndex F xi → K → ℝ}

omit [Fintype I] in
/-- The padded menu still consists of actual subsets of their whole
numerical greedy classes. This is derived from the literal source tag. -/
theorem commonFamily_subset {N : ℕ} (C : NumericalClasses e E F B W xi pop a menu cap wt)
    (hpop : pop.card ≤ N)
    (mark : ParentIndex F B W xi → I → Mark)
    (coarse : ParentIndex F B W xi → Mark → I → P)
    (fine : ParentIndex F B W xi → Mark → I → Wf)
    (j : Prepared.CommonIndex N (ParentIndex F B W xi) Mark) :
    Prepared.commonFamily pop hpop C.tag mark coarse fine j ⊆ C.wholeClass j.1 := by
  intro i hi
  obtain ⟨hip,hj⟩ := mem_filter.mp hi
  have hq := congrArg Prod.fst hj
  change C.tag i=j.1 at hq
  exact mem_filter.mpr ⟨hip,hq⟩

set_option maxHeartbeats 800000 in
/-- Construct the winner and its ACTUAL current probability after every
literal marked/coarse/fine subdivision. The same construction supplies the
retained-source law, occupied nonemptiness, whole-class inclusion and zero
source-class ambiguity. The common alphabet precedes the current law. -/
theorem exists_common_prepared_earlier_law {Ω : Type*} [Fintype Ω]
    [Fintype Mark] [Nonempty Mark] {N : ℕ}
    (C : NumericalClasses e E F B W xi pop a menu cap wt)
    (he : 0 < e) (he1 : e < 1) (hE : 0 < E) (hxi : 0 < xi)
    (hpop : pop.card ≤ N)
    (mark : ParentIndex F B W xi → I → Mark)
    (coarse : ParentIndex F B W xi → Mark → I → P)
    (fine : ParentIndex F B W xi → Mark → I → Wf)
    (mu : Ω → ℝ) (hmu : ∀ o, 0 ≤ mu o) (hprob : ∑ o, mu o=1)
    (x err : Ω → ℂ) (amplitude : Ω → I → ℂ) {q : ℝ} (hq : q ≤ 1/2)
    (hdec : ∀ o, 0 < mu o → x o=(∑ i ∈ pop, amplitude o i)+err o)
    (herr : ∀ o, 0 < mu o → ‖err o‖ ≤ q*‖x o‖)
    (hx : ∀ o, 0 < mu o → x o ≠ 0) :
    ∃ win : Ω → Prepared.CommonIndex N (ParentIndex F B W xi) Mark,
      let pi := fiberMass mu win
      let ret := Prepared.commonFamily pop hpop C.tag mark coarse fine
      ∃ U : AssignedEarlierLaw C pi (fun j => j.1) ret,
        (∀ o, 0 < mu o →
          (ret (win o)).Nonempty ∧
          (∑ i ∈ ret (win o), amplitude o i) ≠ 0 ∧
          ‖x o‖^2 ≤ 4*(Fintype.card (Prepared.CommonIndex N (ParentIndex F B W xi) Mark) : ℝ)^2*
            ‖∑ i ∈ ret (win o), amplitude o i‖^2) ∧
        sourceClassAmbiguity pi U.table=0 ∧
        (∑ j, Real.negMulLog (pi j))+(∑ j, pi j*C.retainedAssignedValue j.1 (ret j)) ≤
          Submission.Lib.BR3PacketScore.packetScoreNat U.law a
            (fun l => wt l.1.1.1 (U.caps l.1 l.2)) (Real.log (1/e))+xi*Real.log (1/e)/2 := by
  classical
  obtain ⟨win,hwin⟩ := Prepared.exists_common_winner pop hpop C.tag mark coarse fine
    (fun o => 0 < mu o) x err amplitude hq hdec herr hx
  let J := Prepared.CommonIndex N (ParentIndex F B W xi) Mark
  let pi := fiberMass mu win
  let ret := Prepared.commonFamily pop hpop C.tag mark coarse fine
  have hpi (j : J) : 0 ≤ pi j := sum_nonneg (fun o _ => by
    split_ifs
    · exact hmu o
    · exact le_rfl)
  have hpiProb : (∑ j, pi j)=1 := by
    have h := fiber_sum_mul mu win (fun _ => (1 : ℝ))
    simpa only [mul_one,hprob] using h
  have hne (j : J) (hj : 0 < pi j) : (ret j).Nonempty := by
    dsimp only [pi,fiberMass] at hj
    obtain ⟨o,-,ho⟩ := Finset.exists_lt_of_sum_lt (s:=univ) (f:=fun _ : Ω => (0 : ℝ))
      (by simpa only [Finset.sum_const_zero] using hj)
    split_ifs at ho with hwinj
    · simpa only [hwinj] using (hwin o ho).1
    · exact (lt_irrefl _ ho).elim
  obtain ⟨U⟩ := C.exists_mixed_retained_assigned_score he he1 hE hxi pi hpi hpiProb
    (fun j : J => j.1) ret (C.commonFamily_subset hpop mark coarse fine) hne
  have hz : sourceClassAmbiguity pi U.table=0 :=
    sourceClassAmbiguity_eq_zero_of_source pi U.table hpi U.nonneg hpiProb U.local_probability
      (fun i => Prepared.padIndex hpop (Prepared.tag pop C.tag mark coarse fine i))
      (fun j i l hil => (mem_filter.mp (U.support i ⟨j,l⟩ hil).2.1).2)
  refine ⟨win,U,hwin,hz,?_⟩
  simpa only [hz,add_zero] using U.score_with_ambiguity hpi

end Submission.Lib.BR3PacketClasses.NumericalClasses
