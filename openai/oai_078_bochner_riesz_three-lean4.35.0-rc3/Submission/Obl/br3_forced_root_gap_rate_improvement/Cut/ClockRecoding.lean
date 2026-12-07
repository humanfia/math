-- Adapted from this LOT tree, obligation o139, session x0595, commit 4035ac9a
-- Source: Submission/Obl/br3_critical_rate_exclusion_of_moving_coherence/Cut/ClockRecoding.lean
-- Native line transport data and finite menus are reused.

import Submission.Lib.BR3SampleSelection
import Submission.Obl.br3_forced_root_gap_rate_improvement.SourceFaithful.LineTransportInformation
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteMenu

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open MeasureTheory
open Submission.Lib.BR3PacketFinite.Information

namespace Cut

/-- Two finite clock alphabets decoding injectively to the same actual
time have equal conditional entropy. The common decoded alphabet may be
infinite, such as the integers or `(localizer,integer time)`. -/
theorem conditional_eq_of_injective_decoders
    {Ω A B X Z : Type*} [MeasurableSpace Ω]
    [Fintype A] [Fintype B] [Fintype X]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (μ : Measure Ω) (a : Ω → A) (b : Ω → B) (x : Ω → X)
    (ha : Measurable a) (hb : Measurable b) (hx : Measurable x)
    (da : A → Z) (db : B → Z) (hda : Function.Injective da) (hdb : Function.Injective db)
    (hdecode : (fun ω => da (a ω)) =ᵐ[μ] fun ω => db (b ω)) :
    conditional μ a x = conditional μ b x := by
  have h₁ := Submission.Lib.BR3SampleSelection.conditional_injective_recoding
    μ a x ha hx da id hda Function.injective_id
  have h₂ := Submission.Lib.BR3SampleSelection.conditional_injective_recoding
    μ b x hb hx db id hdb Function.injective_id
  calc
    _ = conditional μ (fun ω => da (a ω)) x := h₁.symm
    _ = conditional μ (fun ω => db (b ω)) x :=
      conditional_congr_ae μ hdecode Filter.EventuallyEq.rfl
    _ = _ := h₂

/-- Keeping the current localizer makes variable local decoders into one
injective decoder, with a common output alphabet. -/
theorem tagged_decoder_injective {J Z : Type*} {A : J → Type*}
    (decode : ∀ j, A j → Z) (hinj : ∀ j, Function.Injective (decode j)) :
    Function.Injective (fun z : Σ j, A j => (z.1, decode z.1 z.2)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hij : i = j := congrArg Prod.fst h
  subst j
  have hab : a = b := hinj i (congrArg Prod.snd h)
  exact congrArg (Sigma.mk i) hab

end Cut

namespace PacketSystem.LineTransportData

/-- The faithful-line clock has exactly the time entropy of any literal
finite menu of physical box indices. Both clocks are decoded to the SAME
integer box; neither stochastic source labels nor time partitions change. -/
theorem oldClock_conditional_eq_menu
    {S : PacketSystem} {Ω X : Type} [Fintype Ω] [Fintype X]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (data : LineTransportData S Ω) (p : Ω → ℝ) (site : Ω → Fin S.m) (x : Ω → X)
    (menu : FiniteMenu (fun O : Fin S.m => S.box (S.c O)))
    (hYtime : ∀ ω, (data.decode (data.coarse ω)).1 = S.box (S.c (site ω)))
    (hclock : ∀ j, ((data.clock j).val : ℤ) = (data.decode j).1) :
    conditional (tableMeasure p) data.oldClock x =
      conditional (tableMeasure p) (fun ω => menu.index (site ω)) x := by
  apply Cut.conditional_eq_of_injective_decoders (tableMeasure p) data.oldClock
    (fun ω => menu.index (site ω)) x Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete (fun c : Fin (2 ^ S.nt) => (c.val : ℤ)) menu.decode
  · intro a b h
    apply Fin.ext
    change (a.val : ℤ) = (b.val : ℤ) at h
    exact_mod_cast h
  · exact menu.decode_injective
  · apply Filter.Eventually.of_forall
    intro ω
    exact ((hclock (data.coarse ω)).trans (hYtime ω)).trans (menu.decode_index (site ω)).symm

end PacketSystem.LineTransportData

end Submission.Obl.br3_forced_root_gap_rate_improvement
