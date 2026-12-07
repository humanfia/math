/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/ConcreteLocalization.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0448, commit 46fd597623c5.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/ConcreteLocalization.lean.
The source includes the work of x0291 and the attributed x0237 standardization adapters.
Relocated to o134 by x0483; the imports and namespace now belong to this obligation.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.CoarseObservation
import Submission.Obl.br3_selected_profile_affine_block_laws.LocalizationEntropy

namespace Submission.Obl.br3_selected_profile_affine_block_laws

open Finset MeasureTheory
open Submission.Lib.BR3Transport
open Submission.Lib.BR3PacketFinite.Information

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Actual time values, counting each value once even when labels repeat it. -/
noncomputable def actualTimeCells (c : J → ℝ) : Finset ℝ := by
  classical
  exact univ.image c

abbrev ActualTimeCell (c : J → ℝ) := ↥(actualTimeCells c)

noncomputable def actualTimeValue (c : J → ℝ) (j : J) : ActualTimeCell c := by
  classical
  exact ⟨c j, mem_image_of_mem _ (mem_univ j)⟩

noncomputable def coarseOfActualTime (n : ℕ) (c : J → ℝ)
    (q : ActualTimeCell c) : CoarseTimeCell n c := by
  classical
  refine ⟨dyadicTimeCell n q.val, ?_⟩
  obtain ⟨j, _, hj⟩ := mem_image.mp q.property
  exact mem_image.mpr ⟨j, mem_univ _, congrArg (dyadicTimeCell n) hj⟩

noncomputable def coarseObservationTime (n : ℕ) (s : ℝ) (V A : I → ℂ)
    (c : J → ℝ) (q : CoarseObservation n s V A c) : CoarseTimeCell n c := by
  refine ⟨q.val.1, ?_⟩
  obtain ⟨ω, _, hω⟩ := mem_image.mp q.property
  exact mem_image.mpr ⟨ω.2, mem_univ _, congrArg Prod.fst hω⟩

variable [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J]

/-- The exact time-entropy identity for the actual canonical coarse label. -/
theorem canonical_localization_time_entropy (μ : Measure (I × J)) [IsProbabilityMeasure μ]
    (n : ℕ) (s : ℝ) (V A : I → ℂ) (c : J → ℝ) :
    conditional μ (fun ω => actualTimeValue c ω.2) Prod.fst =
      conditional μ (fun ω => coarseTimeValue n c ω.2) Prod.fst +
      conditional μ (fun ω => actualTimeValue c ω.2)
        (fun ω => (ω.1, coarseObservation n s V A c ω)) := by
  apply localization_time_entropy μ Prod.fst
    (fun ω => actualTimeValue c ω.2) (fun ω => coarseTimeValue n c ω.2)
    (coarseObservation n s V A c) Measurable.of_discrete Measurable.of_discrete
    Measurable.of_discrete Measurable.of_discrete (coarseOfActualTime n c)
    (coarseObservationDecode n s V A c) (coarseObservationTime n s V A c)
  · intro ω
    apply Subtype.ext
    rfl
  · intro ω
    rfl
  · intro ω
    apply Subtype.ext
    rfl

/-- The finite d=0 localization comparison on the original joint law.
The new label, its entropy cost and the unchanged time law are constructed,
rather than assumed as an abstract predecessor interface. -/
theorem canonical_localization_score_le {s F Q : ℝ} (hs : 0 < s)
    (n : ℕ) (V A : I → ℂ) (c : J → ℝ) (r z x : J → ℂ)
    (μ : Measure (I × J)) [IsProbabilityMeasure μ]
    (hFs : F ≤ s) (hQP : Q ≤ dyadicTimeWidth n) (hr : ∀ j, ‖r j‖ = 1)
    (hcompat : ∀ᵐ ω ∂μ,
      InRectangle (V ω.1) (z ω.2) (r ω.2) s F ∧
      InRectangle (A ω.1 + c ω.2 • V ω.1) (x ω.2) (r ω.2) (s * Q) (F * Q))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (w b : ℝ) :
    let J₀ := coarseObservation n s V A c
    let Ct : I × J → ActualTimeCell c := fun ω => actualTimeValue c ω.2
    let Cr : I × J → CoarseTimeCell n c := fun ω => coarseTimeValue n c ω.2
    w - mutualInformation μ Prod.fst Prod.snd / ℓ +
        2 * conditional μ Ct Prod.fst / ℓ ≤
      (2 * b - mutualInformation μ Prod.fst J₀ / ℓ +
        2 * conditional μ Cr Prod.fst / ℓ) +
      (w - 2 * b - information μ Prod.fst Prod.snd J₀ / ℓ +
        2 * conditional μ Ct (fun ω => (ω.1, J₀ ω)) / ℓ) +
      Real.log 14641 / ℓ := by
  dsimp only
  exact localization_score_le μ Prod.fst Prod.snd (coarseObservation n s V A c)
    (fun ω => actualTimeValue c ω.2) (fun ω => coarseTimeValue n c ω.2)
    Measurable.of_discrete Measurable.of_discrete Measurable.of_discrete
    (canonical_localization_time_entropy μ n s V A c) hℓ
    (coarseObservation_conditional_le hs n V A c r z x μ hFs hQP hr hcompat) w (2 * b)

end Submission.Obl.br3_selected_profile_affine_block_laws
